// press - "Packrat", compresor sin perdida del proyecto Garnet (C++17, solo libreria estandar).
//
// Pipeline: BWT por bloques (orden de rotaciones con prefix-doubling O(n log n))
// + MTF + RLE de ceros (simbolos RUNA/RUNB, base 2 biyectiva, estilo bzip2)
// + rango coder binario adaptativo con contexto de orden 1 sobre simbolos.
// El formato esta especificado byte a byte en NOTES.md.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <new>
#include <string>
#include <utility>
#include <vector>

using u8 = std::uint8_t;
using u16 = std::uint16_t;
using u32 = std::uint32_t;
using u64 = std::uint64_t;
using Clock = std::chrono::steady_clock;

// ------------------------- constantes del formato -------------------------
static const u8 MAGIC[5] = {'P', 'R', 'A', 'T', 0x01}; // "PRAT" + version 1
static const u32 MAX_ORIG = 256u * 1024u * 1024u;      // limite documentado del formato
static const u32 BLOCK = 4u * 1024u * 1024u;           // tamano de bloque BWT
static const u32 RC_TOP = 1u << 24;                    // umbral de normalizacion del rango
static const u32 RC_INIT_PROB = 2048;                  // probs de 12 bits, rango [1, 4095]

// ------------------------- utilidades de archivo -------------------------
static bool read_whole(const std::string& path, std::vector<u8>& out, std::string& err) {
    std::ifstream f(path, std::ios::binary);
    if (!f) { err = "no se puede abrir '" + path + "'"; return false; }
    f.seekg(0, std::ios::end);
    std::streamoff n = f.tellg();
    if (n < 0) { err = "no se puede medir '" + path + "'"; return false; }
    f.seekg(0, std::ios::beg);
    out.assign(size_t(n), 0);
    if (n > 0) {
        f.read(reinterpret_cast<char*>(out.data()), n);
        if (f.gcount() != n) { err = "lectura incompleta de '" + path + "'"; return false; }
    }
    return true;
}

static bool write_whole(const std::string& path, const std::vector<u8>& data, std::string& err) {
    std::ofstream f(path, std::ios::binary | std::ios::trunc);
    if (!f) { err = "no se puede crear '" + path + "'"; return false; }
    if (!data.empty()) {
        f.write(reinterpret_cast<const char*>(data.data()), (std::streamsize)data.size());
        if (!f) { err = "escritura incompleta de '" + path + "'"; return false; }
    }
    f.close();
    if (!f) { err = "no se puede cerrar '" + path + "'"; return false; }
    return true;
}

// ------------------------- CRC32 (IEEE, igual que zlib) -------------------------
static u32 crc_table[256];
static void crc_init() {
    for (u32 i = 0; i < 256; i++) {
        u32 c = i;
        for (int k = 0; k < 8; k++) c = (c & 1) ? (0xEDB88320u ^ (c >> 1)) : (c >> 1);
        crc_table[i] = c;
    }
}
static u32 crc32_of(const u8* p, size_t n) {
    u32 c = 0xFFFFFFFFu;
    for (size_t i = 0; i < n; i++) c = crc_table[(c ^ p[i]) & 0xFF] ^ (c >> 8);
    return c ^ 0xFFFFFFFFu;
}

// ------------------------- ayuda little-endian -------------------------
static void put_u32(std::vector<u8>& v, u32 x) {
    v.push_back(u8(x)); v.push_back(u8(x >> 8)); v.push_back(u8(x >> 16)); v.push_back(u8(x >> 24));
}
static u32 get_u32(const u8* p) {
    return u32(p[0]) | (u32(p[1]) << 8) | (u32(p[2]) << 16) | (u32(p[3]) << 24);
}
static bool starts_with_magic(const std::vector<u8>& d) {
    return d.size() >= 5 && std::memcmp(d.data(), MAGIC, 5) == 0;
}

// ------------------------- rango coder binario (32 bits, con acarreo) -------------------------
// low es de 64 bits solo para absorber el bit de acarreo; probs de 12 bits en [1, 4095].
// El decodificador consume exactamente 4 bytes de arranque + 1 byte por normalizacion,
// y el codificador emite 1 byte por normalizacion + 4 bytes de flush: consumo exacto.
struct RcEnc {
    u64 low = 0;
    u32 range = 0xFFFFFFFFu;
    std::vector<u8>* out;
    explicit RcEnc(std::vector<u8>* o) : out(o) {}
    void propagate_carry() {
        size_t i = out->size();
        while (i > 0) {
            i--;
            if ((*out)[i] == 0xFF) (*out)[i] = 0;
            else { (*out)[i]++; return; }
        }
    }
    void norm() {
        while (range < RC_TOP) {
            u64 top = low >> 24;                  // 9 bits si hay acarreo pendiente
            if (top > 0xFF) propagate_carry();     // el acarreo suma al byte ya emitido
            out->push_back(u8(top));
            low = (low << 8) & 0xFFFFFFFFull;     // el bit 32 ya fue propagado
            range <<= 8;
        }
    }
    void bit(u16& p, int b) {
        u32 bound = (range >> 12) * p;
        if (b == 0) { range = bound; p = u16(p + ((4096 - p) >> 5)); }
        else { low += bound; range -= bound; p = u16(p - (p >> 5)); }
        norm();
    }
    void flush() {
        // si la ultima suma dejo low >= 2^32, el acarreo debe propagarse
        // al ultimo byte emitido ANTES de volcar: la mascara u8 lo descartaria.
        if ((low >> 24) > 0xFF) propagate_carry();
        for (int k = 0; k < 4; k++) { out->push_back(u8((low >> 24) & 0xFF)); low <<= 8; }
    }
};

struct RcDec {
    u32 code = 0;
    u32 range = 0xFFFFFFFFu;
    const u8* p;
    const u8* end;
    size_t used = 0;
    RcDec(const u8* d, const u8* e) : p(d), end(e) {}
    u32 next() { used++; if (p < end) return u32(*p++); return 0; }
    void norm() {
        while (range < RC_TOP) { code = (code << 8) | next(); range <<= 8; }
    }
    int bit(u16& prob) {
        u32 bound = (range >> 12) * prob;
        int b;
        if (code < bound) { range = bound; prob = u16(prob + ((4096 - prob) >> 5)); b = 0; }
        else { code -= bound; range -= bound; prob = u16(prob - (prob >> 5)); b = 1; }
        norm();
        return b;
    }
    void init() { for (int i = 0; i < 4; i++) code = (code << 8) | next(); }
};

// ------------------------- modelo de simbolos (orden 1) -------------------------
// Alfabeto: 0..255 = rango MTF (el 0 nunca se emite como literal, va en corridas),
// 256 = RUNA (digito 1), 257 = RUNB (digito 2). 258 simbolos en total, 9 bits.
// Contexto: simbolo anterior x posicion de bit (MSB primero).
struct SymModel {
    static const int ALPHA = 258;
    static const int NCTX = ALPHA * 9;
    u16 probs[NCTX];
    SymModel() { for (int i = 0; i < NCTX; i++) probs[i] = u16(RC_INIT_PROB); }
    void encode(RcEnc& rc, int prev, int sym) {
        for (int b = 8; b >= 0; b--) rc.bit(probs[prev * 9 + (8 - b)], (sym >> b) & 1);
    }
    int decode(RcDec& rc, int prev) {
        int s = 0;
        for (int b = 0; b < 9; b++) s = (s << 1) | rc.bit(probs[prev * 9 + b]);
        return s;
    }
};

// ------------------------- BWT directa -------------------------
// Ordena las m = n+1 rotaciones de U = T + '#' (centinela unico, menor que todo byte)
// con prefix-doubling O(n log n). Devuelve L (n bytes, sin el '#' virtual) y q
// (fila donde estaba el '#', 1 <= q <= n). Derivacion completa en NOTES.md.
static void bwt_forward(const u8* T, u32 n, std::vector<u8>& L, u32& q) {
    const size_t m = size_t(n) + 1;
    std::vector<u32> p(m), c(m), pn(m), p2(m), cn(m);
    std::vector<u32> cnt(std::max<size_t>(258, m + 1), 0);
    // paso 0: clave(i) = i<n ? 1+T[i] : 0 (el centinela es la clave menor)
    cnt[0] = 1;
    for (u32 i = 0; i < n; i++) cnt[T[i] + 1]++;
    {
        std::vector<u32> pos(258);
        pos[0] = 0;
        for (u32 v = 1; v < 258; v++) pos[v] = pos[v - 1] + cnt[v - 1];
        p[pos[0]++] = n;
        for (u32 i = 0; i < n; i++) p[pos[T[i] + 1]++] = i;
    }
    u32 classes = 1;
    c[p[0]] = 0;
    for (size_t r = 1; r < m; r++) {
        u32 ka = (p[r] == n) ? 0u : u32(T[p[r]]) + 1u;
        u32 kb = (p[r - 1] == n) ? 0u : u32(T[p[r - 1]]) + 1u;
        if (ka != kb) classes++;
        c[p[r]] = classes - 1;
    }
    for (size_t h = 1; h < m && classes < u32(m); h <<= 1) {
        for (size_t i = 0; i < m; i++) pn[i] = (p[i] >= h) ? p[i] - u32(h) : p[i] + u32(m - h);
        for (u32 v = 0; v < classes; v++) cnt[v] = 0;
        for (size_t i = 0; i < m; i++) cnt[c[pn[i]]]++;
        std::vector<u32> pos(size_t(classes) + 1);
        pos[0] = 0;
        for (u32 v = 1; v <= classes; v++) pos[v] = pos[v - 1] + cnt[v - 1];
        for (size_t i = 0; i < m; i++) p2[pos[c[pn[i]]]++] = pn[i];
        // nuevas clases comparando pares (c[i], c[i+h])
        cn[p2[0]] = 0;
        u32 nc = 1;
        for (size_t i = 1; i < m; i++) {
            u32 j1 = p2[i] + u32(h);     if (j1 >= m) j1 -= u32(m);
            u32 j0 = p2[i - 1] + u32(h); if (j0 >= m) j0 -= u32(m);
            if (c[p2[i]] != c[p2[i - 1]] || c[j1] != c[j0]) nc++;
            cn[p2[i]] = nc - 1;
        }
        p.swap(p2);
        c.swap(cn);
        classes = nc;
    }
    // L: la fila 0 (rotacion del centinela) aporta T[n-1]; la fila q (rotacion 0) se omite
    q = 0;
    L.clear();
    L.reserve(n);
    for (size_t r = 0; r < m; r++) {
        u32 s = p[r];
        if (s == 0) { q = u32(r); continue; }
        if (s == n) { L.push_back(T[n - 1]); continue; }
        L.push_back(T[s - 1]);
    }
}

// ------------------------- BWT inversa -------------------------
// Reconstruye T a partir de L y q con el mapeo LF clasico (ver NOTES.md).
static bool bwt_inverse(const std::vector<u8>& L, u32 q, std::vector<u8>& T, std::string& err) {
    const u32 n = u32(L.size());
    const u32 m = n + 1;
    if (n == 0 || q == 0 || q > n) { err = "indice BWT fuera de rango"; return false; }
    u32 base[257];
    {
        u32 cnts[256] = {0};
        for (u32 i = 0; i < n; i++) cnts[L[i]]++;
        base[256] = 0;      // el '#' es el simbolo menor y solo abre la fila 0
        u32 acc = 1;
        for (u32 c = 0; c < 256; c++) { base[c] = acc; acc += cnts[c]; }
    }
    std::vector<u32> lf(size_t(m), 0u);
    {
        u32 seen[257] = {0};
        for (u32 r = 0; r < m; r++) {
            u32 sym = (r == q) ? 256u : u32(L[size_t(r) - (r > q ? 1u : 0u)]);
            lf[r] = base[sym] + seen[sym]++;
        }
    }
    T.assign(size_t(n), 0);
    u32 r = lf[q];
    for (u32 i = n; i-- > 0; ) {
        if (r == q) { err = "BWT inconsistente (ciclo corto)"; return false; }
        T[size_t(i)] = L[size_t(r) - (r > q ? 1u : 0u)];
        r = lf[r];
    }
    return true;
}

// ------------------------- codificacion de un bloque -------------------------
static void encode_block(const u8* T, u32 n, u32& q_out, std::vector<u8>& payload) {
    std::vector<u8> L;
    u32 q = 0;
    bwt_forward(T, n, L, q);
    q_out = q;
    RcEnc rc(&payload);
    SymModel m;
    u8 mtf[256];
    for (int i = 0; i < 256; i++) mtf[i] = u8(i);
    int prev = 0;
    u32 i = 0;
    while (i < n) {
        u8 cb = L[size_t(i)];
        int j = 0;
        while (mtf[j] != cb) j++;
        if (j == 0) {
            // corrida de rango 0: bytes iguales a mtf[0]
            const u8 c0 = mtf[0];
            u32 run = 1;
            while (i + run < n && L[size_t(i + run)] == c0) run++;
            u32 v = run;    // base 2 biyectiva, digito menos significativo primero
            while (v > 0) {
                int sym;
                if (v & 1u) { sym = 256; v = (v - 1) >> 1; }
                else { sym = 257; v = (v >> 1) - 1; }
                m.encode(rc, prev, sym);
                prev = sym;
            }
            i += run;
        } else {
            for (int k = j; k > 0; k--) mtf[k] = mtf[k - 1];
            mtf[0] = cb;
            m.encode(rc, prev, j);
            prev = j;
            i++;
        }
    }
    rc.flush();
}

// ------------------------- decodificacion de un bloque -------------------------
static bool decode_block(const u8* pay, size_t plen, u32 n, u32 q,
                         std::vector<u8>& T, std::string& err) {
    RcDec rc(pay, pay + plen);
    rc.init();
    SymModel m;
    u8 mtf[256];
    for (int i = 0; i < 256; i++) mtf[i] = u8(i);
    std::vector<u8> L(size_t(n), u8(0));
    u32 out = 0;
    int prev = 0;
    while (out < n) {
        int s = m.decode(rc, prev);
        if (s == 0) { err = "simbolo 0 inesperado"; return false; }
        if (s > 257) { err = "simbolo fuera de alfabeto"; return false; }
        prev = s;
        if (s <= 255) {
            u8 c = mtf[s];
            for (int k = s; k > 0; k--) mtf[k] = mtf[k - 1];
            mtf[0] = c;
            L[size_t(out++)] = c;
        } else {
            u64 v = 0;
            u32 k = 0;
            for (;;) {
                v += u64((s == 256) ? 1 : 2) << k;
                k++;
                if (out + v > n) { err = "corrida fuera de rango"; return false; }
                if (out + v == n) {
                    // la corrida cierra el bloque: escribir sus v bytes
                    const u8 c0t = mtf[0];
                    for (u64 t = 0; t < v; t++) L[size_t(out++)] = c0t;
                    break;
                }
                if (k > 30) { err = "corrida demasiado larga"; return false; }
                s = m.decode(rc, prev);
                if (s == 0) { err = "simbolo 0 inesperado"; return false; }
                if (s > 257) { err = "simbolo fuera de alfabeto"; return false; }
                prev = s;
                if (s <= 255) break;
            }
            if (out < n) {
                const u8 c0 = mtf[0];
                for (u64 t = 0; t < v; t++) L[size_t(out++)] = c0;
                u8 c = mtf[s];
                for (int kk = s; kk > 0; kk--) mtf[kk] = mtf[kk - 1];
                mtf[0] = c;
                L[size_t(out++)] = c;
            }
        }
    }
    if (rc.used != plen) { err = "payload del bloque no consumido exactamente"; return false; }
    return bwt_inverse(L, q, T, err);
}

// ------------------------- pack / unpack a nivel de archivo -------------------------
static void build_header(std::vector<u8>& f, u8 method, u32 orig, u32 crc) {
    f.insert(f.end(), MAGIC, MAGIC + 5);
    f.push_back(method);
    put_u32(f, orig);
    put_u32(f, crc);
    f.push_back(0);
    f.push_back(0);
}

// pack_bytes: determinista, depende solo de los bytes de entrada.
// Estrategia: intenta el modo comprimido (1); si no gana, guarda tal cual (0);
// si ninguno queda mas chico que la entrada, usa el canal identidad (copiar la
// entrada tal cual). Solo si la entrada empieza con la magia se acepta crecer
// (caso limite documentado en NOTES.md).
static bool pack_bytes(const std::vector<u8>& x, std::vector<u8>& out, std::string& err) {
    out.clear();
    if (x.size() > MAX_ORIG) { err = "entrada demasiado grande (max 256 MB)"; return false; }
    const u32 orig = u32(x.size());
    const u32 crc = crc32_of(x.data(), x.size());
    std::vector<u8> f1;   // secciones de bloques del metodo 1
    for (u32 off = 0; off < orig; off += BLOCK) {
        const u32 n = std::min(BLOCK, orig - off);
        std::vector<u8> payload;
        u32 q = 0;
        encode_block(x.data() + off, n, q, payload);
        put_u32(f1, u32(payload.size()));
        put_u32(f1, q);
        f1.insert(f1.end(), payload.begin(), payload.end());
    }
    const size_t size1 = 16 + f1.size();
    const size_t size0 = 16 + size_t(orig);
    const bool use_m1 = size1 < size0;
    const size_t framed = use_m1 ? size1 : size0;
    if (framed >= x.size() && !starts_with_magic(x)) {
        out = x;          // canal identidad: 0 bytes de sobrecosto
        return true;
    }
    build_header(out, use_m1 ? u8(1) : u8(0), orig, crc);
    if (use_m1) out.insert(out.end(), f1.begin(), f1.end());
    else out.insert(out.end(), x.begin(), x.end());
    return true;
}

// unpack_bytes: estricto. Todo error de estructura o de CRC devuelve false.
// Un archivo que no empieza con la magia se copia tal cual (canal identidad,
// parte del formato; ver NOTES.md, casos limite).
static bool unpack_bytes(const std::vector<u8>& in, std::vector<u8>& out, std::string& err) {
    out.clear();
    if (!starts_with_magic(in)) { out = in; return true; }
    if (in.size() < 16) { err = "archivo PRAT truncado (cabecera incompleta)"; return false; }
    const u8 method = in[5];
    const u32 orig = get_u32(&in[6]);
    const u32 crc = get_u32(&in[10]);
    if (in[14] != 0 || in[15] != 0) { err = "bytes reservados distintos de 0"; return false; }
    if (method > 1) { err = "metodo desconocido"; return false; }
    if (orig > MAX_ORIG) { err = "tamano original invalido"; return false; }
    const u8* pay = in.data() + 16;
    const size_t payn = in.size() - 16;
    if (method == 0) {
        if (payn != size_t(orig)) { err = "longitud de datos no coincide"; return false; }
        out.assign(pay, pay + payn);
    } else {
        out.reserve(orig);
        const u32 nblocks = (orig == 0) ? 0u : (orig - 1) / BLOCK + 1;
        size_t off = 0;
        for (u32 b = 0; b < nblocks; b++) {
            const u32 blen = std::min(BLOCK, orig - b * BLOCK);
            if (off + 8 > payn) { err = "seccion de bloque truncada"; return false; }
            const u32 plen = get_u32(pay + off);
            const u32 q = get_u32(pay + off + 4);
            off += 8;
            if (plen < 4 || off + plen > payn) { err = "payload de bloque invalido"; return false; }
            std::vector<u8> blk;
            if (!decode_block(pay + off, plen, blen, q, blk, err)) return false;
            if (blk.size() != size_t(blen)) { err = "bloque reconstruido con longitud erronea"; return false; }
            out.insert(out.end(), blk.begin(), blk.end());
            off += plen;
        }
        if (off != payn) { err = "bytes sobrantes al final del archivo"; return false; }
        if (out.size() != size_t(orig)) { err = "tamano reconstruido no coincide"; return false; }
    }
    if (crc32_of(out.data(), out.size()) != crc) { err = "CRC no coincide (archivo corrupto)"; return false; }
    return true;
}

// ------------------------- selftest -------------------------
static u32 g_rng = 0x12345678u;
static u32 prng() { u32 s = g_rng; s ^= s << 13; s ^= s >> 17; s ^= s << 5; g_rng = s; return s; }

static std::vector<u8> gen_zeros(size_t n) { return std::vector<u8>(n, 0); }
static std::vector<u8> gen_random(size_t n) {
    std::vector<u8> d(n);
    for (size_t i = 0; i < n; i++) d[i] = u8(prng() >> 24);
    return d;
}
static std::vector<u8> gen_repetitive(size_t n) {
    const char* para = "El veloz zorro marron salta sobre el perro perezoso mientras "
        "la lluvia cae sobre el valle verde y las montanas se pierden entre la neblina. ";
    std::string p = para;
    std::vector<u8> d;
    d.reserve(n + p.size());
    while (d.size() < n) d.insert(d.end(), p.begin(), p.end());
    d.resize(n);
    return d;
}
static std::vector<u8> gen_structured(size_t n) {   // enteros de 32 bits little endian
    std::vector<u8> d(n);
    for (size_t off = 0; off + 4 <= n; off += 4) {
        u32 i = u32(off / 4);
        u32 v = i * 7u + (prng() % 100u) + ((i % 997u == 0u) ? 12345u : 0u);
        d[off] = u8(v); d[off + 1] = u8(v >> 8); d[off + 2] = u8(v >> 16); d[off + 3] = u8(v >> 24);
    }
    for (size_t i = n & ~size_t(3); i < n; i++) d[i] = 0;
    return d;
}
static std::vector<u8> gen_magic_prefixed(size_t n) {   // caso limite: empieza con la magia
    std::vector<u8> d = gen_random(n);
    if (n >= 5) { d[0] = 'P'; d[1] = 'R'; d[2] = 'A'; d[3] = 'T'; d[4] = 0x01; }
    return d;
}

struct CaseStat {
    std::string name;
    size_t orig = 0, comp = 0;
    double ms_pack = 0.0, ms_unpack = 0.0;
};

static bool run_case(const std::string& name, const std::vector<u8>& data,
                     std::vector<CaseStat>& stats) {
    std::vector<u8> packed, packed2, back;
    std::string err;
    auto t0 = Clock::now();
    bool ok = pack_bytes(data, packed, err);
    auto t1 = Clock::now();
    if (!ok) { std::printf("FALLA pack %s: %s\n", name.c_str(), err.c_str()); return false; }
    ok = pack_bytes(data, packed2, err);
    auto t2 = Clock::now();
    if (!ok || packed != packed2) { std::printf("FALLA determinismo %s\n", name.c_str()); return false; }
    ok = unpack_bytes(packed, back, err);
    auto t3 = Clock::now();
    if (!ok || back != data) {
        std::printf("FALLA ida y vuelta %s (%s)\n", name.c_str(), ok ? "bytes distintos" : err.c_str());
        return false;
    }
    if (data.size() >= 8 && !starts_with_magic(data) && packed.size() > data.size()) {
        std::printf("FALLA no-agrandar %s: %zu > %zu\n", name.c_str(), packed.size(), data.size());
        return false;
    }
    CaseStat st;
    st.name = name;
    st.orig = data.size();
    st.comp = packed.size();
    st.ms_pack = std::chrono::duration<double, std::milli>(t1 - t0).count();
    st.ms_unpack = std::chrono::duration<double, std::milli>(t3 - t2).count();
    stats.push_back(st);
    double ratio = st.orig ? 100.0 * double(st.comp) / double(st.orig) : 0.0;
    std::printf("OK   %-30s orig=%8zu comp=%8zu %8.2f%% pack=%7.0fms unpack=%7.0fms\n",
                name.c_str(), st.orig, st.comp, ratio, st.ms_pack, st.ms_unpack);
    return true;
}

static bool run_corruption() {
    // base: texto repetitivo, que seguro queda en modo framed (metodo 1)
    std::vector<u8> data = gen_repetitive(256 * 1024);
    std::vector<u8> packed;
    std::string err;
    if (!pack_bytes(data, packed, err) || !starts_with_magic(packed) || packed[5] != 1) {
        std::printf("FALLA corrupcion: el caso base no quedo en modo framed\n");
        return false;
    }
    struct Case { const char* name; std::vector<u8> bytes; };
    std::vector<Case> cases;
    { std::vector<u8> t = packed; t.resize(t.size() / 2); cases.push_back({"truncado al 50%", std::move(t)}); }
    { std::vector<u8> t = packed; t[16 + (t.size() - 16) / 2] ^= 0x40; cases.push_back({"bit cambiado en el payload", std::move(t)}); }
    { std::vector<u8> t = packed; t[6] ^= 0x01; cases.push_back({"bit cambiado en el tamano", std::move(t)}); }
    { std::vector<u8> t = packed; t[10] ^= 0x80; cases.push_back({"bit cambiado en el CRC", std::move(t)}); }
    bool all_ok = true;
    for (size_t i = 0; i < cases.size(); i++) {
        std::vector<u8> out;
        auto t0 = Clock::now();
        bool rejected = !unpack_bytes(cases[i].bytes, out, err);
        auto t1 = Clock::now();
        double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
        if (!rejected) {
            std::printf("FALLA corrupcion '%s': unpack acepto un archivo corrupto\n", cases[i].name);
            all_ok = false;
            continue;
        }
        if (ms > 2000.0) {
            std::printf("FALLA corrupcion '%s': tardo %.0f ms (limite 2000)\n", cases[i].name, ms);
            all_ok = false;
            continue;
        }
        std::printf("OK   rechaza %-30s (%6.0f ms): %s\n", cases[i].name, ms, err.c_str());
    }
    return all_ok;
}

static bool find_data_dir(std::string& dir) {
    const char* cands[] = {"data", "../data", "source/data", "../source/data",
                           "../../source/data", "../../../source/data"};
    for (const char* c : cands) {
        std::string probe = std::string(c) + "/repetitive.txt";
        std::ifstream f(probe.c_str(), std::ios::binary);
        if (f.good()) { dir = c; return true; }
    }
    return false;
}

static int run_selftest() {
    std::printf("press --selftest (Packrat, Garnet)\n");
    std::vector<CaseStat> stats;
    int fails = 0, total = 0;
    // 1) casos en memoria (generados aqui mismo, deterministas)
    total++; if (!run_case("vacio", std::vector<u8>(), stats)) fails++;
    total++; if (!run_case("1 byte", std::vector<u8>(1, 'A'), stats)) fails++;
    total++; if (!run_case("8 bytes aleatorios", gen_random(8), stats)) fails++;
    total++; if (!run_case("ceros 64 KB", gen_zeros(64 * 1024), stats)) fails++;
    total++; if (!run_case("texto repetitivo 256 KB", gen_repetitive(256 * 1024), stats)) fails++;
    total++; if (!run_case("aleatorio PRNG 1 MB", gen_random(1024 * 1024), stats)) fails++;
    total++; if (!run_case("enteros LE 1 MB", gen_structured(1024 * 1024), stats)) fails++;
    total++; if (!run_case("entrada con magic 4 KB", gen_magic_prefixed(4 * 1024), stats)) fails++;
    // 2) archivos estaticos de data/
    {
        std::string dir;
        if (!find_data_dir(dir)) {
            std::printf("FALLA: no se encontro el directorio data/\n");
            fails++;
        } else {
            const char* names[] = {"empty.bin", "one.bin", "zeros.bin", "repetitive.txt",
                                  "random.bin", "structured.bin", "corpus.json"};
            for (const char* nm : names) {
                total++;
                std::vector<u8> d;
                std::string err;
                if (!read_whole(dir + "/" + nm, d, err)) {
                    std::printf("FALLA no se puede leer data/%s: %s\n", nm, err.c_str());
                    fails++;
                    continue;
                }
                if (!run_case(std::string("data/") + nm, d, stats)) fails++;
            }
        }
    }
    // 3) robustez ante corrupcion
    total++;
    if (!run_corruption()) fails++;
    // 4) resumen
    size_t tot_orig = 0, tot_comp = 0, corpus_orig = 0, corpus_comp = 0;
    double tot_ms = 0.0, corpus_ms = 0.0;
    for (const CaseStat& st : stats) {
        tot_orig += st.orig;
        tot_comp += st.comp;
        tot_ms += st.ms_pack + st.ms_unpack;
        if (st.name.compare(0, 5, "data/") == 0) {
            corpus_orig += st.orig;
            corpus_comp += st.comp;
            corpus_ms += st.ms_pack + st.ms_unpack;
        }
    }
    const double ratio = tot_orig ? 100.0 * double(tot_comp) / double(tot_orig) : 0.0;
    const double cratio = corpus_orig ? 100.0 * double(corpus_comp) / double(corpus_orig) : 0.0;
    std::printf("---- resumen ----\n");
    std::printf("casos OK: %d/%d | total original %zu B | total comprimido %zu B | ratio global %.2f%%\n",
                total - fails, total, tot_orig, tot_comp, ratio);
    std::printf("corpus data/ (~4 MB): pack+unpack %.2f s (limite 15 s) | ratio corpus %.2f%%\n",
                corpus_ms / 1000.0, cratio);
    if (corpus_ms >= 15000.0) {
        std::printf("FALLA: el corpus tardo mas de 15 s\n");
        fails++;
    }
    if (fails > 0) { std::printf("SELFTEST FALLA: %d error(es)\n", fails); return 1; }
    std::printf("SELFTEST OK\n");
    return 0;
}

// ------------------------- CLI -------------------------
static void usage() {
    std::fprintf(stderr,
                 "uso: press pack <entrada> <salida>\n"
                 "     press unpack <entrada> <salida>\n"
                 "     press --selftest\n");
}

int main(int argc, char** argv) {
    crc_init();
    if (argc == 2 && std::strcmp(argv[1], "--selftest") == 0) {
        try { return run_selftest(); }
        catch (const std::exception& e) { std::fprintf(stderr, "press: selftest: %s\n", e.what()); return 1; }
    }
    if (argc == 4 && (std::strcmp(argv[1], "pack") == 0 || std::strcmp(argv[1], "unpack") == 0)) {
        const bool do_pack = (argv[1][0] == 'p');
        try {
            std::vector<u8> in, out;
            std::string err;
            if (!read_whole(argv[2], in, err)) { std::fprintf(stderr, "press: %s\n", err.c_str()); return 2; }
            if (do_pack) {
                if (!pack_bytes(in, out, err)) { std::fprintf(stderr, "press: %s\n", err.c_str()); return 2; }
            } else {
                if (!unpack_bytes(in, out, err)) { std::fprintf(stderr, "press: %s\n", err.c_str()); return 3; }
            }
            if (!write_whole(argv[3], out, err)) { std::fprintf(stderr, "press: %s\n", err.c_str()); return 2; }
        } catch (const std::exception& e) {
            std::fprintf(stderr, "press: %s\n", e.what());
            return 2;
        }
        return 0;
    }
    usage();
    return 2;
}
