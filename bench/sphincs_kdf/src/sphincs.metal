// leanSPHINCS signing on the GPU, one Keccak state per thread in the bit-interleaved form
// (`keccak_f_il`, prepended by `gpu.rs`). Digests are five little-endian 32-bit words. SHAKE256 outputs are stored as
// the interleaved rate lanes, 17 `uint2` per block; their readers convert.

#define N_WORDS 5
#define V 40
#define CHAIN_LEN 16
#define FORS_TREES 17
#define FORS_HEIGHT 10
#define FORS_LEAVES 1024
#define FORS_NODES 2047
#define LOWER 32
#define LOWER_NODES 63
#define KEYS 65
#define NBF_TODAY 151
#define NBF_KDF6 171
#define NBW_TODAY 6
#define NBW_KDF6 7
// A one-time key's slots in `wstream`: room for `kdf6`'s 7 calls.
#define NBW 7
#define SEARCH_THREADS 4096
#define TARGET_SUM 375u

#define T_CHAIN 0u
#define T_WOTS_PK 1u
#define T_TREE 2u
#define T_FORS_TREE 3u
#define T_FORS_ROOTS 4u
#define T_WOTS_PRF 5u
#define T_FORS_PRF 6u
#define T_ENCODING 7u

// The host writes the key, the first randomizer `r0` and the message digest's padded block with a zero randomizer;
// `sign_params` writes the index's keys and the picked FORS leaves.
struct Sig {
  uint P[5];
  uint seed[8];
  uint leaf[3];
  uint picked[17];
  uint pad;
  ulong tree[3];
  ulong block[17];
  uint r0[5];
  uint pad2;
};

// Per-signature strides, in elements.
#define FS_STRIDE (FORS_TREES * NBF_KDF6 * 17)  // uint2
#define WS_STRIDE (KEYS * NBW * 17)              // uint2
#define FN_STRIDE (FORS_TREES * FORS_NODES * N_WORDS)
#define END_STRIDE (KEYS * V * N_WORDS)
#define KEPT_STRIDE (3 * CHAIN_LEN * V * N_WORDS)
#define LOW_STRIDE (2 * LOWER_NODES * N_WORDS)
#define OUT_STRIDE ((1 + FORS_TREES) * N_WORDS + 4)  // FORS pk, the 17 picked secrets, 3 counters, the attempt

// ---- the interleaved form ----
inline uint unshuf(uint x) {
  uint t;
  t = (x ^ (x >> 1)) & 0x22222222u; x ^= t ^ (t << 1);
  t = (x ^ (x >> 2)) & 0x0C0C0C0Cu; x ^= t ^ (t << 2);
  t = (x ^ (x >> 4)) & 0x00F000F0u; x ^= t ^ (t << 4);
  t = (x ^ (x >> 8)) & 0x0000FF00u; x ^= t ^ (t << 8);
  return x;
}
inline uint shuf(uint x) {
  uint t;
  t = (x ^ (x >> 8)) & 0x0000FF00u; x ^= t ^ (t << 8);
  t = (x ^ (x >> 4)) & 0x00F000F0u; x ^= t ^ (t << 4);
  t = (x ^ (x >> 2)) & 0x0C0C0C0Cu; x ^= t ^ (t << 2);
  t = (x ^ (x >> 1)) & 0x22222222u; x ^= t ^ (t << 1);
  return x;
}
inline uint2 to_il(ulong x) {
  uint lo = unshuf(uint(x)), hi = unshuf(uint(x >> 32));
  return uint2((lo & 0xFFFFu) | (hi << 16), (lo >> 16) | (hi & 0xFFFF0000u));
}
inline ulong from_il(uint e, uint o) {
  uint lo = shuf((e & 0xFFFFu) | (o << 16)), hi = shuf((e >> 16) | (o & 0xFFFF0000u));
  return ulong(lo) | (ulong(hi) << 32);
}

#define ST thread uint *e, thread uint *o
inline void st_zero(ST) {
  for (uint i = 0; i < 25; i++) { e[i] = 0; o[i] = 0; }
}
inline void st_xor(ST, const uint i, ulong x) {
  uint2 v = to_il(x);
  e[i] ^= v.x; o[i] ^= v.y;
}
inline void st_end(ST) { o[16] ^= 0x80000000u; }
inline void st_digest(ST, thread uint *d) {
  ulong l0 = from_il(e[0], o[0]), l1 = from_il(e[1], o[1]), l2 = from_il(e[2], o[2]);
  d[0] = uint(l0); d[1] = uint(l0 >> 32); d[2] = uint(l1); d[3] = uint(l1 >> 32); d[4] = uint(l2);
}

// ---- message lanes ----
inline ulong B(uint x, uint pos) { return ulong(x & 0xFFu) << (8u * pos); }

// Lanes 0..5 of `P | ADRSc`: lane 5 holds bytes 40 and 41 only. Not inlined: inlined into a hash inside a
// level loop, it crashes Metal's compiler (XPC_ERROR_CONNECTION_INTERRUPTED).
__attribute__((noinline)) void prefix(thread ulong *m, constant uint *P, uint layer, ulong tree, uint typ, uint kp, uint w2, uint w3) {
  uint th = uint(tree >> 32), tl = uint(tree);
  m[0] = ulong(P[0]) | (ulong(P[1]) << 32);
  m[1] = ulong(P[2]) | (ulong(P[3]) << 32);
  m[2] = ulong(P[4]) | B(layer, 4) | B(th >> 24, 5) | B(th >> 16, 6) | B(th >> 8, 7);
  m[3] = B(th, 0) | B(tl >> 24, 1) | B(tl >> 16, 2) | B(tl >> 8, 3) | B(tl, 4) | B(typ, 5) | B(kp >> 24, 6) | B(kp >> 16, 7);
  m[4] = B(kp >> 8, 0) | B(kp, 1) | B(w2 >> 24, 2) | B(w2 >> 16, 3) | B(w2 >> 8, 4) | B(w2, 5) | B(w3 >> 24, 6) | B(w3 >> 16, 7);
  m[5] = B(w3 >> 8, 0) | B(w3, 1);
}

// A digest `v` at byte 42 into lanes 5..7 (lane 7 gets bytes 56..61).
inline void at42(thread ulong *m, thread const uint *v) {
  m[5] |= (ulong(v[0]) << 16) | (ulong(v[1]) << 48);
  m[6] = (ulong(v[1]) >> 16) | (ulong(v[2]) << 16) | (ulong(v[3]) << 48);
  m[7] = (ulong(v[3]) >> 16) | (ulong(v[4]) << 16);
}

inline void absorb(ST, thread const ulong *m, const uint lanes) {
  for (uint i = 0; i < lanes; i++) st_xor(e, o, i, m[i]);
}

// Th of one digest: 62 bytes.
inline void th1(constant uint *P, uint layer, ulong tree, uint typ, uint kp, uint w2, uint w3, thread const uint *v,
                thread uint *d) {
  ulong m[8];
  prefix(m, P, layer, tree, typ, kp, w2, w3);
  at42(m, v);
  m[7] |= 1UL << 48;
  uint e[25], o[25];
  st_zero(e, o);
  absorb(e, o, m, 8);
  st_end(e, o);
  keccak_f_il(e, o);
  st_digest(e, o, d);
}

// Th of two digests: 82 bytes.
inline void th2(constant uint *P, uint layer, ulong tree, uint typ, uint kp, uint w2, uint w3, thread const uint *l,
                thread const uint *r, thread uint *d) {
  ulong m[11];
  prefix(m, P, layer, tree, typ, kp, w2, w3);
  at42(m, l);
  m[7] |= ulong(r[0]) << 48;
  m[8] = (ulong(r[0]) >> 16) | (ulong(r[1]) << 16) | (ulong(r[2]) << 48);
  m[9] = (ulong(r[2]) >> 16) | (ulong(r[3]) << 16) | (ulong(r[4]) << 48);
  m[10] = (ulong(r[4]) >> 16) | (1UL << 16);
  uint e[25], o[25];
  st_zero(e, o);
  absorb(e, o, m, 11);
  st_end(e, o);
  keccak_f_il(e, o);
  st_digest(e, o, d);
}

// Th of `count` digests at `x`, multi-block: the one-time public keys (40) and the FORS key (17).
template <typename Words>
inline void th_many(constant uint *P, uint layer, ulong tree, uint typ, uint kp, Words x, uint count, thread uint *d) {
  ulong m[7 * 17];
  uint len = 42 + 20 * count, blocks = len / 136 + 1;
  for (uint i = 0; i < blocks * 17; i++) m[i] = 0;
  prefix(m, P, layer, tree, typ, kp, 0, 0);
  for (uint w = 0; w < count * N_WORDS; w++) {
    uint pos = 42 + 4 * w, s = (pos & 7u) * 8u;
    ulong v = ulong(x[w]);
    m[pos >> 3] |= v << s;
    if (s > 32) m[(pos >> 3) + 1] |= v >> (64u - s);
  }
  m[len >> 3] ^= 1UL << ((len & 7u) * 8u);
  uint e[25], o[25];
  st_zero(e, o);
  #pragma clang loop unroll(disable)
  for (uint b = 0; b < blocks; b++) {
    for (uint i = 0; i < 17; i++) st_xor(e, o, i, m[b * 17 + i]);
    if (b + 1 == blocks) st_end(e, o);
    keccak_f_il(e, o);
  }
  st_digest(e, o, d);
}

// SHAKE256 of `P | ADRSc | SK.seed`, 74 bytes, absorbed and permuted once: the first output block is in the state.
inline void shake_start(ST, constant uint *P, constant uint *s, uint layer, ulong tree, uint typ, uint kp, uint w3) {
  ulong m[10];
  prefix(m, P, layer, tree, typ, kp, 0, w3);
  m[5] |= (ulong(s[0]) << 16) | (ulong(s[1]) << 48);
  m[6] = (ulong(s[1]) >> 16) | (ulong(s[2]) << 16) | (ulong(s[3]) << 48);
  m[7] = (ulong(s[3]) >> 16) | (ulong(s[4]) << 16) | (ulong(s[5]) << 48);
  m[8] = (ulong(s[5]) >> 16) | (ulong(s[6]) << 16) | (ulong(s[7]) << 48);
  m[9] = (ulong(s[7]) >> 16) | (0x1FUL << 16);
  st_zero(e, o);
  absorb(e, o, m, 10);
  st_end(e, o);
  keccak_f_il(e, o);
}

inline void store_block(ST, device uint2 *out, const uint lanes) {
  for (uint i = 0; i < lanes; i++) out[i] = uint2(e[i], o[i]);
}

// Word `byte / 4` of a raw stream of 136-byte blocks, `byte` a multiple of 4.
inline uint stream_word(device const uint2 *s, uint byte) {
  uint b = byte / 136, q = byte % 136;
  uint2 eo = s[b * 17 + q / 8];
  ulong lane = from_il(eo.x, eo.y);
  return (q & 4u) ? uint(lane >> 32) : uint(lane);
}

// Secret `i` of a region (a FORS tree's or a one-time key's): one stream, or `split` in calls of six, one block each.
inline void secret(device const uint2 *region, uint i, bool split, thread uint *v) {
  uint byte = split ? (i / 6) * 136 + 20 * (i % 6) : 20 * i;
  for (uint w = 0; w < N_WORDS; w++) v[w] = stream_word(region, byte + 4 * w);
}

inline void load(device const uint *p, thread uint *v) {
  for (uint w = 0; w < N_WORDS; w++) v[w] = p[w];
}
inline void store(device uint *p, thread const uint *v) {
  for (uint w = 0; w < N_WORDS; w++) p[w] = v[w];
}

// Key `k` of a signature's 65: the 32 of the layer-0 tree, the 32 of the layer-1 tree, the top signing key.
inline uint key_layer(uint k) { return k < 32 ? 0 : (k < 64 ? 1 : 2); }
inline uint key_leaf(constant Sig &g, uint k) { return k < 64 ? (k & 31u) : g.leaf[2]; }

// Walks one chain from `v`, 15 steps; records every position into `kept` if not null.
inline void walk(constant uint *P, uint layer, ulong tree, uint leaf, uint i, thread uint *v, device uint *kept) {
  ulong t[6];
  prefix(t, P, layer, tree, T_CHAIN, leaf, i, 0);
  uint te[5], to[5];
  for (uint l = 0; l < 5; l++) { uint2 x = to_il(t[l]); te[l] = x.x; to[l] = x.y; }
  #pragma clang loop unroll(disable)
  for (uint j = 0; j < CHAIN_LEN - 1; j++) {
    if (kept) store(kept + j * V * N_WORDS, v);
    ulong m[8];
    m[5] = B(j, 1);
    at42(m, v);
    m[7] |= 1UL << 48;
    uint e[25], o[25];
    for (uint l = 0; l < 5; l++) { e[l] = te[l]; o[l] = to[l]; }
    for (uint l = 5; l < 25; l++) { e[l] = 0; o[l] = 0; }
    st_xor(e, o, 5, m[5]);
    st_xor(e, o, 6, m[6]);
    st_xor(e, o, 7, m[7]);
    st_end(e, o);
    keccak_f_il(e, o);
    st_digest(e, o, v);
  }
  if (kept) store(kept + (CHAIN_LEN - 1) * V * N_WORDS, v);
}

// ---- signing ----

// Byte `i` of a digest held as four little-endian lanes.
inline uint dbyte(thread const ulong *d, uint i) { return uint(d[i / 8] >> (8 * (i % 8))) & 0xFFu; }

// The first 32 bytes of `H_msg` under randomizer `r0 + a`, big endian, as four little-endian lanes.
inline void h_msg(device const Sig &g, uint a, thread ulong *d) {
  uint r[20];
  for (uint i = 0; i < 20; i++) r[i] = (g.r0[i / 4] >> (8 * (i % 4))) & 0xFFu;
  uint carry = a;
  for (int i = 19; i >= 0; i--) {
    uint s = r[i] + (carry & 0xFFu);
    r[i] = s & 0xFFu;
    carry = (carry >> 8) + (s >> 8);
  }
  uint e[25], o[25];
  st_zero(e, o);
  for (uint i = 0; i < 17; i++) {
    ulong lane = g.block[i];
    for (uint k = 0; k < 8; k++)
      if (8 * i + k < 20) lane ^= ulong(r[8 * i + k]) << (8 * k);
    st_xor(e, o, i, lane);
  }
  keccak_f_il(e, o);
  for (uint i = 0; i < 4; i++) d[i] = from_il(e[i], o[i]);
}

// The signature's index from `H_msg`: 25 bits of tree from bytes 22 to 25, 5 bits of leaf from byte 26.
inline uint msg_index(thread const ulong *d) {
  uint tree = (dbyte(d, 22) << 24) | (dbyte(d, 23) << 16) | (dbyte(d, 24) << 8) | dbyte(d, 25);
  return ((tree & 0x1FFFFFFu) << 5) | (dbyte(d, 26) & 31u);
}

// K0a: the randomizer search: the least attempt whose index's top leaf is kept (below 2^10), by atomic min.
kernel void sign_randomizer(device const Sig *sigs [[buffer(0)]], device uint *outs [[buffer(7)]],
                            uint t [[thread_position_in_grid]]) {
  device atomic_uint *best = (device atomic_uint *)(outs + OUT_STRIDE - 1);
  for (uint a = t; a < atomic_load_explicit(best, memory_order_relaxed); a += SEARCH_THREADS) {
    ulong d[4];
    h_msg(sigs[0], a, d);
    if ((msg_index(d) >> 20) == 0) atomic_fetch_min_explicit(best, a, memory_order_relaxed);
  }
}

// K0b: the found attempt's keys, one per layer, and its 17 picked FORS leaves, 10 bits each, most significant first.
kernel void sign_params(device Sig *sigs [[buffer(0)]], device const uint *outs [[buffer(7)]]) {
  device Sig &g = sigs[0];
  ulong d[4];
  h_msg(g, outs[OUT_STRIDE - 1], d);
  uint idx = msg_index(d);
  g.leaf[0] = idx & 31u;
  g.tree[0] = idx >> 5;
  g.leaf[1] = (idx >> 5) & 31u;
  g.tree[1] = idx >> 10;
  g.leaf[2] = (idx >> 10) & 0xFFFFFu;
  g.tree[2] = 0;
  for (uint c = 0; c < FORS_TREES; c++) {
    uint v = 0;
    for (uint j = 0; j < FORS_HEIGHT; j++) {
      uint p = FORS_HEIGHT * c + j;
      v = (v << 1) | ((dbyte(d, p / 8) >> (7 - p % 8)) & 1u);
    }
    g.picked[c] = v;
  }
}

// K1: every secret of a signature: the FORS jobs (their region rounded to whole SIMD groups), then the 65 keys'.
// `kdf6`: a FORS tree's secrets from 171 one-block calls and a key's from 7, call `j` under word3 `base + 6 j`; else
// one squeeze each, of 151 and 6 blocks.
kernel void sign_secrets(constant Sig *sigs [[buffer(0)]], constant uint &kdf6 [[buffer(1)]],
                         device uint2 *fstream [[buffer(2)]], device uint2 *wstream [[buffer(3)]],
                         uint2 tp [[thread_position_in_grid]]) {
  constant Sig &g = sigs[tp.y];
  uint nF = kdf6 ? FORS_TREES * NBF_KDF6 : FORS_TREES;
  uint regionF = (nF + 31) & ~31u;
  uint t = tp.x;
  uint e[25], o[25];
  if (t < regionF) {
    if (t >= nF) return;
    device uint2 *fs = fstream + tp.y * FS_STRIDE;
    if (kdf6) {
      uint c = t / NBF_KDF6, j = t % NBF_KDF6;
      shake_start(e, o, g.P, g.seed, 0, g.tree[0], T_FORS_PRF, g.leaf[0], (c << FORS_HEIGHT) + 6 * j);
      store_block(e, o, fs + (c * NBF_KDF6 + j) * 17, 15);
    } else {
      shake_start(e, o, g.P, g.seed, 0, g.tree[0], T_FORS_PRF, g.leaf[0], t << FORS_HEIGHT);
      device uint2 *out = fs + t * NBF_TODAY * 17;
      #pragma clang loop unroll(disable)
      for (uint b = 0; b < NBF_TODAY; b++) {
        if (b > 0) keccak_f_il(e, o);
        store_block(e, o, out + b * 17, 17);
      }
    }
    return;
  }
  uint u = t - regionF;
  if (u >= (kdf6 ? KEYS * NBW_KDF6 : KEYS)) return;
  uint k = kdf6 ? u / NBW_KDF6 : u, j = kdf6 ? u % NBW_KDF6 : 0, layer = key_layer(k);
  shake_start(e, o, g.P, g.seed, layer, g.tree[layer], T_WOTS_PRF, key_leaf(g, k), 6 * j);
  device uint2 *out = wstream + tp.y * WS_STRIDE + (k * NBW + j) * 17;
  if (kdf6) {
    store_block(e, o, out, 15);
    return;
  }
  for (uint b = 0; b < NBW_TODAY; b++) {
    if (b > 0) keccak_f_il(e, o);
    store_block(e, o, out + b * 17, 17);
  }
}

inline uint fors_off(uint c, uint z) { return c * FORS_NODES + (2 * FORS_LEAVES - (2 * FORS_LEAVES >> z)); }

// K2a: the 17 FORS trees, one threadgroup each: leaves, then levels.
kernel void sign_fors(constant Sig *sigs [[buffer(0)]], constant uint &kdf6 [[buffer(1)]],
                      device const uint2 *fstream [[buffer(2)]], device uint *fnodes [[buffer(4)]],
                      device uint *outs [[buffer(7)]], uint2 gid [[threadgroup_position_in_grid]],
                      uint tid [[thread_index_in_threadgroup]], uint2 tgs2 [[threads_per_threadgroup]]) {
  uint sg = gid.y, c = gid.x, tgs = tgs2.x;
  constant Sig &g = sigs[sg];
  uint v[5], l[5], r[5];
  device const uint2 *region = fstream + sg * FS_STRIDE + c * (kdf6 ? NBF_KDF6 : NBF_TODAY) * 17;
  device uint *fn = fnodes + sg * FN_STRIDE;
  for (uint i = tid; i < FORS_LEAVES; i += tgs) {
    secret(region, i, kdf6, v);
    if (i == g.picked[c]) store(outs + sg * OUT_STRIDE + (1 + c) * N_WORDS, v);
    th1(g.P, 0, g.tree[0], T_FORS_TREE, g.leaf[0], 0, (c << FORS_HEIGHT) | i, v, l);
    store(fn + (fors_off(c, 0) + i) * N_WORDS, l);
  }
  #pragma clang loop unroll(disable)
  for (uint z = 1; z <= FORS_HEIGHT; z++) {
    threadgroup_barrier(mem_flags::mem_device);
    for (uint i = tid; i < (FORS_LEAVES >> z); i += tgs) {
      load(fn + (fors_off(c, z - 1) + 2 * i) * N_WORDS, l);
      load(fn + (fors_off(c, z - 1) + 2 * i + 1) * N_WORDS, r);
      th2(g.P, 0, g.tree[0], T_FORS_TREE, g.leaf[0], z, (c << (FORS_HEIGHT - z)) | i, l, r, v);
      store(fn + (fors_off(c, z) + i) * N_WORDS, v);
    }
  }
}

// K2b: the 65 keys' 2600 chains, one thread each, every position of the three signing keys' chains kept.
kernel void sign_chains(constant Sig *sigs [[buffer(0)]], constant uint &kdf6 [[buffer(1)]],
                        device const uint2 *wstream [[buffer(3)]],
                        device uint *ends [[buffer(5)]], device uint *kept [[buffer(6)]],
                        uint2 tp [[thread_position_in_grid]]) {
  uint sg = tp.y, ch = tp.x;
  if (ch >= KEYS * V) return;
  constant Sig &g = sigs[sg];
  uint k = ch / V, i = ch % V, layer = key_layer(k), leaf = key_leaf(g, k), v[5];
  secret(wstream + sg * WS_STRIDE + k * NBW * 17, i, kdf6, v);
  device uint *kp = nullptr;
  if (k == g.leaf[0] || k == 32 + g.leaf[1] || k == 64) kp = kept + sg * KEPT_STRIDE + layer * CHAIN_LEN * V * N_WORDS + i * N_WORDS;
  walk(g.P, layer, g.tree[layer], leaf, i, v, kp);
  store(ends + sg * END_STRIDE + ch * N_WORDS, v);
}

// K3a: the FORS key, one thread per signature.
kernel void sign_fors_pk(constant Sig *sigs [[buffer(0)]], device const uint *fnodes [[buffer(4)]],
                         device uint *outs [[buffer(7)]], uint sg [[thread_position_in_grid]]) {
  constant Sig &g = sigs[sg];
  uint roots[FORS_TREES * N_WORDS], v[5];
  device const uint *fn = fnodes + sg * FN_STRIDE;
  for (uint c = 0; c < FORS_TREES; c++)
    for (uint w = 0; w < N_WORDS; w++) roots[c * N_WORDS + w] = fn[fors_off(c, FORS_HEIGHT) * N_WORDS + w];
  th_many(g.P, 0, g.tree[0], T_FORS_ROOTS, g.leaf[0], (thread const uint *)roots, FORS_TREES, v);
  store(outs + sg * OUT_STRIDE, v);
}

// K3b: the two lower trees, one threadgroup each: the one-time public keys, then the levels.
kernel void sign_lower(constant Sig *sigs [[buffer(0)]], device const uint *ends [[buffer(5)]],
                       device uint *lower [[buffer(8)]], uint2 gid [[threadgroup_position_in_grid]],
                       uint tid [[thread_index_in_threadgroup]]) {
  uint sg = gid.y;
  constant Sig &g = sigs[sg];
  uint v[5], l[5], r[5];
  uint t = gid.x;
  device uint *lw = lower + sg * LOW_STRIDE + t * LOWER_NODES * N_WORDS;
  th_many(g.P, t, g.tree[t], T_WOTS_PK, tid, ends + sg * END_STRIDE + (32 * t + tid) * V * N_WORDS, V, v);
  store(lw + tid * N_WORDS, v);
  uint off = 0;
  #pragma clang loop unroll(disable)
  for (uint z = 1; z <= 5; z++) {
    threadgroup_barrier(mem_flags::mem_device);
    uint n = LOWER >> z;
    if (tid < n) {
      load(lw + (off + 2 * tid) * N_WORDS, l);
      load(lw + (off + 2 * tid + 1) * N_WORDS, r);
      th2(g.P, t, g.tree[t], T_TREE, 0, z, tid, l, r, v);
      store(lw + (off + 2 * n + tid) * N_WORDS, v);
    }
    off += 2 * n;
  }
}

inline uint nibble_sum(uint x) {
  uint s = (x & 0x0F0F0F0Fu) + ((x >> 4) & 0x0F0F0F0Fu);
  return (s * 0x01010101u) >> 24;
}

// K4: the three layers' encoding searches, SEARCH_THREADS threads each: the least admissible counter, by atomic min.
kernel void sign_encode(constant Sig *sigs [[buffer(0)]], device const uint *lower [[buffer(8)]],
                        device uint *outs [[buffer(7)]], uint2 tp [[thread_position_in_grid]]) {
  uint sg = tp.y, l = tp.x / SEARCH_THREADS, t = tp.x % SEARCH_THREADS;
  constant Sig &g = sigs[sg];
  device const uint *msg = l == 0 ? outs + sg * OUT_STRIDE : lower + sg * LOW_STRIDE + ((l - 1) * LOWER_NODES + 62) * N_WORDS;
  uint mv[5];
  load(msg, mv);
  ulong m[8];
  prefix(m, g.P, l, g.tree[l], T_ENCODING, g.leaf[l], 0, 0);
  at42(m, mv);
  uint te[7], to[7];
  for (uint i = 0; i < 7; i++) { uint2 x = to_il(m[i]); te[i] = x.x; to[i] = x.y; }
  device atomic_uint *best = (device atomic_uint *)(outs + sg * OUT_STRIDE + (1 + FORS_TREES) * N_WORDS) + l;
  for (uint c = t; c < atomic_load_explicit(best, memory_order_relaxed); c += SEARCH_THREADS) {
    uint e[25], o[25];
    for (uint i = 0; i < 7; i++) { e[i] = te[i]; o[i] = to[i]; }
    for (uint i = 7; i < 25; i++) { e[i] = 0; o[i] = 0; }
    st_xor(e, o, 7, m[7] | B(c >> 24, 6) | B(c >> 16, 7));
    st_xor(e, o, 8, B(c >> 8, 0) | B(c, 1) | (1UL << 16));
    st_end(e, o);
    keccak_f_il(e, o);
    uint d[5];
    st_digest(e, o, d);
    uint sum = 0;
    for (uint w = 0; w < 5; w++) sum += nibble_sum(d[w]);
    if (sum == TARGET_SUM) atomic_fetch_min_explicit(best, c, memory_order_relaxed);
  }
}
