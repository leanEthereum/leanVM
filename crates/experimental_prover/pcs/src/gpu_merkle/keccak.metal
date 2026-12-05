// Keccak-256 Merkle hashing for `gpu_merkle`: the sponge and padding of the `keccak256` crate, one hash per thread.
// A state is 25 scalar lanes `a0..a24`, lane `x + 5y`, as `keccak256::keccak_f` lays it out.

#include <metal_stdlib>
using namespace metal;

// `keccak256::RC`.
constant ulong KRC[24] = {
  0x0000000000000001ul, 0x0000000000008082ul, 0x800000000000808Aul, 0x8000000080008000ul,
  0x000000000000808Bul, 0x0000000080000001ul, 0x8000000080008081ul, 0x8000000000008009ul,
  0x000000000000008Aul, 0x0000000000000088ul, 0x0000000080008009ul, 0x000000008000000Aul,
  0x000000008000808Bul, 0x800000000000008Bul, 0x8000000000008089ul, 0x8000000000008003ul,
  0x8000000000008002ul, 0x8000000000000080ul, 0x000000000000800Aul, 0x800000008000000Aul,
  0x8000000080008081ul, 0x8000000000008080ul, 0x0000000080000001ul, 0x8000000080008008ul,
};

// One round, unrolled: theta, then rho and pi into `b` (lane `i` rotated by `keccak256::RHO[i]` to `keccak256::PI[i]`),
// then chi and iota.
#define KECCAK_ROUND(rc) { \
  ulong c0 = a0 ^ a5 ^ a10 ^ a15 ^ a20; \
  ulong c1 = a1 ^ a6 ^ a11 ^ a16 ^ a21; \
  ulong c2 = a2 ^ a7 ^ a12 ^ a17 ^ a22; \
  ulong c3 = a3 ^ a8 ^ a13 ^ a18 ^ a23; \
  ulong c4 = a4 ^ a9 ^ a14 ^ a19 ^ a24; \
  ulong d0 = c4 ^ rotate(c1, (ulong)1); \
  ulong d1 = c0 ^ rotate(c2, (ulong)1); \
  ulong d2 = c1 ^ rotate(c3, (ulong)1); \
  ulong d3 = c2 ^ rotate(c4, (ulong)1); \
  ulong d4 = c3 ^ rotate(c0, (ulong)1); \
  ulong b0 = (a0 ^ d0); \
  ulong b10 = rotate((a1 ^ d1), (ulong)1); \
  ulong b20 = rotate((a2 ^ d2), (ulong)62); \
  ulong b5 = rotate((a3 ^ d3), (ulong)28); \
  ulong b15 = rotate((a4 ^ d4), (ulong)27); \
  ulong b16 = rotate((a5 ^ d0), (ulong)36); \
  ulong b1 = rotate((a6 ^ d1), (ulong)44); \
  ulong b11 = rotate((a7 ^ d2), (ulong)6); \
  ulong b21 = rotate((a8 ^ d3), (ulong)55); \
  ulong b6 = rotate((a9 ^ d4), (ulong)20); \
  ulong b7 = rotate((a10 ^ d0), (ulong)3); \
  ulong b17 = rotate((a11 ^ d1), (ulong)10); \
  ulong b2 = rotate((a12 ^ d2), (ulong)43); \
  ulong b12 = rotate((a13 ^ d3), (ulong)25); \
  ulong b22 = rotate((a14 ^ d4), (ulong)39); \
  ulong b23 = rotate((a15 ^ d0), (ulong)41); \
  ulong b8 = rotate((a16 ^ d1), (ulong)45); \
  ulong b18 = rotate((a17 ^ d2), (ulong)15); \
  ulong b3 = rotate((a18 ^ d3), (ulong)21); \
  ulong b13 = rotate((a19 ^ d4), (ulong)8); \
  ulong b14 = rotate((a20 ^ d0), (ulong)18); \
  ulong b24 = rotate((a21 ^ d1), (ulong)2); \
  ulong b9 = rotate((a22 ^ d2), (ulong)61); \
  ulong b19 = rotate((a23 ^ d3), (ulong)56); \
  ulong b4 = rotate((a24 ^ d4), (ulong)14); \
  a0 = b0 ^ (~b1 & b2); \
  a1 = b1 ^ (~b2 & b3); \
  a2 = b2 ^ (~b3 & b4); \
  a3 = b3 ^ (~b4 & b0); \
  a4 = b4 ^ (~b0 & b1); \
  a5 = b5 ^ (~b6 & b7); \
  a6 = b6 ^ (~b7 & b8); \
  a7 = b7 ^ (~b8 & b9); \
  a8 = b8 ^ (~b9 & b5); \
  a9 = b9 ^ (~b5 & b6); \
  a10 = b10 ^ (~b11 & b12); \
  a11 = b11 ^ (~b12 & b13); \
  a12 = b12 ^ (~b13 & b14); \
  a13 = b13 ^ (~b14 & b10); \
  a14 = b14 ^ (~b10 & b11); \
  a15 = b15 ^ (~b16 & b17); \
  a16 = b16 ^ (~b17 & b18); \
  a17 = b17 ^ (~b18 & b19); \
  a18 = b18 ^ (~b19 & b15); \
  a19 = b19 ^ (~b15 & b16); \
  a20 = b20 ^ (~b21 & b22); \
  a21 = b21 ^ (~b22 & b23); \
  a22 = b22 ^ (~b23 & b24); \
  a23 = b23 ^ (~b24 & b20); \
  a24 = b24 ^ (~b20 & b21); \
  a0 ^= (rc); }

// Keccak-f[1600].
#define KECCAK_F() { for (uint r_ = 0; r_ < 24; ++r_) KECCAK_ROUND(KRC[r_]) }
#define STATE_DECL ulong a0; ulong a1; ulong a2; ulong a3; ulong a4; ulong a5; ulong a6; ulong a7; ulong a8; ulong a9; ulong a10; ulong a11; ulong a12; ulong a13; ulong a14; ulong a15; ulong a16; ulong a17; ulong a18; ulong a19; ulong a20; ulong a21; ulong a22; ulong a23; ulong a24;
#define LOAD25(s) a0=s[0];a1=s[1];a2=s[2];a3=s[3];a4=s[4];a5=s[5];a6=s[6];a7=s[7];a8=s[8];a9=s[9];a10=s[10];a11=s[11];a12=s[12];a13=s[13];a14=s[14];a15=s[15];a16=s[16];a17=s[17];a18=s[18];a19=s[19];a20=s[20];a21=s[21];a22=s[22];a23=s[23];a24=s[24];
// `keccak256::END_BIT`: the padding's last bit, in the rate's last lane.
#define END_BIT 0x8000000000000000ul

// `gpu_merkle`'s `LeafParams`.
struct LeafParams { ulong state[25]; uint row_words; uint image_words; uint n; uint pad; };

// If `j < lim`, XOR word `base + j` of the leaf's image, `zw` zero words then the row, into `lane`.
#define XW(lane, j) { uint idx_ = base + (j); if ((j) < lim && idx_ >= zw) lane ^= row[idx_ - zw]; }

// The digests of `n` leaves: leaf `gid` is the sponge from `state` over `image_words` words, the last `row_words` of
// which are row `gid` and the others zero, as `keccak256::hash_many_from_state` takes it.
kernel void hash_leaves(device const ulong* rows [[buffer(0)]], device ulong* out [[buffer(1)]],
                        constant LeafParams& p [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
  if (gid >= p.n) return;
  STATE_DECL
  LOAD25(p.state)
  device const ulong* row = rows + (ulong)gid * p.row_words;
  uint zw = p.image_words - p.row_words;
  uint full = p.image_words / 17, tail = p.image_words % 17;
  uint base = 0, lim = 17;
  for (uint b = 0; b < full; ++b, base += 17) {
    XW(a0,0) XW(a1,1) XW(a2,2) XW(a3,3) XW(a4,4) XW(a5,5) XW(a6,6) XW(a7,7) XW(a8,8)
    XW(a9,9) XW(a10,10) XW(a11,11) XW(a12,12) XW(a13,13) XW(a14,14) XW(a15,15) XW(a16,16)
    KECCAK_F()
  }
  lim = tail;
  XW(a0,0) XW(a1,1) XW(a2,2) XW(a3,3) XW(a4,4) XW(a5,5) XW(a6,6) XW(a7,7) XW(a8,8)
  XW(a9,9) XW(a10,10) XW(a11,11) XW(a12,12) XW(a13,13) XW(a14,14) XW(a15,15) XW(a16,16)
  // Padding: 0x01 after the message, 0x80 in the rate's last byte.
  switch (tail) {
    case 0: a0 ^= 1; break; case 1: a1 ^= 1; break; case 2: a2 ^= 1; break; case 3: a3 ^= 1; break;
    case 4: a4 ^= 1; break; case 5: a5 ^= 1; break; case 6: a6 ^= 1; break; case 7: a7 ^= 1; break;
    case 8: a8 ^= 1; break; case 9: a9 ^= 1; break; case 10: a10 ^= 1; break; case 11: a11 ^= 1; break;
    case 12: a12 ^= 1; break; case 13: a13 ^= 1; break; case 14: a14 ^= 1; break; case 15: a15 ^= 1; break;
    default: a16 ^= 1; break;
  }
  a16 ^= END_BIT;
  KECCAK_F()
  device ulong* o = out + (ulong)gid * 4;
  o[0] = a0; o[1] = a1; o[2] = a2; o[3] = a3;
}

// Parents of `n` node pairs: Keccak-256 of the 64 bytes left || right.
kernel void hash_nodes(device const ulong* children [[buffer(0)]], device ulong* parents [[buffer(1)]],
                       constant uint& n [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
  if (gid >= n) return;
  STATE_DECL
  device const ulong* c = children + (ulong)gid * 8;
  a0 = c[0]; a1 = c[1]; a2 = c[2]; a3 = c[3]; a4 = c[4]; a5 = c[5]; a6 = c[6]; a7 = c[7];
  a8 = 1; a9 = 0; a10 = 0; a11 = 0; a12 = 0; a13 = 0; a14 = 0; a15 = 0; a16 = END_BIT;
  a17 = 0; a18 = 0; a19 = 0; a20 = 0; a21 = 0; a22 = 0; a23 = 0; a24 = 0;
  KECCAK_F()
  device ulong* o = parents + (ulong)gid * 4;
  o[0] = a0; o[1] = a1; o[2] = a2; o[3] = a3;
}
