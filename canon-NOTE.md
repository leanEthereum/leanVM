# Canonical claim cells (prototype)

The guest now checks that the claim cells it hashes for a raw signature are `lean_*_claim_input(pk, m)` for the `(pk, m)` the signature verifies: `P` is `c0 | c1[0..2]`, the root is what the path's top node writes, `M` is the message bytes, and every other byte is the claim's constant.

## Mechanism

No byte lookups. Extra KECCAK rows that no scheme computes, using two facts:

- Keccak-f is a permutation: two rows that write the same 13 output cells (`out_all`) read the same 25 lanes.
- A value read (`val`) is a range check: a slot's second cell must be `(u, 0)` with `u` of 16 bits, and message cell 4 must be `(0, x^32 u)` with `u` of 32 bits.

Rows per signature (`canonical_claim` and its callers in `guests/lean_ethereum.py`):

- V1 (even, `val`, `out_all`): slot x1 = `[c0, c1]` (P), slot x0 = `[0, c15]`, cells 4..7 = `c8..c11`. The row puts slot x1 at input byte 58, so its lanes 7..9 hold P from lane 7's byte 2, as the digest block's lanes 2..4 do.
- Q1 (odd, `out_all`, same output cells): cells 4..7 = `c2z, c3, c4, c5`, read as lanes 7..14.
- Check rows (even, `val`, one scratch output cell): leanXMSS two (A, B), leanSPHINCS one (A).

The hint `lx_claim` (21 cells) / `sp_claim` (18 cells) is `c0, c1, c2z = c2 + c15, c3..c7`, then `c8 = (0, x^32 c3.lo[32..64])`, `c9 = (c3.hi, c4.lo)`, `c10 = (c4.hi, c5.lo)`, `c11 = (c5.hi, 0)`, `c12 = (0, x^32 root[14..18])`, `c13` (leanXMSS: `(0, x^32 M[2..6])`), `c14 = 0`, `c15 = root[12..14]`, then the scheme's pieces. The cells `c4`, `c5` (leanXMSS) and `c7` are rebuilt from their pieces, the hinted cell being the second write.

## Every claim cell, limb by limb

Bytes 0..7 are the low limb, 8..15 the high limb.

| cell | bytes | content | pinned by |
| --- | --- | --- | --- |
| c0 | 0..15 | P[0..16] | data, defines P (Th rows, V1's slot x1) |
| c1 | 0..1 | P[16..18] | data, defines P |
| c1 | 2..15 | zero | V1's slot x1: second cell is `(16 bits, 0)` |
| c2 | 0..1 | R's last bytes, zero | V1 = Q1, lane 7: `c2z.lo = c15 + x^16 P[0..6]`, claim's `c2 = c2z + c15` |
| c2 | 2..7 | P[0..6] | V1 = Q1, lane 7 |
| c2 | 8..15 | P[6..14] | V1 = Q1, lane 8 |
| c3 | 0..3 | P[14..18] | V1 = Q1, lane 9 (slot x1 bytes 14..17; V1's cell 4 `c8` holds zero there) |
| c3 | 4..15 | root[0..12] | top node's placed write (and V1 = Q1 with `c8`, `c9`) |
| c4 | 0..5 | root[12..18] | placed write; rebuilt `c15 + x^16 piece(c12)` (16 bits from V1's slot x0, 32 bits from A's cell 4) |
| c4 | 6..15 | FRAME[0..10] | constant in the rebuild (`LX_D3_FRAME`, `SP_D3_FRAME`) |
| c5 (leanXMSS) | 0..1 | FRAME[26..28] | constant in the rebuild (`LX_M0_FRAME`) |
| c5 (leanXMSS) | 2..7 | M[0..6] | rebuilt `x^16 c16 + x^32 piece(c13)` (A's slot x0, B's cell 4) |
| c5 (leanXMSS) | 8..15 | M[6..14] | `y c20`, `c20` in K by A's cell 2 (high limb zero) |
| c5 (leanSPHINCS) | 0..15 | M[0..16] | data |
| c6 | 0..15 | M (leanXMSS 14..30, leanSPHINCS 16..32) | data |
| c7 (leanXMSS) | 0..5 | M[30..36] | rebuilt `c17 + x^16 c18 + x^32 c19` (A's x1, B's x0, B's x1 slots) |
| c7 (leanXMSS) | 6..9 | leaf index, zero | rebuild |
| c7 (leanXMSS) | 10..15 | padding 0x01, zeros | constant in the rebuild (`LX_PAD7`) |
| c7 (leanSPHINCS) | 0..3 | M[32..36] | rebuilt `c16 + x^16 c17` (A's slots) |
| c7 (leanSPHINCS) | 4..15 | padding 0x01, 0, 0, 0x80, zeros | constant in the rebuild (`SP_PAD7`) |

The hinted cells `c8..c11`, `c13` (leanSPHINCS), `c14` and the check rows' other cells need no check of their own: Q1's equality or nothing reads them.

## Cost per signature (measured, `aggregate --xmss 1000`, `--sphincs 100`)

| scheme | cycles | KECCAK | MUL | XOR | SET | DEREF | JUMP |
| --- | --- | --- | --- | --- | --- | --- | --- |
| leanXMSS | +24 | +4 | +6 | +9 | +5 | 0 | 0 |
| leanSPHINCS | +13 | +3 | +2 | +5 | +3 | 0 | 0 |

About +44 memory cells per leanXMSS signature. BYTECODE unchanged at 2^18.613.

## Not pinned here

Nothing in the claim cells is left free beyond the data (P, root, M). The root's bytes stay pinned by the placed write, as before.
