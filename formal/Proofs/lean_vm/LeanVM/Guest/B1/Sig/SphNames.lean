/-
  LeanVM.Guest.B1.Sig.SphNames

  The names of leanSPHINCS's reference functions: `verify_lean_sphincs` and `sp_layer`, each a
  variable of the guest's.
-/

module

public import LeanVM.Guest.Ref.Lang

/-!
# leanSPHINCS's names

A reference function (`SphincsRef`, `SpLayerRef`) names the words of a guest function's variables.
The hinted ones carry the signature (`SphincsSig`): its randomizer, its FORS secrets and siblings,
its counters, its chain starts (`start k`, chain `i`'s at `k = 2 i, 2 i + 1`, hinted in one run),
its siblings, and the key grids whose cells hold the chain ends a digit at its top leaves
unwalked.

A run of cells `buf[k]` is the name `buf k`; a value is the two cells of its slot.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core

@[expose] public section

/-- The names of `verify_lean_sphincs(signer, tabs)`. -/
inductive SphName where
  /-- `signer`, the claim's pointer. -/
  | signer
  /-- `tabs`, the window table's pointer (`exponent_tables`), whose entry at `g^v` is `v`. -/
  | bb
  /-- `h[k]`, the claim's hint (`sp_claim`, `claim_cells`). -/
  | h (k : ℕ)
  /-- `rnd[j]` (`sp_rand`): `R`'s first sixteen bytes, then its last four in `K`. -/
  | rnd (j : ℕ)
  /-- `junk[j]` (`sp_junk`): the digest's bits no window reads. -/
  | junk (j : ℕ)
  /-- `edges[j]` (`sp_edges`): the key streams' edge words. -/
  | edge (j : ℕ)
  /-- The output of the `r`-th `range_row`, and the range checks of `junk[1..4]`. -/
  | spare (r j : ℕ)
  | rcj (i k : ℕ)
  /-- `dg[j]`, the digest input's cells (`claim_cells`). -/
  | dg (j : ℕ)
  /-- `d[j]`, `H_msg`'s two output cells. -/
  | d (j : ℕ)
  /-- `hx[j]`, the index's parts (`sp_index`); `wins[j]`, its windows in the exponent
  (`sp_index_windows`), and their range checks. -/
  | hx (j : ℕ)
  | win (j : ℕ)
  | rcw (j k : ℕ)
  /-- `fw[i]`, FORS window `i` in the exponent (`sp_fors_windows`): tree `i / 2`'s half `i % 2`;
  its range check. -/
  | fw (i : ℕ)
  | rcf (i k : ℕ)
  /-- `rv[j]`, the FORS key's first two values, and `rgrid[k]`, its stream's cells (`sp_roots` for
  all but the last). -/
  | rv (j : ℕ)
  | rg (k : ℕ)
  /-- FORS tree `ch`'s `sec[j]` (`sp_fors`), `sib[k]` (`sp_fors_sibs`), `fq[k]` (`sp_fors_q`) and
  `cur[k]`. -/
  | fsec (ch j : ℕ)
  | fsib (ch k : ℕ)
  | fq (ch k : ℕ)
  | fcur (ch k : ℕ)
  /-- A digest cell's accumulator `q` as step `s` writes it. -/
  | acc (q s : ℕ)
  /-- `rstates[j]`, the FORS key's states. -/
  | rst (j : ℕ)
  /-- `signed0` to `signed2`: the slot layer `l` signs. -/
  | signed (l j : ℕ)
  /-- Layer `l`'s `sib[k]` (`sp_sibs`), `cur[k]`, and its call's returned slot `leaf[j]`. -/
  | sib (l k : ℕ)
  | cur (l k : ℕ)
  | leaf (l j : ℕ)
  /-- `q[k]` (`sp_top_q`). -/
  | q (k : ℕ)
  /-- A temporary of the reference function, numbered by its writer. -/
  | tmp (k : ℕ)
  deriving DecidableEq

/-- The names of `sp_layer(c0, t, kp, signed0, signed1, tabs, last_lo, last_w)`. -/
inductive LName where
  /-- The parameters `c0`, `t`, `kp`, `signed0`, `signed1`, `tabs`, `last_lo`, `last_w`. -/
  | c0
  | t
  | kp
  | m (j : ℕ)
  | bb
  | lo
  | lw
  /-- `ctr[j]` (`sp_ctr`), the counter's bytes in the exponent; their range checks and byte
  words. -/
  | ctr (j : ℕ)
  | rcc (j k : ℕ)
  | cbyte (j : ℕ)
  /-- `enc[j]`, the encoding's two cells. -/
  | enc (j : ℕ)
  /-- `grid[k]`, the key's stream (`sp_stream`), all but its last cell. -/
  | st (k : ℕ)
  /-- `digits[i]`, digit `i` in the exponent (`sp_digits`), and its range check. -/
  | dig (i : ℕ)
  | rc (i k : ℕ)
  /-- `starts[k]`, every chain's hinted start (`wots_chain`): chain `i`'s at `k = 2 i, 2 i + 1`. -/
  | start (k : ℕ)
  /-- `vals[j]`, the key's first two values. -/
  | vals (j : ℕ)
  /-- Slot cell `u` of chain `i` in arm `v` of its digit's dispatch, `u ≥ 2`: each step's fresh
  slot. -/
  | cv (i v u : ℕ)
  /-- `digit_product` and the encoding's cell after digit `i`. -/
  | prod (i : ℕ)
  | encd (i : ℕ)
  /-- `states[j]`, the key's blocks' states. -/
  | state (j : ℕ)
  /-- `leaf[j]`, the returned slot. -/
  | leaf (j : ℕ)
  /-- A temporary of the reference function, numbered by its writer. -/
  | tmp (k : ℕ)
  deriving DecidableEq

end
end LeanVM.Guest.B1.Sig
