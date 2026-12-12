/-
  LeanVM.Guest.B1.Sig.Names

  The names of the signature checks' reference functions: `verify_lean_xmss`, `verify_lean_sphincs`
  and `sp_layer`, each a variable of the guest's.
-/

module

public import LeanVM.Guest.Ref.Lang
import LeanVM.Protocol.KeccakHash

/-!
# The signature checks' names

A reference function (`XmssRef`, `SphincsRef`, `SpLayerRef`) names the words of a guest function's
variables. The hinted ones carry the signature (`XmssSig`, `SphincsSig`): its randomizer, its
chain starts (`cv i v 0`, `cv i v 1`, the hinted run of chain `i` in arm `v` of its dispatch), its
siblings, its FORS secrets, its counters, and the key grids whose cells hold the chain ends a
digit at its top leaves unwalked.

A run of cells `buf[k]` is the name `buf k`; a value is the two cells of its slot.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest

@[expose] public section

/-! ## leanXMSS -/

/-- The names of `verify_lean_xmss(signer, tabs)`. -/
inductive XName where
  /-- `signer`, the claim's pointer. -/
  | signer
  /-- `tabs`, the window table's pointer (`exponent_tables`), whose entry at `g^v` is `v`. -/
  | bb
  /-- `c[i]`, the claim's hint (`lx_claim`): its cells, the third plus `c[15]`, then the pieces the
  rows of `canonical_claim` and the two value reads read. -/
  | c (i : ℕ)
  /-- `canonical_claim`'s `state[j]`, the output both its rows write, and `spare[j]`, the value
  reads' output cells. -/
  | cst (j : ℕ)
  | spare (j : ℕ)
  /-- `kn[j]`, a node's tail run. -/
  | kn (j : ℕ)
  /-- `his[w]`, the index above window `w` (`lx_index`). -/
  | his (w : ℕ)
  /-- `windows[w]`, window `w`'s bits in the exponent (`lx_windows`). -/
  | win (w : ℕ)
  /-- `windows[w]`'s range check: its complement (`j = 0`) and the two words it reads. -/
  | rcw (w j : ℕ)
  /-- `b0` to `b3`, the index's bytes, and `keypair`. -/
  | b (k : ℕ)
  | keypair
  /-- The T cells `tc`, `tpk`, `tt`. -/
  | tc
  | tpk
  | tt
  /-- `stream[k]`, the one-time key's grid (`lx_stream` for `1 ≤ k ≤ 80`). -/
  | st (k : ℕ)
  /-- `edges[j]`, the grid's edge lanes (`lx_stream_edges`). -/
  | edge (j : ℕ)
  /-- `rand[j]` (`lx_rand`): `R`'s first sixteen bytes, then its last two in the exponent. -/
  | rand (j : ℕ)
  /-- `rand[1 + j]`'s range check and the byte word the window table `tabs` holds at it. -/
  | rcr (j k : ℕ)
  | rbyte (j : ℕ)
  /-- `d1`, `leaf_bytes`, and the digest row's last cell `c[7] + leaf_bytes`. -/
  | d1
  | leafBytes
  | c7
  /-- `digest[j]`. -/
  | dig (j : ℕ)
  /-- `groups[g]`, digit group `g` in the exponent (`lx_digits`). -/
  | grp (g : ℕ)
  /-- `groups[g]`'s range check. -/
  | rc (g j : ℕ)
  /-- `powers[s]`. -/
  | pow (s : ℕ)
  /-- `starts[k]`, every chain's hinted start (`wots_chain`): chain `i`'s at `k = 2 i, 2 i + 1`. -/
  | start (k : ℕ)
  /-- Slot cell `u` of chain `i` in arm `v` of its group's dispatch, `u ≥ 2`: each step's fresh
  slot. -/
  | cv (i v u : ℕ)
  /-- `digit_product` and the encoding's cell after group `g`. -/
  | prod (g : ℕ)
  | encd (g : ℕ)
  /-- `states[j]`, the key's blocks' states, and `xs[j]`, the cells XORed into them. -/
  | state (j : ℕ)
  | xs (j : ℕ)
  /-- `cur[k]`, the path's slots (`cur[0..2]` the leaf). -/
  | cur (k : ℕ)
  /-- `sib[k]`, the path's siblings (`lx_sibs`). -/
  | sib (k : ℕ)
  /-- `q[k]`, the windows' parts of the address words below them (`lx_q`), and `p[k]`, their sums. -/
  | q (k : ℕ)
  | p (k : ℕ)
  /-- A temporary of the reference function, numbered by its writer. -/
  | tmp (k : ℕ)
  deriving DecidableEq

/-! ## leanSPHINCS -/

/-- The names of `verify_lean_sphincs(signer, tabs)`. -/
inductive SphName where
  /-- `signer`, the claim's pointer. -/
  | signer
  /-- `tabs`, the window table's pointer (`exponent_tables`), whose entry at `g^v` is `v`. -/
  | bb
  /-- `c[i]`, the claim's hint (`sp_claim`): its cells, the third plus `c[15]`, then the pieces the
  rows of `canonical_claim` and the value read read. -/
  | c (i : ℕ)
  /-- `kn[j]`, a node's tail run. -/
  | kn (j : ℕ)
  /-- `hx[j]`, the index's pieces (`sp_index`, `SP_L0` to `SP_H11`). -/
  | hx (j : ℕ)
  /-- `wins[j]`, the index's windows in the exponent (`sp_index_windows`), and their range checks. -/
  | win (j : ℕ)
  | rcw (j k : ℕ)
  /-- `rand[j]` (`sp_rand`): `R`'s first sixteen bytes, then its last two in the exponent; their
  range checks and byte words. -/
  | rand (j : ℕ)
  | rcr (j k : ℕ)
  | rbyte (j : ℕ)
  | d1
  /-- `d[j]`, `H_msg`'s two output cells. -/
  | d (j : ℕ)
  /-- `g[j]`, the top windows' parts of `BE24` of the top leaf (`sp_g`). -/
  | g (j : ℕ)
  /-- `tree0`, `top`, `key0` to `key2`, the T cells `tf`, `tr`, `t0` to `t2`, `ep1`, `ep2`. -/
  | tree0
  | top
  | key (l : ℕ)
  | tf
  | tr
  | t (l : ℕ)
  | ep (l : ℕ)
  /-- `fw[i]`, FORS window `i` in the exponent (`sp_fors_windows`): tree `i / 2`'s half `i % 2`;
  its range check. -/
  | fw (i : ℕ)
  | rcf (i k : ℕ)
  /-- `roots[k]`, the FORS key's grid (`sp_roots` for `1 ≤ k ≤ 17`), and its edges
  (`sp_roots_edges`). -/
  | roots (k : ℕ)
  | re (j : ℕ)
  /-- FORS tree `ch`'s `sec[j]` (`sp_fors`), `sib[k]` (`sp_fors_sibs`), `fq[k]` (`sp_fors_q`) and
  `cur[k]`. -/
  | fsec (ch j : ℕ)
  | fsib (ch k : ℕ)
  | fq (ch k : ℕ)
  | fcur (ch k : ℕ)
  /-- A digest cell's accumulator `q` as step `s` writes it. -/
  | acc (q s : ℕ)
  /-- `fk[j]`, the FORS key's states, and the cells XORed into them. -/
  | fk (j : ℕ)
  | fx (j : ℕ)
  /-- `signed0` to `signed2`: the slot layer `l` signs. -/
  | signed (l j : ℕ)
  /-- Layer `l`'s `sib[k]` (`sp_sibs`), `cur[k]`, and its call's returned slot `leaf[j]`. -/
  | sib (l k : ℕ)
  | cur (l k : ℕ)
  | leaf (l j : ℕ)
  /-- `qt[k]` (`sp_top_q`) and `pa[z]`. -/
  | qt (k : ℕ)
  | pa (z : ℕ)
  /-- `junk` (`sp_junk`): the digest's unused lane, in `K`. -/
  | junk
  /-- A temporary of the reference function, numbered by its writer. -/
  | tmp (k : ℕ)
  deriving DecidableEq

/-- The names of `sp_layer(c0, ep1, key, m0, m1, tabs)`. -/
inductive LName where
  /-- The parameters `c0`, `ep1`, `key`, `m0`, `m1`, `tabs`. -/
  | c0
  | ep1
  | key
  | m (j : ℕ)
  | bb
  /-- The T cells `tenc`, `tc`, `tpk`. -/
  | tenc
  | tc
  | tpk
  /-- `ctr[j]` (`sp_ctr`), the counter's bytes in the exponent; their range checks and byte words;
  `counter` and the counter slot `cs[j]`. -/
  | ctr (j : ℕ)
  | rcc (j k : ℕ)
  | cbyte (j : ℕ)
  | counter
  | cs (j : ℕ)
  /-- `enc[j]`, the encoding's two cells. -/
  | enc (j : ℕ)
  /-- `stream[k]`, the one-time key's grid (`sp_stream` for `1 ≤ k ≤ 40`), and `lane`
  (`sp_stream_lane`). -/
  | st (k : ℕ)
  | lane
  /-- `digits[i]`, digit `i` in the exponent (`sp_digits`), and its range check. -/
  | dig (i : ℕ)
  | rc (i k : ℕ)
  /-- `starts[k]`, every chain's hinted start (`wots_chain`): chain `i`'s at `k = 2 i, 2 i + 1`. -/
  | start (k : ℕ)
  /-- Slot cell `u` of chain `i` in arm `v` of its digit's dispatch, `u ≥ 2`: each step's fresh
  slot. -/
  | cv (i v u : ℕ)
  /-- `digit_product` and the encoding's cell after digit `i`. -/
  | prod (i : ℕ)
  | encd (i : ℕ)
  /-- `states[j]`, the key's blocks' states, and the cells XORed into them. -/
  | state (j : ℕ)
  | xs (j : ℕ)
  /-- `leaf[j]`, the returned slot. -/
  | leaf (j : ℕ)
  /-- A temporary of the reference function, numbered by its writer. -/
  | tmp (k : ℕ)
  deriving DecidableEq

/-! ## Values -/

/-- The value a slot's two cells hold: their first `18` bytes. -/
def slotValue (a b : E) : List UInt8 := placedBytes 0 a b

/-- The value at position `i` of a key's input past its `40`-byte prefix, in its grid `st`: grid
cell `k` is input cell `k + 2`, so the value lies at byte `(8 + 2 i) mod 16` of the grid cells
`(8 + 18 i) / 16` and the next. -/
def gridValue (st : ℕ → E) (i : ℕ) : List UInt8 :=
  placedBytes ⟨(4 + i) % 8, Nat.mod_lt _ (by decide)⟩ (st ((8 + 18 * i) / 16)) (st ((8 + 18 * i) / 16 + 1))

/-- A placed value has `18` bytes. -/
theorem length_placedBytes (c : Fin 8) (a b : E) : (placedBytes c a b).length = 18 := by
  simp only [placedBytes, E.toBytes, K.toBytes, List.length_take, List.length_drop, List.length_append,
    LeanVM.Protocol.KeccakHash.wordBytes_length]
  omega

@[simp] theorem length_slotValue (a b : E) : (slotValue a b).length = 18 := length_placedBytes 0 a b

theorem length_gridValue (st : ℕ → E) (i : ℕ) : (gridValue st i).length = 18 := length_placedBytes _ _ _

end
end LeanVM.Guest.B1.Sig
