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
The hinted ones carry the signature (`SphincsSig`): its randomizer, its counters, its FORS secrets
and siblings, its chain starts, its siblings, and each layer's key's stream, whose words are the
chain ends, those a digit at its top leaves unwalked among them.

A run of words `buf[k]` is the name `buf k`; a value of `20` bytes is one word (`wordValue`).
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
  /-- `ctrs[l]` (`sp_ctr`): layer `l`'s counter, its four bytes in `K`. -/
  | ctr (l : ℕ)
  /-- The output of the `r`-th `range_row`, and the range checks of `junk[1..4]`. -/
  | spare (r : ℕ)
  | rcj (i k : ℕ)
  /-- `d[j]`, `H_msg`'s two output words. -/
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
  /-- `roots[k]`, the FORS key's stream, each word written by a tree's top node. -/
  | roots (k : ℕ)
  /-- FORS tree `ch`'s secret `sec[0]` (`sp_fors`), `sib[k]` (`sp_fors_sibs`), `fq[k]` (`sp_fors_q`)
  and `cur[z]`, its node `z` below the root. -/
  | fsec (ch : ℕ)
  | fsib (ch k : ℕ)
  | fq (ch k : ℕ)
  | fcur (ch z : ℕ)
  /-- A digest cell's accumulator `q` as step `s` writes it. -/
  | acc (q s : ℕ)
  /-- `rstates[j]`, the FORS key's states. -/
  | rst (j : ℕ)
  /-- `signed0` to `signed2`: the word layer `l` signs. -/
  | signed (l : ℕ)
  /-- Layer `l`'s `sib[k]` (`sp_sibs`), `cur[z]`, `z ≥ 1`, and its call's returned word, the leaf. -/
  | sib (l k : ℕ)
  | cur (l z : ℕ)
  | leaf (l : ℕ)
  /-- `q[k]` (`sp_top_q`). -/
  | q (k : ℕ)
  /-- A temporary of the reference function, numbered by its writer. -/
  | tmp (k : ℕ)
  deriving DecidableEq

/-- The names of `sp_layer(c0, t, signed, ctr)`. -/
inductive LName where
  /-- The parameters `c0`, `t`, `signed`, `ctr`. -/
  | c0
  | t
  | m
  | ctr
  /-- `enc[0]`, the encoding's word. -/
  | enc
  /-- `stream[k]`, the key's stream (`sp_stream`). -/
  | st (k : ℕ)
  /-- `digits[i]`, digit `i` in the exponent (`sp_digits`), and its range check. -/
  | dig (i : ℕ)
  | rc (i k : ℕ)
  /-- `starts[i]`, chain `i`'s hinted start (`wots_chain`). -/
  | start (i : ℕ)
  /-- The value chain `i` reaches after `u ≥ 1` steps in arm `v` of its digit's dispatch. -/
  | cv (i v u : ℕ)
  /-- `digit_product` and `encoded` after digit `i`. -/
  | prod (i : ℕ)
  | encd (i : ℕ)
  /-- `states[j]`, the key's blocks' states. -/
  | state (j : ℕ)
  /-- `leaf[0]`, the returned word. -/
  | leaf
  deriving DecidableEq

end
end LeanVM.Guest.B1.Sig
