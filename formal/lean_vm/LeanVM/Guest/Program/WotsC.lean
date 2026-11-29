/-
  LeanVM.Guest.Program.WotsC

  The guest's section "WOTS+C, both schemes".
-/

module

public import LeanVM.Guest.Program.InnerProofVerification

/-!
# WOTS+C, both schemes

Every addressed hash input is P | A | M with P, each value of M and each half of A 16 bytes (A is one cell in leanXMSS, two in leanSPHINCS), so each is one cell: a hash's output feeds the next hash where it lands, and a hinted value needs no check of its own, every cell being a 16-byte value. A chain's steps land in fixed slots of a `walks` run, so its tip is one cell whatever the digit, read there by the leaf's hash.
-/

namespace LeanVM.Guest.Program

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl

@[expose] public section

/-- A node is not ordered against its sibling: the two children are hinted in order, at kids[k] and kids[k + 1], and `node` is checked to be the one `bit` names, the left one at 0, the right one at 1. One product, stored where the left child's difference already is, which is the assert. -/
inline_fn isChild (node : Word) (kids : List V) (k : Nat) (bit : Word) : Unit := do
  let check ← B.stackBuf 1
  check[0] := node + kids[k]
  check[0] := bit * (kids[k] + kids[k + 1])

/-- Chain i's tip, in the last of its CHAIN_STEPS slots of `walks`. -/
inline_fn chainTip (walks : List V) (i : Nat) : Word := do
  return walks[(i + 1) * CHAIN_STEPS - 1]

/-- Walk chain i from position k to its end, the step leaving position s landing in chain i's slot s of `walks`, so the tip is chain_tip(walks, i) whatever k is. The chain's start is advice (`chain_starts`), pinned by the leaf's hash over the tips and the root it must reach. A leanSPHINCS step's address is addrs[0] and addrs[1] with i and s added, the value last; a leanXMSS one carries only s, addrs[s] computed once per key, i riding after the value, read off a cell set outside the dispatch (the zero cell, `powers` or `tags`), so an arm names it rather than setting it again. -/
inline_fn walk (addrs : List V) (pp : Word) (walks tags powers : List V) (i k lx : Nat) : Unit := do
  -- leanXMSS's chain-index word: zero for chain 0, else the cell of `powers` or `tags` holding it.
  let tag : FW :=
    if i = 0 then 0
    else if arrInt LX_TAG_SLOT i = 0 then powers[arrInt LX_TAG_LOG i]
    else tags[arrInt LX_TAG_SLOT i - 1]
  if k = CHAIN_STEPS then
    -- No step left: the hinted start is the tip, in its slot.
    hint_witness walks[(i + 1) * CHAIN_STEPS - 1:(i + 1) * CHAIN_STEPS] "chain_starts"
  else
    let mut value ← hint_witness "chain_starts"
    for s in [k:CHAIN_STEPS] do
      let o := CHAIN_STEPS * i + s
      if lx = 1 then
        keccak [pp, addrs[s]] [value, tag] walks[o:o + 1]
      else
        let step := i * SP_WORD2_MUL + s * SP_WORD3_MUL_0
        keccak [pp, addrs[0]] [addrs[1] + step, value] walks[o:o + 1]
      value := walks[o]

/-- The n chains from `first` on, at the digits of k (its low n), one dispatch for all of them. Folds the digits' sum into `product`, in the exponent (`powers[s]` is GEN ** s), and the digits into `encoded`, where the encoding digest holds them: leanXMSS's low first, leanSPHINCS's most significant first in each byte (base_2b). Writes the new product and encoding into dsts[0] and dsts[1], the dispatch's targets. -/
inline_fn walkGroup (addrs : List V) (pp : Word) (walks tags : List V) (first n k lx : Nat) (powers : List V) (product encoded : FW) (dsts : List V) : Unit := do
  for r in [0:n] do
    walk addrs pp walks tags powers (first + r) (k / CHAIN_LENGTH ^ r % CHAIN_LENGTH) lx
  let digits : Nat :=
    if lx = 1 then k % CHAIN_LENGTH ^ n * CHAIN_LENGTH ^ first
    else ((List.range n).map fun r =>
      k / 4 ^ r % 4 * 2 ^ (8 * ((first + r) / 4) + 2 * (4 - 1 - (first + r) % 4))).sum
  dsts[0] := product * Ex.v powers[arrInt DIGIT_SUMS (k % CHAIN_LENGTH ^ n)]
  dsts[1] := encoded + digits

/-- Word j of a one-time leaf's input: the prefix (p0, p1), then the chain tips. -/
inline_fn leafWord (p0 p1 : Word) (walks : List V) (j : Nat) : Word := do
  if j = 0 then return p0
  else if j = 1 then return p1
  else chainTip walks (j - 2)

/-- The hash of the prefix (p0, p1) and the n chain tips, each read where its walk left it, into `leaf`. -/
inline_fn wotsLeaf (p0 p1 : Word) (walks : List V) (n : Nat) (leaf : List V) : Unit := do
  let words ← (List.range (n + 2)).mapM fun j => leafWord p0 p1 walks j
  keccak_cells words leaf

end
end LeanVM.Guest.Program
