/-
  LeanVM.Guest.Program.MerklePaths

  The guest's section "Merkle paths".
-/

module

public import LeanVM.Guest.Program.MultilinearPrimitives

/-!
# Merkle paths
-/

namespace LeanVM.Guest.Program

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl

@[expose] public section

/-- The root of a Merkle cap of depth `depth`, its nodes hinted at `cap` (node `k` at heap words `2k`, `2k + 1`, the root node `1`) and the active ones flagged at `flags` (node `k` at `flags[g^k]`, zero when inactive). Returns the root's two cells.

Unrolled over the cap's nodes, so every address is an immediate. Every node's hinted digest is read once into a frame run, node `k` at cells `2(k - 1)` and `2k - 1`, where an internal node's hash writes its digest, landing on (and so asserting) the hinted value. An active (flagged) node is hashed; an inactive one pins its children's flags to zero, so every active node's parent is active too, up to the root, which is always hashed. The queries flag the cap leaves they reach. The flags no path reaches are unconstrained, harmlessly: cells 0 and 1, and the flag of an unreached cap leaf under a hashed parent. Nothing reads them, so an extra flag adds no obligation and lifts none. -/
guest_fn verifyMerkleCap (depth : Nat) (cap flags : Word) : Word × Word := do
  if depth = 0 then
    return (← val cap[GEN ^ 2], ← val cap[GEN ^ 3])
  let nLeaves := 2 ^ depth
  -- Two cells for each of the 2 nLeaves - 1 nodes. Depths 2 and 3 over-allocate: they take the 1022 cells of depth 8, the size the bytecode has today, kept for identity; a later change may shrink them to 4 nLeaves - 2.
  let runs ← B.stackBuf (if depth < 4 then 1022 else 4 * nLeaves - 2)
  for node in [1:2 * nLeaves] do
    runs[2 * (node - 1)] := cap[GEN ^ (2 * node)]
    runs[2 * (node - 1) + 1] := cap[GEN ^ (2 * node + 1)]
  for node in [1:nLeaves] do
    let left := 2 * (2 * node - 1)
    let right := left + 2
    let here := 2 * (node - 1)
    if node = 1 then
      keccak runs[left:left + 2] runs[right:right + 2] runs[here:here + 2]
    else
      vm_if flags[GEN ^ node] == 0 then
        flags[GEN ^ (2 * node)] := 0
        flags[GEN ^ (2 * node + 1)] := 0
      else
        keccak runs[left:left + 2] runs[right:right + 2] runs[here:here + 2]
  return (runs[0], runs[1])

end
end LeanVM.Guest.Program
