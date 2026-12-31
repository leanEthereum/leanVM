/-
  LeanVM.Protocol.LeanPcs.OpenLength

  The length of a phase's pruned bytes of leanPCS openings.
-/

module

public import LeanVM.Protocol.LeanPcs.OpenDecode
import LeanVM.Protocol.OpenLength

/-!
# Lengths of the pruned bytes of leanPCS

The sibling of `LeanVM.Protocol.OpenLength` for leanPCS's tree of five-word digests: a phase's
pruned bytes, of leaves of at most `width` words, are at most `8 * width + 40 * height` a query
(**`length_prunedOfOpenings_le`**).
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile

variable (H : Bytes → Digest320)

/-- The leaf the openings give at one of their positions is one of theirs. -/
theorem leafOf_mem {ops : List Opening} {q : ℕ} (hq : q ∈ ops.map (·.leafIndex)) :
    ∃ o ∈ ops, LeanPcs.leafOf ops q = o.leaf := by
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hq
  cases hf : ops.find? (·.leafIndex = o.leafIndex) with
  | none => exact absurd (List.find?_eq_none.mp hf o ho) (by simp)
  | some o' => exact ⟨o', List.mem_of_find?_eq_some hf, by simp [LeanPcs.leafOf, hf]⟩

/-- **A phase's pruned bytes**, its leaves of at most `width` words: at most
`8 * width + 40 * height` bytes a query. -/
theorem length_prunedOfOpenings_le (root : Digest320) (height width : ℕ) (ops : List Opening)
    (hleaf : ∀ o ∈ ops, o.leaf.length ≤ width) :
    (prunedOfOpenings H root height ops).length ≤ ops.length * (8 * width + 40 * height) := by
  have h := length_prunedBytes_le (labelOf H root height ops) (leafOf ops) height width
    (ops.map (·.leafIndex)) fun q hq ↦ by
      obtain ⟨o, ho, he⟩ := LeanPcs.leafOf_mem hq
      exact he ▸ hleaf o ho
  rwa [List.length_map] at h

end LeanPcs

end
