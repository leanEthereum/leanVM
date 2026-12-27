/-
  LeanVM.Protocol.LeanPcs.OpenLength

  The length of a phase's pruned bytes of leanPCS openings.
-/

module

public import LeanVM.Protocol.LeanPcs.OpenDecode
import LeanVM.Protocol.OpenLength

/-!
# Lengths of the pruned bytes of leanPCS

The sibling of `LeanVM.Protocol.OpenLength` for leanPCS's tree of five-word digests.
**`length_prunedOfOpenings_le`**: a phase's pruned bytes are at most `8 * row + 40 * height` a
query: `8 * row` a distinct position, `40` a sibling, at most one a level and a distinct position
(`Compile.length_prunedBytes_le` at five words).
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile

variable (H : Bytes → Digest320)

/-- **A phase's pruned bytes**: at most `8 * row + 40 * height` bytes a query. -/
theorem length_prunedOfOpenings_le (root : Digest320) (height row : ℕ) (ops : List Opening) :
    (prunedOfOpenings H root height row ops).length ≤ ops.length * (8 * row + 40 * height) := by
  have h := length_prunedBytes_le (labelOf H root height ops) (leafOf ops) height row
    (ops.map (·.leafIndex))
  rwa [List.length_map] at h

end LeanPcs

end
