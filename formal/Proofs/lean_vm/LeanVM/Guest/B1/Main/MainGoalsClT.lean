/-
  LeanVM.Guest.B1.Main.MainGoalsClT

  The honest shapes of `claim_list_digest`'s and `child_claim_list_digest`'s trees (`Budget.NodeHonest`).
-/

module

public import LeanVM.Guest.B1.Digest.ListShapes
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Digest.LoopComplete
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.FieldBits

/-!
# The claim lists' trees of honest shape

`clHonest W n`: the honest shape of `claim_list_digest` on a list of `n` entries, at the entry size of `W`
(`Digest/ListShapes.lean`). `ccHint mono`: the honest hint `child_mono`, `count 1 = g` on the gap walk,
`count 0 = 1` on the walk by hinted indices (`Hints.childSlotPushes`). `ccHonest W n mono`:
`child_claim_list_digest`'s tree of honest shape on `n` entries, on the walk `mono`, at that hint
(`B1.Digest.ccHonestH`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Digest
open LeanVM.Guest.Budget (NodeHonest)

@[expose] public section

/-- **`claim_list_digest`'s honest shape** on `n` entries. -/
def clHonest (W : ListFns) (n : ℕ) : Tree → Prop :=
  NodeHonest coreProgram W.digest (clQ n) (clCalls W n) (clBufs n) (clTs W n)

/-- The honest hint `child_mono`: `g` on the gap walk, `1` on the other. -/
def ccHint (mono : Bool) : E := if mono then gen else 1

/-- **`child_claim_list_digest`'s honest shape** on `n` entries, on the walk `mono`. -/
def ccHonest (W : ListFns) (n : ℕ) (mono : Bool) : Tree → Prop := B1.Digest.ccHonestH W n mono (ccHint mono)

theorem ccHint_any : ccHint false + word 2 0 ≠ 0 ∧ IsInK (ccHint false + word 2 0) := by
  simp only [ccHint, Bool.false_eq_true, ↓reduceIte, word_gen]
  refine ⟨fun h => ?_, ?_⟩
  · have h1 : gen ^ 1 = 1 := by rw [pow_one]; exact (e_add_eq_zero_iff.mp h).symm
    exact absurd ((gen_pow_eq_one_iff (by omega)).mp h1) (by omega)
  · have := B1.Digest.gen_pow_add_isInK 0 1
    rwa [pow_zero, pow_one] at this

end
end LeanVM.Guest.B1.Main
