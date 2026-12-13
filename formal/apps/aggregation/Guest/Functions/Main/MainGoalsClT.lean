/-
  Guest.Functions.Main.MainGoalsClT

  The honest shapes of `claim_list_digest`'s and `child_claim_list_digest`'s trees (`Budget.NodeHonest`).
-/

module

public import Guest.Functions.Digest.ListShapes
public import Guest.Data.NameStrings
import Guest.Functions.Digest.LoopComplete
import Guest.Value.Bits
import Guest.Value.FieldBits

/-!
# The claim lists' trees of honest shape

`clHonest n`: the honest shape of `claim_list_digest` on a list of `n` claims
(`Digest/ListShapes.lean`). `ccHint mono`: the honest hint `child_mono`, `count 1 = g` on the gap walk,
`count 0 = 1` on the walk by hinted indices (`Hints.childSlotPushes`). `ccHonest n mono`:
`child_claim_list_digest`'s tree of honest shape on `n` claims, on the walk `mono`, at that hint
(`Functions.Digest.ccHonestH`).
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open Common.Parameters (gen)
open LeanVM.Guest.Functions.Digest
open LeanVM.Guest.Budget (NodeHonest)
open Common.Parameters

@[expose] public section

/-- **`claim_list_digest`'s honest shape** on `n` claims. -/
def clHonest (n : ℕ) : Tree → Prop :=
  NodeHonest coreProgram fn_idx% «claim_list_digest» (clQ n) (clCalls n) (clBufs n) (clTs n)

/-- The honest hint `child_mono`: `g` on the gap walk, `1` on the other. -/
def ccHint (mono : Bool) : E := if mono then gen else 1

/-- **`child_claim_list_digest`'s honest shape** on `n` claims, on the walk `mono`. -/
def ccHonest (n : ℕ) (mono : Bool) : Tree → Prop := Functions.Digest.ccHonestH n mono (ccHint mono)

theorem ccHint_any : ccHint false + word 2 0 ≠ 0 ∧ IsInK (ccHint false + word 2 0) := by
  simp only [ccHint, Bool.false_eq_true, ↓reduceIte, word_gen]
  refine ⟨fun h => ?_, ?_⟩
  · have h1 : gen ^ 1 = 1 := by rw [pow_one]; exact (e_add_eq_zero_iff.mp h).symm
    exact absurd ((gen_pow_eq_one_iff (by omega)).mp h1) (by omega)
  · have := Functions.Digest.gen_pow_add_isInK 0 1
    rwa [pow_zero, pow_one] at this

end
end LeanVM.Guest.Functions.Main
