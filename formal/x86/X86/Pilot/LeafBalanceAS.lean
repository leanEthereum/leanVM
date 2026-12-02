module

public import X86.Pilot.LeafBalanceFree
public import X86.Pilot.StackOpenHeadPs

/-!
# `prove_balance`: a call to `add_scalar` from the body, its precondition

`add_scalar(ps, x)` from the frame's base (RSP `B - 8`) after a walk that wrote `FW m lim` in the frame: its
precondition (`asPre`), the stream below `2^58` elements from the transcript (`cont_len`).
-/

namespace X86.Pilot.LeafBalanceAS

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes PSOk)
open X86.Pilot.StackOpenHead (MkBytes StBytes)
open X86.Pilot.StackOpenModel.Mv (sendE)
open X86.Pilot.StackOpenSpec (Runs.bind)

@[expose] public section

/-- A run's stream only grows. -/
theorem runs_stream {α : Type} {P : Mv α} {σ σ' : PS} {a : α} (h : Runs P σ a σ') :
    σ.stream.length ≤ σ'.stream.length := by
  induction h with
  | ret => exact Nat.le_refl _
  | send _ _ ih => exact Nat.le_trans (by simp only [PS.send, List.length_append]; omega) ih
  | sampleHeld _ _ ih => exact ih
  | sampleNew _ _ ih => exact ih
  | grind0 _ ih => exact ih
  | grindN _ _ _ _ _ ih => exact Nat.le_trans (by simp only [PS.grind, List.length_append]; omega) ih
  | grindS _ _ _ _ _ ih => exact Nat.le_trans (by simp only [PS.grind, List.length_append]; omega) ih
  | hint _ ih => exact ih

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

omit [XHostV] [AllocModel] in
/-- The stream's length is its header's. -/
theorem len_stream (d : DataMem) (p : BitVec 64) : lenAt d (at' p 232) = (psOf d p).stream.length := by
  simp only [psOf, elems, List.length_map, List.length_range]

end

end

end X86.Pilot.LeafBalanceAS
