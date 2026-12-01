module

public import X86.Pilot.OSWStep110b
public import X86.Pilot.OSWStart

/-!
# `keccak_gkr::open::slot_weights`: the contract

The entry to `eq_table`'s return (`entry`), the size (`step21`), `calloc` (`step28`), the output's `Vec` (`step54`),
then the two loops as one (`Sym.loop` on `1601 (count - segment) - 1 - j`): the outer head (`step78`), each entry's
`field::mul` (`step100`) and write (`step110`), until the tail jump to `free(segments)` returns to the caller.
-/

namespace X86.Pilot.OSW

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Code.F.Open_slot_weights_a7fa06b0

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The loops' invariant: the outer head before segment `s`, the inner head before entry `j`. -/
def Inv (k D : Nat) (m : MachineData) (blk p : BitVec 64) (n : Nat) (st : MachineState) : Prop :=
  (∃ s, n = 1601 * (cOf m - s) ∧ H78 k D m blk p s st) ∨
    (∃ s j, n = 1601 * (cOf m - s) - 1 - j ∧ H100 k D m blk p s j st)

/-- **The loops**: from the outer head, back to the caller. -/
theorem loops {k D : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hmul : Spec (Labels.label mulL) FieldMul.Pre FieldMul.Post) {m : MachineData} (hpre : Pre D m)
    {blk p : BitVec 64} {st : MachineState} (h0 : H78 k D m blk p 0 st) : Eventually stepX (Ret D m) st := by
  refine Sym.loop (Inv k D m blk p) (fun n st hI => ?_) (n := 1601 * (cOf m - 0)) (.inl ⟨0, rfl, h0⟩)
  rcases hI with ⟨s, rfl, h⟩ | ⟨s, j, rfl, h⟩
  · have hlt := h.lt
    exact Eventually.mono (step78 hp hpre h) fun st' h' =>
      .inr ⟨1601 * (cOf m - s) - 1 - 0, by omega, .inr ⟨s, 0, rfl, h'⟩⟩
  · have hlt := h.h.lt
    have hjl := h.h.jl
    refine Eventually.bind (step100 hp hmul hpre h) fun st' ha => Eventually.mono (step110 hp hfree hpre ha)
      fun st'' h'' => ?_
    rcases h'' with h1 | h1 | h1
    · exact .inr ⟨1601 * (cOf m - s) - 1 - (j + 1), by omega, .inr ⟨s, j + 1, rfl, h1⟩⟩
    · exact .inr ⟨1601 * (cOf m - (s + 1)), by omega, .inl ⟨s + 1, rfl, h1⟩⟩
    · exact .inl h1

/-- **`slot_weights`' contract** from its precondition with the single-thread ambient state (`Amb`, for
`eq_table`'s `dispatch`), given `eq_table`'s (from its precondition with its `Amb`), the allocator's and
`field::mul`'s; every external function keeping the FS base. -/
theorem spec {k D : Nat} (hp : Placed code k) (hx : ExtFs)
    (heq : Spec (Labels.label eqL) (fun m => EqTab.Pre D m ∧ Amb (EqTab.Z D (EqTableSerial.nOf m)) m) (EqTab.Post D))
    (hcal : Spec (Labels.label "calloc") CallocPre (NonNull CallocPost))
    (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hmul : Spec (Labels.label mulL) FieldMul.Pre FieldMul.Post) :
    Spec (Host.addrOf k) (fun m => Pre D m ∧ Amb (stack + fr D) m) (Post D) :=
  fun m ⟨hpre, hamb⟩ =>
    Eventually.bind (entry hp hx heq hpre hamb) fun _ ⟨_, h21⟩ =>
    Eventually.bind (step21 hp hpre h21) fun _ h28 =>
    Eventually.bind (step28 hp hcal hpre h28) fun _ ⟨_, h54⟩ =>
    Eventually.bind (step54 hp hfree hpre h54) fun _ h => by
      rcases h with h78 | hr
      · exact loops hp hfree hmul hpre h78
      · exact .done _ hr

end

end

end X86.Pilot.OSW
