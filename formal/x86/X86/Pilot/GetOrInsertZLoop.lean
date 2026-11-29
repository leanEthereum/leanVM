module

public import X86.Pilot.GetOrInsertZNext
public import X86.Pilot.GetOrInsertZExit

/-!
# `cpu::hints::WordMap::get_or_insert`'s zeroing loop

A turn (`zTurn`), and the loop from `ZH 0` to the rehash loop's head with no slot put back (`zLoop`).
-/

namespace X86.Pilot.GetOrInsert

open X86.Sym X86.Code.F.Get_or_insert X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.GetOrInsertOk X86.Cfg

@[expose] public section

section
variable [AllocModel] [Host]

/-- **A turn**: `ZH (i + 1)`, or `RC 0` at the rehash loop's head after the last slot. -/
theorem zTurn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {i : Nat}
    (st : MachineState) (hZ : ZH k m Q i st) :
    Eventually (step1 Host.exe)
      (fun st' => ZH k m Q (i + 1) st' ∨ (st'.pc = Host.addrOf (k + 65) ∧ RC m Q 0 st'.data)) st := by
  have hwf := EZ_wf hpre hZ
  have hm := EZ_match hpre hZ
  have hi := hZ.lt
  have N := nq_of hpre hZ.fresh
  have h63 := N.sz63
  have ht : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .rcx) (.lit 1)) (.lit 0))).eval
      (EZ m Q i st.data) = b → (b = true ↔ szOf m - i ≠ 1) := fun b h =>
    dec_test .rcx hZ.rcx (by omega) (by omega) h
  walk_leaves hp wZ hwf hZ.pc hm []
  · have h := (ht _ hc.1).mp rfl
    exact .done _ (.inl (zNext hpre hZ (by omega) hm' hpc'))
  · have h := ht _ hc.1
    simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at h
    exact .done _ (.inr ⟨hpc', zExit hpre hZ (by omega) hm'⟩)

/-- **The zeroing loop**: from `ZH 0`, `RC 0` at the rehash loop's head. -/
theorem zLoop {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {st : MachineState}
    (hZ : ZH k m Q 0 st) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 65) ∧ RC m Q 0 st'.data) st :=
  Sym.loop (fun f st => ∃ i, f = szOf m - i ∧ ZH k m Q i st)
    (fun f st ⟨i, hf, hZ⟩ => X86.Eventually.mono (zTurn hp hpre st hZ) fun st' h => by
      rcases h with h | h
      · exact .inr ⟨szOf m - (i + 1), by have := hZ.lt; omega, i + 1, rfl, h⟩
      · exact .inl h) ⟨0, rfl, hZ⟩

end

end

end X86.Pilot.GetOrInsert
