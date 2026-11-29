module

public import X86.Pilot.GetOrInsertRF

/-!
# `cpu::hints::WordMap::get_or_insert`'s rehash loop

From 68, old slot `i` by its tag (`rOld`: empty, full; a tag 2, the iterator's end, excluded by the precondition);
the loop from `RC 0` at the head to `RC n` at 93 (`rLoop`).
-/

namespace X86.Pilot.GetOrInsert

open X86.Sym X86.Code.F.Get_or_insert X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.GetOrInsertOk X86.Cfg

@[expose] public section

section
variable [AllocModel] [Host]

/-- **An old slot**: from 68, `RC (i + 1)` at the head. -/
theorem rOld {k : Nat} (hp : Placed code k) (hsl : Spec (Labels.label slotL) WordMapSlot.Pre WordMapSlot.Post)
    {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {i : Nat} {st : MachineState} (hR : RC m Q i st.data)
    (hi : i < nOf m) (hpc : st.pc = Host.addrOf (k + 68)) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 65) ∧ RC m Q (i + 1) st'.data) st := by
  have hwf := EL_wf (k := k) hpre hR hi
  have hm := EL_match (k := k) hpre hR
  have T := hpre.tbl (by omega)
  have ht := T.tags i hi
  have hL : (EL k m i st.data).load 1 0 8 = tagAt m.dmem (ptrW m) i := EL_load hpre hR hi (o := 0) (by decide)
  walk_leaves hp wL hwf hpc hm []
  · have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 0 8) (.load 1 0 8)) (.lit 0)).eval
        (EL k m i st.data) = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self, beq_iff_eq,
      hL] at h
    exact .done _ ⟨hpc', rEmpty hpre hR hi h hm'⟩
  · exfalso
    have h : (SBool.cmp .eq .W64 (.load 1 0 8) (.lit 2)).eval (EL k m i st.data) = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, beq_iff_eq, hL] at h
    rw [h] at ht
    rcases ht with h0 | h0 <;> exact absurd h0 (by decide)
  · have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 0 8) (.load 1 0 8)) (.lit 0)).eval
        (EL k m i st.data) = false := hc.2.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self,
      beq_eq_false_iff_ne, hL] at h
    exact rFull hp hsl hpre hR hi (ht.resolve_left h) hm' hpc'

/-- **The rehash loop**: from `RC 0` at the head, `RC n` at 93. -/
theorem rLoop {k : Nat} (hp : Placed code k) (hsl : Spec (Labels.label slotL) WordMapSlot.Pre WordMapSlot.Post)
    {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {st : MachineState} (hR : RC m Q 0 st.data)
    (hpc : st.pc = Host.addrOf (k + 65)) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 93) ∧ RC m Q (nOf m) st'.data) st :=
  Sym.loop (fun f st => ∃ i, f = nOf m - i ∧ st.pc = Host.addrOf (k + 65) ∧ RC m Q i st.data)
    (fun f st ⟨i, hf, hpc, hR⟩ => X86.Eventually.bind (rHead hp hpre hR hpc) fun st' h => by
      rcases h with h | ⟨hpc', hi, hR'⟩
      · exact .done _ (.inl h)
      · exact X86.Eventually.mono (rOld hp hsl hpre hR' hi hpc') fun st'' ⟨hp'', hR''⟩ =>
          .inr ⟨nOf m - (i + 1), by omega, i + 1, rfl, hp'', hR''⟩) ⟨0, rfl, hpc, hR⟩

end

end

end X86.Pilot.GetOrInsert
