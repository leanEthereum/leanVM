module

public import X86.Pilot.ProjFin
public meta import X86.Code.F.Project_97fe86b2
public meta import X86.Sym

/-!
# `Terms::project`: the last free and the return

`w160`: no tasks (the array's capacity zero), the epilogue and the return; else `free(parts)` and `w165`, the
epilogue and the return (`step160`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Project_97fe86b2 X86.Pilot.ProjWalks
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)

@[expose] public section

theorem cs_pop {q : Reg64} (hq : calleeSaved q = true) : q ∈ popL.map Prod.fst := by
  cases q <;> simp_all [calleeSaved, popL]

theorem mem8 {m : MachineData} {c q : BitVec 64} : (8, BitVec.ofNat 64 (tot m)) ∈ ws5 m c q := by
  simp [ws5, ws4]

theorem memR {m : MachineData} {c q : BitVec 64} : (160, word m.dmem (rspOf m)) ∈ ws5 m c q := by
  simp [ws5, ws4, ws3, ws2, ws1, ws0, wsS]

theorem b168 (m : MachineData) : B m + BitVec.ofNat 64 168 = rspOf m + 8#64 := by
  rw [show (168 : Nat) = 160 + 8 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc, b160]

theorem popW {m : MachineData} {c q : BitVec 64} {d : DataMem} (hw : WordsAt d (B m) (ws5 m c q)) :
    ∀ x ∈ popL, x.2 + 8 ≤ 168 ∧ word d (B m + BitVec.ofNat 64 x.2) = m.regs.get64 x.1 := by
  intro x hx
  simp only [popL, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, hw (112, reg m .rbx) (by simp [ws5, ws4, ws3, ws2, ws1, ws0, wsS])⟩
  · exact ⟨by decide, hw (120, reg m .r12) (by simp [ws5, ws4, ws3, ws2, ws1, ws0, wsS])⟩
  · exact ⟨by decide, hw (128, reg m .r13) (by simp [ws5, ws4, ws3, ws2, ws1, ws0, wsS])⟩
  · exact ⟨by decide, hw (136, reg m .r14) (by simp [ws5, ws4, ws3, ws2, ws1, ws0, wsS])⟩
  · exact ⟨by decide, hw (144, reg m .r15) (by simp [ws5, ws4, ws3, ws2, ws1, ws0, wsS])⟩
  · exact ⟨by decide, hw (152, reg m .rbp) (by simp [ws5, ws4, ws3, ws2, ws1, ws0, wsS])⟩

section
variable [AllocModel] [XHostV]

end

end

end X86.Pilot.Proj
