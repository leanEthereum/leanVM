module

public import X86.Pilot.PWitKit

/-!
# `put_witness`: the search's facts carried

`SR.keep`, `Fr.keep`, `SM.keep`: the search's registers, the frame and the memory through a walk that keeps them.
`ent_rd`: stream `i'` (at most the one found) is a place read; `ent_nat`: its place as a number.
-/

namespace X86.Pilot.PWit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Pilot.Put X86.Pilot.PBits X86.Pilot.PWitWalks

@[expose] public section

section
variable {m : MachineData}

theorem SR.keep {st st' : MachineState} (h : SR m st)
    (h1 : st'.data.regs.get64 .rax = st.data.regs.get64 .rax) (h2 : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (h3 : st'.data.regs.get64 .r8 = st.data.regs.get64 .r8) (h4 : st'.data.regs.get64 .r9 = st.data.regs.get64 .r9)
    (h5 : st'.data.regs.get64 .r10 = st.data.regs.get64 .r10)
    (h6 : st'.data.regs.get64 .r12 = st.data.regs.get64 .r12)
    (h7 : st'.data.regs.get64 .r13 = st.data.regs.get64 .r13)
    (h8 : st'.data.regs.get64 .r14 = st.data.regs.get64 .r14)
    (h9 : st'.data.regs.get64 .r15 = st.data.regs.get64 .r15) : SR m st' :=
  ⟨h1.trans h.rax, h2.trans h.rbx, h3.trans h.r8, h4.trans h.r9, h5.trans h.r10, h6.trans h.r12, h7.trans h.r13,
    h8.trans h.r14, h9.trans h.r15⟩

theorem Fr.keep {st st' : MachineState} (h : Fr m st) (h1 : rspOf st'.data = B m + BitVec.ofNat 64 8)
    (h2 : st'.data.dmem = st.data.dmem) (h3 : st'.data.df = st.data.df) : Fr m st' :=
  ⟨h1, by rw [h2]; exact h.words, h3.trans h.df⟩

end

variable [AllocModel] {m : MachineData}

theorem SM.keep {st st' : MachineState} (h : SM m st) (h2 : st'.data.dmem = st.data.dmem) : SM m st' :=
  ⟨by rw [h2]; exact h.fr, by rw [h2]; exact h.kp⟩

/-- Stream `i'`'s place as a number. -/
theorem ent_nat {i i' : Nat} (hfi : Fits m i) (hi : i' ≤ i) :
    (ent m i').toNat = (wP m).toNat + 48 * i' ∧ (wP m).toNat + 48 * (wL m).toNat ≤ 2 ^ 64 ∧ i < (wL m).toNat := by
  have hw := hfi.wit.2.1
  have hlt := hfi.found.1
  unfold NoWrap at hw
  exact ⟨toNat_add_ofNat _ _ (by omega_only [hw, hlt, hi]), hw, hlt⟩

/-- **Stream `i'` is a place read.** -/
theorem ent_rd {i i' : Nat} (hfi : Fits m i) (hi : i' ≤ i) : Rd m (ent m i') 48 := by
  obtain ⟨e, hw, hlt⟩ := ent_nat hfi hi
  exact rd_sub hfi.wit (by omega_only [e]) (by omega_only [e, hw, hlt, hi])

end

end X86.Pilot.PWit
