module

public import X86.Pilot.NC7Inv1
public import X86.Pilot.NC7Walks
public import X86.Cfg.Tac
public meta import X86.Code.F.New_call_d2ffa4e2
public meta import X86.Pilot.NC7Walks
public meta import X86.Sym

/-!
# `New_call_7`'s frame places and its exit

The frame's base and the windows' as numbers (`geo`), the frame data memory (`mapG`), and the exit (593): the
pushes popped, the return, the slots done.
-/

namespace X86.Pilot.NC7Steps1

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks X86.Pilot.NC7Inv1

@[expose] public section

/-! The exit walk again, its pops decided. -/

/-- The saves popped from their words. -/
def pops : List (Reg64 × Nat) :=
  [(.rbx, 41664), (.r12, 41672), (.r13, 41680), (.r14, 41688), (.r15, 41696), (.rbp, 41704)]

variable [XHostV] [AllocModel]

theorem geo {m : MachineData} (h : Pre m) :
    (G m).toNat = (rspOf m).toNat - 41712 ∧ (WB m).toNat = (rspOf m).toNat - (WIN + 41712) := by
  have := h.sp
  exact ⟨toNat_below (by omega), toNat_below (by omega)⟩

/-- The frame data memory, kept. -/
theorem mapG {m : MachineData} (h : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (G m) 41720 ∧ NoWrap (G m) 41720 := by
  obtain ⟨hg, hw⟩ := geo h
  have hn := h.fNw
  have hs := h.sp
  unfold NoWrap at hn
  have e : (rspOf m).toNat - (WIN + 41712) + (WIN + 41720) = (rspOf m).toNat - 41712 + 41720 := by omega
  rw [hw, e] at hn
  have h1 : (WB m).toNat ≤ (G m).toNat := by rw [hg, hw]; omega
  have h2 : (G m).toNat + 41720 ≤ (WB m).toNat + (WIN + 41720) := by rw [hg, hw, e]; exact Nat.le_refl _
  refine ⟨(mapped_sub h.fMap h.fNw h1 h2).of_kept hk, ?_⟩
  unfold NoWrap
  rw [hg]
  exact hn

omit [XHostV] [AllocModel] in
theorem g_ret (m : MachineData) : G m + BitVec.ofNat 64 41720 = rspOf m + 8#64 := by
  unfold G
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHostV] [AllocModel] in
/-- A frame keeping some words keeps fewer. -/
theorem cf_sub {m0 d : MachineData} {B : BitVec 64} {ws ws' : List (Nat × BitVec 64)} (h : CallFrame m0 B ws d)
    (hs : ∀ p ∈ ws', p ∈ ws) : CallFrame m0 B ws' d :=
  ⟨fun p hp => h.words p (hs p hp), h.df, h.kept⟩

/-- The exit (593): the range's slots done, the saves and the return address in the frame. -/
structure X593 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 593)
  cf : CallFrame m (G m) (wsX m) st.data
  rsp : rspOf st.data = G m + BitVec.ofNat 64 8
  done : ∀ g, sOf m ≤ g → g < eOf m → Done m g st.data.dmem
  frame : SameOutside m.dmem st.data.dmem (XT m (eOf m))

/-- The contract's end. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

end

end X86.Pilot.NC7Steps1
