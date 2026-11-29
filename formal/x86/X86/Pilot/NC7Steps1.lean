module

public import X86.Pilot.NC7Inv1
public import X86.Pilot.NC7Walks
public import X86.Cfg.Tac
public meta import X86.Code.F.New_call_7
public meta import X86.Pilot.NC7Walks
public meta import X86.Sym

/-!
# `New_call_7`'s frame places and its exit

The frame's base and the windows' as numbers (`geo`), the frame data memory (`mapG`), and the exit (593): the
pushes popped, the return, the slots done.
-/

namespace X86.Pilot.NC7Steps1

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Inv1

@[expose] public section

/-! The exit walk again, its pops decided. -/

sym_walk zX := run code jumps [] 593 SF

/-- The saves popped from their words. -/
def pops : List (Reg64 × Nat) :=
  [(.rbx, 41664), (.r12, 41672), (.r13, 41680), (.r14, 41688), (.r15, 41696), (.rbp, 41704)]

theorem zX_0 : (zX.S0.reg .rsp == some (.ptr 0 41720) && popsOk zX.S0 0 pops && zX.S0.mem == []) = true := by
  decide +kernel

variable [Host] [AllocModel]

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

omit [Host] [AllocModel] in
theorem g_ret (m : MachineData) : G m + BitVec.ofNat 64 41720 = rspOf m + 8#64 := by
  unfold G
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [Host] [AllocModel] in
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

/-- **The exit**: the pushes popped, the return. -/
theorem exit {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hX : X593 k m st) : Eventually (step1 Host.exe) (Ret m) st := by
  have hcf := hX.cf
  obtain ⟨hmG, hnG⟩ := mapG hpre hcf.kept
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [hX.rsp]
  ok_split zX_0 with hsp hpop hmem
  walk_leaves hp zX hwf hX.pc hm [] as st' hm' hc hpc'
  refine .done _ ?_
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  refine ⟨exit_ret (r := 0) rfl hmG (o := 41712) (by decide) (hcf.word_at (by simp [wsX])) hpc',
    exit_rsp hm' rfl hsp (k := 41720) (g_ret m), fun g h1 h2 => hd ▸ hX.done g h1 h2, hd ▸ hX.frame,
    exit_saved hm' rfl hmG hpop (fun p hp => ?_) (fun q hq hn => ?_), hd ▸ hcf.kept, hm'.df.trans hcf.df⟩
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by decide, hcf.word_at (by simp [wsX])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pops]) hn

end

end X86.Pilot.NC7Steps1
