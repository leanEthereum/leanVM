module

public import X86.Pilot.NC18Turn

/-!
# `build_leaves`' pool task: a call to `leaves`

`leavesCall`: a call to `Formula::leaves` for formula `f` at row `z`, `leaves`' output in the frame: its precondition
from `Pre.lv` across the task's changes (`NC18Leaves.Same`), its eight leaves `vm`'s, the frame and the task's words
kept. `dispStep`: the formula found, a call for a block of eight rows or more (to `After1`), else the lanes (`Lane`).
-/

namespace X86.Pilot.NC18Call

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry
open X86.Pilot.NC18Row X86.Pilot.NC18Search X86.Pilot.NC18Turn X86.Cfg

@[expose] public section

variable [XHostV]

/-- Back from the row's call: its leaves at 40. -/
structure After1 (k : Nat) (m : MachineData) (r : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 65)
  fx : Fix m r st.data
  r15 : reg st.data .r15 = reg m .rdx
  lv : ∀ e < 8, ∀ c < 2, word st.data.dmem (B m + BitVec.ofNat 64 (40 + 16 * e + 8 * c)) = rowW m r e c

/-- Lane `j`'s head: lanes `0..j` in their slots. -/
structure Lane (k : Nat) (m : MachineData) (r j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 68)
  fx : Fix m r st.data
  j8 : j < 8
  r15 : reg st.data .r15 = BitVec.ofNat 64 j
  rbp : reg st.data .rbp = BitVec.ofNat 64 (8 * r)
  small : size m (fi m (8 * r)) < 8
  slots : ∀ l < j, ∀ c < 2, word st.data.dmem (B m + BitVec.ofNat 64 (176 + 16 * l + 8 * c)) = rowW m r l c

/-! ## The call -/

theorem b40 {m : MachineData} (hpre : Pre m) : B m + BitVec.ofNat 64 40 = rspOf m - BitVec.ofNat 64 312 := by
  have h0 := hpre.kLo
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by rw [bN h0]; have := (rspOf m).isLt; omega), bN h0, toNat_below (by omega)]
  omega

theorem tK {m : MachineData} (hpre : Pre m) : B m - BitVec.ofNat 64 1104 = K m := by
  have h0 := hpre.kLo
  apply BitVec.eq_of_toNat_eq
  rw [toNat_below (by rw [bN h0]; omega), bN h0, kN h0]
  omega

omit [XHostV] in
theorem vm_dmem (m : MachineData) (f : Nat) (z : BitVec 64) : (vm m f z).dmem = m.dmem := setRegs_dmem _ _

omit [XHostV] in
theorem vm_df (m : MachineData) (f : Nat) (z : BitVec 64) : (vm m f z).df = m.df := setRegs_df _ _

omit [XHostV] in
/-- `vm`'s registers. -/
theorem vm_reg (m : MachineData) (f : Nat) (z : BitVec 64) :
    reg (vm m f z) .rdi = rspOf m - BitVec.ofNat 64 312 ∧ reg (vm m f z) .rsi = fA m f ∧
      reg (vm m f z) .rdx = colsW m ∧ reg (vm m f z) .rcx = ncolsW m ∧ reg (vm m f z) .r8 = z ∧
      reg (vm m f z) .rsp = rspOf m - BitVec.ofNat 64 352 := by
  unfold vm
  simp only [reg_setRegs, List.find?_cons, List.find?_nil]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The task's words miss `leaves`' output and stack. -/
theorem ws_off {m : MachineData} (hpre : Pre m) :
    ∀ p ∈ ws m, ∀ j < 8, ¬(InRange (B m + BitVec.ofNat 64 40) 128 (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∨
      InRange (B m - BitVec.ofNat 64 1104) 1104 (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)) := by
  intro p hp j hj hx
  obtain ⟨g1, g2, -, -⟩ := geo hpre
  have ho : 16 ≤ p.1 ∧ p.1 + 8 ≤ 360 ∧ (p.1 + 8 ≤ 40 ∨ 168 ≤ p.1) := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have ha : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (B m).toNat + p.1 + j := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  rcases hx with hx | hx
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), ha, toNat_add_ofNat _ _ (by omega)] at hx
    omega
  · rw [tK hpre, inRange_iff (by omega), ha] at hx
    omega

/-- **A call to `leaves`** for formula `f` at row `z`, from the frame with RSP at `B`, its output at `B + 40`. -/
theorem leavesCall {k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m : MachineData}
    (hpre : Pre m) (hlv : Spec (Labels.label leavesL) LeavesModel.Pre LeavesModel.Post)
    (hpc : Stop.Ok env k st (.call leavesL i)) {r : Nat} (hr : r ≤ hiN m) (hcf : CallFrame m (B m) (ws m) st.data)
    (hfr : SameOutside m.dmem st.data.dmem (Xk m r)) {f : Nat} (hf : f < nF m) {z : BitVec 64}
    (hsp : rspOf st.data = B m) (hdi : reg st.data .rdi = B m + BitVec.ofNat 64 40) (hsi : reg st.data .rsi = fA m f)
    (hdx : reg st.data .rdx = colsW m) (hcx : reg st.data .rcx = ncolsW m) (h8 : reg st.data .r8 = z)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = B m + BitVec.ofNat 64 8 →
      CallFrame m (B m) (ws m) st'.data → (∀ q, calleeSaved q = true → reg st'.data q = reg st.data q) →
      SameOutside m.dmem st'.data.dmem (Xk m r) →
      SameOutside st.data.dmem st'.data.dmem (fun q => InRange (B m + BitVec.ofNat 64 40) 128 q ∨
        InRange (B m - BitVec.ofNat 64 1104) 1104 q) →
      (∀ e < 8, ∀ c < 2, word st'.data.dmem (B m + BitVec.ofNat 64 (40 + 16 * e + 8 * c)) =
        LeavesModel.leafW (vm m f z) e c) → Eventually (stepX) R st') :
    Eventually (stepX) R st := by
  obtain ⟨vdi, vsi, vdx, vcx, v8, vsp⟩ := vm_reg m f z
  have hsame : NC18Leaves.Same (vm m f z) st.data (X m) := by
    refine ⟨fun q hq => ?_, ?_, (hpre.lv f hf z).2⟩
    · simp only [NC18Leaves.args, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hdi, vdi, b40 hpre]
      · rw [hsi, vsi]
      · rw [hdx, vdx]
      · rw [hcx, vcx]
      · rw [h8, v8]
      · exact hsp.trans vsp.symm
    · rw [vm_dmem]
      exact hfr.mono fun q h => h.elim (fun h => .inl (h.mono (by decide)))
        fun h => .inr (h.mono (by unfold outN; omega))
  have hP : LeavesModel.Pre st.data := hsame.e_pre (by rw [vm_dmem]; exact hcf.kept)
    (by rw [vm_df]; exact hcf.df) (hpre.lv f hf z).1
  have hT : LeavesModel.T st.data = B m - BitVec.ofNat 64 1104 := by unfold LeavesModel.T; rw [hsp]
  have hO : LeavesModel.outP st.data = B m + BitVec.ofNat 64 40 := hdi
  refine CallFrame.step hcf hpc hlv hP
    (X := fun q => InRange (B m + BitVec.ofNat 64 40) 128 q ∨ InRange (B m - BitVec.ofNat 64 1104) 1104 q)
    (fun d' hq => ⟨by rw [← hT, ← hO]; exact hq.2.1, hq.2.2⟩) (ws_off hpre)
    fun st' hpc' hsp' hq hcf' hcs' => ?_
  obtain ⟨hw, hf', -⟩ := hq
  rw [hT, hO] at hf'
  have hb := (mapB hpre (Kept.refl _)).2
  have hfr' : SameOutside m.dmem st'.data.dmem (Xk m r) := (hfr.trans hf').mono fun q h => h.elim id fun h => by
    refine .inl ?_
    rcases h with h | h
    · exact inK hpre h (by omega)
    · obtain ⟨g1, g2, -, -⟩ := geo hpre
      rw [tK hpre] at h
      exact h.mono (by omega)
  refine cont st' hpc' (by rw [hsp', hsp]) hcf' hcs' hfr' hf' fun e he c hc => ?_
  rw [show 40 + 16 * e + 8 * c = 40 + (16 * e + 8 * c) by omega, add_ofNat_add, ← hO, hw e he c hc]
  exact hsame.e_leafW he hc

end

end X86.Pilot.NC18Call
