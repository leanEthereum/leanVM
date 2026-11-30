module

public import X86.Pilot.NewCall0XChSteps9
import all X86.Pilot.NewCall0XChW

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop, the digit scan

`t247`: chain `j`'s digit at 896 against the round: none left (292), not running (the next), or the first running
(`malloc(32)` for the vector).
-/

namespace X86.Pilot.NewCall0XChSteps10

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0XChModel X86.Pilot.NewCall0XChCuts
  X86.Pilot.NewCall0XChComp X86.Pilot.NewCall0XChKit X86.Pilot.NewCall0XChW X86.Pilot.NewCall0XChAl
  X86.Pilot.NewCall0XChKit3 X86.Pilot.NewCall0XChKit4 X86.Pilot.PushKit X86.Pilot.STHPush
  X86.Pilot.NewCall0XChSteps5 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XChKit6

@[expose] public section

theorem dg_lt4 (m : MachineData) (i c : Nat) : dg m i c < 4 := by
  unfold dg WotsCodeword.digit
  rw [BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- Chain `j`'s digit (below 4) against round `f` (below 3), as the walk's byte comparison. -/
theorem cmp8 {a f : Nat} (ha : a < 4) (hf : f < 3) :
    (BitVec.ult (low .W8 (BitVec.ofNat 64 a)) (low .W8 (BitVec.ofNat 64 f)) = false ∧
      ¬low .W8 (BitVec.ofNat 64 a) = low .W8 (BitVec.ofNat 64 f)) ↔ f < a := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show f = 0 ∨ f = 1 ∨ f = 2 by omega) with rfl | rfl | rfl <;> decide

theorem cmp8' {a f : Nat} (ha : a < 4) (hf : f < 3) :
    ((!BitVec.ult (low .W8 (BitVec.ofNat 64 a)) (low .W8 (BitVec.ofNat 64 f)) &&
      !low .W8 (BitVec.ofNat 64 a) == low .W8 (BitVec.ofNat 64 f)) = false) ↔ a ≤ f := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show f = 0 ∨ f = 1 ∨ f = 2 by omega) with rfl | rfl | rfl <;> decide

variable [AllocModel] [XHost]

/-- **A digit** (247 to 247, 292 or 256). -/
theorem t247 {k : Nat} (hp : Placed code k) (hmal : Spec (Labels.label "malloc") MallocPre (Success MallocPost)) :
    T247 k := by
  intro m hpre _ i d0 ⟨f, j⟩ st _ hX
  dsimp only at hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hB := hX.yb.xh.xb
  obtain ⟨hmR, -⟩ := mapR hpre hB.cf.kept
  have hle := hX.le
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 256)).toBitVec
  have hwf : E.WF := env0 hpre hB.cf.kept _
  have hm : Match E I247 st.data := by
    have h0 : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 4)
      (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withBound ?_
    show (st.data.regs.get64 .r13).toNat < 59
    rw [hX.r13, BitVec.toNat_ofNat, show Width.W64.bits = 64 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  have hr13 : (E.regs .r13).toNat = j := by
    show (st.data.regs.get64 .r13).toNat = j
    rw [hX.r13, BitVec.toNat_ofNat, show Width.W64.bits = 64 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hbyte : j < 58 → E.load 0 (912 + (E.regs .r13).toNat) 1 = BitVec.ofNat 64 (dg m i j) := fun hj => by
    have hd4 := dg_lt4 m i j
    rw [hr13, NewCall0XKit2.load1, Env.base_eq (b := R m) (n := 3392) rfl,
      show 912 + j = 16 + 896 + j by omega, ← sp_add]
    show BitVec.ofNat 64 ((st.data.dmem.get? (SP m + BitVec.ofNat 64 896 + BitVec.ofNat 64 j)).getD 0).toNat = _
    rw [hX.yb.cw2 j hj]
    show BitVec.ofNat 64 (UInt8.ofNat (WotsCodeword.digit _ (0 + j))).toNat = _
    have hd4' : WotsCodeword.digit (dgB m.dmem (xT m i)) j < 4 := hd4
    rw [Nat.zero_add, UInt8.toNat_ofNat_of_lt' (by unfold UInt8.size; omega)]
    rfl
  ok_split w247_ok with kp0 r140 sp0 mem0 rg0 kp1 r141 r131 sp1 mem1 rg1 kp2 r142 r132 di2 sp2 ra2 ww2 rg2
  walk_open0 hp w247 hwf hX.pc hm as st1 hm1 hc1 hpc1
  · walk_conds at hc1
    change st.data.regs.get64 .r13 = 58#64 at hc1
    have hj : j = 58 := by
      have := congrArg BitVec.toNat (hX.r13.symm.trans hc1)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    subst hj
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    have hr : ∀ q ∈ [Reg64.rax, .rbx, .rbp, .r12, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 kp0 hq
    exact .done _ (.inr (.inl ⟨hpc1, yb_dmem hX.yb he hm1.df hsp, by rw [he]; exact hX.ends,
      by rw [he]; exact hX.f48, (hr .rbx (by simp)).trans hX.rbx, (reg_of hm1 r140).trans hX.r13,
      (hr .rax (by simp)).trans hX.rax, hX.scan⟩))
  · walk_conds at hc1
    have hj : j ≠ 58 := fun e => hc1.2 (by
      show st.data.regs.get64 .r13 = _
      rw [hX.r13, e])
    have hlt : f < dg m i j := by
      have h1 := hc1.1
      rw [hbyte (by omega), show E.regs .rbx = BitVec.ofNat 64 f from hX.rbx] at h1
      exact (cmp8 (dg_lt4 m i j) hX.yb.lt).mp h1
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem1
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp1).trans (eval_ptr rfl 16)
    have hr : ∀ q ∈ [Reg64.rax, .rbx, .rbp, .r12, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 kp1 hq
    refine .done _ (.inl ⟨hpc1, yb_dmem hX.yb he hm1.df hsp, by rw [he]; exact hX.ends,
      by rw [he]; exact hX.f48, (hr .rbx (by simp)).trans hX.rbx, ?_, (hr .rax (by simp)).trans hX.rax,
      by omega, fun c hc => ?_⟩)
    · rw [reg_of hm1 r131]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 1) = _
      rw [hX.r13]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add]
    · rcases Nat.lt_or_ge c j with h | h
      · exact hX.scan c h
      · rw [show c = j by omega]
        exact hlt
  · walk_conds at hc1
    have hj : j ≠ 58 := fun e => hc1.2 (by
      show st.data.regs.get64 .r13 = _
      rw [hX.r13, e])
    have hd : dg m i j ≤ f := by
      have h1 := hc1.1
      rw [hbyte (by omega), show E.regs .rbx = BitVec.ofNat 64 f from hX.rbx] at h1
      exact (cmp8' (dg_lt4 m i j) hX.yb.lt).mp h1
    have hf1 := frR hm1 hwf ww2 (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hsv : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 kp2 hq
    refine mc_call hmal hpre hB (lim := [(0, 8, 16)]) (by decide) hf1 hk1 hm1.df
      ((reg_of hm1 sp2).trans (eval_ptr rfl 8)) (n := 32) (by decide) (by decide) (reg_of hm1 di2) hpc1
      fun st2 hpc2 hB2 hcs hFB hnz hfa hlv hk2 hfr hfo' => ?_
    have c1 := chg_walk hpre hB hf1 hk1 (by decide)
    have c := chg_trans c1 (chg_alloc hpre hB (by decide) (s := stack) (by omega) hfa hlv hk2 hfr)
    have hfo := fo_call hpre hB hk1 hfa (s := stack)
    have hkf : ∀ {o n : Nat}, keepB [(0, 8, 16)] o n = true → KF m _ o n := fun h =>
      kf_or (kf_walk h) (kf_out hfo (keepB_of h).1)
    have hyk := yk_or (yk_walk (m := m) (lim := [(0, 8, 16)]) (by decide)) (yk_out hfo)
    obtain ⟨hH2, hb2⟩ := hat_chg hpre hX.yb c hyk fun x hx => absurd hx (by simp)
    refine .done _ (.inr (.inr ⟨hpc2, yb_chg hpre hX.yb hB2 hH2 c.sf hyk hX.yb.lt,
      kf_ds hpre c.sf (hkf (o := 1216) (n := 16 * 58) (by decide)) hX.ends,
      (kf_word hpre c.sf (hkf (by decide))).trans hX.f48,
      (hcs .rbx rfl).trans ((hsv .rbx (by simp)).trans hX.rbx), ?_,
      (hcs .r14 rfl).trans ((reg_of hm1 r142).trans hX.r13), by omega, hd, hX.scan, hnz,
      ob_new hX.yb hFB hfa hk1 hb2⟩))
    refine (hcs .r13 rfl).trans ((reg_of hm1 r132).trans ?_)
    show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 1) = _
    rw [hX.r13]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]

end

end X86.Pilot.NewCall0XChSteps10
