module

public import X86.Pilot.NewCall0XChSteps5
import all X86.Pilot.NewCall0XChW

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop, the inputs' vector

`t355`: the inputs' vector (empty, its block the one `__rust_alloc` returned) at 96, the tweak byte `1 + 32 f`.
-/

namespace X86.Pilot.NewCall0XChSteps6

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0XChModel X86.Pilot.NewCall0XChCuts
  X86.Pilot.NewCall0XChComp X86.Pilot.NewCall0XChKit X86.Pilot.NewCall0XChW X86.Pilot.NewCall0XChAl
  X86.Pilot.NewCall0XChKit3 X86.Pilot.NewCall0XChKit4 X86.Pilot.PushKit X86.Pilot.STHPush
  X86.Pilot.NewCall0XChSteps5 X86.Pilot.NewCall0XKit4

@[expose] public section

variable [AllocModel] [XHost]

omit [AllocModel] [XHost] in
/-- The tweak byte of round `f`. -/
theorem tweak {f : Nat} (hf : f < 3) :
    BinOp.apply .merge .W8 (BinOp.apply .merge .W8 (BitVec.ofNat 64 f)
      (BinOp.apply .shl .W8 (BitVec.ofNat 64 f) (BitVec.ofNat 64 5)))
      (BinOp.apply .add .W8 (BinOp.apply .merge .W8 (BitVec.ofNat 64 f)
        (BinOp.apply .shl .W8 (BitVec.ofNat 64 f) (BitVec.ofNat 64 5))) (BitVec.ofNat 64 1)) =
      BitVec.ofNat 64 (1 + 32 * f) := by
  rcases (show f = 0 ∨ f = 1 ∨ f = 2 by omega) with rfl | rfl | rfl <;> decide

/-- **The inputs' vector** (355 to 425). -/
theorem t355 {k : Nat} (hp : Placed code k) : T355 k := by
  intro m hpre _ i d0 f st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hB := hX.yb.xh.xb
  obtain ⟨hmR, -⟩ := mapR hpre hB.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hB.cf.kept 0
  have hm : Match E F0 st.data := by
    have h0 : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have hn0 : nR m i f ≠ 0 := fun h => hX.ne (List.eq_nil_of_length_eq_zero h)
  have hn58 := nR_le m i f
  ok_split w355_ok with kp0 ax0 cx0 r150 r130 bx0 sp0 m720 m1120 m1200 m1280 ww0 rg0
  walk_open hp w355 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hf1 := frR hm1 hwf ww0 (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    have c1 := chg_walk hpre hB hf1 hk1 (by decide)
    have hyk := yk_walk (m := m) (lim := [(0, 72, 80), (0, 112, 136)]) (by decide)
    obtain ⟨hH1, hb1⟩ := hat_chg hpre hX.yb c1 hyk fun x hx => absurd hx (by simp)
    have hB1 := xb_walk hpre hB hm1 hwf ww0 rfl (by decide) hsp
    have hkf : ∀ {o n : Nat}, keepB [(0, 72, 80), (0, 112, 136)] o n = true → KF m _ o n := fun h => kf_walk h
    have h32 := kf_word hpre hf1 (hkf (o := 32) (by decide))
    have h40 := kf_word hpre hf1 (hkf (o := 40) (by decide))
    have hr : ∀ q ∈ [Reg64.rbp, .r12, .r14], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 kp0 hq
    obtain ⟨hO, -⟩ := c1.ob hX.blk hb1 fun x hx => absurd hx (by simp)
    have hcw : word st1.data.dmem (SP m + BitVec.ofNat 64 96) = BitVec.ofNat 64 (64 * nR m i f) := by
      rw [sp_r, hm1.word hwf (r := 0) (o := 16 + 96) (sz := 3392) (by rw [rg0]; rfl) rfl (by omega), m1120]
      exact hX.rbp
    have hcap : capAt st1.data.dmem (SP m + BitVec.ofNat 64 96) = 64 * nR m i f := by
      unfold capAt
      rw [hcw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hpw : ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 96) = st.data.regs.get64 .rax := by
      unfold ptrAt
      rw [sp_add, hm1.word hwf (r := 0) (o := 16 + 96 + 8) (sz := 3392) (by rw [rg0]; rfl) rfl (by omega), m1200]
      rfl
    have hlw : lenAt st1.data.dmem (SP m + BitVec.ofNat 64 96) = 0 := by
      unfold lenAt
      rw [sp_add, hm1.word hwf (r := 0) (o := 16 + 96 + 16) (sz := 3392) (by rw [rg0]; rfl) rfl (by omega), m1280]
      rfl
    have hFB := hO.1
    have hM : Mapped d0 (SP m + BitVec.ofNat 64 96) 24 := fun j hj => by
      rw [sp_add]
      exact fr_d0 hpre hB (by rw [r_off hpre (by omega)]; omega) (by rw [r_off hpre (by omega)]; omega)
    have hdat : datB m i f 0 = [] := by simp [datB]
    have hpR : pR m st1.data.dmem = pR m st.data.dmem := h32
    have hcR : cR m st1.data.dmem = cR m st.data.dmem := by unfold cR; rw [h40]
    refine .done _ ⟨hpc1, ⟨yb_chg hpre hX.yb hB1 hH1 hf1 hyk hX.yb.lt,
      (kf_word hpre hf1 (hkf (by decide))).trans hX.f48, ?_, hX.ne, rb_chg c1 hX.rb h32 h40 hb1
      fun x hx => absurd hx (by simp)⟩, by rw [hr .r14 (by simp)]; exact hX.r14,
      kf_ds hpre hf1 (hkf (o := 1216) (n := 16 * 58) (by decide)) hX.ends, by omega,
      ?_, ?_, ?_, ⟨⟨by rw [hlw]; omega, by rw [hcap]; omega, fun _ => ⟨by rw [hpw]; exact hX.nz, ?_, ?_, ?_, ?_, ?_⟩⟩,
      by rw [hlw, hdat]; rfl, by rw [hcap]; omega, by rw [hpw, hcap, Nat.mul_one]; exact hO, ?_,
      by rw [hdat]; rfl⟩⟩
    · rw [reg_of hm1 r130]
      show BinOp.apply .add .W64 (E.load 0 48 8) (BinOp.apply .mul .W64 (st.data.regs.get64 .r15)
        (BitVec.ofNat 64 8)) = _
      rw [load_eq (r := 0) rfl hmR (by decide), ← sp_r m 32, hX.r15, hpR]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_mul, Nat.mul_comm]
    · rw [reg_of hm1 bx0]
      show BinOp.apply .merge .W8 (BinOp.apply .merge .W8 (st.data.regs.get64 .rbx)
        (BinOp.apply .shl .W8 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 5)))
        (BinOp.apply .add .W8 (BinOp.apply .merge .W8 (st.data.regs.get64 .rbx)
          (BinOp.apply .shl .W8 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 5))) (BitVec.ofNat 64 1)) = _
      rw [hX.rbx]
      exact tweak hX.yb.lt
    · rw [reg_of hm1 r150]
      show E.load 0 48 8 = _
      rw [load_eq (r := 0) rfl hmR (by decide), ← sp_r m 32, Nat.mul_zero]
      exact hpR.symm.trans (BitVec.add_zero _).symm
    · rw [hr .r12 (by simp), hX.r12, Nat.sub_zero]
    · rw [hpw, hcap, Nat.mul_one]
      exact hFB.lv
    · rw [hpw, hcap, Nat.mul_one]
      exact hFB.map
    · rw [hpw, hcap, Nat.mul_one]
      exact hFB.nw
    · rw [hpw, hcap, Nat.mul_one]
      exact hFB.rg
    · rw [hpw, hcap, Nat.mul_one]
      exact apart_fresh hFB.pos (by decide) hFB.nw hFB.fresh hM
    · rw [hpw, hcap, Nat.mul_one, hpR, hcR]
      exact hX.sep
  · walk_conds at hc1
    have := hX.r14
    rw [show st.data.regs.get64 .r14 = 58#64 from hc1.1] at this
    exact absurd this (by decide)
  · walk_conds at hc1
    exact absurd hc1 (NewCall0XChKit2.and_self_ne hX.nz)

end

end X86.Pilot.NewCall0XChSteps6
