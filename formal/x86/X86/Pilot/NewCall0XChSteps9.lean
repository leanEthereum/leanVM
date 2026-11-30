module

public import X86.Pilot.NewCall0XChSteps8
public import X86.Pilot.NewCall0XChKit6
import all X86.Pilot.NewCall0XChW

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop, the running chains' vector

`t256`: the vector `[j]` at 2240 in `malloc`'s block (its first running chain).
-/

namespace X86.Pilot.NewCall0XChSteps9

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0XChModel X86.Pilot.NewCall0XChCuts
  X86.Pilot.NewCall0XChComp X86.Pilot.NewCall0XChKit X86.Pilot.NewCall0XChW X86.Pilot.NewCall0XChAl
  X86.Pilot.NewCall0XChKit3 X86.Pilot.NewCall0XChKit4 X86.Pilot.PushKit X86.Pilot.STHPush
  X86.Pilot.NewCall0XChSteps5 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XChKit6

@[expose] public section

variable [AllocModel] [XHost]

/-- **The running chains' vector** (256 to 268). -/
theorem t256 {k : Nat} (hp : Placed code k) : T256 k := by
  intro m hpre _ i d0 ⟨f, j⟩ st _ hX
  dsimp only at hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hB := hX.yb.xh.xb
  have hF := hX.blk.1
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rax, 32)] (fun _ => 0) 0
  have hwf : E.WF := env1 hpre hB hF (o := 0) rfl (by decide) (by decide) _ _
  have hm : Match E I256 st.data := by
    have h0 : Match E (init [3392, 32] [(.rax, .ptr 1 0), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨(BitVec.add_zero _).symm.trans (eval_ptr rfl 0).symm,
        hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w256_ok with kp1 ax1 cx1 r121 r151 sp1 m2256 m2264 m2272 m10 ww1 rg1
  walk_open0 hp w256 hwf hX.pc hm as st1 hm1 hc1 hpc1
  · walk_conds at hc1
    rw [BitVec.and_self, Env.base_eq (b := st.data.regs.get64 .rax) (n := 32) rfl,
      show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero] at hc1
    exact absurd hc1 hX.nz
  · have hf1 := fr1 hm1 hwf (lim0 := [(0, 2256, 2280)]) (lim1 := [(1, 0, 8)]) ww1 (by decide) (by decide) hF.nw
    have hk1 := hm1.kept hwf
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp1).trans (eval_ptr rfl 16)
    have c1 := chg_blk hpre hB hF hf1 hk1 (by decide)
    have hyk := yk_or (yk_walk (m := m) (lim := [(0, 2256, 2280)]) (by decide))
      (yk_out (Y := fun q => InRange (st.data.regs.get64 .rax) 32 q) fun q hq => by
        have := fresh_out hpre hB hF.fresh hq; omega)
    obtain ⟨hH1, hb1⟩ := hat_chg hpre hX.yb c1 hyk (hb_apart fun x hx => by
      simp only [List.mem_singleton] at hx
      subst hx
      exact hX.blk)
    obtain ⟨hB1, hlv1⟩ := xb_blk hpre hB (by decide) hF hf1 hk1 hm1.df hsp
    have hkf : ∀ {o n : Nat}, keepB [(0, 2256, 2280)] o n = true → KF m _ o n := fun h =>
      kf_or (kf_walk h) (kf_out (Y := fun q => InRange (st.data.regs.get64 .rax) 32 q)
        (fun q hq => by have := fresh_out hpre hB hF.fresh hq; omega) (keepB_of h).1)
    have hr : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r14], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 kp1 hq
    have hF1 : FB d0 st1.data.dmem (st.data.regs.get64 .rax) 32 := fbKeep hF hk1 (by rw [hlv1])
    have hO1 : OB m i d0 st1.data.dmem (st.data.regs.get64 .rax) 32 := ⟨hF1, by rw [hb1]; exact hX.blk.2⟩
    have hrun : runJ m i f (j + 1) = [j] := by
      rw [runJ_succ, runJ_nil hX.scan]
      simp only [hX.hd, ite_true]
      rfl
    have hcap : word st1.data.dmem (SP m + BitVec.ofNat 64 2240) = BitVec.ofNat 64 4 := by
      rw [sp_r, hm1.word hwf (r := 0) (o := 16 + 2240) (sz := 3392) (by rw [rg1]; rfl) rfl (by omega), m2256]
      rfl
    have hptr : ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 2240) = st.data.regs.get64 .rax := by
      unfold ptrAt
      rw [sp_add, hm1.word hwf (r := 0) (o := 16 + 2240 + 8) (sz := 3392) (by rw [rg1]; rfl) rfl (by omega), m2264]
      exact (eval_ptr rfl 0).trans (BitVec.add_zero _)
    have hlen : lenAt st1.data.dmem (SP m + BitVec.ofNat 64 2240) = 1 := by
      unfold lenAt
      rw [sp_add, hm1.word hwf (r := 0) (o := 16 + 2240 + 16) (sz := 3392) (by rw [rg1]; rfl) rfl (by omega), m2272]
      rfl
    have hc4 : capAt st1.data.dmem (SP m + BitVec.ofNat 64 2240) = 4 := by unfold capAt; rw [hcap]; rfl
    have hM : Mapped d0 (SP m + BitVec.ofNat 64 2240) 24 := fun t ht => by
      rw [sp_add]
      exact fr_d0 hpre hB (by rw [r_off hpre (by omega)]; omega) (by rw [r_off hpre (by omega)]; omega)
    have hlt := hX.lt
    have hr14 : (st1.data.regs.get64 .r14).toNat < 58 := by
      rw [hr .r14 (by simp), hX.r14, BitVec.toNat_ofNat, show Width.W64.bits = 64 from rfl,
        Nat.mod_eq_of_lt (by omega)]
      omega
    refine .done _ ⟨hpc1, yb_chg hpre hX.yb hB1 hH1 hf1 hyk hX.yb.lt,
      kf_ds hpre hf1 (hkf (o := 1216) (n := 16 * 58) (by decide)) hX.ends,
      (kf_word hpre hf1 (hkf (by decide))).trans hX.f48, (hr .rbx (by simp)).trans hX.rbx,
      (hr .r13 (by simp)).trans hX.r13, hr14, ?_,
      by rw [reg_of hm1 r151, hrun]; rfl, by rw [reg_of hm1 r121, hrun]; rfl,
      by rw [reg_of hm1 ax1, hptr]; exact (eval_ptr rfl 0).trans (BitVec.add_zero _), by omega,
      by rw [hrun]; simp, ⟨⟨by rw [hlen, hc4]; omega, by rw [hc4]; omega, fun _ => ⟨by rw [hptr]; exact hX.nz,
        by rw [hptr, hc4]; exact hF1.lv, by rw [hptr, hc4]; exact hF1.map, by rw [hptr, hc4]; exact hF1.nw,
        by rw [hptr, hc4]; exact hF1.rg,
        by rw [hptr, hc4]; exact apart_fresh hF1.pos (by decide) hF1.nw hF1.fresh hM⟩⟩,
      by rw [hlen, hrun]; rfl, by rw [hc4]; omega, by rw [hptr, hc4]; exact hO1, ?_⟩⟩
    · rw [reg_of hm1 cx1]
      show (if (!CmpOp.apply .ult .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 59)) = true then
        st.data.regs.get64 .r13 else BitVec.ofNat 64 58) = _
      rw [hX.r13, ult_lit (by omega) (by decide)]
      rfl
    · intro t ht
      rw [hrun] at ht
      simp only [List.length_singleton, Nat.lt_one_iff] at ht
      subst ht
      rw [hptr, hrun]
      rw [show (8 * 0 : Nat) = 0 from rfl,
        hm1.word hwf (r := 1) (o := 0) (sz := 32) (by rw [rg1]; rfl) rfl (by omega), m10]
      show st.data.regs.get64 .r14 = _
      rw [hX.r14]
      rfl

/-- **The push after the growth** (283 to 268). -/
theorem t283 {k : Nat} (hp : Placed code k) : T283 k := by
  intro m hpre _ i d0 ⟨f, j⟩ st _ hX
  dsimp only at hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hB := hX.yb.xh.xb
  obtain ⟨hmR, -⟩ := mapR hpre hB.cf.kept
  have hF := hX.rv.blk.1
  have hnw := hF.nw
  unfold NoWrap at hnw
  have hroom := hX.room
  have hlt := hX.lt
  have hlen := runJ_length_le m i f j
  have hcap := hX.rv.va.capOk
  have ha : (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 2240) + BitVec.ofNat 64 (8 * (runJ m i f j).length)).toNat =
      (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 2240)).toNat + 8 * (runJ m i f j).length :=
    toNat_add_ofNat _ _ (by omega)
  let E := Env.ofMachine st.data [(R m, 3392), (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 2240) +
    BitVec.ofNat 64 (8 * (runJ m i f j).length), 8)] (fun _ => 0) 0
  have hwf : E.WF := env1 hpre hB hF ha (by omega) (by decide) _ _
  have hm : Match E I283 st.data := by
    have h0 : Match E (init [3392, 8] [(.rax, .lit (2 ^ 64 - 1)), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hX.rax.trans rfl, hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩
        trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 4)
      (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withAlias ?_
    show BinOp.apply .add .W64 (E.load 0 2264 8) (BinOp.apply .mul .W64 (st.data.regs.get64 .r15)
      (BitVec.ofNat 64 8)) = _
    rw [load_eq (r := 0) rfl hmR (by decide), Env.base_eq (b := ptrAt st.data.dmem (SP m + BitVec.ofNat 64 2240) +
      BitVec.ofNat 64 (8 * (runJ m i f j).length)) (n := 8) rfl, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl,
      BitVec.add_zero, hX.r15]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_mul, Nat.mul_comm, ← sp_r m 2248]
    unfold ptrAt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  ok_split w283_ok with kp0 ax0 cx0 r120 r150 sp0 m2272 m10 ww0 rg0
  walk_open0 hp w283 hwf hX.pc hm as st1 hm1 hc1 hpc1
  have hf1 := fr1 hm1 hwf (lim0 := [(0, 2272, 2280)]) (lim1 := [(1, 0, 8)]) ww0 (by decide) (by decide)
    (by unfold NoWrap; rw [ha]; omega)
  have hf1' : SameOutside st.data.dmem st1.data.dmem fun q => WW m [(0, 2272, 2280)] q ∨
      InRange (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 2240))
        (capAt st.data.dmem (SP m + BitVec.ofNat 64 2240) * 8) q :=
    hf1.mono fun q hq => hq.elim .inl fun h => .inr (sub_in hF.nw ha (by omega) h)
  have hk1 := hm1.kept hwf
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
  have c1 := chg_blk hpre hB hF hf1' hk1 (by decide)
  have hfo : ∀ q, InRange (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 2240))
      (capAt st.data.dmem (SP m + BitVec.ofNat 64 2240) * 8) q →
      q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 3392 ≤ q.toNat := fun q hq => by
    have := fresh_out hpre hB hF.fresh hq; omega
  have hyk := yk_or (yk_walk (m := m) (lim := [(0, 2272, 2280)]) (by decide)) (yk_out hfo)
  obtain ⟨hH1, hb1⟩ := hat_chg hpre hX.yb c1 hyk (hb_apart fun x hx => by
    simp only [List.mem_singleton] at hx
    subst hx
    exact hX.rv.blk)
  obtain ⟨hB1, hlv1⟩ := xb_blk hpre hB (by decide) hF hf1' hk1 hm1.df hsp
  have hkf : ∀ {o n : Nat}, keepB [(0, 2272, 2280)] o n = true → KF m _ o n := fun h =>
    kf_or (kf_walk h) (kf_out hfo (keepB_of h).1)
  have hr : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r14], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm1 kp0 hq
  have hrun : runJ m i f (j + 1) = runJ m i f j ++ [j] := by
    rw [runJ_succ]
    simp only [hX.hd, ite_true]
  have hpw : ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 2240) = ptrAt st.data.dmem (SP m + BitVec.ofNat 64 2240) := by
    unfold ptrAt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact kf_word hpre hf1' (hkf (by decide))
  have hrv := rv_push hpre hB (e := j) hX.rv hroom (lim := [(0, 2272, 2280)]) (by decide) hf1 hk1 hlv1
    (kf_word hpre hf1' (hkf (by decide))) hpw (by
      unfold lenAt
      rw [sp_add, hm1.word hwf (r := 0) (o := 16 + 2240 + 16) (sz := 3392) (by rw [rg0]; rfl) rfl (by omega),
        m2272]
      show (BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1)).toNat = _
      rw [hX.r15]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega) (by
      have := hm1.word hwf (r := 1) (o := 0) (sz := 8) (by rw [rg0]; rfl) rfl (by omega)
      rw [BitVec.add_zero, m10] at this
      rw [this]
      exact hX.rbp) hb1
  rw [← hrun] at hrv
  refine .done _ ⟨hpc1, yb_chg hpre hX.yb hB1 hH1 hf1' hyk hX.yb.lt,
    kf_ds hpre hf1' (hkf (o := 1216) (n := 16 * 58) (by decide)) hX.ends,
    (kf_word hpre hf1' (hkf (by decide))).trans hX.f48, (hr .rbx (by simp)).trans hX.rbx,
    (hr .r13 (by simp)).trans hX.r13, by rw [hr .r14 (by simp)]; exact hX.r14, ?_, ?_, ?_,
    by rw [reg_of hm1 ax0, hpw]; exact (load_eq (r := 0) rfl hmR (by decide)).trans (by
      rw [← sp_r m 2248]; unfold ptrAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add]), by omega,
    by rw [hrun]; simp, hrv⟩
  · rw [reg_of hm1 cx0]
    show (if (!CmpOp.apply .ult .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 59)) = true then
      st.data.regs.get64 .r13 else BitVec.ofNat 64 58) = _
    rw [hX.r13, ult_lit (by omega) (by decide)]
    rfl
  · rw [reg_of hm1 r150, hrun]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1) = _
    rw [hX.r15]
    simp only [BinOp.apply, low_W64, ext_W64, List.length_append, List.length_singleton]
    rw [← BitVec.ofNat_add]
  · rw [reg_of hm1 r120, hrun]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st.data.regs.get64 .r12) = _
    rw [hX.r12]
    simp only [BinOp.apply, low_W64, ext_W64, List.length_append, List.length_singleton]
    rw [← BitVec.ofNat_add]
    congr 1
    omega

end

end X86.Pilot.NewCall0XChSteps9
