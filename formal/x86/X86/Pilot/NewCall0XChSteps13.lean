module

public import X86.Pilot.NewCall0XChSteps10
public import X86.Pilot.NewCall0XChGa
public import X86.Pilot.NewCall0XChW2
import all X86.Pilot.NewCall0XChW
import all X86.Pilot.NewCall0XChW2

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop, the running chains' collection

`t268`: chain `j` against the round: the end (342), not running (the next), the push into the vector's room, or
`grow_amortized` on a full vector (back at 283). With room the walk is `w268` (the element a region); full, `w268f`.
-/

namespace X86.Pilot.NewCall0XChSteps13

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0XChModel X86.Pilot.NewCall0XChCuts
  X86.Pilot.NewCall0XChComp X86.Pilot.NewCall0XChKit X86.Pilot.NewCall0XChW X86.Pilot.NewCall0XChAl
  X86.Pilot.NewCall0XChKit3 X86.Pilot.NewCall0XChKit4 X86.Pilot.PushKit X86.Pilot.STHPush
  X86.Pilot.NewCall0XChSteps5 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XChKit6 X86.Pilot.NewCall0XChSteps10
  X86.Pilot.NewCall0XChW2 X86.Pilot.NewCall0XChGa

@[expose] public section

variable [AllocModel] [XHost]

/-- The collection's end (268 to 342), memory unchanged. -/
theorem l342 {k : Nat} {m : MachineData} {i : Nat} {d0 : DataMem} {f j : Nat} {st st1 : MachineState}
    (hX : Y268 k m i d0 f j st) (hpc1 : st1.pc = Host.addrOf (k + 342)) (he : st1.data.dmem = st.data.dmem)
    (hdf : st1.data.df = st.data.df) (hsp : rspOf st1.data = SP m)
    (hr : ∀ q ∈ [Reg64.rax, .rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q)
    (hj : j = 58) : Y342 k m i d0 f st1 := by
  subst hj
  exact ⟨hpc1, yb_dmem hX.yb he hdf hsp, by rw [he]; exact hX.ends, by rw [he]; exact hX.f48,
    (hr .rbx (by simp)).trans hX.rbx, by rw [hr .r14 (by simp)]; exact hX.r14, (hr .r15 (by simp)).trans hX.r15,
    (hr .r12 (by simp)).trans hX.r12, hX.ne, by rw [he]; exact hX.rv⟩

/-- Chain `j` not running (268 to 268), memory unchanged. -/
theorem l268n {k : Nat} {m : MachineData} {i : Nat} {d0 : DataMem} {f j : Nat} {st st1 : MachineState}
    (hX : Y268 k m i d0 f j st) (hpc1 : st1.pc = Host.addrOf (k + 268)) (he : st1.data.dmem = st.data.dmem)
    (hdf : st1.data.df = st.data.df) (hsp : rspOf st1.data = SP m)
    (hr : ∀ q ∈ [Reg64.rax, .rbx, .r12, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q)
    (hcx : st1.data.regs.get64 .rcx = BitVec.ofNat 64 58) (h13 : st1.data.regs.get64 .r13 = BitVec.ofNat 64 (j + 1))
    (hj : j < 58) (hlt : f < dg m i j) : Y268 k m i d0 f (j + 1) st1 := by
  have hrun : runJ m i f (j + 1) = runJ m i f j := by
    rw [runJ_succ]
    simp only [show ¬dg m i j ≤ f by omega, ite_false]
  exact ⟨hpc1, yb_dmem hX.yb he hdf hsp, by rw [he]; exact hX.ends, by rw [he]; exact hX.f48,
    (hr .rbx (by simp)).trans hX.rbx, h13, by rw [hr .r14 (by simp)]; exact hX.r14, hcx,
    by rw [hrun]; exact (hr .r15 (by simp)).trans hX.r15, by rw [hrun]; exact (hr .r12 (by simp)).trans hX.r12,
    by rw [hr .rax (by simp), he]; exact hX.rax, by omega, by rw [hrun]; exact hX.ne, by rw [he, hrun]; exact hX.rv⟩

omit [AllocModel] [XHost] in
theorem w268_rg2 : w268.S2.regions = [3392, 8] := by decide +kernel

omit [AllocModel] [XHost] in
theorem add1 {x : BitVec 64} {j : Nat} (h : x = BitVec.ofNat 64 j) :
    BinOp.apply .add .W64 x (BitVec.ofNat 64 1) = BitVec.ofNat 64 (j + 1) := by
  rw [h]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]

/-- **Chain `j` against the round** (268 to 268, 283 or 342). -/
theorem t268 {k : Nat} (hp : Placed code k)
    (hga : Spec (Labels.label X86.Code.F.Grow_amortized.sym) GrowAmortized.PreNN GrowAmortized.PostNN) :
    T268 k := by
  intro m hpre _ i d0 ⟨f, j⟩ st _ hX
  dsimp only at hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hB := hX.yb.xh.xb
  obtain ⟨hmR, -⟩ := mapR hpre hB.cf.kept
  have hle := hX.le
  have hlen := runJ_length_le m i f j
  have hvle := hX.rv.va.le
  rw [hX.rv.len] at hvle
  have hcap := hX.rv.va.capOk
  have h13 : (st.data.regs.get64 .r13).toNat < 59 := by
    rw [hX.r13, BitVec.toNat_ofNat, show Width.W64.bits = 64 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  have hr13 : (st.data.regs.get64 .r13).toNat = j := by
    rw [hX.r13, BitVec.toNat_ofNat, show Width.W64.bits = 64 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hdl := dg_lt4 m i j
  have hcmp : ∀ (x : BitVec 64), (j < 58 → x = BitVec.ofNat 64 (dg m i j)) → j ≠ 58 →
      ((BitVec.ult (low .W8 x) (low .W8 (st.data.regs.get64 .rbx)) = false ∧
        ¬low .W8 x = low .W8 (st.data.regs.get64 .rbx)) ↔ f < dg m i j) ∧
      (((!BitVec.ult (low .W8 x) (low .W8 (st.data.regs.get64 .rbx)) &&
        !low .W8 x == low .W8 (st.data.regs.get64 .rbx)) = false) ↔ dg m i j ≤ f) := fun x hx hj => by
    rw [hx (by omega), hX.rbx]
    exact ⟨cmp8 hdl hX.yb.lt, cmp8' hdl hX.yb.lt⟩
  have hj58 : ∀ {x : BitVec 64}, x = st.data.regs.get64 .r13 → (x = BitVec.ofNat 64 58 ↔ j = 58) := fun hx => by
    rw [hx, hX.r13]
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    · intro e
      rw [e]
  have hrcx : ∀ {x : BitVec 64}, x = st.data.regs.get64 .r13 → j < 58 →
      (if (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 x (BitVec.ofNat 64 1)) (BitVec.ofNat 64 59)) = true then
        BinOp.apply .add .W64 x (BitVec.ofNat 64 1) else BitVec.ofNat 64 58) = BitVec.ofNat 64 58 := fun hx hj => by
    rw [add1 (hx.trans hX.r13), ult_lit (by omega) (by decide)]
    rfl
  rcases Nat.lt_or_ge (runJ m i f j).length (capAt st.data.dmem (SP m + BitVec.ofNat 64 2240)) with hroom | hfull
  · -- Room: the element a region.
    have hF := hX.rv.blk.1
    have hnw := hF.nw
    unfold NoWrap at hnw
    have ha : (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 2240) +
        BitVec.ofNat 64 (8 * (runJ m i f j).length)).toNat =
        (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 2240)).toNat + 8 * (runJ m i f j).length :=
      toNat_add_ofNat _ _ (by omega)
    let E := Env.ofMachine st.data [(R m, 3392), (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 2240) +
      BitVec.ofNat 64 (8 * (runJ m i f j).length), 8)] (fun _ => 0) (Host.addrOf (k + 283)).toBitVec
    have hwf : E.WF := env1 hpre hB hF ha (by omega) (by decide) _ _
    have hm : Match E I268 st.data := by
      have h0 : Match E (init [3392, 8] [(.rcx, .lit 58), (.rsp, .ptr 0 16)]) st.data :=
        match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hX.rcx.trans rfl, hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩
          trivial trivial trivial
      refine ((h0.withAlign (r := 0) (k := 4)
        (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withBound h13).withAlias ?_
      show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (BinOp.apply .mul .W64 (st.data.regs.get64 .r15)
        (BitVec.ofNat 64 8)) = _
      rw [Env.base_eq (b := ptrAt st.data.dmem (SP m + BitVec.ofNat 64 2240) +
        BitVec.ofNat 64 (8 * (runJ m i f j).length)) (n := 8) rfl, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl,
        BitVec.add_zero, hX.r15, hX.rax]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_mul, Nat.mul_comm]
    have hbyte : j < 58 → E.load 0 (912 + (E.regs .r13).toNat) 1 = BitVec.ofNat 64 (dg m i j) := fun hj => by
      rw [show (E.regs .r13).toNat = j from hr13, NewCall0XKit2.load1, Env.base_eq (b := R m) (n := 3392) rfl,
        show 912 + j = 16 + 896 + j by omega, ← sp_add]
      show BitVec.ofNat 64 ((st.data.dmem.get? (SP m + BitVec.ofNat 64 896 + BitVec.ofNat 64 j)).getD 0).toNat = _
      rw [hX.yb.cw2 j hj]
      show BitVec.ofNat 64 (UInt8.ofNat (WotsCodeword.digit _ (0 + j))).toNat = _
      have hd4' : WotsCodeword.digit (dgB m.dmem (xT m i)) j < 4 := hdl
      rw [Nat.zero_add, UInt8.toNat_ofNat_of_lt' (by unfold UInt8.size; omega)]
      rfl
    have hcap2256 : E.load 0 2256 8 = BitVec.ofNat 64 (capAt st.data.dmem (SP m + BitVec.ofNat 64 2240)) := by
      rw [load_eq (r := 0) rfl hmR (by decide), ← sp_r m 2240]
      unfold capAt
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    ok_split w268_ok with kp0 cx0 sp0 mem0 kp1 cx1 bp1 r131 sp1 mem1 kp2 bp2 cx2 r122 r132 r152 sp2 m2272 m10 ww2
      kp3 bp3 r133 di3 si3 dx3 cx3 r83 sp3 ra3 ww3 rg3
    walk_open0 hp w268 hwf hX.pc hm as st1 hm1 hc1 hpc1
    · walk_conds at hc1
      exact .done _ (.inr (.inr (l342 hX hpc1 (hm1.dmem_eq hwf mem0) hm1.df
        ((reg_of hm1 sp0).trans (eval_ptr rfl 16)) (fun q hq => reg_all hm1 kp0 hq) ((hj58 rfl).mp hc1.symm))))
    · walk_conds at hc1
      have hj : j ≠ 58 := fun e => hc1.2 ((hj58 rfl).mpr e).symm
      exact .done _ (.inl (l268n hX hpc1 (hm1.dmem_eq hwf mem1) hm1.df ((reg_of hm1 sp1).trans (eval_ptr rfl 16))
        (fun q hq => reg_all hm1 kp1 hq) (reg_of hm1 cx1) ((reg_of hm1 r131).trans (add1 hX.r13)) (by omega)
        ((hcmp _ hbyte hj).1.mp hc1.1)))
    · walk_conds at hc1
      have hj : j ≠ 58 := fun e => hc1.2.2 ((hj58 rfl).mpr e).symm
      have hd : dg m i j ≤ f := (hcmp _ hbyte hj).2.mp hc1.2.1
      have hf1 := fr1 hm1 hwf (lim0 := [(0, 2272, 2280)]) (lim1 := [(1, 0, 8)]) ww2 (by decide) (by decide)
        (by unfold NoWrap; rw [ha]; omega)
      have hf1' : SameOutside st.data.dmem st1.data.dmem fun q => WW m [(0, 2272, 2280)] q ∨
          InRange (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 2240))
            (capAt st.data.dmem (SP m + BitVec.ofNat 64 2240) * 8) q :=
        hf1.mono fun q hq => hq.elim .inl fun h => .inr (sub_in hF.nw ha (by omega) h)
      have hk1 := hm1.kept hwf
      have hsp : rspOf st1.data = SP m := (reg_of hm1 sp2).trans (eval_ptr rfl 16)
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
      have hr : ∀ q ∈ [Reg64.rax, .rbx, .r14], st1.data.regs.get64 q = st.data.regs.get64 q :=
        fun q hq => reg_all hm1 kp2 hq
      have hrun : runJ m i f (j + 1) = runJ m i f j ++ [j] := by
        rw [runJ_succ]
        simp only [hd, ite_true]
      have hpw : ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 2240) =
          ptrAt st.data.dmem (SP m + BitVec.ofNat 64 2240) := by
        unfold ptrAt
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact kf_word hpre hf1' (hkf (by decide))
      have hrv := rv_push hpre hB (e := j) hX.rv hroom (lim := [(0, 2272, 2280)]) (by decide) hf1 hk1 hlv1
        (kf_word hpre hf1' (hkf (by decide))) hpw (by
          unfold lenAt
          rw [sp_add, hm1.word hwf (r := 0) (o := 16 + 2240 + 16) (sz := 3392) (by rw [w268_rg2]; rfl) rfl
            (by omega), m2272]
          show (BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1)).toNat = _
          rw [hX.r15]
          simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
          omega) (by
          have := hm1.word hwf (r := 1) (o := 0) (sz := 8) (by rw [w268_rg2]; rfl) rfl (by omega)
          rw [BitVec.add_zero, m10] at this
          rw [this]
          exact hX.r13) hb1
      rw [← hrun] at hrv
      refine .done _ (.inl ⟨hpc1, yb_chg hpre hX.yb hB1 hH1 hf1' hyk hX.yb.lt,
        kf_ds hpre hf1' (hkf (o := 1216) (n := 16 * 58) (by decide)) hX.ends,
        (kf_word hpre hf1' (hkf (by decide))).trans hX.f48, (hr .rbx (by simp)).trans hX.rbx,
        (reg_of hm1 r132).trans (add1 hX.r13), by rw [hr .r14 (by simp)]; exact hX.r14,
        by rw [reg_of hm1 cx2]; exact hrcx rfl (by omega), ?_, ?_,
        by rw [hr .rax (by simp), hpw]; exact hX.rax, by omega, by rw [hrun]; simp, hrv⟩)
      · rw [reg_of hm1 r152, hrun, List.length_append, List.length_singleton]
        exact add1 hX.r15
      · rw [reg_of hm1 r122, hrun]
        show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st.data.regs.get64 .r12) = _
        rw [hX.r12]
        simp only [BinOp.apply, low_W64, ext_W64, List.length_append, List.length_singleton]
        rw [← BitVec.ofNat_add]
        congr 1
        omega
    · walk_conds at hc1
      exfalso
      have := congrArg BitVec.toNat hc1.1
      rw [show E.regs .r15 = BitVec.ofNat 64 (runJ m i f j).length from hX.r15, hcap2256, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
  · -- Full: no element region; the push's store refuted.
    let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 283)).toBitVec
    have hwf : E.WF := env0 hpre hB.cf.kept _
    have hm : Match E I268f st.data := by
      have h0 : Match E (init [3392] [(.rcx, .lit 58), (.rsp, .ptr 0 16)]) st.data :=
        match_ofMachine ⟨rfl, trivial⟩ ⟨hX.rcx.trans rfl, hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩
          trivial trivial trivial
      exact (h0.withAlign (r := 0) (k := 4)
        (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withBound h13
    have hbyte : j < 58 → E.load 0 (912 + (E.regs .r13).toNat) 1 = BitVec.ofNat 64 (dg m i j) := fun hj => by
      rw [show (E.regs .r13).toNat = j from hr13, NewCall0XKit2.load1, Env.base_eq (b := R m) (n := 3392) rfl,
        show 912 + j = 16 + 896 + j by omega, ← sp_add]
      show BitVec.ofNat 64 ((st.data.dmem.get? (SP m + BitVec.ofNat 64 896 + BitVec.ofNat 64 j)).getD 0).toNat = _
      rw [hX.yb.cw2 j hj]
      show BitVec.ofNat 64 (UInt8.ofNat (WotsCodeword.digit _ (0 + j))).toNat = _
      have hd4' : WotsCodeword.digit (dgB m.dmem (xT m i)) j < 4 := hdl
      rw [Nat.zero_add, UInt8.toNat_ofNat_of_lt' (by unfold UInt8.size; omega)]
      rfl
    have hcap2256 : E.load 0 2256 8 = BitVec.ofNat 64 (capAt st.data.dmem (SP m + BitVec.ofNat 64 2240)) := by
      rw [load_eq (r := 0) rfl hmR (by decide), ← sp_r m 2240]
      unfold capAt
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    ok_split w268f_ok with kp0 cx0 sp0 mem0 kp1 cx1 bp1 r131 sp1 mem1 kp3 bp3 r133 di3 si3 dx3 cx3 r83 sp3 ra3
      ww3 rg3
    walk_open0 hp w268f hwf hX.pc hm as st1 hm1 hc1 hpc1
    · walk_conds at hc1
      exact .done _ (.inr (.inr (l342 hX hpc1 (hm1.dmem_eq hwf mem0) hm1.df
        ((reg_of hm1 sp0).trans (eval_ptr rfl 16)) (fun q hq => reg_all hm1 kp0 hq) ((hj58 rfl).mp hc1.symm))))
    · walk_conds at hc1
      have hj : j ≠ 58 := fun e => hc1.2 ((hj58 rfl).mpr e).symm
      exact .done _ (.inl (l268n hX hpc1 (hm1.dmem_eq hwf mem1) hm1.df ((reg_of hm1 sp1).trans (eval_ptr rfl 16))
        (fun q hq => reg_all hm1 kp1 hq) (reg_of hm1 cx1) ((reg_of hm1 r131).trans (add1 hX.r13)) (by omega)
        ((hcmp _ hbyte hj).1.mp hc1.1)))
    · walk_conds at hc1
      exfalso
      refine hc1.1 ?_
      rw [show E.regs .r15 = BitVec.ofNat 64 (runJ m i f j).length from hX.r15, hcap2256]
      congr 1
      omega
    · walk_conds at hc1
      have hj : j ≠ 58 := fun e => hc1.2.2 ((hj58 rfl).mpr e).symm
      have hd : dg m i j ≤ f := (hcmp _ hbyte hj).2.mp hc1.2.1
      have hf1 := frR hm1 hwf ww3 (r := 0) rfl (by decide)
      have hk1 := hm1.kept hwf
      refine ga_call hga hpre hX.yb hX.ends hX.f48 hX.rv (by omega) (by omega) hf1 hk1 hm1.df
        ((reg_of hm1 sp3).trans (eval_ptr rfl 8))
        ((reg_of hm1 di3).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)) ((reg_of hm1 si3).trans hX.r15)
        (reg_of hm1 dx3) (reg_of hm1 cx3) (reg_of hm1 r83) hpc1
        fun st2 hpc2 hY2 hE2 h482 hcs hax hrv hroom => .done _ (.inr (.inl ⟨hpc2, hY2, hE2, h482,
          (hcs .rbx rfl).trans ((reg_all hm1 kp3 (by simp)).trans hX.rbx),
          (hcs .r13 rfl).trans ((reg_of hm1 r133).trans (add1 hX.r13)),
          (hcs .rbp rfl).trans ((reg_of hm1 bp3).trans hX.r13),
          by rw [show st2.data.regs.get64 .r14 = st.data.regs.get64 .r14 from
            (hcs .r14 rfl).trans (reg_all hm1 kp3 (by simp))]; exact hX.r14,
          (hcs .r15 rfl).trans ((reg_all hm1 kp3 (by simp)).trans hX.r15),
          (hcs .r12 rfl).trans ((reg_all hm1 kp3 (by simp)).trans hX.r12), hax, by omega, hd, hX.ne, hrv, hroom⟩))

end

end X86.Pilot.NewCall0XChSteps13
