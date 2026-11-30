module

public import X86.Pilot.StackOpenHead209Defs
public import X86.Pilot.StackOpenWalksJ
public import X86.Pilot.MulUnreduced
public import X86.Sym.LaneSimp

/-!
# `stack_open::open`'s head: a squaring (`h209a`)

Walk `StackOpenWalksJ.w209`: the base's limbs at frame 560, each limb's carry-less square (`cq`), their sum and the
high square shifted left once at frame 688 (`xq`, `ADD`, `SHLD`), then `try_map(reduce)` into frame 192: `sqE` of the
base (`sqE_pair`). The walk's one-turn exit of the squares' loop is refuted from the flag's bit (`flag1`).
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksJ X86.Code.F.Stack_open_open

@[expose] public section

/-! ## The square in the model -/

theorem shld1' (x y : BitVec 64) : TernOp.apply .shld .W64 x y (BitVec.ofNat 64 1) = x <<< 1 ||| y >>> 63 := by
  simp only [TernOp.apply, low_W64, ext_W64]
  rw [show shiftCount Width.W64 (BitVec.ofNat 64 1) = 1 from rfl]
  simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, BitVec.drop]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Width.bits] at hi ⊢
  by_cases h : i < 1
  · obtain rfl : i = 0 := by omega
    simp
    rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append]
    rfl
  · simp [hi, h]
    simp only [show 64 + i < 128 by omega, decide_true, Bool.true_and, BitVec.getLsbD_of_ge y (63 + i) (by omega),
      Bool.or_false]
    rw [BitVec.getLsbD_append, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), show 63 + i - 64 = i - 1 by omega]
    exact BitVec.getLsbD_eq_getElem (by omega)

theorem lo_pair' (a b : BitVec 64) : FieldPowers.lo (pair a b) = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [FieldPowers.lo, pair, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

theorem hi_pair' (a b : BitVec 64) : FieldPowers.hi (pair a b) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [FieldPowers.hi, pair, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

/-- **`sqE` limb by limb**, in the walk's terms: `s1` the high limb's square, `s0` the low limb's. -/
theorem sqE_pair (hi lo : BitVec 64) : sqE (pair hi lo) =
    pair (ReduceMap.red64 ((BitVec.clmul hi hi).extractLsb' 0 64 + (BitVec.clmul hi hi).extractLsb' 0 64)
        (TernOp.apply .shld .W64 ((BitVec.clmul hi hi).extractLsb' 64 64) ((BitVec.clmul hi hi).extractLsb' 0 64)
          (BitVec.ofNat 64 1)))
      (ReduceMap.red64 ((BitVec.clmul hi hi).extractLsb' 0 64 ^^^ (BitVec.clmul lo lo).extractLsb' 0 64)
        ((BitVec.clmul hi hi).extractLsb' 64 64 ^^^ (BitVec.clmul lo lo).extractLsb' 64 64)) := by
  unfold sqE
  rw [lo_pair', hi_pair', ReduceMap.add_self_shl, shld1']
  simp only [MulUnreduced.lo_shl1, MulUnreduced.hi_shl1, BitVec.extractLsb'_xor]
  rw [BitVec.xor_comm ((BitVec.clmul lo lo).extractLsb' 0 64), BitVec.xor_comm ((BitVec.clmul lo lo).extractLsb' 64 64)]

/-! ## The walk's values -/

section
variable [Labels]

theorem cq_eval (E : Env) (r : Reg64) {q : Nat} (hq : q < 2) :
    (Sym.vlane (cq r) q).eval E = (BitVec.clmul (E.regs r) (E.regs r)).extractLsb' (64 * q) 64 := by
  obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
  all_goals
    simp (disch := decide) only [cq, Sym.eval, VSym.eval, VBin.apply, VUn.apply, vlow_vext, lane_vext,
      BitVec.extractLsb'_clmulLanes_at, BitVec.lane_eq_extractLsb', lane_vlow, BitVec.getLsbD_ofNat8_toNat,
      Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd]
    repeat (first | rw [BitVec.extractLsb'_lanes4_0] | rw [BitVec.extractLsb'_lanes4_64])

theorem xq_eval (E : Env) {q : Nat} (hq : q < 2) :
    (Sym.vlane xq q).eval E = (Sym.vlane (cq .r12) q).eval E ^^^ (Sym.vlane (cq .r15) q).eval E := by
  obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
  all_goals
    simp (disch := decide) only [xq, lq, Sym.eval, VSym.eval, VBin.apply, VUn.apply, vlow_vext, lane_vext, lane_vlow,
      BitVec.extractLsb'_xor, Nat.reduceMul]
    repeat (first | rw [BitVec.extractLsb'_lanes4_0] | rw [BitVec.extractLsb'_lanes4_64])

end

/-- The squares' loop's flag after `movb $1, %cl`: the one-turn exit never taken. -/
theorem flag1 (x : BitVec 64) : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply .trunc .W32
    (BinOp.apply .merge .W8 x 1#64)) 1#64) 0#64 = false := by
  show (low .W8 (BinOp.apply .and .W8 (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 x
    (BitVec.ofNat 64 1))) (BitVec.ofNat 64 1)) == low .W8 (BitVec.ofNat 64 0)) = false
  rw [beq_eq_false_iff_ne]
  intro h
  have := congrArg (fun v => v.getLsbD 0) h
  simp [BinOp.apply, UnOp.apply, low, ext, BitVec.replaceLow, Width.bits] at this
  rw [BitVec.getElem_append] at this
  simp at this

section
variable [XHost] [AllocModel]

/-- **A squaring.** -/
theorem h209a {C : Callees} {K k : Nat} (hp : Placed code k)
    (htm : Spec (Labels.label X86.Code.F.Try_map_2.sym) ReduceMap.Pre ReduceMap.Post) : H209a C K k := by
  intro m hpre ch w s j i st a
  have fx := a.fx
  have sg := a.sg
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) (Host.addrOf (k + 238)).toBitVec
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hr14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 224 := fx.r14.trans (aG hpre 192)
  have hrbx : st.data.regs.get64 .rbx = G m + BitVec.ofNat 64 720 := fx.rbx.trans (aG hpre 688)
  have hm : Match E SF st.data := by match_with using [SF] [hrsp, hr14, hrbx] [hG, hal, h0, h8, hGa]
  walk_keep hp w209 hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  rotate_left
  · exact absurd hc1 (by rw [flag1]; decide)
  ok_split w209_ok with kp bx si di bp sp r14 ra m720 m728 m736 m744 ww rg
  have hfa := soG hm1 hwf ww rfl rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hcf1 := cf_keepG hpre fx.bd.cf hfa (by decide) hm1.df hk1
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := by
    show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp]
    exact eval_ptr rfl 24
  have hs1 : (rspOf st1.data).toNat = (G m).toNat + 24 := by rw [hsp1, toNat_add_ofNat _ _ (by omega)]
  have hout : ReduceMap.outOf st1.data = G m + BitVec.ofNat 64 224 := by
    show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 di]
    exact eval_ptr rfl 224
  have hin : ReduceMap.inOf st1.data = G m + BitVec.ofNat 64 720 := by
    show st1.data.regs.get64 .rsi = _
    rw [reg_of hm1 si]
    exact eval_ptr rfl 720
  have hz : (ReduceMap.zOf st1.data).toNat = (G m).toNat + 8 := by
    unfold ReduceMap.zOf; rw [toNat_below (by omega), hs1]; omega
  have eG : ∀ o, o < 5456 → (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by omega)
  have hkm1 := hk.trans hk1
  obtain ⟨oM, oN, -⟩ := stackPartE hpre (b := G m + BitVec.ofNat 64 224) (n := 16) (by rw [eG _ (by decide)]; omega)
    (by rw [eG _ (by decide)]; omega)
  obtain ⟨iM, iN, -⟩ := stackPartE hpre (b := G m + BitVec.ofNat 64 720) (n := 32) (by rw [eG _ (by decide)]; omega)
    (by rw [eG _ (by decide)]; omega)
  obtain ⟨zM, zN, -⟩ := stackPartE hpre (b := ReduceMap.zOf st1.data) (n := 24) (by rw [hz]; omega)
    (by rw [hz]; omega)
  have hP : ReduceMap.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, by omega, zM.of_kept hkm1, zN, ?_, ?_, ?_⟩
    · rw [hout]; exact oM.of_kept hkm1
    · rw [hout]; exact oN
    · rw [hin]; exact iM.of_kept hkm1
    · rw [hin]; exact iN
    · rw [hout, hin]; unfold Apart; rw [eG _ (by decide), eG _ (by decide)]; omega
    · rw [hout]; unfold Apart; rw [eG _ (by decide), hz]; omega
    · rw [hin]; unfold Apart; rw [eG _ (by decide), hz]; omega
  refine CallFrame.step hcf1 hpc1 htm hP
    (X := fun q => InRange (ReduceMap.outOf st1.data) 16 q ∨ InRange (ReduceMap.zOf st1.data) 16 q)
    (fun d' hq => ⟨hq.2.1, hq.2.2⟩) ?_ fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · intro p hp j hj h
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨o1, o2⟩ : 5368 ≤ p.1 ∧ p.1 ≤ 5416 := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    rw [hout] at h
    rcases h with h | h
    · rw [inRange_iff oN, eG _ (by decide), toNat_add_ofNat (B m) _ (by omega), hB] at h; omega
    · rw [inRange_iff (zN.mono (by decide)), hz, toNat_add_ofNat (B m) _ (by omega), hB] at h; omega
  -- the frame, as numbers
  have hYT : ∀ q : BitVec 64, (((∃ p ∈ [((0 : Nat), (24 : Nat), (32 : Nat)), (0, 224, 240), (0, 592, 608),
      (0, 720, 752)], (G m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + p.2.2) ∨
      (InRange (ReduceMap.outOf st1.data) 16 q ∨ InRange (ReduceMap.zOf st1.data) 16 q))) →
      (G m).toNat + 8 ≤ q.toNat ∧ q.toNat < (G m).toNat + 32 ∨ (G m).toNat + 224 ≤ q.toNat ∧
        q.toNat < (G m).toNat + 240 ∨ (G m).toNat + 592 ≤ q.toNat ∧ q.toNat < (G m).toNat + 608 ∨
        (G m).toNat + 720 ≤ q.toNat ∧ q.toNat < (G m).toNat + 752 := by
    rintro q (⟨p, hp, h1, h2⟩ | h | h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact .inl ⟨by omega_only [h1], h2⟩
      · exact .inr (.inl ⟨h1, h2⟩)
      · exact .inr (.inr (.inl ⟨h1, h2⟩))
      · exact .inr (.inr (.inr ⟨h1, h2⟩))
    · rw [hout, inRange_iff oN, eG _ (by decide)] at h
      exact .inr (.inl h)
    · rw [inRange_iff (zN.mono (by decide)), hz] at h
      exact .inl ⟨h.1, by omega_only [h.2]⟩
  have hfT := hfa.trans hq.2.1
  have hfS : SameOutside st.data.dmem st2.data.dmem (InStk K m) := hfT.mono fun q h => by
    refine stk_ofG hpre (lim := [(0, 0, 5456)]) (by decide) q ⟨_, List.mem_singleton_self _, ?_⟩
    rcases hYT q h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact ⟨by omega_only [h1], by omega_only [h2]⟩
  have hkT : Kept st.data.dmem st2.data.dmem := hk1.trans hq.2.2.2.1
  have hsp2' : rspOf st2.data = B m := by rw [hsp2, hsp1, BitVec.add_assoc, bG hpre]; rfl
  have kw : ∀ o, (o + 8 ≤ 192 ∨ 208 ≤ o ∧ o + 8 ≤ 560 ∨ 576 ≤ o ∧ o + 8 ≤ 688 ∨
      720 ≤ o ∧ o + 8 ≤ 5424) →
      word st2.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) := fun o ho =>
    word_keepY hfT (by rw [atG hpre (by omega_only [ho])]; omega_only [ho, hG, h8]) fun q hq => by
      rw [atG hpre (by omega_only [ho])]
      rcases hYT q hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega_only [h1, h2, ho]
  have e13 : st2.data.regs.get64 .r13 = st.data.regs.get64 .r13 :=
    (hcs2 .r13 rfl).trans (reg_all hm1 kp (q := .r13) (by simp))
  have sg2 : St155 m w s st2 := ⟨sg.lt, sg.ls, sg.desc.keepY hpre hfT fun q hq => by
      rcases hYT q hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega_only [h1, h2],
    by rw [kw _ (by omega)]; exact sg.w48, by rw [kw _ (by omega)]; exact sg.w56, by rw [kw _ (by omega)]; exact sg.w72,
    e13.trans sg.r13⟩
  have fx2 := fx.move hpre hfS hkT hsp2' hcf2 (fun o ho => kw o (by unfold KeepO at ho; omega))
    ((hcs2 .rbx rfl).trans ((reg_of hm1 bx).trans ((eval_ptr rfl 720).trans hrbx.symm)))
    ((hcs2 .r14 rfl).trans ((reg_of hm1 r14).trans ((eval_ptr rfl 224).trans hr14.symm)))
  have hli := a.li
  have hq8 := sqOf_le s
  refine ⟨hpc2, fx2, sg2, a.lj, hli, ?_, by rw [kw _ (by omega)]; exact a.w16,
    by rw [kw _ (by omega), kw _ (by omega)]; exact a.acc, by rw [kw _ (by omega), kw _ (by omega)]; exact a.prod, ?_,
    ?_⟩
  · show st2.data.regs.get64 .rbp = _
    rw [hcs2 .rbp rfl, reg_of hm1 bp]
    show BinOp.apply .add .W32 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 1) = _
    rw [show st.data.regs.get64 .rbp = BitVec.ofNat 64 i from a.rbp]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, ext, low]
    simp [BitVec.toNat_ofNat]
    omega
  · -- the square
    have q0 := hq.1 0 (by decide)
    have q1 := hq.1 1 (by decide)
    simp only [Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.reduceAdd] at q0 q1
    rw [hout, hin] at q0 q1
    have wd : ∀ o, o + 8 ≤ 5456 →
        word st1.data.dmem (G m + BitVec.ofNat 64 o) = Sym.eval E (X86.Sym.loadSym w209.S0.mem 0 o 8) :=
      fun o ho => hm1.word hwf (r := 0) (sz := 5456) (by rw [rg]; rfl) rfl (by omega)
    have a720 : ∀ o, G m + BitVec.ofNat 64 720 + BitVec.ofNat 64 o = G m + BitVec.ofNat 64 (720 + o) := fun o => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, a720, a720, wd _ (by decide), wd _ (by decide),
      m720, m728] at q0
    rw [a720, a720, wd _ (by decide), wd _ (by decide), m736, m744] at q1
    rw [show at' (B m) 200 = G m + BitVec.ofNat 64 224 + BitVec.ofNat 64 8 by
        rw [aG hpre, BitVec.add_assoc, ← BitVec.ofNat_add],
      show at' (B m) 192 = G m + BitVec.ofNat 64 224 by rw [aG hpre]]
    rw [q0, q1, show Nat.repeat sqE (i + 1) (stSt (sqOf s) (csOf ch s) (baseOf ch w s) j).2 =
      sqE (Nat.repeat sqE i (stSt (sqOf s) (csOf ch s) (baseOf ch w s) j).2) from rfl, ← a.base, sqE_pair]
    have c12 : ∀ q < 2, (VSym.eval E (cq .r12)).extractLsb' (64 * q) 64 =
        (BitVec.clmul (E.regs .r12) (E.regs .r12)).extractLsb' (64 * q) 64 := fun q hq => cq_eval E .r12 hq
    have c15 : ∀ q < 2, (VSym.eval E (cq .r15)).extractLsb' (64 * q) 64 =
        (BitVec.clmul (E.regs .r15) (E.regs .r15)).extractLsb' (64 * q) 64 := fun q hq => cq_eval E .r15 hq
    have cx : ∀ q < 2, (VSym.eval E xq).extractLsb' (64 * q) 64 =
        (VSym.eval E (cq .r12)).extractLsb' (64 * q) 64 ^^^ (VSym.eval E (cq .r15)).extractLsb' (64 * q) 64 :=
      fun q hq => xq_eval E hq
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [cx 0 (by decide), cx 1 (by decide), c12 0 (by decide), c12 1 (by decide), c15 0 (by decide),
      c15 1 (by decide)]
    rfl
  · rw [← a.out]
    refine esAt_congr fun o ho => ?_
    rw [atAdd]
    have := sg.lt
    exact kw _ (by omega)

end

end

end X86.Pilot.StackOpenHead
