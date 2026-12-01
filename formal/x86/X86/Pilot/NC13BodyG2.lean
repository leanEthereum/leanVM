module

public import X86.Pilot.NC13BodyG
import all X86.Pilot.NC13Walks
public meta import X86.Code.F.New_call_48a0ed0b
public meta import X86.Sym

/-!
# `gkr::Layer::pass`'s pool task (`New_call_13`): back from a group's `known`

From `known`'s return (153, `wQ`): the group padded when its rows are known, else without `r` the group's end (no
`eq`) or the first half group, with `r` the first fold turn, `r`'s splat copied; a group shorter than 128 rows is a trap
the precondition excludes (`rowsM`, `sp`).
-/

namespace X86.Pilot.NC13BodyG

open X86.Sym X86.Cfg X86.Code.F.New_call_48a0ed0b X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv
  X86.Pilot.NC13Steps1 X86.Pilot.NC13Steps2 X86.Pilot.NC13Task X86.Pilot.NC13Steps3 X86.Pilot.NC13Steps3b
  X86.Pilot.NC13BodyInv X86.Pilot.NC13BodyKit X86.Pilot.NC13BodyN

@[expose] public section

theorem u8eq (u : UInt8) : (u.toBitVec == 1#8) = (u == 1) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  exact ⟨fun h => UInt8.toBitVec_inj.mp h, fun h => by rw [h]; rfl⟩

theorem byte0 (x : BitVec 64) : low .W8 x = (byteOf x 0).toBitVec := by
  unfold byteOf
  rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  exact (BitVec.ofNat_toNat 8 x).symm

theorem al0 (x : BitVec 64) (b : Bool) (h : low .W8 x = if b then 1 else 0) :
    (low .W8 (BinOp.apply .and .W8 x x) == low .W8 (BitVec.ofNat 64 0)) = !b := by
  have : low .W8 (BinOp.apply .and .W8 x x) = low .W8 x := by simp [BinOp.apply, low, ext]
  rw [this, h]
  cases b <;> decide

theorem eq0 (x : BitVec 64) :
    (low .W64 (BinOp.apply .and .W64 x x) == low .W64 (BitVec.ofNat 64 0)) = decide (x = 0) := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rw [Bool.eq_iff_iff]
  simp

theorem mul2 (x : BitVec 64) : BinOp.apply .add .W64 x x = x * 2 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_mul]
  omega

theorem shl6 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 6) = x <<< 6 := by
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl]

theorem acc_eq0 {m : MachineData} {t task j : Nat} (heq : eqS m = 0) (c : Nat) :
    accTo m t task (j + 1) c = accTo m t task j c := by
  rw [accTo_succ]
  funext e c' q
  simp [GkrMsgModel.addA, grpAcc, heq, zA]

theorem wQ_0 : (csOk wQ.S0 && wQ.S0.reg .rdx == some (.load 0 40 8) && wQ.S0.reg .rsp == some (.ptr 0 32) &&
    writesWithin wQ.S0 []) = true := by decide +kernel

theorem wQ_1 : (NC13Walks.keeps wQ.S1 [.rbx, .rbp, .r13, .r15] && wQ.S1.reg .rax == some (.lit 0) &&
    wQ.S1.reg .rdx == some (.load 0 40 8) && wQ.S1.reg .rsp == some (.ptr 0 32) && wQ.S1.reg .r12 == some (.lit 0) &&
    loadSym wQ.S1.mem 0 408 8 == .bin .add .W64 (.bin .mul .W64 (.load 0 80 8) (.lit 2)) (.lit 1) &&
    loadSym wQ.S1.mem 0 400 8 == .bin .add .W64 (.load 0 80 8) (.load 0 80 8) &&
    loadSym wQ.S1.mem 0 56 8 == .load 1 0 8 && writesWithin wQ.S1 [(0, 56, 64), (0, 400, 416)] &&
    wQ.S1.regions == [2368, 8, 1, 128, 48, 1024]) = true := by decide +kernel

theorem wQ_3 : (NC13Walks.keeps wQ.S3 [.rbp, .r15] && wQ.S3.reg .rbx == some (.ptr 0 800) &&
    wQ.S3.reg .rsp == some (.ptr 0 32) && wQ.S3.reg .r12 == some (.lit 0) && wQ.S3.reg .r13 == some (.ptr 0 1056) &&
    wQ.S3.reg .r14 == some (.bin .add .W64 (.lit 224) (.bin .add .W64 (.load 4 8 8) (.bin .shl .W64 (.reg .r14)
      (.lit 6)))) && loadSym wQ.S3.mem 0 56 8 == .load 1 0 8 &&
    (List.range 16).all (fun o => loadSym wQ.S3.mem 0 (928 + 8 * o) 8 == .load 3 (8 * o) 8) &&
    writesWithin wQ.S3 [(0, 56, 64), (0, 928, 1056)] && wQ.S3.regions == [2368, 8, 1, 128, 48, 1024]) = true := by
  decide +kernel

theorem wQ_4 : (csOk wQ.S4 && wQ.S4.reg .rdx == some (.load 0 40 8) && wQ.S4.reg .rsp == some (.ptr 0 32) &&
    writesWithin wQ.S4 [(5, 0, 1024)] && wQ.S4.regions == [2368, 8, 1, 128, 48, 1024] &&
    (List.range 128).all (fun q => loadSym wQ.S4.mem 5 (8 * q) 8 == .lit (if q % 2 = 0 then 1 else 0))) = true := by
  decide +kernel

section
variable [XHostV]

/-- The walk's environment back from `known`. -/
abbrev EQ (m : MachineData) (t task j : Nat) (st : MachineState) : Env :=
  Env.ofMachine st.data [(G m, 2368), (eqPP m, 8), (rP m, 1), (rP m + BitVec.ofNat 64 32, 128),
    (treesP m + BitVec.ofNat 64 (48 * t), 48), (grA m t task j, 1024)] (fun _ => 0) 0

variable {k : Nat} {m : MachineData} (hpre : PreX m) {b task t j : Nat} {st : MachineState}
  (h : At153 k m b task t j st)
include hpre h

omit h in
theorem rP32 : (rP m + BitVec.ofNat 64 32).toNat = (rP m).toNat + 32 ∧ (rP m).toNat + 160 ≤ 2 ^ 64 := by
  have hn := hpre.eNw (rP m, 160) (by simp [env0])
  unfold NoWrap at hn
  exact ⟨toNat_add_ofNat _ _ (by simp at hn; omega), hn⟩

theorem eq_wf : (EQ m t task j st).WF := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have htc := h.gi.tc
  have ht := h.gi.gw.t3
  have hg := grp_of htc ht h.gi.gw.jlt
  have hk : Kept m.dmem st.data.dmem := htc.cf.kept
  obtain ⟨e32, hn32⟩ := rP32 hpre
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  obtain ⟨eT, hmT, hnT, haT⟩ := treeR hP hk ht
  obtain ⟨hmE, hnE, haE⟩ := envQ hP (q := (eqPP m, 8)) (by simp [env0])
  obtain ⟨hmP, -, haP⟩ := envQ hP (q := (rP m, 160)) (by simp [env0])
  obtain ⟨-, hnT0, -⟩ := envQ hP (q := (treesP m, 144)) (by simp [env0])
  have hmR := (hP.gMap b task t j hg).of_kept hk
  have hnR := hP.gNw b task t j hg
  have aRZ := hpre.zGrp b task t j hg
  have aTP : Apart (treesP m) 144 (rP m) 160 := envAp hP (i := 7) (j := 10) (by decide) (by simp [env0])
  have aTE : Apart (treesP m) 144 (eqPP m) 8 := envAp hP (i := 7) (j := 11) (by decide) (by simp [env0])
  have aPE : Apart (rP m) 160 (eqPP m) 8 := envAp hP (i := 10) (j := 11) (by decide) (by simp [env0])
  have aRE := grpEnvAp hpre hg (q := (eqPP m, 8)) (by simp [env0])
  have aRP := grpEnvAp hpre hg (q := (rP m, 160)) (by simp [env0])
  have aRT := grpEnvAp hpre hg (q := (treesP m, 144)) (by simp [env0])
  dsimp only at haE haP hnT0 aRE aRP aRT hnE hmP
  unfold Apart at haE haP aRZ aTP aTE aPE aRE aRP aRT
  unfold NoWrap at hnT0 hnR
  obtain ⟨hm1, hn1⟩ := part_ok hmP (by unfold NoWrap; omega) hk (b := rP m) (n := 1) (by omega) (by omega)
  obtain ⟨hm32, hn32'⟩ := part_ok hmP (by unfold NoWrap; omega) hk (b := rP m + BitVec.ofNat 64 32) (n := 128)
    (by omega) (by omega)
  have a1 : Apart (G m) 2368 (eqPP m) 8 := by unfold Apart; omega
  have a2 : Apart (G m) 2368 (rP m) 1 := by unfold Apart; omega
  have a3 : Apart (G m) 2368 (rP m + BitVec.ofNat 64 32) 128 := by unfold Apart; rw [e32]; omega
  have a4 : Apart (G m) 2368 (treesP m + BitVec.ofNat 64 (48 * t)) 48 := by unfold Apart; omega
  have a5 : Apart (G m) 2368 (grA m t task j) 1024 := by unfold Apart; omega
  have a6 : Apart (eqPP m) 8 (rP m) 1 := by unfold Apart; omega
  have a7 : Apart (eqPP m) 8 (rP m + BitVec.ofNat 64 32) 128 := by unfold Apart; rw [e32]; omega
  have a8 : Apart (eqPP m) 8 (treesP m + BitVec.ofNat 64 (48 * t)) 48 := by unfold Apart; rw [eT]; omega
  have a9 : Apart (eqPP m) 8 (grA m t task j) 1024 := by unfold Apart; omega
  have a10 : Apart (rP m) 1 (rP m + BitVec.ofNat 64 32) 128 := by unfold Apart; rw [e32]; omega
  have a11 : Apart (rP m) 1 (treesP m + BitVec.ofNat 64 (48 * t)) 48 := by unfold Apart; rw [eT]; omega
  have a12 : Apart (rP m) 1 (grA m t task j) 1024 := by unfold Apart; omega
  have a13 : Apart (rP m + BitVec.ofNat 64 32) 128 (treesP m + BitVec.ofNat 64 (48 * t)) 48 := by
    unfold Apart; rw [eT, e32]; omega
  have a14 : Apart (rP m + BitVec.ofNat 64 32) 128 (grA m t task j) 1024 := by unfold Apart; rw [e32]; omega
  have a15 : Apart (treesP m + BitVec.ofNat 64 (48 * t)) 48 (grA m t task j) 1024 := by unfold Apart; rw [eT]; omega
  exact Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmE.of_kept hk, hnE⟩, ⟨hm1, hn1⟩, ⟨hm32, hn32'⟩, ⟨hmT, hnT⟩, ⟨hmR, hnR⟩, trivial⟩
    (by simp [EQ, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15])

theorem eq_match : Match (EQ m t task j st) SQ st.data := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have htc := h.gi.tc
  have hk : Kept m.dmem st.data.dmem := htc.cf.kept
  obtain ⟨hmG, -⟩ := mapG0 hP hk
  obtain ⟨e32, hn32⟩ := rP32 hpre
  have hal := hP.rAl
  have h0 : Match (EQ m t task j st) (init [2368, 8, 1, 128, 48, 1024] [(.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨htc.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial
      trivial trivial
  refine (((((h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)).withAlias
    ?_).withAlias ?_).withAlias ?_).withAlign (r := 3) (k := 5) ?_ |>.withAlias ?_).withAlias ?_
  · exact alias_ld (r0 := 0) (r := 1) rfl hmG (by decide) rfl htc.c2.c192
  · exact alias_ld (r0 := 0) (r := 2) rfl hmG (by decide) rfl htc.c2.c200
  · exact alias_ld (r0 := 0) (r := 3) rfl hmG (by decide) rfl htc.c2.c184
  · rw [Env.base_eq (b := rP m + BitVec.ofNat 64 32) (n := 128) rfl, e32]
    omega
  · rw [Env.base_eq (r := 4) rfl]
    show st.data.regs.get64 .r13 = _
    rw [h.r13]
    simp
  · rw [Env.base_eq (r := 5) rfl]
    show st.data.regs.get64 .r15 = _
    rw [h.r15]
    simp

/-- The branches of `wQ`, and the loads it makes. -/
theorem eq_conds :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)).eval (EQ m t task j st) =
      !GkrKnown.known m.dmem (onesP m t) (onesN m t) (span m * gK m task j) (span m) ∧
    (SBool.cmp .eq .W8 (.load 2 0 1) (.lit 1)).eval (EQ m t task j st) = rSome m ∧
    (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 0 8) (.load 1 0 8)) (.lit 0)).eval (EQ m t task j st) =
      decide (eqS m = 0) ∧
    (SBool.cmp .ult .W64 (.reg .r12) (.lit 128)).eval (EQ m t task j st) = false ∧
    (Sym.load 1 0 8).eval (EQ m t task j st) = eqS m ∧
    (∀ o, o + 8 ≤ 48 → (Sym.load 4 o 8).eval (EQ m t task j st) = tw m t o) ∧
    (∀ o, o + 8 ≤ 128 → (Sym.load 3 o 8).eval (EQ m t task j st) = at8 m (rP m) (32 + o)) := by
  have hP := hpre.toPre
  have htc := h.gi.tc
  have ht := h.gi.gw.t3
  have hk : Kept m.dmem st.data.dmem := htc.cf.kept
  obtain ⟨e32, hn32⟩ := rP32 hpre
  obtain ⟨-, hmT, -, -⟩ := treeR hP hk ht
  obtain ⟨hmE, -, -⟩ := envQ hP (q := (eqPP m, 8)) (by simp [env0])
  obtain ⟨hmP, hnP, haP⟩ := envQ hP (q := (rP m, 160)) (by simp [env0])
  dsimp only at hmE hmP hnP haP
  have k0 := hP.kNw
  unfold NoWrap at hnP k0
  unfold Apart at haP
  obtain ⟨hm32, -⟩ := part_ok hmP (by unfold NoWrap; omega) hk (b := rP m + BitVec.ofNat 64 32) (n := 128)
    (by omega) (by omega)
  have lE : (Sym.load 1 0 8).eval (EQ m t task j st) = eqS m :=
    (load_eq rfl (hmE.of_kept hk) (Nat.le_refl _)).trans
      (envKeepT hP htc.frame (q := (eqPP m, 8)) (by simp [env0]) (o := 0) (Nat.le_refl _))
  refine ⟨?_, ?_, ?_, ?_, lE, fun o ho => (load_eq rfl hmT ho).trans (treeW hP htc.frame ht ho), fun o ho => ?_⟩
  · show (low .W8 (BinOp.apply .and .W8 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax)) ==
      low .W8 (BitVec.ofNat 64 0)) = _
    exact al0 _ _ h.al
  · show (low .W8 ((EQ m t task j st).load 2 0 1) == low .W8 (BitVec.ofNat 64 1)) = rSome m
    have hb := byteOf_load (env := EQ m t task j st) (r := 2) (off := 0) (n := 1) (t := 0) (by decide) (by decide)
    rw [Env.base_eq (b := rP m) (n := 1) rfl, Env.ofMachine_mem0, show 0 + 0 = 0 from rfl, BitVec.add_zero] at hb
    have hget : st.data.dmem.get? (rP m) = m.dmem.get? (rP m) := htc.frame (rP m) fun hX => by
      have hw := frT_wr hX
      by_cases hz : InRange (Z m) 8200 (rP m)
      · rw [inRange_iff (by omega)] at hz
        omega
      · exact (hpre.wAp _ hw hz).1 (rP m, 160) (by simp [env0])
          (by rw [inRange_iff (by omega)]; omega : InRange (rP m) 160 (rP m))
    rw [show low .W8 ((EQ m t task j st).load 2 0 1) = (byteOf ((EQ m t task j st).load 2 0 1) 0).toBitVec from
      byte0 _, hb, hget]
    exact u8eq _
  · show (low .W64 (BinOp.apply .and .W64 ((Sym.load 1 0 8).eval _) ((Sym.load 1 0 8).eval _)) ==
      low .W64 (BitVec.ofNat 64 0)) = _
    rw [lE]
    exact eq0 _
  · show (low .W64 (st.data.regs.get64 .r12)).ult (low .W64 (BitVec.ofNat 64 128)) = false
    rw [h.r12]
    have hm128 := hP.rowsM t ht
    have hx : (span m * gK m task j * 4).toNat % 128 = 0 := by
      rw [hP.sp]
      simp [BitVec.toNat_mul]
      omega
    have hnp := h.np1
    generalize span m * gK m task j * 4 = X at hx hnp ⊢
    rw [BitVec.le_def] at hnp
    simp only [low_W64, BitVec.ult, BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits, Nat.reducePow,
      decide_eq_false_iff_not, Nat.not_lt]
    omega
  · refine (load_eq rfl hm32 ho).trans ?_
    rw [offG]
    exact envKeepT hP htc.frame (q := (rP m, 160)) (by simp [env0]) (by omega)

omit hpre h in
theorem snot (env : Env) (x : SBool) : (SBool.not x).eval env = !(x.eval env) := rfl

omit hpre in
/-- Not padded: within the rows and not known. -/
theorem np_of (hkn : GkrKnown.known m.dmem (onesP m t) (onesN m t) (span m * gK m task j) (span m) = false) :
    pad m t task j = false := by
  simp only [pad, decide_eq_false h.np1, hkn, Bool.or_false]

/-- `wQ`'s first leaf: no `r` and no `eq`, the group's end. -/
theorem q0 {st1 : MachineState} (hm1 : Match (EQ m t task j st) wQ.S0 st1.data) (hpc1 : st1.pc = Host.addrOf (k + 164))
    (hkn : GkrKnown.known m.dmem (onesP m t) (onesN m t) (span m * gK m task j) (span m) = false)
    (hrs : rSome m = false) (heq : eqS m = 0) : At164 k m b task t j st1 := by
  have hP := hpre.toPre
  have hgi := h.gi
  have htc := hgi.tc
  have hgw := hgi.gw
  have hk : Kept m.dmem st.data.dmem := htc.cf.kept
  obtain ⟨hmG, -⟩ := mapG0 hP hk
  have hwf := eq_wf hpre h
  ok_split wQ_0 with cs dx sp ww
  obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf ww (by decide) htc.cf
  have hfw : ∀ o, o + 8 ≤ 2368 → fwd m st1.data.dmem o = fwd m st.data.dmem o :=
    fun o ho => fwd_keep hP hf1 ho fun p hp => absurd hp limX_nil
  have hg := grp_of htc hgw.t3 hgw.jlt
  have tc1 := tc_keep hpre htc hf1 (fun p hp => absurd hp limX_nil) ((hm1.regs .rsp _ sp).trans (eval_ptr rfl 32))
    ((reg_cs hm1 cs (q := .rbp) rfl).trans htc.rbp) hcf1
  refine ⟨hpc1, tc_next tc1 fun q hq => (by
      rw [show st1.data.dmem = st1.data.dmem from rfl]
      exact (keepW hf1 (by
        have := hP.gNw b task t j hg
        unfold NoWrap at this
        rw [toNat_add_ofNat _ _ (by omega)]
        omega) fun p hp => absurd hp limX_nil).trans (htc.cur t j hg (.inr ⟨np_of h hkn, hrs⟩) q hq)),
    ⟨hgw.t3, hgw.jlt, (hfw 64 (by decide)).trans hgw.w64, (hfw 72 (by decide)).trans hgw.w72,
      (hfw 88 (by decide)).trans hgw.w88, (hfw 176 (by decide)).trans hgw.w176⟩,
    fun c hc e he c' hc' q hq => ?_, (reg_cs hm1 cs (q := .rbx) rfl).trans h.rbx, ?_,
    (reg_cs hm1 cs (q := .r13) rfl).trans h.r13, (reg_cs hm1 cs (q := .r15) rfl).trans h.r15⟩
  · rw [hfw _ (by unfold GkrMsgModel.accOff; omega), acc_eq0 heq]
    exact h.acc c hc e he c' hc' q hq
  · rw [hm1.regs .rdx _ dx]
    exact (load_eq rfl hmG (by decide)).trans hgi.w40

/-- `wQ`'s second leaf: no `r`, with `eq`: the first half group. -/
theorem q1 {st1 : MachineState} (hm1 : Match (EQ m t task j st) wQ.S1 st1.data) (hpc1 : st1.pc = Host.addrOf (k + 262))
    (hkn : GkrKnown.known m.dmem (onesP m t) (onesN m t) (span m * gK m task j) (span m) = false)
    (hrs : rSome m = false) (heq : eqS m ≠ 0) : At262 k m b task t j 0 st1 := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hgi := h.gi
  have htc := hgi.tc
  have hgw := hgi.gw
  have hk : Kept m.dmem st.data.dmem := htc.cf.kept
  obtain ⟨hmG, -⟩ := mapG0 hP hk
  have hwf := eq_wf hpre h
  obtain ⟨-, -, -, -, lE, -, -⟩ := eq_conds hpre h
  ok_split wQ_1 with kp ax dx sp r12 m408 m400 m56 ww rg
  obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf ww (by decide) htc.cf
  have hlim : ∀ p : BitVec 64, LimX (G m).toNat [(0, 56, 64), (0, 400, 416)] p →
      (G m).toNat + 56 ≤ p.toNat ∧ p.toNat < (G m).toNat + 64 ∨
      (G m).toNat + 400 ≤ p.toNat ∧ p.toNat < (G m).toNat + 416 := fun p hp => by
    simp only [limX_cons] at hp
    rcases hp with hp | hp | hp
    · exact .inl hp
    · exact .inr hp
    · exact absurd hp limX_nil
  have hfw : ∀ o, o + 8 ≤ 2368 → (o + 8 ≤ 56 ∨ 64 ≤ o ∧ o + 8 ≤ 400 ∨ 416 ≤ o) →
      fwd m st1.data.dmem o = fwd m st.data.dmem o :=
    fun o ho ho' => fwd_keep hP hf1 ho fun p hp => by have := hlim p hp; omega
  have hw1 : ∀ o, o + 8 ≤ 2368 → fwd m st1.data.dmem o = (loadSym wQ.S1.mem 0 o 8).eval (EQ m t task j st) :=
    fun o ho => hm1.word hwf (r := 0) (sz := 2368) (by rw [rg]; rfl) rfl ho
  have l80 : (Sym.load 0 80 8).eval (EQ m t task j st) = gK m task j :=
    (load_eq rfl hmG (by decide)).trans hgi.w80
  have tc1 := tc_keep hpre htc hf1 (fun p hp => by
      have := hlim p hp
      unfold Prot
      omega) ((hm1.regs .rsp _ sp).trans (eval_ptr rfl 32)) ((keep_reg hm1 kp .rbp (by simp)).trans htc.rbp) hcf1
  refine ⟨hpc1, ⟨⟨tc1, ⟨hgw.t3, hgw.jlt, (hfw 64 (by decide) (by decide)).trans hgw.w64,
      (hfw 72 (by decide) (by decide)).trans hgw.w72, (hfw 88 (by decide) (by decide)).trans hgw.w88,
      (hfw 176 (by decide) (by decide)).trans hgw.w176⟩, (hfw 40 (by decide) (by decide)).trans hgi.w40,
      (hfw 80 (by decide) (by decide)).trans hgi.w80⟩, np_of h hkn, hrs, heq, ?_, ?_, ?_,
      (keep_reg hm1 kp .r13 (by simp)).trans h.r13, (keep_reg hm1 kp .r15 (by simp)).trans h.r15⟩, by decide,
    fun c hc e he c' hc' q hq => (hfw _ (by unfold GkrMsgModel.accOff; omega) (by omega)).trans
      (h.acc c hc e he c' hc' q hq), (hm1.regs .rax _ ax).trans rfl, (hm1.regs .r12 _ r12).trans rfl⟩
  · rw [hw1 56 (by decide), m56]
    exact lE
  · rw [hw1 400 (by decide), m400]
    show BinOp.apply .add .W64 ((Sym.load 0 80 8).eval _) ((Sym.load 0 80 8).eval _) = _
    rw [l80, mul2]
    simp [kH]
  · rw [hw1 408 (by decide), m408]
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 ((Sym.load 0 80 8).eval _) (BitVec.ofNat 64 2))
      (BitVec.ofNat 64 1) = _
    rw [l80]
    simp only [BinOp.apply, low_W64, ext_W64, kH, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    rfl

/-- `wQ`'s fourth leaf: with `r`, the first fold turn. -/
theorem q3 {st1 : MachineState} (hm1 : Match (EQ m t task j st) wQ.S3 st1.data) (hpc1 : st1.pc = Host.addrOf (k + 195))
    (hkn : GkrKnown.known m.dmem (onesP m t) (onesN m t) (span m * gK m task j) (span m) = false)
    (hrs : rSome m = true) : At195 k m b task t j 0 st1 := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hgi := h.gi
  have htc := hgi.tc
  have hgw := hgi.gw
  have hwf := eq_wf hpre h
  obtain ⟨-, -, -, -, lE, lT, lR⟩ := eq_conds hpre h
  ok_split wQ_3 with kp bx sp r12 r13 r14 m56 msp ww rg
  obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf ww (by decide) htc.cf
  have hlim : ∀ p : BitVec 64, LimX (G m).toNat [(0, 56, 64), (0, 928, 1056)] p →
      (G m).toNat + 56 ≤ p.toNat ∧ p.toNat < (G m).toNat + 64 ∨
      (G m).toNat + 928 ≤ p.toNat ∧ p.toNat < (G m).toNat + 1056 := fun p hp => by
    simp only [limX_cons] at hp
    rcases hp with hp | hp | hp
    · exact .inl hp
    · exact .inr hp
    · exact absurd hp limX_nil
  have hfw : ∀ o, o + 8 ≤ 2368 → (o + 8 ≤ 56 ∨ 64 ≤ o ∧ o + 8 ≤ 928 ∨ 1056 ≤ o) →
      fwd m st1.data.dmem o = fwd m st.data.dmem o :=
    fun o ho ho' => fwd_keep hP hf1 ho fun p hp => by have := hlim p hp; omega
  have hw1 : ∀ o, o + 8 ≤ 2368 → fwd m st1.data.dmem o = (loadSym wQ.S3.mem 0 o 8).eval (EQ m t task j st) :=
    fun o ho => hm1.word hwf (r := 0) (sz := 2368) (by rw [rg]; rfl) rfl ho
  have tc1 := tc_keep hpre htc hf1 (fun p hp => by
      have := hlim p hp
      unfold Prot
      omega) ((hm1.regs .rsp _ sp).trans (eval_ptr rfl 32)) ((keep_reg hm1 kp .rbp (by simp)).trans htc.rbp) hcf1
  refine ⟨hpc1, ⟨⟨tc1, ⟨hgw.t3, hgw.jlt, (hfw 64 (by decide) (by decide)).trans hgw.w64,
      (hfw 72 (by decide) (by decide)).trans hgw.w72, (hfw 88 (by decide) (by decide)).trans hgw.w88,
      (hfw 176 (by decide) (by decide)).trans hgw.w176⟩, (hfw 40 (by decide) (by decide)).trans hgi.w40,
      (hfw 80 (by decide) (by decide)).trans hgi.w80⟩,
    fun c hc e he c' hc' q hq => (hfw _ (by unfold GkrMsgModel.accOff; omega) (by omega)).trans
      (h.acc c hc e he c' hc' q hq), np_of h hkn, hrs, ?_, fun e he hh hh2 => ?_,
    (hm1.regs .rbx _ bx).trans (eval_ptr rfl 800), (hm1.regs .r13 _ r13).trans (eval_ptr rfl 1056), ?_,
    (keep_reg hm1 kp .r15 (by simp)).trans h.r15⟩, by decide, (hm1.regs .r12 _ r12).trans rfl,
    fun q hq => absurd hq (by omega)⟩
  · rw [hw1 56 (by decide), m56]
    exact lE
  · have hs := beq_iff_eq.mp (List.all_eq_true.mp msp (2 * e + hh) (List.mem_range.mpr (by omega)))
    rw [show 928 + 16 * e + 8 * hh = 928 + 8 * (2 * e + hh) by omega, hw1 _ (by omega), hs,
      lR _ (by omega)]
    unfold rV
    congr 1
    omega
  · rw [hm1.regs .r14 _ r14]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 224) (BinOp.apply .add .W64 ((Sym.load 4 8 8).eval _)
      (BinOp.apply .shl .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 6))) = _
    rw [lT 8 (by decide), h.r14, shl6]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.add_comm _ _

/-- `wQ`'s last leaf: known, the group padded. -/
theorem q4 {st1 : MachineState} (hm1 : Match (EQ m t task j st) wQ.S4 st1.data) (hpc1 : st1.pc = Host.addrOf (k + 164))
    (hkn : GkrKnown.known m.dmem (onesP m t) (onesN m t) (span m * gK m task j) (span m) = true) :
    At164 k m b task t j st1 := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hgi := h.gi
  have htc := hgi.tc
  have hgw := hgi.gw
  have ht := hgw.t3
  have hg := grp_of htc ht hgw.jlt
  have hnR := hP.gNw b task t j hg
  have aRZ := hpre.zGrp b task t j hg
  unfold Apart at aRZ
  unfold NoWrap at hnR
  have hk : Kept m.dmem st.data.dmem := htc.cf.kept
  obtain ⟨hmG, -⟩ := mapG0 hP hk
  have hwf := eq_wf hpre h
  have hpad : pad m t task j = true := by simp only [pad, hkn, Bool.or_true]
  ok_split wQ_4 with cs dx sp ww rg st0
  have hf := hm1.sameOutside_within hwf ww
  have hf' : SameOutside st.data.dmem st1.data.dmem (fun p : BitVec 64 =>
      (grA m t task j).toNat ≤ p.toNat ∧ p.toNat < (grA m t task j).toNat + 1024) :=
    hf.mono fun p ⟨q, hq, b', sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      simp only [EQ, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact ⟨h1, by omega⟩
  clear hf
  have hcf1 : CallFrame m (SA m) (svWs m) st1.data :=
    htc.cf.keep hf' (fun p hp j hj hh => by
      have := svWs_in hP p hp j hj
      omega) hm1.df (hm1.kept hwf)
  have hv : ∀ q < 128, word st1.data.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) = grpW m t task j q :=
    fun q hq => by
      rw [hm1.word hwf (r := 5) (sz := 1024) (by rw [rg]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp st0 q (List.mem_range.mpr hq))]
      simp only [grpW, hpad, ↓reduceIte]
      split <;> rfl
  have tc1 := tc_grp hpre htc hg hf' (fun p hp => .inl (by rw [inRange_iff (by omega)]; exact hp))
    (fun q hq => .inr (hv q hq)) ((hm1.regs .rsp _ sp).trans (eval_ptr rfl 32))
    ((reg_cs hm1 cs (q := .rbp) rfl).trans htc.rbp) hcf1
  have hfw : ∀ o, o + 8 ≤ 2368 → fwd m st1.data.dmem o = fwd m st.data.dmem o :=
    fun o ho => fwd_keep hP hf' ho fun p hp => by omega
  refine ⟨hpc1, tc_next tc1 hv, ⟨ht, hgw.jlt, (hfw 64 (by decide)).trans hgw.w64,
    (hfw 72 (by decide)).trans hgw.w72, (hfw 88 (by decide)).trans hgw.w88,
    (hfw 176 (by decide)).trans hgw.w176⟩, fun c hc e he c' hc' q hq => ?_,
    (reg_cs hm1 cs (q := .rbx) rfl).trans h.rbx, ?_, (reg_cs hm1 cs (q := .r13) rfl).trans h.r13,
    (reg_cs hm1 cs (q := .r15) rfl).trans h.r15⟩
  · rw [hfw _ (by unfold GkrMsgModel.accOff; omega), acc_pad hpad]
    exact h.acc c hc e he c' hc' q hq
  · rw [hm1.regs .rdx _ dx]
    exact (load_eq rfl hmG (by decide)).trans hgi.w40

omit hpre h in
/-- **Back from a group's `known`**: padded, the group's end, the first half group, or the first fold turn. -/
theorem s153 (hp : Placed code k) : S153 k := by
  intro m hpre b task t j st h
  obtain ⟨cAL, cTag, cEq, c128, -, -, -⟩ := eq_conds hpre h
  refine walk_then hp wQ (eq_wf hpre h) (by walk_ret) h.pc (eq_match hpre h) ⟨fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · have e1 := hc.1
    have e2 := hc.2.1
    have e3 := hc.2.2.1
    simp only at e1 e2 e3
    rw [cEq] at e1
    rw [snot, cTag] at e2
    rw [cAL] at e3
    exact .done _ (.inl (q0 hpre h hm1 hpc1 (by simpa using e3) (by simpa using e2) (by simpa using e1)))
  · have e1 := hc.1
    have e2 := hc.2.1
    have e3 := hc.2.2.1
    simp only at e1 e2 e3
    rw [cEq] at e1
    rw [snot, cTag] at e2
    rw [cAL] at e3
    exact .done _ (.inr (.inr (q1 hpre h hm1 hpc1 (by simpa using e3) (by simpa using e2) (by simpa using e1))))
  · have e1 := hc.1
    simp only at e1
    rw [c128] at e1
    cases e1
  · have e2 := hc.2.1
    have e3 := hc.2.2.1
    simp only at e2 e3
    rw [snot, cTag] at e2
    rw [cAL] at e3
    exact .done _ (.inr (.inl (q3 hpre h hm1 hpc1 (by simpa using e3) (by simpa using e2))))
  · have e3 := hc.1
    simp only at e3
    rw [cAL] at e3
    exact .done _ (.inl (q4 hpre h hm1 hpc1 (by simpa using e3)))

end

end

end X86.Pilot.NC13BodyG
