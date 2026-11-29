module

public import X86.Pilot.NC13BodyA
import all X86.Pilot.NC13Walks
public meta import X86.Code.F.New_call_13
public meta import X86.Sym

/-!
# `gkr::Layer::pass`'s pool task (`New_call_13`): back from a half group's `known`

`wC i` (`s270'`): the half group's rows in `ones`, to the next half group or the group's end; else the rows' bounds
checks (the traps, refuted by `kH_bound`) and `SplitEq::lanes` at `2 k + i`, through `lanes`' call step (`LanesOk`,
`NC13BodyLanes.lanes_step`'s statement).
-/

namespace X86.Pilot.NC13BodyA2

open X86.Sym X86.Cfg X86.Code.F.New_call_13 X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv
  X86.Pilot.NC13Steps1 X86.Pilot.NC13Steps2 X86.Pilot.NC13Task X86.Pilot.NC13Steps3 X86.Pilot.NC13Steps3b
  X86.Pilot.NC13BodyInv X86.Pilot.NC13BodyKit X86.Pilot.NC13BodyN X86.Pilot.NC13BodyA
open X86.Pilot.GkrMsgModel (addA)

@[expose] public section

theorem keepsSub {S : SState} {qs qs' : List Reg64} (h : keeps S qs = true) (hs : ∀ q ∈ qs', q ∈ qs) :
    keeps S qs' = true :=
  List.all_eq_true.mpr fun q hq => List.all_eq_true.mp h q (hs q hq)

theorem shl6 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 6) = x <<< 6 := by
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl]

theorem shl4 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 4) = x <<< 4 := by
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]

theorem addE (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem subE (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem wC_w : writesWithin wC0.S0 [] = true ∧ writesWithin wC1.S0 [] = true := by decide +kernel

theorem addA_zA (a : GkrMsgModel.A8) : addA a zA = a := by
  funext e c q
  simp [addA, zA]

section
variable [Host]

/-- Tree `t`'s region: mapped, not wrapping, apart from the stack. -/
theorem treeRA {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {t : Nat} (ht : t < 3) :
    (treesP m + BitVec.ofNat 64 (48 * t)).toNat = (treesP m).toNat + 48 * t ∧
      Mapped d (treesP m + BitVec.ofNat 64 (48 * t)) 48 ∧ NoWrap (treesP m + BitVec.ofNat 64 (48 * t)) 48 ∧
      ((Z m).toNat + 8200 ≤ (treesP m).toNat ∨ (treesP m).toNat + 144 ≤ (Z m).toNat) := by
  obtain ⟨hmT, hnT, haT⟩ := envQ hpre (q := (treesP m, 144)) (by simp [env0])
  dsimp only at hmT hnT haT
  unfold NoWrap at hnT
  unfold Apart at haT
  have e : (treesP m + BitVec.ofNat 64 (48 * t)).toNat = (treesP m).toNat + 48 * t :=
    toNat_add_ofNat _ _ (by omega)
  obtain ⟨h1, h2⟩ := part_ok hmT (by unfold NoWrap; omega) hk (b := treesP m + BitVec.ofNat 64 (48 * t)) (n := 48)
    (by omega) (by omega)
  exact ⟨e, h1, h2, by omega⟩

/-- Tree `t`'s word `o`, kept. -/
theorem treeWA {m : MachineData} (hpre : Pre m) {b task : Nat} {d : DataMem}
    (hf : SameOutside m.dmem d (FrT m b task)) {t o : Nat} (ht : t < 3) (ho : o + 8 ≤ 48) :
    word d (treesP m + BitVec.ofNat 64 (48 * t) + BitVec.ofNat 64 o) = tw m t o := by
  rw [offG]
  exact envKeepT hpre hf (q := (treesP m, 144)) (by simp [env0]) (by omega)

/-- `SplitEq::lanes` called from the frame (`NC13BodyLanes.lanes_step`'s statement). -/
def LanesOk : Prop :=
  ∀ {k i : Nat} {m : MachineData}, PreX m → EqPre m → ∀ {b task t j : Nat}, Grp m b task t j → eqS m ≠ 0 →
    ∀ {kk : BitVec 64}, kk ∈ [gK m task j, gK m task j * 2, gK m task j * 2 + 1] → ∀ {env : Env} {st : MachineState},
    CallFrame m (SA m) (svWs m) st.data → Stop.Ok env k st (.call lanesL i) →
    rspOf st.data = G m + BitVec.ofNat 64 24 → st.data.regs.get64 .rdi = G m + BitVec.ofNat 64 1056 →
    st.data.regs.get64 .rsi = eqS m → st.data.regs.get64 .rdx = kk → ∀ {X : BitVec 64 → Prop},
    SameOutside m.dmem st.data.dmem X → (∀ p, X p → Wr m p) →
    Spec (Labels.label lanesL) SplitEqLanes.Pre SplitEqLanes.Post → ∀ {R : MachineState → Prop},
    (∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = G m + BitVec.ofNat 64 32 →
      SameOutside st.data.dmem st'.data.dmem (fun p => (G m).toNat - 744 ≤ p.toNat ∧ p.toNat < (G m).toNat + 24 ∨
        (G m).toNat + 1056 ≤ p.toNat ∧ p.toNat < (G m).toNat + 1184) →
      CallFrame m (SA m) (svWs m) st'.data →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      (∀ e < 8, ∀ c < 2, fwd m st'.data.dmem (1056 + 16 * e + 8 * c) = eqL m kk e c) →
      Eventually (step1 Host.exe) R st') → Eventually (step1 Host.exe) R st

/-- `wC i`'s environment: the frame and tree `t`. -/
abbrev ET (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Env :=
  Env.ofMachine st.data [(G m, 2368), (treesP m + BitVec.ofNat 64 (48 * t), 48)] (fun _ => 0)
    (Host.addrOf (k + 286)).toBitVec

/-- What `lanes` and the walk before it write, as numbers. -/
theorem lanesX_z {m : MachineData} (hpre : Pre m) {p : BitVec 64}
    (h : LimX (G m).toNat [(0, 24, 32)] p ∨ ((G m).toNat - 744 ≤ p.toNat ∧ p.toNat < (G m).toNat + 24 ∨
      (G m).toNat + 1056 ≤ p.toNat ∧ p.toNat < (G m).toNat + 1184)) :
    (Z m).toNat ≤ p.toNat ∧ p.toNat < (Z m).toNat + 8200 ∧ ¬ Prot m p := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  unfold Prot
  rcases h with h | h
  · rw [limX_cons] at h
    rcases h with h | h
    · simp only at h
      omega
    · exact absurd h limX_nil
  · omega

/-- The lanes leaf of `wC i`: through `SplitEq::lanes` to its return (286). -/
theorem s270_lanes {k : Nat} (hL : LanesOk) (hln : Spec (Labels.label lanesL) SplitEqLanes.Pre SplitEqLanes.Post)
    {m : MachineData} (hpre : PreX m) (heqp : EqPre m) {b task t j i : Nat} {st : MachineState}
    (h : At270 k m b task t j i st) {S : SState} {st1 : MachineState} (hm1 : Match (ET k m t st) S st1.data)
    (hwf : (ET k m t st).WF) (hpc1 : Stop.Ok (ET k m t st) k st1 (.call lanesL 286))
    (kp : keeps S [.rbp, .r15] = true) (dx : S.reg .rdx = some (.reg .rbx)) (si : S.reg .rsi = some (.load 0 56 8))
    (di : S.reg .rdi = some (.ptr 0 1056)) (sp : S.reg .rsp = some (.ptr 0 24)) (r12 : S.reg .r12 = some (.lit i))
    (r13 : S.reg .r13 = some (.ptr 0 1056))
    (r14 : S.reg .r14 = some (.bin .add .W64 (.load 1 8 8) (.bin .shl .W64 (.bin .shl .W64 (.reg .rbx) (.lit 6))
      (.lit 4))))
    (ww : writesWithin S [(0, 24, 32)] = true)
    (hnk : GkrKnown.known m.dmem (onesP m t) (onesN m t) (kH m task j i <<< 4) 16 = false) :
    Eventually (step1 Host.exe) (At286 k m b task t j i) st1 := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hni := h.ni
  have hgi := hni.gi
  have htc := hgi.tc
  have hgw := hgi.gw
  have ht := hgw.t3
  have hk : Kept m.dmem st.data.dmem := htc.cf.kept
  obtain ⟨hmG, -⟩ := mapG0 hP hk
  obtain ⟨-, hmT, -, -⟩ := treeRA hP hk ht
  obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf ww (by decide) htc.cf
  have hg := grp_of htc ht hgw.jlt
  have hkk : kH m task j i ∈ [gK m task j, gK m task j * 2, gK m task j * 2 + 1] := by
    unfold kH
    split <;> simp
  have hrP : (Sym.load 1 8 8).eval (ET k m t st) = rowsP m t :=
    (load_eq (r := 1) rfl hmT (by decide)).trans (treeWA hP htc.frame ht (by decide))
  refine hL hpre heqp hg hni.eq hkk hcf1 hpc1 ((hm1.regs .rsp _ sp).trans (eval_ptr rfl 24))
    ((hm1.regs .rdi _ di).trans (eval_ptr rfl 1056))
    ((hm1.regs .rsi _ si).trans ((load_eq rfl hmG (by decide)).trans hni.w56))
    ((hm1.regs .rdx _ dx).trans h.rbx) (htc.frame.trans hf1) (fun p hp => wr_lim hP hp) hln
    fun st2 hpc2 hsp2 hf2 hcf2 hcs2 hlanes => .done _ ?_
  have hf12 := hf1.trans hf2
  have hfw : ∀ o, o + 8 ≤ 2368 → 32 ≤ o → (o + 8 ≤ 1056 ∨ 1184 ≤ o) →
      fwd m st2.data.dmem o = fwd m st.data.dmem o := fun o ho h32 h2 =>
    fwd_keep hP hf12 ho fun p hp => by
      rcases hp with hp | hp
      · rw [limX_cons] at hp
        rcases hp with hp | hp
        · simp only at hp
          omega
        · exact absurd hp limX_nil
      · omega
  refine ⟨hpc2, ⟨tc_keep hpre htc hf12 (fun p hp => lanesX_z hP hp) hsp2
    ((hcs2 .rbp rfl).trans ((keep_reg hm1 kp .rbp (by simp)).trans htc.rbp)) hcf2,
    ⟨ht, hgw.jlt, (hfw 64 (by decide) (by decide) (by decide)).trans hgw.w64,
      (hfw 72 (by decide) (by decide) (by decide)).trans hgw.w72,
      (hfw 88 (by decide) (by decide) (by decide)).trans hgw.w88,
      (hfw 176 (by decide) (by decide) (by decide)).trans hgw.w176⟩,
    (hfw 40 (by decide) (by decide) (by decide)).trans hgi.w40,
    (hfw 80 (by decide) (by decide) (by decide)).trans hgi.w80⟩, hni.np, hni.rs, hni.eq,
    (hfw 56 (by decide) (by decide) (by decide)).trans hni.w56,
    (hfw 400 (by decide) (by decide) (by decide)).trans hni.w400,
    (hfw 408 (by decide) (by decide) (by decide)).trans hni.w408, h.i2,
    fun c hc e he c' hc' q hq => (hfw _ (by unfold GkrMsgModel.accOff; omega) (by omega)
      (by unfold GkrMsgModel.accOff; omega)).trans (h.acc c hc e he c' hc' q hq), hnk, hlanes,
    (hcs2 .r12 rfl).trans ((hm1.regs .r12 _ r12).trans rfl),
    (hcs2 .r13 rfl).trans ((hm1.regs .r13 _ r13).trans (eval_ptr rfl 1056)), ?_,
    (hcs2 .r15 rfl).trans ((keep_reg hm1 kp .r15 (by simp)).trans hni.r15)⟩
  rw [hcs2 .r14 rfl, hm1.regs .r14 _ r14]
  show BinOp.apply .add .W64 ((Sym.load 1 8 8).eval (ET k m t st))
    (BinOp.apply .shl .W64 (BinOp.apply .shl .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 6))
      (BitVec.ofNat 64 4)) = _
  rw [hrP, h.rbx, shl6, shl4, addE, ← BitVec.shiftLeft_add]

/-- **Back from a half group's `known`**: in `ones`, the next half group or the group's end; else `lanes`. -/
theorem s270' {k : Nat} (hp : Placed code k) (hL : LanesOk)
    (hln : Spec (Labels.label lanesL) SplitEqLanes.Pre SplitEqLanes.Post) : S270 k := by
  intro m hpre heqp b task t j i st h
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hni := h.ni
  have hgi := hni.gi
  have htc := hgi.tc
  have hgw := hgi.gw
  have ht := hgw.t3
  have hk : Kept m.dmem st.data.dmem := htc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  obtain ⟨eT, hmT, hnT, haT⟩ := treeRA hP hk ht
  have aGT : Apart (G m) 2368 (treesP m + BitVec.ofNat 64 (48 * t)) 48 := by unfold Apart; omega
  have hwf : (ET k m t st).WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmT, hnT⟩, trivial⟩ (by simp [ET, aGT])
  have hm : ∀ i' : Nat, st.data.regs.get64 .r12 = BitVec.ofNat 64 i' →
      Match (ET k m t st) (((init [2368, 48] [(.rsp, .ptr 0 32), (.r12, .lit i')]).withAlign 0 5).withAlias
        (.reg .r13) 1 0) st.data := fun i' h12 => by
    have h0 : Match (ET k m t st) (init [2368, 48] [(.rsp, .ptr 0 32), (.r12, .lit i')]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨htc.rsp.trans (eval_ptr rfl 32).symm, h12, trivial⟩ trivial
        trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)).withAlias ?_
    rw [Env.base_eq (r := 1) rfl]
    show st.data.regs.get64 .r13 = _
    rw [hni.r13]
    simp
  have hg := grp_of htc ht hgw.jlt
  have hkb := kH_bound hP ht h.i2 hni.np
  have hi2 := h.i2
  have hrN : (Sym.load 1 16 8).eval (ET k m t st) = rowsN m t :=
    (load_eq (r := 1) rfl hmT (by decide)).trans (treeWA hP htc.frame ht (by decide))
  have hrx := h.rbx
  have hknown : ∀ c : Bool,
      (SBool.not (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0))).eval (ET k m t st) = c →
      GkrKnown.known m.dmem (onesP m t) (onesN m t) (kH m task j i <<< 4) 16 = c := fun c hc => by
    have h' : (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax))
      (BitVec.ofNat 64 0)) = c := hc
    rw [al_test h.al, Bool.not_not] at h'
    exact h'
  have hlt : (SBool.cmp .ult .W64 (.load 1 16 8) (.bin .shl .W64 (.reg .rbx) (.lit 6))).eval (ET k m t st) = false := by
    show CmpOp.apply .ult .W64 ((Sym.load 1 16 8).eval (ET k m t st))
      (BinOp.apply .shl .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 6)) = false
    rw [hrN, hrx, shl6]
    simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_false_iff_not]
    omega
  have hle : (SBool.or (SBool.cmp .ult .W64 (.bin .sub .W64 (.load 1 16 8) (.bin .shl .W64 (.reg .rbx) (.lit 6)))
      (.lit 63)) (SBool.cmp .eq .W64 (.bin .sub .W64 (.load 1 16 8) (.bin .shl .W64 (.reg .rbx) (.lit 6)))
      (.lit 63))).eval (ET k m t st) = false := by
    show (CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 ((Sym.load 1 16 8).eval (ET k m t st))
        (BinOp.apply .shl .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 6))) (BitVec.ofNat 64 63) ||
      CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 ((Sym.load 1 16 8).eval (ET k m t st))
        (BinOp.apply .shl .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 6))) (BitVec.ofNat 64 63)) = false
    rw [hrN, hrx, shl6, subE]
    have hs : (rowsN m t - kH m task j i <<< 6).toNat = (rowsN m t).toNat - (kH m task j i <<< 6).toNat := by
      rw [BitVec.toNat_sub]
      have := (kH m task j i <<< 6).isLt
      omega
    simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
    refine ⟨?_, ?_⟩
    · rw [hs, BitVec.toNat_ofNat]
      simp only [Width.bits, Nat.reducePow, Nat.reduceMod]
      omega
    · intro he
      have := congrArg BitVec.toNat he
      rw [hs, BitVec.toNat_ofNat] at this
      omega
  obtain rfl | rfl : i = 0 ∨ i = 1 := by have := h.i2; omega
  · ok_split wC0_ok with kp0 ax0 sp0 r120 mem0 rg0 kp1 ax1 sp1 r121 r141 mem1 rg1 kp2 ax2 sp2 r122 r142 mem2 rg2 kp3
      ax3 dx3 si3 di3 sp3 r123 r133 r143 ret3 ww3 rg3
    refine walk_then hp wC0 hwf (by walk_ret) h.pc (hm 0 h.r12) ⟨fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
      fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
    · -- Known: the second half group.
      have hkn := hknown _ hc.1
      obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf wC_w.1 (by decide) htc.cf
      have hfw : ∀ o, o + 8 ≤ 2368 → fwd m st1.data.dmem o = fwd m st.data.dmem o :=
        fun o ho => fwd_keep hP hf1 ho fun p hp => absurd hp limX_nil
      refine .done _ (.inl ⟨rfl, hpc1, ⟨⟨tc_keep hpre htc hf1 (fun p hp => absurd hp limX_nil)
        ((hm1.regs .rsp _ sp0).trans (eval_ptr rfl 32)) ((keep_reg hm1 kp0 .rbp (by simp)).trans htc.rbp) hcf1,
        ⟨ht, hgw.jlt, (hfw 64 (by decide)).trans hgw.w64, (hfw 72 (by decide)).trans hgw.w72,
          (hfw 88 (by decide)).trans hgw.w88, (hfw 176 (by decide)).trans hgw.w176⟩,
        (hfw 40 (by decide)).trans hgi.w40, (hfw 80 (by decide)).trans hgi.w80⟩, hni.np, hni.rs, hni.eq,
        (hfw 56 (by decide)).trans hni.w56, (hfw 400 (by decide)).trans hni.w400,
        (hfw 408 (by decide)).trans hni.w408, (keep_reg hm1 kp0 .r13 (by simp)).trans hni.r13,
        (keep_reg hm1 kp0 .r15 (by simp)).trans hni.r15⟩, by decide, fun c hc e he c' hc' q hq => ?_,
        (hm1.regs .rax _ ax0).trans rfl, (hm1.regs .r12 _ r120).trans rfl⟩)
      rw [hfw _ (by unfold GkrMsgModel.accOff; omega), h.acc c hc e he c' hc' q hq, accH_succ]
      simp only [halfA, hkn, ↓reduceIte, addA_zA]
    · exact absurd ((Eq.symm hc.1).trans hlt) (by decide)
    · exact absurd ((Eq.symm hc.1).trans hle) (by decide)
    · exact Eventually.mono (s270_lanes hL hln hpre heqp h hm1 hwf hpc1 (keepsSub kp3 (by simp)) dx3 si3 di3 sp3 r123
        r133 r143 ww3 (hknown _ hc.2.2.1)) fun _ h' => .inr (.inr h')
  · ok_split wC1_ok with kp0 ax0 bx0 dx0 sp0 r120 mem0 rg0 kp1 ax1 sp1 r121 r141 mem1 rg1 kp2 ax2 sp2 r122 r142 mem2
      rg2 kp3 ax3 dx3 si3 di3 sp3 r123 r133 r143 ret3 ww3 rg3
    refine walk_then hp wC1 hwf (by walk_ret) h.pc (hm 1 h.r12) ⟨fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
      fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
    · -- Known: the group's end.
      have hkn := hknown _ hc.1
      obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf wC_w.2 (by decide) htc.cf
      have hfw : ∀ o, o + 8 ≤ 2368 → fwd m st1.data.dmem o = fwd m st.data.dmem o :=
        fun o ho => fwd_keep hP hf1 ho fun p hp => absurd hp limX_nil
      have tc1 := tc_next htc fun q hq => htc.cur t j hg (.inr ⟨hni.np, hni.rs⟩) q hq
      refine .done _ (.inr (.inl ⟨rfl, hpc1, tc_keep hpre tc1 hf1 (fun p hp => absurd hp limX_nil)
        ((hm1.regs .rsp _ sp0).trans (eval_ptr rfl 32)) ((keep_reg hm1 kp0 .rbp (by simp)).trans htc.rbp) hcf1,
        ⟨ht, hgw.jlt, (hfw 64 (by decide)).trans hgw.w64, (hfw 72 (by decide)).trans hgw.w72,
          (hfw 88 (by decide)).trans hgw.w88, (hfw 176 (by decide)).trans hgw.w176⟩,
        fun c hc e he c' hc' q hq => ?_, ?_, ?_, (keep_reg hm1 kp0 .r13 (by simp)).trans hni.r13,
        (keep_reg hm1 kp0 .r15 (by simp)).trans hni.r15⟩))
      · rw [hfw _ (by unfold GkrMsgModel.accOff; omega), h.acc c hc e he c' hc' q hq,
          ← accH_two hni.np hni.rs hni.eq, accH_succ m t task j 1 c]
        simp only [halfA, hkn, ↓reduceIte, addA_zA]
      · rw [hm1.regs .rbx _ bx0]
        exact (load_eq rfl hmG (by decide)).trans htc.w48
      · rw [hm1.regs .rdx _ dx0]
        exact (load_eq rfl hmG (by decide)).trans hgi.w40
    · exact absurd ((Eq.symm hc.1).trans hlt) (by decide)
    · exact absurd ((Eq.symm hc.1).trans hle) (by decide)
    · exact Eventually.mono (s270_lanes hL hln hpre heqp h hm1 hwf hpc1 (keepsSub kp3 (by simp)) dx3 si3 di3 sp3 r123
        r133 r143 ww3 (hknown _ hc.2.2.1)) fun _ h' => .inr (.inr h')

end

end

end X86.Pilot.NC13BodyA2
