/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.Grind

  **`sumcheck`'s grind** (part 4, labels 212 to 217, 333 to 414, 483 to 495): from `Gd k`, `grinding_bits` of the
  numerator inlined (`gd_ok`, to the call's cut `G413` at label 412), then `grind_check(transcript, bits)`
  (`gcall_ok`); from `Gd0 k`, `grind_check(transcript, 0)`, which succeeds (`gd0_ok`). `Ok` goes to `Smp k`
  (`Msg.rp_some`); `Err` to `Ge k` at label 483, which frees the polynomial (`DeallocSpecTC.site`, none for capacity
  `0`) and goes to `Er` (`ge_ok`); the panic is `sumcheck`'s (`Acc.fail`, `Msg.fail`). The `Err` side's no-panic
  (`Acc.notFail`, `Msg.notFail`) and Model `none` (`Acc.run_none`) are `Model.lean`'s named lemmas.

  ## Main definitions

  * `Ge`: the cut after `grind_check`'s `Err` (label 483); `G413`: the cut before its call (label 412)

  ## Main results

  * `Tr.pre`, `bits_lt2`, `bits_le`, `gd0_ok`, `gd_ok`, `gcall_ok`, `ge_ok`, `grind_ok`
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.Run
import Rv64mcFaithful.ProofF.Transcript.Sumcheck.Model
import Rv64mcFaithful.ProofF.Transcript.Sumcheck.CallKeep
import Rv64mcFaithful.ProofF.Transcript.Sumcheck.GrindBits

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.GenF.Verifier.Transcript.Sumcheck (Link tmpl)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open LeanVM.Parameters (E)

variable {X : Ctx} {need : Nat}

/-- **The transcript as a callee at `sp` takes it.** -/
theorem Tr.pre (O : X.Ok need) {r : Reg → Word} {M : MachineState} (F : Fr X r M) {t : Model.TState}
    (T : Tr X t M) : TranscPre X.env X.sp (X.regs .x11) t X.bs M := by
  have hTP := F.1.2.1.2.1
  have hx2 := F.2.1
  have hle : X.sp.toNat ≤ (X.regs .x2).toNat := by rw [hx2, O.sp_toNat]; omega
  refine ⟨T.1, hTP.2.1.of_sp_le hle, ?_, hTP.2.2.2⟩
  rw [T.2]
  exact hTP.2.2.1.of_sp_le hle

/-- **After `grind_check`'s `Err`** (label 483): the round's state at `Gd`, the grind's Model `none` without its
panic, the error word in `a0`. -/
def Ge (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q poly t2 bp, Loop X k pt c tk Q r M ∧ HpP X Q bp M ∧ Msg X k c tk poly t2 ∧ Poly X poly bp M ∧
    (Model.TM.grindCheck (bits X k)).run t2 = none ∧ ¬ grindFail (bits X k) t2 ∧ (r .x10).toNat < errVariants

/-- Below `2`, the grind is of no bits. -/
theorem bits_lt2 {k : Nat} (hn : X.numer k < 2) : bits X k = 0 := by
  unfold bits Model.grindingBitsRust
  rw [ite_eq_left (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega)]

theorem grind_zero (t : Model.TState) : (Model.TM.grindCheck 0).run t = some ((), t) := by
  simp [StateT.run, Model.TM.grindCheck]

set_option rv_sym.heap true in
/-- **No grind** (labels 212 to 217): `grind_check(transcript, 0)`, which succeeds, to `Smp k`. -/
theorem gd0_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {nG : Nat}
    (hG : GrindCheckC X.env p L.grindCheck.idx nG) (hnG : 0x150 + nG ≤ need) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame}
    (hS : ∀ R M, Smp X k R M → At X p i Q rest 830 R M)
    {R : Reg → Word} {M : MachineState} (h : Gd0 X k R M) : At X p i Q rest 424 R M := by
  obtain ⟨pt, c, tk, Qp, poly, t2, bp, hLp, hH, hM, T, hPo, hn⟩ := h
  have F := hLp.1
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hsp := O.sp_toNat
  have hnr := O.room
  have hng := O.need_ge
  have hpre := Tr.pre O F T
  have hRg := hLp.2.2.2.1
  obtain ⟨r18, r19, r20, r21, r22, r24, r26, r27⟩ := hRg
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  have hb0 : bits X k = 0 := bits_lt2 hn
  unfold At
  rv_introT hx2
  rv_symTH hp stop [830, 966] with [hL, hnG] using [hG t2 X.bs]
  · exact F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [r19]; exact T.1
  · rw [r19]; exact hpre.2.2.1
  · rw [r19]; exact hpre.2.2.2
  · intro fr st r' m' h
    exact (h.2.1 rfl).elim
  all_goals
    have e0 : ((UnOp.sext Width.b4).eval 0#64).toNat = 0 := by decide
    rw [e0, grind_zero] at hret1_16
    obtain ⟨h10, hT1, hq1⟩ := hret1_16
  · have hf := frame_wT O r19 (by decide) hret1_14
    obtain ⟨hL1, hH1, hP1⟩ := cut_callT O C hf hLp hH hPo hret1_15 hret1_17
      (r' := Tactic.rf (r1 .x0) (r1 .x1) (X.top + 18446744073709551280#64) (r1 .x3) (r1 .x4) (r1 .x5)
        (r1 .x6) (r1 .x7) (R .x8) (R .x9) (r1 .x10) (r1 .x11) (r1 .x12) (r1 .x13) (r1 .x14)
        (r1 .x15) (r1 .x16) (r1 .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23)
        (R .x24) (R .x25) (R .x26) (R .x27) (r1 .x28) (r1 .x29) (r1 .x30) (r1 .x31))
      ⟨r18, r19, r20, r21, r22, r24, r26, r27⟩ rfl
    rw [r19] at hT1 hq1
    exact hS _ _ ⟨pt, c, tk, Qp, poly, t2, bp, hL1, hH1, Msg.rp_some hM (by rw [hb0, grind_zero]), ⟨hT1, hq1.trans T.2⟩,
      hP1⟩
  · exact absurd (h10.trans r18.symm) hc

/-- **Before `grind_check`'s call** (label 412): the round's state at `Gd`, the transcript in `a0`, the bits in `a1`. -/
def G413 (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q poly t2 bp, Loop X k pt c tk Q r M ∧ HpP X Q bp M ∧ Msg X k c tk poly t2 ∧ Tr X t2 M ∧
    Poly X poly bp M ∧ r .x10 = X.regs .x11 ∧ r .x11 = BitVec.ofNat 64 (bits X k)

theorem bits_le (k : Nat) : bits X k ≤ 125 := by
  unfold bits Model.grindingBitsRust; split <;> simp only <;> omega

theorem numer_lt (k : Nat) : X.numer k < 2 ^ 64 := by
  unfold Ctx.numer Model.usizeAdd; exact BitVec.isLt _

theorem ult_numer {k : Nat} (hn : 2 ≤ X.numer k) :
    BinOp.ult.eval 0#64 (BitVec.ofNat 64 (X.numer k)) + 18446744073709551615#64 = 0#64 := by
  have e : (BitVec.ofNat 64 (X.numer k)).toNat = X.numer k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (numer_lt k)]
  rw [Proof.Transcript.GrindingBits.ult_eval, e, ite_eq_left (by simp; omega)]
  rfl

set_option rv_sym.heap true in
/-- **`grinding_bits` inlined** (labels 333 to 412): the numerator's bits in `a1`, to `G413`. -/
theorem gd_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (O : X.Ok need) {k : Nat} {Q : State rvIsa → Prop} {rest : List Frame}
    (h413 : ∀ R M, G413 X k R M → At X p i Q rest 824 R M)
    {R : Reg → Word} {M : MachineState} (h : Gd X k R M) : At X p i Q rest 666 R M := by
  obtain ⟨pt, c, tk, Qp, poly, t2, bp, hLp, hH, hM, T, hPo, h14, hn⟩ := h
  have F := hLp.1
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  obtain ⟨-, h8, h10, h18, h20, -⟩ := hLp.2.2.1
  simp only [Ctx.at_eq, BitVec.reduceAdd] at h8 h10 h18 h20
  have hu := ult_numer hn
  rw [← h14] at hu
  have hN := numer_lt (X := X) k
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  unfold At
  rv_introT hx2
  rv_symTH hp stop [824]
  · exfalso
    rw [hu, BitVec.or_zero, h14] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN] at this
    rw [show (18446744073709551615#64 : Word).toNat = 2 ^ 64 - 1 from rfl] at this
    simp at this; omega
  · exact absurd hu hc
  · obtain ⟨-, -, -, -, -, -, hRg⟩ := hLp.2.2
    refine h413 _ _ ⟨pt, c, tk, Qp, poly, t2, bp, ⟨Fr.loc O F (FrameW.refl _ M) rfl rfl, hLp.2.1, hLp.2.2.1,
      hLp.2.2.2.1, hLp.2.2.2.2⟩, hH, hM, T, hPo, hLp.2.2.2.1.2.1, ?_⟩
    show grindExpr (R .x14 + 18446744073709551615#64) (M.getMem (X.top + 18446744073709551312#64) +
      M.getMem (X.top + 18446744073709551312#64) <<< 32) (M.getMem (X.top + 18446744073709551304#64) +
      M.getMem (X.top + 18446744073709551304#64) <<< 32) (M.getMem (X.top + 18446744073709551296#64) +
      M.getMem (X.top + 18446744073709551296#64) <<< 32) (M.getMem (X.top + 18446744073709551288#64) +
      M.getMem (X.top + 18446744073709551288#64) <<< 32) = _
    rw [h20, h18, h10, h8, h14, grindExpr_eq hn hN]

set_option rv_sym.heap true in
/-- **`grind_check(transcript, bits)`** (labels 413, 414): `Smp k`, its `Err` to `Ge k`, or its panic, `sumcheck`'s. -/
theorem gcall_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {nG : Nat}
    (hG : GrindCheckC X.env p L.grindCheck.idx nG) (hnG : 0x150 + nG ≤ need) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame} (hstop : Stop X p Q)
    (hS : ∀ R M, Smp X k R M → At X p i Q rest 830 R M) (hE : ∀ R M, Ge X k R M → At X p i Q rest 966 R M)
    {R : Reg → Word} {M : MachineState} (h : G413 X k R M) : At X p i Q rest 824 R M := by
  obtain ⟨pt, c, tk, Qp, poly, t2, bp, hLp, hH, hM, T, hPo, h10, h11⟩ := h
  have F := hLp.1
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hsp := O.sp_toNat
  have hnr := O.room
  have hng := O.need_ge
  have hpre := Tr.pre O F T
  have hAc := hLp.2.2.2.2.2.1
  have hk := hLp.2.2.2.2.1
  have hRg := hLp.2.2.2.1
  have hb := bits_le (X := X) k
  have e11 : (R .x11).toNat = bits X k := by rw [h11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  unfold At
  rv_introT hx2
  rv_symTH hp stop [830, 966] with [hL, hnG] using [hG t2 X.bs]
  · exact F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [h10]; exact T.1
  · rw [h10]; exact hpre.2.2.1
  · rw [h10]; exact hpre.2.2.2
  · intro fr st r' m' h
    have h2 : grindFail (R .x11).toNat t2 := h.2
    rw [e11] at h2
    exact hstop fr st r' m' ⟨h.1, .inr (Acc.fail hAc hk (Msg.fail hM h2))⟩
  all_goals
    rw [e11] at hret1_16
    have hf := frame_wT O h10 (by decide) hret1_14
    obtain ⟨hL1, hH1, hP1⟩ := cut_callT O C hf hLp hH hPo hret1_15 hret1_17
      (r' := Tactic.rf (r1 .x0) (r1 .x1) (X.top + 18446744073709551280#64) (r1 .x3) (r1 .x4) (r1 .x5)
        (r1 .x6) (r1 .x7) (R .x8) (R .x9) (r1 .x10) (r1 .x11) (r1 .x12) (r1 .x13) (r1 .x14)
        (r1 .x15) (r1 .x16) (r1 .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23)
        (R .x24) (R .x25) (R .x26) (R .x27) (r1 .x28) (r1 .x29) (r1 .x30) (r1 .x31)) hRg rfl
    rcases hgg : (Model.TM.grindCheck (bits X k)).run t2 with _ | ⟨⟨⟩, t3⟩ <;> rw [hgg] at hret1_16
  · obtain ⟨hw, hnf⟩ := hret1_16
    exact hE _ _ ⟨pt, c, tk, Qp, poly, t2, bp, hL1, hH1, hM, hP1, hgg, hnf, GrindCheckC.err_lt hw⟩
  · exact absurd (hret1_16.1.trans (by rw [hRg.1])) hc
  · exact absurd (hc.trans (by rw [hRg.1])) (GrindCheckC.err_ne_ok hret1_16.1)
  · obtain ⟨-, hT1, hq1⟩ := hret1_16
    rw [h10] at hT1 hq1
    exact hS _ _ ⟨pt, c, tk, Qp, poly, t3, bp, hL1, hH1, Msg.rp_some hM hgg, ⟨hT1, hq1.trans T.2⟩, hP1⟩

/-- The heap's top at most `t` where every block in use ends by `t`. -/
theorem hi_le_of_stops {ae : AllocEnv} {g : LHeap} {lv : List Hole} (hg : GhostOk ae g lv) {b0 : Hole} (hb0 : b0 ∈ lv)
    {t : Nat} (h : ∀ b ∈ lv, b.stop ≤ t) : g.list.hi ≤ t := by
  have hk := hg.2.2.1.block b0 hb0
  have h0 := h b0 hb0
  simp only [Hole.stop] at hk h0
  by_cases ht : t ≤ g.list.top
  · exact hg.2.2.1.hi_le (by omega) ht h
  · have := hg.2.2.1.hi_le_top; omega

/-- A frame slot is outside a step's write set at `sp`. -/
theorem slot_stepW (O : X.Ok need) {lv : List Hole} {o : Nat} (ho : o < 0x150) :
    ¬ StepW X.env lv X.sp (X.at_ o) := by
  have := O.at_toNat ho; have := O.sp_toNat; have := O.room'
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  rintro (h | h | h | ⟨h1, h2, -⟩)
  · omega
  · exact h
  · omega
  · omega

set_option rv_sym.heap true in
/-- **`grind_check`'s `Err`** (labels 483 to 495): the error word to `s7`, the polynomial freed, to `Er`. -/
theorem ge_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) {needF : Nat}
    (hDe : DeallocSpecTC X.env p L.deallocate.idx needF) (hnF : 0x150 + needF ≤ need) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame} (hE : ∀ R M, Er X R M → At X p i Q rest 994 R M)
    {R : Reg → Word} {M : MachineState} (h : Ge X k R M) : At X p i Q rest 966 R M := by
  obtain ⟨pt, c, tk, Qp, poly, t2, bp, hLp, hH, hM, hPo, hgn, hnf, h10⟩ := h
  obtain ⟨F, hEq, hFx, hRg, hk, hAc, hPt⟩ := hLp
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hsp := O.sp_toNat
  have hnr := O.room
  have hng := O.need_ge
  simp only [GenF.Needs.Verifier.Transcript.Sumcheck] at hng
  have hae := O.alloc
  have hAd : allocA.toNat = X.env.alloc.heap := by rw [hae]; rfl
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have hrn := hAc.run_none hk (Msg.rp_none hM hgn)
  have hnf' := hAc.notFail hk (Msg.rp_none hM hgn) (Msg.notFail hM hnf)
  obtain ⟨h0, -, -, -, -, -, -, -, -, -⟩ := hFx
  obtain ⟨r18, r19, r20, r21, r22, r24, r26, r27⟩ := hRg
  obtain ⟨h60, h90, h88, -, -, hin, hnl⟩ := hPt
  obtain ⟨g, hA, hfr, hst⟩ := hH
  obtain ⟨buf', hbuf', rfl⟩ := hPo.blocks
  obtain ⟨cap, ptr, -, -, hcap, hptr, -, -, hlt, hpl, -, -, -, -⟩ := hPo
  rw [hcap, hptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hbuf'
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, Ctx.at_eq, BitVec.add_assoc, BitVec.reduceAdd]
    at hcap hptr
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  unfold At
  rcases hbuf' with ⟨hc0, rfl⟩ | ⟨hcp, b, rfl, hba, hbs⟩
  · -- no buffer
    have hcap0 : cap = 0 := by simp only [GenF.Layouts.E.byteSize] at hc0; omega
    subst hcap0
    rv_introT hx2
    rv_symTH hp stop [994]
    · exact hE _ _ ⟨Fr.loc O F (FrameW.refl _ M) rfl rfl, ⟨Qp, ⟨g, hA, hi_le_of_stops hA.1 (List.mem_cons_self ..)
        hst⟩, h88, h90, hin, hnl⟩, h0, r22, r24, hrn, hnf', h10⟩
    · exact absurd hcap hc
  · simp only [List.singleton_append] at hA hfr
    obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 (List.mem_cons_self ..)
    have hgD := hDe.site hae (b := b) (lv := b :: X.pb Qp :: X.live)
      (List.mem_cons_self ..) (List.erase_cons_head ..) hd' hAd
    simp only [GenF.Layouts.E.byteSize] at hcp hbs hpl
    have hc16 : (BitVec.ofNat 64 cap <<< 4).toNat = 16 * cap := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hSt : X.env.Static M := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hwf := hW.winFacts
    unfold WinFacts at hwf
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, -⟩ := hwf
    rv_introT hx2
    rv_symTH hp stop [994] with [hL] using [hgD]
    · exfalso
      rw [hcap] at hc
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
      simp at this; omega
    · exact ⟨hA⟩
    · show alignSize (M.getMem (X.top + 18446744073709551440#64) <<< 4).toNat = _
      rw [hcap, hc16, hbs]
    · rw [r22]
      have hM1 : FrameW (fun y => StepW X.env (X.pb Qp :: X.live) X.sp y ∨ y = allocA) M
          (m1.setMem allocA (m1.getMem allocA - r1 .x11)) := fun y hy => by
        simp only [not_or] at hy
        rw [MachineState.getMem_setMem_ne hy.2]
        exact hret1_14 y hy.1
      have hWU : ∀ y, (StepW X.env (X.pb Qp :: X.live) X.sp y ∨ y = allocA) → WrU X y := fun y h => by
        rcases h with h | rfl
        · exact h.heapW (fun c hc _ => List.mem_cons_of_mem _ hc) (by rw [F.2.1]; omega)
        · exact HeapW.static (by rw [hAd]) (by rw [hAd]; omega)
      have hs : ∀ y, (StepW X.env (X.pb Qp :: X.live) X.sp y ∨ y = allocA) →
          y.toNat < X.top.toNat - 0x68 ∨ X.top.toNat ≤ y.toNat := fun y h => by
        left
        rcases h with h | rfl
        · rcases h with h | h | h | ⟨h1, h2, -⟩
          · omega
          · exact h.elim
          · omega
          · omega
        · rw [hAd]; omega
      have hsl : ∀ o, o < 0x150 → (m1.setMem allocA (m1.getMem allocA - r1 .x11)).getMem (X.at_ o) =
          M.getMem (X.at_ o) := fun o ho => hM1 _ fun h => h.elim (slot_stepW O ho) (at_ne_A O ho)
      have hSt' : X.env.Static (m1.setMem allocA (m1.getMem allocA - r1 .x11)) :=
        X.env.static_frameW hSt hM1 fun a ha => by
          rcases ha with h | rfl
          · exact h.static_apart
          · rw [hAd]; omega
      have hA1 := hret1_18.get
      exact hE _ _ ⟨Fr.keepU O F hM1 hWU hs hSt' (by simp only [MachineState.code_setMem]; exact hret1_19) rfl,
        ⟨Qp, ⟨_, hA1, hi_le_of_stops hA1.1 (List.mem_cons_self ..) hst⟩, (hsl _ (by decide)).trans h88,
          (hsl _ (by decide)).trans h90, hin, hnl⟩, (hsl _ (by decide)).trans h0, rfl, r24, hrn, hnf', h10⟩

/-- **Part 4**: from `Gd k` or `Gd0 k`, `Smp k`, `Er` or the stop (`Parts.grind`). -/
theorem grind_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {nG needF : Nat}
    (hG : GrindCheckC X.env p L.grindCheck.idx nG) (hnG : 0x150 + nG ≤ need)
    (hDe : DeallocSpecTC X.env p L.deallocate.idx needF) (hnF : 0x150 + needF ≤ need)
    {Q : State rvIsa → Prop} {rest : List Frame} (hstop : Stop X p Q) (k : Nat)
    (hS : ∀ R M, Smp X k R M → At X p i Q rest 830 R M) (hE : ∀ R M, Er X R M → At X p i Q rest 994 R M) :
    (∀ R M, Gd X k R M → At X p i Q rest 666 R M) ∧ ∀ R M, Gd0 X k R M → At X p i Q rest 424 R M :=
  ⟨fun _ _ h => gd_ok hp O (fun _ _ h' => gcall_ok hp hL O C hG hnG hstop hS
    (fun _ _ h'' => ge_ok hp hL O hDe hnF hE h'') h') h, fun _ _ h => gd0_ok hp hL O C hG hnG hS h⟩

end Rv64mc.ProofF.Transcript.Sumcheck
