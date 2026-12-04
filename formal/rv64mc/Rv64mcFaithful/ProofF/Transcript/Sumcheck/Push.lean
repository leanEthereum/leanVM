/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.Push

  **`sumcheck`'s push** (part 5 up to `poly_eval`, labels 415 to 442): the polynomial's header loaded and the
  sample inlined, the ground challenge taken or the sponge permuted by `duplex` (`smp_ok`, to `S430` at label 430;
  `TranscriptAtH.sample_take`, `take_none`, `of_duplex`, `sample_squeeze`); the challenge stored into the point's
  buffer and the point's length at `0x98` (`push_ok`, to `P441`; the grow at label 456 is dead, `k < n`); then
  `poly_eval(poly, e)` (`eval_ok`, to `P443`). The free and the latch are `Latch.lean`'s.

  ## Main definitions

  * `S430`, `P441`, `P443`: the cuts at labels 430, 441 and 443
  * `RgN`, `LoopN`: the loop's registers and words once round `k`'s challenge is pushed

  ## Main results

  * `at_a0`, `at_a8`, `at_b0`, `wT_static`, `Poly.cap_ne`, `s430_of`, `LoopN.callT`
  * `smp_ok`, `push_ok`, `eval_ok`
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.Grind
import Rv64mcFaithful.ProofF.Transcript.Sumcheck.PushKeep
import Rv64mcFaithful.ProofF.Shared.Lemmas.Slice

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.GenF.Verifier.Transcript.Sumcheck (Link tmpl)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Shared.Contracts (PolyEvalC ESliceH)
open LeanVM.Parameters (E)

variable {X : Ctx} {need : Nat}

/-- **After the sample** (label 430): the round's state at `Smp k`, the transcript past the sample, the polynomial's
header in `s0`, `s7`, `s9`, the challenge's limbs in `a2`, `a3`. -/
def S430 (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q poly t3 bp, Loop X k pt c tk Q r M ∧ HpP X Q bp M ∧
    (Model.TM.sumcheckRoundPoly X.count c (X.e k)).run tk = some (poly, t3) ∧
    Tr X { t3 with sponge := t3.sponge.sample.2 } M ∧ Poly X poly bp M ∧
    r .x8 = M.getMem (X.at_ 0xa0) ∧ r .x23 = M.getMem (X.at_ 0xa8) ∧ r .x25 = M.getMem (X.at_ 0xb0) ∧
    r .x12 = (Model.limbs t3.sponge.sample.1).1 ∧ r .x13 = (Model.limbs t3.sponge.sample.1).2

theorem at_a0 (X : Ctx) : X.at_ 0xa0 = X.top + 18446744073709551440#64 := by rw [Ctx.at_eq]; rfl
theorem at_a8 (X : Ctx) : X.at_ 0xa8 = X.top + 18446744073709551448#64 := by rw [Ctx.at_eq]; rfl
theorem at_b0 (X : Ctx) : X.at_ 0xb0 = X.top + 18446744073709551456#64 := by rw [Ctx.at_eq]; rfl

/-- A transcript method's write set is apart from the static data. -/
theorem wT_static (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {y : Word} (h : WT X y) :
    y.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ y.toNat := by
  have := O.sp_toNat; have := O.room'; have := X.env.layout; have := X.env.alloc_ok; have := C.aw
  have hwf := O.win.winFacts; unfold WinFacts at hwf
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem tr_wT : WT X (X.regs .x11) := .inr ⟨le_refl _, by omega⟩

/-- The polynomial's capacity is not `usize::MAX` (label 418's `Err` niche test). -/
theorem Poly.cap_ne {poly : List E} {bp : List Hole} {M : MachineState} (h : Poly X poly bp M) :
    M.getMem (X.top + 18446744073709551440#64) ≠ 18446744073709551615#64 := by
  obtain ⟨cap, ptr, -, -, hcap, -, -, -, hlt, hpl, -, -, -, -⟩ := h
  simp only [GenF.Layouts.Vec.cap, BitVec.add_zero] at hcap
  simp only [GenF.Layouts.E.byteSize] at hpl
  rw [← at_a0, hcap]
  intro he
  have := congrArg BitVec.toNat he
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
  simp at this; omega

/-- **`S430` from `Smp`'s state** after a run writing only the transcript's write set (`WT`). -/
theorem s430_of (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {k : Nat} {pt : List E} {c : E}
    {tk : Model.TState} {Qp : Word} {poly : List E} {t3 : Model.TState} {bp : List Hole} {r r' : Reg → Word}
    {M M' : MachineState} (hLp : Loop X k pt c tk Qp r M) (hH : HpP X Qp bp M) (hPo : Poly X poly bp M)
    (hf : FrameW (WT X) M M') (hst : X.env.Static M') (hc : M'.code = M.code) (hR : Rg X k r')
    (r2 : r' .x2 = X.sp) (hrp : (Model.TM.sumcheckRoundPoly X.count c (X.e k)).run tk = some (poly, t3))
    (hT : Tr X { t3 with sponge := t3.sponge.sample.2 } M')
    (h8 : r' .x8 = M.getMem (X.top + 18446744073709551440#64))
    (h23 : r' .x23 = M.getMem (X.top + 18446744073709551448#64))
    (h25 : r' .x25 = M.getMem (X.top + 18446744073709551456#64))
    (h12 : r' .x12 = (Model.limbs t3.sponge.sample.1).1) (h13 : r' .x13 = (Model.limbs t3.sponge.sample.1).2) :
    S430 X k r' M' := by
  obtain ⟨hL1, hH1, hP1⟩ := cut_callT O C hf hLp hH hPo hst hc hR r2
  refine ⟨pt, c, tk, Qp, poly, t3, bp, hL1, hH1, hrp, hT, hP1, ?_, ?_, ?_, h12, h13⟩
  · rw [slot_callT O C hf (by decide), at_a0]; exact h8
  · rw [slot_callT O C hf (by decide), at_a8]; exact h23
  · rw [slot_callT O C hf (by decide), at_b0]; exact h25

set_option rv_sym.heap true in
/-- **The inline sample** (labels 415 to 429): the polynomial's header loaded, the ground challenge taken or the
sponge permuted (`duplex`), to `S430`. -/
theorem smp_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {nD : Nat}
    (hD : DuplexC X.env p L.duplex.idx nD) (hnD : 0x150 + nD ≤ need) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame}
    (h430 : ∀ R M, S430 X k R M → At X p i Q rest 860 R M)
    {R : Reg → Word} {M : MachineState} (h : Smp X k R M) : At X p i Q rest 830 R M := by
  obtain ⟨pt, c, tk, Qp, poly, t3, bp, hLp, hH, hrp, T, hPo⟩ := h
  have F := hLp.1
  have hRg := hLp.2.2.2.1
  obtain ⟨r18, r19, r20, r21, r22, r24, r26, r27⟩ := id hRg
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt0 : X.env.Static (M.setMem (X.regs .x11) 0#64) :=
    X.env.static_setMem F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (wT_static O C tr_wT)
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hsp := O.sp_toNat
  have hnr := O.room
  have hng := O.need_ge
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  have hcap := hPo.cap_ne
  have hbs : ∀ b ∈ X.bs, b.addr + b.size ≤ (X.regs .x11).toNat ∨
      (X.regs .x11).toNat + GenF.Layouts.Transcript.byteSize ≤ b.addr := fun b hb => (C.bsa b hb).1
  have hf0 : FrameW (WT X) M (M.setMem (X.regs .x11) 0#64) := (FrameW.refl _ M).setMem tr_wT
  have hq0 : proofAddr (M.setMem (X.regs .x11) 0#64) (X.regs .x11) = X.q := by
    have hT8 := T.1.nowrap
    simp only [GenF.Layouts.Transcript.byteSize] at hT8
    have e : (X.regs .x11 + 328#64).toNat = (X.regs .x11).toNat + 328 := by
      rw [BitVec.toNat_add, show (328#64 : Word).toNat = 328 from rfl, Nat.mod_eq_of_lt (by omega)]
    unfold proofAddr
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e]; omega))]
    exact T.2
  have hc0 : (M.setMem (X.regs .x11) 0#64).code = M.code := by simp only [MachineState.code_setMem]
  have K : Unit → (Loop X k pt c tk Qp R M ∧ HpP X Qp bp M ∧ Tr X t3 M ∧ Poly X poly bp M ∧
      (Model.TM.sumcheckRoundPoly X.count c (X.e k)).run tk = some (poly, t3)) := fun _ => ⟨hLp, hH, T, hPo, hrp⟩
  clear F hLp hH T hPo hrp
  have ha8 : (R .x19).toNat % 8 = 0 := by rw [r19]; exact C.a8
  have haw := C.aw
  have hast := C.ast
  rw [← r19] at haw hast
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have hwf := O.win.winFacts
  unfold WinFacts at hwf
  unfold At
  rv_introT hx2
  rv_symTH hp stop [860, 994] with [hL, hnD] using [hD t3.sponge]
  · exact absurd (hc.trans r18) hcap
  · -- a ground challenge: taken
    obtain ⟨hLp, hH, T, hPo, hrp⟩ := K ()
    rw [r19] at hc ⊢
    rcases T.1.ground_cases with ⟨-, h0⟩ | ⟨e, hg, -, -, -⟩
    · rw [h0] at hc; exact absurd (by decide) hc
    obtain ⟨-, h8, h16, hT1⟩ := T.1.sample_take hbs hg
    exact h430 _ _ (s430_of O C hLp hH hPo hf0 hSt0 hc0
      ⟨r18, rfl, r20, r21, r22, r24, r26, r27⟩ rfl hrp ⟨hT1, hq0⟩ rfl rfl rfl h8 h16)
  all_goals
    obtain ⟨hLp, hH, T, hPo, hrp⟩ := K ()
    rw [r19] at hc
    have hg : t3.sponge.ground = none := by
      rcases T.1.ground_cases with ⟨hg, -⟩ | ⟨e, -, h1, -, -⟩
      · exact hg
      · rw [h1] at hc; exact absurd hc (by decide)
    have hT0 := T.1.take_none hbs hg
  · rw [r19]; exact hSt0
  · rw [r19]; exact TranscriptStep.sponge0 hT0
  · rw [r19] at hret1_14 hret1_16 hret1_17 ⊢
    have hf1 := frame_wT O rfl (by decide) hret1_14
    have hf := hf0.trans hf1 fun _ h => h
    have hT8 := hT0.nowrap
    simp only [GenF.Layouts.Transcript.byteSize] at hT8
    have hast := C.ast
    have hqs := C.qs
    have hT2 := hT0.of_duplex hbs hret1_16 hret1_14 (by
        rw [show X.top + 18446744073709551280#64 = X.sp from rfl, hsp]
        simp only [GenF.Layouts.Transcript.byteSize]; omega) (by
        rw [hq0, show X.top + 18446744073709551280#64 = X.sp from rfl, hsp]
        unfold Ctx.q proofAddr
        simp only [GenF.Layouts.Proof.byteSize, GenF.Layouts.Transcript.proof]; omega)
    obtain ⟨h24, h32, hT3⟩ := TranscriptAtH.sample_squeeze hg hT2
    have e : (X.regs .x11 + 328#64).toNat = (X.regs .x11).toNat + 328 := by
      rw [BitVec.toNat_add, show (328#64 : Word).toNat = 328 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hq1 : proofAddr m1 (X.regs .x11) = X.q := by
      refine (hret1_14 _ fun hw => ?_).trans hq0
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [e] at h1 h2
        rw [show X.top + 18446744073709551280#64 = X.sp from rfl, hsp] at h2
        omega
      · rw [e] at h2; simp only [GenF.Layouts.Sponge.byteSize] at h2; omega
    exact h430 _ _ (s430_of O C hLp hH hPo hf hret1_15 (hret1_17.trans hc0)
      ⟨r18, rfl, r20, r21, r22, r24, r26, r27⟩ rfl hrp ⟨hT3, hq1⟩ rfl rfl rfl h24 h32)

/-- **The loop's registers after round `k`'s push**: as `Rg X k` but `k + 1` in `s11`. -/
def RgN (X : Ctx) (k : Nat) (r : Reg → Word) : Prop :=
  r .x18 = 0xffffffffffffffff#64 ∧ r .x19 = X.regs .x11 ∧ r .x20 = 1#64 ∧
    r .x21 = X.regs .x14 + 0xffffffffffffffff#64 ∧ r .x22 = allocA ∧ r .x24 = allocA + 8#64 ∧
    r .x26 = X.eqAt k ∧ r .x27 = BitVec.ofNat 64 (k + 1)

/-- **Round `k` pushed**: the first `k + 1` rounds' point `pt` in the point's buffer, its length at `0x98`. -/
def LoopN (X : Ctx) (k : Nat) (pt : List E) (c : E) (tk : Model.TState) (Q : Word) (r : Reg → Word)
    (M : MachineState) : Prop :=
  Fr X r M ∧ Eqs X M ∧ Fx X M ∧ RgN X k r ∧ k < X.n ∧ Acc X (k + 1) pt c tk ∧ Pt X (k + 1) pt Q M ∧
    M.getMem (X.at_ 0x98) = BitVec.ofNat 64 (k + 1)

/-- **Before `poly_eval`'s call** (label 441): round `k`'s challenge `e` pushed, the polynomial's slice in `a0`, `a1`,
`e`'s limbs in `a2`, `a3`. -/
def P441 (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt t' Q poly e bp, LoopN X k pt (Model.polyEvalRust poly e) t' Q r M ∧ HpP X Q bp M ∧ Poly X poly bp M ∧
    Tr X t' M ∧ r .x8 = M.getMem (X.at_ 0xa0) ∧ r .x10 = M.getMem (X.at_ 0xa8) ∧
    r .x11 = M.getMem (X.at_ 0xb0) ∧
    r .x23 = M.getMem (X.at_ 0xa8) ∧ r .x12 = (Model.limbs e).1 ∧ r .x13 = (Model.limbs e).2

set_option rv_sym.heap true in
/-- **The point's push** (labels 430 to 440). -/
theorem push_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame}
    (h441 : ∀ R M, P441 X k R M → At X p i Q rest 882 R M)
    {R : Reg → Word} {M : MachineState} (h : S430 X k R M) : At X p i Q rest 860 R M := by
  obtain ⟨pt, c, tk, Qp, poly, t3, bp, hLp, hH, hrp, T, hPo, h8, h23, h25, h12, h13⟩ := h
  have F := hLp.1
  obtain ⟨r18, r19, r20, r21, r22, r24, r26, r27⟩ := id hLp.2.2.2.1
  obtain ⟨h60, h90, h88, hlen, hel, hin, hnl⟩ := id hLp.2.2.2.2.2.2
  have hk := hLp.2.2.2.2.1
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hsp := O.sp_toNat
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  simp only [Ctx.at_eq, BitVec.reduceAdd] at h60 h88
  have K : Unit → (Loop X k pt c tk Qp R M ∧ HpP X Qp bp M ∧ Tr X { t3 with sponge := t3.sponge.sample.2 } M ∧
      Poly X poly bp M ∧ (Model.TM.sumcheckRoundPoly X.count c (X.e k)).run tk = some (poly, t3)) :=
    fun _ => ⟨hLp, hH, T, hPo, hrp⟩
  clear F hLp hH T hPo hrp hel
  unfold At
  rv_introT hx2
  have hn24 := Fr.n_lt (K ()).1.1
  have hkn : BitVec.ofNat 64 k ≠ BitVec.ofNat 64 X.n := fun he => by
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have hwf := O.win.winFacts
  unfold WinFacts at hwf
  have hin' := hin
  unfold InHeapB Ctx.pb at hin'
  simp only [GenF.Layouts.E.byteSize] at hin'
  have hal16 := le_alignSize (16 * X.n)
  have hA : (M.getMem (X.top + 18446744073709551376#64) + R .x27 <<< 4).toNat = Qp.toNat + 16 * k := by
    rw [h60, r27, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hA8 : (M.getMem (X.top + 18446744073709551376#64) + R .x27 <<< 4 + 8#64).toNat = Qp.toNat + 16 * k + 8 := by
    rw [BitVec.toNat_add, hA, show (8#64 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  rv_symTH hp stop [882, 912]
  · exact absurd (r27.symm.trans (hc.trans h88)) hkn
  rv_symTH hp stop [882]
  · rw [inWindow_iff, hA]; omega
  · exact hW.noCodeAt_of_code rfl (by rw [inWindow_iff, hA]; omega) (by decide)
  · rw [inWindow_iff, hA8]; omega
  · exact hW.noCodeAt_of_code (by simp only [MachineState.code_setMem]) (by rw [inWindow_iff, hA8]; omega)
      (by decide)
  obtain ⟨hLp, ⟨g, hAl, hfr, hstp⟩, T, hPo, hrp⟩ := K ()
  obtain ⟨F, hE, hFx, -, -, hAc, ⟨p60, p90, p88, -, hel, -, -⟩⟩ := hLp
  rw [h60, r27] at hA hA8 ⊢
  have hl : ∀ b ∈ X.live, b ∈ bp ++ X.pb Qp :: X.live := fun b hb =>
    List.mem_append_right _ (List.mem_cons_of_mem _ hb)
  have hQ : X.pb Qp ∈ bp ++ X.pb Qp :: X.live := List.mem_append_right _ (List.mem_cons_self ..)
  have e98 : X.top + 18446744073709551432#64 = X.at_ 0x98 := by rw [Ctx.at_eq]; rfl
  rw [e98]
  set A := Qp + BitVec.ofNat 64 k <<< 4 with hAd
  have hf : FrameW (WQ X Qp) M (((M.setMem A (R .x12)).setMem (A + 8#64) (R .x13)).setMem (X.at_ 0x98)
      (BitVec.ofNat 64 k + 1#64)) :=
    (((FrameW.refl _ M).setMem (.inl ⟨by rw [hA]; omega, by rw [hA]; omega⟩)).setMem
      (.inl ⟨by rw [hA8]; omega, by rw [hA8]; omega⟩)).setMem (.inr rfl)
  have hst := X.env.static_frameW F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hf fun a h => wQ_static O hAl.1 hQ h
  have hs : ∀ o, o < 0x150 → o ≠ 0x98 → (((M.setMem A (R .x12)).setMem (A + 8#64) (R .x13)).setMem (X.at_ 0x98)
      (BitVec.ofNat 64 k + 1#64)).getMem (X.at_ o) = M.getMem (X.at_ o) := fun o h1 h2 =>
    hf _ (slot_wQ O hAl.1 hQ h1 h2)
  have h98 : X.at_ 0x98 ≠ A ∧ X.at_ 0x98 ≠ A + 8#64 := by
    have := O.at_toNat (o := 0x98) (by decide)
    exact ⟨Tactic.ne_of_toNat (by rw [hA]; omega), Tactic.ne_of_toNat (by rw [hA8]; omega)⟩
  have hel' : ∀ j (hj : j < (pt ++ [t3.sponge.sample.1]).length),
      EAtH (((M.setMem A (R .x12)).setMem (A + 8#64) (R .x13)).setMem (X.at_ 0x98) (BitVec.ofNat 64 k + 1#64))
        (Qp + BitVec.ofNat 64 (16 * j)) (Model.limbs (pt ++ [t3.sponge.sample.1])[j]) := by
    intro j hj
    simp only [List.length_append, List.length_singleton, hlen] at hj
    have ej : ∀ o, o ≤ 8 → (Qp + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o).toNat = Qp.toNat + 16 * j + o :=
      fun o ho => by rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    have n98 : ∀ o, o ≤ 8 → Qp + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o ≠ X.at_ 0x98 := fun o ho =>
      Tactic.ne_of_toNat (by have := O.at_toNat (o := 0x98) (by decide); rw [ej o ho]; omega)
    unfold EAtH
    simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1]
    rw [MachineState.getMem_setMem_ne (n98 0 (by omega)), MachineState.getMem_setMem_ne (n98 8 (by omega))]
    rcases Nat.lt_or_ge j k with hjk | hjk
    · rw [List.getElem_append_left (by omega)]
      have he := hel j (by omega)
      unfold EAtH at he
      simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1] at he
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ej 0 (by omega), hA8]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ej 0 (by omega), hA]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ej 8 (by omega), hA8]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ej 8 (by omega), hA]; omega))]
      exact he
    · rw [List.getElem_append_right (by omega)]
      simp only [show j - pt.length = 0 by omega, List.getElem_singleton]
      have a0 : Qp + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 0 = A :=
        BitVec.eq_of_toNat_eq (by rw [ej 0 (by omega), hA]; omega)
      have a8 : Qp + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8 = A + 8#64 :=
        BitVec.eq_of_toNat_eq (by rw [ej 8 (by omega), hA8]; omega)
      rw [a0, a8, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hA, hA8]; omega)),
        MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq]
      exact ⟨h12, h13⟩
  have hk1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by rw [BitVec.ofNat_add]
  apply h441
  refine ⟨pt ++ [t3.sponge.sample.1], { t3 with sponge := t3.sponge.sample.2 }, Qp, poly, t3.sponge.sample.1, bp,
    ⟨Fr.keepU O F hf (fun y h => wQ_wrU O hAl.1 hl hQ hnl F h) (fun y h => wQ_s O hAl.1 hQ h) hst
      (by simp only [MachineState.code_setMem]) rfl, Eqs.pushQ O hAl.1 hl hQ hnl hf F hE, Fx.pushQ O hAl.1 hQ hf hFx,
      ⟨r18, r19, r20, r21, r22, r24, r26, hk1⟩, hk, Acc.succ hAc hk hrp,
      ⟨(hs _ (by decide) (by decide)).trans p60, (hs _ (by decide) (by decide)).trans p90,
        (hs _ (by decide) (by decide)).trans p88, by simp [hlen], hel', hin, hnl⟩,
      by rw [MachineState.getMem_setMem_eq, hk1]⟩,
    ⟨g, allocAt_pushQ O hAl.1 hQ hf hAl, hfr, hstp⟩, ?_, Tr.keepU C T hf fun y h => wQ_wrU O hAl.1 hl hQ hnl F h,
    h8.trans (hs _ (by decide) (by decide)).symm, h23.trans (hs _ (by decide) (by decide)).symm,
    h25.trans (hs _ (by decide) (by decide)).symm, h23.trans (hs _ (by decide) (by decide)).symm, h12, h13⟩
  refine EVecAtH.keep hPo hf ?_ fun b hb x h1 h2 => blk_wQ O hAl.1 hQ (List.mem_append_left _ hb)
    (fun h => hfr b hb (h ▸ List.mem_cons_self ..)) h1 h2
  have e : ∀ o, o < 24 → X.at_ 0xa0 + BitVec.ofNat 64 o = X.at_ (0xa0 + o) := fun o ho => by
    unfold Ctx.at_; rw [BitVec.add_assoc, BitVec.ofNat_add]
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len]
  rw [e _ (by decide), e _ (by decide), e _ (by decide)]
  exact ⟨slot_wQ O hAl.1 hQ (by decide) (by decide), slot_wQ O hAl.1 hQ (by decide) (by decide),
    slot_wQ O hAl.1 hQ (by decide) (by decide)⟩

/-- **After `poly_eval`** (label 443): round `k`'s challenge pushed, the new claim `c` in `a0`, `a1`. -/
def P443 (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c t' Q poly bp, LoopN X k pt c t' Q r M ∧ HpP X Q bp M ∧ Poly X poly bp M ∧ Tr X t' M ∧
    r .x8 = M.getMem (X.at_ 0xa0) ∧ r .x23 = M.getMem (X.at_ 0xa8) ∧ r .x10 = (Model.limbs c).1 ∧
    r .x11 = (Model.limbs c).2

/-- `LoopN` through a call writing only `WT`. -/
theorem LoopN.callT (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {M M' : MachineState}
    (hf : FrameW (WT X) M M') {k : Nat} {pt : List E} {c : E} {tk : Model.TState} {Q : Word} {r r' : Reg → Word}
    {bp : List Hole} (hH : HpP X Q bp M) (h : LoopN X k pt c tk Q r M) (hst : X.env.Static M')
    (hc : M'.code = M.code) (hR : RgN X k r') (r2 : r' .x2 = X.sp) : LoopN X k pt c tk Q r' M' := by
  obtain ⟨g, hA, -, -⟩ := hH
  obtain ⟨F, hE, hX, -, hk, hAc, hP, h98⟩ := h
  exact ⟨Fr.keepT O F hf (fun _ h => wT_wrT O F h) (fun _ h => wT_s O C h) hst hc r2, Eqs.callT O hf F hE,
    Fx.callT O C hf hX, hR, hk, hAc,
    Pt.callT O C hf hA (fun b hb => List.mem_append_right _ (List.mem_cons_of_mem _ hb))
      (List.mem_append_right _ (List.mem_cons_self ..)) (by omega) hP, (slot_callT O C hf (by decide)).trans h98⟩

set_option rv_sym.heap true in
/-- **`poly_eval(poly, e)`** (labels 441, 442): the new claim, to `P443`. -/
theorem eval_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {nP : Nat}
    (hPE : PolyEvalC X.env p L.polyEval.idx nP) (hnP : 0x150 + nP ≤ need) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame}
    (h443 : ∀ R M, P443 X k R M → At X p i Q rest 886 R M)
    {R : Reg → Word} {M : MachineState} (h : P441 X k R M) : At X p i Q rest 882 R M := by
  obtain ⟨pt, t', Qp, poly, e, bp, hLp, hH, hPo, T, h8, h10, h11, h23, h12, h13⟩ := h
  have F := hLp.1
  have hRg := hLp.2.2.2.1
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hsp := O.sp_toNat
  have hnr := O.room
  have hng := O.need_ge
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  have hwf := O.win.winFacts
  unfold WinFacts at hwf
  have hS : ESliceH X.env (X.top + 18446744073709551280#64) (R .x10) (R .x11) poly M := by
    obtain ⟨g, hA, -, -⟩ := id hH
    have e : ∀ o, o < 24 → X.at_ 0xa0 + BitVec.ofNat 64 o = X.at_ (0xa0 + o) := fun o ho => by
      unfold Ctx.at_; rw [BitVec.add_assoc, BitVec.ofNat_add]
    have := ESliceH.of_eVecAtH_allocAt (top := X.top + 18446744073709551280#64) hPo hA
      (fun b hb => List.mem_append_left _ hb) ⟨by omega, by omega⟩
    simp only [GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len] at this
    rw [e _ (by decide), e _ (by decide)] at this
    rw [h10, h11]; exact this
  have K : Unit → (LoopN X k pt (Model.polyEvalRust poly e) t' Qp R M ∧ HpP X Qp bp M ∧ Poly X poly bp M ∧
      Tr X t' M) := fun _ => ⟨hLp, hH, hPo, T⟩
  clear F hLp hH hPo T
  unfold At
  rv_introT hx2
  rv_symTH hp stop [886] with [hL, hnP] using [hPE poly e]
  · exact (K ()).1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hS.2.1.2
  · exact hS.2.2
  obtain ⟨hLp, hH, hPo, T⟩ := K ()
  have F := hLp.1
  have hf := frame_wT O (a1 := X.regs .x11) rfl (n := 0) (by decide) fun a ha =>
    hret1_14 a fun hw => ha (hw.imp_right False.elim)
  have esp : (X.top + 18446744073709551280#64).toNat = X.sp.toNat := rfl
  apply h443
  exact ⟨pt, _, t', Qp, poly, bp, LoopN.callT O C hf hH hLp hret1_15 hret1_18 hRg rfl, HpP.callT O C hf hH,
    Poly.callT O C hf hH hPo, Tr.keepU C T hret1_14 (fun y h => h.elim (fun h => HeapW.stack h.1
      (by rw [F.2.1]; omega)) False.elim),
    h8.trans (slot_callT O C hf (by decide)).symm, h23.trans (slot_callT O C hf (by decide)).symm, rfl, rfl⟩

end Rv64mc.ProofF.Transcript.Sumcheck
