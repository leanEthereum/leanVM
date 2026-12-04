/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.NoneA

  **The `None` round's inline `next_scalar`** (labels 218 to 250, 496, 528 to 534): from `HdN k`, the stream's check
  (exhausted: `StreamExhausted` in `s7`, to `Er`), the scalar read and the cursor stored, `absorb`'s panic where a
  ground challenge waits (`sumcheck`'s, `none_fail`), `duplex` where four scalars wait, the push (`absorb`'s bounds
  check at 240 is dead: `SpongeAt` keeps the count below four), to the cut `N251` (label 251). The exhausted stream's
  Model `none` (`none_exh`) and its no-abort side (`none_notFail`) are lemmas of their own (WFcommon rule 18).

  ## Main definitions

  * `Rgx`, `Lp`: the loop's registers and words without `s5`
  * `NR`, `NM`: the cuts at labels 231 and 238; `N251`: the scalar pushed
  * `PushJ`: the push at slot `j`

  ## Main results

  * `none_exh`, `none_notFail`, `none_fail`, `lp_of`, `lp_callT`
  * `n251_of`, `na_read`, `na_absorb`, `na_push0` to `na_push3`, `na_push`, `na_ok`
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.Head

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.TranscriptStep (base run_none run_some sponge0 ground_word elem stream_none)
open Rv64mc.ProofF.Transcript.NextScalars (Cx pushMem_keep)
open Rv64mc.GenF.Verifier.Transcript.Sumcheck (Link tmpl)
open LeanVM.Parameters (E)

variable {X : Ctx} {need : Nat}

/-! ## The Model -/

/-- **The stream exhausted at a `None` round**: `sumcheck` is `none` (the `Err` side). -/
theorem none_exh {k : Nat} {pt : List E} {c : E} {tk : Model.TState} (hA : Acc X k pt c tk) (hk : k < X.n)
    (he : X.e k = none) (hs : tk.proof.stream[tk.streamOffset]? = none) :
    (Model.TM.sumcheck X.claim X.count X.eqs).run X.t = none :=
  hA.run_none hk (by rw [he, rp_run_none, run_none hs]; rfl)

/-- **The stream exhausted at a `None` round leaves `sumcheck` without a panic** (the no-abort side). -/
theorem none_notFail {k : Nat} {pt : List E} {c : E} {tk : Model.TState} (hA : Acc X k pt c tk) (hk : k < X.n)
    (he : X.e k = none) (hs : tk.proof.stream[tk.streamOffset]? = none) :
    ¬ sumcheckFail X.count X.eqs ([], X.claim) X.t := by
  refine hA.notFail hk (by rw [he, rp_run_none, run_none hs]; rfl) ?_
  rw [he]
  rintro (h | ⟨v, t1, hv, -⟩)
  · exact absurd h.1 (by simp [hs])
  · rw [run_none hs] at hv; cases hv

/-- **A ground challenge waiting at a `None` round's scalar is `sumcheck`'s panic** (the stop side). -/
theorem none_fail {k : Nat} {pt : List E} {c : E} {tk : Model.TState} (hA : Acc X k pt c tk) (hk : k < X.n)
    (he : X.e k = none) {v : E} (hs : tk.proof.stream[tk.streamOffset]? = some v) (hg : tk.sponge.ground ≠ none) :
    sumcheckFail X.count X.eqs ([], X.claim) X.t :=
  hA.fail hk (by rw [he]; exact .inl ⟨by simp [hs], Option.isSome_iff_ne_none.2 hg⟩)

/-! ## The loop's words without `s5` -/

/-- The loop's registers but `s5` (the `None` round reuses it). -/
def Rgx (X : Ctx) (k : Nat) (r : Reg → Word) : Prop :=
  r .x18 = 0xffffffffffffffff#64 ∧ r .x19 = X.regs .x11 ∧ r .x20 = 1#64 ∧ r .x22 = allocA ∧
    r .x24 = allocA + 8#64 ∧ r .x26 = X.eqAt k ∧ r .x27 = BitVec.ofNat 64 k

/-- `Loop` but `s5`. -/
def Lp (X : Ctx) (k : Nat) (pt : List E) (c : E) (tk : Model.TState) (Q : Word) (r : Reg → Word)
    (M : MachineState) : Prop :=
  Fr X r M ∧ Eqs X M ∧ Fx X M ∧ Rgx X k r ∧ k < X.n ∧ Acc X k pt c tk ∧ Pt X k pt Q M

theorem lp_of {k : Nat} {pt : List E} {c : E} {tk : Model.TState} {Q : Word} {r : Reg → Word} {M : MachineState}
    (h : Loop X k pt c tk Q r M) : Lp X k pt c tk Q r M := by
  obtain ⟨F, hE, hX, ⟨r18, r19, r20, -, r22, r24, r26, r27⟩, hk, hA, hP⟩ := h
  exact ⟨F, hE, hX, ⟨r18, r19, r20, r22, r24, r26, r27⟩, hk, hA, hP⟩

/-- **`Lp`, the heap and the round's slots through a run writing only `WT`.** -/
theorem lp_callT (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {M M' : MachineState}
    (hf : FrameW (WT X) M M') {k : Nat} {pt : List E} {c : E} {tk : Model.TState} {Q : Word} {r r' : Reg → Word}
    (h : Lp X k pt c tk Q r M) (hH : Hp X Q M) (hst : X.env.Static M') (hc : M'.code = M.code) (hR : Rgx X k r')
    (r2 : r' .x2 = X.sp) : Lp X k pt c tk Q r' M' ∧ Hp X Q M' ∧
      ∀ o, o < 0x150 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := by
  obtain ⟨g, hA, -⟩ := id hH
  obtain ⟨F, hE, hX, -, hk, hAc, hP⟩ := h
  exact ⟨⟨Fr.keepT O F hf (fun _ h => wT_wrT O F h) (fun _ h => wT_s O C h) hst hc r2, Eqs.callT O hf F hE,
    Fx.callT O C hf hX, hR, hk, hAc, Pt.callT O C hf hA (fun b hb => List.mem_cons_of_mem _ hb)
      (List.mem_cons_self ..) (by omega) hP⟩, Hp.callT O C hf hH, fun o ho => slot_callT O C hf ho⟩

/-- `Lp` at other registers keeping `sp` and `Rgx`. -/
theorem lp_regs (O : X.Ok need) {k : Nat} {pt : List E} {c : E} {tk : Model.TState} {Q : Word} {r r' : Reg → Word}
    {M : MachineState} (h : Lp X k pt c tk Q r M) (hR : Rgx X k r') (r2 : r' .x2 = X.sp) : Lp X k pt c tk Q r' M :=
  ⟨Fr.loc O h.1 (FrameW.refl _ M) rfl r2, h.2.1, h.2.2.1, hR, h.2.2.2.2⟩

/-! ## The cuts -/

/-- **The scalar read** (label 231): the cursor past `v`, no ground challenge waiting, `v`'s limbs in `s0`, `s1`. -/
def NR (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q v, Lp X k pt c tk Q r M ∧ Hp X Q M ∧ Tr X { tk with streamOffset := tk.streamOffset + 1 } M ∧
    M.getMem (X.at_ 0x78) = (Model.limbs c).1 ∧ M.getMem (X.at_ 0x80) = (Model.limbs c).2 ∧
    M.getMem (X.at_ 0x70) = BitVec.ofNat 64 (X.tag k) ∧ X.e k = none ∧
    tk.proof.stream[tk.streamOffset]? = some v ∧ tk.sponge.ground = none ∧ r .x8 = (Model.limbs v).1 ∧
    r .x9 = (Model.limbs v).2

/-- **Before `absorb`'s bounds check** (label 238): `NR` with the sponge `base tk.sponge` and its count in `a0`. -/
def NM (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q v, Lp X k pt c tk Q r M ∧ Hp X Q M ∧
    Tr X { tk with streamOffset := tk.streamOffset + 1, sponge := base tk.sponge } M ∧
    M.getMem (X.at_ 0x78) = (Model.limbs c).1 ∧ M.getMem (X.at_ 0x80) = (Model.limbs c).2 ∧
    M.getMem (X.at_ 0x70) = BitVec.ofNat 64 (X.tag k) ∧ X.e k = none ∧
    tk.proof.stream[tk.streamOffset]? = some v ∧ tk.sponge.ground = none ∧ r .x8 = (Model.limbs v).1 ∧
    r .x9 = (Model.limbs v).2 ∧ r .x10 = BitVec.ofNat 64 (base tk.sponge).nPending

/-- **The scalar pushed** (label 251): `next_scalar` gives `(c0, t1)`, `c0`'s limbs in `s0`, `s1`, `-1` in `s5`. -/
def N251 (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q c0 t1, Lp X k pt c tk Q r M ∧ Hp X Q M ∧ Tr X t1 M ∧
    M.getMem (X.at_ 0x78) = (Model.limbs c).1 ∧ M.getMem (X.at_ 0x80) = (Model.limbs c).2 ∧
    M.getMem (X.at_ 0x70) = BitVec.ofNat 64 (X.tag k) ∧ X.e k = none ∧
    Model.TM.nextScalar.run tk = some (c0, t1) ∧ r .x8 = (Model.limbs c0).1 ∧ r .x9 = (Model.limbs c0).2 ∧
    r .x21 = 0xffffffffffffffff#64

/-! ## The runs -/

theorem tr_proof {t : Model.TState} {M : MachineState} (T : Tr X t M) :
    M.getMem (X.regs .x11 + 328#64) = X.m.getMem (X.regs .x11 + 328#64) := T.2

-- One executor run over thirteen labels with the stream's element reads and the abort's stop.
set_option maxHeartbeats 600000 in
set_option rv_sym.heap true in
/-- **The stream's check and the scalar's read** (labels 218 to 230, 496): `Er` where the stream is exhausted, the stop
where a ground challenge waits, else `NR`. -/
theorem na_read {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {needA : Nat}
    (hab : AbortsH X.env p L.panicFmt.idx needA) (hnA : 0x150 + needA ≤ need) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame} (hstop : Stop X p Q)
    (hE : ∀ R M, Er X R M → At X p i Q rest 994 R M) (hR : ∀ R M, NR X k R M → At X p i Q rest 462 R M)
    {R : Reg → Word} {M : MachineState} (h : HdN X k R M) : At X p i Q rest 436 R M := by
  obtain ⟨he, pt, c, tk, Qp, hLp, hH, T, h78, h80, h70, h8⟩ := h
  have F := hLp.1
  have hk := hLp.2.2.2.2.1
  have hAc := hLp.2.2.2.2.2.1
  obtain ⟨r18, r19, r20, r21, r22, r24, r26, r27⟩ := id hLp.2.2.2.1
  obtain ⟨p60, p90, p88, -, -, hin, hnl⟩ := id hLp.2.2.2.2.2.2
  obtain ⟨x0, -⟩ := id hLp.2.2.1
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hsp := O.sp_toNat
  have hnr := O.room
  have hng := O.need_ge
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  have hT := T.1
  have hS0 := sponge0 hT
  have hAn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hAn
  have hoff := hT.streamOffset
  simp only [GenF.Layouts.Transcript.stream_offset] at hoff
  have hq := tr_proof T
  have hQ8 := C.q8
  have hQw := C.qw
  have hQs := C.qs
  rw [← hq] at hQ8 hQw hQs
  have ha8 := C.a8
  have haw := C.aw
  have hast := C.ast
  have hAn19 := hAn
  rw [← r19] at ha8 haw hast hQ8 hQw hQs hAn19
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have hwf := O.win.winFacts
  unfold WinFacts at hwf
  have hT' : TranscriptAtH X.env M (R .x19) tk X.bs := by rw [r19]; exact hT
  have hSt : X.env.Static M := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have e336 : (R .x19 + 336#64).toNat = (X.regs .x11).toNat + 336 := by
    rw [r19, BitVec.toNat_add, show (336#64 : Word).toNat = 336 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hw336 : WT X (R .x19 + 336#64) := .inr ⟨by rw [e336]; omega, by rw [e336]; omega⟩
  have K : Unit → (Lp X k pt c tk Qp R M ∧ Hp X Qp M ∧ Tr X tk M) := fun _ => ⟨lp_of hLp, hH, T⟩
  clear hLp hH
  unfold At
  rv_introT hx2
  rv_symTH hp stop [462, 994] with [hL, hnA] using [hab]
  · -- the stream exhausted: `Er`
    have hs := stream_none hT' hc
    obtain ⟨-, hH, -⟩ := K ()
    exact hE _ _ ⟨Fr.loc O F (FrameW.refl _ M) rfl rfl, ⟨Qp, hH, p88, p90, hin, hnl⟩, x0, r22, r24,
      none_exh hAc hk he hs, none_notFail hAc hk he hs, by show (2#64 : Word).toNat < errVariants; decide⟩
  all_goals
    obtain ⟨v, hv, hEl, hp8, hpb, hpt, hv0, hv1⟩ := elem hT' ‹M.getMem (R .x19 + 336#64) < _›
    have hlt := (List.getElem?_eq_some_iff.1 hv).1
    have hE8 : (M.getMem (M.getMem (R .x19 + 328#64) + 8#64) + M.getMem (R .x19 + 336#64) <<< 4 +
        8#64).toNat = (M.getMem (M.getMem (R .x19 + 328#64) + 8#64)).toNat + 16 * tk.streamOffset + 8 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by omega), hEl]
  all_goals try first | (rw [inWindow_iff, hEl]; omega) | (rw [hEl]; omega) | (rw [inWindow_iff, hE8]; omega) |
    (rw [hE8]; omega)
  · -- a ground challenge waits: the stop
    intro fr st r' m' h10 hacc
    refine hstop fr st r' m' ⟨h10, .inr (none_fail hAc hk he hv ?_)⟩ hacc
    rcases ground_word hS0 with h | h
    · rw [← r19] at h; exact absurd h.2 hc
    · exact h.1
  · -- to `NR`
    have hg : tk.sponge.ground = none := by
      rcases ground_word hS0 with h | h
      · exact h.1
      · rw [← r19] at h; exact absurd (h.2.symm.trans hc) (by decide)
    have hT1 := TranscriptStep.nextScalar_cursor hT (fun b hb => (C.bsa b hb).1) hv
    rw [← hoff, ← r19] at hT1
    have hf : FrameW (WT X) M (M.setMem (R .x19 + 336#64) (M.getMem (R .x19 + 336#64) + 1#64)) :=
      (FrameW.refl _ M).setMem hw336
    obtain ⟨-, hH, -⟩ := K ()
    have hq1 : (M.setMem (R .x19 + 336#64) (M.getMem (R .x19 + 336#64) + 1#64)).getMem (X.regs .x11 + 328#64) =
        M.getMem (X.regs .x11 + 328#64) := MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      rw [e336, BitVec.toNat_add, show (328#64 : Word).toNat = 328 from rfl, Nat.mod_eq_of_lt (by omega)]; omega))
    apply hR
    refine ⟨pt, c, tk, Qp, v, (lp_callT O C hf (K ()).1 hH (X.env.static_setMem hSt (wT_static O C hw336))
      (by simp only [MachineState.code_setMem]) (by exact ⟨r18, r19, r20, r22, r24, r26, r27⟩) (by rfl)).1,
      Hp.callT O C hf hH, ⟨by rw [← r19]; exact hT1, hq1.trans T.2⟩, (slot_callT O C hf (by decide)).trans h78,
      (slot_callT O C hf (by decide)).trans h80, (slot_callT O C hf (by decide)).trans h70, he, hv, hg,
      hv0, hv1⟩

set_option rv_sym.heap true in
/-- **`absorb` up to its bounds check** (labels 231 to 237): `duplex` where four scalars wait; to `NM`. -/
theorem na_absorb {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {nD : Nat}
    (hD : DuplexC X.env p L.duplex.idx nD) (hnD : 0x150 + nD ≤ need) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame} (hM : ∀ R M, NM X k R M → At X p i Q rest 476 R M)
    {R : Reg → Word} {M : MachineState} (h : NR X k R M) : At X p i Q rest 462 R M := by
  obtain ⟨pt, c, tk, Qp, v, hLp, hH, T, h78, h80, h70, he, hv, hg, h8, h9⟩ := h
  have F := hLp.1
  obtain ⟨r18, r19, r20, r22, r24, r26, r27⟩ := id hLp.2.2.2.1
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hsp := O.sp_toNat
  have hnr := O.room
  have hng := O.need_ge
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  have hT := T.1
  have hAn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hAn
  have hcnt := hT.count
  have hSp := sponge0 hT
  have hSt : X.env.Static M := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ha8 := C.a8
  have haw := C.aw
  have hast := C.ast
  rw [← r19] at ha8 haw hast
  have hcnt19 := hcnt.1
  rw [← r19] at hcnt19
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have hwf := O.win.winFacts
  unfold WinFacts at hwf
  have K : Unit → (Lp X k pt c tk Qp R M ∧ Hp X Qp M) := fun _ => ⟨hLp, hH⟩
  clear hLp hH
  unfold At
  rv_introT hx2
  rv_symTH hp stop [476] with [hL, hnD] using [hD tk.sponge]
  · -- the queue not full
    have hn4 : tk.sponge.nPending ≠ 4 := fun h => hc (by rw [hcnt19]; exact congrArg (BitVec.ofNat 64) h)
    have hb : base tk.sponge = tk.sponge := TranscriptStep.base_ne hn4
    obtain ⟨hL0, hH⟩ := K ()
    apply hM
    exact ⟨pt, c, tk, Qp, v, lp_regs O hL0 (by exact ⟨r18, r19, r20, r22, r24, r26, r27⟩) (by rfl), hH,
      by rw [hb]; exact T, h78, h80, h70, he, hv, hg, h8, h9, by rw [hb]; exact hcnt19⟩
  · rw [r19]; exact hSp
  · -- four scalars waited: `duplex`
    have hn4 : tk.sponge.nPending = 4 := by
      have h := hcnt.1
      have hi := hcnt.2
      rw [← r19, hc] at h
      exact ((Proof.Transcript.ofNat_inj (by omega) (by omega)).1 h).symm
    rw [r19] at hret1_14 hret1_16
    have esp : (X.top + 18446744073709551280#64).toNat = X.top.toNat - 0x150 := hsp
    have hQs := C.qs
    have e328 : (X.regs .x11 + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat = (X.regs .x11).toNat + 328 := by
      simp only [GenF.Layouts.Transcript.proof]; rw [toNat_add_ofNat (by omega)]
    have hA1 : (X.regs .x11).toNat + GenF.Layouts.Transcript.byteSize ≤ X.env.stackLimit.toNat ∨
        (X.top + 18446744073709551280#64).toNat ≤ (X.regs .x11).toNat := by
      rw [esp]; simp only [GenF.Layouts.Transcript.byteSize]; have := C.ast; omega
    have hA2 : (proofAddr M (X.regs .x11)).toNat + GenF.Layouts.Proof.byteSize ≤ X.env.stackLimit.toNat ∨
        (X.top + 18446744073709551280#64).toNat ≤ (proofAddr M (X.regs .x11)).toNat := by
      rw [T.2, esp]; unfold Ctx.q proofAddr; simp only [GenF.Layouts.Proof.byteSize, GenF.Layouts.Transcript.proof]
      have := C.qs; omega
    have hT2 := TranscriptStep.nextScalar_duplex (sp := X.top + 18446744073709551280#64) hT
      (fun b hb => (C.bsa b hb).1) hn4 hret1_16 hret1_14 hA1 hA2
    have hf := frame_wT O rfl (by decide) hret1_14
    have hq1 : proofAddr m1 (X.regs .x11) = X.q := by
      refine (hret1_14 _ fun hw => ?_).trans T.2
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [e328] at h1 h2; rw [esp] at h2; have := C.ast; omega
      · rw [e328] at h2; simp only [GenF.Layouts.Sponge.byteSize] at h2; omega
    obtain ⟨hL0, hH⟩ := K ()
    obtain ⟨hL1, hH1, hs1⟩ :=
      lp_callT O C hf hL0 hH hret1_15 hret1_17 (r' := R) ⟨r18, r19, r20, r22, r24, r26, r27⟩ F.2.2.1
    apply hM
    exact ⟨pt, c, tk, Qp, v, lp_regs O hL1 (by exact ⟨r18, r19, r20, r22, r24, r26, r27⟩) (by rfl), hH1,
      ⟨hT2, hq1⟩, (hs1 _ (by decide)).trans h78, (hs1 _ (by decide)).trans h80, (hs1 _ (by decide)).trans h70, he,
      hv, hg, h8, h9, by rw [r19]; exact hT2.count.1⟩

/-- **What the push leaves**: `N251` at `absorb`'s four stores of `v` into slot `j` (`hM'`). -/
theorem n251_of (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {k j : Nat} {pt : List E} {c v : E}
    {tk : Model.TState} {Qp : Word} {R R' : Reg → Word} {M : MachineState} (hkk : (base tk.sponge).nPending = j)
    (hLp : Lp X k pt c tk Qp R M) (hH : Hp X Qp M)
    (T : Tr X { tk with streamOffset := tk.streamOffset + 1, sponge := base tk.sponge } M)
    (h78 : M.getMem (X.at_ 0x78) = (Model.limbs c).1) (h80 : M.getMem (X.at_ 0x80) = (Model.limbs c).2)
    (h70 : M.getMem (X.at_ 0x70) = BitVec.ofNat 64 (X.tag k)) (he : X.e k = none)
    (hv : tk.proof.stream[tk.streamOffset]? = some v) (hg : tk.sponge.ground = none) (hR : Rgx X k R')
    (r2 : R' .x2 = X.sp) (h8 : R' .x8 = (Model.limbs v).1) (h9 : R' .x9 = (Model.limbs v).2)
    (h21 : R' .x21 = 0xffffffffffffffff#64) {M' : MachineState}
    (hM' : M' = Proof.Transcript.pushMem M (X.regs .x11) j (Model.limbs v).1 (Model.limbs v).2 1#64) :
    N251 X k R' M' := by
  subst hM'
  have hAn := T.1.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hAn
  have hk : j < 4 := hkk ▸ TranscriptStep.base_lt' (sponge0 T.1).inv
  obtain ⟨hrun, hT'⟩ := TranscriptStep.nextScalar_push T.1 (fun b hb => (C.bsa b hb).1) hv hg
  rw [hkk] at hT'
  have hf : FrameW (WT X) M (Proof.Transcript.pushMem M (X.regs .x11) j (Model.limbs v).1 (Model.limbs v).2 1#64) :=
    fun y hy => pushMem_keep hAn hk (by unfold WT at hy; omega)
  have hw : ∀ o, o < 360 → WT X (X.regs .x11 + BitVec.ofNat 64 o) := fun o ho =>
    .inr ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
  have hSt : X.env.Static M := hLp.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hst : X.env.Static (Proof.Transcript.pushMem M (X.regs .x11) j (Model.limbs v).1 (Model.limbs v).2 1#64) :=
    X.env.static_setMem (X.env.static_setMem (X.env.static_setMem (X.env.static_setMem hSt
      (wT_static O C (hw _ (by omega)))) (wT_static O C (hw _ (by omega)))) (wT_static O C (hw _ (by omega))))
      (wT_static O C (hw 320 (by omega)))
  obtain ⟨hL1, hH1, hs1⟩ := lp_callT O C hf hLp hH hst (by simp only [MachineState.code_setMem]) hR r2
  exact ⟨pt, c, tk, Qp, v, _, hL1, hH1,
    ⟨hT', (pushMem_keep (y := X.regs .x11 + 328#64) hAn hk (by rw [toNat_add_ofNat (by omega)]; omega)).trans
      (tr_proof T)⟩,
    (hs1 _ (by decide)).trans h78, (hs1 _ (by decide)).trans h80, (hs1 _ (by decide)).trans h70, he, hrun, h8, h9,
    h21⟩

set_option hygiene false in
/-- One executor run of the push at slot `j` (`hkk`), its goal closed by `n251_of`. -/
local macro "na_pushj" : tactic => `(tactic| (
  have F := hLp.1
  obtain ⟨r18, r19, r20, r22, r24, r26, r27⟩ := id hLp.2.2.2.1
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hW := O.win.after hcd
  have hal := O.align
  have hroom := O.room'
  have hsp := O.sp_toNat
  have hnr := O.room
  have hng := O.need_ge
  have hT := T.1
  have hAn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hAn
  have hcnt : M.getMem (X.regs .x11 + 320#64) = BitVec.ofNat 64 (base tk.sponge).nPending := hT.count.1
  rw [hkk] at hcnt h10
  have ha8 := C.a8
  have haw := C.aw
  have hast := C.ast
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have hwf := O.win.winFacts
  unfold WinFacts at hwf
  have hRr : R .x2 = X.top + 0xfffffffffffffeb0#64 ∧ R .x8 = (Model.limbs v).1 ∧ R .x9 = (Model.limbs v).2 ∧
      R .x10 = BitVec.ofNat 64 _ ∧ R .x19 = X.regs .x11 ∧ R .x20 = 1#64 := ⟨F.2.2.1, h8, h9, h10, r19, r20⟩
  unfold At
  rv_introT hRr
  rv_symTH hp stop [502]
  all_goals try (rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega)
  rw [hcnt]
  exact hN _ _ (n251_of O C hkk hLp hH T h78 h80 h70 he hv hg (by exact ⟨r18, rfl, rfl, r22, r24, r26, r27⟩)
    (by rfl) (by rfl) (by rfl) (by rfl) (by simp only [Proof.Transcript.pushMem]))))

/-- The push at slot `j`, from `NM`'s parts. -/
def PushJ (X : Ctx) (need j : Nat) : Prop := ∀ {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link},
  p[i]? = some (tmpl L) → X.Ok need → Cx X.env X.live X.bs X.top X.regs X.m → ∀ {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame}, (∀ R M, N251 X k R M → At X p i Q rest 502 R M) →
    ∀ {R : Reg → Word} {M : MachineState} {pt : List E} {c v : E} {tk : Model.TState} {Qp : Word},
    Lp X k pt c tk Qp R M → Hp X Qp M →
    Tr X { tk with streamOffset := tk.streamOffset + 1, sponge := base tk.sponge } M →
    M.getMem (X.at_ 0x78) = (Model.limbs c).1 → M.getMem (X.at_ 0x80) = (Model.limbs c).2 →
    M.getMem (X.at_ 0x70) = BitVec.ofNat 64 (X.tag k) → X.e k = none →
    tk.proof.stream[tk.streamOffset]? = some v → tk.sponge.ground = none → R .x8 = (Model.limbs v).1 →
    R .x9 = (Model.limbs v).2 → R .x10 = BitVec.ofNat 64 (base tk.sponge).nPending →
    (base tk.sponge).nPending = j → At X p i Q rest 476 R M

set_option rv_sym.heap true in
theorem na_push0 : PushJ X need 0 := by
  intro p i L hp O C k Q rest hN R M pt c v tk Qp hLp hH T h78 h80 h70 he hv hg h8 h9 h10 hkk; na_pushj

set_option rv_sym.heap true in
theorem na_push1 : PushJ X need 1 := by
  intro p i L hp O C k Q rest hN R M pt c v tk Qp hLp hH T h78 h80 h70 he hv hg h8 h9 h10 hkk; na_pushj

set_option rv_sym.heap true in
theorem na_push2 : PushJ X need 2 := by
  intro p i L hp O C k Q rest hN R M pt c v tk Qp hLp hH T h78 h80 h70 he hv hg h8 h9 h10 hkk; na_pushj

set_option rv_sym.heap true in
theorem na_push3 : PushJ X need 3 := by
  intro p i L hp O C k Q rest hN R M pt c v tk Qp hLp hH T h78 h80 h70 he hv hg h8 h9 h10 hkk; na_pushj

/-- **The bounds check and the push** (labels 238 to 250), from `NM`: one executor run per slot (the check at
label 240 is dead, `base_lt'`). -/
theorem na_push {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (O : X.Ok need)
    (C : Cx X.env X.live X.bs X.top X.regs X.m) {k : Nat} {Q : State rvIsa → Prop} {rest : List Frame}
    (hN : ∀ R M, N251 X k R M → At X p i Q rest 502 R M) {R : Reg → Word} {M : MachineState} (h : NM X k R M) :
    At X p i Q rest 476 R M := by
  obtain ⟨pt, c, tk, Qp, v, hLp, hH, T, h78, h80, h70, he, hv, hg, h8, h9, h10⟩ := h
  have hlt4 := TranscriptStep.base_lt' (sponge0 T.1).inv
  generalize hkk : (base tk.sponge).nPending = j at hlt4
  interval_cases j
  · exact na_push0 hp O C hN hLp hH T h78 h80 h70 he hv hg h8 h9 h10 hkk
  · exact na_push1 hp O C hN hLp hH T h78 h80 h70 he hv hg h8 h9 h10 hkk
  · exact na_push2 hp O C hN hLp hH T h78 h80 h70 he hv hg h8 h9 h10 hkk
  · exact na_push3 hp O C hN hLp hH T h78 h80 h70 he hv hg h8 h9 h10 hkk

/-- **The `None` round's inline `next_scalar`** (labels 218 to 250): `Er` where the stream is exhausted, the stop where
a ground challenge waits, else `N251`. -/
theorem na_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {needA nD : Nat}
    (hab : AbortsH X.env p L.panicFmt.idx needA) (hnA : 0x150 + needA ≤ need)
    (hD : DuplexC X.env p L.duplex.idx nD) (hnD : 0x150 + nD ≤ need) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame} (hstop : Stop X p Q)
    (hE : ∀ R M, Er X R M → At X p i Q rest 994 R M) (hN : ∀ R M, N251 X k R M → At X p i Q rest 502 R M)
    {R : Reg → Word} {M : MachineState} (h : HdN X k R M) : At X p i Q rest 436 R M :=
  na_read hp hL O C hab hnA hstop hE (fun _ _ => na_absorb hp hL O C hD hnD (fun _ _ => na_push hp O C hN)) h

end Rv64mc.ProofF.Transcript.Sumcheck
