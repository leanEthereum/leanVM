/-
  Rv64mc.Proof.Whir.SampleQueriesPE

  `sample_queries` (function 77) against its partial contract with a block length that is not zero and the error's
  payload (`specE`): `QueriesPost`, and the slot's `Err` payload (`slot + 8`) not `Result<(), VerifierError>`'s `Ok`
  niche (`ErrPay.NotOk`), so that `verify_whir`, passing it on, returns an `Err`. The error's exit (the block length
  not a power of two) stores the constant `1`; the exit (`fin_okE`) writes the vector's capacity, below `2 ^ 63`, into
  the slot's first word, never the niche (`notOk_of_run`). The proof is `SampleQueriesP.ok`'s, its parts reused, with
  the exit's continuation strengthened (`fin_okE`).

  ## Main definitions

  * `PostE`, `specE`

  ## Main results

  * `notOk_of_run`, `fin_okE`, `okE`
-/

import Rv64mc.Proof.Whir.SampleQueriesP
import Rv64mc.Spec.Runtime.ErrPay

namespace Rv64mc.Proof.Whir.SampleQueriesPE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Whir.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Proof.Transcript Rv64mc.Proof.Whir.SampleQueriesP
open Rv64mc.Proof.Whir.VecWordT (shl3 ovf)
open Rv64mc.Gen.Verifier.Whir.SampleQueries (Link tmpl d_c8_14ca7de5_words d_c64_b1d69b10_words)

/-- `QueriesPost`, and the slot's `Err` payload not `Ok`'s niche. -/
def PostE (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  QueriesPost env t regs m r' m' ∧ ErrPay.NotOk m' (regs .x10)

/-- **`sample_queries`' contract with a block length that is not zero and the error's payload**, for every
    transcript state. -/
def specE (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t, Holds env p i need (fun regs m => TPre env Layouts.ResultVecU64.byteSize t regs m ∧ regs .x12 ≠ 0)
    (PostE env t) (TOut Layouts.ResultVecU64.byteSize)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- Where the Model's run has queries, `QueriesPost` gives the payload's fact: the slot's first word is a
    capacity. -/
theorem notOk_of_run {t : Model.TState} {regs r' : Reg → Word} {m m' : MachineState} {qs : List Word}
    {t' : Model.TState} (hrun : (Model.sampleQueriesRust (regs .x12) (regs .x13).toNat).run t = some (qs, t'))
    (h : QueriesPost env t regs m r' m') : ErrPay.NotOk m' (regs .x10) := fun ht => by
  unfold QueriesPost at h
  rw [hrun] at h
  obtain ⟨⟨ptr, cap, hV, -⟩, -⟩ := h
  have hc := hV.cap_eq
  have hl := hV.cap_lt
  simp only [vecCap, Layouts.ResultVecU64.Ok.f0, Layouts.Vec.cap, BitVec.add_zero] at hc
  rw [ht] at hc
  have := congrArg BitVec.toNat hc
  simp only [BitVec.toNat_ofNat] at this
  omega

/-- **The exit** with the error's payload: `fin_ok`, the Model's run having queries. -/
theorem fin_okE (hp : p[i]? = some (tmpl L)) {need : Nat} {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState}
    (hk : ∀ r' m', Holds.post env (PostE env t) (TOut Layouts.ResultVecU64.byteSize) ret top regs m r' m' →
      rvIsa.SafeN p sp1Ctx G n Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 160 ≤ need) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hpre : TPre env Layouts.ResultVecU64.byteSize t regs m) (hx2 : regs .x2 = top) :
    ∀ cap q qs s R M, FinInv env ret top regs m t cap q qs s R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 234, ret, top⟩ :: rest, R, M⟩ := fun cap q qs s R M hinv =>
  fin_ok hp (fun r' m' h => hk r' m' ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, notOk_of_run hinv.2.2.2.2.2.2.2.2.2.2 h.2.2.2⟩)
    hstk hn hnx hpre hx2 cap q qs s R M hinv

set_option rv_sym.heap true in
/-- **`sample_queries` keeps its contract with the error's payload**: `SampleQueriesP.ok` with `fin_okE`. -/
theorem okE (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hc8 : DataRef.Words env L.d_c8_14ca7de5 d_c8_14ca7de5_words)
    (hc64 : DataRef.Words env L.d_c64_b1d69b10 d_c64_b1d69b10_words)
    (hB : (L.d_c64_b1d69b10.hi + L.d_c64_b1d69b10.lo).toNat % 8 = 0)
    (hBn : (L.d_c64_b1d69b10.hi + L.d_c64_b1d69b10.lo).toNat + 64 < 2 ^ 64)
    {need needH needA needS : Nat} (hnH : 160 + needH ≤ need) (hnA : 160 + needA ≤ need)
    (hnS : 160 + needS ≤ need) (hhe : NoReturn env p L.handleError.idx needH)
    (hac : AllocSpec env p L.alloc.idx needA) (hsm : Sample.spec env p L.sample.idx needS) :
    specE env p i need := by
  intro t
  rv_auto hp stop [2] with [hL, hc8, hc64]
  have hlay := env.layout
  have hS : top.toNat ≤ (regs .x10).toNat := by rw [← hpre_2]; exact hpre_9
  have hSn : (regs .x10).toNat + 24 < 2 ^ 64 := by simpa using hpre_10
  have hT : top.toNat ≤ (regs .x11).toNat := by rw [← hpre_2]; exact hpre_7
  have hTl : (regs .x11).toNat + 360 < 2 ^ 64 := by simpa using hpre_8
  have hfin := fin_okE (L := L) hp hk hpre_3 (by omega) hpre_5 ⟨hpre_6, ⟨hpre_7, hpre_8⟩, ⟨hpre_9, hpre_10⟩,
    hpre_11, hpre_12, hpre_13⟩ hpre_2
  rv_sym hp stop [152, 234] with [hL, hc8, hc64, (by omega : env.stackLimit.toNat + 160 ≤ top.toNat)]
    using [hhe, hac]
  -- the block length not a power of two: the error, its payload `1`
  rotate_left 5
  · have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    exact Tactic.frame_out (Tactic.frame_out (by rv_close)
      (Or.inl ⟨Nat.le_refl _, by simp only [Layouts.ResultVecU64.byteSize]; omega⟩) (Tactic.ne_of_toNat (by omega)))
      (Or.inl (by simp only [InRange, Layouts.ResultVecU64.byteSize]; rw [e8]; omega)) (Tactic.ne_of_toNat (by omega))
  · rw [run_none (MerkleP.log2_none hc)]
    simp only [QueriesResultAt, Layouts.ResultVecU64.tagOffset, Layouts.ResultVecU64.Err.tag, BitVec.add_zero]
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
      MachineState.getMem_setMem_eq]
  all_goals
    have hc8' := ovf hc_2
    have h3 : (regs .x13 <<< 3).toNat = 8 * (regs .x13).toNat := shl3 (by omega)
    obtain ⟨h, hh, hx⟩ := MerkleP.pow2_of hpre_14 hc_1
    have hd : Model.log2StrictRust (regs .x12) = some h := by rw [hx]; exact Model.log2StrictRust_two_pow hh
    have hS160 : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
    have hst : ∀ c : Word, Tactic.slotOk 160 c = true → (top + c).toNat < top.toNat := fun c hc =>
      Tactic.slot_lt hS160 hc
    have hlo : ∀ c : Word, Tactic.slotOk 160 c = true → env.stackLimit.toNat ≤ (top + c).toNat :=
      fun c hc => Tactic.slot_ge hS160 hc
    rw [hpre_2] at hpre_7 hpre_11
  -- the count zero: the exit with no query
  · have key : ∀ P : MachineState, (∀ b : Word, b.toNat < env.stackLimit.toNat ∨ top.toNat ≤ b.toNat →
        P.getMem b = m.getMem b) → SpongeAt P (regs .x11) t.sponge := fun P hP => by
      simpa using (hpre_6.stack hpre_8 hpre_7 hpre_11 hpre_5 hP).sponge
    refine hfin 0 8#64 [] t.sponge _ _ ⟨by rv_close, ⟨by rv_close, by rv_close, ⟨by rv_close, by rv_close,
      by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close,
      by rv_close, by rv_close, by rv_close⟩, by rv_close⟩, by rv_close, by rv_close,
      by rv_close, by simp, by decide, Or.inl rfl, ⟨by simp, by simp⟩, key _ fun b hb => ?_, ?_⟩
    · rcases hb with hb | hb
      · simp (disch := exact Nat.lt_of_lt_of_le hb (hlo _ rfl)) only [getMem_setMem_gt]
      · simp (disch := exact Nat.lt_of_lt_of_le (hst _ rfl) hb) only [getMem_setMem_lt]
    · rw [run_eq hd, hc]
      exact loop_stop (by simp)
  · rw [hc_3] at h3
    exact absurd (BitVec.eq_of_toNat_eq (by simp at h3; simp; omega)) hc
  · omega
  · rw [hc] at hc_3; exact absurd (by simp) hc_3
  -- the buffer allocated: on to the first sample
  · have hsp : (top + 18446744073709551456#64).toNat + 160 = top.toNat := tsub' (by decide) (by omega)
    have hFF : env.Frame top Tactic.F m ((((((MachineState.setMem m1 (top + 18446744073709551488#64) (regs .x13)).setMem
        (top + 18446744073709551496#64) (r1 .x10)).setMem (top + 18446744073709551504#64) 0#64).setMem
        (top + 18446744073709551480#64) (regs .x13)).setMem (top + 18446744073709551472#64) (regs .x11))) :=
      Tactic.frame_slot (Tactic.frame_slot (Tactic.frame_slot (Tactic.frame_slot (Tactic.frame_slot
        (Env.Frame.trans (by rv_close) hret1_14 (by omega) fun _ h => h.elim) (hlo _ rfl) (hst _ rfl)) (hlo _ rfl)
        (hst _ rfl)) (hlo _ rfl) (hst _ rfl)) (hlo _ rfl) (hst _ rfl)) (hlo _ rfl) (hst _ rfl)
    have hTM := hpre_6.frameF hFF hpre_5 (by omega) ⟨hpre_7, hpre_8⟩ hpre_11
    have hSt := fun (a : Word) (h : env.stackLimit.toNat ≤ a.toNat) => (Or.inr (by omega) :
      a.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ a.toNat)
    have hS3 : env.Static (((MachineState.setMem m1 (top + 18446744073709551488#64) (regs .x13)).setMem
        (top + 18446744073709551496#64) (r1 .x10)).setMem (top + 18446744073709551504#64) 0#64) :=
      Tactic.static_store (Tactic.static_store (Tactic.static_store hret1_15 (hSt _ (hlo _ rfl)))
        (hSt _ (hlo _ rfl))) (hSt _ (hlo _ rfl))
    have hn5 : env.next ((((((MachineState.setMem m1 (top + 18446744073709551488#64) (regs .x13)).setMem
        (top + 18446744073709551496#64) (r1 .x10)).setMem (top + 18446744073709551504#64) 0#64).setMem
        (top + 18446744073709551480#64) (regs .x13)).setMem (top + 18446744073709551472#64) (regs .x11))) =
        env.next m1 := by
      rw [Env.next_setMem_stack (hlo _ rfl), Env.next_setMem_stack (hlo _ rfl), Env.next_setMem_stack (hlo _ rfl),
        Env.next_setMem_stack (hlo _ rfl), Env.next_setMem_stack (hlo _ rfl)]
    refine outer hp hL hnS hsm hpre_3 hpre_15 hT hTl hfin (d := h) (q := r1 .x10) (regs .x13).toNat
      (regs .x13).toNat [] t.sponge _ _ ⟨by rv_close, by rv_close, by rv_close, by rv_close, by rv_close,
      by rv_close, ?_, by rv_close, ⟨⟨frame_mono hFF fun _ h => h.elim, by rv_close, ⟨by rv_close,
      by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close,
      by rv_close, by rv_close, by rv_close, by rv_close⟩, by rv_close, by rv_close, by rv_close⟩, by rv_close,
      by rv_close, by rv_close, ⟨hret1_16, by rw [hn5]; omega⟩, hc8', ⟨by simp [(r1 .x10).isLt], by simp⟩,
      by simpa using hTM.sponge, by simp⟩, by simp, ?_, (run_eq hd).symm, by simp, hh⟩
    · simp only [Tactic.rf]
      rw [hx]
      exact MerkleP.debruijn hc64 hS3 hB hBn hh
    · have : regs .x13 ≠ 0#64 := hc
      have : (regs .x13).toNat ≠ 0 := fun h0 => this (BitVec.eq_of_toNat_eq (by simpa using h0))
      omega

end Rv64mc.Proof.Whir.SampleQueriesPE

/-- info: 'Rv64mc.Proof.Whir.SampleQueriesPE.okE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.SampleQueriesPE.okE
