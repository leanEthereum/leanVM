/-
  Rv64mc.Proof.Whir.SampleQueriesP

  `sample_queries` against its partial contract with a block length that is not zero
  (`Spec.Whir.Transcript.sampleQueriesSpecN`), over the partial contracts of `handle_error`, `alloc` and
  `Sponge::sample`. The entry (here) tests the block length (`x & (x - 1)`, else the error: the Model's
  `log2_strict` is `none`, `MerkleP.log2_none`), checks the count's bytes and allocates them (the count `0` takes the
  dangling buffer and goes to the exit), reads the depth from the de Bruijn table (`MerkleP.debruijn`: `ctz`, the
  Model's) and reaches `Sponge::sample`'s call (`CInv`), from where `SampleQueriesP.Loop.outer` runs the two loops
  to the exit (`SampleQueriesP.Defs.fin_ok`).

  The data facts are environment facts of the image: the de Bruijn multiplier and table (`DataRef.Words`) and the
  table's address 8-byte aligned, not wrapping.

  ## Main results

  * `ok`
-/

import Rv64mc.Proof.Whir.SampleQueriesP.Loop
import Rv64mc.Proof.Transcript.MerkleP.Entry

namespace Rv64mc.Proof.Whir.SampleQueriesP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Whir.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Proof.Transcript
open Rv64mc.Proof.Whir.VecWordT (shl3 ovf)
open Rv64mc.Gen.Verifier.Whir.SampleQueries (Link tmpl d_c8_14ca7de5_words d_c64_b1d69b10_words)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- A word `t - k` of the frame, as the code writes it, as a number. -/
theorem tsub' {t c : Word} {k : Nat} (hc : c = BitVec.ofNat 64 (2 ^ 64 - k)) (hk : k ≤ t.toNat) :
    (t + c).toNat + k = t.toNat := by
  rw [hc, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

set_option rv_sym.heap true in
/-- **`sample_queries` keeps its contract with a block length that is not zero**, with its 160-byte frame and its
    callees' stack. -/
theorem ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hc8 : DataRef.Words env L.d_c8_14ca7de5 d_c8_14ca7de5_words)
    (hc64 : DataRef.Words env L.d_c64_b1d69b10 d_c64_b1d69b10_words)
    (hB : (L.d_c64_b1d69b10.hi + L.d_c64_b1d69b10.lo).toNat % 8 = 0)
    (hBn : (L.d_c64_b1d69b10.hi + L.d_c64_b1d69b10.lo).toNat + 64 < 2 ^ 64)
    {need needH needA needS : Nat} (hnH : 160 + needH ≤ need) (hnA : 160 + needA ≤ need)
    (hnS : 160 + needS ≤ need) (hhe : NoReturn env p L.handleError.idx needH)
    (hac : AllocSpec env p L.alloc.idx needA) (hsm : Sample.spec env p L.sample.idx needS) :
    sampleQueriesSpecN env p i need := by
  intro t
  rv_auto hp stop [2] with [hL, hc8, hc64]
  have hlay := env.layout
  have hS : top.toNat ≤ (regs .x10).toNat := by rw [← hpre_2]; exact hpre_9
  have hSn : (regs .x10).toNat + 24 < 2 ^ 64 := by simpa using hpre_10
  have hT : top.toNat ≤ (regs .x11).toNat := by rw [← hpre_2]; exact hpre_7
  have hTl : (regs .x11).toNat + 360 < 2 ^ 64 := by simpa using hpre_8
  have hfin := fin_ok (L := L) hp hk hpre_3 (by omega) hpre_5 ⟨hpre_6, ⟨hpre_7, hpre_8⟩, ⟨hpre_9, hpre_10⟩, hpre_11,
    hpre_12, hpre_13⟩ hpre_2
  rv_sym hp stop [152, 234] with [hL, hc8, hc64, (by omega : env.stackLimit.toNat + 160 ≤ top.toNat)]
    using [hhe, hac]
  -- the block length not a power of two: the error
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

end Rv64mc.Proof.Whir.SampleQueriesP

/-- info: 'Rv64mc.Proof.Whir.SampleQueriesP.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.SampleQueriesP.ok
