/-
  Rv64mcFaithful.ProofF.Transcript.GrindCheck.Tail

  `grind_check`'s tail (labels 46 to 75): the permutation's challenge kept as the ground one (`grounded`), and in
  checked mode lane `2` tested against the grind's mask (`powMask`); `Ok` or `Err(GrindingNonce)`, the epilogue.

  ## Main results

  * `tail_ok`
-/

import Rv64mcFaithful.ProofF.Transcript.GrindCheck.Defs
import Rv64mc.Proof.Transcript.Sample
import Rv64mc.Proof.Transcript.AbsorbNonce
import Rv64mc.Proof.Transcript.GrindCheck

namespace Rv64mc.ProofF.Transcript.GrindCheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters
open Rv64mc.ProofF.Shared
open Rv64mc.Spec.Transcript (SpongeAt)
open Rv64mc.GenF.Verifier.Transcript.Transcript.GrindCheck (Link tmpl)

/-! ## The mask and the verdict, as the code computes them -/

/-- **The verdict**: `((0 < pow & mask) - 1) | 3` is `Ok`'s niche where the masked bits are zero, `3` otherwise. -/
theorem verdict_eq (x : Word) :
    (BinOp.ult.eval 0#64 x + 18446744073709551615#64 ||| 3#64) =
      if x = 0#64 then 18446744073709551615#64 else 3#64 := by
  by_cases hx : x = 0#64
  · subst hx; decide
  · have hu : BinOp.ult.eval 0#64 x = 1#64 := by
      have : x.toNat ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq (by simpa using h))
      simp [BinOp.eval, BitVec.ult]; omega
    rw [hu, ite_eq_right_iff.2 (fun h => absurd h hx)]; decide

/-- **The `checked` byte**, read through a memory that keeps its doubleword: zero exactly in a replay. -/
theorem checked_iff {env : EnvH} {M m : MachineState} {a : Word} {t : Model.TState} {bs : List Heap.Llff.Hole}
    (hT : TranscriptAtH env m a t bs) (h : M.getMem (a + 352#64) = m.getMem (a + 352#64)) :
    BitVec.zeroExtend 64 (M.getByte (a + 352#64)) = 0#64 ↔ t.checked = false := by
  have hn := hT.nowrap
  have ha := hT.aligned
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  have hal : alignToDword (a + 352#64) = a + 352#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_alignToDword, show (352#64 : Word) = BitVec.ofNat 64 352 from rfl, toNat_add_ofNat (by omega)]
    omega
  have hb : M.getByte (a + 352#64) = Spec.Transcript.boolByte t.checked :=
    (getByte_congr (m := m) (m' := M) (by rw [hal]; exact h)).trans hT.checked
  rw [hb]
  cases t.checked <;> decide

/-- **The memory after the ground challenge's stores**: its tag, then the state's lanes `0` and `1`. -/
abbrev groundMem (M : MachineState) (a : Word) : MachineState :=
  ((M.setMem a 1#64).setMem (a + 8#64) (M.getMem (a + 24#64))).setMem (a + 16#64) (M.getMem (a + 32#64))

/-- **The tail's memory facts**: the frame over the contract's write set, and the transcript the Model's, its sponge
`grounded (nonced t.sponge v)`. -/
theorem tail_facts {env : EnvH} {top : Word} {regs : Reg → Word} {m : MachineState} {t : Model.TState}
    {bs : List Heap.Llff.Hole} (F : Fx env top regs m t bs) (h2 : regs .x2 = top) {v : E} {M : MachineState}
    (hFr : ∀ x, ¬ Wr env regs m x → M.getMem x = m.getMem x)
    (hS : SpongeAt M (regs .x10) (nonced t.sponge v))
    (h336 : M.getMem (regs .x10 + 336#64) = BitVec.ofNat 64 (t.streamOffset + 1))
    (h328 : M.getMem (regs .x10 + 328#64) = m.getMem (regs .x10 + 328#64))
    (h344 : M.getMem (regs .x10 + 344#64) = m.getMem (regs .x10 + 344#64))
    (h352 : M.getMem (regs .x10 + 352#64) = m.getMem (regs .x10 + 352#64))
    (hv : t.proof.stream[t.streamOffset]? = some v) :
    (∀ x, ¬ Wr env regs m x → (groundMem M (regs .x10)).getMem x = m.getMem x) ∧
    TranscriptAtH env (groundMem M (regs .x10)) (regs .x10)
      { t with streamOffset := t.streamOffset + 1, sponge := grounded (nonced t.sponge v) } bs := by
  obtain ⟨hT, hW, hroom, hal, hA8, hAw, hAs, hQ8, hQw, hQs, hQA, hbsa, -⟩ := F
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hlt := (List.getElem?_eq_some_iff.1 hv).1
  have hAn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hAn
  have hak : ∀ j, j ≤ 360 → (regs .x10 + BitVec.ofNat 64 j).toNat = (regs .x10).toNat + j := fun j hj =>
    toNat_add_ofNat (by omega)
  have hthru : ∀ x : Word, (x.toNat < (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ x.toNat) →
      (groundMem M (regs .x10)).getMem x = M.getMem x := fun x hx => by
    unfold groundMem
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hak 16 (by decide)]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hak 8 (by decide)]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have hout : ∀ x, ¬ Wr env regs m x → (groundMem M (regs .x10)).getMem x = m.getMem x := fun x hx => by
    simp only [Wr, StackW, h2, GenF.Layouts.Transcript.byteSize] at hx
    rw [hthru x (by omega)]
    exact hFr x (by simp only [Wr, StackW, h2, GenF.Layouts.Transcript.byteSize]; omega)
  have hword : ∀ j, 24 ≤ j → j < 360 → (groundMem M (regs .x10)).getMem (regs .x10 + BitVec.ofNat 64 j) =
      M.getMem (regs .x10 + BitVec.ofNat 64 j) := fun j h1 h3 => hthru _ (by rw [hak j (by omega)]; omega)
  refine ⟨hout, TranscriptAtH.update hT ?_ (by omega) ((hword 336 (by decide) (by decide)).trans h336)
    ((hword 328 (by decide) (by decide)).trans h328) ((hword 344 (by decide) (by decide)).trans h344)
    ((hword 352 (by decide) (by decide)).trans h352) ?_ ?_⟩
  · rw [show regs .x10 + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge = regs .x10 from BitVec.add_zero _]
    have hl := Proof.Transcript.Sample.lanes01 hS
    refine hS.setGround (fun j h1 h3 => hword j h1 (by omega)) ?_
    simp only [Spec.Transcript.OptionEAt, EAt, Layouts.Sponge.ground, Layouts.OptionE.tagOffset,
      Layouts.OptionE.Some.tag, Layouts.OptionE.Some.f0, Layouts.E.c0, Layouts.E.c1, BitVec.add_zero,
      Proof.Transcript.add_ofNat_lit, Model.limbs_challengeRust]
    unfold groundMem
    refine ⟨?_, ?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hak 16 (by decide)]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hak 8 (by decide)]; omega)),
        MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hak 16 (by decide), hak 8 (by decide)]; omega)),
        show (BitVec.ofNat 64 8 : Word) = 8#64 from rfl, MachineState.getMem_setMem_eq]
      exact hl.1
    · rw [show (BitVec.ofNat 64 16 : Word) = 16#64 from rfl, MachineState.getMem_setMem_eq]
      exact hl.2
  · intro x h1 h3
    simp only [proofAddr, GenF.Layouts.Transcript.proof, GenF.Layouts.Proof.byteSize] at h1 h3
    exact hout x (by simp only [Wr, StackW, h2, GenF.Layouts.Transcript.byteSize]; omega)
  · intro b hb x h1 h3
    obtain ⟨hb1, hb2, hb3⟩ := hT.proof.heap b hb
    have hba := hbsa b hb
    exact hout x (by simp only [Wr, StackW, h2, GenF.Layouts.Transcript.byteSize]; omega)

set_option maxHeartbeats 225000 in -- one executor run: labels 46 to 75 on two paths
set_option rv_sym.heap true in
/-- **The tail** (labels 46 to 75), from the cut after `absorb_nonce`'s permutation to the return. -/
theorem tail_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {t : Model.TState} {bs : List Heap.Llff.Hole} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (F : Fx env top regs m t bs) (h2 : regs .x2 = top)
    (hk : ∀ r' m', HoldsTH.post env (Post env t bs) (Wr env) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {v : E} {R : Reg → Word} {M : MachineState} (hM : Tail env ret top regs m t v R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 92, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hT, hW, hroom, hal, hA8, hAw, hAs, -, -, -, -, -, -⟩ := id F
  have hwf : 0xa0000000 ≤ env.stackLimit.toNat ∧ 0x10000000 ≤ env.alloc.bottom ∧
      env.alloc.bottom ≤ env.alloc.top ∧ env.alloc.top ≤ 0x78000000 ∧ top.toNat ≤ 0xc0000000 ∧
      env.alloc.top ≤ env.staticLo.toNat ∧ env.staticLo.toNat ≤ env.staticHi.toNat ∧
      env.staticHi.toNat ≤ env.stackLimit.toNat := by
    have := hW.winFacts; unfold WinFacts at this; omega
  unfold Tail Kept at hM
  rv_introT hM
  rv_symTH hp
  all_goals
    have htf := tail_facts F h2 hM_17 hM_27 hM_20 hM_21 hM_22 hM_23 hM_24
    have hb : (regs .x11).toNat ≠ 0 := fun h => hM_26 (BitVec.eq_of_toNat_eq (by simpa using h))
  -- a replay: `Ok`
  · exact htf.1
  · have hck := (checked_iff hT hM_23).1 hc
    show match (Model.TM.grindCheck (regs .x11).toNat).run t with
      | some ((), t') => _ | none => _
    have hcond : (!t.checked || (nonced t.sponge v).state.getD 2 0 &&& Model.powMask (regs .x11).toNat = 0#64) =
        true := by rw [hck]; rfl
    rw [run_nonce hb hM_24 hM_25, ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    exact ⟨rfl, htf.2, hM_21⟩
  -- checked: lane `2` against the mask
  · exact htf.1
  · have hck : t.checked = true := by
      cases h : t.checked
      · exact absurd ((checked_iff hT hM_23).2 h) hc
      · rfl
    have hpow : M.getMem (regs .x10 + 40#64) = (nonced t.sponge v).state.getD 2 0 :=
      Proof.Transcript.AbsorbNonce.lane2 hM_27
    show match (Model.TM.grindCheck (regs .x11).toNat).run t with
      | some ((), t') => _ | none => _
    rw [run_nonce hb hM_24 hM_25, Proof.Transcript.GrindCheck.mask_eq, verdict_eq, hpow]
    by_cases hz : (nonced t.sponge v).state.getD 2 0 &&& Model.powMask (regs .x11).toNat = 0#64
    · have hcond : (!t.checked || (nonced t.sponge v).state.getD 2 0 &&& Model.powMask (regs .x11).toNat =
          0#64) = true := by rw [hck, hz]; rfl
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), ite_eq_left_of_eq_true _ _ (eq_true hz)]
      exact ⟨rfl, htf.2, hM_21⟩
    · have hcond : (!t.checked || (nonced t.sponge v).state.getD 2 0 &&& Model.powMask (regs .x11).toNat =
          0#64) = false := by rw [hck]; simpa using hz
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hcond]; decide)),
        ite_eq_right_of_eq_false _ _ (eq_false hz)]
      exact ⟨by decide, fun h => by simp [grindFail, hM_25] at h⟩

end Rv64mc.ProofF.Transcript.GrindCheck
