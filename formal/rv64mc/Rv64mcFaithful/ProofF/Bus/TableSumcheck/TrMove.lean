/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.TrMove

  **The transcript moved to the return**: from a memory `Mr` holding the transcript with no write since the entry
  outside the transcript, to any memory keeping the words no step writes since the entry (the slot and the
  transcript excepted) and the caller's words but the slot's (`TranscSlotPre`: the transcript above the frame or in a
  block of the caller's, its proof and blocks apart from the slot). This is `tmk_ok`'s `hTk`.

  ## Main results

  * `tr_move`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmkOk

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript (Apart)
open Rv64mc.ProofF.Auto (allocFacts)

variable {env : EnvH} {top : Word}

/-- **`tmk_ok`'s `hTk`**: the transcript at `Mr` (written only inside the transcript since the entry `m`) is the
transcript at `M''`. -/
theorem tr_move (hae : env.alloc = AllocEnv.image) {live bs : List Hole} {tr sl : Word} {t t' : Model.TState}
    {m M Mr M'' : MachineState}
    (hpre : TranscSlotPre env live bs top tr sl GenF.Layouts.ResultTableEvaluations.byteSize t m)
    (hw : WindowsH env top M)
    (hblk : ∀ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0)
    (hsw : sl.toNat + 24 ≤ 2 ^ 64) (hTx : TranscriptAtH env Mr tr t' bs)
    (hpa : proofAddr Mr tr = proofAddr m tr)
    (hkr : ∀ y, ¬ MayWriteH env.stackLimit env.alloc live [] top
      (fun a => tr.toNat ≤ a.toNat ∧ a.toNat < tr.toNat + GenF.Layouts.Transcript.byteSize) y →
      Mr.getMem y = m.getMem y)
    (ha : ∀ y, ¬ MayWriteH env.stackLimit env.alloc live [] top
      (fun a => (sl.toNat ≤ a.toNat ∧ a.toNat < sl.toNat + GenF.Layouts.ResultTableEvaluations.byteSize) ∨
        (tr.toNat ≤ a.toNat ∧ a.toNat < tr.toNat + GenF.Layouts.Transcript.byteSize)) y →
      M''.getMem y = m.getMem y)
    (hb : ∀ y : Word, top.toNat ≤ y.toNat ∨ (∃ b ∈ live, b.Mem y.toNat) → y ≠ sl → y ≠ sl + 8#64 →
      y ≠ sl + 16#64 → M''.getMem y = Mr.getMem y) :
    TranscriptAtH env M'' tr t' bs ∧ proofAddr M'' tr = proofAddr m tr := by
  have hprot := prot_tr hae hpre hw hblk
  obtain ⟨hbs, ⟨-, hdT, -, -⟩, hoT, -, -, hsa, -, hAt, hAp, hAb⟩ := hpre
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hw
  have hlay := env.layout
  have s8 : (sl + 8#64).toNat = sl.toNat + 8 := by bv_omega
  have s16 : (sl + 16#64).toNat = sl.toNat + 16 := by bv_omega
  -- the transcript's words: above the frame or in a block of the caller's, apart from the slot
  have hst : ∀ x : Word, tr.toNat ≤ x.toNat → x.toNat < tr.toNat + GenF.Layouts.Transcript.byteSize →
      M''.getMem x = Mr.getMem x := by
    intro x h1 h2
    simp only [Apart, GenF.Layouts.ResultTableEvaluations.byteSize, GenF.Layouts.Transcript.byteSize] at hAt h2
    refine hb x ?_ (Tactic.ne_of_toNat (by omega)) (Tactic.ne_of_toNat (by omega))
      (Tactic.ne_of_toNat (by omega))
    simp only [OffFree, DstOk, GenF.Layouts.Transcript.byteSize] at hoT hdT
    rcases hoT with h | ⟨ho1, -⟩ | ⟨b, hb, hb1, hb2⟩
    · omega
    · left
      rcases hdT with h | h | h
      · omega
      · omega
      · omega
    · exact .inr ⟨b, hb, by simp only [Hole.Mem, Hole.stop]; omega⟩
  have hfr : FrameW (fun x => M''.getMem x ≠ Mr.getMem x) Mr M'' := fun x hx => Classical.not_not.1 hx
  refine ⟨hTx.keep hfr (fun x h1 h2 h => h (hst x h1 h2)) (fun x h1 h2 h => h ?_)
    (fun b hbb x h1 h2 h => h ?_), ?_⟩
  · rw [hpa] at h1 h2
    by_cases hs : tr.toNat ≤ x.toNat ∧ x.toNat < tr.toNat + GenF.Layouts.Transcript.byteSize
    · exact hst x hs.1 hs.2
    have hn := hprot x (.inr (.inl ⟨h1, h2⟩))
    simp only [Apart, GenF.Layouts.ResultTableEvaluations.byteSize, GenF.Layouts.Proof.byteSize] at hAp h2
    have hsl : ¬ (sl.toNat ≤ x.toNat ∧ x.toNat < sl.toNat + 24) := by omega
    have hW1 : ¬ MayWriteH env.stackLimit env.alloc live [] top
        (fun a => (sl.toNat ≤ a.toNat ∧ a.toNat < sl.toNat + GenF.Layouts.ResultTableEvaluations.byteSize) ∨
          (tr.toNat ≤ a.toNat ∧ a.toNat < tr.toNat + GenF.Layouts.Transcript.byteSize)) x := by
      rintro (h | (h | h) | h | h)
      · exact hn (.inl h)
      · exact hsl h
      · exact hs h
      · exact hn (.inr (.inr (.inl h)))
      · exact hn (.inr (.inr (.inr h)))
    have hW2 : ¬ MayWriteH env.stackLimit env.alloc live [] top
        (fun a => tr.toNat ≤ a.toNat ∧ a.toNat < tr.toNat + GenF.Layouts.Transcript.byteSize) x := by
      rintro (h | h | h | h)
      · exact hn (.inl h)
      · exact hs h
      · exact hn (.inr (.inr (.inl h)))
      · exact hn (.inr (.inr (.inr h)))
    rw [ha x hW1, hkr x hW2]
  · have hbl := hbs b hbb
    obtain ⟨hb1, hb2, hb3⟩ := hblk b hbl
    have hAb' := hAb b hbb
    simp only [Apart, GenF.Layouts.ResultTableEvaluations.byteSize] at hAb'
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hAb'
    refine hb x (.inr ⟨b, hbl, by simp only [Hole.Mem, Hole.stop]; omega⟩) (Tactic.ne_of_toNat (by omega))
      (Tactic.ne_of_toNat (by omega)) (Tactic.ne_of_toNat (by omega))
  · have hdT' := hdT
    simp only [DstOk, GenF.Layouts.Transcript.byteSize] at hdT'
    have e : (tr + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat = tr.toNat + 328 := by
      simp only [GenF.Layouts.Transcript.proof]; bv_omega
    unfold proofAddr
    rw [hst _ (by rw [e]; omega) (by rw [e]; simp only [GenF.Layouts.Transcript.byteSize]; omega)]
    exact hpa

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.tr_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tr_move

end Rv64mc.ProofF.Bus.TableSumcheck
