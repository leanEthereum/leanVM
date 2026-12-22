/-
  LeanVM.Guest.B1.Pcs.FoldRunInv

  leanPCS's fold rounds, read backwards from an accepted run.
-/

module

public import LeanVM.Guest.B1.Pcs.FoldRun
import LeanVM.Guest.B1.Whir.CInvRound
import LeanVM.Guest.B1.Sumcheck.Run

/-!
# The fold rounds, backwards

`foldRounds_runsTo` runs the verifier's `foldRounds` on given words. Completeness starts from the
other end: the verifier accepted, and the words are to be found. **`foldRun_of_runPcs`**: an
accepted run of `LeanPcs.foldRounds` from a sponge the guest carries as `⟨S, []⟩` read the words of
some rounds, on which `foldRun` returns what the run returned, and left a sponge carried as the
state `foldRun` leaves. At zero bits `foldRounds` is the closing sumcheck (`foldRounds_zero`).

The proof reads leanVM's carried run backwards (`Whir.runTc` and its primitives), which
`runTyped_spongeOnly` takes leanPCS's run to.
-/

@[expose] public section

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (VerifierProgram Sponge dsObserve powOk challengeOf)
open LeanVM.Guest.B1.Whir (runTc runTc_bind_some runTc_ret_inv runTc_readE runTc_readScalars
  runTc_sampleE_none runTc_grindPoW runTc_detTo runTc_eq_runT)
open LeanVM.Guest.B1.Tables (TSt runT_of_runId tcar_none)
open LeanPcs (Digest320)

/-- A grind then a sample, backwards: a squeeze at zero bits; else the nonce read, its
permutation's proof of work passing, and that permutation's challenge. -/
private theorem runTc_grind_sample {α : Type} {bits : ℕ} {f : E → VerifierProgram α} {st : TSt}
    {r : α × TSt} (hg : st.ground = none)
    (h : runTc ((VerifierProgram.grindProofOfWork bits).bind fun _ ↦
      VerifierProgram.sampleChallenge.bind f) st = some r) :
    (bits = 0 ∧ runTc (f st.sponge.squeeze.1)
        ⟨st.sponge.squeeze.2, none, st.stream, st.openings, st.roots⟩ = some r) ∨
      (bits ≠ 0 ∧ ∃ n xs, st.stream = n :: xs ∧
        powOk bits (Keccak.lane (st.sponge.nonceState n) 3) = true ∧
        runTc (f (challengeOf (st.sponge.nonceState n)))
          ⟨⟨st.sponge.nonceState n, []⟩, none, xs, st.openings, st.roots⟩ = some r) := by
  by_cases hb : bits = 0
  · subst hb
    exact .inl ⟨rfl, runTc_sampleE_none h hg⟩
  · obtain ⟨n, xs, hs, -, hok, h'⟩ := runTc_grindPoW hb h
    exact .inr ⟨hb, n, xs, hs, hok, h'⟩

/-- **The fold rounds, backwards**, in leanVM's carried run. -/
private theorem foldRounds_inv (bits : ℕ) :
    ∀ (n : ℕ) {claim : E} {S : KeccakState} {F : Fs} {xs : List E}
      {os : List (List Compile.Opening)} {R : List (Digest256 × ℕ × ℕ × ℕ)} {a : List E × E}
      {st1 : TSt}, F.Sim ⟨S, []⟩ → (∃ sp, F.Carries sp) →
      runTc (LeanPcs.foldRounds bits n claim) ⟨F, none, xs, os, R⟩ = some (a, st1) →
      ∃ rounds xs' out, rounds.length = n ∧ xs = foldWords bits rounds ++ xs' ∧
        foldRun bits rounds S claim = some out ∧ a = (out.1, out.2.1) ∧
        st1.sponge.Sim ⟨out.2.2, []⟩ ∧ st1 = ⟨st1.sponge, none, xs', os, R⟩
  | 0, claim, S, F, xs, os, R, a, st1, hF, _, h => by
    have e := runTc_ret_inv (α := List E × E) h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨[], xs, ([], claim, S), rfl, rfl, rfl, rfl, hF, rfl⟩
  | n + 1, claim, S, F, xs, os, R, a, st1, hF, hc, h => by
    unfold LeanPcs.foldRounds at h
    obtain ⟨msg, st2, h1, h2⟩ := runTc_bind_some h
    have h1c := h1
    unfold sumcheckRoundPoly at h1
    obtain ⟨c0, xs1, hs1, -, h1⟩ := runTc_readE h1
    obtain ⟨tl, xs2, htl, hs2, -⟩ := runTc_readScalars (3 - 2) _ _ rfl h1
    obtain ⟨c2, rfl⟩ : ∃ c2, tl = [c2] := by
      match tl, htl with
      | [c2], _ => exact ⟨c2, rfl⟩
    simp only at hs1 hs2
    have hxs : xs = [c0, c2] ++ xs2 := by rw [hs1, hs2]; rfl
    rw [hxs] at h1c
    have hf := (runsTo_roundPolyNone ⟨S, []⟩ claim c0 [c2] 3 rfl).sim hF (Fs.Sim.refl _)
    obtain ⟨emsg, hsim2, est2⟩ := runTc_detTo h1c hf hc
    subst emsg
    rw [est2] at h2
    set s := (⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve with hs
    have es : ((⟨S, []⟩ : Fs).absorb c0 dsObserve).absorbAll [c2] dsObserve = s := rfl
    rw [es] at hsim2
    rcases runTc_grind_sample rfl h2 with ⟨hb, h3⟩ | ⟨hb, nn, xs3, hs3, hok, h3⟩
    · rw [hsim2.squeeze] at h3
      obtain ⟨p, st3, h4, h5⟩ := runTc_bind_some h3
      have hc1 : ∃ sp, (⟨s.squeeze.2.state, []⟩ : Fs).Carries sp :=
        ⟨⟨s.perm, [], none⟩, rfl, rfl, rfl⟩
      have h4' : runTc (LeanPcs.foldRounds bits n
          (polyEval [c0, claim + sumE [c2], c2] s.squeeze.1))
          ⟨⟨s.squeeze.2.state, []⟩, none, xs2, os, R⟩ = some (p, st3) := h4
      rw [← plain_eval] at h4'
      obtain ⟨rounds, xs', out, hl, hx, hrun, ea, hsim, est⟩ :=
        foldRounds_inv bits n (Fs.Sim.refl _) hc1 h4'
      subst ea
      have e := runTc_ret_inv h5
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨(c0, c2, 0) :: rounds, xs', _, by simp [hl], ?_,
        foldRun_cons (show foldStep bits S (c0, c2, 0) = some (s.squeeze.1, s.squeeze.2.state) by
          rw [foldStep, ite_eq_left hb]) hrun, rfl, hsim, est⟩
      rw [hxs, hx, foldWords_cons, roundWords, ite_eq_left hb]
      rfl
    · simp only at hs3
      rw [hsim2.nonceState nn] at hok h3
      obtain ⟨p, st3, h4, h5⟩ := runTc_bind_some h3
      have hc1 : ∃ sp, (⟨s.nonceState nn, []⟩ : Fs).Carries sp :=
        ⟨⟨s.nonceState nn, [], none⟩, rfl, rfl, rfl⟩
      have h4' : runTc (LeanPcs.foldRounds bits n
          (polyEval [c0, claim + sumE [c2], c2] (challengeOf (s.nonceState nn))))
          ⟨⟨s.nonceState nn, []⟩, none, xs3, os, R⟩ = some (p, st3) := h4
      rw [← plain_eval] at h4'
      obtain ⟨rounds, xs', out, hl, hx, hrun, ea, hsim, est⟩ :=
        foldRounds_inv bits n (Fs.Sim.refl _) hc1 h4'
      subst ea
      have e := runTc_ret_inv h5
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨(c0, c2, nn) :: rounds, xs', _, by simp [hl], ?_,
        foldRun_cons (foldStep_grind hb S hok) hrun, rfl, hsim, est⟩
      rw [hxs, hs3, hx, foldWords_cons, roundWords, ite_eq_right hb]
      rfl

/-- **An accepted run of the fold rounds read some rounds' words**: from a sponge the guest
carries as `⟨S, []⟩`, the stream starts with the words of `n` rounds on which `foldRun` returns the
challenges and the claim the run returned, the sponge left is carried as the state `foldRun`
leaves, and the openings and the roots are untouched. -/
theorem foldRun_of_runPcs {bits n : ℕ} {claim : E} {S : KeccakState} {sp : Sponge}
    (hs : (⟨S, []⟩ : Fs).Carries sp) {xs : List E} {os : List (List LeanPcs.Opening)}
    {roots : List (Digest320 × ℕ × ℕ × ℕ)} {a : List E × E} {st' : LeanPcs.TypedState}
    (h : runPcs (LeanPcs.foldRounds bits n claim) ⟨sp, xs, os, roots⟩ = some (a, st')) :
    ∃ rounds xs' out, rounds.length = n ∧ xs = foldWords bits rounds ++ xs' ∧
      foldRun bits rounds S claim = some out ∧ a = (out.1, out.2.1) ∧
      (⟨out.2.2, []⟩ : Fs).Carries st'.sponge ∧ st' = ⟨st'.sponge, xs', os, roots⟩ := by
  rw [runPcs, runTyped_spongeOnly keccak256 _ keccakF1600 (spongeOnly_foldRounds bits n claim) sp
    xs [] [] os roots] at h
  obtain ⟨⟨a', t⟩, ht, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨s', hT, hcar⟩ := runT_of_runId _ ⟨⟨S, []⟩, none, xs, [], []⟩ sp (tcar_none.mpr hs) a' t ht
  rw [← runTc_eq_runT] at hT
  obtain ⟨rounds, xs', out, hl, hx, hrun, ea, hsim, est⟩ :=
    foldRounds_inv bits n (Fs.Sim.refl _) ⟨sp, hs⟩ hT
  simp only [TSt.mk.injEq, true_and] at est
  obtain ⟨hg, hstream, -, -⟩ := est
  rw [hg] at hcar
  refine ⟨rounds, xs', out, hl, hx, hrun, ea, ⟨hcar.1.trans hsim.1, hcar.2.1.trans hsim.2, hg⟩, ?_⟩
  rw [hstream]

end LeanVM.Guest.B1.Pcs

end
