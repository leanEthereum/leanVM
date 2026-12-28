/-
  LeanVM.Guest.B1.Whir.CInvRound

  Plain sumcheck rounds and a level's fold rounds, read backwards from an accepting run.
-/

module

public import LeanVM.Guest.B1.Whir.CInv
public import LeanVM.Guest.B1.Whir.TailRun
import LeanVM.Guest.B1.Whir.Run
import LeanVM.Guest.B1.Sumcheck.Run
import LeanVM.Protocol.Compile.Prog

/-!
# Fold rounds, backwards

* `runTc_readE`, `runTc_sampleE_none`, `runTc_grindPoW`: the Spec's reads, samples and grinds in
  a sequence, backwards.
* `runT_of_runsTo`: a forward run reading no opening is the carried run on any rest, to a sponge
  `Sim` to the forward run's.
* `sumcheck_inv`: `n` plain rounds of `sumcheck _ 3` from a carried sponge `Sim` to `⟨S, []⟩` read
  their words `tailWords pairs` and return `tailRun`'s.
* `rsSt`, `rsAlphas`, `rsF`: a level's state, alphas and sponge after its fold rounds on the words
  `pairs`; `levelFolds_inv`: an accepting run of `levelFolds` read them.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Tables (TSt runT TCar runT_of_runId runId_of_runT tcar_none)

@[expose] public section

variable {α β : Type}

/-! ## The primitives in a sequence -/

theorem runTc_readE {f : E → VerifierProgram α} {st : TSt} {r : α × TSt}
    (h : runTc (VerifierProgram.readScalar.bind f) st = some r) :
    ∃ x xs, st.stream = x :: xs ∧ st.ground = none ∧
      runTc (f x) ⟨st.sponge.absorb x dsObserve, none, xs, st.openings, st.roots⟩ = some r :=
  runTc_read (k := f) h

theorem runTc_sampleE_none {f : E → VerifierProgram α} {st : TSt} {r : α × TSt}
    (h : runTc (VerifierProgram.sampleChallenge.bind f) st = some r) (hg : st.ground = none) :
      runTc (f st.sponge.squeeze.1) ⟨st.sponge.squeeze.2, none, st.stream, st.openings, st.roots⟩ =
        some r :=
  runTc_sample_none (k := f) h hg

theorem runTc_grindPoW {b : ℕ} (hb : b ≠ 0) {f : Unit → VerifierProgram α} {st : TSt}
    {r : α × TSt} (h : runTc ((VerifierProgram.grindProofOfWork b).bind f) st = some r) :
    ∃ n xs, st.stream = n :: xs ∧ st.ground = none ∧
      powOk b (Keccak.lane (st.sponge.nonceState n) 3) = true ∧
      runTc (f ()) ⟨⟨st.sponge.nonceState n, []⟩, some (challengeOf (st.sponge.nonceState n)),
        xs, st.openings, st.roots⟩ = some r := by
  unfold VerifierProgram.grindProofOfWork at h
  simp only [hb, ↓reduceIte] at h
  exact runTc_grind (k := f ()) h

/-- **A forward run reading no opening is the carried run** on any rest, to a sponge `Sim` to the
forward run's. -/
theorem runT_of_runsTo {p : VerifierProgram α} {F F' : Fs} {xs : List E} {a : α}
    (h : RunsTo p F xs a F') (hc : ∃ sp, F.Carries sp) (rest : List E)
    (os : List (List Opening)) (R : List (Digest256 × ℕ × ℕ × ℕ)) :
    ∃ F'', F''.Sim F' ∧ runT p ⟨F, none, xs ++ rest, os, R⟩ = some (a, ⟨F'', none, rest, os, R⟩) := by
  have := runT_of_runsWith (RunsTo.withRoots h R) hc rest os
  simpa using this

/-- An accepting `runTc` from a carried sponge returns what a forward run reading no opening
does, its sponge `Sim` to that run's. -/
theorem runTc_detTo {p : VerifierProgram α} {F F' : Fs} {xs rest : List E} {a b : α}
    {os : List (List Opening)} {R : List (Digest256 × ℕ × ℕ × ℕ)} {st1 : TSt}
    (h : runTc p ⟨F, none, xs ++ rest, os, R⟩ = some (b, st1)) (hf : RunsTo p F xs a F')
    (hc : ∃ sp, F.Carries sp) : b = a ∧ st1.sponge.Sim F' ∧ st1 = ⟨st1.sponge, none, rest, os, R⟩ :=
  runTc_det (os := []) (by simpa using h) (RunsTo.withRoots hf R) hc

/-! ## Plain rounds -/

/-- **A plain round's message, backwards**: an accepted read of a round's polynomial of degree two,
from a sponge carried as `⟨S, []⟩`, read two words `c0` and `c2`, returned the polynomial they give
with the claim, and left a sponge carried as the one that absorbed them. -/
theorem runTc_roundPoly {claim : E} {S : KeccakState} {F : Fs} {xs : List E}
    {os : List (List Opening)} {R : List (Digest256 × ℕ × ℕ × ℕ)} {msg : List E} {st : TSt}
    (hF : F.Sim ⟨S, []⟩) (hc : ∃ sp, F.Carries sp)
    (h : runTc (sumcheckRoundPoly 3 claim none) ⟨F, none, xs, os, R⟩ = some (msg, st)) :
    ∃ c0 c2 xs', xs = [c0, c2] ++ xs' ∧ msg = [c0, claim + sumE [c2], c2] ∧
      st.sponge.Sim ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve) ∧
      st = ⟨st.sponge, none, xs', os, R⟩ := by
  have h1 := h
  unfold sumcheckRoundPoly at h1
  obtain ⟨c0, xs1, hs1, -, h1⟩ := runTc_readE h1
  obtain ⟨tl, xs2, htl, hs2, -⟩ := runTc_readScalars (3 - 2) _ _ rfl h1
  obtain ⟨c2, rfl⟩ : ∃ c2, tl = [c2] := by
    match tl, htl with
    | [c2], _ => exact ⟨c2, rfl⟩
  simp only at hs1 hs2
  have hxs : xs = [c0, c2] ++ xs2 := by rw [hs1, hs2]; rfl
  rw [hxs] at h
  have hf := (runsTo_roundPolyNone ⟨S, []⟩ claim c0 [c2] 3 rfl).sim hF (Fs.Sim.refl _)
  obtain ⟨emsg, hsim, est⟩ := runTc_detTo h hf hc
  exact ⟨c0, c2, xs2, hxs, emsg, hsim, est⟩

theorem tailRun_cons (c0 c2 : E) (rest : List (E × E)) (S : KeccakState) (claim : E) :
    tailRun ((c0, c2) :: rest) S claim =
      let s := (⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve
      let t := tailRun rest s.squeeze.2.state (c0 + s.squeeze.1 * (claim + (1 + s.squeeze.1) * c2))
      (s.squeeze.1 :: t.1, t.2.1, t.2.2) := rfl

/-- **`n` plain closing rounds, backwards.** -/
theorem sumcheck_inv : ∀ (n : ℕ) {claim : E} {S : KeccakState} {F : Fs} {xs : List E}
    {os : List (List Opening)} {R : List (Digest256 × ℕ × ℕ × ℕ)} {a : List E × E} {st1 : TSt},
    F.Sim ⟨S, []⟩ → (∃ sp, F.Carries sp) →
    runTc (sumcheck claim 3 (List.replicate n none)) ⟨F, none, xs, os, R⟩ = some (a, st1) →
    ∃ pairs xs', pairs.length = n ∧ xs = tailWords pairs ++ xs' ∧
      a = ((tailRun pairs S claim).1, (tailRun pairs S claim).2.1) ∧
      st1.sponge.Sim ⟨(tailRun pairs S claim).2.2, []⟩ ∧ st1 = ⟨st1.sponge, none, xs', os, R⟩
  | 0, claim, S, F, xs, os, R, a, st1, hF, _, h => by
    have e := runTc_ret_inv (α := List E × E) h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨[], xs, rfl, rfl, rfl, hF, rfl⟩
  | n + 1, claim, S, F, xs, os, R, a, st1, hF, hc, h => by
    rw [List.replicate_succ] at h
    unfold sumcheck at h
    obtain ⟨msg, st2, h1, h2⟩ := runTc_bind_some h
    obtain ⟨c0, c2, xs2, hxs, rfl, hsim2, est2⟩ := runTc_roundPoly hF hc h1
    rw [est2] at h2
    set s := (⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve with hs
    have h3 := runTc_sampleE_none h2 rfl
    rw [hsim2.squeeze] at h3
    obtain ⟨p, st3, h4, h5⟩ := runTc_bind_some h3
    have hc1 : ∃ sp, (⟨s.squeeze.2.state, []⟩ : Fs).Carries sp := ⟨⟨s.perm, [], none⟩, rfl, rfl, rfl⟩
    have h4' : runTc (sumcheck (polyEval [c0, claim + sumE [c2], c2] s.squeeze.1) 3
        (List.replicate n none)) ⟨⟨s.squeeze.2.state, []⟩, none, xs2, os, R⟩ = some (p, st3) := h4
    rw [← plain_eval] at h4'
    obtain ⟨pairs, xs', hl, hx, ea, hsim, est⟩ := sumcheck_inv n (Fs.Sim.refl _) hc1 h4'
    subst ea
    have e := runTc_ret_inv h5
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨(c0, c2) :: pairs, xs', by simp [hl], by rw [hxs, hx]; rfl, ?_, ?_, est⟩
    · rw [tailRun_cons]
    · exact hsim

/-! ## A level's fold rounds -/

/-- A level's alphas: its fold rounds' challenges on the words `pairs` from the state `S`. -/
abbrev rsAlphas (s : WhirState) (S : KeccakState) (pairs : List (E × E)) : List E :=
  (tailRun pairs S s.claim).1

/-- The Spec's state after a level's fold rounds on the words `pairs` from the state `S`. -/
abbrev rsSt (s : WhirState) (S : KeccakState) (pairs : List (E × E)) : WhirState :=
  { s with claim := (tailRun pairs S s.claim).2.1, alphas := s.alphas ++ (tailRun pairs S s.claim).1 }

/-- The sponge after a level's fold rounds on the words `pairs` from the state `S`. -/
abbrev rsF (s : WhirState) (S : KeccakState) (pairs : List (E × E)) : Fs :=
  ⟨(tailRun pairs S s.claim).2.2, []⟩

/-- **A level's fold rounds, backwards.** -/
theorem levelFolds_inv (n : ℕ) {s : WhirState} {S : KeccakState} {F : Fs} {xs : List E}
    {os : List (List Opening)} {R : List (Digest256 × ℕ × ℕ × ℕ)} {a : WhirState × List E}
    {st1 : TSt} (hF : F.Sim ⟨S, []⟩) (hc : ∃ sp, F.Carries sp)
    (h : runTc (levelFolds n s) ⟨F, none, xs, os, R⟩ = some (a, st1)) :
    ∃ pairs xs', pairs.length = n ∧ xs = tailWords pairs ++ xs' ∧
      a = (rsSt s S pairs, rsAlphas s S pairs) ∧ st1.sponge.Sim (rsF s S pairs) ∧
      st1 = ⟨st1.sponge, none, xs', os, R⟩ := by
  rw [levelFolds_eq, VerifierProgram.bind_eq] at h
  obtain ⟨p, st2, h1, h2⟩ := runTc_bind_some h
  obtain ⟨pairs, xs', hl, hx, rfl, hsim, est⟩ := sumcheck_inv n hF hc h1
  have e := runTc_ret_inv h2
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨pairs, xs', hl, hx, rfl, hsim, est⟩

theorem tailRun_length : ∀ (pairs : List (E × E)) (S : KeccakState) (claim : E),
    (tailRun pairs S claim).1.length = pairs.length
  | [], _, _ => rfl
  | (_, _) :: rest, _, _ => congrArg (· + 1) (tailRun_length rest _ _)

theorem rsSt_alphas_length (s : WhirState) (S : KeccakState) (pairs : List (E × E)) :
    (rsSt s S pairs).alphas.length = s.alphas.length + pairs.length := by
  simp only [List.length_append, tailRun_length]

end
end LeanVM.Guest.B1.Whir
