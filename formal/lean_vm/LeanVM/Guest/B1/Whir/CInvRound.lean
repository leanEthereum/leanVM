/-
  LeanVM.Guest.B1.Whir.CInvRound

  A fold round and a level's fold rounds, read backwards from an accepting run.
-/

module

public import LeanVM.Guest.B1.Whir.CInv
public import LeanVM.Guest.B1.Whir.CRounds
import LeanVM.Guest.B1.Whir.Run
import Mathlib.Tactic.Ring

/-!
# Fold rounds, backwards

* `runTc_readE`, `runTc_sampleE_none`, `runTc_sampleE_some`, `runTc_grindPoW`: the Spec's reads,
  samples and grinds in a sequence, backwards.
* `runT_of_runsTo`: a forward run reading no opening is the carried run on any rest.
* `foldRound_inv`: an accepting run of `foldRound` from a carried state read its five words
  `u0, w, c0, c1, n2`, the grind passing (`RoundGrinds`); it returns `opening_round_run`'s.
* `foldRounds_inv`: `n` of them (`roundsSpec`, `RoundsOk`), the carried state `roundsCap`.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Tables (TSt runT TCar fsOfT eq_fsOfT runT_of_runId runId_of_runT tcar_none)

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

theorem runTc_sampleE_some {f : E → VerifierProgram α} {st : TSt} {r : α × TSt} {c : E}
    (h : runTc (VerifierProgram.sampleChallenge.bind f) st = some r) (hg : st.ground = some c) :
    runTc (f c) ⟨st.sponge, none, st.stream, st.openings, st.roots⟩ = some r :=
  runTc_sample_some (k := f) h hg

theorem runTc_grindPoW {b : ℕ} (hb : b ≠ 0) {f : Unit → VerifierProgram α} {st : TSt}
    {r : α × TSt} (h : runTc ((VerifierProgram.grindProofOfWork b).bind f) st = some r) :
    ∃ n xs, st.stream = n :: xs ∧ st.ground = none ∧
      powOk b (Keccak.lane (st.sponge.nonceState n) 2) = true ∧
      runTc (f ()) ⟨⟨st.sponge.nonceState n, []⟩, some (challengeOf (st.sponge.nonceState n)),
        xs, st.openings, st.roots⟩ = some r := by
  unfold VerifierProgram.grindProofOfWork at h
  simp only [hb, ↓reduceIte] at h
  exact runTc_grind (k := f ()) h

/-- **A forward run reading no opening is the carried run** on any rest. -/
theorem runT_of_runsTo {p : VerifierProgram α} {F F' : Fs} {xs : List E} {a : α}
    (h : RunsTo p F xs a F') (hc : ∃ sp, F.Carries sp) (rest : List E)
    (os : List (List Opening)) (R : List (Digest256 × ℕ × ℕ × ℕ)) :
    runT p ⟨F, none, xs ++ rest, os, R⟩ = some (a, ⟨F', none, rest, os, R⟩) := by
  have := runT_of_runsWith (RunsTo.withRoots h R) hc rest os
  simpa using this

/-- An accepting `runTc` from a carried sponge returns what a forward run reading no opening
does. -/
theorem runTc_detTo {p : VerifierProgram α} {F F' : Fs} {xs rest : List E} {a b : α}
    {os : List (List Opening)} {R : List (Digest256 × ℕ × ℕ × ℕ)} {st1 : TSt}
    (h : runTc p ⟨F, none, xs ++ rest, os, R⟩ = some (b, st1)) (hf : RunsTo p F xs a F')
    (hc : ∃ sp, F.Carries sp) : b = a ∧ st1 = ⟨F', none, rest, os, R⟩ := by
  have e1 := runTc_runT p _ _ h
  rw [runT_of_runsTo hf hc rest os R] at e1
  simp only [Option.some.injEq, Prod.mk.injEq] at e1
  exact ⟨e1.1.symm, e1.2.symm⟩

/-! ## One fold round -/

/-- The sponge `opening_round_run` leaves. -/
def roundSponge (S : KeccakState) (w : List E) : Fs :=
  (rdG2 S [w.getD 0 0, w.getD 1 0, w.getD 2 0, w.getD 3 0] (w.getD 4 0)).2.squeeze.2

/-- What `opening_round_run` returns. -/
def roundSpec (s : WhirState) (S : KeccakState) (w : List E) : WhirState × FoldRound :=
  let m := [w.getD 0 0, w.getD 1 0, w.getD 2 0, w.getD 3 0]
  let n2 := w.getD 4 0
  ({ s with
      claim := roundClaim s.claim (rdG2 S m n2).1 (rdG2 S m n2).2.squeeze.1
        (w.getD 0 0) (w.getD 1 0) (w.getD 2 0) (w.getD 3 0),
      alphas := s.alphas ++ [(rdG2 S m n2).1] },
    ⟨(rdG2 S m n2).1, (rdG2 S m n2).2.squeeze.1⟩)

theorem foldGrind_ne : _root_.LeanVM.Parameters.Whir.foldGrindingBits ≠ 0 := by decide

/-- **A fold round, backwards.** -/
theorem foldRound_inv {s : WhirState} {S : KeccakState} {xs : List E} {os : List (List Opening)}
    {R : List (Digest256 × ℕ × ℕ × ℕ)} {a : WhirState × FoldRound} {st1 : TSt}
    (hc : ∃ sp, (⟨S, []⟩ : Fs).Carries sp)
    (h : runTc (foldRound s) ⟨⟨S, []⟩, none, xs, os, R⟩ = some (a, st1)) :
    ∃ w xs', w.length = 5 ∧ xs = w ++ xs' ∧ RoundGrinds S w ∧
      a = roundSpec s S w ∧ st1 = ⟨roundSponge S w, none, xs', os, R⟩ := by
  have hb := foldGrind_ne
  have h0 := h
  unfold foldRound at h
  obtain ⟨u0, xs2, hs2, -, h⟩ := runTc_readE h
  obtain ⟨w, xs3, hs3, -, h⟩ := runTc_readE h
  obtain ⟨c0, xs4, hs4, -, h⟩ := runTc_readE h
  obtain ⟨c1, xs5, hs5, -, h⟩ := runTc_readE h
  obtain ⟨n2, xs7, hs7, -, hp2, -⟩ := runTc_grindPoW hb h
  simp only at hs2 hs3 hs4 hs5 hs7 hp2
  subst hs7 hs5 hs4 hs3
  have hxs : xs = [u0, w, c0, c1, n2] ++ xs7 := by rw [hs2]; rfl
  have es : rdS2 S [u0, w, c0, c1] =
      ((((⟨S, []⟩ : Fs).absorb u0 dsObserve).absorb w dsObserve).absorb c0 dsObserve).absorb c1
        dsObserve := rfl
  have g2 : (rdS2 S [u0, w, c0, c1]).GrindOk
      _root_.LeanVM.Parameters.Whir.foldGrindingBits n2 := Or.inr (by rw [es]; exact hp2)
  have hf := opening_round_run s S u0 w c0 c1 n2 g2
  rw [hxs] at h0
  obtain ⟨ea, est⟩ := runTc_detTo h0 hf hc
  exact ⟨[u0, w, c0, c1, n2], xs7, rfl, hxs, g2, ea, est⟩


/-! ## A level's fold rounds -/

/-- What `foldRounds n` returns on the words `xs`, from the state `S`. -/
def roundsSpec : ℕ → WhirState → KeccakState → List E → WhirState × List FoldRound
  | 0, s, _, _ => (s, [])
  | n + 1, s, S, xs =>
    let t := roundsSpec n (roundSpec s S (xs.take 5)).1 (roundSponge S (xs.take 5)).state (xs.drop 5)
    (t.1, (roundSpec s S (xs.take 5)).2 :: t.2)

/-- The state after `n` rounds. -/
def roundsCap : ℕ → KeccakState → List E → KeccakState
  | 0, S, _ => S
  | n + 1, S, xs => roundsCap n (roundSponge S (xs.take 5)).state (xs.drop 5)

/-- Every round's grind passes. -/
def RoundsOk : ℕ → KeccakState → List E → Prop
  | 0, _, _ => True
  | n + 1, S, xs => RoundGrinds S (xs.take 5) ∧
      RoundsOk n (roundSponge S (xs.take 5)).state (xs.drop 5)

/-- The guest's rounds' state is the Spec's. -/
theorem roundState_eq (S : KeccakState) (w : List E) : roundState S w = (roundSponge S w).state := rfl

theorem roundsTr_cap : ∀ (n : ℕ) (S : KeccakState) (cl : E) (xs : List E),
    (roundsTr n S cl xs).1 = roundsCap n S xs
  | 0, _, _, _ => rfl
  | n + 1, _, _, _ => roundsTr_cap n _ _ _

/-- **A level's fold rounds, backwards.** -/
theorem foldRounds_inv : ∀ (n : ℕ) {s : WhirState} {S : KeccakState} {xs : List E}
    {os : List (List Opening)} {R : List (Digest256 × ℕ × ℕ × ℕ)} {a : WhirState × List FoldRound}
    {st1 : TSt},
    (∃ sp, (⟨S, []⟩ : Fs).Carries sp) →
    runTc (foldRounds n s) ⟨⟨S, []⟩, none, xs, os, R⟩ = some (a, st1) →
    ∃ ws xs', ws.length = 5 * n ∧ xs = ws ++ xs' ∧ RoundsOk n S ws ∧ a = roundsSpec n s S ws ∧
      st1 = ⟨⟨roundsCap n S ws, []⟩, none, xs', os, R⟩
  | 0, s, S, xs, os, R, a, st1, _, h => by
    have e := runTc_ret_inv (α := WhirState × List FoldRound) h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨[], xs, rfl, rfl, trivial, rfl, rfl⟩
  | n + 1, s, S, xs, os, R, a, st1, hc, h => by
    obtain ⟨a1, st2, h1, h2⟩ := runTc_bind_some (p := foldRound s) h
    obtain ⟨w, xs1, hwl, hxs, hg, ea, est⟩ := foldRound_inv hc h1
    subst ea est
    obtain ⟨a2, st3, h3, h4⟩ := runTc_bind_some (p := foldRounds n (roundSpec s S w).1) h2
    have hc1 : ∃ sp, (⟨(roundSponge S w).state, []⟩ : Fs).Carries sp := by
      obtain ⟨sp, hsp⟩ := runTc_carries h1 (by obtain ⟨sp, h⟩ := hc; exact ⟨sp, h⟩)
      exact ⟨sp, hsp⟩
    have h3' : runTc (foldRounds n (roundSpec s S w).1)
        ⟨⟨(roundSponge S w).state, []⟩, none, xs1, os, R⟩ = some (a2, st3) := h3
    obtain ⟨ws, xs', hl, hx, hok, ea2, est3⟩ := foldRounds_inv n hc1 h3'
    subst ea2 est3
    have e := runTc_ret_inv h4
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have htw : (w ++ ws).take 5 = w := by simp [hwl]
    have hdw : (w ++ ws).drop 5 = ws := by simp [hwl]
    refine ⟨w ++ ws, xs', by simp [hwl, hl]; ring, by rw [hxs, hx, List.append_assoc], ?_, ?_, ?_⟩
    · simp only [RoundsOk, htw, hdw]
      exact ⟨hg, hok⟩
    · simp only [roundsSpec, htw, hdw]; rfl
    · simp only [roundsCap, htw, hdw]

/-- The rounds only append their `α`s. -/
theorem roundsSpec_alphas : ∀ (n : ℕ) (s : WhirState) (S : KeccakState) (xs : List E),
    ∃ gs : List E, (roundsSpec n s S xs).1.alphas = s.alphas ++ gs ∧ gs.length = n
  | 0, s, _, _ => ⟨[], by simp [roundsSpec], rfl⟩
  | n + 1, s, S, xs => by
    obtain ⟨gs, h1, h2⟩ := roundsSpec_alphas n (roundSpec s S (xs.take 5)).1
      (roundSponge S (xs.take 5)).state (xs.drop 5)
    refine ⟨(roundChs S (xs.take 5)).1 :: gs, ?_, by simp [h2]⟩
    show (roundsSpec n _ _ _).1.alphas = _
    rw [h1, show (roundSpec s S (List.take 5 xs)).1.alphas = s.alphas ++ [(roundChs S (List.take 5 xs)).1]
      from rfl, List.append_assoc]
    rfl

theorem roundsSpec_alphas_length (n : ℕ) (s : WhirState) (S : KeccakState) (xs : List E) :
    (roundsSpec n s S xs).1.alphas.length = s.alphas.length + n := by
  obtain ⟨gs, h1, h2⟩ := roundsSpec_alphas n s S xs
  rw [h1, List.length_append, h2]

end
end LeanVM.Guest.B1.Whir
