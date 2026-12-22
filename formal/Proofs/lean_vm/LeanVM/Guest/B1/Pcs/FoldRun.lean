/-
  LeanVM.Guest.B1.Pcs.FoldRun

  leanPCS's fold rounds on the sponge a guest carries: a pure run, and the verifier's programs it
  is.
-/

module

public import LeanVM.Guest.B1.Pcs.Run
public import LeanVM.Guest.B1.Fs.PlainRoundP
import LeanVM.Guest.B1.Sumcheck.Run

/-!
# The fold rounds, run

A level of leanPCS's opening folds by rounds of a plain degree-two sumcheck, each challenge drawn
after a grind of the level's bits (`LeanPcs.foldRounds`); a level whose bits are zero has no nonce.
On the sponge the guest carries, a round reads `c0`, `c2` and, when the level grinds, a nonce:

* `roundWords bits r`, `foldWords bits rounds`: a round's words and the rounds', in the stream's
  order;
* `foldStep bits S r`: one round from the state `S`, its challenge and the state left, `none` when
  its proof of work fails;
* `foldRun bits rounds S claim`: the rounds in order, the claim `c0 + r (claim + (1 + r) c2)` a
  round: the challenges, the final claim, the state left;
* **`foldRounds_runsTo`**: a `foldRun` that returns is a run of `LeanPcs.foldRounds`;
  `foldRounds_zero`, **`closing_runsTo`**: at zero bits `foldRounds` is `sumcheck _ 3` over plain
  rounds, the closing sumcheck of the final level, so the run is one of it too.
-/

@[expose] public section

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (VerifierProgram dsObserve powOk challengeOf)
open LeanVM.Guest.Core (Reader)

/-- A fold round's words: `c0`, `c2`, then its nonce when the level grinds. -/
def roundWords (bits : ℕ) (r : E × E × E) : List E :=
  if bits = 0 then [r.1, r.2.1] else [r.1, r.2.1, r.2.2]

/-- The words a fold round reads: two, and its nonce when the level grinds. -/
def roundLen (bits : ℕ) : ℕ := if bits = 0 then 2 else 3

theorem length_roundWords (bits : ℕ) (r : E × E × E) :
    (roundWords bits r).length = roundLen bits := by
  unfold roundWords roundLen
  split <;> rfl

/-- The words of the fold rounds, in the stream's order. -/
def foldWords (bits : ℕ) (rounds : List (E × E × E)) : List E := rounds.flatMap (roundWords bits)

/-- **One fold round** from the state `S`, on `r = (c0, c2, nonce)`: `c0` and `c2` absorbed, then a
squeeze at zero bits, else the nonce's permutation, whose proof of work must pass. The round's
challenge and the state left. -/
def foldStep (bits : ℕ) (S : KeccakState) (r : E × E × E) : Option (E × KeccakState) :=
  if bits = 0 then
    some (((⟨S, []⟩ : Fs).absorbAll [r.1, r.2.1] dsObserve).squeeze.1,
      ((⟨S, []⟩ : Fs).absorbAll [r.1, r.2.1] dsObserve).squeeze.2.state)
  else if powOk bits (Keccak.lane
      (((⟨S, []⟩ : Fs).absorbAll [r.1, r.2.1] dsObserve).nonceState r.2.2) 3) = true then
    some (challengeOf (((⟨S, []⟩ : Fs).absorbAll [r.1, r.2.1] dsObserve).nonceState r.2.2),
      ((⟨S, []⟩ : Fs).absorbAll [r.1, r.2.1] dsObserve).nonceState r.2.2)
  else none

/-- **The fold rounds** from the state `S` and the claim: the challenges, the final claim and the
state left, `none` when a round's proof of work fails. -/
def foldRun (bits : ℕ) : List (E × E × E) → KeccakState → E → Option (List E × E × KeccakState)
  | [], S, claim => some ([], claim, S)
  | r :: rest, S, claim =>
    (foldStep bits S r).bind fun q ↦
      (foldRun bits rest q.2 (r.1 + q.1 * (claim + (1 + q.1) * r.2.1))).map fun t ↦
        (q.1 :: t.1, t.2)

theorem foldWords_nil (bits : ℕ) : foldWords bits [] = [] := rfl

theorem foldWords_cons (bits : ℕ) (r : E × E × E) (rest : List (E × E × E)) :
    foldWords bits (r :: rest) = roundWords bits r ++ foldWords bits rest := rfl

theorem length_foldWords (bits : ℕ) :
    ∀ rounds : List (E × E × E), (foldWords bits rounds).length = roundLen bits * rounds.length
  | [] => rfl
  | r :: rest => by
    rw [foldWords_cons, List.length_append, length_foldWords bits rest, List.length_cons,
      length_roundWords, Nat.mul_succ, Nat.add_comm]

/-- A run of a round and the rounds after it, taken apart. -/
theorem foldRun_cons_eq_some {bits : ℕ} {r : E × E × E} {rest : List (E × E × E)}
    {S : KeccakState} {claim : E} {out : List E × E × KeccakState}
    (h : foldRun bits (r :: rest) S claim = some out) :
    ∃ c S' t, foldStep bits S r = some (c, S') ∧
      foldRun bits rest S' (r.1 + c * (claim + (1 + c) * r.2.1)) = some t ∧
      out = (c :: t.1, t.2) := by
  rw [foldRun] at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨q.1, q.2, t, hq, ht, rfl⟩

/-- A round and the rounds after it, put together. -/
theorem foldRun_cons {bits : ℕ} {r : E × E × E} {rest : List (E × E × E)} {S S' : KeccakState}
    {claim c : E} {t : List E × E × KeccakState} (hs : foldStep bits S r = some (c, S'))
    (ht : foldRun bits rest S' (r.1 + c * (claim + (1 + c) * r.2.1)) = some t) :
    foldRun bits (r :: rest) S claim = some (c :: t.1, t.2) := by
  rw [foldRun, hs, Option.bind_some, ht, Option.map_some]

/-- A round at zero bits squeezes its challenge. -/
theorem foldStep_zero (S : KeccakState) (r : E × E × E) :
    foldStep 0 S r = some (((⟨S, []⟩ : Fs).absorbAll [r.1, r.2.1] dsObserve).squeeze.1,
      ((⟨S, []⟩ : Fs).absorbAll [r.1, r.2.1] dsObserve).squeeze.2.state) := rfl

/-- A round that grinds takes its nonce's permutation, once the proof of work passes. -/
theorem foldStep_grind {bits : ℕ} (hb : bits ≠ 0) (S : KeccakState) {r : E × E × E}
    (hok : ((⟨S, []⟩ : Fs).absorbAll [r.1, r.2.1] dsObserve).GrindOk bits r.2.2) :
    foldStep bits S r =
      some (challengeOf (((⟨S, []⟩ : Fs).absorbAll [r.1, r.2.1] dsObserve).nonceState r.2.2),
        ((⟨S, []⟩ : Fs).absorbAll [r.1, r.2.1] dsObserve).nonceState r.2.2) := by
  rw [foldStep, ite_eq_right hb, ite_eq_left (show _ = true from hok)]

/-- A run returns one challenge a round. -/
theorem length_foldRun {bits : ℕ} :
    ∀ {rounds : List (E × E × E)} {S : KeccakState} {claim : E}
      {out : List E × E × KeccakState},
      foldRun bits rounds S claim = some out → out.1.length = rounds.length
  | [], _, _, _, h => by
    obtain rfl := Option.some.inj h
    rfl
  | r :: rest, _, _, _, h => by
    obtain ⟨c, S', t, -, ht, rfl⟩ := foldRun_cons_eq_some h
    simp [length_foldRun ht]

/-! ## `plain_round` on an honest memory -/

variable {rd : Reader}

/-- `plain_round`'s meaning on an honest memory: the two words at the cursor, the capacity of `S`
at `fs0` and a run of the state after the squeeze at `p`. -/
theorem meaningPlainRound_of {fs0 cur claim p c0 c2 : E} {S : KeccakState}
    (hcur : ReadsAt rd cur [c0, c2]) (hfs : PtrAt rd fs0 S)
    (hp : StateAt rd p ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.2.state) :
    MeaningPlainRound rd [fs0, cur, claim]
      [p, cur * gen ^ 2,
        c0 + ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.1 *
          (claim + (1 + ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.1) * c2),
        ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.1] := by
  have e := ((sim_ofWords S).absorbAll [c0, c2] dsObserve).squeeze
  refine ⟨c0, c2, hcur, capOf S, hfs.capAt, ?_⟩
  dsimp only
  rw [e]
  exact ⟨p, hp, rfl⟩

/-! ## The verifier's programs -/

/-- A fold round's part of the program before the rounds after it: its polynomial, its grind, its
challenge. -/
def roundProgram (bits : ℕ) (claim : E) : VerifierProgram (List E × E) := do
  let message ← sumcheckRoundPoly 3 claim none
  VerifierProgram.grindProofOfWork bits
  let challenge ← VerifierProgram.sampleChallenge
  return (message, challenge)

theorem foldRounds_succ (bits rounds : ℕ) (claim : E) :
    LeanPcs.foldRounds bits (rounds + 1) claim =
      (roundProgram bits claim).bind fun mc ↦
        (LeanPcs.foldRounds bits rounds (polyEval mc.1 mc.2)).bind fun r ↦
          VerifierProgram.ret (mc.2 :: r.1, r.2) := by
  rw [LeanPcs.foldRounds, roundProgram]
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq, VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind]

/-- **One fold round is the verifier's**, in leanVM's typed run: the words read, the message and
the challenge. -/
theorem roundProgram_runsTo {bits : ℕ} {S S' : KeccakState} {r : E × E × E} {c : E}
    (h : foldStep bits S r = some (c, S')) (claim : E) :
    B1.RunsTo (roundProgram bits claim) ⟨S, []⟩ (roundWords bits r)
      ([r.1, claim + sumE [r.2.1], r.2.1], c) ⟨S', []⟩ := by
  have hpoly := runsTo_roundPolyNone ⟨S, []⟩ claim r.1 [r.2.1] 3 rfl
  unfold foldStep at h
  unfold roundWords
  by_cases hb : bits = 0
  · rw [ite_eq_left hb] at h ⊢
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have hg : VerifierProgram.grindProofOfWork bits = pure () := by
      rw [VerifierProgram.grindProofOfWork, ite_eq_left hb]
      rfl
    have hs := (runsTo_sampleE (((⟨S, []⟩ : Fs).absorb r.1 dsObserve).absorbAll [r.2.1]
      dsObserve)).bind (f := fun challenge ↦
        (pure ([r.1, claim + sumE [r.2.1], r.2.1], challenge) : VerifierProgram (List E × E)))
      (runsTo_ret _ _)
    have hgs := (runsTo_ret () _).bind (f := fun _ ↦ do
      let challenge ← VerifierProgram.sampleChallenge
      (pure ([r.1, claim + sumE [r.2.1], r.2.1], challenge) : VerifierProgram (List E × E))) hs
    rw [← hg] at hgs
    exact (hpoly.bind (f := fun message ↦ do
      VerifierProgram.grindProofOfWork bits
      let challenge ← VerifierProgram.sampleChallenge
      (pure (message, challenge) : VerifierProgram (List E × E))) hgs).of_eq rfl (by simp) rfl rfl
  · rw [ite_eq_right hb] at h ⊢
    split at h
    · rename_i hok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have hs := (runsFromG_sample
        ((((⟨S, []⟩ : Fs).absorb r.1 dsObserve).absorbAll [r.2.1] dsObserve).nonceState r.2.2)
        (challengeOf ((((⟨S, []⟩ : Fs).absorb r.1 dsObserve).absorbAll [r.2.1]
          dsObserve).nonceState r.2.2))).bind (f := fun challenge ↦
          (pure ([r.1, claim + sumE [r.2.1], r.2.1], challenge) : VerifierProgram (List E × E)))
        (runsTo_ret _ _)
      have hgs := (runsToG_grind hb _ r.2.2 hok).bind (f := fun _ ↦ do
        let challenge ← VerifierProgram.sampleChallenge
        (pure ([r.1, claim + sumE [r.2.1], r.2.1], challenge) : VerifierProgram (List E × E))) hs
      exact (hpoly.bind (f := fun message ↦ do
        VerifierProgram.grindProofOfWork bits
        let challenge ← VerifierProgram.sampleChallenge
        (pure (message, challenge) : VerifierProgram (List E × E))) hgs).of_eq rfl (by simp) rfl
          rfl
    · cases h

/-- **A run of the fold rounds is the verifier's**, in leanVM's typed run. -/
theorem foldRounds_runsTo_b1 (bits : ℕ) :
    ∀ (rounds : List (E × E × E)) (S : KeccakState) (claim : E)
      {out : List E × E × KeccakState}, foldRun bits rounds S claim = some out →
      B1.RunsTo (LeanPcs.foldRounds bits rounds.length claim) ⟨S, []⟩ (foldWords bits rounds)
        (out.1, out.2.1) ⟨out.2.2, []⟩
  | [], S, claim, _, h => by
    obtain rfl := Option.some.inj h
    exact runsTo_ret _ _
  | r :: rest, S, claim, _, h => by
    obtain ⟨c, S', t, hstep, ht, rfl⟩ := foldRun_cons_eq_some h
    have ih := foldRounds_runsTo_b1 bits rest S' _ ht
    rw [plain_eval] at ih
    rw [List.length_cons, foldRounds_succ, foldWords_cons]
    exact (roundProgram_runsTo hstep claim).bind
      (ih.bind (f := fun p ↦ (pure (c :: p.1, p.2) : VerifierProgram (List E × E)))
        (runsTo_ret _ _)) |>.of_eq rfl (by simp) rfl rfl

/-- **A run of the fold rounds is a run of `LeanPcs.foldRounds`**: from the state `S`, the rounds'
words read, the challenges and the final claim returned, the state `out.2.2` left. -/
theorem foldRounds_runsTo {bits : ℕ} {rounds : List (E × E × E)} {S : KeccakState} {claim : E}
    {out : List E × E × KeccakState} (h : foldRun bits rounds S claim = some out) :
    RunsTo (LeanPcs.foldRounds bits rounds.length claim) ⟨S, []⟩ (foldWords bits rounds)
      (out.1, out.2.1) ⟨out.2.2, []⟩ :=
  RunsTo.of_b1 (spongeOnly_foldRounds bits _ _) (foldRounds_runsTo_b1 bits rounds S claim h)

/-- **At zero bits the fold rounds are plain sumcheck rounds**: the verifier's `foldRounds` is
`sumcheck _ 3` over as many rounds without an equality factor. -/
theorem foldRounds_zero : ∀ (rounds : ℕ) (claim : E),
    LeanPcs.foldRounds 0 rounds claim = sumcheck claim 3 (List.replicate rounds none)
  | 0, _ => rfl
  | rounds + 1, claim => by
    rw [LeanPcs.foldRounds, List.replicate_succ, sumcheck]
    simp only [foldRounds_zero rounds]
    rfl

/-- **A run at zero bits is a run of the closing sumcheck**: `sumcheck _ 3` over as many plain
rounds. -/
theorem closing_runsTo {rounds : List (E × E × E)} {S : KeccakState} {claim : E}
    {out : List E × E × KeccakState} (h : foldRun 0 rounds S claim = some out) :
    RunsTo (sumcheck claim 3 (List.replicate rounds.length none)) ⟨S, []⟩ (foldWords 0 rounds)
      (out.1, out.2.1) ⟨out.2.2, []⟩ := by
  rw [← foldRounds_zero]
  exact foldRounds_runsTo h

end LeanVM.Guest.B1.Pcs

end
