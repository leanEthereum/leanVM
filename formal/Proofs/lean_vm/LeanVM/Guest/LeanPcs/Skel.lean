/-
  LeanVM.Guest.LeanPcs.Skel

  The skeleton of a leanPCS opening proof: the transcript operations its verifier performs, as data.
-/

module

public import LeanVM.Guest.LeanPcs.Split
public import LeanVM.Protocol.LeanPcs.Ladder
public import LeanVM.Protocol.EndToEnd.Sound.SkelDecode

/-!
# The skeleton of a leanPCS opening proof

The sibling of the skeleton of leanVM's opening (`LeanVM.Protocol.EndToEnd.Sound.SkelDecode`, `Op`,
`Skel`, `Fits`) for leanPCS's levels. Whatever the values, the verifier of an opening proof performs
the same transcript operations, fixed by the levels: a level's fold rounds read two coefficients,
grind and sample (`skFoldRounds`); a level before the last commits the next level's tree, samples
the out-of-domain point, reads its value, grinds, samples the positions and `λ`, and opens
(`skMidTail`, leanVM's); the final level reads the final polynomial, grinds, samples the
positions, opens, and runs the tail sumcheck (`skFinal`).

* `skLevels`, `skOpenOf`: the skeleton of the levels, and of the opening proof after `ε`;
* `skel_foldRounds`, `skel_whirLevelsOpen`: the fold rounds and the levels perform them;
* **`skel_whirOpen`**, **`skel_verifyWhir`**: the opening proof up to its terminal, and the whole
  verifier, perform `skOpenOf levels n`;
* `skOpen n`: the skeleton of an opening proof of `2^n` words, the levels
  `levelsOf n`.

A walk of the skeleton writes a proof's bytes from what a run read, without the verifier's
challenges (`LeanVM.Guest.LeanPcs.SkelBytes`).
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Guest.B1.Whir (WhirEnd)

/-! ## The fold rounds -/

/-- A proof of work before a program prepends its operation to the program's skeleton. -/
private theorem skelP_grind {α : Type} {bits : ℕ} {k : VerifierProgram α} {sk : List Op}
    {Q : α → Prop} (hk : SkelP k sk Q) : SkelP (.grind bits k) (.grind bits :: sk) Q :=
  ⟨fun _ ↦ SkelAt.grind (hk.1 []), fun b hb ↦ by cases hb with | grind _ h => exact hk.2 b h⟩

/-- The skeleton of a proof of work of `bits` bits. -/
theorem skel_grindProofOfWork (bits : ℕ) :
    SkelP (VerifierProgram.grindProofOfWork bits) (skGrind bits) fun _ ↦ True := by
  unfold VerifierProgram.grindProofOfWork skGrind
  split
  · exact SkelP.ret trivial
  · exact skelP_grind (SkelP.ret trivial)

/-- The skeleton of one fold round: the round's two coefficients, the grind, the challenge. -/
def skFoldRound (bits : ℕ) : List Op := skRound 3 false ++ skGrind bits ++ [Op.sample]

/-- The skeleton of a level's fold rounds, a grind of `bits` bits before each challenge. -/
def skFoldRounds (bits rounds : ℕ) : List Op := (List.replicate rounds (skFoldRound bits)).flatten

theorem skel_foldRounds (bits : ℕ) : ∀ (rounds : ℕ) (claim : E),
    SkelP (foldRounds bits rounds claim) (skFoldRounds bits rounds) fun r ↦ r.1.length = rounds
  | 0, _ => SkelP.ret rfl
  | rounds + 1, claim => by
    unfold foldRounds
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    refine ((skel_sumcheckRoundPoly 3 claim none).bind fun message _ ↦
      (skel_grindProofOfWork bits).bind fun _ _ ↦ skel_sampleChallenge.bind fun challenge _ ↦
      (skel_foldRounds bits rounds _).bind fun r hr ↦
        SkelP.ret (Q := fun r' : List E × E ↦ r'.1.length = rounds + 1) (by simp [hr])).mono ?_
      fun _ h ↦ h
    simp [skFoldRounds, skFoldRound, List.replicate_succ, List.append_assoc]

/-! ## The levels -/

/-- The skeleton of the final level `index`, after its folds, `A` the folds made: the final
polynomial, the grind, the positions, the opening of commitment `index`, the tail sumcheck. -/
def skFinal (logN index A : ℕ) (level : Whir.Level) : List Op :=
  List.replicate (2 ^ (logN - A)) Op.read ++ skGrind Whir.queryGrindingBits ++
    List.replicate
        (sqSamples (logN - A + level.logInvRate) level.queries level.queries) Op.sample ++
    [Op.query index (logN - A + level.logInvRate) level.queries] ++ skFolds (logN - A)

/-- The skeleton of the levels from level `index`, `A` the folds made before them. -/
def skLevels (logN : ℕ) : ℕ → ℕ → List Level → List Op
  | _, _, [] => []
  | index, A, [level] => skFoldRounds level.foldGrindingBits level.whir.fold ++
      skFinal logN index (A + level.whir.fold) level.whir
  | index, A, level :: next :: rest => skFoldRounds level.foldGrindingBits level.whir.fold ++
      skMidTail logN index (A + level.whir.fold) level.whir next.whir ++
      skLevels logN (index + 1) (A + level.whir.fold) (next :: rest)

/-- The positions' loop from the empty context, then the opening of commitment `i` at the
positions. -/
theorem SkelAt.queriesOpen {β : Type} (i depth count : ℕ)
    {f : List ℕ → List (List K) → VerifierProgram β} {sk : List Op}
    (hf : ∀ qs rows, SkelAt [] (f qs rows) sk) :
    SkelAt [] ((sampleQueries depth count).bind fun qs ↦
        (VerifierProgram.queryOpenings i qs).bind fun rows ↦ f qs rows)
      (List.replicate (sqSamples depth count count) .sample ++ (.query i depth count :: sk)) :=
  SkelAt.sampleQueriesAux_bind depth count count [] _ fun drawn _ ↦
    SkelAt.query (by rw [List.append_nil, List.reverse_reverse]) fun rows ↦ hf _ rows

/-- **The levels' skeleton**, fixed by the levels and the folds made before them. -/
theorem skel_whirLevelsOpen (logN laneFolds : ℕ) : ∀ (index : ℕ) (levels : List Level)
    (s : WhirState),
    Skel (whirLevelsOpen logN laneFolds index levels s) (skLevels logN index s.alphas.length levels)
  | _, [], _ => Skel.fail _
  | index, [⟨level, bits⟩], s => by
    rw [whirLevelsOpen]
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    refine (Skel.bind (skel_foldRounds bits level.fold s.claim).1
      (sk₂ := skFinal logN index (s.alphas.length + level.fold) level) fun r hr ↦ ?_).mono rfl
    have hlen : r.1.length = level.fold := (skel_foldRounds bits level.fold s.claim).2 r hr
    obtain ⟨alphas, claim⟩ := r
    dsimp only at hlen ⊢
    have hA : (s.alphas ++ alphas).length = s.alphas.length + level.fold := by
      rw [List.length_append, hlen]
    refine (Skel.bind (skel_readScalars _).1 fun folded _ cs ↦
      SkelAt.grindProofOfWork_bind (by decide)
        (SkelAt.queriesOpen _ _ _ fun qs rows ↦
          (Skel.bind (skel_require _).1 fun _ _ ↦
            Skel.bind (skel_sumcheck3 _ _).1 fun r' _ ↦ Skel.ret _) [])).mono ?_
    simp [skFinal, hA, List.append_assoc]
  | index, ⟨level, bits⟩ :: ⟨next, nextBits⟩ :: rest, s => by
    rw [whirLevelsOpen]
    simp only [VerifierProgram.bind_eq]
    refine (Skel.bind (skel_foldRounds bits level.fold s.claim).1
      (sk₂ := skMidTail logN index (s.alphas.length + level.fold) level next ++
        skLevels logN (index + 1) (s.alphas.length + level.fold) (⟨next, nextBits⟩ :: rest))
      fun r hr ↦ ?_).mono (by simp [skLevels, List.append_assoc])
    have hlen : r.1.length = level.fold := (skel_foldRounds bits level.fold s.claim).2 r hr
    obtain ⟨alphas, claim⟩ := r
    dsimp only at hlen ⊢
    have hA : (s.alphas ++ alphas).length = s.alphas.length + level.fold := by
      rw [List.length_append, hlen]
    refine (Skel.bind (skel_readCommitment _ _ _).1 fun _ _ ↦
      Skel.bind (skel_sampleChallenges _).1 fun oodPoint _ ↦
      Skel.bind skel_readScalar.1 fun oodValue _ cs ↦
      SkelAt.grindProofOfWork_bind (by decide)
        (SkelAt.queries _ _ _
          (sk := skLevels logN (index + 1) (s.alphas.length + level.fold)
            (⟨next, nextBits⟩ :: rest))
          fun qs lam rows ↦ (skel_whirLevelsOpen logN laneFolds (index + 1)
            (⟨next, nextBits⟩ :: rest) _ []).mono (by
              rw [show ∀ (t : WhirState) (mu : ℕ) (p : List E) (v : E) (q : List ℕ)
                (w : List E) (b : E), (glueLevel t lam mu p v q w b).alphas = t.alphas from
                fun _ _ _ _ _ _ _ ↦ rfl, hA]))).mono ?_
    simp [skMidTail, levelHeight, hA, List.append_assoc]

/-! ## The opening proof -/

/-- The skeleton of an opening proof on `levels` of `2^n` words: the batching challenge `ε`, then
the levels. -/
def skOpenOf (levels : List Level) (n : ℕ) : List Op := Op.sample :: skLevels n 0 0 levels

/-- **The skeleton of the opening proof up to its terminal.** -/
theorem skel_whirOpen (levels : List Level) (n : ℕ) (value oodValue : E) :
    Skel (whirOpen levels n value oodValue) (skOpenOf levels n) := by
  unfold whirOpen
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  refine (Skel.bind skel_sampleChallenge.1 (sk₂ := skLevels n 0 0 levels ++ []) fun epsilon _ ↦
    Skel.bind (skel_whirLevelsOpen n ((levels.head?.map (·.whir.fold)).getD 0) 0 levels
      ⟨value + epsilon * oodValue, [], []⟩) fun _ _ ↦ Skel.ret _).mono ?_
  simp [skOpenOf]

/-- **The skeleton of the verifier's program of an opening proof**: the terminal's check performs no
transcript operation. -/
theorem skel_verifyWhir (levels : List Level) (n : ℕ) (point : List E) (value : E)
    (oodPoint : List E) (oodValue : E) :
    Skel (verifyWhir levels n point value oodPoint oodValue) (skOpenOf levels n) := by
  rw [verifyWhir_split]
  exact (Skel.bind (skel_whirOpen levels n value oodValue) (sk₂ := []) fun _ _ ↦
    (skel_require _).1).mono (by simp)

/-- **The skeleton of an opening proof of `2^n` words.** -/
def skOpen (n : ℕ) : List Op := skOpenOf (levelsOf n) n

end LeanPcs

end
