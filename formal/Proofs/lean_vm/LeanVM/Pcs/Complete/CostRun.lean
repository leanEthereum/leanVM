module

public import LeanVM.Pcs.Complete.CostCalls
public import LeanVM.Pcs.Complete.CostProgram
public import LeanVM.Protocol.Compile.Cost

/-!
# The calls of the prover's run

`calls_runFromLog`: the run of the honest prover (`runFromLog`) beside a verifier's program of cost
`n` makes at most `n` times `runUnit fuel` calls of the permutation, if the matrices its script
commits have rows of at most `64` words (`ScriptWordsLE`, which `wordsLE_proveWhir` proves of the
honest script on every valid ladder).
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Prover (Script)
open OracleComp OracleSpec

/-! ## Scripts that commit short rows -/

/-- **The matrices a script commits have rows of at most `B` words.** -/
def ScriptWordsLE {α : Type} (B : ℕ) : Script α → Prop
  | .ret _ => True
  | .send _ k => ScriptWordsLE B k
  | .sample k => ∀ c, ScriptWordsLE B (k c)
  | .grind k => ScriptWordsLE B k
  | .commit W k => (∀ x, (W x).length ≤ B) ∧ ScriptWordsLE B k
  | .query k => ∀ r, ScriptWordsLE B (k r)

/-- The same of an optional script, trivially for none. -/
def OptWordsLE {α : Type} (B : ℕ) : Option (Script α) → Prop
  | none => True
  | some S => ScriptWordsLE B S

namespace ScriptWordsLE

variable {α β : Type} {B : ℕ}

/-- A bind of two scripts within the word bound stays within it. -/
theorem bind {p : Script α} {f : α → Script β} (hp : ScriptWordsLE B p)
    (hf : ∀ a, ScriptWordsLE B (f a)) : ScriptWordsLE B (p.bind f) := by
  induction p with
  | ret a => exact hf a
  | send x k ih => exact ih hp
  | sample k ih => exact fun c ↦ ih c (hp c)
  | grind k ih => exact ih hp
  | commit W k ih => exact ⟨hp.1, ih hp.2⟩
  | query k ih => exact fun r ↦ ih r (hp r)

/-- A returned value sends no word beyond the bound. -/
theorem ret' (a : α) : ScriptWordsLE B (Script.ret a) := trivial

/-- Sending a list of extension elements stays within the word bound. -/
theorem sendList : ∀ l : List E, ScriptWordsLE B (Script.sendList l)
  | [] => trivial
  | _ :: l => sendList l

/-- Sending one extension element stays within the word bound. -/
theorem sendE (x : E) : ScriptWordsLE B (Script.sendE x) := trivial

/-- Sampling one extension element stays within the word bound. -/
theorem sampleE : ScriptWordsLE B Script.sampleE := fun _ ↦ trivial

/-- Sampling `n` extension elements stays within the word bound. -/
theorem sampleN : ∀ n, ScriptWordsLE B (Script.sampleN n)
  | 0 => trivial
  | n + 1 => bind sampleE fun _ ↦ bind (sampleN n) fun _ ↦ trivial

/-- A proof-of-work grind stays within the word bound. -/
theorem grindBits (bits : ℕ) : ScriptWordsLE B (Script.grindBits bits) := by
  unfold Script.grindBits
  split <;> exact trivial

/-- A query stays within the word bound. -/
theorem queryS : ScriptWordsLE B Script.queryS := fun _ ↦ trivial

/-- The script that follows a verifier program stays within the word bound. -/
theorem follow [Inhabited α] : ∀ p : VerifierProgram α, ScriptWordsLE B (Script.follow p)
  | .ret _ => trivial
  | .sample k => fun c ↦ follow (k c)
  | .grind _ k => follow k
  | .fail => trivial
  | .read _ => trivial
  | .commit .. => trivial
  | .query .. => trivial

/-- A sumcheck stays within the word bound. -/
theorem sumcheckBy {σ : Type} (round : σ → List E) (fold : σ → E → σ) :
    ∀ (modes : List (Option E)) (st : σ),
      ScriptWordsLE B (LeanVM.Prover.sumcheckBy round fold modes st)
  | [], _ => trivial
  | _ :: modes, _ =>
    bind (sendList _) fun _ ↦ bind sampleE fun _ ↦
      bind (sumcheckBy round fold modes _) fun _ ↦ trivial

/-- The fold rounds stay within the word bound. -/
theorem foldRoundsA (k : ℕ) (w p : Array E) :
    ScriptWordsLE B (LeanVM.Prover.foldRoundsA k w p) :=
  bind (sumcheckBy _ _ _ _) fun _ ↦ trivial

end ScriptWordsLE

/-! ## The honest script -/

/-- **The fold rounds with their grinds commit nothing.** -/
theorem wordsLE_groundFoldRounds {B : ℕ} (bits : ℕ) :
    ∀ (k : ℕ) (w p : Array E), ScriptWordsLE B (Prover.groundFoldRounds bits k w p)
  | 0, _, _ => by unfold Prover.groundFoldRounds; trivial
  | k + 1, w, p => by
    unfold Prover.groundFoldRounds
    refine ScriptWordsLE.bind (ScriptWordsLE.sendList _) fun _ ↦ ScriptWordsLE.bind
      (ScriptWordsLE.grindBits _) fun _ ↦ ScriptWordsLE.bind ScriptWordsLE.sampleE fun _ ↦ ?_
    exact wordsLE_groundFoldRounds bits k _ _

/-- Three entries per index give three times the length. -/
theorem length_flatMap_three {γ : Type} (f g h : ℕ → γ) :
    ∀ l : List ℕ, (l.flatMap fun j ↦ [f j, g j, h j]).length = 3 * l.length
  | [] => rfl
  | j :: l => by
    rw [List.flatMap_cons, List.length_append, length_flatMap_three f g h l, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    omega

/-- **The honest levels commit rows of at most `64` words**, on levels whose committed rows are
(`pcsHeightsLE`). -/
theorem wordsLE_levelsA (height : ℕ) :
    ∀ (levels : List Level) (mu : ℕ) (w p : Array E), pcsHeightsLE height mu levels = true →
      ScriptWordsLE 64 (Prover.levelsA mu levels w p)
  | [], _, _, _, _ => by unfold Prover.levelsA; trivial
  | ⟨level, bits⟩ :: rest, mu, w, p, h => by
    unfold Prover.levelsA
    refine ScriptWordsLE.bind (wordsLE_groundFoldRounds _ _ _ _) fun r ↦ ?_
    obtain ⟨w, p⟩ := r
    cases rest with
    | nil =>
      refine ScriptWordsLE.bind (ScriptWordsLE.sendList _) fun _ ↦ ScriptWordsLE.bind
        (ScriptWordsLE.grindBits _) fun _ ↦ ScriptWordsLE.bind (ScriptWordsLE.follow _) fun _ ↦
        ScriptWordsLE.bind ScriptWordsLE.queryS fun _ ↦ ScriptWordsLE.bind
        (ScriptWordsLE.foldRoundsA _ _ _) fun _ ↦ trivial
    | cons next rest =>
      simp only [pcsHeightsLE, Bool.and_eq_true, decide_eq_true_eq] at h
      refine ScriptWordsLE.bind ⟨fun x ↦ ?_, trivial⟩ fun _ ↦ ScriptWordsLE.bind
        (ScriptWordsLE.sampleN _) fun _ ↦ ScriptWordsLE.bind (ScriptWordsLE.sendE _) fun _ ↦
        ScriptWordsLE.bind (ScriptWordsLE.grindBits _) fun _ ↦ ScriptWordsLE.bind
        (ScriptWordsLE.follow _) fun _ ↦ ScriptWordsLE.bind ScriptWordsLE.sampleE fun _ ↦
        ScriptWordsLE.bind ScriptWordsLE.queryS fun _ ↦ wordsLE_levelsA height _ _ _ _ h.2
      · simp only [LeanVM.Prover.levelWordFast, LeanVM.Prover.levelWordFast.levelWordOf]
        rw [length_flatMap_three, List.length_range]
        exact h.1.2

/-- **The honest script commits rows of at most `64` words** on a ladder that passes
`pcsHeightsLE`. -/
theorem wordsLE_proveWhir (height : ℕ) (levels : List Level) (n : ℕ) (words : Array K)
    (point oodPoint : List E) (h : pcsHeightsLE height n levels = true) :
    ScriptWordsLE 64 (Prover.proveWhir levels n words point oodPoint) := by
  unfold Prover.proveWhir
  exact ScriptWordsLE.bind ScriptWordsLE.sampleE fun _ ↦ wordsLE_levelsA height _ _ _ _ h

/-! ## The script after a move -/

/-- A send keeps a script within the word bound. -/
theorem optWordsLE_afterSend {α : Type} {B : ℕ} {S : Option (Script α)} (h : OptWordsLE B S) :
    OptWordsLE B (Script.afterSend S) := by
  rcases S with _ | S <;> try trivial
  cases S <;> trivial

/-- A sampled challenge keeps a script within the word bound. -/
theorem optWordsLE_afterSample {α : Type} {B : ℕ} {S : Option (Script α)} (c : E)
    (h : OptWordsLE B S) : OptWordsLE B (Script.afterSample c S) := by
  rcases S with _ | S <;> try trivial
  cases S <;> first | trivial | exact h c

/-- A grind keeps a script within the word bound. -/
theorem optWordsLE_afterGrind {α : Type} {B : ℕ} {S : Option (Script α)} (h : OptWordsLE B S) :
    OptWordsLE B (Script.afterGrind S) := by
  rcases S with _ | S <;> try trivial
  cases S <;> trivial

/-- A commitment keeps a script within the word bound. -/
theorem optWordsLE_afterCommit {α : Type} {B : ℕ} {S : Option (Script α)} (h : OptWordsLE B S) :
    OptWordsLE B (Script.afterCommit S) := by
  rcases S with _ | S <;> try trivial
  cases S <;> first | trivial | exact h.2

/-- A query answer keeps a script within the word bound. -/
theorem optWordsLE_afterQuery {α : Type} {B : ℕ} {S : Option (Script α)} (rows : List (List K))
    (h : OptWordsLE B S) : OptWordsLE B (Script.afterQuery rows S) := by
  rcases S with _ | S <;> try trivial
  cases S <;> first | trivial | exact h rows

/-- A script within the word bound gives a word of at most that length. -/
theorem wordOf_length {α : Type} {B : ℕ} {S : Option (Script α)} (h : OptWordsLE B S) (x : ℕ) :
    (Script.wordOf S x).length ≤ B := by
  rcases S with _ | S
  · simp [Script.wordOf]
  cases S <;> first | exact h.1 x | simp [Script.wordOf]

/-! ## The run -/

/-- **The calls of one unit of a program's cost**: a tree of height `36` over rows of `64` words, or
a search of `fuel` nonces, with the absorptions. -/
def runUnit (fuel : ℕ) : ℕ := 5 * 2 ^ 36 + 2 * fuel + 2

/-- **`runFromLog` makes at most `n · runUnit fuel` calls** on a program of cost `n` whose
commitments have height at most `height ≤ 36`, if its script commits rows of at most `64` words. -/
theorem calls_runFromLog (fuel height : ℕ) (hh : height ≤ 36) {α β : Type} :
    ∀ (P : VerifierProgram α) (S : Option (Script β)) (sp : Sponge)
      (cs : List (Prover.Tree × ℕ)) (n : ℕ) (Q : α → Prop),
      P.Costs height n Q → OptWordsLE 64 S →
      Calls (runFromLog callKeccakF1600 fuel P S sp cs) (n * runUnit fuel)
  | .ret _, _, _, _, _, _, _, _ => by
    unfold runFromLog
    exact Calls.pure' _ _
  | .fail, _, _, _, _, _, _, _ => by
    unfold runFromLog
    exact Calls.pure' _ _
  | .read k, S, sp, cs, n, Q, hp, hS => by
    unfold runFromLog
    have h1 := hp.1
    have hU : 1 ≤ runUnit fuel := by unfold runUnit; omega
    refine Calls.mono (N := 1 + ((n - 1) * runUnit fuel + 0))
      ((calls_absorb _ _ _).bind fun sp' ↦
        (calls_runFromLog fuel height hh _ _ sp' cs (n - 1) Q (hp.2 _)
          (optWordsLE_afterSend hS)).bind fun _ ↦ Calls.pure' _ 0) ?_
    generalize runUnit fuel = U at *
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_mul]
    omega
  | .sample k, S, sp, cs, n, Q, hp, hS => by
    unfold runFromLog
    have h1 := hp.1
    have hU : 1 ≤ runUnit fuel := by unfold runUnit; omega
    refine Calls.mono (N := 1 + (n - 4) * runUnit fuel)
      ((calls_squeeze _).bind fun r ↦
        calls_runFromLog fuel height hh _ _ r.2 cs (n - 4) Q (hp.2 _)
          (optWordsLE_afterSample _ hS)) ?_
    generalize runUnit fuel = U at *
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 4 := ⟨n - 4, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_mul]
    omega
  | .grind bits k, S, sp, cs, n, Q, hp, hS => by
    unfold runFromLog
    have h1 := hp.1
    have hU : 2 * fuel + 2 ≤ runUnit fuel := by unfold runUnit; omega
    refine Calls.mono (N := 2 * fuel + (2 + ((n - 5) * runUnit fuel + 0)))
      ((calls_findNonceBelow bits sp fuel).bind fun r ↦ ?_) ?_
    · cases r with
      | none => exact (Calls.pure' _ _).mono (Nat.zero_le _)
      | some o =>
        exact (calls_absorbNonce _ _).bind fun r' ↦
          (calls_runFromLog fuel height hh k _ r'.2 cs (n - 5) Q hp.2
            (optWordsLE_afterGrind hS)).bind fun _ ↦ Calls.pure' _ 0
    · generalize runUnit fuel = U at *
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 5 := ⟨n - 5, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_mul]
      omega
  | .commit ht w row k, S, sp, cs, n, Q, hp, hS => by
    unfold runFromLog
    have h1 := hp.2.2.1
    have hht : ht ≤ 36 := hp.1.trans hh
    have hp2 : 2 ^ ht ≤ 2 ^ 36 := Nat.pow_le_pow_right (by norm_num) hht
    have hT := calls_buildTree ht 64 (Script.wordOf S) (wordOf_length hS)
    have hU : 5 * 2 ^ 36 + 2 ≤ 2 * runUnit fuel := by unfold runUnit; omega
    refine Calls.mono (N := (2 ^ ht * (8 * 64 / 136 + 1) + 2 ^ ht) +
      (1 + (1 + ((n - 2) * runUnit fuel + 0))))
      (hT.bind fun tree ↦ (calls_absorb _ _ _).bind fun sp0 ↦ (calls_absorb _ _ _).bind
        fun sp1 ↦ (calls_runFromLog fuel height hh k _ sp1 _ (n - 2) Q hp.2.2.2
          (optWordsLE_afterCommit hS)).bind fun _ ↦ Calls.pure' _ 0) ?_
    generalize runUnit fuel = U at *
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_mul]
    norm_num
    omega
  | .query i ps k, S, sp, cs, n, Q, hp, hS => by
    unfold runFromLog
    split
    · exact Calls.pure' _ _
    · refine Calls.mono (N := (n - VerifierProgram.openCost height ps.length) * runUnit fuel + 0)
        ((calls_runFromLog fuel height hh _ _ sp cs
          (n - VerifierProgram.openCost height ps.length) Q (hp.2 _)
          (optWordsLE_afterQuery _ hS)).bind fun _ ↦ Calls.pure' _ 0) ?_
      rw [Nat.add_zero]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

end LeanPcs.Complete

end
