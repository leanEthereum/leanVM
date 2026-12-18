module

public import LeanVM.Pcs.Zk.Step.RunIdealOpening
public import LeanVM.Pcs.Zk.Step.MerkleFollows
public import LeanVM.Pcs.Zk.Step.LazyWalk
public import LeanVM.Pcs.Zk.Stop.IdealEvent
public import LeanVM.Pcs.Zk.Stop.Program

/-!
# The ideal driver's challenges of level `0`

`idealDriver_coins_le_proved`, step S5c of the opening from a fresh start
(`RunIdealOpening.lean`'s `idealDriver_coins_le`): in the ideal driver's run of the script of an
opening, the challenges of level `0` are six uniform fold challenges and positions of the law
`zkQueries`.

* **The bound of a program** (`walkBound`): the probability of an event of the challenges and of
  the positions opened in the committed matrix `0`, along the verifier's program, over uniform
  challenges and every scalar and row read. It composes along `bind` (`walkBound_bind`).
* **The ideal driver's run is within the bound of its program** (`idealRun_le_walkBound`), for a
  script that follows the program until the program ends (`WeakFollows`): a challenge is a
  uniform draw of its own, whether a proof of work left it or not.
* **The bound of the levels** (`walkBound_whirLevels_le`): the fold challenges of the first
  level, the positions that `sampleQueries` gives on uniform challenges, and no opening of the
  committed matrix `0` after that level (`noZero_whirLevels`). The program is worth, at its end,
  one if more challenges make the event hold and zero otherwise (`endValue`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Prover (Script stackWordFast)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The challenges and the opened positions of a history -/

/-- The positions of the openings of the committed matrix `0` of a history. -/
def zeroQueries (history : History) : List Nat := (coinsOf history).queries

/-- The challenges of a history that is two histories in a row. -/
theorem challengesOf_append (h h' : History) :
    challengesOf (h ++ h') = challengesOf h ++ challengesOf h' := by
  simp [challengesOf]

/-- The challenges of a history start those of a longer one. -/
theorem challengesOf_prefix_append (h h' : History) :
    challengesOf h <+: challengesOf (h ++ h') := by
  rw [challengesOf_append]
  exact List.prefix_append _ _

/-- A scalar sent adds no position. -/
theorem zeroQueries_snoc_send (h : History) (x : E) :
    zeroQueries (h ++ [⟨.send x, ()⟩]) = zeroQueries h := by simp [zeroQueries, coinsOf]

/-- A challenge adds no position. -/
theorem zeroQueries_snoc_sample (h : History) (c : E) :
    zeroQueries (h ++ [⟨.sample, c⟩]) = zeroQueries h := by simp [zeroQueries, coinsOf]

/-- A proof of work adds no position. -/
theorem zeroQueries_snoc_grind (h : History) :
    zeroQueries (h ++ [⟨.grind, ()⟩]) = zeroQueries h := by simp [zeroQueries, coinsOf]

/-- A commitment adds no position. -/
theorem zeroQueries_snoc_commit (h : History) (word : Word) :
    zeroQueries (h ++ [⟨.commit word, ()⟩]) = zeroQueries h := by simp [zeroQueries, coinsOf]

/-- The rows sent add no position. -/
theorem zeroQueries_snoc_rows (h : History) (opened : List (List K)) :
    zeroQueries (h ++ [⟨.rows opened, ()⟩]) = zeroQueries h := by simp [zeroQueries, coinsOf]

/-- An opening adds its positions if it is of the committed matrix `0`. -/
theorem zeroQueries_snoc_query (h : History) (i : Nat) (l : List Nat) :
    zeroQueries (h ++ [⟨.query, (i, l)⟩]) = zeroQueries h ++ if i = 0 then l else [] := by
  simp [zeroQueries, coinsOf]

/-! ## The ideal driver, a move at a time -/

section Ideal

variable {A α : Type}

/-- A scalar sent at a program that reads. -/
theorem driveIdeal_send (fallback : History → Nat × List Nat) (x : E)
    (k' : E → VerifierProgram A) (sp : Sponge) (trees : List (Tree × Nat)) (front back : Bytes)
    (heard : History) (failed : Bool) :
    (driveIdeal fallback (.send x)).run
        ⟨.read k', sp, trees, front, back, heard, false, false, failed⟩ =
      (pure ((), ⟨k' x, sp, trees, front, back, heard ++ [⟨.send x, ()⟩], false, false, failed⟩) :
        ProbComp (Move.Answer (Move.send x : Move Word) × LazyDriver A)) := rfl

/-- A challenge asked at a program that samples, no proof of work before it: a uniform draw. -/
theorem driveIdeal_sample_none (fallback : History → Nat × List Nat)
    (k' : E → VerifierProgram A) (st : KeccakState) (pend : List (E × Nat))
    (trees : List (Tree × Nat)) (front back : Bytes) (heard : History) (failed : Bool) :
    (driveIdeal fallback .sample).run
        ⟨.sample k', ⟨st, pend, none⟩, trees, front, back, heard, false, false, failed⟩ =
      (($ᵗ E) >>= fun c ↦ pure (c, ⟨k' c, ⟨st, pend, none⟩, trees, front, back,
          heard ++ [⟨.sample, c⟩], false, false, failed⟩) :
        ProbComp (Move.Answer (Move.sample : Move Word) × LazyDriver A)) := rfl

/-- A challenge asked at a program that samples, after a proof of work: the draw it left. -/
theorem driveIdeal_sample_some (fallback : History → Nat × List Nat)
    (k' : E → VerifierProgram A) (st : KeccakState) (pend : List (E × Nat)) (c : E)
    (trees : List (Tree × Nat)) (front back : Bytes) (heard : History) (failed : Bool) :
    (driveIdeal fallback .sample).run
        ⟨.sample k', ⟨st, pend, some c⟩, trees, front, back, heard, false, false, failed⟩ =
      (pure (c, ⟨k' c, ⟨st, pend, none⟩, trees, front, back, heard ++ [⟨.sample, c⟩], false, false,
          failed⟩) :
        ProbComp (Move.Answer (Move.sample : Move Word) × LazyDriver A)) := rfl

/-- A proof of work at a program that asks one: a uniform draw, left for the next challenge. -/
theorem driveIdeal_grind (fallback : History → Nat × List Nat) (bits : Nat)
    (k' : VerifierProgram A) (st : KeccakState) (pend : List (E × Nat)) (g : Option E)
    (trees : List (Tree × Nat)) (front back : Bytes) (heard : History) (failed : Bool) :
    (driveIdeal fallback .grind).run
        ⟨.grind bits k', ⟨st, pend, g⟩, trees, front, back, heard, false, false, failed⟩ =
      (($ᵗ E) >>= fun c ↦ pure ((), ⟨k', ⟨st, pend, some c⟩, trees, front, back,
          heard ++ [⟨.grind, ()⟩], false, false, failed⟩) :
        ProbComp (Move.Answer (Move.grind : Move Word) × LazyDriver A)) := rfl

/-- A matrix committed at a program that reads a commitment: the height of its tree kept. -/
theorem driveIdeal_commit (fallback : History → Nat × List Nat) (word : Word)
    (height width row : Nat) (k' : VerifierProgram A) (sp : Sponge) (trees : List (Tree × Nat))
    (front back : Bytes) (heard : History) (failed : Bool) :
    (driveIdeal fallback (.commit word)).run
        ⟨.commit height width row k', sp, trees, front, back, heard, false, false, failed⟩ =
      (pure ((), ⟨k', sp, trees ++ [(⟨height, word, #[]⟩, row)], front, back,
          heard ++ [⟨.commit word, ()⟩], false, false, failed⟩) :
        ProbComp (Move.Answer (Move.commit word) × LazyDriver A)) := rfl

/-- An opening of a missing commitment stops the script's moves from counting. -/
theorem driveIdeal_query_none (fallback : History → Nat × List Nat) (i : Nat) (ps : List Nat)
    (k' : List (List K) → VerifierProgram A) (sp : Sponge) (trees : List (Tree × Nat))
    (front back : Bytes) (heard : History) (failed : Bool) (h : trees[i]? = none) :
    (driveIdeal fallback .query).run
        ⟨.query i ps k', sp, trees, front, back, heard, false, false, failed⟩ =
      (pure (fallback heard, ⟨.query i ps k', sp, trees, front, back,
          heard ++ [⟨.query, fallback heard⟩], false, true, failed⟩) :
        ProbComp (Move.Answer (Move.query : Move Word) × LazyDriver A)) := by
  simp only [driveIdeal, StateT.run, h]
  rfl

/-- An opening asked at a program that opens: the positions named, the rows awaited. -/
theorem driveIdeal_query_some (fallback : History → Nat × List Nat) (i : Nat) (ps : List Nat)
    (k' : List (List K) → VerifierProgram A) (sp : Sponge) (trees : List (Tree × Nat))
    (front back : Bytes) (heard : History) (failed : Bool) (tree : Tree) (row : Nat)
    (h : trees[i]? = some (tree, row)) :
    (driveIdeal fallback .query).run
        ⟨.query i ps k', sp, trees, front, back, heard, false, false, failed⟩ =
      (pure ((i, ps.map (· % 2 ^ tree.height)), ⟨.query i ps k', sp, trees, front, back,
          heard ++ [⟨.query, (i, ps.map (· % 2 ^ tree.height))⟩], true, false, failed⟩) :
        ProbComp (Move.Answer (Move.query : Move Word) × LazyDriver A)) := by
  simp only [driveIdeal, StateT.run, h]
  rfl

/-- The rows sent at an awaited opening: the program goes on with them. -/
theorem driveIdeal_rows (fallback : History → Nat × List Nat) (opened : List (List K)) (i : Nat)
    (ps : List Nat) (k' : List (List K) → VerifierProgram A) (sp : Sponge)
    (trees : List (Tree × Nat)) (front back : Bytes) (heard : History) (failed : Bool)
    (tree : Tree) (row : Nat) (h : trees[i]? = some (tree, row)) :
    (driveIdeal fallback (.rows opened)).run
        ⟨.query i ps k', sp, trees, front, back, heard, true, false, failed⟩ =
      (pure ((), ⟨k' opened, sp, trees, front, back, heard ++ [⟨.rows opened, ()⟩], false, false,
          failed⟩) :
        ProbComp (Move.Answer (Move.rows opened : Move Word) × LazyDriver A)) := by
  simp only [driveIdeal, StateT.run, h]
  rfl

/-- **A move once the script's moves count no more, or at a program that has ended**: the driver
is stopped after it, the history has no new opening of the committed matrix `0`, and its
challenges go on. -/
theorem driveIdeal_ended (q : Move Word) (d : LazyDriver A)
    (h : d.stopped = true ∨ (∃ a, d.program = .ret a) ∨ d.program = .fail) :
    ∃ (r : q.Answer) (d' : LazyDriver A),
      (driveIdeal (fun _ ↦ (0, [])) q).run d = pure (r, d') ∧ d'.stopped = true ∧
        challengesOf d.heard <+: challengesOf d'.heard ∧
        zeroQueries d'.heard = zeroQueries d.heard := by
  obtain ⟨program, sponge, trees, front, back, heard, awaiting, stopped, failed⟩ := d
  rcases h with rfl | ⟨a, rfl⟩ | rfl
  · cases q <;> refine ⟨_, _, rfl, rfl, challengesOf_prefix_append _ _, ?_⟩ <;>
      simp [LazyDriver.hear, LazyDriver.stop, zeroQueries, coinsOf]
  · cases q <;> cases stopped <;> cases awaiting <;>
      refine ⟨_, _, rfl, rfl, challengesOf_prefix_append _ _, ?_⟩ <;>
      simp [LazyDriver.hear, LazyDriver.stop, zeroQueries, coinsOf]
  · cases q <;> cases stopped <;> cases awaiting <;>
      refine ⟨_, _, rfl, rfl, challengesOf_prefix_append _ _, ?_⟩ <;>
      simp [LazyDriver.hear, LazyDriver.stop, zeroQueries, coinsOf]

/-- **A script once its moves count no more, or at a program that has ended**: the history has
no new opening of the committed matrix `0`, and its challenges go on. -/
theorem interp_driveIdeal_ended (c : Rpm.Free (Move Word) Move.Answer α) (d : LazyDriver A)
    (h : d.stopped = true ∨ (∃ a, d.program = .ret a) ∨ d.program = .fail) :
    ∃ (a : α) (d' : LazyDriver A),
      (c.interp (driveIdeal fun _ ↦ (0, []))).run d = pure (a, d') ∧
        challengesOf d.heard <+: challengesOf d'.heard ∧
        zeroQueries d'.heard = zeroQueries d.heard := by
  induction c generalizing d with
  | pure a => exact ⟨a, d, rfl, List.prefix_refl _, rfl⟩
  | query q k ih =>
    obtain ⟨r, d₁, hr, hs, hp, hz⟩ := driveIdeal_ended q d h
    obtain ⟨a, d₂, ha, hp', hz'⟩ := ih r d₁ (.inl hs)
    exact ⟨a, d₂, by rw [Rpm.Free.interp, StateT.run_bind, hr, pure_bind, ha], hp.trans hp',
      hz'.trans hz⟩

/-- **An event of the end of such a script** is at most as likely as `τ` says, if `τ` is at least
one wherever more challenges make the event hold. -/
theorem prEvent_ended_le (Ev : List E → List Nat → Prop) (τ : List E → List Nat → ℝ≥0∞)
    (hτ : ∀ cs cs' qs, Ev (cs ++ cs') qs → 1 ≤ τ cs qs)
    (c : Rpm.Free (Move Word) Move.Answer α) (d : LazyDriver A)
    (h : d.stopped = true ∨ (∃ a, d.program = .ret a) ∨ d.program = .fail) :
    Pr{let w ← (c.interp (driveIdeal fun _ ↦ (0, []))).run d}[
        Ev (challengesOf w.2.heard) (zeroQueries w.2.heard)] ≤
      τ (challengesOf d.heard) (zeroQueries d.heard) := by
  obtain ⟨a, d', hrun, ⟨cs', hcs'⟩, hz⟩ := interp_driveIdeal_ended c d h
  rw [hrun]
  by_cases hE : Ev (challengesOf d'.heard) (zeroQueries d'.heard)
  · rw [← hcs', hz] at hE
    exact (prEvent_le_one _).trans (hτ _ _ _ hE)
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun w hw ↦ by
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact hE]
    exact zero_le

end Ideal

/-! ## Draws of uniform challenges -/

/-- An event after a uniform challenge, as the sum over its values. -/
theorem prEvent_bind_eq_sum (f : E → ProbComp Prop) :
    Pr{let b ← ($ᵗ E) >>= f}[b] =
      ∑ c : E, Pr{let x ← ($ᵗ E : ProbComp E)}[x = c] * Pr{let b ← f c}[b] := by
  have h := prEvent_bind_eq_sum_fintype ($ᵗ E : ProbComp E) f fun b ↦ b
  simpa only [id_map'] using h

/-- The average of a constant over a uniform challenge is at most the constant. -/
theorem sum_prEvent_mul_le (r : ℝ≥0∞) :
    ∑ c : E, Pr{let x ← ($ᵗ E : ProbComp E)}[x = c] * r ≤ r := by
  rw [← Finset.sum_mul]
  refine mul_le_of_le_one_left' ?_
  have h := prEvent_bind_eq_sum_fintype ($ᵗ E : ProbComp E) (fun _ ↦ (pure () : ProbComp Unit))
    fun _ ↦ True
  have h1 : prEvent ((fun _ : Unit ↦ True) <$> (pure () : ProbComp Unit)) = 1 := by simp
  simp only [h1, mul_one] at h
  rw [← h]
  exact prEvent_le_one _

/-- **A uniform tuple of challenges is a uniform challenge, then a uniform tuple.** -/
theorem prEvent_uniform_finCons {k : Nat} (g : (Fin (k + 1) → E) → ProbComp Prop) :
    Pr{let b ← ($ᵗ (Fin (k + 1) → E)) >>= g}[b] =
      Pr{let b ← ($ᵗ E) >>= fun c ↦ ($ᵗ (Fin k → E)) >>= fun a ↦ g (Fin.cons c a)}[b] := by
  have hbij : Function.Bijective (Function.uncurry fun (c : E) (a : Fin k → E) ↦
      (Fin.cons c a : Fin (k + 1) → E)) := by
    refine ⟨fun x y h ↦ ?_, fun v ↦ ⟨(v 0, Fin.tail v), Fin.cons_self_tail v⟩⟩
    obtain ⟨c, a⟩ := x
    obtain ⟨c', a'⟩ := y
    obtain ⟨h1, h2⟩ := Fin.cons_inj.mp h
    exact Prod.ext h1 h2
  have h := ((SampleableType.evalDistEq_uniformSample_pair_of_bijective hbij).bind_left
    g).prEvent_eq fun b ↦ b
  simp only [id_map', bind_assoc, pure_bind] at h
  exact h.symm

/-- An event that holds has probability one. -/
theorem one_le_prEvent_pure {P : Prop} (h : P) :
    1 ≤ Pr{let b ← (pure P : ProbComp Prop)}[b] := by
  classical
  simp [h]

/-! ## The bound of a program -/

/-- **The bound of a program of the verifier**, from the heights `hts` of the committed trees,
the challenges `cs` so far and the positions `qs` opened so far in the committed matrix `0`. A
program that returns is worth `φ` of its value; one that fails, or opens a missing commitment, is
worth `τ`; a scalar or rows read are the worst ones; a challenge is a uniform draw, which joins
the challenges; a proof of work is nothing; a commitment adds its height; an opening of the
committed matrix `0` adds its positions, in the tree. -/
noncomputable def walkBound {A : Type} (τ : List E → List Nat → ℝ≥0∞)
    (φ : A → List Nat → List E → List Nat → ℝ≥0∞) :
    VerifierProgram A → List Nat → List E → List Nat → ℝ≥0∞
  | .ret a, hts, cs, qs => φ a hts cs qs
  | .fail, _, cs, qs => τ cs qs
  | .read k, hts, cs, qs => ⨆ x, walkBound τ φ (k x) hts cs qs
  | .sample k, hts, cs, qs =>
    ∑ c : E, Pr{let x ← ($ᵗ E : ProbComp E)}[x = c] * walkBound τ φ (k c) hts (cs ++ [c]) qs
  | .grind _ k, hts, cs, qs => walkBound τ φ k hts cs qs
  | .commit height _ _ k, hts, cs, qs => walkBound τ φ k (hts ++ [height]) cs qs
  | .query i ps k, hts, cs, qs =>
    match hts[i]? with
    | none => τ cs qs
    | some height =>
      ⨆ rows, walkBound τ φ (k rows) hts cs (qs ++ if i = 0 then ps.map (· % 2 ^ height) else [])

section Bound

variable {A B : Type} {τ : List E → List Nat → ℝ≥0∞}

/-- **Sequencing**: the bound of a program followed by another is the bound of the first, worth
at each value it returns the bound of the second. -/
theorem walkBound_bind (τ : List E → List Nat → ℝ≥0∞)
    (φ : B → List Nat → List E → List Nat → ℝ≥0∞) (G : A → VerifierProgram B) :
    ∀ (P : VerifierProgram A) (hts : List Nat) (cs : List E) (qs : List Nat),
      walkBound τ φ (P.bind G) hts cs qs =
        walkBound τ (fun a hts cs qs ↦ walkBound τ φ (G a) hts cs qs) P hts cs qs := by
  intro P
  induction P with
  | ret a => intro hts cs qs; rfl
  | fail => intro hts cs qs; rfl
  | read k ih => intro hts cs qs; simp only [VerifierProgram.bind, walkBound, ih]
  | sample k ih => intro hts cs qs; simp only [VerifierProgram.bind, walkBound, ih]
  | grind b k ih => intro hts cs qs; simp only [VerifierProgram.bind, walkBound, ih]
  | commit h w r k ih => intro hts cs qs; simp only [VerifierProgram.bind, walkBound, ih]
  | query i ps k ih => intro hts cs qs; simp only [VerifierProgram.bind, walkBound, ih]

variable {φ : A → List Nat → List E → List Nat → ℝ≥0∞} {hts : List Nat} {cs : List E}
  {qs : List Nat}

/-- A challenge is worth the average over its values, each joining the challenges. -/
theorem walkBound_sampleChallenge (τ : List E → List Nat → ℝ≥0∞)
    (φ : E → List Nat → List E → List Nat → ℝ≥0∞) (hts : List Nat) (cs : List E)
    (qs : List Nat) :
    walkBound τ φ VerifierProgram.sampleChallenge hts cs qs =
      ∑ c : E, Pr{let x ← ($ᵗ E : ProbComp E)}[x = c] * φ c hts (cs ++ [c]) qs := rfl

/-- A challenge whose every value is worth at most `r` is worth at most `r`. -/
theorem walkBound_sample_le {φ : E → List Nat → List E → List Nat → ℝ≥0∞} {r : ℝ≥0∞}
    (h : ∀ c, φ c hts (cs ++ [c]) qs ≤ r) :
    walkBound τ φ VerifierProgram.sampleChallenge hts cs qs ≤ r := by
  rw [walkBound_sampleChallenge]
  exact (Finset.sum_le_sum fun c _ ↦ mul_le_mul' le_rfl (h c)).trans (sum_prEvent_mul_le r)

/-- A challenge worth at each value at most an event is worth at most the event after a uniform
draw. -/
theorem walkBound_sample_le_bind {φ : E → List Nat → List E → List Nat → ℝ≥0∞}
    {g : E → ProbComp Prop} (h : ∀ c, φ c hts (cs ++ [c]) qs ≤ Pr{let b ← g c}[b]) :
    walkBound τ φ VerifierProgram.sampleChallenge hts cs qs ≤ Pr{let b ← ($ᵗ E) >>= g}[b] := by
  rw [walkBound_sampleChallenge, prEvent_bind_eq_sum]
  exact Finset.sum_le_sum fun c _ ↦ mul_le_mul' le_rfl (h c)

/-- A scalar read is worth the worst of its values. -/
theorem walkBound_readScalar (τ : List E → List Nat → ℝ≥0∞)
    (φ : E → List Nat → List E → List Nat → ℝ≥0∞) (hts : List Nat) (cs : List E)
    (qs : List Nat) :
    walkBound τ φ VerifierProgram.readScalar hts cs qs = ⨆ x, φ x hts cs qs := rfl

/-- A commitment read adds its height. -/
theorem walkBound_readCommitment (τ : List E → List Nat → ℝ≥0∞)
    (φ : Unit → List Nat → List E → List Nat → ℝ≥0∞) (height width row : Nat) (hts : List Nat)
    (cs : List E) (qs : List Nat) :
    walkBound τ φ (VerifierProgram.readCommitment height width row) hts cs qs =
      φ () (hts ++ [height]) cs qs := rfl

/-- A proof of work is worth what comes after it. -/
theorem walkBound_grindProofOfWork (τ : List E → List Nat → ℝ≥0∞)
    (φ : Unit → List Nat → List E → List Nat → ℝ≥0∞) (bits : Nat) (hts : List Nat) (cs : List E)
    (qs : List Nat) :
    walkBound τ φ (VerifierProgram.grindProofOfWork bits) hts cs qs = φ () hts cs qs := by
  by_cases h : bits = 0 <;> simp [VerifierProgram.grindProofOfWork, h, walkBound]

/-- An opening of the committed matrix `0` adds its positions in the tree. -/
theorem walkBound_queryOpenings_zero {φ : List (List K) → List Nat → List E → List Nat → ℝ≥0∞}
    {height : Nat} (ps : List Nat) (h : hts[0]? = some height) :
    walkBound τ φ (VerifierProgram.queryOpenings 0 ps) hts cs qs =
      ⨆ rows, φ rows hts cs (qs ++ ps.map (· % 2 ^ height)) := by
  simp [VerifierProgram.queryOpenings, walkBound, h]

/-- A round polynomial read is worth at most what every message is. -/
theorem walkBound_roundPoly_le {φ : List E → List Nat → List E → List Nat → ℝ≥0∞} (claim : E)
    {r : ℝ≥0∞} (h : ∀ m, φ m hts cs qs ≤ r) :
    walkBound τ φ (sumcheckRoundPoly 3 claim none) hts cs qs ≤ r := by
  simp only [sumcheckRoundPoly, VerifierProgram.readScalar, VerifierProgram.readScalars,
    VerifierProgram.bind_eq, VerifierProgram.pure_eq, VerifierProgram.bind, walkBound,
    Nat.reduceSub]
  exact iSup_le fun _ ↦ iSup_le fun _ ↦ h _

/-- Challenges sampled are worth at most what every value of them is, the challenges going
on. -/
theorem walkBound_sampleChallenges_le (τ : List E → List Nat → ℝ≥0∞) {r : ℝ≥0∞} :
    ∀ (n : Nat) (φ : List E → List Nat → List E → List Nat → ℝ≥0∞) (hts : List Nat)
      (cs : List E) (qs : List Nat), (∀ l cs', φ l hts (cs ++ cs') qs ≤ r) →
      walkBound τ φ (VerifierProgram.sampleChallenges n) hts cs qs ≤ r
  | 0, φ, hts, cs, qs, h => by
    simpa [VerifierProgram.sampleChallenges, walkBound] using h [] []
  | n + 1, φ, hts, cs, qs, h => by
    unfold VerifierProgram.sampleChallenges
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    rw [walkBound_bind]
    refine walkBound_sample_le fun c ↦ ?_
    rw [walkBound_bind]
    refine walkBound_sampleChallenges_le τ n _ hts _ qs fun l cs' ↦ ?_
    simpa [walkBound] using h (c :: l) ([c] ++ cs')

/-- **The fold rounds are worth at most an event after their challenges, drawn uniformly**, if
they are worth at most the event at each value of the challenges, which join the challenges. -/
theorem walkBound_foldRounds_le (τ : List E → List Nat → ℝ≥0∞) (bits : Nat) :
    ∀ (k : Nat) (claim : E) (φ : List E × E → List Nat → List E → List Nat → ℝ≥0∞)
      (hts : List Nat) (cs : List E) (qs : List Nat) (g : (Fin k → E) → ProbComp Prop),
      (∀ (a : Fin k → E) (final : E),
        φ (List.ofFn a, final) hts (cs ++ List.ofFn a) qs ≤ Pr{let b ← g a}[b]) →
      walkBound τ φ (LeanPcs.foldRounds bits k claim) hts cs qs ≤
        Pr{let b ← ($ᵗ (Fin k → E)) >>= g}[b]
  | 0, claim, φ, hts, cs, qs, g, h => by
    have h0 := h Fin.elim0 claim
    simp only [List.ofFn_zero, List.append_nil] at h0
    have hloss : Pr{let _ ← ($ᵗ (Fin 0 → E) : ProbComp (Fin 0 → E))}[True] = 1 :=
      (SampleableType.prEvent_uniformSample_eq_one_iff _).mpr fun _ ↦ trivial
    have heq := prEvent_bind_eq_of_forall_eq ($ᵗ (Fin 0 → E) : ProbComp (Fin 0 → E)) hloss g
      (fun b ↦ b) (ε := Pr{let b ← g Fin.elim0}[b]) fun a ↦ by
        rw [Subsingleton.elim a Fin.elim0]
        simp only [id_map']
    simp only [id_map'] at heq
    rw [heq]
    exact h0
  | k + 1, claim, φ, hts, cs, qs, g, h => by
    unfold LeanPcs.foldRounds
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    rw [walkBound_bind]
    refine walkBound_roundPoly_le claim fun m ↦ ?_
    rw [walkBound_bind, walkBound_grindProofOfWork, walkBound_bind, prEvent_uniform_finCons]
    refine walkBound_sample_le_bind fun c ↦ ?_
    rw [walkBound_bind]
    refine walkBound_foldRounds_le τ bits k _ _ hts _ qs (fun a ↦ g (Fin.cons c a))
      fun a final ↦ ?_
    have hc : List.ofFn (Fin.cons c a : Fin (k + 1) → E) = c :: List.ofFn a := by
      rw [List.ofFn_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    have := h (Fin.cons c a) final
    rw [hc] at this
    simpa [walkBound] using this

end Bound

/-! ## Programs that only sample -/

/-- A program that only samples. -/
def OnlySamples {A : Type} : VerifierProgram A → Prop
  | .ret _ => True
  | .sample k => ∀ c, OnlySamples (k c)
  | _ => False

/-- Sequencing. -/
theorem OnlySamples.bind {A B : Type} {f : A → VerifierProgram B}
    (hf : ∀ a, OnlySamples (f a)) :
    ∀ P : VerifierProgram A, OnlySamples P → OnlySamples (P.bind f)
  | .ret a, _ => hf a
  | .sample k, h => fun c ↦ OnlySamples.bind hf (k c) (h c)
  | .fail, h | .read _, h | .grind _ _, h | .commit _ _ _ _, h | .query _ _ _, h => h.elim

/-- The loop of the query sampling only samples. -/
theorem onlySamples_sampleQueriesAux (depth : Nat) : ∀ (fuel remaining : Nat),
    OnlySamples (sampleQueriesAux depth fuel remaining)
  | 0, remaining => by simp [sampleQueriesAux, OnlySamples]
  | fuel + 1, remaining => by
    by_cases h0 : remaining = 0
    · simp [sampleQueriesAux, h0, OnlySamples]
    · simp only [sampleQueriesAux, h0, ↓reduceIte, VerifierProgram.bind_eq,
        VerifierProgram.pure_eq, VerifierProgram.sampleChallenge, VerifierProgram.bind]
      intro c
      refine OnlySamples.bind ?_ _ (onlySamples_sampleQueriesAux depth fuel _)
      intro _
      trivial

/-- **A program that only samples is worth at most an event after its run on uniform
challenges**, if it is worth at most the event at each value it returns, the challenges going
on. -/
theorem walkBound_le_sampleRun {A : Type} {τ : List E → List Nat → ℝ≥0∞}
    {φ : A → List Nat → List E → List Nat → ℝ≥0∞} {hts : List Nat} {qs : List Nat}
    {g : Option A → ProbComp Prop} :
    ∀ (P : VerifierProgram A) (cs : List E), OnlySamples P →
      (∀ a cs', φ a hts (cs ++ cs') qs ≤ Pr{let b ← g (some a)}[b]) →
      walkBound τ φ P hts cs qs ≤ Pr{let b ← sampleRun P >>= g}[b]
  | .ret a, cs, _, h => by
    simp only [sampleRun, pure_bind, walkBound]
    simpa only [List.append_nil] using h a []
  | .sample k, cs, hP, h => by
    simp only [sampleRun, bind_assoc, walkBound]
    rw [prEvent_bind_eq_sum]
    exact Finset.sum_le_sum fun c _ ↦ mul_le_mul' le_rfl
      (walkBound_le_sampleRun (k c) (cs ++ [c]) (hP c) fun a cs' ↦ by
        simpa only [List.append_assoc] using h a ([c] ++ cs'))
  | .fail, _, hP, _ | .read _, _, hP, _ | .grind _ _, _, hP, _ | .commit _ _ _ _, _, hP, _
  | .query _ _ _, _, hP, _ => hP.elim

/-! ## Programs that never open the committed matrix `0` -/

/-- **The program never opens the committed matrix `0`.** -/
def NoZero {A : Type} : VerifierProgram A → Prop
  | .ret _ => True
  | .fail => True
  | .read k => ∀ x, NoZero (k x)
  | .sample k => ∀ c, NoZero (k c)
  | .grind _ k => NoZero k
  | .commit _ _ _ k => NoZero k
  | .query i _ k => i ≠ 0 ∧ ∀ rows, NoZero (k rows)

/-- Sequencing. -/
theorem NoZero.bind {A B : Type} {P : VerifierProgram A} {f : A → VerifierProgram B}
    (hP : NoZero P) (hf : ∀ a, NoZero (f a)) : NoZero (P.bind f) := by
  induction P with
  | ret a => exact hf a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hP x)
  | sample k ih => exact fun c ↦ ih c (hP c)
  | grind b k ih => exact ih hP
  | commit h w r k ih => exact ih hP
  | query i ps k ih => exact ⟨hP.1, fun rows ↦ ih rows (hP.2 rows)⟩

/-- A program that only samples opens nothing. -/
theorem noZero_of_onlySamples {A : Type} : ∀ P : VerifierProgram A, OnlySamples P → NoZero P
  | .ret _, _ => trivial
  | .sample k, h => fun c ↦ noZero_of_onlySamples (k c) (h c)
  | .fail, h | .read _, h | .grind _ _, h | .commit _ _ _ _, h | .query _ _ _, h => h.elim

/-- Reading scalars opens nothing. -/
theorem noZero_readScalars : ∀ n, NoZero (VerifierProgram.readScalars n)
  | 0 => trivial
  | n + 1 => by
    unfold VerifierProgram.readScalars
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    exact NoZero.bind (fun _ ↦ trivial) fun _ ↦ NoZero.bind (noZero_readScalars n) fun _ ↦ trivial

/-- Sampling challenges opens nothing. -/
theorem noZero_sampleChallenges : ∀ n, NoZero (VerifierProgram.sampleChallenges n)
  | 0 => trivial
  | n + 1 => by
    unfold VerifierProgram.sampleChallenges
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    exact NoZero.bind (fun _ ↦ trivial) fun _ ↦
      NoZero.bind (noZero_sampleChallenges n) fun _ ↦ trivial

/-- A proof of work opens nothing. -/
theorem noZero_grindProofOfWork (bits : Nat) :
    NoZero (VerifierProgram.grindProofOfWork bits) := by
  by_cases h : bits = 0 <;> simp [VerifierProgram.grindProofOfWork, h, NoZero]

/-- A check opens nothing. -/
theorem noZero_require (c : Prop) [Decidable c] : NoZero (VerifierProgram.require c) := by
  by_cases h : c <;> simp [VerifierProgram.require, h, NoZero]

/-- Reading a round polynomial opens nothing. -/
theorem noZero_roundPoly (count : Nat) (claim : E) (equality : Option E) :
    NoZero (sumcheckRoundPoly count claim equality) := by
  cases equality with
  | none =>
    unfold sumcheckRoundPoly
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    exact NoZero.bind (fun _ ↦ trivial) fun _ ↦ NoZero.bind (noZero_readScalars _) fun _ ↦ trivial
  | some e =>
    unfold sumcheckRoundPoly
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    exact NoZero.bind (noZero_readScalars _) fun _ ↦ trivial

/-- A sumcheck opens nothing. -/
theorem noZero_sumcheck (count : Nat) : ∀ (equalities : List (Option E)) (claim : E),
    NoZero (sumcheck claim count equalities)
  | [], _ => trivial
  | equality :: equalities, claim => by
    unfold sumcheck
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    exact NoZero.bind (noZero_roundPoly _ _ _) fun _ ↦ NoZero.bind (fun _ ↦ trivial) fun _ ↦
      NoZero.bind (noZero_sumcheck count equalities _) fun _ ↦ trivial

/-- The fold rounds open nothing. -/
theorem noZero_foldRounds (bits : Nat) : ∀ (rounds : Nat) (claim : E),
    NoZero (LeanPcs.foldRounds bits rounds claim)
  | 0, _ => trivial
  | rounds + 1, claim => by
    unfold LeanPcs.foldRounds
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    exact NoZero.bind (noZero_roundPoly _ _ _) fun _ ↦
      NoZero.bind (noZero_grindProofOfWork _) fun _ ↦ NoZero.bind (fun _ ↦ trivial) fun _ ↦
        NoZero.bind (noZero_foldRounds bits rounds _) fun _ ↦ trivial

/-- **The levels after the first never open the committed matrix `0`.** -/
theorem noZero_whirLevels (logN lf : Nat) (basis : List E → E) :
    ∀ (levels : List Level) (index : Nat) (s : WhirState), index ≠ 0 →
      NoZero (LeanPcs.whirLevels logN lf basis index levels s)
  | [], _, _, _ => trivial
  | ⟨level, bits⟩ :: rest, index, s, hi => by
    unfold LeanPcs.whirLevels
    simp only [VerifierProgram.bind_eq]
    refine NoZero.bind (noZero_foldRounds bits _ _) fun r ↦ ?_
    obtain ⟨αs, claim'⟩ := r
    cases rest with
    | nil =>
      dsimp only
      refine NoZero.bind (noZero_readScalars _) fun _ ↦
        NoZero.bind (noZero_grindProofOfWork _) fun _ ↦
        NoZero.bind (noZero_of_onlySamples _ (onlySamples_sampleQueriesAux _ _ _)) fun _ ↦
        NoZero.bind ⟨hi, fun _ ↦ trivial⟩ fun _ ↦ NoZero.bind (noZero_require _) fun _ ↦
        NoZero.bind (noZero_sumcheck _ _ _) fun b ↦ ?_
      obtain ⟨tail, claim''⟩ := b
      exact NoZero.bind (noZero_require _) fun _ ↦ trivial
    | cons next rest' =>
      obtain ⟨next, nextBits⟩ := next
      dsimp only
      exact NoZero.bind (show NoZero (VerifierProgram.readCommitment _ _ _) from trivial) fun _ ↦
        NoZero.bind (noZero_sampleChallenges _) fun _ ↦ NoZero.bind (fun _ ↦ trivial) fun _ ↦
        NoZero.bind (noZero_grindProofOfWork _) fun _ ↦
        NoZero.bind (noZero_of_onlySamples _ (onlySamples_sampleQueriesAux _ _ _)) fun _ ↦
        NoZero.bind (fun _ ↦ trivial) fun _ ↦ NoZero.bind ⟨hi, fun _ ↦ trivial⟩ fun _ ↦
        noZero_whirLevels logN lf basis _ (index + 1) _ (Nat.succ_ne_zero _)

/-- **A program that never opens the committed matrix `0` is worth at most `τ`**, if `τ` does
not grow with the challenges. -/
theorem walkBound_le_of_noZero {A : Type} (τ : List E → List Nat → ℝ≥0∞)
    (hmono : ∀ cs c qs, τ (cs ++ [c]) qs ≤ τ cs qs) :
    ∀ (P : VerifierProgram A) (hts : List Nat) (cs : List E) (qs : List Nat), NoZero P →
      walkBound τ (fun _ _ cs qs ↦ τ cs qs) P hts cs qs ≤ τ cs qs := by
  intro P
  induction P with
  | ret a => intro hts cs qs _; exact le_rfl
  | fail => intro hts cs qs _; exact le_rfl
  | read k ih =>
    intro hts cs qs hP
    simp only [walkBound]
    exact iSup_le fun x ↦ ih x hts cs qs (hP x)
  | sample k ih =>
    intro hts cs qs hP
    simp only [walkBound]
    exact (Finset.sum_le_sum fun c _ ↦ mul_le_mul' le_rfl
      ((ih c hts _ qs (hP c)).trans (hmono cs c qs))).trans (sum_prEvent_mul_le _)
  | grind b k ih => intro hts cs qs hP; exact ih hts cs qs hP
  | commit h w r k ih => intro hts cs qs hP; exact ih _ cs qs hP
  | query i ps k ih =>
    intro hts cs qs hP
    simp only [walkBound]
    cases hts[i]? with
    | none => exact le_rfl
    | some h =>
      refine iSup_le fun rows ↦ ?_
      have := ih rows hts cs (qs ++ if i = 0 then ps.map (· % 2 ^ h) else []) (hP.2 rows)
      simpa [hP.1] using this

/-! ## The ideal driver's run is within the bound of its program -/

/-- **The ideal driver's run of a script that follows the program until the program ends is
within the bound of the program.** From a state of the driver that has neither stopped nor
awaits rows, with or without a challenge that a proof of work left, drawn uniformly, an event of
the challenges and of the positions opened in the committed matrix `0` of the history is at most
as likely as the bound of the program, worth `τ` at its end, if `τ` is at least one wherever more
challenges make the event hold. -/
theorem idealRun_le_walkBound {A β : Type} (Ev : List E → List Nat → Prop)
    (τ : List E → List Nat → ℝ≥0∞) (hτ : ∀ cs cs' qs, Ev (cs ++ cs') qs → 1 ≤ τ cs qs)
    (P : VerifierProgram A) :
    ∀ (S : Script β) (cs0 : List (Nat × Word)) (st : KeccakState) (pend : List (E × Nat))
      (trees : List (Tree × Nat)) (front back : Bytes) (heard : History) (failed : Bool)
      (gd : ProbComp (Option E)),
      WeakFollows S P cs0 → (gd = pure none ∨ gd = some <$> ($ᵗ E)) →
      cs0.map (·.1) = trees.map (·.1.height) →
      Pr{let w ← gd >>= fun g ↦
          ((S.moves id (cs0.map (·.2))).interp (driveIdeal fun _ ↦ (0, []))).run
            ⟨P, ⟨st, pend, g⟩, trees, front, back, heard, false, false, failed⟩}[
        Ev (challengesOf w.2.heard) (zeroQueries w.2.heard)] ≤
      walkBound τ (fun _ _ cs qs ↦ τ cs qs) P (cs0.map (·.1)) (challengesOf heard)
        (zeroQueries heard) := by
  induction P with
  | ret a =>
    intro S cs0 st pend trees front back heard failed gd _ _ _
    exact prEvent_bind_le_of_forall_le _ _ _ fun g ↦
      prEvent_ended_le Ev τ hτ _ _ (.inr (.inl ⟨a, rfl⟩))
  | fail =>
    intro S cs0 st pend trees front back heard failed gd _ _ _
    exact prEvent_bind_le_of_forall_le _ _ _ fun g ↦
      prEvent_ended_le Ev τ hτ _ _ (.inr (.inr rfl))
  | read k ih =>
    intro S cs0 st pend trees front back heard failed gd hF hgd hts
    cases S <;> simp only [WeakFollows] at hF
    rename_i x S
    simp only [Script.moves, Rpm.Free.interp_query, StateT.run_bind, driveIdeal_send, pure_bind,
      walkBound]
    have h := ih x S cs0 st pend trees front back
      (heard ++ [(⟨.send x, ()⟩ : (q : Move Word) × q.Answer)]) failed gd hF hgd hts
    rw [challengesOf_snoc_send, zeroQueries_snoc_send] at h
    exact h.trans (le_iSup (fun x ↦ walkBound τ (fun _ _ cs qs ↦ τ cs qs) (k x) _ _ _) x)
  | sample k ih =>
    intro S cs0 st pend trees front back heard failed gd hF hgd hts
    cases S <;> simp only [WeakFollows] at hF
    rename_i S
    have hrun : (gd >>= fun g ↦
        (((Script.sample S).moves id (cs0.map (·.2))).interp (driveIdeal fun _ ↦ (0, []))).run
          ⟨.sample k, ⟨st, pend, g⟩, trees, front, back, heard, false, false, failed⟩) =
        ($ᵗ E) >>= fun c ↦
          (((S c).moves id (cs0.map (·.2))).interp (driveIdeal fun _ ↦ (0, []))).run
            ⟨k c, ⟨st, pend, none⟩, trees, front, back,
              heard ++ [(⟨.sample, c⟩ : (q : Move Word) × q.Answer)], false, false, failed⟩ := by
      rcases hgd with rfl | rfl
      · simp only [pure_bind, Script.moves, Rpm.Free.interp_query, StateT.run_bind,
          driveIdeal_sample_none, bind_assoc]
      · simp only [bind_map_left, Script.moves, Rpm.Free.interp_query, StateT.run_bind,
          driveIdeal_sample_some, pure_bind]
    rw [hrun, prEvent_bind_eq_sum_fintype]
    simp only [walkBound]
    refine Finset.sum_le_sum fun c _ ↦ mul_le_mul' le_rfl ?_
    have h := ih c (S c) cs0 st pend trees front back
      (heard ++ [(⟨.sample, c⟩ : (q : Move Word) × q.Answer)]) failed (pure none) (hF c)
      (.inl rfl) hts
    rw [pure_bind, challengesOf_snoc_sample, zeroQueries_snoc_sample] at h
    exact h
  | grind bits k ih =>
    intro S cs0 st pend trees front back heard failed gd hF hgd hts
    cases S <;> simp only [WeakFollows] at hF
    rename_i S
    simp only [Script.moves, Rpm.Free.interp_query, StateT.run_bind, driveIdeal_grind, bind_assoc,
      pure_bind, walkBound]
    refine prEvent_bind_le_of_forall_le _ _ _ fun g ↦ ?_
    have h := ih S cs0 st pend trees front back
      (heard ++ [(⟨.grind, ()⟩ : (q : Move Word) × q.Answer)]) failed (some <$> ($ᵗ E)) hF
      (.inr rfl) hts
    rw [bind_map_left, challengesOf_snoc_grind, zeroQueries_snoc_grind] at h
    exact h
  | commit height width row k ih =>
    intro S cs0 st pend trees front back heard failed gd hF hgd hts
    cases S <;> simp only [WeakFollows] at hF
    rename_i W S
    simp only [Script.moves, Rpm.Free.interp_query, StateT.run_bind, id_eq, driveIdeal_commit,
      pure_bind, walkBound]
    have h := ih S (cs0 ++ [(height, W)]) st pend (trees ++ [(⟨height, W, #[]⟩, row)]) front back
      (heard ++ [(⟨.commit W, ()⟩ : (q : Move Word) × q.Answer)]) failed gd hF hgd
      (by simp [hts])
    simp only [List.map_append, List.map_cons, List.map_nil] at h
    rw [challengesOf_snoc_commit, zeroQueries_snoc_commit] at h
    exact h
  | query i ps k ih =>
    intro S cs0 st pend trees front back heard failed gd hF hgd hts
    cases S <;> simp only [WeakFollows] at hF
    rename_i S
    cases htree : trees[i]? with
    | none =>
      have hnone : (cs0.map (·.1))[i]? = none := by
        rw [hts, List.getElem?_map, htree]
        rfl
      simp only [walkBound, hnone]
      refine prEvent_bind_le_of_forall_le _ _ _ fun g ↦ ?_
      simp only [Script.moves]
      rw [Rpm.Free.interp_query, StateT.run_bind,
        driveIdeal_query_none _ _ _ _ _ _ _ _ _ _ htree, pure_bind]
      refine (prEvent_ended_le Ev τ hτ _ _ (.inl rfl)).trans_eq ?_
      dsimp only
      rw [challengesOf_snoc_query, zeroQueries_snoc_query]
      simp
    | some tr =>
      obtain ⟨tree, row⟩ := tr
      have hsome : (cs0.map (·.1))[i]? = some tree.height := by
        rw [hts, List.getElem?_map, htree]
        rfl
      obtain ⟨C, hC, hC1⟩ : ∃ C, cs0[i]? = some C ∧ C.1 = tree.height := by
        rw [List.getElem?_map] at hsome
        cases hc : cs0[i]? with
        | none => rw [hc] at hsome; exact absurd hsome (by simp)
        | some C => rw [hc] at hsome; exact ⟨C, rfl, by simpa using hsome⟩
      have hword : (cs0.map (·.2)).getD i (fun _ ↦ []) = C.2 := by
        simp [List.getD_eq_getElem?_getD, hC]
      have hrows : (ps.map (· % 2 ^ tree.height)).map ((cs0.map (·.2)).getD i fun _ ↦ []) =
          ps.map fun q ↦ C.2 (q % 2 ^ C.1) := by
        rw [hword, List.map_map, hC1]
        rfl
      have hF' := hF C hC
      rw [← hrows] at hF'
      simp only [Script.moves, Rpm.Free.interp_query, StateT.run_bind,
        driveIdeal_query_some _ _ _ _ _ _ _ _ _ _ _ _ htree, pure_bind,
        driveIdeal_rows _ _ _ _ _ _ _ _ _ _ _ _ _ htree, walkBound, hsome]
      have h := ih _ (S _) cs0 st pend trees front back
        (heard ++ [(⟨.query, (i, ps.map (· % 2 ^ tree.height))⟩ : (q : Move Word) × q.Answer)] ++
          [(⟨.rows ((ps.map (· % 2 ^ tree.height)).map ((cs0.map (·.2)).getD i fun _ ↦ [])), ()⟩ :
            (q : Move Word) × q.Answer)])
        failed gd hF' hgd hts
      rw [challengesOf_snoc_rows, challengesOf_snoc_query, zeroQueries_snoc_rows,
        zeroQueries_snoc_query] at h
      exact h.trans (le_iSup (fun rows ↦ walkBound τ (fun _ _ cs qs ↦ τ cs qs) (k rows) _ _ _) _)

/-! ## The bound of the levels -/

/-- **The end value of an event**: one if more challenges make the event hold, zero
otherwise. -/
noncomputable def endValue (Ev : List E → List Nat → Prop) (cs : List E) (qs : List Nat) : ℝ≥0∞ :=
  ⨆ cs', ⨆ (_ : Ev (cs ++ cs') qs), 1

/-- The end value is one where more challenges make the event hold. -/
theorem one_le_endValue (Ev : List E → List Nat → Prop) (cs cs' : List E) (qs : List Nat)
    (h : Ev (cs ++ cs') qs) : 1 ≤ endValue Ev cs qs :=
  le_iSup₂ (f := fun cs' (_ : Ev (cs ++ cs') qs) ↦ (1 : ℝ≥0∞)) cs' h

/-- The end value does not grow with the challenges. -/
theorem endValue_snoc_le (Ev : List E → List Nat → Prop) (cs : List E) (c : E) (qs : List Nat) :
    endValue Ev (cs ++ [c]) qs ≤ endValue Ev cs qs :=
  iSup₂_le fun cs' h ↦ one_le_endValue Ev cs ([c] ++ cs') qs (by rwa [← List.append_assoc])

/-- **The bound of the levels, the first not the last**, from no fold challenge, the tree of the
committed matrix `0` of height `h0`: the event is at most as likely as that more challenges make
it hold after the fold challenges of the first level, drawn uniformly, at the positions that the
query sampling of that level gives on uniform challenges, in the tree. -/
theorem walkBound_whirLevels_le (Ev : List E → List Nat → Prop) (logN lf : Nat)
    (basis : List E → E) (level : Whir.Level) (bits : Nat) (rest : List Level)
    (hrest : rest ≠ []) (s : WhirState) (hs : s.alphas = []) (h0 : Nat) (cs : List E) :
    walkBound (endValue Ev) (fun _ _ cs qs ↦ endValue Ev cs qs)
        (LeanPcs.whirLevels logN lf basis 0 (⟨level, bits⟩ :: rest) s) [h0] cs [] ≤
      Pr{let b ← ($ᵗ (Fin level.fold → E)) >>= fun a ↦
          sampleRun (sampleQueries (logN - level.fold + level.logInvRate) level.queries) >>=
            fun r ↦ pure (∃ cs', Ev (cs ++ List.ofFn a ++ cs')
              ((r.getD []).map (· % 2 ^ h0)))}[b] := by
  unfold LeanPcs.whirLevels
  simp only [VerifierProgram.bind_eq]
  rw [walkBound_bind]
  refine walkBound_foldRounds_le _ bits level.fold s.claim _ _ _ _ _ fun a final ↦ ?_
  cases rest with
  | nil => exact absurd rfl hrest
  | cons next rest' =>
    obtain ⟨next, nextBits⟩ := next
    dsimp only
    simp only [hs, List.nil_append, List.length_ofFn]
    rw [walkBound_bind, walkBound_readCommitment, walkBound_bind]
    refine walkBound_sampleChallenges_le _ _ _ _ _ _ fun ood cs₁ ↦ ?_
    rw [walkBound_bind, walkBound_readScalar]
    refine iSup_le fun oodValue ↦ ?_
    rw [walkBound_bind, walkBound_grindProofOfWork, walkBound_bind]
    rw [← bind_pure_comp]
    refine walkBound_le_sampleRun _ _ (onlySamples_sampleQueriesAux _ _ _) fun queries cs₂ ↦ ?_
    rw [walkBound_bind]
    refine walkBound_sample_le fun lam ↦ ?_
    rw [walkBound_bind, walkBound_queryOpenings_zero (height := h0) _ rfl]
    refine iSup_le fun rows ↦ ?_
    refine (walkBound_le_of_noZero _ (endValue_snoc_le Ev) _ _ _ _
      (noZero_whirLevels _ _ _ _ _ _ (by decide))).trans ?_
    refine iSup₂_le fun cs' h ↦ one_le_prEvent_pure ⟨cs₁ ++ cs₂ ++ [lam] ++ cs', ?_⟩
    simpa [List.append_assoc] using h

/-- The stopped program of a round polynomial read, then a continuation: the read, then the
stopped continuation. -/
theorem stopInK_roundPoly_bind {B : Type} (s n : Nat) (claim : E)
    (G : List E → VerifierProgram B) :
    stopInK s n ((sumcheckRoundPoly 3 claim none).bind G) =
      (sumcheckRoundPoly 3 claim none).bind fun m ↦ stopInK s n (G m) := rfl

/-- The stopped program of a proof of work, then a continuation: the proof of work, then the
stopped continuation. -/
theorem stopInK_grindProofOfWork_bind {B : Type} (s n bits : Nat)
    (G : Unit → VerifierProgram B) :
    stopInK s n ((VerifierProgram.grindProofOfWork bits).bind G) =
      (VerifierProgram.grindProofOfWork bits).bind fun u ↦ stopInK s n (G u) := by
  by_cases hb : bits = 0
  · have : VerifierProgram.grindProofOfWork bits = .ret () := by
      simp [VerifierProgram.grindProofOfWork, hb]
    rw [this]
    rfl
  · have : VerifierProgram.grindProofOfWork bits = .grind bits (.ret ()) := by
      simp [VerifierProgram.grindProofOfWork, hb]
    rw [this]
    rfl

/-- **The stopped fold rounds are worth at most an event after their challenges, drawn
uniformly**, as `walkBound_foldRounds_le`, at the end value of an event: if what follows them is
worth at most the event at each value of the challenges with none in `K`, and the event holds at
each value of the challenges with one in `K` where more challenges after the first such one make
the end event hold. -/
theorem walkBound_stop_foldRounds_le {B : Type} (Ev : List E → List Nat → Prop) (bits : Nat) :
    ∀ (k : Nat) (claim : E) (G : List E × E → VerifierProgram B)
      (φ : B → List Nat → List E → List Nat → ℝ≥0∞) (hts : List Nat) (cs : List E)
      (qs : List Nat) (g : (Fin k → E) → ProbComp Prop),
      (∀ (a : Fin k → E) (final : E), (∀ x ∈ List.ofFn a, inK x = false) →
        walkBound (endValue Ev) φ (G (List.ofFn a, final)) hts (cs ++ List.ofFn a) qs ≤
          Pr{let b ← g a}[b]) →
      (∀ (a : Fin k → E) (j : Nat), (List.ofFn a).findIdx? (fun x ↦ inK x) = some j →
        (∃ cs', Ev (cs ++ (List.ofFn a).take (j + 1) ++ cs') qs) → ∀ b ∈ support (g a), b) →
      walkBound (endValue Ev) φ (stopInK 0 k ((LeanPcs.foldRounds bits k claim).bind G)) hts cs
          qs ≤
        Pr{let b ← ($ᵗ (Fin k → E)) >>= g}[b]
  | 0, claim, G, φ, hts, cs, qs, g, h, _ => by
    have h0 := h Fin.elim0 claim (by simp)
    simp only [List.ofFn_zero, List.append_nil] at h0
    have hloss : Pr{let _ ← ($ᵗ (Fin 0 → E) : ProbComp (Fin 0 → E))}[True] = 1 :=
      (SampleableType.prEvent_uniformSample_eq_one_iff _).mpr fun _ ↦ trivial
    have heq := prEvent_bind_eq_of_forall_eq ($ᵗ (Fin 0 → E) : ProbComp (Fin 0 → E)) hloss g
      (fun b ↦ b) (ε := Pr{let b ← g Fin.elim0}[b]) fun a ↦ by
        rw [Subsingleton.elim a Fin.elim0]
        simp only [id_map']
    simp only [id_map'] at heq
    rw [heq, stopInK_zero]
    exact h0
  | k + 1, claim, G, φ, hts, cs, qs, g, h, hstop => by
    have hcons : ∀ (c : E) (a : Fin k → E),
        List.ofFn (Fin.cons c a : Fin (k + 1) → E) = c :: List.ofFn a := fun c a ↦ by
      rw [List.ofFn_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    unfold LeanPcs.foldRounds
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq, VerifierProgram.bind_assoc]
    rw [stopInK_roundPoly_bind, walkBound_bind]
    refine walkBound_roundPoly_le claim fun m ↦ ?_
    rw [stopInK_grindProofOfWork_bind, walkBound_bind, walkBound_grindProofOfWork,
      prEvent_uniform_finCons]
    show walkBound (endValue Ev) φ (.sample fun c ↦ if inK c then .fail else stopInK 0 k
      ((LeanPcs.foldRounds bits k (polyEval m c)).bind fun r ↦ G (c :: r.1, r.2))) hts cs qs ≤ _
    simp only [walkBound]
    rw [prEvent_bind_eq_sum]
    refine Finset.sum_le_sum fun c _ ↦ mul_le_mul' le_rfl ?_
    cases hc : inK c with
    | true =>
      simp only [↓reduceIte, walkBound]
      refine iSup₂_le fun cs' hE ↦ ?_
      have h1 := prEvent_eq_one_of_forall_mem_support
        (($ᵗ (Fin k → E)) >>= fun a ↦ g (Fin.cons c a)) (fun b ↦ b) fun b hb ↦ by
          rw [mem_support_bind_iff] at hb
          obtain ⟨a, -, hb⟩ := hb
          refine hstop (Fin.cons c a) 0 ?_ ⟨cs', ?_⟩ b hb
          · rw [hcons, List.findIdx?_cons]
            simp only [hc, ↓reduceIte]
          · rw [hcons]
            exact hE
      simp only [id_map'] at h1
      exact h1.ge
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine walkBound_stop_foldRounds_le Ev bits k _ (fun r ↦ G (c :: r.1, r.2)) φ hts _ qs
        (fun a ↦ g (Fin.cons c a)) (fun a final hall ↦ ?_) (fun a j hj hE ↦ ?_)
      · have := h (Fin.cons c a) final (by
          rw [hcons]
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          exacts [hc, hall x hx])
        rw [hcons] at this
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using this
      · refine hstop (Fin.cons c a) (j + 1) ?_ ?_
        · rw [hcons, List.findIdx?_cons, hj]
          simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.map_some]
        · obtain ⟨cs', hE⟩ := hE
          refine ⟨cs', ?_⟩
          rw [hcons]
          simpa only [List.append_assoc, List.cons_append, List.nil_append, List.take_succ_cons]
            using hE

/-- **The bound of the stopped levels**, as `walkBound_whirLevels_le`: the event is at most as
likely as that more challenges make it hold after the fold challenges of the first level, drawn
uniformly, read up to the first in `K`: at the positions of the query sampling if none is, and
with no position after the first that is. -/
theorem walkBound_stop_whirLevels_le (Ev : List E → List Nat → Prop) (logN lf : Nat)
    (basis : List E → E) (level : Whir.Level) (bits : Nat) (rest : List Level)
    (hrest : rest ≠ []) (s : WhirState) (hs : s.alphas = []) (h0 : Nat) (cs : List E) :
    walkBound (endValue Ev) (fun _ _ cs qs ↦ endValue Ev cs qs)
        (stopInK 0 level.fold (LeanPcs.whirLevels logN lf basis 0 (⟨level, bits⟩ :: rest) s))
        [h0] cs [] ≤
      Pr{let b ← ($ᵗ (Fin level.fold → E)) >>= fun a ↦
          sampleRun (sampleQueries (logN - level.fold + level.logInvRate) level.queries) >>=
            fun r ↦ pure (match (List.ofFn a).findIdx? (fun x ↦ inK x) with
              | none => ∃ cs', Ev (cs ++ List.ofFn a ++ cs') ((r.getD []).map (· % 2 ^ h0))
              | some j => ∃ cs', Ev (cs ++ (List.ofFn a).take (j + 1) ++ cs') [])}[b] := by
  unfold LeanPcs.whirLevels
  simp only [VerifierProgram.bind_eq]
  refine walkBound_stop_foldRounds_le Ev bits level.fold s.claim _ _ _ _ _ _
    (fun a final hall ↦ ?_) (fun a j hj hE b hb ↦ ?_)
  · have hnone : (List.ofFn a).findIdx? (fun x ↦ inK x) = none :=
      List.findIdx?_eq_none_iff.mpr hall
    simp only [hnone]
    cases rest with
    | nil => exact absurd rfl hrest
    | cons next rest' =>
      obtain ⟨next, nextBits⟩ := next
      dsimp only
      simp only [hs, List.nil_append, List.length_ofFn]
      rw [walkBound_bind, walkBound_readCommitment, walkBound_bind]
      refine walkBound_sampleChallenges_le _ _ _ _ _ _ fun ood cs₁ ↦ ?_
      rw [walkBound_bind, walkBound_readScalar]
      refine iSup_le fun oodValue ↦ ?_
      rw [walkBound_bind, walkBound_grindProofOfWork, walkBound_bind]
      rw [← bind_pure_comp]
      refine walkBound_le_sampleRun _ _ (onlySamples_sampleQueriesAux _ _ _) fun queries cs₂ ↦ ?_
      rw [walkBound_bind]
      refine walkBound_sample_le fun lam ↦ ?_
      rw [walkBound_bind, walkBound_queryOpenings_zero (height := h0) _ rfl]
      refine iSup_le fun rows ↦ ?_
      refine (walkBound_le_of_noZero _ (endValue_snoc_le Ev) _ _ _ _
        (noZero_whirLevels _ _ _ _ _ _ (by decide))).trans ?_
      refine iSup₂_le fun cs' h ↦ one_le_prEvent_pure ⟨cs₁ ++ cs₂ ++ [lam] ++ cs', ?_⟩
      simpa [List.append_assoc] using h
  · simp only [hj] at hb
    rw [support_map] at hb
    obtain ⟨r, -, rfl⟩ := hb
    exact hE

/-! ## The opening -/

/-- The verifier's program of the opening samples the batching challenge, then runs the
levels. -/
theorem verifyWhir_eq_sample (levels : List Level) (n : Nat) (point : List E) (value : E)
    (oodPoint : List E) (oodValue : E) :
    LeanPcs.verifyWhir levels n point value oodPoint oodValue =
      .sample fun e ↦ LeanPcs.whirLevels n ((levels.head?.map (·.whir.fold)).getD 0)
        (fun x ↦ eqEval point x + e * eqEval oodPoint x) 0 levels
        ⟨value + e * oodValue, [], []⟩ := rfl

/-- The state of the stopped opening's run after the batching challenge. -/
theorem sampledDriver_openDriver (n logInvRate : Nat) (levels : Array (Array Digest320))
    (commitment : Commitment) (p : Vector E n) (v : E) (z : List E) (seed state : KeccakState)
    (ε : E) :
    sampledDriver (openDriver n logInvRate levels commitment p v z seed) ε state =
      ⟨stopInK 0 Whir.initialFold
          (LeanPcs.whirLevels (n + 2) (((zkLevels n logInvRate).head?.map (·.whir.fold)).getD 0)
            (fun x ↦ eqEval (Zk.point p).toList x + ε * eqEval z x) 0 (zkLevels n logInvRate)
            ⟨v + ε * commitment.oodValue, [], []⟩),
        ⟨state, [], none⟩,
        [(⟨zkHeight n logInvRate, fun _ ↦ [], levels⟩, (⟨n + 2, logInvRate⟩ : Shape).lanes)],
        [], [], [⟨.sample, ε⟩], false, false, false⟩ := rfl

/-- **An event of the challenges of level `0`, as an event of the challenges and of the positions
opened in the committed matrix `0`**: the first challenge, the next six and the positions. -/
def coinsEvent (B : Level0Coins → Prop) (cs : List E) (qs : List Nat) : Prop :=
  B ⟨cs.headD 0, (cs.drop 1).take Whir.initialFold, qs⟩

/-- The event at challenges that start with the batching challenge and the fold challenges of
the first level. -/
theorem coinsEvent_append (B : Level0Coins → Prop) (ε : E) (a : Fin Whir.initialFold → E)
    (t : List E) (qs : List Nat) :
    coinsEvent B ([ε] ++ List.ofFn a ++ t) qs = B ⟨ε, List.ofFn a, qs⟩ := by
  have h : (List.ofFn a ++ t).take Whir.initialFold = List.ofFn a :=
    List.take_left' (by simp)
  show B ⟨ε, (List.ofFn a ++ t).take Whir.initialFold, qs⟩ = _
  rw [h]

/-- **The view of fresh challenges with no fold challenge in `K`** is the challenges. -/
theorem stopView_of_none {coins : Level0Coins}
    (h : coins.alphas.findIdx? (fun x ↦ inK x) = none) : StopView coins coins := by
  simp only [StopView, h]

/-- **A view of fresh challenges with a fold challenge in `K`**: the batching challenge, the
fold challenges up to the first in `K`, and no position. -/
theorem stopView_of_some {coins c : Level0Coins} {j : Nat}
    (h : coins.alphas.findIdx? (fun x ↦ inK x) = some j) (hε : c.epsilon = coins.epsilon)
    (hα : c.alphas.take (j + 1) = coins.alphas.take (j + 1)) (hq : c.queries = []) :
    StopView coins c := by
  simp only [StopView, h]
  exact ⟨hε, hα, hq⟩

/-- **The ideal driver's challenges of level `0`, with the stopped opening**, as
`idealDriver_coins_le_proved`: the challenges of the stopped history are a view (`StopView`) of
six uniform fold challenges and positions of the law `zkQueries`. -/
theorem idealDriver_coins_le_proved {choice : ZeroKnowledgeChoice}
    (hvalid : ZkValid choice.n choice.logInvRate) (levels : Array (Array Digest320))
    (commitment : Commitment) (p : Vector E choice.n) (v : E) (z : List E)
    (seed state : KeccakState) (ε : E) (table : Vector K (2 ^ (choice.n + 2)))
    (rest : E → Rpm.Free (Move Word) Move.Answer Unit)
    (hrest : tableMoves (zkLevels choice.n choice.logInvRate) (choice.n + 2)
      choice.logInvRate (Zk.point p).toList z table = .query .sample rest)
    (hz : z.length = choice.n + 2) (B : Vector E choice.n → List E → Level0Coins → Prop) :
    Pr{let w ← ((rest ε).interp (driveIdeal fun _ ↦ (0, []))).run
        (sampledDriver (openDriver choice.n choice.logInvRate levels commitment p v z seed) ε
          state)}[B p z (coinsOf w.2.heard)] ≤
      Pr{let b ← idealCoins choice.logInvRate
          (fun p z coins ↦ ∃ c, StopView coins c ∧ B p z c) p z ε}[b] := by
  obtain ⟨first, tail, hl, hfold, -, -, htail⟩ := ladder_zkValid hvalid
  obtain ⟨⟨fold, rate, queries⟩, bits⟩ := first
  obtain rfl : fold = Whir.initialFold := hfold
  have hzl : zkLevels choice.n choice.logInvRate =
      ⟨⟨Whir.initialFold, rate, queries⟩, bits⟩ :: tail := by
    simp only [zkLevels, hl, Option.getD_some]
  have hheight : zkHeight choice.n choice.logInvRate =
      levelHeight (choice.n + 2) ⟨Whir.initialFold, rate, queries⟩ := by
    simp only [zkHeight, hzl, List.head?_cons, Option.map_some, Option.getD_some]
  -- the stopped script follows the stopped program
  have hwf : WeakFollows
      (stopScript 1 Whir.initialFold
        (proveWhir (⟨⟨Whir.initialFold, rate, queries⟩, bits⟩ :: tail) (choice.n + 2)
          table.toArray (Zk.point p).toList z))
      (stopInK 1 Whir.initialFold
        (LeanPcs.verifyWhir (⟨⟨Whir.initialFold, rate, queries⟩, bits⟩ :: tail) (choice.n + 2)
          (Zk.point p).toList v z commitment.oodValue))
      [(levelHeight (choice.n + 2) ⟨Whir.initialFold, rate, queries⟩,
        stackWordFast (choice.n + 2) choice.logInvRate table.toArray)] :=
    weakFollows_stopScript _ _ _ _ _
      (proveWhir_weakFollows (shape := ⟨choice.n + 2, choice.logInvRate⟩) hvalid.1 hl table _ _
        (by simp) hz v commitment.oodValue)
  obtain ⟨k0, hk0⟩ : ∃ k0 : E → Script Unit,
      proveWhir (⟨⟨Whir.initialFold, rate, queries⟩, bits⟩ :: tail) (choice.n + 2) table.toArray
        (Zk.point p).toList z = Script.sample k0 := ⟨_, rfl⟩
  have hstopS : stopScript 1 Whir.initialFold (Script.sample k0) =
      Script.sample fun c ↦ stopScript 0 Whir.initialFold (k0 c) := rfl
  rw [hk0, hstopS, verifyWhir_eq_sample] at hwf
  have hwf' : ∀ c : E, WeakFollows (stopScript 0 Whir.initialFold (k0 c))
      (stopInK 0 Whir.initialFold (LeanPcs.whirLevels (choice.n + 2)
        (((⟨⟨Whir.initialFold, rate, queries⟩, bits⟩ :: tail : List Level).head?.map
          (·.whir.fold)).getD 0)
        (fun x ↦ eqEval (Zk.point p).toList x + c * eqEval z x) 0
        (⟨⟨Whir.initialFold, rate, queries⟩, bits⟩ :: tail)
        ⟨v + c * commitment.oodValue, [], []⟩))
      [(levelHeight (choice.n + 2) ⟨Whir.initialFold, rate, queries⟩,
        stackWordFast (choice.n + 2) choice.logInvRate table.toArray)] := hwf
  rw [tableMoves, hzl, hk0, hstopS] at hrest
  simp only [Script.moves] at hrest
  injection hrest with _ hrest
  subst hrest
  -- the run is within the bound of the stopped levels
  have key := idealRun_le_walkBound (coinsEvent (B p z)) (endValue (coinsEvent (B p z)))
    (one_le_endValue _) _ (stopScript 0 Whir.initialFold (k0 ε)) _ state [] _ [] []
    [⟨.sample, ε⟩] false (pure none) (hwf' ε) (.inl rfl)
    (show [(levelHeight (choice.n + 2) ⟨Whir.initialFold, rate, queries⟩,
        stackWordFast (choice.n + 2) choice.logInvRate table.toArray)].map (·.1) =
      [((⟨zkHeight choice.n choice.logInvRate, fun _ ↦ [], levels⟩ : Tree),
        (⟨choice.n + 2, choice.logInvRate⟩ : Shape).lanes)].map (·.1.height) by
      simp [hheight])
  rw [pure_bind] at key
  rw [sampledDriver_openDriver, hzl]
  refine (key.trans (walkBound_stop_whirLevels_le _ _ _ _ ⟨Whir.initialFold, rate, queries⟩ _ _
    htail _ rfl _ _)).trans ?_
  -- the positions are those of `zkQueries`, and the challenges read are a view
  have hzq : zkQueries choice.n choice.logInvRate =
      (fun r : Option (List Nat) ↦ (r.getD []).map
          (· % 2 ^ levelHeight (choice.n + 2) ⟨Whir.initialFold, rate, queries⟩)) <$>
        sampleRun (sampleQueries (choice.n + 2 - Whir.initialFold + rate) queries) := by
    simp only [zkQueries, hzl, List.head?_cons, hheight]
  rw [idealCoins, hzq]
  simp only [bind_pure_comp, Functor.map_map]
  refine prEvent_bind_mono _ _ _ fun a ↦ prEvent_mono _ _ _ fun r ↦ ?_
  have hc : challengesOf [(⟨.sample, ε⟩ : (q : Move Word) × q.Answer)] = [ε] := rfl
  intro h
  split at h
  · rename_i hfind
    obtain ⟨cs', h⟩ := h
    rw [hc, coinsEvent_append] at h
    exact ⟨_, stopView_of_none hfind, h⟩
  · rename_i j hfind
    obtain ⟨cs', h⟩ := h
    rw [hc] at h
    have hj : j < Whir.initialFold := by
      have := (List.findIdx?_eq_some_iff_findIdx_eq.mp hfind).1
      rwa [List.length_ofFn] at this
    have h' : B p z ⟨ε, ((List.ofFn a).take (j + 1) ++ cs').take Whir.initialFold, []⟩ := h
    refine ⟨⟨ε, ((List.ofFn a).take (j + 1) ++ cs').take Whir.initialFold, []⟩,
      stopView_of_some (coins := ⟨ε, List.ofFn a, _⟩) hfind rfl ?_ rfl, h'⟩
    show (((List.ofFn a).take (j + 1) ++ cs').take Whir.initialFold).take (j + 1) =
      (List.ofFn a).take (j + 1)
    rw [List.take_take, Nat.min_eq_left (by omega)]
    exact List.take_left' (by rw [List.length_take, List.length_ofFn]; omega)

end LeanPcs.Zk

end
