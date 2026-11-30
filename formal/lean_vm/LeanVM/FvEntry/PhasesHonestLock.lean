/-
  LeanVM.FvEntry.PhasesHonestLock

  A phase run in lockstep: a script that makes the moves of a script following the verifier's
  phase ends together with the phase, unless a proof of work finds no nonce.
-/

module

public import LeanVM.FvEntry.Phases
public import LeanVM.Prover.Corr

/-!
# A phase in lockstep

Over a permutation in `Id`:

* `TreesAgree ts cs`: the trees a state holds are the commitments `cs` a simulation (`Follows`)
  answers openings from, height and rows.
* `phaseRun_lock`: if `S` makes the moves of `H` (`Corr`) and `H` follows the phase `P` from the
  commitments `cs` (`Follows`), the state's trees agreeing with `cs`, then the phase run of `P`
  beside `S` is `none` (a proof of work found no nonce below `fuel`) or ends with `S`'s `ret`:
  `.done a (some (.ret b)) σ'`, with `H`'s result `h` related to `b` by the `Corr` relation and to
  `a` by the `Follows` relation, and the last state's trees agreeing with the commitments then.
* `phaseRun_alongside_eq`: a phase run beside `Script.alongside P S` that ends with its script
  ends in the script's value: the verifier's and the script's values are one.
-/

@[expose] public section

namespace LeanVM.FvEntry.Phases

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open LeanVM.Protocol.Whir.Complete (Follows Commits answerOf)

/-- The trees a state holds are the commitments, height and rows. -/
def TreesAgree (ts : List Tree) (cs : Commits) : Prop :=
  List.Forall₂ (fun t c ↦ t.height = c.1 ∧ t.word = c.2.2) ts cs

theorem treesAgree_nil : TreesAgree [] [] := List.Forall₂.nil

theorem treesAgree_append {ts : List Tree} {cs : Commits} (h : TreesAgree ts cs) {t : Tree}
    {c : ℕ × ℕ × Word} (ht : t.height = c.1) (hw : t.word = c.2.2) :
    TreesAgree (ts ++ [t]) (cs ++ [c]) := by
  unfold TreesAgree at h ⊢
  induction h with
  | nil => exact List.Forall₂.cons ⟨ht, hw⟩ List.Forall₂.nil
  | cons hab _ ih => exact List.Forall₂.cons hab ih

theorem treesAgree_get {ts : List Tree} {cs : Commits} (h : TreesAgree ts cs) :
    ∀ i : ℕ, (ts[i]? = none ∧ cs[i]? = none) ∨
      ∃ t c, ts[i]? = some t ∧ cs[i]? = some c ∧ t.height = c.1 ∧ t.word = c.2.2 := by
  unfold TreesAgree at h
  induction h with
  | nil => intro i; exact Or.inl ⟨rfl, rfl⟩
  | @cons t c ts cs hab _ ih =>
    intro i
    cases i with
    | zero => exact Or.inr ⟨t, c, rfl, rfl, hab⟩
    | succ i =>
      simp only [List.getElem?_cons_succ]
      exact ih i

/-- An opening the commitments answer is an opening of the state's trees, with the same rows. -/
theorem openAt_of_answer {σ : PState} {cs : Commits} (h : TreesAgree σ.trees cs) {i : ℕ}
    {ps : List ℕ} {rows : List (List K)} (ha : answerOf cs i ps = some rows) :
    ∃ σ', openAt i ps σ = some (rows, σ') ∧ σ'.trees = σ.trees := by
  rcases treesAgree_get h i with ⟨_, hc⟩ | ⟨t, c, ht, hc, hh, hw⟩
  · simp [answerOf, hc] at ha
  · simp only [answerOf, hc, Option.map_some, Option.some.injEq] at ha
    subst ha
    refine ⟨{ σ with openings := σ.openings ++ [ps.map t.opening] }, ?_, rfl⟩
    simp only [openAt, ht, Option.map_some, hh, hw]

/-- The tree built of a matrix has its height and its rows. -/
theorem buildTree_fields (F : KeccakState → Id KeccakState) (ht : ℕ) (w : Word) :
    (Id.run (buildTreeM F ht w)).height = ht ∧ (Id.run (buildTreeM F ht w)).word = w :=
  ⟨rfl, rfl⟩

variable (F : KeccakState → Id KeccakState) (fuel : ℕ)

theorem id_eq_pure {α : Type} (x : Id α) : x = pure (Id.run x) := rfl

/-- A proof of work keeps the trees. -/
theorem grind_trees {bits : ℕ} {o : Bool} {σ : PState} {r : E × PState}
    (h : Id.run (grind F bits o fuel σ) = some r) : r.2.trees = σ.trees := by
  simp only [grind] at h
  rw [id_eq_pure (findNonceM F bits o σ.sponge fuel), pure_bind] at h
  generalize Id.run (findNonceM F bits o σ.sponge fuel) = on at h
  cases on with
  | none => cases h
  | some n =>
    dsimp only at h
    rw [id_eq_pure (absorbNonce F σ.sponge n), pure_bind] at h
    cases h
    rfl

/-- **A phase in lockstep**: see the module docstring. -/
theorem phaseRun_lock {α β γ : Type} {Rc : γ → α → Prop} {Rf : Commits → α → β → Prop} :
    ∀ (S : Script γ) (H : Script α) (P : VerifierProgram β) (cs : Commits) (σ : PState),
      Corr Rc S H → Follows Rf H P cs → TreesAgree σ.trees cs →
      phaseRun F fuel P (some S) σ = pure none ∨
        ∃ a b σ', phaseRun F fuel P (some S) σ = pure (some (.done a (some (.ret b)) σ')) ∧
          ∃ h cs', Rc b h ∧ Rf cs' h a ∧ TreesAgree σ'.trees cs' := by
  intro S
  induction S with
  | ret c =>
    intro H P cs σ hc hf ht
    cases H <;> simp only [Corr] at hc
    cases P <;> simp only [Follows] at hf
    exact Or.inr ⟨_, c, σ, rfl, _, cs, hc, hf, ht⟩
  | send x k ih =>
    intro H P cs σ hc hf ht
    cases H <;> simp only [Corr] at hc
    obtain ⟨rfl, hc⟩ := hc
    cases P <;> simp only [Follows] at hf
    simp only [phaseRun, retOf, Script.msgOf, Script.afterSend]
    rw [id_eq_pure (observe F σ x), pure_bind]
    exact ih _ _ _ _ hc hf ht
  | sample k ih =>
    intro H P cs σ hc hf ht
    cases H <;> simp only [Corr] at hc
    cases P <;> simp only [Follows] at hf
    simp only [phaseRun, retOf, Script.afterSample]
    rw [id_eq_pure (sample F σ), pure_bind]
    exact ih _ _ _ _ _ (hc _) (hf _) ht
  | grind o k ih =>
    intro H P cs σ hc hf ht
    cases H <;> simp only [Corr] at hc
    obtain ⟨rfl, hc⟩ := hc
    cases P with
    | grind bits k' =>
      simp only [Follows] at hf
      simp only [phaseRun, retOf, Script.outsideKOf, Script.afterGrind]
      rw [id_eq_pure (grind F bits o fuel σ), pure_bind]
      generalize hg : Id.run (grind F bits o fuel σ) = og
      cases og with
      | none => exact Or.inl rfl
      | some r => exact ih _ _ _ r.2 hc hf (grind_trees F fuel hg ▸ ht)
    | _ => simp only [Follows] at hf
  | commit w k ih =>
    intro H P cs σ hc hf ht
    cases H <;> simp only [Corr] at hc
    obtain ⟨rfl, hc⟩ := hc
    cases P with
    | commit h' w' k' =>
      simp only [Follows] at hf
      simp only [phaseRun, retOf, Script.wordOf, Script.afterCommit]
      rw [id_eq_pure (commit F h' w σ), pure_bind]
      refine ih _ _ _ _ hc hf.2 ?_
      exact treesAgree_append ht (buildTree_fields F h' w).1 (buildTree_fields F h' w).2
    | _ => simp only [Follows] at hf
  | query k ih =>
    intro H P cs σ hc hf ht
    cases H <;> simp only [Corr] at hc
    cases P <;> simp only [Follows] at hf
    obtain ⟨rows, ha, hf⟩ := hf
    obtain ⟨σ', ho, htr⟩ := openAt_of_answer ht ha
    simp only [phaseRun, retOf, ho, Script.afterQuery]
    exact ih rows _ _ _ σ' (hc _) hf (htr ▸ ht)

/-- **Beside `alongside`**, a phase that ends with its script ends in the script's value. -/
theorem phaseRun_alongside_eq {β γ : Type} [Inhabited β] :
    ∀ (P : VerifierProgram β) (S : Script γ) (σ σ' : PState) (a b : β),
      phaseRun F fuel P (some (Script.alongside P S)) σ =
        pure (some (.done a (some (.ret b)) σ')) → a = b := by
  intro P
  induction P with
  | ret c =>
    intro S σ σ' a b h
    simp only [Script.alongside, phaseRun] at h; cases h; rfl
  | fail =>
    intro S σ σ' a b h
    simp only [phaseRun] at h; cases h
  | read k ih =>
    intro S σ σ' a b h
    cases S with
    | send x S =>
      simp only [Script.alongside, phaseRun, retOf, Script.msgOf, Script.afterSend] at h
      rw [id_eq_pure (observe F σ x), pure_bind] at h
      exact ih _ _ _ _ _ _ h
    | _ => simp only [Script.alongside, phaseRun, retOf] at h; cases h
  | sample k ih =>
    intro S σ σ' a b h
    cases S with
    | sample S =>
      simp only [Script.alongside, phaseRun, retOf, Script.afterSample] at h
      rw [id_eq_pure (sample F σ), pure_bind] at h
      exact ih _ _ _ _ _ _ h
    | _ => simp only [Script.alongside, phaseRun, retOf] at h; cases h
  | grind bits k ih =>
    intro S σ σ' a b h
    cases S with
    | grind o S =>
      simp only [Script.alongside, phaseRun, retOf, Script.outsideKOf, Script.afterGrind] at h
      rw [id_eq_pure (grind F bits o fuel σ), pure_bind] at h
      generalize Id.run (grind F bits o fuel σ) = og at h
      cases og with
      | none => cases h
      | some r => exact ih _ _ _ _ _ h
    | _ => simp only [Script.alongside, phaseRun, retOf] at h; cases h
  | commit ht w k ih =>
    intro S σ σ' a b h
    cases S with
    | commit w' S =>
      simp only [Script.alongside, phaseRun, retOf, Script.wordOf, Script.afterCommit] at h
      rw [id_eq_pure (commit F ht w' σ), pure_bind] at h
      exact ih _ _ _ _ _ h
    | _ => simp only [Script.alongside, phaseRun, retOf] at h; cases h
  | query i ps k ih =>
    intro S σ σ' a b h
    cases S with
    | query S =>
      simp only [Script.alongside, phaseRun, retOf, Script.afterQuery] at h
      rcases ho : openAt i ps σ with _ | r
      · rw [ho] at h; cases h
      · rw [ho] at h
        exact ih _ _ _ _ _ _ h
    | _ => simp only [Script.alongside, phaseRun, retOf] at h; cases h

end LeanVM.FvEntry.Phases

end
