module

public import LeanVM.Pcs.Sound.GhostMoves
public import LeanVM.Protocol.Compile.SpecRules.Basic

/-!
# leanPCS's completion on the ghost program

`pcsCmp` (`LeanVM.Pcs.Sound.Ghost`) reads the completion of an opening off the verifier's own
program, a `PcsProgram`, at the history of the ghost program. This file follows the two programs
side by side.

* `Sim R ws rows p g`: the verifier's program `p` and the stock program `g` make the same moves,
  `ws` being the widths the commitments of `g` declare so far and `rows` the rows `p` carries of
  them, and where `g` opens commitment `i`, `p` completes a leaf of `ws[i]` words, of which it
  keeps the last `rows[i]`, into `ws[i]` words. Where both return, `R` holds.
* `sim_whirLevels`: the levels of the verifier and of the ghost, the last commitment having three
  words more than its rows at the last level.
* `Sim.length_completionAt`: along a history of `g` that ends at an opening, `p`'s completion
  keeps the width of the leaf.
* `pcsCmp_length`: leanPCS's completion keeps the width of the leaves the ghost program opens.

`Ghost` (`LeanVM.Pcs.Sound.Ghost`) relates the same two programs for their runs: it follows the
rows the proof carries, and the ghost's continuation on completed leaves only. `Sim` follows the
widths the ghost declares, which the completion must give.
-/

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.EndToEnd.Sound VerifierProgram

@[expose] public section

/-! ## The two programs side by side -/

/-- **The verifier's program `p` and the stock program `g` make the same moves**: see the module
docstring. A program that rejects is related to every program. -/
def Sim {A B : Type} (R : List ℕ → List ℕ → A → B → Prop) :
    List ℕ → List ℕ → PcsProgram A → VerifierProgram B → Prop
  | _, _, .fail, _ => True
  | ws, rows, .ret a, g =>
    match g with
    | .ret b => R ws rows a b
    | .fail => True
    | _ => False
  | ws, rows, .read k, g =>
    match g with
    | .read k' => ∀ x, Sim R ws rows (k x) (k' x)
    | .fail => True
    | _ => False
  | ws, rows, .sample k, g =>
    match g with
    | .sample k' => ∀ x, Sim R ws rows (k x) (k' x)
    | .fail => True
    | _ => False
  | ws, rows, .grind _ k, g =>
    match g with
    | .grind _ k' => Sim R ws rows k k'
    | .fail => True
    | _ => False
  | ws, rows, .commit _ _ row k, g =>
    match g with
    | .commit _ width _ k' => Sim R (ws ++ [width]) (rows ++ [row]) k k'
    | .fail => True
    | _ => False
  | ws, rows, .query i _ complete k, g =>
    match g with
    | .query i' _ k' => i = i' ∧
        (∀ (x : ℕ) (leaf : List K), leaf.length = ws.getD i 0 →
          (complete x (leaf.drop (leaf.length - rows.getD i 0))).length = leaf.length) ∧
        ∀ leaves, Sim R ws rows (k leaves) (k' leaves)
    | .fail => True
    | _ => False

namespace Sim

variable {A B C D : Type} {R : List ℕ → List ℕ → A → B → Prop}
  {R' : List ℕ → List ℕ → C → D → Prop}

theorem fail_right {ws rows : List ℕ} (p : PcsProgram A) :
    Sim R ws rows p VerifierProgram.fail := by
  cases p <;> trivial

/-- **Sequencing**: the followers run on every pair of values the two programs return. -/
theorem bind {p : PcsProgram A} {f : A → PcsProgram C} {f' : B → VerifierProgram D} :
    ∀ {ws rows : List ℕ} {g : VerifierProgram B}, Sim R ws rows p g →
      (∀ ws' rows' a b, R ws' rows' a b → Sim R' ws' rows' (f a) (f' b)) →
      Sim R' ws rows (p.bind f) (g.bind f') := by
  induction p with
  | ret a =>
    intro ws rows g h hf
    cases g with
    | ret b => exact hf _ _ _ _ h
    | fail => exact fail_right _
    | _ => exact False.elim h
  | fail => intros; trivial
  | read k ih =>
    intro ws rows g h hf
    cases g with
    | read k' => exact fun x ↦ ih x (h x) hf
    | fail => trivial
    | _ => exact False.elim h
  | sample k ih =>
    intro ws rows g h hf
    cases g with
    | sample k' => exact fun x ↦ ih x (h x) hf
    | fail => trivial
    | _ => exact False.elim h
  | grind b k ih =>
    intro ws rows g h hf
    cases g with
    | grind b' k' => exact ih h hf
    | fail => trivial
    | _ => exact False.elim h
  | commit ht w r k ih =>
    intro ws rows g h hf
    cases g with
    | commit ht' w' r' k' => exact ih h hf
    | fail => trivial
    | _ => exact False.elim h
  | query i ps c k ih =>
    intro ws rows g h hf
    cases g with
    | query i' ps' k' => exact ⟨h.1, h.2.1, fun leaves ↦ ih leaves (h.2.2 leaves) hf⟩
    | fail => trivial
    | _ => exact False.elim h

/-- **A plain step, then the followers** on the value it returns. -/
theorem bind_lift {p : VerifierProgram A} (hp : Plain p) {f : A → PcsProgram C}
    {f' : A → VerifierProgram D} {ws rows : List ℕ}
    (hf : ∀ a, Sim R' ws rows (f a) (f' a)) :
    Sim R' ws rows ((PcsProgram.lift p).bind f) (p.bind f') := by
  induction p with
  | ret a => exact hf a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun x ↦ ih x (hp x)
  | grind b k ih => exact ih hp
  | commit ht w r k ih => exact False.elim hp
  | query i ps k ih => exact False.elim hp

/-- **A commitment, then the followers** with its width and row recorded. -/
theorem bind_commit {f : Unit → PcsProgram C} {f' : Unit → VerifierProgram D}
    {ws rows : List ℕ} (ht w r ht' w' r' : ℕ)
    (hf : Sim R' (ws ++ [w']) (rows ++ [r]) (f ()) (f' ())) :
    Sim R' ws rows ((PcsProgram.lift (readCommitment ht w r)).bind f)
      ((readCommitment ht' w' r').bind f') :=
  hf

/-- **An opening of whole leaves, then the followers** on the leaves. -/
theorem bind_query {f : List (List K) → PcsProgram C} {f' : List (List K) → VerifierProgram D}
    {ws rows : List ℕ} (i : ℕ) (ps ps' : List ℕ) (hi : ws.getD i 0 ≤ rows.getD i 0)
    (hf : ∀ leaves, Sim R' ws rows (f leaves) (f' leaves)) :
    Sim R' ws rows ((PcsProgram.lift (queryOpenings i ps)).bind f)
      ((queryOpenings i ps').bind f') :=
  ⟨rfl, fun _ leaf hl ↦ by rw [List.length_drop]; omega, hf⟩

/-- **Along a history of `g` that ends at an opening, `p`'s completion keeps the width of the
leaf**, the width the opened commitment declares. -/
theorem length_completionAt : ∀ (l : List Ev) {ws rows : List ℕ} {p : PcsProgram A}
    {g : VerifierProgram B}, Sim R ws rows p g → ∀ {i : ℕ} {ps : List ℕ}
    {k : List (List K) → VerifierProgram B}, g.after l = some (.query i ps k) →
    ∀ (x : ℕ) (leaf : List K), leaf.length = (ws ++ (commits l).map (·.2.1)).getD i 0 →
      (p.completionAt rows l x leaf).length = leaf.length
  | [], ws, rows, p, g, h, i, ps, k, ha, x, leaf, hl => by
    rw [after_nil, Option.some.injEq] at ha
    subst ha
    cases p with
    | query i' ps' c k' =>
      obtain ⟨rfl, hc, -⟩ := h
      exact hc x leaf (by simpa [commits] using hl)
    | fail => rfl
    | _ => exact False.elim h
  | e :: es, ws, rows, p, g, h, i, ps, k, ha, x, leaf, hl => by
    cases p with
    | fail => cases e <;> rfl
    | ret a => cases e <;> rfl
    | read k₁ =>
      cases g <;> cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha <;>
        first
        | exact False.elim h
        | exact length_completionAt es (h _) ha x leaf (by simpa [commits] using hl)
    | sample k₁ =>
      cases g <;> cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha <;>
        first
        | exact False.elim h
        | exact length_completionAt es (h _) ha x leaf (by simpa [commits] using hl)
    | grind b k₁ =>
      cases g <;> cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha <;>
        first
        | exact False.elim h
        | (split at ha
           · exact length_completionAt es (p := k₁) h ha x leaf (by simpa [commits] using hl)
           · cases ha)
    | commit ht w r k₁ =>
      cases g <;> cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha <;>
        first
        | exact False.elim h
        | (split at ha
           · rename_i hc
             obtain ⟨rfl, rfl⟩ := hc
             exact length_completionAt es (p := k₁) h ha x leaf (by simpa [commits] using hl)
           · cases ha)
    | query i' ps' c k₁ =>
      cases g <;> cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha <;>
        first
        | exact False.elim h
        | exact length_completionAt es (h.2.2 _) ha x leaf (by simpa [commits] using hl)

end Sim

/-! ## The levels -/

section Levels

variable {ws rows : List ℕ}

/-- **Steps 1 to 3**: the verifier's rounds return `eqKernel α` and `roundsState`. -/
theorem sim_rounds (level : Level) (stateOf : E → WhirState) :
    Sim (fun ws' rows' (a : List E × WhirState) (x : E × List E × E) ↦ ws' = ws ∧ rows' = rows ∧
        a = (eqKernel x.2.1, roundsState level (stateOf x.1) x.1 x.2.1 x.2.2))
      ws rows (sumcheckRounds level stateOf) (entryI level.fold fun ε ↦ (stateOf ε).claim) :=
  Sim.bind_lift plain_readScalar fun _ ↦ Sim.bind_lift plain_sampleChallenge fun _ ↦
    Sim.bind_lift (plain_sumcheck _ _ _) fun _ ↦ ⟨rfl, rfl, rfl⟩

/-- **Step 4**: the verifier's code switch returns `switchState` and the pad weights, the next
commitment declared with `width` words a leaf. -/
theorem sim_switch (index : ℕ) (level next : Level) (width : ℕ) (s : WhirState)
    (alphas : List E) (hws : index < ws.length) (hrows : index < rows.length)
    (hi : ws.getD index 0 ≤ rows.getD index 0) :
    Sim (fun ws' rows' (a b : WhirState × List E) ↦ ws' = ws ++ [width] ∧
        rows' = rows ++ [3 * 2 ^ next.fold] ∧ a = b)
      ws rows (codeSwitch index level next (eqKernel alphas) s)
      (switchTail index level next width s alphas fun s' betas ↦
        VerifierProgram.ret (s', betas)) := by
  unfold switchTail
  simp only [bind_eq, VerifierProgram.bind_assoc, ret_bind]
  exact Sim.bind_commit _ _ _ _ _ _ <|
    Sim.bind_lift (plain_sampleChallenges _) fun _ ↦
      Sim.bind_lift (plain_sampleChallenges _) fun _ ↦
        Sim.bind_lift plain_readScalar fun _ ↦ Sim.bind_lift (plain_grindProofOfWork _) fun _ ↦
          Sim.bind_lift (plain_sampleQueries _ _) fun _ ↦
            Sim.bind_lift plain_sampleChallenge fun _ ↦
              Sim.bind_query _ _ _ (by
                rw [List.getD_append _ _ _ _ hws, List.getD_append _ _ _ _ hrows]
                exact hi) fun _ ↦ ⟨rfl, rfl, rfl⟩

/-- **Step 5**: the verifier's base case, whose completion appends three words to the rows of a
leaf, and the ghost's, on a commitment with three words more than its rows. -/
theorem sim_base (index : ℕ) (level : Level) (s : WhirState) (alphas : List E)
    (hi : ws.getD index 0 = rows.getD index 0 + 3) :
    Sim (fun _ _ (_ : Unit) (_ : Unit) ↦ True) ws rows
      (baseCase index level (eqKernel alphas) s) (baseTail index level s alphas) :=
  Sim.bind_lift plain_readScalar fun _ ↦ Sim.bind_lift plain_sampleChallenge fun _ ↦
    Sim.bind_lift (plain_readScalars _) fun _ ↦ Sim.bind_lift (plain_grindProofOfWork _) fun _ ↦
      Sim.bind_lift (plain_sampleQueries _ _) fun _ ↦
        Sim.bind_lift (plain_sumcheck _ _ _) fun _ ↦
          Sim.bind_lift (plain_require _) fun _ ↦
            ⟨rfl, fun _ leaf hl ↦ by
              simp only [List.length_append, List.length_drop, List.length_cons, List.length_nil]
              omega,
              fun _ ↦ by
                change Sim _ _ _ (PcsProgram.ret ()) (VerifierProgram.require _)
                unfold VerifierProgram.require
                split <;> trivial⟩

/-- **The levels of the verifier and of the ghost**: commitment `index` is the last so far, its
leaves as wide as its rows, with three words more if the level is the last. -/
theorem sim_whirLevels : ∀ (levels : List Level) (index : ℕ) (stateOf : E → WhirState)
    (ws rows : List ℕ), ws.length = index + 1 → rows.length = index + 1 →
    ws.getD index 0 = rows.getD index 0 + (if levels.length = 1 then 3 else 0) →
    Sim (fun _ _ (_ _ : List (List E)) ↦ True) ws rows (whirLevels index levels stateOf)
      (whirLevelsI index levels stateOf)
  | [], _, _, _, _, _, _, _ => trivial
  | [level], index, stateOf, ws, rows, _, _, hi =>
    Sim.bind (sim_rounds level stateOf) fun _ _ _ x h ↦ by
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact Sim.bind (sim_base index level _ x.2.1 (by simpa using hi)) fun _ _ _ _ _ ↦ trivial
  | level :: next :: rest, index, stateOf, ws, rows, hws, hrows, hi =>
    Sim.bind (sim_rounds level stateOf) fun _ _ _ x h ↦ by
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [switchTail_eq_bind]
      refine Sim.bind (sim_switch index level next _ _ x.2.1 (by omega) (by omega)
          (by simpa using hi.le))
        fun _ _ _ y h ↦ ?_
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine Sim.bind (sim_whirLevels (next :: rest) (index + 1) _ _ _ (by simp [hws])
        (by simp [hrows]) ?_) fun _ _ _ _ _ ↦ trivial
      rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
        hws, hrows, Nat.sub_self]
      rfl

end Levels

/-! ## Root histories -/

/-- A root history has `rootLen` events. -/
theorem length_rootHistory (shape : Shape) (first : Level) (W₀ : Word) (point ood₁ ood₂ : List E)
    (value value₁ value₂ : E) (hpoint : point.length = shape.n) (hood₁ : ood₁.length = shape.n)
    (hood₂ : ood₂.length = shape.n) :
    (rootHistory shape first W₀ point ood₁ ood₂ value value₁ value₂).length = rootLen shape.n := by
  simp only [rootHistory, rootLen, List.length_cons, List.length_map, List.length_append,
    List.length_nil]
  omega

/-- The commitment of a root history. -/
theorem commits_rootHistory (shape : Shape) (first : Level) (W₀ : Word) (point ood₁ ood₂ : List E)
    (value value₁ value₂ : E) :
    commits (rootHistory shape first W₀ point ood₁ ood₂ value value₁ value₂) =
      [(first.logDomain, shape.lanes, W₀)] := by
  have h : ∀ l : List E, commits (l.map Ev.read) = [] := fun l ↦ by
    induction l with
    | nil => rfl
    | cons x l ih => exact ih
  rw [rootHistory, commits, h]

/-- **A root history names its statement**: root histories of points of equal lengths are equal
only for the same word, points and values. -/
theorem rootHistory_inj {shape : Shape} {first : Level} {W₀ W₀' : Word}
    {point ood₁ ood₂ point' ood₁' ood₂' : List E} {value value₁ value₂ value' value₁' value₂' : E}
    (hpoint : point.length = point'.length) (hood₁ : ood₁.length = ood₁'.length)
    (hood₂ : ood₂.length = ood₂'.length)
    (h : rootHistory shape first W₀ point ood₁ ood₂ value value₁ value₂ =
      rootHistory shape first W₀' point' ood₁' ood₂' value' value₁' value₂') :
    W₀ = W₀' ∧ point = point' ∧ ood₁ = ood₁' ∧ ood₂ = ood₂' ∧ value = value' ∧
      value₁ = value₁' ∧ value₂ = value₂' := by
  simp only [rootHistory, List.cons.injEq, Ev.commit.injEq, true_and] at h
  obtain ⟨hW, hl⟩ := h
  have hl' := List.map_injective_iff.mpr (fun _ _ h ↦ Ev.read.inj h) hl
  obtain ⟨h1, h2⟩ := List.append_inj hl' (by simp [hpoint, hood₁, hood₂])
  obtain ⟨h3, h4⟩ := List.append_inj h1 (by simp [hpoint, hood₁])
  obtain ⟨h5, h6⟩ := List.append_inj h3 hpoint
  simp only [List.cons.injEq, and_true] at h2
  exact ⟨hW, h5, h6, h4, h2.1, h2.2.1, h2.2.2⟩

/-! ## Histories at which the ghost opens -/

/-- A scalar read: a history that leads past it starts with it. -/
theorem after_read_inv {β : Type} {k : E → VerifierProgram β} {l : List Ev}
    {q : VerifierProgram β} (h : (VerifierProgram.read k).after l = some q)
    (hq : ∀ k', q ≠ .read k') : ∃ x l', l = Ev.read x :: l' ∧ (k x).after l' = some q := by
  cases l with
  | nil =>
    rw [after_nil, Option.some.injEq] at h
    exact absurd h.symm (hq _)
  | cons e es =>
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
    exact ⟨_, _, rfl, h⟩

/-- `n` scalars read: a history that leads past them starts with them. -/
theorem after_readScalars_bind_inv {β : Type} : ∀ (n : ℕ) (k : List E → VerifierProgram β)
    {l : List Ev} {q : VerifierProgram β}, ((readScalars n).bind k).after l = some q →
    (∀ k', q ≠ .read k') →
    ∃ xs l', xs.length = n ∧ l = xs.map Ev.read ++ l' ∧ (k xs).after l' = some q
  | 0, _, l, _, h, _ => ⟨[], l, rfl, rfl, h⟩
  | n + 1, k, l, q, h, hq => by
    change (VerifierProgram.read fun x ↦
      ((readScalars n).bind fun xs ↦ VerifierProgram.ret (x :: xs)).bind k).after l = some q at h
    obtain ⟨x, l₁, rfl, h₁⟩ := after_read_inv h hq
    rw [VerifierProgram.bind_assoc] at h₁
    obtain ⟨xs, l', hxs, rfl, h₂⟩ := after_readScalars_bind_inv n (fun xs ↦ k (x :: xs)) h₁ hq
    exact ⟨x :: xs, l', by simp [hxs], rfl, h₂⟩

/-- **A history at which the ghost program opens starts with a root history**, after which
`verifyWhirI` on its claims opens. -/
theorem inv_rootHistory_of_after_query (shape : Shape) (levels : List Level) (first : Level)
    (hfirst : levels.head? = some first) {h : List Ev} {i : ℕ} {ps : List ℕ}
    {k : List (List K) → VerifierProgram Bool}
    (ha : (pcsProgramOn shape levels).after h = some (.query i ps k)) :
    ∃ (W₀ : Word) (point ood₁ ood₂ : List E) (value value₁ value₂ : E) (l : List Ev)
      (k' : List (List K) → VerifierProgram (List (List E))),
      point.length = shape.n ∧ ood₁.length = shape.n ∧ ood₂.length = shape.n ∧
      h = rootHistory shape first W₀ point ood₁ ood₂ value value₁ value₂ ++ l ∧
      (verifyWhirI levels [(point, value), (ood₁, value₁), (ood₂, value₂)]).after l =
        some (.query i ps k') := by
  have hld : (levels.head?.map (·.logDomain)).getD 0 = first.logDomain := by
    rw [hfirst]
    rfl
  have hq : ∀ k', VerifierProgram.query i ps k ≠ .read k' := fun _ ↦ nofun
  rw [pcsProgramOn_eq, hld] at ha
  cases h with
  | nil =>
    rw [after_nil] at ha
    cases ha
  | cons e es =>
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha
    rename_i ht w W₀
    split at ha
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨point, l₁, hpoint, rfl, ha₁⟩ := after_readScalars_bind_inv _ _ ha hq
      obtain ⟨ood₁, l₂, hood₁, rfl, ha₂⟩ := after_readScalars_bind_inv _ _ ha₁ hq
      obtain ⟨ood₂, l₃, hood₂, rfl, ha₃⟩ := after_readScalars_bind_inv _ _ ha₂ hq
      obtain ⟨value, l₄, rfl, ha₄⟩ := after_read_inv ha₃ hq
      obtain ⟨value₁, l₅, rfl, ha₅⟩ := after_read_inv ha₄ hq
      obtain ⟨value₂, l, rfl, ha₆⟩ := after_read_inv ha₅ hq
      rcases after_bind_cases _ ha₆ with ⟨q, hq', he⟩ | ⟨a, l₁, l₂, -, -, hne, h2⟩
      · cases q with
        | query i' ps' k' =>
          simp only [VerifierProgram.bind, VerifierProgram.query.injEq] at he
          obtain ⟨rfl, rfl, -⟩ := he
          exact ⟨W₀, point, ood₁, ood₂, value, value₁, value₂, l, k', hpoint, hood₁, hood₂,
            by simp [rootHistory], hq'⟩
        | _ => simp [VerifierProgram.bind] at he
      · cases l₂ with
        | nil => exact absurd rfl hne
        | cons e es => cases e <;> simp [VerifierProgram.after] at h2
    · cases ha

/-- **leanPCS's completion keeps the width of the leaves the ghost program opens**, on the
levels of a shape with at least two levels. -/
theorem pcsCmp_length (shape : Shape) (levels : List Level) (first : Level)
    (hfirst : levels.head? = some first) (hlen : 2 ≤ levels.length) {h : List Ev} {i : ℕ}
    {ps : List ℕ} {k : List (List K) → VerifierProgram Bool}
    (ha : (pcsProgramOn shape levels).after h = some (.query i ps k)) {c : ℕ × ℕ × Word}
    (hc : (commits h)[i]? = some c) (x : ℕ) (leaf : List K) (hl : leaf.length = c.2.1) :
    (pcsCmp shape levels h x leaf).length = c.2.1 := by
  obtain ⟨W₀, point, ood₁, ood₂, value, value₁, value₂, l, k', hpoint, hood₁, hood₂, rfl, ha'⟩ :=
    inv_rootHistory_of_after_query shape levels first hfirst ha
  rw [pcsCmp_rootHistory_append shape levels first W₀ point ood₁ ood₂ value value₁ value₂ hpoint
    hood₁ hood₂ l, ← hl]
  refine Sim.length_completionAt l (sim_whirLevels levels 0 _ [shape.lanes] [shape.lanes] rfl rfl
    (by have : ¬ levels.length = 1 := by omega
        simp [this])) ha' x leaf ?_
  rw [commits_append, commits_rootHistory] at hc
  rw [hl, List.getD_eq_getElem?_getD]
  have : ([shape.lanes] ++ (commits l).map (·.2.1))[i]? = some c.2.1 := by
    rw [show [shape.lanes] ++ (commits l).map (·.2.1) =
      ([(first.logDomain, shape.lanes, W₀)] ++ commits l).map (·.2.1) by simp, List.getElem?_map,
      hc]
    rfl
  rw [this]
  rfl

end
end LeanPcs
