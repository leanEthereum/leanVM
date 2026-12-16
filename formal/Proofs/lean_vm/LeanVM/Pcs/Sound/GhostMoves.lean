module

public import LeanVM.Pcs.Sound.Ghost
public import LeanVM.Pcs.Params.Deployed
public import LeanVM.Protocol.EndToEnd.Sound.Moves
public import LeanVM.Protocol.Compile.Rom.Potential

/-!
# The moves of leanPCS's ghost program

What the random-oracle engine reads off the structure of the ghost program
(`LeanVM.Pcs.Sound.Ghost`), with no arithmetic.

* `moves_pcsProgramI`: its proofs of work have `Whir.queryGrindingBits` bits, and a challenge
  follows each (`Moves`, `LeanVM.Protocol.EndToEnd.Sound.Moves`).
* `rows_pcsProgramI`: every commitment carries rows that fit its leaves (`Rows`).
* `after_rootHistory_append`: past the root history of a statement, the ghost program is
  `verifyWhirI` on the statement's three claims; `inv_rootHistory_of_after_query`: a history at
  which the ghost opens starts with a root history.
* `reachable_of_after`: a history a program follows, with well-shaped words and no opening, is a
  run of it. `Spec.D_of_moves`: a run of prover moves keeps the doom of a specification.
-/

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.EndToEnd.Sound VerifierProgram

@[expose] public section

/-! ## Proofs of work and challenges -/

section Moves

variable {g : ℕ → Prop} {B : ℕ}

theorem moves_entryI (folds : ℕ) (claimOf : E → E) :
    Moves g False (fun _ ↦ True) (fun _ ↦ False) (entryI folds claimOf) :=
  Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
    Moves.seq' (moves_sumcheck _ _ _) fun _ _ ↦ Moves.ret trivial

/-- The out-of-domain point and the pad weights of a code switch: challenges. -/
theorem moves_oodSample (n m : ℕ) :
    Moves g False (fun _ ↦ True) (fun _ ↦ False)
      (sampleChallenges n >>= fun oodPoint ↦ sampleChallenges m >>= fun betas ↦
        VerifierProgram.ret (oodPoint, betas)) :=
  Moves.seq' (Moves.sampleN _) fun _ _ ↦ Moves.seq' (Moves.sampleN _) fun _ _ ↦ Moves.ret trivial

theorem moves_switchTail (hB : grindCap ≤ B) {A : Type} {Q : A → Prop} (index : ℕ)
    (level next : Level) (width : ℕ) (s : WhirState) (alphas : List E)
    (k : WhirState → List E → VerifierProgram A) (hq : level.queries ≠ 0)
    (hk : ∀ s' betas, Moves (· ≤ B) True Q (fun _ ↦ False) (k s' betas)) :
    Moves (· ≤ B) True Q (fun _ ↦ False) (switchTail index level next width s alphas k) :=
  Moves.seq' (Moves.commitP trivial _ _ _) fun _ _ ↦
    Moves.seq' (Moves.liftTrue (moves_oodSample _ _)) fun _ _ ↦
      Moves.seq' Moves.readE fun _ _ ↦
        Moves.seq (Moves.grindP fun _ ↦ le_of_le_grindCap hB le_rfl)
          (fun _ _ ↦ Moves.seq' (Moves.liftTrue (moves_sampleQueriesAux _ _ _)) fun _ _ ↦
            Moves.seq' Moves.sampleE fun _ _ ↦ Moves.seq' (Moves.queryP _ _) fun _ _ ↦ hk _ _)
          fun _ _ _ ↦ startsSample_sampleQueries hq _

theorem moves_baseTail (hB : grindCap ≤ B) (index : ℕ) (level : Level) (s : WhirState)
    (alphas : List E) (hq : level.queries ≠ 0) :
    Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False) (baseTail index level s alphas) :=
  Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
    Moves.seq' (Moves.readN _) fun _ _ ↦
      Moves.seq (Moves.grindP fun _ ↦ le_of_le_grindCap hB le_rfl)
        (fun _ _ ↦ Moves.seq' (Moves.liftTrue (moves_sampleQueriesAux _ _ _)) fun _ _ ↦
          Moves.seq' (Moves.liftTrue (moves_sumcheck _ _ _)) fun _ _ ↦
            Moves.seq' (Moves.require _) fun _ _ ↦ Moves.seq' (Moves.queryP _ _) fun _ _ ↦
              (Moves.require _).mono (fun _ h ↦ h) id (fun _ _ ↦ trivial) (fun _ h ↦ h))
        fun _ _ _ ↦ startsSample_sampleQueries hq _

/-- **The levels**: each level's query grind is followed by its first query sample. -/
theorem moves_whirLevelsI (hB : grindCap ≤ B) :
    ∀ (levels : List Level) (index : ℕ) (stateOf : E → WhirState),
      (∀ l ∈ levels, l.queries ≠ 0) →
      Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False) (whirLevelsI index levels stateOf)
  | [], _, _, _ => Moves.fail
  | [level], _, _, hq =>
    Moves.seq' (Moves.liftTrue (moves_entryI _ _)) fun _ _ ↦
      Moves.seq' (moves_baseTail hB _ _ _ _ (hq level List.mem_cons_self)) fun _ _ ↦
        Moves.ret trivial
  | level :: next :: rest, index, _, hq =>
    Moves.seq' (Moves.liftTrue (moves_entryI _ _)) fun _ _ ↦
      moves_switchTail hB _ _ _ _ _ _ _ (hq level List.mem_cons_self) fun _ _ ↦
        Moves.seq' (moves_whirLevelsI hB (next :: rest) (index + 1) _
          fun l hl ↦ hq l (List.mem_cons_of_mem _ hl)) fun _ _ ↦ Moves.ret trivial

theorem moves_rootReads (shape : Shape) (levels : List Level) :
    Moves g True (fun _ ↦ True) (fun _ ↦ False) (rootReads shape levels) :=
  Moves.seq' (Moves.commitP trivial _ _ _) fun _ _ ↦ Moves.seq' (Moves.readN _) fun _ _ ↦
    Moves.seq' (Moves.readN _) fun _ _ ↦ Moves.seq' (Moves.readN _) fun _ _ ↦
      Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦ Moves.pure trivial

theorem moves_pcsProgramOn (hB : grindCap ≤ B) (shape : Shape) (levels : List Level)
    (hq : ∀ l ∈ levels, l.queries ≠ 0) :
    Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False) (pcsProgramOn shape levels) :=
  Moves.seq' (moves_rootReads shape levels) fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦
    Moves.seq' (moves_whirLevelsI hB _ _ _ hq) fun _ _ ↦ Moves.ret trivial

end Moves

/-- A shape with levels is valid. -/
theorem valid_of_ladder {shape : Shape} {levels : List Level}
    (h : ladder shape.n shape.logInvRate = some levels) : shape.Valid := by
  by_contra hv
  have hn : ladder shape.n shape.logInvRate = none := by
    unfold ladder
    split
    · rename_i h
      exact absurd h hv
    · rfl
  rw [hn] at h
  cases h

/-- The levels a shape's ladder gives are its levels. -/
theorem levels_of_ladder {shape : Shape} {levels : List Level}
    (h : ladder shape.n shape.logInvRate = some levels) : levels = pcsLevels shape := by
  rw [pcsLevels, h]
  rfl

/-- The ghost program of a valid shape is the ghost on its levels. -/
theorem pcsProgramI_eq_on {shape : Shape} (hv : shape.Valid) :
    pcsProgramI shape = pcsProgramOn shape (pcsLevels shape) := by
  rw [pcsProgramI, (pcsLevels_facts hv).1]

/-- The ghost program of an invalid shape rejects. -/
theorem pcsProgramI_eq_fail {shape : Shape} (hv : ¬ shape.Valid) :
    pcsProgramI shape = VerifierProgram.fail := by
  unfold pcsProgramI
  split
  · rename_i levels hl
    exact absurd (valid_of_ladder hl) hv
  · rfl

/-- Every level of a valid shape queries. -/
theorem queries_ne_zero {shape : Shape} (hv : shape.Valid) :
    ∀ l ∈ pcsLevels shape, l.queries ≠ 0 := fun l hl ↦ by
  have := ((pcsLevels_facts hv).2.level_bounds l hl).2.2.1
  omega

/-- **The ghost program's moves**: every grind has at most `B ≥ Whir.queryGrindingBits` bits and
is followed by a challenge. -/
theorem moves_pcsProgramI {B : ℕ} (hB : grindCap ≤ B) (shape : Shape) :
    Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False) (pcsProgramI shape) := by
  by_cases hv : shape.Valid
  · rw [pcsProgramI_eq_on hv]
    exact moves_pcsProgramOn hB shape _ (queries_ne_zero hv)
  · rw [pcsProgramI_eq_fail hv]
    exact Moves.fail

/-! ## The rows of the commitments -/

theorem rows_switchTail {A : Type} {Q : A → Prop} (index : ℕ) (level next : Level) (width : ℕ)
    (s : WhirState) (alphas : List E) (k : WhirState → List E → VerifierProgram A)
    (hw : 3 * 2 ^ next.fold ≤ width) (hk : ∀ s' betas, Rows Q (k s' betas)) :
    Rows Q (switchTail index level next width s alphas k) :=
  Rows.bind (Rows.commitP hw) fun _ _ ↦
    Rows.bind (moves_oodSample _ _).rows fun _ _ ↦
      Rows.bind Moves.readE.rows fun _ _ ↦ Rows.bind (Rows.grindP _) fun _ _ ↦
        Rows.bind (moves_sampleQueriesAux _ _ _).rows fun _ _ ↦
          Rows.bind Moves.sampleE.rows fun _ _ ↦
            Rows.bind (Moves.queryP _ _).rows fun _ _ ↦ hk _ _

theorem rows_baseTail (index : ℕ) (level : Level) (s : WhirState) (alphas : List E) :
    Rows (fun _ ↦ True) (baseTail index level s alphas) :=
  Rows.bind Moves.readE.rows fun _ _ ↦ Rows.bind Moves.sampleE.rows fun _ _ ↦
    Rows.bind (Moves.readN _).rows fun _ _ ↦ Rows.bind (Rows.grindP _) fun _ _ ↦
      Rows.bind (moves_sampleQueriesAux _ _ _).rows fun _ _ ↦
        Rows.bind (moves_sumcheck _ _ _).rows fun _ _ ↦
          Rows.bind (Moves.require _).rows fun _ _ ↦
            Rows.bind (Moves.queryP _ _).rows fun _ _ ↦
              ((Moves.require _).mono (fun _ h ↦ h) id (fun _ _ ↦ trivial) (fun _ h ↦ h)).rows

/-- **The levels**: every commitment carries the lanes of a leaf, at most its width. -/
theorem rows_whirLevelsI : ∀ (levels : List Level) (index : ℕ) (stateOf : E → WhirState),
    Rows (fun _ ↦ True) (whirLevelsI index levels stateOf)
  | [], _, _ => trivial
  | [_], _, _ =>
    Rows.bind (moves_entryI _ _).rows fun _ _ ↦ Rows.bind (rows_baseTail _ _ _ _) fun _ _ ↦
      Rows.ret trivial
  | _ :: next :: rest, index, _ =>
    Rows.bind (moves_entryI _ _).rows fun _ _ ↦
      rows_switchTail _ _ _ _ _ _ _ (Nat.le_add_right _ _) fun _ _ ↦
        Rows.bind (rows_whirLevelsI (next :: rest) (index + 1) _) fun _ _ ↦ Rows.ret trivial

theorem rows_pcsProgramOn (shape : Shape) (levels : List Level) :
    Rows (fun _ ↦ True) (pcsProgramOn shape levels) :=
  Rows.bind (Rows.bind (Rows.commitP le_rfl) fun _ _ ↦
    Rows.bind (Moves.readN _).rows fun _ _ ↦ Rows.bind (Moves.readN _).rows fun _ _ ↦
      Rows.bind (Moves.readN _).rows fun _ _ ↦ Rows.bind Moves.readE.rows fun _ _ ↦
        Rows.bind Moves.readE.rows fun _ _ ↦ (Rows.ret trivial : Rows (fun _ ↦ True) _))
    fun _ _ ↦ Rows.bind Moves.readE.rows fun _ _ ↦
      Rows.bind (rows_whirLevelsI _ _ _) fun _ _ ↦ Rows.ret trivial

/-- **The ghost program's commitments carry rows that fit.** -/
theorem rows_pcsProgramI (shape : Shape) : Rows (fun _ ↦ True) (pcsProgramI shape) := by
  by_cases hv : shape.Valid
  · rw [pcsProgramI_eq_on hv]
    exact rows_pcsProgramOn shape _
  · rw [pcsProgramI_eq_fail hv]
    trivial

/-! ## Runs of prover moves -/

/-- A program after no event is itself. -/
theorem after_nil {α : Type} (p : VerifierProgram α) : p.after [] = some p := by
  cases p <;> rfl

/-- An event that is no opening, a commitment's word being well shaped. -/
def MoveOk : Ev → Prop
  | Ev.commit _ w word => WellShaped w word
  | Ev.query _ => False
  | _ => True

/-- **A history that a program follows, of well-shaped commitments and no opening, is a run of
it.** -/
theorem reachable_of_after {α : Type} {P : VerifierProgram α} :
    ∀ (h : List Ev) {q : VerifierProgram α}, P.after h = some q → (∀ e ∈ h, MoveOk e) →
      P.Reachable h := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intros; exact Reachable.nil
  | append_singleton l e ih =>
    intro q hq hm
    rw [VerifierProgram.after_append] at hq
    rcases hp : P.after l with _ | p
    · rw [hp] at hq
      cases hq
    · rw [hp, Option.bind_some] at hq
      have hl := ih hp fun e' he' ↦ hm e' (List.mem_append_left _ he')
      have he : MoveOk e := hm e (by simp)
      cases p <;> cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hq
      · exact Reachable.read _ hl hp
      · exact Reachable.sample _ hl hp
      · split at hq
        · rename_i hb
          subst hb
          exact Reachable.grind hl hp
        · cases hq
      · split at hq
        · rename_i hc
          obtain ⟨rfl, rfl⟩ := hc
          exact Reachable.commit _ hl hp he
        · cases hq
      · exact he.elim

/-- An event that is a prover move. -/
def IsMoveEv : Ev → Prop
  | Ev.sample _ => False
  | Ev.query _ => False
  | _ => True

/-- **A run of prover moves keeps the doom of a specification.** -/
theorem Spec.D_of_moves {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} {εmax L T : ENNReal} (S : Spec p Pre Post εmax L T)
    {h₀ l : List Ev} (hl : p.Reach h₀ l) (hm : ∀ e ∈ l, IsMoveEv e) (hD : S.D h₀ []) :
    S.D h₀ l := by
  induction hl with
  | nil => exact hD
  | read x hl ha ih => exact S.read x hl ha (ih fun e he ↦ hm e (List.mem_append_left _ he))
  | sample c _ _ _ => exact (hm (Ev.sample c) (by simp)).elim
  | grind hl ha ih => exact S.grind hl ha (ih fun e he ↦ hm e (List.mem_append_left _ he))
  | commit word hl ha hw ih =>
    exact S.commit word hl ha hw (ih fun e he ↦ hm e (List.mem_append_left _ he))
  | @query _ _ _ _ rows _ _ _ _ => exact (hm (Ev.query rows) (by simp)).elim

/-! ## The root history -/

/-- `n` scalars read, then the rest. -/
theorem after_readScalars_bind {β : Type} (k : List E → VerifierProgram β) :
    ∀ (xs : List E) (rest : List Ev),
      ((readScalars xs.length).bind k).after (xs.map Ev.read ++ rest) = (k xs).after rest
  | [], _ => rfl
  | x :: xs, rest => by
    rw [← after_readScalars_bind (fun xs' ↦ k (x :: xs')) xs rest]
    change (((readScalars xs.length).bind fun xs' ↦ VerifierProgram.ret (x :: xs')).bind k).after
      _ = _
    rw [VerifierProgram.bind_assoc]
    rfl

/-- `n` scalars read, then the rest. -/
theorem after_readScalars_bind' {β : Type} (k : List E → VerifierProgram β) {n : ℕ}
    (xs : List E) (hn : xs.length = n) (rest : List Ev) :
    ((readScalars n).bind k).after (xs.map Ev.read ++ rest) = (k xs).after rest := by
  subst hn
  exact after_readScalars_bind k xs rest

/-- The ghost of an opening, its statement's part in the open. -/
theorem pcsProgramOn_eq (shape : Shape) (levels : List Level) :
    pcsProgramOn shape levels =
      .commit ((levels.head?.map (·.logDomain)).getD 0) shape.lanes shape.lanes
        ((readScalars shape.n).bind fun point ↦ (readScalars shape.n).bind fun ood₁ ↦
          (readScalars shape.n).bind fun ood₂ ↦ .read fun value ↦ .read fun value₁ ↦
            .read fun value₂ ↦
              (verifyWhirI levels [(point, value), (ood₁, value₁), (ood₂, value₂)]).bind fun _ ↦
                .ret true) := by
  simp only [pcsProgramOn, rootReads, bind_eq, pure_eq, readCommitment, readScalar,
    VerifierProgram.bind, VerifierProgram.bind_assoc]

/-- A root history, its last scalar apart. -/
theorem rootHistory_eq_concat (shape : Shape) (first : Level) (W₀ : Word)
    (point ood₁ ood₂ : List E) (value value₁ value₂ : E) :
    rootHistory shape first W₀ point ood₁ ood₂ value value₁ value₂ =
      (Ev.commit first.logDomain shape.lanes W₀ ::
        (point ++ ood₁ ++ ood₂ ++ [value, value₁]).map Ev.read) ++ [Ev.read value₂] := by
  simp [rootHistory]

/-- **Past the root history of a statement, the ghost program is `verifyWhirI` on its three
claims.** -/
theorem after_rootHistory_append (shape : Shape) (levels : List Level) (first : Level)
    (hfirst : levels.head? = some first) (W₀ : Word) (point ood₁ ood₂ : List E)
    (value value₁ value₂ : E) (hpoint : point.length = shape.n) (hood₁ : ood₁.length = shape.n)
    (hood₂ : ood₂.length = shape.n) (rest : List Ev) :
    (pcsProgramOn shape levels).after
        (rootHistory shape first W₀ point ood₁ ood₂ value value₁ value₂ ++ rest) =
      ((verifyWhirI levels [(point, value), (ood₁, value₁), (ood₂, value₂)]).bind fun _ ↦
        VerifierProgram.ret true).after rest := by
  have hld : (levels.head?.map (·.logDomain)).getD 0 = first.logDomain := by
    rw [hfirst]
    rfl
  have hl : rootHistory shape first W₀ point ood₁ ood₂ value value₁ value₂ ++ rest =
      Ev.commit first.logDomain shape.lanes W₀ :: (point.map Ev.read ++ (ood₁.map Ev.read ++
        (ood₂.map Ev.read ++ (Ev.read value :: Ev.read value₁ :: Ev.read value₂ :: rest)))) := by
    simp [rootHistory]
  rw [pcsProgramOn_eq, hl, hld]
  simp only [VerifierProgram.after, and_self, ↓reduceIte]
  rw [after_readScalars_bind' _ point hpoint, after_readScalars_bind' _ ood₁ hood₁,
    after_readScalars_bind' _ ood₂ hood₂]
  rfl

/-- **A root history is a run of the ghost program**, for a well-shaped word. -/
theorem reachable_rootHistory (shape : Shape) (levels : List Level) (first : Level)
    (hfirst : levels.head? = some first) (W₀ : Word) (hW : WellShaped shape.lanes W₀)
    (point ood₁ ood₂ : List E) (value value₁ value₂ : E) (hpoint : point.length = shape.n)
    (hood₁ : ood₁.length = shape.n) (hood₂ : ood₂.length = shape.n) :
    (pcsProgramOn shape levels).Reachable
      (rootHistory shape first W₀ point ood₁ ood₂ value value₁ value₂) := by
  have ha := after_rootHistory_append shape levels first hfirst W₀ point ood₁ ood₂ value value₁
    value₂ hpoint hood₁ hood₂ []
  rw [List.append_nil, after_nil] at ha
  refine reachable_of_after _ ha fun e he ↦ ?_
  simp only [rootHistory, List.mem_cons, List.mem_map] at he
  rcases he with rfl | ⟨x, -, rfl⟩
  · exact hW
  · trivial

/-- The events of a root history are prover moves. -/
theorem isMoveEv_rootHistory (shape : Shape) (first : Level) (W₀ : Word)
    (point ood₁ ood₂ : List E) (value value₁ value₂ : E) :
    ∀ e ∈ rootHistory shape first W₀ point ood₁ ood₂ value value₁ value₂, IsMoveEv e := by
  intro e he
  simp only [rootHistory, List.mem_cons, List.mem_map] at he
  rcases he with rfl | ⟨x, -, rfl⟩ <;> trivial

end
end LeanPcs
