module

public import LeanVM.Pcs.Sound.Cert
public import LeanVM.Protocol.EndToEnd.Sound.Moves
public import LeanVM.Protocol.Compile.Rom.Potential

/-!
# The structure of leanPCS's verifier program

What the random-oracle engine (`romSound_logGen`) reads off the structure of `pcsProgramI`, with
no arithmetic.

* `moves_pcsProgramI`: every proof of work has at most `B ≥ grindCap` bits and a challenge
  follows it (`Moves`, `LeanVM.Protocol.EndToEnd.Sound.Moves`). The fold grinds of a valid shape's
  levels have at most `16` bits (`ladder_facts`), its query grinds `Whir.queryGrindingBits`.
* `rows_pcsProgramI`: every commitment carries rows that fit its leaves (`Rows`, `RowsFit`).
* `after_rootHistory_append`: past the root history of a statement, the program is the opening
  `verifyWhirG` on it.
* `reachable_of_after`: a history a program follows, of well-shaped commitments and no opening, is
  a run of it. `Spec.D_of_moves`: a run of prover moves keeps the doom of a specification.
* `pcsCert_bound_min`, `pcsCert_D_root`, `rooted_rootHistory`: the certificate's bound as the
  engine reads it, its doom at a root history, and the root history as a root of the program.
-/

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound LeanVM.Protocol.EndToEnd
  LeanVM.Protocol.EndToEnd.Sound VerifierProgram

@[expose] public section

/-! ## Proofs of work and challenges -/

section Moves

variable {B : ℕ}

/-- **The fold rounds**: a proof of work of `bits ≤ B` bits followed by the challenge. -/
theorem moves_foldRounds {bits : ℕ} (hb : bits ≤ B) :
    ∀ (n : ℕ) (claim : E),
      Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False) (foldRounds bits n claim)
  | 0, claim => by
    rw [foldRounds_zero]
    exact Moves.ret trivial
  | n + 1, claim => by
    rw [foldRounds_succ]
    exact Moves.seq' (Moves.liftTrue (moves_sumcheckRoundPoly _ _ _)) fun _ _ ↦
      Moves.seq (Moves.grindP fun _ ↦ hb)
        (fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
          Moves.seq' (moves_foldRounds hb n _) fun _ _ ↦ Moves.ret trivial)
        fun _ _ _ ↦ trivial

/-- **The rest of a level with a next one**: the query grind is followed by the query sample. -/
theorem moves_midTailC (hB : grindCap ≤ B) {A : Type} {Q : A → Prop} (logN index : ℕ)
    (level next : Whir.Level) (k : WhirState → VerifierProgram A) (s : WhirState)
    (alphas : List E) (hq : level.queries ≠ 0)
    (hk : ∀ s', Moves (· ≤ B) True Q (fun _ ↦ False) (k s')) :
    Moves (· ≤ B) True Q (fun _ ↦ False) (midTailC logN index level next k s alphas) :=
  Moves.seq' (Moves.commitP trivial _ _ _) fun _ _ ↦
    Moves.seq' (Moves.liftTrue (Moves.sampleN _)) fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦
      Moves.seq (Moves.grindP fun _ ↦ le_of_le_grindCap hB le_rfl)
        (fun _ _ ↦ Moves.seq' (Moves.liftTrue (moves_sampleQueriesAux _ _ _)) fun _ _ ↦
          Moves.seq' Moves.sampleE fun _ _ ↦ Moves.seq' (Moves.queryP _ _) fun _ _ ↦ hk _)
        fun _ _ _ ↦ startsSample_sampleQueries hq _

/-- **The last level after its fold rounds.** -/
theorem moves_finalTailG (hB : grindCap ≤ B) (logN laneFolds : ℕ) (eb : List E → E)
    (index : ℕ) (level : Whir.Level) (s : WhirState) (alphas : List E)
    (hq : level.queries ≠ 0) :
    Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False)
      (finalTailG logN laneFolds eb index level s alphas) := by
  simp only [finalTailG, bind_eq, VerifierProgram.bind_assoc]
  exact Moves.seq' (Moves.readN _) fun _ _ ↦
    Moves.seq (Moves.grindP fun _ ↦ le_of_le_grindCap hB le_rfl)
      (fun _ _ ↦ Moves.seq' (Moves.liftTrue (moves_sampleQueriesAux _ _ _)) fun _ _ ↦
        Moves.seq' (Moves.queryP _ _) fun _ _ ↦ Moves.seq' (Moves.require _) fun _ _ ↦
          Moves.seq' (Moves.liftTrue (moves_sumcheck _ _ _)) fun _ _ ↦
            Moves.seq' (Moves.require _) fun _ _ ↦ Moves.ret trivial)
      fun _ _ _ ↦ startsSample_sampleQueries hq _

/-- **The levels**: every proof of work is within `B`, and each query grind is followed by its
first query sample. -/
theorem moves_pcsLevelsG (hB : grindCap ≤ B) (logN laneFolds : ℕ) (eb : List E → E) :
    ∀ (index : ℕ) (levels : List Level) (s : WhirState),
      (∀ l ∈ levels, l.whir.queries ≠ 0 ∧ l.foldGrindingBits ≤ B) →
      Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False) (pcsLevelsG logN laneFolds eb index levels s)
  | _, [], _, _ => Moves.fail
  | _, [level], _, hl =>
    Moves.seq' (moves_foldRounds (hl level List.mem_cons_self).2 _ _) fun _ _ ↦
      Moves.seq' (moves_finalTailG hB _ _ _ _ _ _ _ (hl level List.mem_cons_self).1) fun _ _ ↦
        Moves.ret trivial
  | index, level :: next :: rest, _, hl =>
    Moves.seq' (moves_foldRounds (hl level List.mem_cons_self).2 _ _) fun _ _ ↦
      moves_midTailC hB _ _ _ _ _ _ _ (hl level List.mem_cons_self).1 fun _ ↦
        Moves.seq' (moves_pcsLevelsG hB logN laneFolds eb (index + 1) (next :: rest) _
          fun l h ↦ hl l (List.mem_cons_of_mem _ h)) fun _ _ ↦ Moves.ret trivial

/-- **The opening**: a challenge, then the levels. -/
theorem moves_verifyWhirG (hB : grindCap ≤ B) (levels : List Level) (n : ℕ) (point : List E)
    (value : E) (oodPoint : List E) (oodValue : E)
    (hl : ∀ l ∈ levels, l.whir.queries ≠ 0 ∧ l.foldGrindingBits ≤ B) :
    Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False)
      (verifyWhirG levels n point value oodPoint oodValue) :=
  Moves.seq' Moves.sampleE fun _ _ ↦ moves_pcsLevelsG hB _ _ _ _ _ _ hl

/-- **The statement's part.** -/
theorem moves_rootReads {g : ℕ → Prop} (shape : Shape) :
    Moves g True (fun _ ↦ True) (fun _ ↦ False) (rootReads shape) :=
  Moves.seq' (Moves.commitP trivial _ _ _) fun _ _ ↦ Moves.seq' (Moves.readN _) fun _ _ ↦
    Moves.seq' (Moves.readN _) fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦
      Moves.seq' Moves.readE fun _ _ ↦ Moves.pure trivial

/-- **The program on levels**, each of which queries and grinds at most `B` bits per fold. -/
theorem moves_pcsProgramOn (hB : grindCap ≤ B) (shape : Shape) (levels : List Level)
    (hl : ∀ l ∈ levels, l.whir.queries ≠ 0 ∧ l.foldGrindingBits ≤ B) :
    Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False) (pcsProgramOn shape levels) :=
  Moves.seq' (moves_rootReads shape) fun _ _ ↦
    Moves.seq' (moves_verifyWhirG hB _ _ _ _ _ _ hl) fun _ _ ↦ Moves.ret trivial

end Moves

/-- A shape with no valid levels has none. -/
theorem ladder_getD_of_not_valid {shape : Shape} (hv : ¬ shape.Valid) :
    (ladder shape.n shape.logInvRate).getD [] = [] := by
  cases hl : ladder shape.n shape.logInvRate with
  | none => rfl
  | some levels => exact absurd (valid_of_ladder hl) hv

/-- The levels of a valid shape each query and grind at most `16` bits per fold. -/
theorem levels_ok {shape : Shape} {levels : List Level}
    (hf : LadderFacts shape levels) {B : ℕ} (hB : 16 ≤ B) :
    ∀ l ∈ levels, l.whir.queries ≠ 0 ∧ l.foldGrindingBits ≤ B := fun l hl ↦ by
  have := hf.level_bounds l hl
  omega

/-- **The program's moves**: every proof of work has at most `B ≥ Whir.queryGrindingBits` bits,
and a challenge follows it. -/
theorem moves_pcsProgramI {B : ℕ} (hB : grindCap ≤ B) (shape : Shape) :
    Moves (· ≤ B) True (fun _ ↦ True) (fun _ ↦ False) (pcsProgramI shape) := by
  by_cases hv : shape.Valid
  · obtain ⟨levels, hc, hf⟩ := ladder_facts hv
    rw [← pcsProgramI_eq hc]
    exact moves_pcsProgramOn hB shape levels (levels_ok hf (by
      have : 16 ≤ grindCap := by decide
      omega))
  · unfold pcsProgramI
    rw [ladder_getD_of_not_valid hv]
    exact moves_pcsProgramOn hB shape [] (by simp)

/-! ## The rows of the commitments -/

/-- The fold rounds read no commitment. -/
theorem rows_foldRounds (bits : ℕ) :
    ∀ (n : ℕ) (claim : E), Rows (fun _ ↦ True) (foldRounds bits n claim)
  | 0, claim => by
    rw [foldRounds_zero]
    exact Rows.ret trivial
  | n + 1, claim => by
    rw [foldRounds_succ]
    exact Rows.bind (moves_sumcheckRoundPoly (g := G64) _ _ _).rows fun _ _ ↦
      Rows.bind (Rows.grindP _) fun _ _ ↦ Rows.bind Moves.sampleE.rows fun _ _ ↦
        Rows.bind (rows_foldRounds bits n _) fun _ _ ↦ Rows.ret trivial

/-- **The levels**: every commitment carries the lanes of a leaf, at most its width. -/
theorem rows_pcsLevelsG (logN laneFolds : ℕ) (eb : List E → E) :
    ∀ (index : ℕ) (levels : List Level) (s : WhirState),
      Rows (fun _ ↦ True) (pcsLevelsG logN laneFolds eb index levels s)
  | _, [], _ => trivial
  | index, [level], s =>
    Rows.bind (rows_foldRounds _ _ _) fun _ _ ↦ by
      simp only [finalTailG, bind_eq, VerifierProgram.bind_assoc]
      exact Rows.bind (Moves.readN _).rows fun _ _ ↦ Rows.bind (Rows.grindP _) fun _ _ ↦
        Rows.bind (moves_sampleQueriesAux (g := G64) _ _ _).rows fun _ _ ↦
          Rows.bind (Moves.queryP _ _).rows fun _ _ ↦ Rows.bind (Moves.require _).rows fun _ _ ↦
            Rows.bind (moves_sumcheck (g := G64) _ _ _).rows fun _ _ ↦
              Rows.bind (Moves.require _).rows fun _ _ ↦ Rows.ret trivial
  | index, level :: next :: rest, s =>
    Rows.bind (rows_foldRounds _ _ _) fun _ _ ↦
      Rows.bind (Rows.commitP le_rfl) fun _ _ ↦
        Rows.bind (Moves.sampleN _).rows fun _ _ ↦ Rows.bind Moves.readE.rows fun _ _ ↦
          Rows.bind (Rows.grindP _) fun _ _ ↦
            Rows.bind (moves_sampleQueriesAux (g := G64) _ _ _).rows fun _ _ ↦
              Rows.bind Moves.sampleE.rows fun _ _ ↦ Rows.bind (Moves.queryP _ _).rows fun _ _ ↦
                Rows.bind (rows_pcsLevelsG logN laneFolds eb (index + 1) (next :: rest) _)
                  fun _ _ ↦ Rows.ret trivial

/-- **The program's commitments carry rows that fit.** -/
theorem rows_pcsProgramOn (shape : Shape) (levels : List Level) :
    Rows (fun _ ↦ True) (pcsProgramOn shape levels) :=
  Rows.bind (Rows.bind (Rows.commitP le_rfl) fun _ _ ↦
    Rows.bind (Moves.readN _).rows fun _ _ ↦ Rows.bind (Moves.readN _).rows fun _ _ ↦
      Rows.bind Moves.readE.rows fun _ _ ↦ Rows.bind Moves.readE.rows fun _ _ ↦
        (Rows.ret trivial : Rows (fun _ ↦ True) _))
    fun _ _ ↦ Rows.bind (Rows.bind Moves.sampleE.rows fun _ _ ↦ rows_pcsLevelsG _ _ _ _ _ _)
      fun _ _ ↦ Rows.ret trivial

/-- **The program's commitments carry rows that fit.** -/
theorem rows_pcsProgramI (shape : Shape) : Rows (fun _ ↦ True) (pcsProgramI shape) :=
  rows_pcsProgramOn shape _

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
theorem _root_.LeanVM.Protocol.Compile.Spec.D_of_moves {α : Type} {p : VerifierProgram α}
    {Pre : List Ev → Prop} {Post : α → List Ev → Prop} {εmax L T : ENNReal}
    (S : Spec p Pre Post εmax L T) {h₀ l : List Ev} (hl : p.Reach h₀ l)
    (hm : ∀ e ∈ l, IsMoveEv e) (hD : S.D h₀ []) : S.D h₀ l := by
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

variable (shape : Shape)

/-- The program of an opening, its statement's part in the open. -/
theorem pcsProgramOn_eq (levels : List Level) :
    pcsProgramOn shape levels =
      .commit (rootHeight shape) (2 ^ laneBits) (2 ^ laneBits)
        ((readScalars shape.n).bind fun point ↦ (readScalars shape.n).bind fun oodPoint ↦
          .read fun value ↦ .read fun oodValue ↦
            (verifyWhirG levels shape.n point value oodPoint oodValue).bind fun _ ↦
              VerifierProgram.ret true) := by
  simp only [pcsProgramOn, rootReads, bind_eq, readCommitment, readScalar,
    VerifierProgram.bind, VerifierProgram.bind_assoc]

/-- A root history, its last scalar apart. -/
theorem rootHistory_eq_concat (W₀ : Word) (point oodPoint : List E) (value oodValue : E) :
    rootHistory shape W₀ point oodPoint value oodValue =
      (Ev.commit (rootHeight shape) (2 ^ laneBits) W₀ ::
        (point ++ oodPoint ++ [value]).map Ev.read) ++ [Ev.read oodValue] := by
  simp [rootHistory]

/-- **Past the root history of a statement, the program is the opening on it.** -/
theorem after_rootHistory_append (levels : List Level) (W₀ : Word) (point oodPoint : List E)
    (value oodValue : E) (hpoint : point.length = shape.n) (hood : oodPoint.length = shape.n)
    (rest : List Ev) :
    (pcsProgramOn shape levels).after (rootHistory shape W₀ point oodPoint value oodValue ++ rest) =
      ((verifyWhirG levels shape.n point value oodPoint oodValue).bind fun _ ↦
        VerifierProgram.ret true).after rest := by
  have hl : rootHistory shape W₀ point oodPoint value oodValue ++ rest =
      Ev.commit (rootHeight shape) (2 ^ laneBits) W₀ :: (point.map Ev.read ++
        (oodPoint.map Ev.read ++ (Ev.read value :: Ev.read oodValue :: rest))) := by
    simp [rootHistory]
  rw [pcsProgramOn_eq, hl]
  simp only [VerifierProgram.after, and_self, ↓reduceIte]
  rw [after_readScalars_bind' _ point hpoint, after_readScalars_bind' _ oodPoint hood]
  rfl

/-- **A root history is a run of the program**, for a well-shaped word. -/
theorem reachable_rootHistory (levels : List Level) (W₀ : Word)
    (hW : WellShaped (2 ^ laneBits) W₀) (point oodPoint : List E) (value oodValue : E)
    (hpoint : point.length = shape.n) (hood : oodPoint.length = shape.n) :
    (pcsProgramOn shape levels).Reachable
      (rootHistory shape W₀ point oodPoint value oodValue) := by
  have ha := after_rootHistory_append shape levels W₀ point oodPoint value oodValue hpoint hood []
  rw [List.append_nil, after_nil] at ha
  refine reachable_of_after _ ha fun e he ↦ ?_
  simp only [rootHistory, List.mem_cons, List.mem_map] at he
  rcases he with rfl | ⟨x, -, rfl⟩
  · exact hW
  · trivial

/-- The events of a root history are prover moves. -/
theorem isMoveEv_rootHistory (W₀ : Word) (point oodPoint : List E) (value oodValue : E) :
    ∀ e ∈ rootHistory shape W₀ point oodPoint value oodValue, IsMoveEv e := by
  intro e he
  simp only [rootHistory, List.mem_cons, List.mem_map] at he
  rcases he with rfl | ⟨x, -, rfl⟩ <;> trivial

/-! ## What the random-oracle engine asks of the program -/

variable {shape}

/-- A reachable history of the program ends with a grind of at most `64` bits. -/
theorem grindBits_le_of_reachable_pcs {h : List Ev} (hr : (pcsProgramI shape).Reachable h) :
    grindBits h ≤ 64 :=
  (moves_pcsProgramI (by decide) shape).grindBits_le hr

/-- **The certificate's bound, as the engine reads it**: with the grind's discount capped at `64`
bits. -/
theorem pcsCert_bound_min (hv : shape.Valid) (h : List Ev) :
    (2 : ENNReal)⁻¹ ^ min (grindBits h) 64 * (pcsCert shape hv).ε h ≤ pcsEps := by
  by_cases hr : (pcsProgramI shape).Reachable h
  · rw [min_eq_left (grindBits_le_of_reachable_pcs hr)]
    exact pcsCert_bound hv h
  · change (2 : ENNReal)⁻¹ ^ min (grindBits h) 64 * Spec.certε _ h ≤ pcsEps
    simp only [Spec.certε, hr, false_and, ↓reduceIte, mul_zero, zero_le]

/-- A consequence of a specification has its doom. -/
theorem mono_D {P : VerifierProgram Bool} {Pre Pre' : List Ev → Prop} {Post Post' : Bool → List Ev → Prop}
    {εmax εmax' L L' T T' : ENNReal} (S : Spec P Pre Post εmax L T) (hPre : ∀ h, Pre' h → Pre h)
    (hPost : ∀ a h, Post a h → Post' a h) (hε : εmax ≤ εmax') (hL : L ≤ L') (hT : T' ≤ T) :
    (S.mono hPre hPost hε hL hT).D = S.D := rfl

/-- A run of prover moves from the start keeps the doom of a certificate's specification. -/
theorem certD_of_moves {P : VerifierProgram Bool} {G : List Ev → Prop} {εmax L : ENNReal}
    (S : Spec P (fun _ ↦ False) (fun b h ↦ b = false ∨ G h) εmax L 0) {l : List Ev}
    (hS : S.D [] []) (hr : P.Reachable l) (hm : ∀ e ∈ l, IsMoveEv e) : S.toCertG.D l :=
  Spec.D_of_moves S (reach_nil_iff.2 hr) hm hS

/-- **Doom holds after the statement**, whatever it is: the root history of a well-shaped word
and points of `n` coordinates is doomed. -/
theorem pcsCert_D_root (hv : shape.Valid) (W₀ : Word) (hW : WellShaped (2 ^ laneBits) W₀)
    (point oodPoint : List E) (value oodValue : E) (hpoint : point.length = shape.n)
    (hood : oodPoint.length = shape.n) :
    (pcsCert shape hv).D (rootHistory shape W₀ point oodPoint value oodValue) := by
  have hr := reachable_rootHistory shape ((ladder shape.n shape.logInvRate).getD []) W₀ hW point
    oodPoint value oodValue hpoint hood
  refine certD_of_moves (pcsSpecF shape hv) ?_ hr
    (isMoveEv_rootHistory shape W₀ point oodPoint value oodValue)
  have hD : (pcsSpecF shape hv).D = (pcsSpec0 shape hv).D := mono_D _ _ _ _ _ _
  rw [hD]
  exact (pcsSpec0 shape hv).start_D [] rfl

/-- **A root history is a root of the program**: reachable, a boundary with no grind, and the
program after it is the opening on the levels of the shape's ladder. -/
theorem rooted_rootHistory (W₀ : Word) (hW : WellShaped (2 ^ laneBits) W₀)
    (point oodPoint : List E) (value oodValue : E) (hpoint : point.length = shape.n)
    (hood : oodPoint.length = shape.n) :
    (pcsProgramI shape).Reachable (rootHistory shape W₀ point oodPoint value oodValue) ∧
      Boundary (rootHistory shape W₀ point oodPoint value oodValue) ∧
      grindBits (rootHistory shape W₀ point oodPoint value oodValue) = 0 ∧
      (pcsProgramI shape).after (rootHistory shape W₀ point oodPoint value oodValue) =
        some ((verifyWhirG ((ladder shape.n shape.logInvRate).getD []) shape.n point value
          oodPoint oodValue).bind fun _ ↦ VerifierProgram.ret true) := by
  have hr := reachable_rootHistory shape ((ladder shape.n shape.logInvRate).getD []) W₀ hW point
    oodPoint value oodValue hpoint hood
  have ha := after_rootHistory_append shape ((ladder shape.n shape.logInvRate).getD []) W₀ point
    oodPoint value oodValue hpoint hood []
  rw [List.append_nil, after_nil] at ha
  refine ⟨hr, ?_, ?_, ha⟩
  · rw [rootHistory_eq_concat]
    exact Rom.boundary_append_read _ _
  · rw [rootHistory_eq_concat]
    exact Rom.grindBits_append_read _ _

/-- The rows of every commitment of the program fit its leaves. -/
theorem rowsFit_pcsProgramI : RowsFit (pcsProgramI shape) :=
  (rows_pcsProgramI shape).rowsFit

end
end LeanPcs
