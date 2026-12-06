module

public import LeanVM.Protocol.EndToEnd.Sound.Assemble
public import LeanVM.Protocol.Whir.Sound.Cut
public import LeanVM.Protocol.EndToEnd.Sound.Extractor
public import LeanVM.Protocol.Compile.Rom.Replay
public import LeanVM.Protocol.Verifier.Deferred
public import LeanVM.Protocol.Compile.Cost
import LeanVM.Protocol.EndToEnd.Sound.Runs
import LeanVM.Facts.Layout

/-!
# The verifier cut at the final polynomial

The extractor replays the verifier with its opening cut at the final polynomial. In order:

* the cut verifier (`leanVmProgramCut`);
* its run: wherever the full verifier's extracted run returns, the cut's returns the same value
  (`XCut`, `xcut_leanVmProgramG`), so its replay returns the ghost verifier's value
  (`replayU_cut`).
-/

namespace LeanVM.Protocol.EndToEnd.Sound

@[expose] public section

/-!
## The verifier, cut at the final polynomial

`leanVmProgramCut` is `leanVmProgramG` with the opening cut at the final polynomial
(`Whir.Sound.verifyStackedOpeningCut`): the extractor replays the cut, whose runs return the ghost
verifier's verdict and data (`xcut_leanVmProgramG`, below).
-/

section

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir.Sound

/-- `veBodyG` cut at the final polynomial. -/
def veBodyCut (ev : List K → List E → E → VerifierProgram Unit) (publicInput : Digest256)
    (layout : Verifier.Layout) (ρ : ℕ) : VerifierProgram WhirTrace := do
  commitStack layout.stackLog ρ layout.stackLanes
  let ood ← readOod layout.stackLog
  let (claims, keccakPoint, keccakSlices) ← frontProg ev layout publicInput
  let (ringTarget, ringWeight) ← ringSwitch keccakPoint keccakSlices
  verifyStackedOpeningCut layout.stackLog ρ
    (ringSwitchClaim layout ringTarget ringWeight :: claims.map (·.stackClaim layout) ++ [ood])

/-- `verifyExecutionClaimsG` cut at the final polynomial. -/
def verifyExecutionClaimsCut (ev : List K → List E → E → VerifierProgram Unit) (bytecode : List K)
    (pd : Digest256) : VerifierProgram ((Verifier.Layout × ℕ) × WhirTrace) :=
  (readAnnouncedSizes bytecode).bind fun a ↦ (veBodyCut ev pd a.1 a.2).bind fun tr ↦
    VerifierProgram.ret (a, tr)

/-- **The leanVM verifier cut at the final polynomial**, returning the verdict and the data. -/
def leanVmProgramCut (bytecode : List K) (pd : Digest256) :
    VerifierProgram (Bool × ((Verifier.Layout × ℕ) × WhirTrace)) :=
  (verifyExecutionClaimsCut computedBytecodeValue bytecode pd).bind fun d ↦
    VerifierProgram.ret (true, d)

end

/-!
## The cut verifier's run

`XCut H F p q`: wherever the extracted run of `p` (`xrun`, with the hash and permutation answers
`H`, `F`) returns a value, the extracted run of `q` from the same state and history returns it
too, with a history the first one extends by no commitment. It passes through a
common prefix program (`XCut.bind`) and a final return (`XCut.mapRet`), so the cut levels
(`xcut_whirLevelsGF`; the final level's rest opens rows but commits nothing, `NoCommitQ`) give
the cut verifier (`xcut_leanVmProgramG`).

`replayU_cut`: so the replay of the cut (`Rom.replayU`) on permutation answers agreeing with the
run's on its inputs returns the ghost verifier's value, at the extracted run's state, whose roots
hold the commitments of the ghost's whole history.
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.KeccakHash

variable (H : Bytes → Option Digest256) (F : KeccakState → Option KeccakState)

/-! ### Programs without commitments -/

/-- No commitment on any path (openings allowed). -/
def NoCommitQ {α : Type} : VerifierProgram α → Prop
  | .ret _ => True
  | .fail => True
  | .read k => ∀ x, NoCommitQ (k x)
  | .sample k => ∀ c, NoCommitQ (k c)
  | .grind _ k => NoCommitQ k
  | .commit _ _ _ _ => False
  | .query _ _ k => ∀ rows, NoCommitQ (k rows)

theorem NoCommitQ.bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : NoCommitQ p) (hf : ∀ a, NoCommitQ (f a)) : NoCommitQ (p.bind f) := by
  induction p with
  | ret a => exact hf a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun c ↦ ih c (hp c)
  | grind b k ih => exact ih hp
  | commit _ _ _ _ _ => exact hp.elim
  | query _ _ k ih => exact fun rows ↦ ih rows (hp rows)

/-- **A history along a program without commitments commits nothing.** -/
theorem NoCommitQ.commits_nil {α : Type} :
    ∀ {p : VerifierProgram α} {h : List Ev} {q : VerifierProgram α},
      NoCommitQ p → p.after h = some q → commits h = []
  | _, [], _, _, _ => rfl
  | .ret _, _ :: _, _, _, ha => by simp [VerifierProgram.after] at ha
  | .fail, _ :: _, _, _, ha => by simp [VerifierProgram.after] at ha
  | .read k, e :: es, _, hp, ha => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha
    exact NoCommitQ.commits_nil (h := es) (hp _) ha
  | .sample k, e :: es, _, hp, ha => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha
    exact NoCommitQ.commits_nil (h := es) (hp _) ha
  | .grind b k, e :: es, _, hp, ha => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha
    split at ha
    · exact NoCommitQ.commits_nil (p := k) (h := es) hp ha
    · simp at ha
  | .commit _ _ _ _, _, _, hp, _ => hp.elim
  | .query _ _ k, e :: es, _, hp, ha => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at ha
    exact NoCommitQ.commits_nil (h := es) (hp _) ha

theorem noCommitQ_readScalars : ∀ n, NoCommitQ (VerifierProgram.readScalars n)
  | 0 => trivial
  | n + 1 => by
    unfold VerifierProgram.readScalars
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    exact NoCommitQ.bind (fun _ ↦ trivial) fun _ ↦
      NoCommitQ.bind (noCommitQ_readScalars n) fun _ ↦ trivial

theorem noCommitQ_grindProofOfWork (b : ℕ) : NoCommitQ (VerifierProgram.grindProofOfWork b) := by
  unfold VerifierProgram.grindProofOfWork
  split <;> trivial

theorem noCommitQ_require (c : Prop) [Decidable c] : NoCommitQ (VerifierProgram.require c) := by
  unfold VerifierProgram.require
  split <;> trivial

theorem noCommitQ_sumcheck (claim : E) (count : ℕ) :
    ∀ eqs : List (Option E), NoCommitQ (sumcheck claim count eqs) := by
  intro eqs
  induction eqs generalizing claim with
  | nil => trivial
  | cons e eqs ih =>
    unfold sumcheck
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    refine NoCommitQ.bind ?_ fun _ ↦ NoCommitQ.bind (fun _ ↦ trivial) fun _ ↦
      NoCommitQ.bind (ih _) fun _ ↦ trivial
    cases e <;> unfold sumcheckRoundPoly <;> simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    · exact NoCommitQ.bind (fun _ ↦ trivial) fun _ ↦ NoCommitQ.bind (noCommitQ_readScalars _)
        fun _ ↦ NoCommitQ.bind (noCommitQ_grindProofOfWork _) fun _ ↦ trivial
    · exact NoCommitQ.bind (noCommitQ_readScalars _) fun _ ↦
        NoCommitQ.bind (noCommitQ_grindProofOfWork _) fun _ ↦ trivial

theorem noCommitQ_sampleQueriesAux (depth : ℕ) :
    ∀ (fuel remaining : ℕ), NoCommitQ (sampleQueriesAux depth fuel remaining)
  | 0, _ => trivial
  | fuel + 1, remaining => by
    unfold sampleQueriesAux
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    split
    · trivial
    · exact NoCommitQ.bind (fun _ ↦ trivial) fun _ ↦
        NoCommitQ.bind (noCommitQ_sampleQueriesAux depth fuel _) fun _ ↦ trivial

/-- **The rest of the final level commits nothing.** -/
theorem noCommitQ_finRest (logN laneFolds : ℕ) (eb : List E → E) (index : ℕ) (level : Whir.Level)
    (s : WhirState) (rounds : List FoldRound) (tr : WhirTrace) :
    NoCommitQ ((finRest logN laneFolds eb index level s rounds tr).bind fun _ ↦
      VerifierProgram.ret tr) := by
  refine NoCommitQ.bind ?_ fun _ ↦ trivial
  cases tr with
  | mid => trivial
  | final _ folded =>
    simp only [finRest, finalTailRest, VerifierProgram.bind_eq]
    exact NoCommitQ.bind (noCommitQ_grindProofOfWork _) fun _ ↦ NoCommitQ.bind
      (NoCommitQ.bind (noCommitQ_sampleQueriesAux _ _ _) fun _ ↦
        NoCommitQ.bind (fun _ ↦ trivial) fun _ ↦ noCommitQ_require _) fun _ ↦
      NoCommitQ.bind (noCommitQ_sumcheck _ _ _) fun _ ↦ noCommitQ_require _

/-! ### Returned values -/

/-- A program returns along a history only a value it may return. -/
theorem returns_of_after {α : Type} {a : α} : ∀ {p : VerifierProgram α} {l : List Ev},
    p.after l = some (.ret a) → VerifierProgram.Returns p a
  | _, [], h => by
    simp only [VerifierProgram.after, Option.some.injEq] at h
    subst h
    exact .ret a
  | .ret _, _ :: _, h => by simp [VerifierProgram.after] at h
  | .fail, _ :: _, h => by simp [VerifierProgram.after] at h
  | .read k, e :: es, h => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
    exact .read _ (returns_of_after h)
  | .sample k, e :: es, h => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
    exact .sample _ (returns_of_after h)
  | .grind b k, e :: es, h => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
    split at h
    · exact .grind _ (returns_of_after h)
    · simp at h
  | .commit ht w r k, e :: es, h => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
    split at h
    · exact .commit _ _ _ (returns_of_after h)
    · simp at h
  | .query i ps k, e :: es, h => by
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
    exact .query _ _ _ (returns_of_after h)

/-! ### The cut on runs -/

/-- **`q` cuts `p` on runs**: wherever `p`'s extracted run returns a value, `q`'s does, with a
history that `p`'s extends by no commitment. -/
def XCut {α : Type} (p q : VerifierProgram α) : Prop :=
  ∀ s h a s' hist, xrun H F p s h = some (a, s', hist) → ∃ s₁ h₁,
    xrun H F q s h = some (a, s₁, h₁) ∧ ∃ l, hist = h₁ ++ l ∧ commits l = []

variable {H F}

/-- Binding the same program before cut continuations cuts, the continuations at the values it
may return. -/
theorem XCut.bind {α β : Type} (p : VerifierProgram α) {f g : α → VerifierProgram β}
    (hfg : ∀ a, VerifierProgram.Returns p a → XCut H F (f a) (g a)) :
    XCut H F (p.bind f) (p.bind g) := by
  intro s h b s' hist hx
  rw [xrun_bind] at hx ⊢
  obtain ⟨r, hr, hf⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨l, -, ha, -⟩ := xrun_after H F _ _ _ hr
  obtain ⟨s₁, h₁, hg, hl⟩ := hfg r.1 (returns_of_after ha) _ _ _ _ _ hf
  exact ⟨s₁, h₁, by rw [hr, Option.bind_some, hg], hl⟩

theorem XCut.mapRet {α β : Type} {p q : VerifierProgram α} (hpq : XCut H F p q) (w : α → β) :
    XCut H F (p.bind fun a ↦ VerifierProgram.ret (w a)) (q.bind fun a ↦ VerifierProgram.ret (w a)) := by
  intro s h b s' hist hx
  rw [xrun_bind] at hx ⊢
  obtain ⟨r, hr, hf⟩ := Option.bind_eq_some_iff.mp hx
  simp only [xrun, Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl, -, rfl⟩ := hf
  obtain ⟨s₁, h₁, hq, hl⟩ := hpq _ _ _ _ _ hr
  exact ⟨s₁, h₁, by rw [hq, Option.bind_some]; rfl, hl⟩

/-- The full final step's run returns where the cut's does, with the same trace. -/
theorem xcut_fin (logN laneFolds : ℕ) (eb : List E → E) (index : ℕ) {level : Whir.Level}
    (s : WhirState) (rounds : List FoldRound) :
    XCut H F
      (finFull logN laneFolds eb index level s rounds) (finCut logN index level s rounds) := by
  intro st h a s' hist hx
  rw [finFull_eq, xrun_bind] at hx
  obtain ⟨r, hr, hf⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨l, hl, hafter, -⟩ := xrun_after H F _ _ _ hf
  have hr1 : r.1 = a := by
    have := hafter
    obtain ⟨u, m₁, m₂, -, -, hret⟩ := after_bind_ret this
    exact (after_ret_eq hret).2
  subst hr1
  exact ⟨r.2.1, r.2.2, hr, l, hl, (noCommitQ_finRest logN laneFolds eb index level s rounds
    r.1).commits_nil hafter⟩

/-- **The cut levels' run** returns where the full levels' does. -/
theorem xcut_whirLevelsGF (logN laneFolds : ℕ) (eb : List E → E) :
    ∀ (index : ℕ) (levels : List Whir.Level) (s : WhirState),
      XCut H F
        (whirLevelsGF logN (finFull logN laneFolds eb) index levels s)
        (whirLevelsGF logN (finCut logN) index levels s)
  | _, [], _ => fun _ _ _ _ _ hx ↦ by simp [whirLevelsGF, xrun] at hx
  | index, [level], s => by
    simp only [whirLevelsGF, VerifierProgram.bind_eq]
    exact XCut.bind _ fun r _ ↦ xcut_fin logN laneFolds eb index r.1 r.2
  | index, level :: next :: rest, s => by
    simp only [whirLevelsGF, VerifierProgram.bind_eq]
    refine XCut.bind _ fun r _ ↦ ?_
    rw [midTailC_eq_pre, midTailC_eq_pre]
    exact XCut.bind _ fun p _ ↦
      (xcut_whirLevelsGF logN laneFolds eb (index + 1) (next :: rest) p.2).mapRet
        (fun tr ↦ WhirTrace.mid r.2 p.1 tr)

theorem xcut_verifyStackedOpeningG (stackLog logInvRate : ℕ) (claims : List StackClaim) :
    XCut H F
      (verifyStackedOpeningG stackLog logInvRate claims)
      (verifyStackedOpeningCut stackLog logInvRate claims) := by
  refine XCut.bind _ fun _ _ ↦ XCut.bind _ fun c _ ↦ ?_
  unfold verifyWhirG verifyWhirCut
  simp only [VerifierProgram.bind_eq]
  refine XCut.bind _ fun config _ ↦ ?_
  rw [whirLevelsG_eq]
  exact xcut_whirLevelsGF _ _ _ _ _ _

theorem xcut_veBodyG (ev : List K → List E → E → VerifierProgram Unit) (publicInput : Digest256)
    (layout : Verifier.Layout) (ρ : ℕ) :
    XCut H F (veBodyG ev publicInput layout ρ)
      (veBodyCut ev publicInput layout ρ) := by
  unfold veBodyG veBodyCut
  simp only [VerifierProgram.bind_eq]
  refine XCut.bind _ fun _ _ ↦ XCut.bind _ fun ood _ ↦ XCut.bind _ fun r _ ↦ ?_
  obtain ⟨cl, kp, ks⟩ := r
  refine XCut.bind _ fun y _ ↦ ?_
  obtain ⟨t, w⟩ := y
  exact xcut_verifyStackedOpeningG _ _ _

/-- **The cut verifier's run** returns where the ghost verifier's does. -/
theorem xcut_leanVmProgramG (bytecode : List K) (pd : Digest256) :
    XCut H F (leanVmProgramG bytecode pd) (leanVmProgramCut bytecode pd) :=
  (XCut.bind _ fun (a : Verifier.Layout × ℕ) _ ↦ (xcut_veBodyG _ pd a.1 a.2).mapRet
    (fun tr ↦ (a, tr))).mapRet (fun d ↦ (true, d))

/-! ### The rows of the cut verifier's commitments -/

/-- A level with a next one: its commitment carries whole leaves. -/
theorem rows_midTailC {α : Type} {Q : α → Prop} (logN index : ℕ) (level next : Whir.Level)
    {k : List E → WhirState → VerifierProgram α} (hk : ∀ high s', Rows Q (k high s'))
    (s : WhirState) (rounds : List FoldRound) :
    Rows Q (midTailC logN index level next k s rounds) :=
  Rows.bind (Rows.commitP le_rfl) fun _ _ ↦
    Rows.bind (Moves.rows (Moves.readN _)) fun _ _ ↦
      Rows.bind (Rows.grindP _) fun _ _ ↦
        Rows.bind (Moves.rows (Moves.sampleN _)) fun _ _ ↦
          Rows.bind (Moves.rows Moves.readE) fun _ _ ↦
            Rows.bind (Rows.grindP _) fun _ _ ↦
              Rows.bind (Moves.rows (moves_sampleQueriesAux _ _ _)) fun _ _ ↦
                Rows.bind (Moves.rows Moves.sampleE) fun _ _ ↦
                  Rows.bind (Moves.rows (Moves.queryP _ _)) fun _ _ ↦ hk _ _

/-- The cut levels: every level's commitment carries whole leaves. -/
theorem rows_whirLevelsCut (logN : ℕ) :
    ∀ (index : ℕ) (levels : List Whir.Level) (s : WhirState),
      Rows (fun _ ↦ True) (whirLevelsGF logN (finCut logN) index levels s)
  | _, [], _ => trivial
  | _, [level], s =>
    Rows.bind (Moves.rows (moves_foldRounds level.fold s)) fun _ _ ↦
      Rows.bind (Moves.rows (Moves.readN _)) fun _ _ ↦ Rows.ret trivial
  | index, level :: next :: rest, s =>
    Rows.bind (Moves.rows (moves_foldRounds level.fold s)) fun r _ ↦
      rows_midTailC logN index level next (fun _ s' ↦
        Rows.bind (rows_whirLevelsCut logN (index + 1) (next :: rest) s') fun _ _ ↦
          Rows.ret trivial) r.1 r.2

theorem rows_verifyStackedOpeningCut (stackLog logInvRate : ℕ) (claims : List StackClaim) :
    Rows (fun _ ↦ True) (verifyStackedOpeningCut stackLog logInvRate claims) :=
  Rows.bind (Moves.rows (Moves.require _)) fun _ _ ↦
    Rows.bind (Moves.rows Moves.sampleE) fun _ _ ↦
      Rows.bind (Moves.rows (Moves.liftOption _)) fun _ _ ↦ rows_whirLevelsCut _ _ _ _

-- `Rows` and `Moves` are kept folded: unfolding them on the program would run the phases.
attribute [local irreducible] Rows Moves in
theorem rows_veBodyCut (pd : Digest256) {layout : Verifier.Layout} (ρ : ℕ)
    (h0 : layout.stackLog ≠ 0) (hl : layout.stackLanes ≤ 2 ^ Whir.initialFold) :
    Rows (fun _ ↦ True) (veBodyCut computedBytecodeValue pd layout ρ) := by
  refine Rows.bind (rows_commitStack _ _ hl) fun _ _ ↦
    Rows.bind (Moves.rows (moves_readOod_le (B := 64) (by decide) h0)) fun _ _ ↦
      Rows.bind (Moves.rows (moves_frontProg moves_computedBytecodeValue layout pd)) fun r _ ↦ ?_
  obtain ⟨cl, kp, ks⟩ := r
  refine Rows.bind (Moves.rows (moves_ringSwitch kp ks)) fun y _ ↦ ?_
  obtain ⟨t, w⟩ := y
  exact rows_verifyStackedOpeningCut _ _ _

attribute [local irreducible] Rows Moves in
/-- **The rows of the cut verifier's commitments fit their leaves.** -/
theorem rowsFit_leanVmProgramCut (bytecode : List K) (pd : Digest256) :
    RowsFit (leanVmProgramCut bytecode pd) := by
  have hbody : Rows (fun _ ↦ True)
      (verifyExecutionClaimsCut computedBytecodeValue bytecode pd) := by
    refine Rows.bind (Moves.rows (moves_readSizes_le bytecode)) fun a ha ↦ ?_
    obtain ⟨hmin, -, logMemory, tableRows, hbuild⟩ := ha
    have h0 : a.1.stackLog ≠ 0 := by
      have : Whir.minLogStack ≤ a.1.stackLog := hmin
      simp only [Whir.minLogStack] at this
      omega
    exact Rows.bind (rows_veBodyCut pd a.2 h0 (buildLayout_stackLanes_le hbuild)) fun _ _ ↦
      Rows.ret trivial
  exact (Rows.bind (Q' := fun _ ↦ True) hbody fun _ _ ↦ Rows.ret trivial).rowsFit

/-! ### The replay of the cut -/

/-- **Where the extracted run of `p.bind g` returns, so does `p.bind f`'s**, every `g a` being
`f a` or never returning. -/
theorem xrun_of_bind_neverRet {α β : Type} {p : VerifierProgram α} {f g : α → VerifierProgram β}
    (hfg : ∀ a, g a = f a ∨ (g a).NeverRet) {s : VerifierProgramState} {h : List Ev} {b : β}
    {s' : VerifierProgramState} {hist : List Ev}
    (hx : xrun H F (p.bind g) s h = some (b, s', hist)) :
    xrun H F (p.bind f) s h = some (b, s', hist) := by
  rw [xrun_bind] at hx ⊢
  obtain ⟨r, hr, hg⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨l, -, hl, -⟩ := xrun_after H F _ _ _ hg
  rcases hfg r.1 with he | hn
  · rw [hr, Option.bind_some, ← he, hg]
  · exact absurd hl (hn l b)

/-- An accepting extracted run of the verifier is one of the ghost verifier, with its data. -/
theorem xrun_leanVmProgramG {bytecode : List K} {pd : Digest256} {s : VerifierProgramState}
    {h : List Ev} {s' : VerifierProgramState} {hist : List Ev}
    (hx : xrun H F (leanVmVerifierProgram bytecode pd) s h = some (true, s', hist)) :
    ∃ d, xrun H F (leanVmProgramG bytecode pd) s h = some ((true, d), s', hist) := by
  rw [leanVmVerifierProgram_eq] at hx
  have hx' := xrun_of_bind_neverRet (leanVmVerifierProgram_cont pd) hx
  rw [← leanVmProgramG_eq, xrun_bind] at hx'
  obtain ⟨⟨⟨b, d⟩, s₁, h₁⟩, hr, hf⟩ := Option.bind_eq_some_iff.mp hx'
  simp only [xrun, Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl, rfl⟩ := hf
  exact ⟨d, hr⟩

/-- **The replay of the cut returns the ghost verifier's value**: where the ghost verifier's
extracted run returns, the cut's returns the same value, and so does the replay of the cut on
permutation answers agreeing with `F` on its inputs, at the cut run's state; that state's roots
hold the commitments of the ghost's whole history. -/
theorem replayU_cut {F' : KeccakState → Option KeccakState} {bytecode : List K} {pd : Digest256}
    {s : VerifierProgramState} {h : List Ev} {a : Bool × ((Verifier.Layout × ℕ) × WhirTrace)}
    {s' : VerifierProgramState} {hist : List Ev}
    (hx : xrun H F (leanVmProgramG bytecode pd) s h = some (a, s', hist))
    (hR : RootsInv H s.roots h)
    (hF : ∀ x ∈ replayIn F (leanVmProgramCut bytecode pd) s, F' x = F x) :
    ∃ s₁ h₁, xrun H F (leanVmProgramCut bytecode pd) s h = some (a, s₁, h₁) ∧
      replayU F' (leanVmProgramCut bytecode pd) s = some (a, { s₁ with read := s.read }) ∧
      RootsInv H s₁.roots hist := by
  obtain ⟨s₁, h₁, hc, l, rfl, hl⟩ := xcut_leanVmProgramG bytecode pd s h a s' hist hx
  have hR₁ := xrun_rootsInv H F _ _ _ (rowsFit_leanVmProgramCut bytecode pd) hR hc
  refine ⟨s₁, h₁, hc, ?_, ?_, hR₁.fit⟩
  · rw [replayU_congr _ _ hF]
    exact replayU_of_xrun H F _ _ _ hc
  · rw [commits_append, hl, List.append_nil]
    exact hR₁.commits_eq

end

end

end LeanVM.Protocol.EndToEnd.Sound
