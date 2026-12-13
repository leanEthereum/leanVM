/-
  Guest.Functions.Whir.CRunBack

  The carried run read backwards through a bind and an option, and the fold rounds forward.
-/

module

public import Guest.Functions.Whir.CInvLast
public import Guest.Functions.Whir.Level
public import Guest.Functions.Whir.CInvLadder
public import Pcs.Verifier.Moves
public import Guest.Functions.Whir.CInvLevel
public import Guest.Functions.Whir.CInvRound
import Guest.Functions.Common.Run

/-!
## An accepting run of the stacked opening, level by level: what the completeness direction of  `open_stacked` takes from it.
-/

/-!
# The stacked opening, backwards

`LvsRun logN lane index levels s S R xs os w`: the levels `levels` from the Spec's state `s`, the
carried sponge state `S` (nothing waiting) and the roots `R`, read the words `xs` and the phases `os`
and return `w`: each level's fold rounds read `5·fold` words, every round passing (`RoundsOk`);
a non-final level then reads a `NextW` with `NextOk`, and the next level runs from its glued state,
sponge and roots; the final one reads a `FinW` with `FinOk` and returns its `wend`.

`whirLevelsOpen_inv`: an accepting run of `whirLevelsOpen` is a `LvsRun`. `whirOpen_inv`: an
accepting run of `whirOpen` is one, at the candidate's ladder; `whirOpen_honest`: at every
candidate (`ladderOk_of`, Whir/CInvLadder).

`NextW.osRec`: a non-final level's record (`OsRec`, `Whir/Level`); `NextW.glued_glued`: the
level glues `recGlued` of it.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.Functions.Tables (TSt runT TCar runT_of_runId runId_of_runT tcar_none)
open Common.Parameters Common.Transcript Iop Pcs.Parameters Pcs.Verifier Pcs.Whir.Sound
open Common

@[expose] public section

/-- A level's static facts the run needs: a positive rate within the windows' width, some queries. -/
def LvOk (logN : ℕ) (level : Whir.Level) : Prop :=
  1 ≤ level.logInvRate ∧ logN + level.logInvRate ≤ 128 ∧ 0 < level.queries

theorem LvOk.hP {logN g : ℕ} {level : Whir.Level} (h : LvOk logN level) :
    1 ≤ 128 / (logN - g + level.logInvRate) := by
  obtain ⟨h1, h2, -⟩ := h
  exact Nat.div_pos (by omega) (by omega)

/-- The Spec's state after a level's folds. -/
abbrev rsSt (level : Whir.Level) (s : WhirState) (S : KeccakState) (rw : List E) : WhirState :=
  (roundsSpec level.fold s S rw).1

/-- The level's fold rounds. -/
abbrev rsRounds (level : Whir.Level) (s : WhirState) (S : KeccakState) (rw : List E) : List FoldRound :=
  (roundsSpec level.fold s S rw).2

/-- The sponge after a level's folds. -/
abbrev rsF (level : Whir.Level) (S : KeccakState) (rw : List E) : Fs := ⟨roundsCap level.fold S rw, []⟩

/-- **The levels, read.** -/
def LvsRun (logN lane : ℕ) : ℕ → List Whir.Level → WhirState → KeccakState → List (Digest256 × ℕ × ℕ × ℕ) →
    List E → List (List Opening) → WhirEnd → Prop
  | _, [], _, _, _, _, _, _ => False
  | index, [level], s, S, R, xs, os, w =>
    ∃ (rw : List E) (W : FinW), rw.length = 5 * level.fold ∧ RoundsOk level.fold S rw ∧
      xs = rw ++ W.words ∧ os = [W.phase] ∧
      FinOk logN index level (rsSt level s S rw) (rsRounds level s S rw) (rsF level S rw) R W ∧
      w = W.wend logN lane level (rsSt level s S rw) (rsF level S rw)
  | index, level :: next :: rest, s, S, R, xs, os, w =>
    ∃ (rw : List E) (W : NextW) (xs' : List E) (os' : List (List Opening)),
      rw.length = 5 * level.fold ∧ RoundsOk level.fold S rw ∧
      xs = rw ++ W.words ++ xs' ∧ os = W.phase :: os' ∧
      NextOk logN index level (rsSt level s S rw) (rsF level S rw) R W ∧
      LvsRun logN lane (index + 1) (next :: rest)
        (W.glued logN index level (rsSt level s S rw) (rsF level S rw) (rsRounds level s S rw))
        (W.F3 (rsF level S rw) (logN - (rsSt level s S rw).alphas.length)
          (logN - (rsSt level s S rw).alphas.length + level.logInvRate) level.queries).squeeze.2.state
        (W.roots (logN - (rsSt level s S rw).alphas.length) next R) xs' os' w

theorem carries_state (S : KeccakState) : ∃ sp, (⟨S, []⟩ : Fs).Carries sp :=
  ⟨⟨S, [], none⟩, rfl, rfl, rfl⟩

theorem glued_alphas (s : WhirState) (lam : E) (mu : ℕ) (p : List E) (v : E) (qs : List ℕ) (ws : List E)
    (b : E) : (glueLevel s lam mu p v qs ws b).alphas = s.alphas := rfl

/-- **The levels, backwards.** -/
theorem whirLevelsOpen_inv (logN lane : ℕ) :
    ∀ (levels : List Whir.Level) (index : ℕ) (s : WhirState) (S : KeccakState) (xs : List E)
      (os : List (List Opening)) (R : List (Digest256 × ℕ × ℕ × ℕ)) (w : WhirEnd) (R' : List (Digest256 × ℕ × ℕ × ℕ))
      (F F' : Fs), F.Sim ⟨S, []⟩ → (∃ sp, F.Carries sp) → R.length = index + 1 →
      (∀ (i : ℕ) (root : Digest256) (height width row : ℕ),
        R[i]? = some (root, height, width, row) → row ≤ width) →
      (∀ l ∈ levels, LvOk logN l) → oodVarsPos (logN - s.alphas.length) levels = true →
      runTc (whirLevelsOpen logN lane index levels s) ⟨F, none, xs, os, R⟩ =
        some (w, ⟨F', none, [], [], R'⟩) →
      LvsRun logN lane index levels s S R xs os w
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [whirLevelsOpen, runTc] at h
  | [level], index, s, S, xs, os, R, w, R', F, F', hF, hc, hRl, hRow, hok, _, h => by
    rw [whirLevelsOpen_last] at h
    obtain ⟨p, st1, h1, h2⟩ := runTc_bind_some h
    obtain ⟨rw, xs1, hrl, hxs, hrok, ea, hsim, est⟩ := foldRounds_inv level.fold hF hc h1
    subst ea
    have hc1 : ∃ sp, st1.sponge.Carries sp := by
      obtain ⟨sp, hsp⟩ := runTc_carries h1 (by obtain ⟨sp, h⟩ := hc; exact ⟨sp, h⟩)
      rw [est] at hsp
      exact ⟨sp, tcar_none.mp hsp⟩
    rw [est] at h2
    have hl := hok level (by simp)
    obtain ⟨W, xs', orest, hxs1, hos, hfo, ea, -, est⟩ := levelLast_inv (G := rsF level S rw)
      hsim hc1 (hRow index) hl.hP hl.2.2 h2
    simp only [TSt.mk.injEq] at est
    obtain ⟨-, -, rfl, rfl, -⟩ := est
    exact ⟨rw, W, hrl, hrok, by rw [hxs, hxs1, List.append_nil], hos, hfo, ea⟩
  | level :: next :: rest, index, s, S, xs, os, R, w, R', F, F', hF, hc, hRl, hRow, hok, hv, h => by
    rw [whirLevelsOpen_next] at h
    obtain ⟨p, st1, h1, h2⟩ := runTc_bind_some h
    obtain ⟨rw, xs1, hrl, hxs, hrok, ea, hsim, est⟩ := foldRounds_inv level.fold hF hc h1
    subst ea
    have hc1 : ∃ sp, st1.sponge.Carries sp := by
      obtain ⟨sp, hsp⟩ := runTc_carries h1 (by obtain ⟨sp, h⟩ := hc; exact ⟨sp, h⟩)
      rw [est] at hsp
      exact ⟨sp, tcar_none.mp hsp⟩
    rw [est] at h2
    have hl := hok level (by simp)
    simp only [oodVarsPos, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hal := roundsSpec_alphas_length level.fold s S rw
    obtain ⟨s2, st2, h3, h4⟩ := runTc_bind_some h2
    obtain ⟨W, xs', orest, hxs1, hos, hnext, ea, hsim2, est⟩ := levelNext_inv (G := rsF level S rw)
      hsim hc1 (by omega) (hRow index) (by rw [hal]; omega) hl.hP hl.2.2 h3
    subst ea
    have hc2 : ∃ sp, st2.sponge.Carries sp := by
      obtain ⟨sp, hsp⟩ := runTc_carries h3 (by obtain ⟨sp, h⟩ := hc1; exact ⟨sp, h⟩)
      rw [est] at hsp
      exact ⟨sp, tcar_none.mp hsp⟩
    rw [est] at h4
    have ih := whirLevelsOpen_inv logN lane (next :: rest) (index + 1) _ _ xs' orest _ w R' _ F'
      hsim2 hc2 (by simp [NextW.roots, hRl])
      (fun i root height width row hi ↦ by
        simp only [NextW.roots] at hi
        by_cases hlt : i < R.length
        · rw [List.getElem?_append_left hlt] at hi
          exact hRow i _ _ _ _ hi
        · rw [List.getElem?_append_right (by omega)] at hi
          have hmem := List.mem_of_getElem? hi
          simp only [List.mem_singleton, Prod.mk.injEq] at hmem
          obtain ⟨-, -, rfl, rfl⟩ := hmem
          exact le_rfl)
      (fun l hl' ↦ hok l (List.mem_cons_of_mem _ hl'))
      (by rw [NextW.glued, glued_alphas, hal, show logN - (s.alphas.length + level.fold) =
        logN - s.alphas.length - level.fold by omega]; exact hv.2) h4
    exact ⟨rw, W, xs', orest, hrl, hrok, by rw [hxs, hxs1, List.append_assoc], hos, hnext, ih⟩

/-- `liftOption`, backwards. -/
theorem runTc_liftOption {α β : Type} {o : Option α} {f : α → VerifierProgram β} {st : TSt}
    {r : β × TSt} (h : runTc ((liftOption o).bind f) st = some r) :
    ∃ a, o = some a ∧ runTc (f a) st = some r := by
  cases o with
  | none =>
    change runTc VerifierProgram.fail st = some r at h
    simp [runTc] at h
  | some a => exact ⟨a, rfl, h⟩

/-- The candidate's levels' static facts. -/
def LadderOk (μ r : ℕ) : Prop := ∀ cfg, Whir.ladder μ r = some cfg → ∀ l ∈ cfg, LvOk μ l

/-- **Every candidate's levels' static facts.** -/
theorem ladderOk_of {μ r : ℕ} (h1 : 20 ≤ μ) (h2 : μ ≤ 30) (h3 : 1 ≤ r) (h4 : r ≤ 4) :
    LadderOk μ r := by
  intro cfg hcfg l hl
  have h := ladderRunOk_at h1 h2 h3 h4
  unfold ladderRunOk at h
  rw [hcfg] at h
  have h' := List.all_eq_true.mp h l hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
  exact ⟨h'.1.1, h'.1.2, h'.2⟩

/-- **An accepting run, level by level.** -/
theorem whirOpen_inv {μ r lanes : ℕ} {target : E} {S : KeccakState} {xs : List E}
    {os : List (List Opening)} {root : Digest256} {w : WhirEnd} {s' : Fs}
    {roots' : List (Digest256 × ℕ × ℕ × ℕ)} (hlad : LadderOk μ r) (hfin : ladderFinOk μ r = true)
    (hlanes : lanes ≤ 2 ^ Whir.initialFold)
    (h : RunsWith (whirOpen μ r target) ⟨S, []⟩ xs os [(root, stackRow μ r lanes)] w s' roots') :
    ∃ cfg, Whir.ladder μ r = some cfg ∧
      LvsRun μ ((cfg.head?.map (·.fold)).getD 0) 0 cfg ⟨target, [], []⟩ S
        [(root, stackRow μ r lanes)] xs os w := by
  obtain ⟨F'', -, e⟩ := runT_of_runsWith h (carries_state S) [] []
  simp only [List.append_nil] at e
  replace e : runTc _ _ = _ := (runTc_eq_runT _ _).trans e
  unfold whirOpen at e
  obtain ⟨cfg, hcfg, e⟩ := runTc_liftOption e
  simp only [ladderFinOk, hcfg, decide_eq_true_eq] at hfin
  refine ⟨cfg, hcfg, whirLevelsOpen_inv μ _ cfg 0 _ _ xs os _ w roots' _ F'' (Fs.Sim.refl _)
    (carries_state S) rfl
    (fun i root' height width row hi ↦ ?_) (hlad cfg hcfg) (by simpa using ladder_oodVarsPos hcfg) e⟩
  obtain ⟨rfl, hi⟩ : i = 0 ∧ (root, stackRow μ r lanes) = (root', height, width, row) := by
    rcases i with _ | i
    · exact ⟨rfl, by simpa using hi⟩
    · simp at hi
  obtain ⟨level, rest, rfl⟩ : ∃ level rest, cfg = level :: rest := by
    rcases cfg with _ | ⟨level, rest⟩
    · simp at hfin
    · exact ⟨level, rest, rfl⟩
  simp only [stackRow, stackShape, hcfg] at hi
  obtain ⟨-, -, rfl, rfl⟩ := hi
  simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hfin
  rw [hfin]
  exact hlanes

/-- **An accepting run, level by level**, at every candidate. -/
theorem whirOpen_honest {μ r lanes : ℕ} (h1 : 20 ≤ μ) (h2 : μ ≤ 30) (h3 : 1 ≤ r) (h4 : r ≤ 4)
    {target : E} {S : KeccakState} {xs : List E} {os : List (List Opening)} {root : Digest256}
    {w : WhirEnd} {s' : Fs} {roots' : List (Digest256 × ℕ × ℕ × ℕ)}
    (hlanes : lanes ≤ 2 ^ Whir.initialFold)
    (hrun : RunsWith (whirOpen μ r target) ⟨S, []⟩ xs os [(root, stackRow μ r lanes)] w s' roots') :
    ∃ cfg, Whir.ladder μ r = some cfg ∧
      LvsRun μ ((cfg.head?.map (·.fold)).getD 0) 0 cfg ⟨target, [], []⟩ S
        [(root, stackRow μ r lanes)] xs os w :=
  whirOpen_inv (ladderOk_of h1 h2 h3 h4) (ladderFinOk_at h1 h2 h3 h4) hlanes hrun

/-! ## The levels' records -/

/-- **A non-final level's record** (`OsRec`): `λ`, the folds before its claims, its message log,
its out-of-domain point, its positions, its queries' rows' folds, its high part. -/
def NextW.osRec (W : NextW) (logN index : ℕ) (level : Whir.Level) (s : WhirState) (F : Fs)
    (rounds : List FoldRound) : OsRec :=
  let mu := logN - s.alphas.length
  let d := mu + level.logInvRate
  let qs := W.qs F mu d level.queries
  ⟨W.lam F mu d level.queries, s.alphas.length, mu, W.ood F mu, qs,
    (List.range qs.length).map fun k ↦
      foldRow (specLanes index ((W.phase.map (·.leaf)).getD k [])) (K.ofBits (qs.getD k 0)) rounds,
    W.high⟩

/-- **A non-final level glues its record's claims.** -/
theorem NextW.glued_glued (W : NextW) (logN index : ℕ) (level : Whir.Level) (s : WhirState) (F : Fs)
    (rounds : List FoldRound) :
    (W.glued logN index level s F rounds).glued =
        s.glued ++ recGlued (W.osRec logN index level s F rounds) ∧
      (W.glued logN index level s F rounds).alphas = s.alphas := by
  simp only [NextW.glued, glueLevel]
  exact ⟨rfl, trivial⟩

end
end LeanVM.Guest.Functions.Whir

/-!
## An accepting run's levels as data: each level's round words and its message, nonces and  openings.
-/

/-!
# The run's levels as data

`LvD`: a level's honest data, its round words with a `NextW` (non-final) or a `FinW` (final).
`LvsRunD … ds`: `LvsRun` with the data `ds` named; `LvsRun.data`: every `LvsRun` has its data.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common.Transcript Pcs.Parameters Pcs.Verifier
open Common

@[expose] public section

/-- A level's honest data. -/
inductive LvD where
  | next (rw : List E) (W : NextW)
  | fin (rw : List E) (W : FinW)

/-- **`LvsRun` with its data named.** -/
def LvsRunD (logN lane : ℕ) : ℕ → List Whir.Level → WhirState → KeccakState → List (Digest256 × ℕ × ℕ × ℕ) →
    List E → List (List Opening) → WhirEnd → List LvD → Prop
  | index, [level], s, S, R, xs, os, w, [LvD.fin rw W] =>
    rw.length = 5 * level.fold ∧ RoundsOk level.fold S rw ∧
      xs = rw ++ W.words ∧ os = [W.phase] ∧
      FinOk logN index level (rsSt level s S rw) (rsRounds level s S rw) (rsF level S rw) R W ∧
      w = W.wend logN lane level (rsSt level s S rw) (rsF level S rw)
  | index, level :: next :: rest, s, S, R, xs, os, w, LvD.next rw W :: ds =>
    ∃ (xs' : List E) (os' : List (List Opening)),
      rw.length = 5 * level.fold ∧ RoundsOk level.fold S rw ∧
      xs = rw ++ W.words ++ xs' ∧ os = W.phase :: os' ∧
      NextOk logN index level (rsSt level s S rw) (rsF level S rw) R W ∧
      LvsRunD logN lane (index + 1) (next :: rest)
        (W.glued logN index level (rsSt level s S rw) (rsF level S rw) (rsRounds level s S rw))
        (W.F3 (rsF level S rw) (logN - (rsSt level s S rw).alphas.length)
          (logN - (rsSt level s S rw).alphas.length + level.logInvRate) level.queries).squeeze.2.state
        (W.roots (logN - (rsSt level s S rw).alphas.length) next R) xs' os' w ds
  | _, _, _, _, _, _, _, _, _ => False

/-- **Every `LvsRun` has its data.** -/
theorem LvsRun.data (logN lane : ℕ) : ∀ (levels : List Whir.Level) (index : ℕ) (s : WhirState)
    (S : KeccakState) (R : List (Digest256 × ℕ × ℕ × ℕ)) (xs : List E) (os : List (List Opening)) (w : WhirEnd),
    LvsRun logN lane index levels s S R xs os w → ∃ ds, LvsRunD logN lane index levels s S R xs os w ds
  | [], _, _, _, _, _, _, _, h => absurd h (by simp [LvsRun])
  | [_], _, _, _, _, _, _, _, h => by
    obtain ⟨rw, W, h⟩ := h
    exact ⟨[LvD.fin rw W], h⟩
  | _ :: next :: rest, _, _, _, _, _, _, _, h => by
    obtain ⟨rw, W, xs', os', h1, h2, h3, h4, h5, h6⟩ := h
    obtain ⟨ds, hd⟩ := LvsRun.data logN lane (next :: rest) _ _ _ _ _ _ _ h6
    exact ⟨LvD.next rw W :: ds, xs', os', h1, h2, h3, h4, h5, hd⟩

end
end LeanVM.Guest.Functions.Whir

/-!
# The carried run, and the fold rounds forward

* `rT_bind_some`, `rT_liftOption`: the carried run (`Tables.runT`) read backwards through a bind
  and `liftOption`.
* `foldRounds_run`: the fold rounds forward from `RoundsOk`.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier Pcs.Verifier
open LeanVM.Guest.Functions.Tables (TSt runT runT_bind)
open Common

@[expose] public section

variable {α : Type}

/-! ## The carried run, backwards -/

theorem rT_bind_some {β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β} {st : TSt}
    {r : β × TSt} (h : runT (p.bind f) st = some r) :
    ∃ a st1, runT p st = some (a, st1) ∧ runT (f a) st1 = some r := by
  rw [runT_bind] at h
  obtain ⟨⟨a, st1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨a, st1, h1, h2⟩

theorem rT_liftOption {β : Type} {o : Option α} {f : α → VerifierProgram β} {st : TSt}
    {r : β × TSt} (h : runT ((liftOption o).bind f) st = some r) :
    ∃ a, o = some a ∧ runT (f a) st = some r := by
  cases o with
  | none =>
    change runT VerifierProgram.fail st = some r at h
    simp [runT] at h
  | some a => exact ⟨a, rfl, h⟩

/-! ## The fold rounds -/

/-- **The fold rounds forward**, every round passing. -/
theorem foldRounds_run : ∀ (n : ℕ) (s : WhirState) (S : KeccakState) (ws : List E), ws.length = 5 * n →
    RoundsOk n S ws →
    RunsTo (foldRounds n s) ⟨S, []⟩ ws (roundsSpec n s S ws) ⟨roundsCap n S ws, []⟩
  | 0, s, S, ws, hl, _ => by
    obtain rfl : ws = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    exact runsTo_ret _ _
  | n + 1, s, S, ws, hl, hok => by
    obtain ⟨hg, hok'⟩ := hok
    obtain ⟨u0, w, c0, c1, n2, he⟩ : ∃ u0 w c0 c1 n2,
        ws.take 5 = [u0, w, c0, c1, n2] := by
      have : (ws.take 5).length = 5 := by simp; omega
      match ws.take 5, this with
      | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
    rw [he] at hg
    have h1 := opening_round_run s S u0 w c0 c1 n2 hg
    have ih := foldRounds_run n (roundSpec s S (ws.take 5)).1 (roundSponge S (ws.take 5)).state
      (ws.drop 5) (by simp; omega) hok'
    rw [he] at ih
    have h := h1.bind (f := fun x ↦ match x with
        | (s, round) => do
          let (s, rounds) ← foldRounds n s
          return (s, round :: rounds))
      (ih.bind (f := fun x ↦ match x with
        | (s', rounds) => (pure (s', (roundSpec s S [u0, w, c0, c1, n2]).2 :: rounds) :
          VerifierProgram (WhirState × List FoldRound))) (runsTo_ret _ _))
    refine RunsTo.of_eq h rfl ?_ ?_ ?_
    · rw [← he, List.append_nil, List.take_append_drop]
    · simp only [roundsSpec, he]
    · simp only [roundsCap, he]

end
end LeanVM.Guest.Functions.Whir
