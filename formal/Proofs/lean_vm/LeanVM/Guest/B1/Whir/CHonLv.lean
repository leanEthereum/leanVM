/-
  LeanVM.Guest.B1.Whir.CHonLv

  A level of the honest run in the guest's terms: its query grind's permutation, its squeezes,
  `λ`, its record, the guest's data of the level.
-/

module

public import LeanVM.Guest.B1.Whir.CRunBack
public import LeanVM.Guest.B1.Whir.CLevel
public import LeanVM.Guest.B1.Whir.FinishSound

/-!
## An accepting run's levels as an indexed list: each level's start and data, the step to the next.
-/

/-!
# The run's levels, indexed

`LvAt`: a level of the honest run, its Spec level, the Spec's state, the carried sponge state and the
roots at its start, the words and phases from it on, its data (`LvD`). `lvsAt`: the levels of a
`LvsRunD`, in order; `lvsAt_run`: their count, levels, start, each non-final level's step to the
next (`LvAt.NextStep`) and the final one's end (`LvAt.FinStep`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **A level of the honest run.** -/
structure LvAt where
  level : Whir.Level
  s : WhirState
  S : KeccakState
  R : List (Digest256 × ℕ × ℕ × ℕ)
  xs : List E
  os : List (List Opening)
  d : LvD
  /-- The level's index. -/
  ix : ℕ

instance : Inhabited LvAt := ⟨⟨⟨0, 0, 0⟩, ⟨0, [], []⟩, default, [], [], [], .fin [] ⟨[], 0, [], []⟩, 0⟩⟩

namespace LvAt

variable (L : LvAt) (logN : ℕ)

/-- The level's fold rounds' words. -/
def pairs : List (E × E) := match L.d with
  | .next pairs _ => pairs
  | .fin pairs _ => pairs

/-- The Spec's state after the level's folds. -/
abbrev s1 : WhirState := rsSt L.s L.S L.pairs

/-- The sponge after the level's folds. -/
abbrev F : Fs := rsF L.s L.S L.pairs

/-- The level's fold challenges. -/
abbrev alphas : List E := rsAlphas L.s L.S L.pairs

/-- The message log after the level's folds. -/
abbrev mu : ℕ := logN - L.s1.alphas.length

/-- The level's code's depth. -/
abbrev dp : ℕ := L.mu logN + L.level.logInvRate

/-- The level's positions. -/
def qs : List ℕ := match L.d with
  | .next _ W => W.qs L.F (L.mu logN) (L.dp logN) L.level.queries
  | .fin _ W => W.qs L.F (L.dp logN) L.level.queries

end LvAt

/-- **The levels of a run, in order.** -/
def lvsAt (logN : ℕ) : ℕ → List Whir.Level → WhirState → KeccakState → List (Digest256 × ℕ × ℕ × ℕ) → List E →
    List (List Opening) → List LvD → List LvAt
  | index, [level], s, S, R, xs, os, [LvD.fin pairs W] => [⟨level, s, S, R, xs, os, .fin pairs W, index⟩]
  | index, level :: next :: rest, s, S, R, xs, os, LvD.next pairs W :: ds =>
    ⟨level, s, S, R, xs, os, .next pairs W, index⟩ ::
      lvsAt logN (index + 1) (next :: rest)
        (W.glued logN index level (rsSt s S pairs) (rsF s S pairs) (rsAlphas s S pairs))
        (W.F3 (rsF s S pairs) (logN - (rsSt s S pairs).alphas.length)
          (logN - (rsSt s S pairs).alphas.length + level.logInvRate) level.queries).squeeze.2.state
        (W.roots (logN - (rsSt s S pairs).alphas.length) next R)
        (xs.drop ((tailWords pairs).length + W.words.length)) os.tail ds
  | _, _, _, _, _, _, _, _ => []

/-- **A non-final level's step**: its reads and checks, and the next level's start. -/
def LvAt.NextStep (logN index : ℕ) (L L' : LvAt) : Prop :=
  ∃ (pairs : List (E × E)) (W : NextW), L.d = .next pairs W ∧ pairs.length = L.level.fold ∧
    L.xs = tailWords pairs ++ W.words ++ L'.xs ∧ L.os = W.phase :: L'.os ∧
    NextOk logN index L.level (rsSt L.s L.S pairs) (rsF L.s L.S pairs) L.R W ∧
    L'.s = W.glued logN index L.level (rsSt L.s L.S pairs) (rsF L.s L.S pairs) (rsAlphas L.s L.S pairs) ∧
    L'.S = (W.F3 (rsF L.s L.S pairs) (logN - (rsSt L.s L.S pairs).alphas.length)
      (logN - (rsSt L.s L.S pairs).alphas.length + L.level.logInvRate)
      L.level.queries).squeeze.2.state ∧
    L'.R = W.roots (logN - (rsSt L.s L.S pairs).alphas.length) L'.level L.R

/-- **The final level's end.** -/
def LvAt.FinStep (logN lane index : ℕ) (L : LvAt) (w : WhirEnd) : Prop :=
  ∃ (pairs : List (E × E)) (W : FinW), L.d = .fin pairs W ∧ pairs.length = L.level.fold ∧
    L.xs = tailWords pairs ++ W.words ∧ L.os = [W.phase] ∧
    FinOk logN index L.level (rsSt L.s L.S pairs) (rsAlphas L.s L.S pairs) (rsF L.s L.S pairs) L.R W ∧
    w = W.wend logN lane L.level (rsSt L.s L.S pairs) (rsF L.s L.S pairs)

/-- What `lvsAt_run` gives. -/
structure LvsAtRun (logN lane index : ℕ) (levels : List Whir.Level) (s : WhirState) (S : KeccakState)
    (R : List (Digest256 × ℕ × ℕ × ℕ)) (xs : List E) (os : List (List Opening)) (w : WhirEnd)
    (L : List LvAt) : Prop where
  len : L.length = levels.length
  level : ∀ i < L.length, levels[i]? = some (L.getD i default).level
  start : 0 < L.length → (L.getD 0 default).s = s ∧ (L.getD 0 default).S = S ∧
    (L.getD 0 default).R = R ∧ (L.getD 0 default).xs = xs ∧ (L.getD 0 default).os = os
  next : ∀ i, i + 1 < L.length → LvAt.NextStep logN (index + i) (L.getD i default) (L.getD (i + 1) default)
  fin : 0 < L.length → LvAt.FinStep logN lane (index + (L.length - 1)) (L.getD (L.length - 1) default) w
  ix : ∀ i < L.length, (L.getD i default).ix = index + i

theorem drop_words {rw ws xs' : List E} : (rw ++ ws ++ xs').drop (rw.length + ws.length) = xs' :=
  List.drop_left' (by simp)

/-- **The levels of a run, indexed.** -/
theorem lvsAt_run (logN lane : ℕ) :
    ∀ (levels : List Whir.Level) (index : ℕ) (s : WhirState) (S : KeccakState)
      (R : List (Digest256 × ℕ × ℕ × ℕ)) (xs : List E) (os : List (List Opening)) (w : WhirEnd)
      (ds : List LvD), LvsRunD logN lane index levels s S R xs os w ds →
      LvsAtRun logN lane index levels s S R xs os w (lvsAt logN index levels s S R xs os ds)
  | [level], index, s, S, R, xs, os, w, [LvD.fin pairs W], hD => by
    obtain ⟨hrl, hxs, hos, hfin, hw⟩ := hD
    refine ⟨rfl, fun i h ↦ ?_, fun _ ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩, fun i h ↦ absurd h (by simp [lvsAt]),
      fun _ ↦ ⟨pairs, W, rfl, hrl, hxs, hos, by simpa [lvsAt] using hfin, hw⟩, fun i h ↦ ?_⟩
    · obtain rfl : i = 0 := by simp [lvsAt] at h; omega
      rfl
    · obtain rfl : i = 0 := by simp [lvsAt] at h; omega
      rfl
  | level :: next :: rest, index, s, S, R, xs, os, w, LvD.next pairs W :: ds, hD => by
    obtain ⟨xs', os', hrl, hxs, hos, hnext, hD'⟩ := hD
    have hxs' : xs.drop ((tailWords pairs).length + W.words.length) = xs' := by rw [hxs]; exact drop_words
    have hos' : os.tail = os' := by rw [hos]; rfl
    have ih := lvsAt_run logN lane (next :: rest) (index + 1) _ _ _ xs' os' w ds hD'
    rw [← hxs', ← hos'] at ih
    set L' := lvsAt logN (index + 1) (next :: rest)
      (W.glued logN index level (rsSt s S pairs) (rsF s S pairs) (rsAlphas s S pairs))
      (W.F3 (rsF s S pairs) (logN - (rsSt s S pairs).alphas.length)
        (logN - (rsSt s S pairs).alphas.length + level.logInvRate) level.queries).squeeze.2.state
      (W.roots (logN - (rsSt s S pairs).alphas.length) next R)
      (xs.drop ((tailWords pairs).length + W.words.length)) os.tail ds with hL'
    have e : lvsAt logN index (level :: next :: rest) s S R xs os (LvD.next pairs W :: ds) =
        ⟨level, s, S, R, xs, os, .next pairs W, index⟩ :: L' := rfl
    rw [e]
    have hl0 : 0 < L'.length := by rw [ih.len]; simp
    obtain ⟨s0, c0, r0, x0, o0⟩ := ih.start hl0
    refine ⟨by simp [ih.len], fun i h ↦ ?_, fun _ ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩, fun i h ↦ ?_, fun _ ↦ ?_,
      fun i h ↦ ?_⟩
    · rcases i with _ | i
      · rfl
      · simp only [List.getD_cons_succ, List.getElem?_cons_succ]
        exact ih.level i (by simp at h; omega)
    · rcases i with _ | i
      · simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ]
        have hl := ih.level 0 hl0
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hl
        refine ⟨pairs, W, rfl, hrl, ?_, ?_, hnext, s0, c0, ?_⟩
        · rw [x0, hxs', hxs]
        · rw [o0, hos', hos]
        · rw [r0, ← hl]
      · simp only [List.getD_cons_succ]
        have := ih.next i (by simp at h; omega)
        rwa [show index + 1 + i = index + (i + 1) by omega] at this
    · have := ih.fin hl0
      obtain ⟨n, hn⟩ : ∃ n, L'.length = n + 1 := ⟨L'.length - 1, by omega⟩
      rw [hn, Nat.add_sub_cancel] at this
      simp only [List.length_cons, hn, Nat.add_sub_cancel, List.getD_cons_succ]
      rwa [show index + 1 + n = index + (n + 1) by omega] at this
    · rcases i with _ | i
      · rfl
      · simp only [List.getD_cons_succ]
        rw [ih.ix i (by simp at h; omega)]
        omega
  | [], _, _, _, _, _, _, _, _, hD => by simp [LvsRunD] at hD
  | [_], _, _, _, _, _, _, _, [], hD => by simp [LvsRunD] at hD
  | [_], _, _, _, _, _, _, _, LvD.next _ _ :: _, hD => by simp [LvsRunD] at hD
  | [_], _, _, _, _, _, _, _, LvD.fin _ _ :: _ :: _, hD => by simp [LvsRunD] at hD
  | _ :: _ :: _, _, _, _, _, _, _, _, [], hD => by simp [LvsRunD] at hD
  | _ :: _ :: _, _, _, _, _, _, _, _, LvD.fin _ _ :: _, hD => by simp [LvsRunD] at hD

end
end LeanVM.Guest.B1.Whir

/-!
# A level, in the guest's terms

On a level `L : LvAt` of the honest run (`Whir/CHon`): the sponge's state after its folds `S1`, its
query grind's permutation `qS`, the sponge after its positions' squeezes `F3`, its samples `word j`
and the squeezes' states `sqS j`, `λ` (`0` at the final level), its phase, its record
(`OsRec`, `Whir/Level`), its non-final (`nw`) or final (`fw`) reads; the guest's data of the level
(`midW`, `finWD`) and its claim at the level's start, the Spec's less the deficit (`gcl`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

namespace LvAt

variable (L : LvAt) (logN : ℕ)

/-- The sponge's state after the level's folds. -/
def S1 : KeccakState := (tailRun L.pairs L.S L.s.claim).2.2

/-- The non-final level's reads (dummy at the final one). -/
def nw : NextW := match L.d with
  | .next _ W => W
  | .fin _ _ => ⟨0, 0, 0, 0, []⟩

/-- The final level's reads (dummy at a non-final one). -/
def fw : FinW := match L.d with
  | .fin _ W => W
  | .next _ _ => ⟨[], 0, [], []⟩

/-- The query grind's permutation. -/
def qS : KeccakState := match L.d with
  | .next _ W => W.qS L.F (L.mu logN)
  | .fin _ W => W.qS L.F

/-- The sponge after the positions' squeezes. -/
def F3 : Fs := match L.d with
  | .next _ W => W.F3 L.F (L.mu logN) (L.dp logN) L.level.queries
  | .fin _ W => W.F3 L.F (L.dp logN) L.level.queries

/-- Sample `j` of the positions. -/
def word (j : ℕ) : E := sqSample (challengeOf (L.qS logN)) (L.qS logN) j

/-- The sponge's state before sample `j ≥ 1`. -/
def sqS (j : ℕ) : KeccakState := sqStateD (L.qS logN) (j - 1)

/-- `λ`, `0` at the final level. -/
def lam : E := match L.d with
  | .next _ W => W.lam L.F (L.mu logN) (L.dp logN) L.level.queries
  | .fin _ _ => 0

/-- The level's phase of openings. -/
def phase : List Opening := match L.d with
  | .next _ W => W.phase
  | .fin _ W => W.phase

/-- The level's record (a default one at the final level). -/
def osRec : OsRec := match L.d with
  | .next _ W => W.osRec logN L.ix L.level L.s1 L.F L.alphas
  | .fin _ _ => default

/-- **The guest's data of a non-final level**: its words, the root's cells `r0, r1`, the
sponge's pointers those of `P` (the placement's). -/
def midW (r0 r1 : E) (P : MidW) : MidW :=
  { P with pairs := L.pairs, x0 := L.nw.x0, x1 := L.nw.x1, y0 := L.nw.y0, nq := L.nw.nq, r0 := r0, r1 := r1 }

/-- **The guest's data of the final level**: its words, the root's cells `r0, r1`, the
normalized polynomial's pointer `pH`, the sponge's pointers those of `P` (the placement's). -/
def finWD (r0 r1 pH : E) (P : FinWD) : FinWD :=
  { P with pairs := L.pairs, poly := L.fw.poly, nq := L.fw.nq, r0 := r0, r1 := r1, pH := pH }

/-- **The guest's claim at the level's start**: the Spec's plus the deficit of the records
`recs` before it. -/
def gcl (recs : List OsRec) : E := L.s.claim + recsDeficit recs L.s.alphas

end LvAt

/-- The records of the levels before `i`. -/
def lvsRecs (logN : ℕ) (Ls : List LvAt) (i : ℕ) : List OsRec := (Ls.take i).map (·.osRec logN)

theorem lvsRecs_succ {logN : ℕ} {Ls : List LvAt} {l : ℕ} (hl : l < Ls.length) :
    lvsRecs logN Ls (l + 1) = lvsRecs logN Ls l ++ [(Ls.getD l default).osRec logN] := by
  rw [lvsRecs, lvsRecs, List.take_add_one, List.map_append, List.getElem?_eq_getElem hl]
  simp [List.getElem?_eq_getElem hl]

end
end LeanVM.Guest.B1.Whir
