/-
  LeanVM.Guest.B1.Opening.FoldAlg

  The algebra of a query's fold and of the final check: the Spec's `foldRow` at a point of `E`,
  the guest's fold round by round, and `novel_eval`'s tree.
-/

module

public import Statement.Verifier.Whir
import Common.FieldLaws
import Mathlib.Tactic.Positivity

/-!
# A query's fold, algebraically

`foldRow` (`Statement/Verifier/Whir.lean`) folds adjacent lanes `(f, g)` to `g + t·f`,
`t = α + β·x`. The guest (`opening_query`) folds the same way round by round, so its round `j`'s
outputs are the Spec's lanes after `j + 1` rounds, and its last lane is the Spec's
(`guestFold_eq`, `guestFold_value`).

`novel_eval` folds the coefficients the lowest bit first (`nvPair`, `nvTree`, `novelSum`); the
unnormalized subspace chain is `wsChain`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The Spec's fold at a point of `E` -/

/-- `foldLanes` at a point of `E`. -/
def foldLanesE (x : E) (r : FoldRound) : List E → List E
  | f :: g :: rest => (g + (r.alpha + r.beta * x) * f) :: foldLanesE x r rest
  | _ => []

/-- `foldRow` at a point of `E`. -/
def foldRowE (values : List E) (x : E) (rounds : List FoldRound) : E :=
  (rounds.foldl (fun values round ↦ foldLanesE x round values) values).headD 0

theorem foldLanes_eq (x : K) (r : FoldRound) :
    ∀ l : List E, foldLanes x r l = foldLanesE (ofK x) r l
  | f :: g :: rest => by rw [foldLanes, foldLanesE, foldLanes_eq x r rest]
  | [] => rfl
  | [_] => rfl

theorem foldRow_eq (values : List E) (x : K) (rounds : List FoldRound) :
    foldRow values x rounds = foldRowE values (ofK x) rounds := by
  simp only [foldRow, foldRowE, foldLanes_eq]

theorem length_foldLanesE (x : E) (r : FoldRound) :
    ∀ l : List E, (foldLanesE x r l).length = l.length / 2
  | f :: g :: rest => by
    rw [foldLanesE, List.length_cons, length_foldLanesE x r rest]
    simp only [List.length_cons]
    omega
  | [] => rfl
  | [_] => by simp [foldLanesE]

theorem getD_foldLanesE (x : E) (r : FoldRound) :
    ∀ (l : List E) (m : ℕ), 2 * m + 1 < l.length →
      (foldLanesE x r l).getD m 0 =
        l.getD (2 * m + 1) 0 + (r.alpha + r.beta * x) * l.getD (2 * m) 0
  | f :: g :: rest, 0, _ => by simp [foldLanesE]
  | f :: g :: rest, m + 1, h => by
    rw [foldLanesE, List.getD_cons_succ, getD_foldLanesE x r rest m (by simp at h; omega)]
    simp only [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, List.getD_cons_succ]
  | [], _, h => by simp at h
  | [_], _, h => by simp at h

/-- The lanes after the first `j` rounds. -/
def lanesAt (x : E) (rounds : List FoldRound) (l : List E) (j : ℕ) : List E :=
  (rounds.take j).foldl (fun values round ↦ foldLanesE x round values) l

theorem lanesAt_succ (x : E) (rounds : List FoldRound) (l : List E) {j : ℕ} (hj : j < rounds.length) :
    lanesAt x rounds l (j + 1) = foldLanesE x (rounds.getD j ⟨0, 0⟩) (lanesAt x rounds l j) := by
  rw [lanesAt, lanesAt, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj, Option.getD_some]

theorem length_lanesAt (x : E) (rounds : List FoldRound) (l : List E) {n : ℕ}
    (hl : l.length = 2 ^ n) : ∀ j ≤ rounds.length, (lanesAt x rounds l j).length = 2 ^ n / 2 ^ j
  | 0, _ => by simp [lanesAt, hl]
  | j + 1, hj => by
    rw [lanesAt_succ x rounds l (by omega), length_foldLanesE, length_lanesAt x rounds l hl j (by omega),
      Nat.div_div_eq_div_mul, pow_succ]

theorem foldRowE_eq_lanesAt (values : List E) (x : E) (rounds : List FoldRound) :
    foldRowE values x rounds = (lanesAt x rounds values rounds.length).headD 0 := by
  rw [foldRowE, lanesAt, List.take_length]

/-! ## The guest's fold -/

/-- **The guest's fold** of `2^n` lanes over `n` rounds: round `j`'s outputs `acc j m`
(`m < 2^(n - 1 - j)`) fold the previous round's (the lanes at `j = 0`) pairs `(lo, hi)` to
`hi + t_j·lo`, `t_j = α_j + β_j·x`; then `acc j m` is lane `m` after `j + 1` Spec rounds. -/
theorem guestFold_eq {x : E} {rounds : List FoldRound} {n : ℕ} (hn : rounds.length = n)
    {lanes : List E} (hl : lanes.length = 2 ^ n) {acc : ℕ → ℕ → E} {ts : ℕ → E}
    (ht : ∀ j < n, ts j = (rounds.getD j ⟨0, 0⟩).alpha + (rounds.getD j ⟨0, 0⟩).beta * x)
    (ha0 : ∀ m < 2 ^ (n - 1), acc 0 m = lanes.getD (2 * m + 1) 0 + ts 0 * lanes.getD (2 * m) 0)
    (ha : ∀ j, j + 1 < n → ∀ m < 2 ^ (n - 2 - j),
      acc (j + 1) m = acc j (2 * m + 1) + ts (j + 1) * acc j (2 * m)) :
    ∀ j < n, ∀ m < 2 ^ (n - 1 - j), acc j m = (lanesAt x rounds lanes (j + 1)).getD m 0 := by
  have hlen : ∀ j ≤ n, (lanesAt x rounds lanes j).length = 2 ^ (n - j) := fun j hj ↦ by
    rw [length_lanesAt x rounds lanes hl j (by omega), Nat.pow_div hj (by decide)]
  intro j
  induction j with
  | zero =>
    intro hj m hm
    have hL := hlen 0 (by omega)
    simp only [Nat.sub_zero] at hm hL
    have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
    rw [lanesAt_succ x rounds lanes (by omega), getD_foldLanesE _ _ _ _ (by rw [hL]; omega),
      ha0 m hm, ht 0 hj]
    simp only [lanesAt, List.take_zero, List.foldl_nil]
  | succ j ih =>
    intro hj m hm
    have hL := hlen (j + 1) (by omega)
    have e1 : n - (j + 1) = n - 1 - j := by omega
    have e2 : n - 2 - j = n - 1 - (j + 1) := by omega
    have h2 : 2 ^ (n - 1 - j) = 2 * 2 ^ (n - 1 - (j + 1)) := by rw [← pow_succ']; congr 1; omega
    have hm2 : 2 * m + 1 < 2 ^ (n - 1 - j) := by omega
    rw [lanesAt_succ x rounds lanes (by omega), getD_foldLanesE _ _ _ _ (by rw [hL, e1]; exact hm2),
      ha j hj m (by rw [e2]; exact hm), ← ih (by omega) (2 * m) (by omega),
      ← ih (by omega) (2 * m + 1) hm2, ht (j + 1) hj]

/-- The guest's fold's value is `foldRowE`. -/
theorem guestFold_value {x : E} {rounds : List FoldRound} {n : ℕ} (hn : rounds.length = n)
    (h1 : 1 ≤ n) {lanes : List E} (hl : lanes.length = 2 ^ n) {acc : ℕ → ℕ → E} {ts : ℕ → E}
    (ht : ∀ j < n, ts j = (rounds.getD j ⟨0, 0⟩).alpha + (rounds.getD j ⟨0, 0⟩).beta * x)
    (ha0 : ∀ m < 2 ^ (n - 1), acc 0 m = lanes.getD (2 * m + 1) 0 + ts 0 * lanes.getD (2 * m) 0)
    (ha : ∀ j, j + 1 < n → ∀ m < 2 ^ (n - 2 - j),
      acc (j + 1) m = acc j (2 * m + 1) + ts (j + 1) * acc j (2 * m)) :
    acc (n - 1) 0 = foldRowE lanes x rounds := by
  rw [guestFold_eq hn hl ht ha0 ha (n - 1) (by omega) 0 (by positivity), foldRowE_eq_lanesAt, hn,
    Nat.sub_add_cancel h1, List.headD_eq_getD]

/-- **The guest's fold with its zero lanes left out**: of the `2^n` lanes the first `live 0` are
live and the others zero; round `j` computes the first `live (j + 1) = ⌈live j / 2⌉` lanes only, a
pair whose second lane is zero folded to `t_j·lo`. Its last lane is `foldRowE`. -/
theorem guestFoldLive_value {x : E} {rounds : List FoldRound} {n : ℕ} (hn : rounds.length = n)
    (h1 : 1 ≤ n) {lanes : List E} (hl : lanes.length = 2 ^ n) {live : ℕ → ℕ}
    (hlive : ∀ j, live (j + 1) = (live j + 1) / 2) (hpos : 0 < live 0)
    (hdead : ∀ i, live 0 ≤ i → lanes.getD i 0 = 0) {acc : ℕ → ℕ → E} {ts : ℕ → E}
    (ht : ∀ j < n, ts j = (rounds.getD j ⟨0, 0⟩).alpha + (rounds.getD j ⟨0, 0⟩).beta * x)
    (ha0 : ∀ m, 2 * m + 2 ≤ live 0 →
      acc 0 m = lanes.getD (2 * m + 1) 0 + ts 0 * lanes.getD (2 * m) 0)
    (ha0' : ∀ m, 2 * m + 1 = live 0 → acc 0 m = ts 0 * lanes.getD (2 * m) 0)
    (ha : ∀ j, j + 1 < n → ∀ m, 2 * m + 2 ≤ live (j + 1) →
      acc (j + 1) m = acc j (2 * m + 1) + ts (j + 1) * acc j (2 * m))
    (ha' : ∀ j, j + 1 < n → ∀ m, 2 * m + 1 = live (j + 1) →
      acc (j + 1) m = ts (j + 1) * acc j (2 * m)) :
    acc (n - 1) 0 = foldRowE lanes x rounds := by
  have hposj : ∀ j, 0 < live j := fun j ↦ by
    induction j with
    | zero => exact hpos
    | succ j ih => rw [hlive]; omega
  -- the lanes round `j` leaves out are zero
  let acc' : ℕ → ℕ → E := fun j m ↦ if m < live (j + 1) then acc j m else 0
  have h0 : ∀ m < 2 ^ (n - 1),
      acc' 0 m = lanes.getD (2 * m + 1) 0 + ts 0 * lanes.getD (2 * m) 0 := fun m _ ↦ by
    have := hlive 0
    simp only [acc']
    rcases Nat.lt_trichotomy (2 * m + 1) (live 0) with h | h | h
    · rw [ite_eq_left (by omega), ha0 m (by omega)]
    · rw [ite_eq_left (by omega), ha0' m h, hdead (2 * m + 1) (by omega), zero_add]
    · rw [ite_eq_right (by omega), hdead (2 * m) (by omega), hdead (2 * m + 1) (by omega), mul_zero,
        add_zero]
  have hs : ∀ j, j + 1 < n → ∀ m < 2 ^ (n - 2 - j),
      acc' (j + 1) m = acc' j (2 * m + 1) + ts (j + 1) * acc' j (2 * m) := fun j hj m _ ↦ by
    have := hlive (j + 1)
    simp only [acc']
    rcases Nat.lt_trichotomy (2 * m + 1) (live (j + 1)) with h | h | h
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ha j hj m (by omega)]
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ha' j hj m h, zero_add]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, add_zero]
  have key := guestFold_value hn h1 hl (acc := acc') ht h0 hs
  simp only [acc'] at key
  rw [ite_eq_left (hposj _)] at key
  exact key

/-! ## `novel_eval` -/

/-- One level of `novel_eval`: the pairs `lo + w·hi`, an odd last value kept. -/
def nvPair (w : E) : List E → List E
  | lo :: hi :: rest => (lo + w * hi) :: nvPair w rest
  | l => l

/-- Levels `i .. i + c` of `novel_eval`, level `i` folding by `ws i`. -/
def nvTree (ws : ℕ → E) : ℕ → ℕ → List E → List E
  | 0, _, l => l
  | c + 1, i, l => nvTree ws c (i + 1) (nvPair (ws i) l)

/-- **`novel_eval(hs, ws, n, nbits)`**: the first `n` coefficients folded the lowest bit first,
`nbits` levels, level `i` by `ws i`: `Σ_(c < n) hs_c Π_(i < nbits, c_i = 1) ws_i` for
`n ≤ 2^nbits`. -/
def novelSum (hs : List E) (ws : ℕ → E) (n nbits : ℕ) : E :=
  (nvTree ws nbits 0 (hs.take n)).headD 0

/-- The guest's unnormalized subspace chain at `x` (`opening_query`'s `ws`): `W_0 = x`,
`W_(i+1) = W_i·(W_i + vs_i)`. -/
def wsChain (vs : List K) (x : E) : ℕ → E
  | 0 => x
  | i + 1 => wsChain vs x i * (wsChain vs x i + ofK (vs.getD i 0))

end
end LeanVM.Guest.B1
