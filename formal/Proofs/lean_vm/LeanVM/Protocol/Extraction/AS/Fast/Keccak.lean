module

public import Spec.LeanIsa
public import LeanVM.Protocol.Keccak.Bits
import LeanVM.KernelRfl
import LeanVM.ToMathlib.Array
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs

/-!
# Keccak-f and a `KECCAK` step's input, without array updates

The statement writes ρπ, ι and the cells' state (`stateOfCells`) as updates of a vector, and a
`KECCAK` step's input (`keccakInput`) in `do` notation. Here:

* each round step is one `Vector.ofFn`: ρπ reads lane `j`'s source and rotation from two arrays
  (`piTable`, `rhoTable`), ι is folded into χ; `keccakFD piTable rhoTable keccakRC = keccakF1600`
  (`keccakFD_eq`; the constant tables are arguments, built once by the caller);
* a cell state's lane `l` reads limb `laneLimbD odd l` of cell `laneCellD odd l`
  (`stateOfCellsD_eq`);
* the input is the state cells' state, then the value slots' stage under `val`, or the slots'
  zero check without it (`keccakInputD_eq`).
-/

namespace LeanVM.Extraction.AS.Direct

open LeanVM.Parameters LeanVM.Semantics LeanVM.Semantics.Keccak
open LeanVM.Protocol.KeccakGkr (piInv)

@[expose] public section

theorem lane_eq_getElem (a : KeccakState) {i : ℕ} (hi : i < 25) : Keccak.lane a i = a[i] := by
  simp [Keccak.lane, Array.getD, hi]

/-- θ. -/
def thetaD (a : KeccakState) : KeccakState :=
  let c : Vector UInt64 5 := Vector.ofFn fun x ↦
    lane a x ^^^ lane a (x + 5) ^^^ lane a (x + 10) ^^^ lane a (x + 15) ^^^ lane a (x + 20)
  Vector.ofFn fun i ↦
    lane a i ^^^ c.toArray.getD ((i.val + 4) % 5) 0 ^^^ rot (c.toArray.getD ((i.val + 1) % 5) 0) 1

/-- Lane `j`'s source under π, `piInv j`. -/
def piTable : Array ℕ := Array.ofFn (n := 25) fun j ↦ piInv j

/-- Lane `j`'s rotation, its source's (`keccakRho`). -/
def rhoTable : Array ℕ := Array.ofFn (n := 25) fun j ↦ keccakRho.getD (piInv j) 0

/-- ρ and π: lane `j` is lane `pi[j]` rotated by `rho[j]` (`piTable`, `rhoTable`). -/
def rhoPiD (pi rho : Array ℕ) (t : KeccakState) : KeccakState :=
  Vector.ofFn fun j ↦ rot (lane t (pi.getD j 0)) (rho.getD j 0)

/-- χ, then ι on lane `0`. -/
def chiIotaD (b : KeccakState) (rc : UInt64) : KeccakState :=
  Vector.ofFn fun i ↦
    lane b i ^^^ (~~~ lane b (i.val - i.val % 5 + (i.val + 1) % 5) &&&
      lane b (i.val - i.val % 5 + (i.val + 2) % 5)) ^^^ (if i.val = 0 then rc else 0)

/-- `Keccak.round`, each step one `Vector.ofFn`. -/
def keccakRoundD (pi rho : Array ℕ) (a : KeccakState) (rc : UInt64) : KeccakState :=
  chiIotaD (rhoPiD pi rho (thetaD a)) rc

/-- Keccak-f[1600] by `keccakRoundD`, the round constants `rcs` (`keccakRC`) given. -/
def keccakFD (pi rho : Array ℕ) : List UInt64 → KeccakState → KeccakState
  | [], a => a
  | rc :: rcs, a => keccakFD pi rho rcs (keccakRoundD pi rho a rc)

/-- Entry `j` after writes `f i` at `σ i`, for `i` of `l` in turn: the last write there. -/
private theorem getElem_foldl_set {n : ℕ} (σ : ℕ → ℕ) (f : ℕ → UInt64) : ∀ (l : List ℕ)
    (b : Vector UInt64 n) (j : ℕ) (hj : j < n),
    (l.foldl (fun b i ↦ b.setIfInBounds (σ i) (f i)) b)[j] =
      ((l.reverse.find? fun i ↦ σ i = j).map f).getD b[j]
  | [], b, j, hj => rfl
  | i :: l, b, j, hj => by
    rw [List.foldl_cons, getElem_foldl_set σ f l _ j hj, List.reverse_cons, List.find?_append,
      Vector.getElem_setIfInBounds]
    cases l.reverse.find? (fun i ↦ σ i = j) with
    | some _ => rfl
    | none => by_cases h : σ i = j <;> simp [h]

private theorem find_keccakPi : ∀ j < 25,
    ((List.range 25).reverse.find? fun i ↦ keccakPi i = j) = some (piInv j) := by
  native_decide

theorem rhoPiD_eq (t : KeccakState) : rhoPiD piTable rhoTable t =
    (List.range 25).foldl (fun b i ↦ b.setIfInBounds (keccakPi i)
      (rot (lane t i) (keccakRho.getD i 0))) (Vector.replicate 25 0) := by
  ext j hj
  rw [getElem_foldl_set (fun i ↦ keccakPi i) (fun i ↦ rot (lane t i) (keccakRho.getD i 0)) _ _ j hj,
    find_keccakPi j hj, rhoPiD, Vector.getElem_ofFn, piTable, rhoTable, Array.getD_ofFn _ hj,
    Array.getD_ofFn _ hj]
  rfl

theorem chiIotaD_eq (b : KeccakState) (rc : UInt64) : chiIotaD b rc =
    let a : KeccakState := Vector.ofFn fun i ↦
      lane b i ^^^ (~~~ lane b (i.val - i.val % 5 + (i.val + 1) % 5) &&&
        lane b (i.val - i.val % 5 + (i.val + 2) % 5))
    a.setIfInBounds 0 (lane a 0 ^^^ rc) := by
  ext i hi
  rw [chiIotaD, Vector.getElem_ofFn, Vector.getElem_setIfInBounds]
  by_cases h : i = 0
  · subst h
    simp [lane_eq_getElem _ (show 0 < 25 by native_decide)]
  · simp [h, Ne.symm h]

theorem keccakRoundD_eq (a : KeccakState) (rc : UInt64) :
    keccakRoundD piTable rhoTable a rc = Keccak.round a rc := by
  rw [keccakRoundD, chiIotaD_eq, rhoPiD_eq]
  rfl

theorem keccakFD_foldl : ∀ (rcs : List UInt64) (a : KeccakState),
    keccakFD piTable rhoTable rcs a = rcs.foldl Keccak.round a
  | [], a => by rw [keccakFD, List.foldl_nil]
  | rc :: rcs, a => by rw [keccakFD, List.foldl_cons, keccakRoundD_eq, keccakFD_foldl]

theorem keccakFD_eq (a : KeccakState) : keccakFD piTable rhoTable keccakRC a = keccakF1600 a := by
  rw [keccakFD_foldl, keccakF1600]

/-! ## The cells' state -/

/-- The cell holding lane `l` in the layout `odd` (`cellLanes`): lanes `2c − 1`, `2c` in cell `c`
in the odd layout and past lane `16`, lanes `2c`, `2c + 1` otherwise. -/
def laneCellD (odd : Bool) (l : Fin 25) : Fin 13 :=
  ⟨if odd || 16 < l.val then (l.val + 1) / 2 else l.val / 2, by split <;> omega⟩

/-- The limb of `laneCellD odd l` holding lane `l`. -/
def laneLimbD (odd : Bool) (l : Fin 25) : Fin 3 :=
  ⟨if odd || 16 < l.val then (l.val + 1) % 2 else l.val % 2, by split <;> omega⟩

/-- `stateOfCells`, lane `l` read from limb `laneLimbD odd l` of cell `laneCellD odd l`. -/
def stateOfCellsD (cells : Fin 13 → E) (odd : Bool) : KeccakState :=
  Vector.ofFn fun l ↦ ((cells (laneCellD odd l)).limb (laneLimbD odd l)).lane

private theorem lane_stateOfCells_nat (cells : Fin 13 → E) (odd : Bool) (l : ℕ) (hl : l < 25) :
    Keccak.lane (stateOfCells cells odd) l =
      ((cells (laneCellD odd ⟨l, hl⟩)).limb (laneLimbD odd ⟨l, hl⟩)).lane := by
  cases odd <;> interval_cases l <;> kernel_rfl

theorem stateOfCellsD_eq (cells : Fin 13 → E) (odd : Bool) :
    stateOfCellsD cells odd = stateOfCells cells odd := by
  ext l hl
  rw [stateOfCellsD, Vector.getElem_ofFn, ← lane_eq_getElem _ hl,
    lane_stateOfCells_nat cells odd l hl]

/-! ## The input -/

/-- Under `val`, lanes `5` to `10` from the value slots, cells `13` to `16`: the state's bits there
and the slots' bytes `20` to `31` zero, else `none` (`keccakInput`). -/
def keccakInValD (cells : Fin 17 → E) (s : KeccakState) : Option KeccakState :=
  let w00 := ((cells 13).limb 0).lane
  let w01 := ((cells 13).limb 1).lane
  let w10 := ((cells 14).limb 0).lane
  let w11 := ((cells 14).limb 1).lane
  let w20 := ((cells 15).limb 0).lane
  let w21 := ((cells 15).limb 1).lane
  let w30 := ((cells 16).limb 0).lane
  let w31 := ((cells 16).limb 1).lane
  let l5 := Keccak.lane s 5
  let l10 := Keccak.lane s 10
  if l5 >>> 16 = 0 ∧ Keccak.lane s 6 = 0 ∧ Keccak.lane s 7 = 0 ∧ Keccak.lane s 8 = 0 ∧
      Keccak.lane s 9 = 0 ∧ l10 &&& 0xFFFF = 0 then
    if w10 >>> 32 = 0 ∧ w11 = 0 ∧ w30 >>> 32 = 0 ∧ w31 = 0 then
      some ((((((s.set 5 (l5 ||| w00 <<< 16)).set 6 (w00 >>> 48 ||| w01 <<< 16)).set 7
        (w01 >>> 48 ||| w10 <<< 16 ||| w20 <<< 48)).set 8 (w20 >>> 16 ||| w21 <<< 48)).set 9
        (w21 >>> 16 ||| w30 <<< 48)).set 10 (l10 ||| w30 >>> 16))
    else none
  else none

/-- The cells `cs` have a zero limb `2`. -/
def limbTwoZeroD (cells : Fin 17 → E) : List (Fin 17) → Bool
  | [] => true
  | c :: cs => (cells c).limb 2 == 0 && limbTwoZeroD cells cs

theorem limbTwoZeroD_iff (cells : Fin 17 → E) :
    ∀ cs : List (Fin 17), limbTwoZeroD cells cs = true ↔ ∀ c ∈ cs, (cells c).limb 2 = 0
  | [] => by simp [limbTwoZeroD]
  | c :: cs => by simp [limbTwoZeroD, limbTwoZeroD_iff cells cs]

/-- **`keccakInput`, stage by stage**: the cells' limbs `2` zero (over `cs`, every cell), the state
cells' state (`stateOfCellsD`), then under `val` the value slots' stage (`keccakInValD`), without
it the slots zero. -/
def keccakInputD (f : KeccakFlags) (cells : Fin 17 → E) (cs : List (Fin 17)) :
    Option KeccakState :=
  if limbTwoZeroD cells cs then
    let s := stateOfCellsD (fun c ↦ cells (c.castLE (by native_decide))) f.odd
    if f.val then keccakInValD cells s
    else if cells 13 = 0 ∧ cells 14 = 0 ∧ cells 15 = 0 ∧ cells 16 = 0 then some s else none
  else none

/-- A guard, then `x`: `x` if the guard holds. -/
theorem guard_bind {p : Prop} [Decidable p] {α : Type} (x : Option α) :
    ((guard p : Option Unit).bind fun _ ↦ x) = if p then x else none := by
  unfold guard
  split <;> rfl

/-- **`keccakInputD` is `keccakInput`.** -/
theorem keccakInputD_eq (f : KeccakFlags) (cells : Fin 17 → E) :
    keccakInputD f cells (List.finRange 17) = keccakInput f cells := by
  unfold keccakInputD keccakInput keccakInValD
  have hz : limbTwoZeroD cells (List.finRange 17) = true ↔ ∀ c : Fin 17, (cells c).limb 2 = 0 := by
    simp [limbTwoZeroD_iff]
  rw [stateOfCellsD_eq, Option.bind_eq_bind, guard_bind]
  by_cases h0 : ∀ c : Fin 17, (cells c).limb 2 = 0
  swap
  · simp only [mt hz.mp h0, h0, Bool.false_eq_true, ↓reduceIte]
  simp only [hz.mpr h0, h0, implies_true, ↓reduceIte]
  cases f.val
  · have h : (∀ k : Fin 4, cells (Fin.natAdd 13 k) = 0) ↔
        cells 13 = 0 ∧ cells 14 = 0 ∧ cells 15 = 0 ∧ cells 16 = 0 :=
      ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun h k ↦ match k with
        | 0 => h.1 | 1 => h.2.1 | 2 => h.2.2.1 | 3 => h.2.2.2⟩
    simp only [Bool.false_eq_true, ↓reduceIte, guard_bind, h]
    rfl
  · have e0 : Fin.natAdd 13 (0 : Fin 4) = (13 : Fin 17) := rfl
    have e1 : Fin.natAdd 13 (1 : Fin 4) = (14 : Fin 17) := rfl
    have e2 : Fin.natAdd 13 (2 : Fin 4) = (15 : Fin 17) := rfl
    have e3 : Fin.natAdd 13 (3 : Fin 4) = (16 : Fin 17) := rfl
    simp only [↓reduceIte, guard_bind, e0, e1, e2, e3, Fin.castSucc_zero, Fin.castSucc_one]
    split_ifs <;> rfl

end

end LeanVM.Extraction.AS.Direct
