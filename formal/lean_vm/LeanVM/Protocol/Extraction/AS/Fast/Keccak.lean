module

public import Statement.LeanIsa
public import LeanVM.Protocol.Keccak.Bits
public import LeanVM.Guest.Value.KeccakLayout
import Common.Lanes
import LeanVM.ToMathlib.Array

open EthLib.Cryptography.Hash.Keccak (State keccakF)

/-!
# Keccak-f and the `KECCAK` cells, without array updates

The round's loop form (`Keccak.round_eq_loops`) writes ρπ as updates of a vector, and the cells'
state (`stateOfCells`) folds over the cells for each lane. Here each is one `State.ofFn`: ρπ
reads lane `j`'s source and rotation from two arrays (`piTable`, `rhoTable`), ι is folded into χ, a cell state's lane `l` reads limb `laneLimb odd l` of cell
`laneCell odd l`. `keccakFD piTable rhoTable keccakRC = keccakF` (`keccakFD_eq`; the constant
tables are arguments, built once by the caller), and `stateOfCellsD = stateOfCells`
(`stateOfCellsD_eq`).
-/

namespace LeanVM.Extraction.AS.Direct

open LeanVM.Parameters LeanVM.Semantics LeanVM.Semantics.Keccak
open LeanVM.Guest.Value.Keccak (laneCell laneLimb lane_stateOfCells)
open LeanVM.Protocol.KeccakGkr (piInv)

@[expose] public section

/-- θ. -/
def thetaD (a : State) : State :=
  let c : Vector UInt64 5 := Vector.ofFn fun x ↦
    a.getD x ^^^ a.getD (x + 5) ^^^ a.getD (x + 10) ^^^ a.getD (x + 15) ^^^ a.getD (x + 20)
  State.ofFn fun i ↦
    a.getD i ^^^ c.toArray.getD ((i.val + 4) % 5) 0 ^^^ rot (c.toArray.getD ((i.val + 1) % 5) 0) 1

/-- Lane `j`'s source under π, `piInv j`. -/
def piTable : Array ℕ := Array.ofFn (n := 25) fun j ↦ piInv j

/-- Lane `j`'s rotation, its source's (`keccakRho`). -/
def rhoTable : Array ℕ := Array.ofFn (n := 25) fun j ↦ keccakRho.getD (piInv j) 0

/-- ρ and π: lane `j` is lane `pi[j]` rotated by `rho[j]` (`piTable`, `rhoTable`). -/
def rhoPiD (pi rho : Array ℕ) (t : State) : State :=
  State.ofFn fun j ↦ rot (State.getD t (pi.getD j 0)) (rho.getD j 0)

/-- χ, then ι on lane `0`. -/
def chiIotaD (b : State) (rc : UInt64) : State :=
  State.ofFn fun i ↦
    State.getD b i ^^^ (~~~ State.getD b (i.val - i.val % 5 + (i.val + 1) % 5) &&&
      State.getD b (i.val - i.val % 5 + (i.val + 2) % 5)) ^^^ (if i.val = 0 then rc else 0)

/-- `Keccak.round`, each step one `Vector.ofFn`. -/
def keccakRoundD (pi rho : Array ℕ) (a : State) (rc : UInt64) : State :=
  chiIotaD (rhoPiD pi rho (thetaD a)) rc

/-- Keccak-f[1600] by `keccakRoundD`, the round constants `rcs` (`keccakRC`) given. -/
def keccakFD (pi rho : Array ℕ) : List UInt64 → State → State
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
  decide

theorem rhoPiD_eq (t : State) : rhoPiD piTable rhoTable t =
    State.ofFn fun p ↦ ((List.range 25).foldl (fun b i ↦ b.setIfInBounds (keccakPi i)
      (rot (State.getD t i) (keccakRho.getD i 0))) (Vector.replicate 25 0))[p] := by
  ext ⟨j, hj⟩
  rw [State.get_ofFn, Fin.getElem_fin,
    getElem_foldl_set (fun i ↦ keccakPi i) (fun i ↦ rot (t.getD i) (keccakRho.getD i 0)) _ _ j hj,
    find_keccakPi j hj, rhoPiD, State.get_ofFn, piTable, rhoTable, Array.getD_ofFn _ hj,
    Array.getD_ofFn _ hj]
  rfl

theorem chiIotaD_eq (b : State) (rc : UInt64) : chiIotaD b rc =
    let a : State := State.ofFn fun i ↦
      State.getD b i ^^^ (~~~ State.getD b (i.val - i.val % 5 + (i.val + 1) % 5) &&&
        State.getD b (i.val - i.val % 5 + (i.val + 2) % 5))
    a.xorLane 0 rc := by
  ext ⟨i, hi⟩
  rw [chiIotaD, State.get_ofFn, State.get_xorLane, State.get_ofFn]
  by_cases h : i = 0
  · subst h
    simp
  · simp [h]

theorem keccakRoundD_eq (a : State) (rc : UInt64) :
    keccakRoundD piTable rhoTable a rc = Keccak.round a rc := by
  rw [keccakRoundD, chiIotaD_eq, rhoPiD_eq, Keccak.round_eq_loops]
  rfl

theorem keccakFD_foldl : ∀ (rcs : List UInt64) (a : State),
    keccakFD piTable rhoTable rcs a = rcs.foldl Keccak.round a
  | [], a => by rw [keccakFD, List.foldl_nil]
  | rc :: rcs, a => by rw [keccakFD, List.foldl_cons, keccakRoundD_eq, keccakFD_foldl]

theorem keccakFD_eq (a : State) : keccakFD piTable rhoTable keccakRC a = keccakF a := by
  rw [keccakFD_foldl, keccakF1600_eq_foldl]

/-! ## The cells' state -/

/-- `stateOfCells`, lane `l` read from limb `laneLimb odd l` of cell `laneCell odd l`. -/
def stateOfCellsD (cells : Fin 13 → E) (odd : Bool) : State :=
  State.ofFn fun l ↦ ((cells (laneCell odd l)).limb (laneLimb odd l)).lane

theorem stateOfCellsD_eq (cells : Fin 13 → E) (odd : Bool) :
    stateOfCellsD cells odd = stateOfCells cells odd := by
  ext l
  rw [stateOfCellsD, State.get_ofFn, ← State.getD_val, lane_stateOfCells cells odd l]

end

end LeanVM.Extraction.AS.Direct
