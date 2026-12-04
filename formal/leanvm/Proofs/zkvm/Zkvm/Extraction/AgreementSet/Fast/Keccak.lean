module

public import Isa.Statement.LeanIsa
public import Zkvm.Piop.Keccak.Bits
public import Isa.Semantics.KeccakLanes
import Common.Lanes
import Pcs.ToMathlib.Array

/-!
# Keccak-f and the `KECCAK` cells, without array updates

The statement writes ρπ, ι and the cells' state (`stateOfCells`) as updates of a vector. Here each
is one `Vector.ofFn`: ρπ reads lane `j`'s source and rotation from two arrays (`piTable`,
`rhoTable`), ι is folded into χ, a cell state's lane `l` reads limb `laneLimb odd l` of cell
`laneCell odd l`. `keccakFD piTable rhoTable keccakRC = keccakF1600` (`keccakFD_eq`; the constant
tables are arguments, built once by the caller), and `stateOfCellsD = stateOfCells`
(`stateOfCellsD_eq`).
-/

namespace LeanVM.Extraction.AgreementSet.Direct

open LeanVM.Parameters LeanVM.Semantics Common.Keccak Common Common.Parameters
open LeanVM.Guest.Value.Keccak (laneCell laneLimb lane_stateOfCells)
open LeanVM.Protocol.KeccakGkr (piInv)

@[expose] public section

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
  decide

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
    simp [Common.Rpm.lane_eq_getElem _ 0 (by decide)]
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

/-- `stateOfCells`, lane `l` read from limb `laneLimb odd l` of cell `laneCell odd l`. -/
def stateOfCellsD (cells : Fin 13 → E) (odd : Bool) : KeccakState :=
  Vector.ofFn fun l ↦ ((cells (laneCell odd l)).limb (laneLimb odd l)).lane

theorem stateOfCellsD_eq (cells : Fin 13 → E) (odd : Bool) :
    stateOfCellsD cells odd = stateOfCells cells odd := by
  ext l hl
  rw [stateOfCellsD, Vector.getElem_ofFn, ← Common.Rpm.lane_eq_getElem _ _ hl,
    lane_stateOfCells cells odd ⟨l, hl⟩]

end

end LeanVM.Extraction.AgreementSet.Direct
