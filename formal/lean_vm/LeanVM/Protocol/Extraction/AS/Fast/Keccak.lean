module

public import Statement.LeanIsa

/-!
# Keccak-f and the `KECCAK` cells, without array updates

The statement writes ρπ, ι and the cells' state (`stateOfCells`) as updates of a vector. Here each
is one `Vector.ofFn`: ρπ reads lane `π⁻¹ j` (`keccakPiInv`), ι is folded into χ, a cell state's
lane `l` reads the limb that holds it (`cellOfLane`). `keccakFD = keccakF1600`
(`keccakFD_eq`, the constant tables passed in, built once by the caller),
`stateOfCellsD = stateOfCells`.
-/

namespace LeanVM.Extraction.AS.Direct

open LeanVM.Parameters LeanVM.Semantics LeanVM.Semantics.Keccak

@[expose] public section

/-- The lane that ρπ moves to lane `j`: `keccakPi (keccakPiInv j) = j`. -/
def keccakPiInv (j : ℕ) : ℕ := (j % 5 + 3 * (j / 5)) % 5 + 5 * (j % 5)

/-- θ. -/
def thetaD (a : KeccakState) : KeccakState :=
  let c : Vector UInt64 5 := Vector.ofFn fun x ↦
    lane a x ^^^ lane a (x + 5) ^^^ lane a (x + 10) ^^^ lane a (x + 15) ^^^ lane a (x + 20)
  Vector.ofFn fun i ↦
    lane a i ^^^ c.toArray.getD ((i.val + 4) % 5) 0 ^^^ rot (c.toArray.getD ((i.val + 1) % 5) 0) 1

/-- ρ and π: lane `j` is lane `π⁻¹ j` rotated, by `rho` (`keccakRho`). -/
def rhoPiD (rho : List ℕ) (t : KeccakState) : KeccakState :=
  Vector.ofFn fun j ↦
    let i := keccakPiInv j
    rot (lane t i) (rho.getD i 0)

/-- χ, then ι on lane `0`. -/
def chiIotaD (b : KeccakState) (rc : UInt64) : KeccakState :=
  Vector.ofFn fun i ↦
    lane b i ^^^ (~~~ lane b (i.val - i.val % 5 + (i.val + 1) % 5) &&&
      lane b (i.val - i.val % 5 + (i.val + 2) % 5)) ^^^ (if i.val = 0 then rc else 0)

/-- `Keccak.round`, each step one `Vector.ofFn`. -/
def keccakRoundD (rho : List ℕ) (a : KeccakState) (rc : UInt64) : KeccakState :=
  chiIotaD (rhoPiD rho (thetaD a)) rc

/-- Keccak-f[1600] by `keccakRoundD`, the round constants `rcs` (`keccakRC`) given. -/
def keccakFD (rho : List ℕ) : List UInt64 → KeccakState → KeccakState
  | [], a => a
  | rc :: rcs, a => keccakFD rho rcs (keccakRoundD rho a rc)

theorem getElem_foldl_set {n : ℕ} (σ : ℕ → ℕ) (f : ℕ → UInt64) : ∀ (l : List ℕ)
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

theorem find_keccakPiInv : ∀ j < 25,
    ((List.range 25).reverse.find? fun i ↦ keccakPi i = j) = some (keccakPiInv j) := by
  decide

theorem lane_eq_getElem' (a : KeccakState) {i : ℕ} (hi : i < 25) : lane a i = a[i] := by
  simp [lane, Array.getD_eq_getD_getElem?, hi]

theorem rhoPiD_eq (t : KeccakState) : rhoPiD keccakRho t =
    (List.range 25).foldl (fun b i ↦ b.setIfInBounds (keccakPi i)
      (rot (lane t i) (keccakRho.getD i 0))) (Vector.replicate 25 0) := by
  ext j hj
  rw [getElem_foldl_set (fun i ↦ keccakPi i) (fun i ↦ rot (lane t i) (keccakRho.getD i 0)) _ _ j hj,
    find_keccakPiInv j hj, rhoPiD, Vector.getElem_ofFn]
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
    simp [lane_eq_getElem' _ (by decide : 0 < 25)]
  · simp [h, Ne.symm h]

theorem keccakRoundD_eq (a : KeccakState) (rc : UInt64) :
    keccakRoundD keccakRho a rc = Keccak.round a rc := by
  rw [keccakRoundD, chiIotaD_eq, rhoPiD_eq]
  rfl

theorem keccakFD_foldl : ∀ (rcs : List UInt64) (a : KeccakState),
    keccakFD keccakRho rcs a = rcs.foldl Keccak.round a
  | [], a => by rw [keccakFD, List.foldl_nil]
  | rc :: rcs, a => by rw [keccakFD, List.foldl_cons, keccakRoundD_eq, keccakFD_foldl]

theorem keccakFD_eq (a : KeccakState) : keccakFD keccakRho keccakRC a = keccakF1600 a := by
  rw [keccakFD_foldl, keccakF1600]

/-! ## The cells' state -/

/-- The cell and limb holding lane `l` in the layout `odd` (`cellLanes`'s inverse). -/
def cellOfLane (odd : Bool) (l : ℕ) : ℕ × ℕ :=
  if odd then (if l = 0 then (0, 1) else ((l + 1) / 2, if l % 2 = 1 then 0 else 1))
  else if l < 16 then (l / 2, l % 2)
  else if l = 16 then (8, 0)
  else ((l + 1) / 2, if l % 2 = 1 then 0 else 1)

/-- `stateOfCells`, each lane read from its cell. -/
def stateOfCellsD (cells : Fin 13 → E) (odd : Bool) : KeccakState :=
  Vector.ofFn fun l ↦
    let p := cellOfLane odd l
    let c := cells ⟨p.1 % 13, Nat.mod_lt _ (by decide)⟩
    (if p.2 = 0 then c.limb 0 else c.limb 1).lane

theorem stateOfCellsD_eq (cells : Fin 13 → E) (odd : Bool) :
    stateOfCellsD cells odd = stateOfCells cells odd := by
  ext l hl
  unfold stateOfCellsD stateOfCells
  rw [Vector.getElem_ofFn]
  interval_cases l <;> cases odd <;>
    simp [List.finRange, List.ofFn, Fin.foldr, Fin.foldr.loop, cellLanes, cellOfLane]

end

end LeanVM.Extraction.AS.Direct
