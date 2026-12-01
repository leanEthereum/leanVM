module

public import Statement.LeanIsa
public import LeanVM.Guest.Value.KeccakLayout
public import EthLib.Cryptography.Proofs.Hash.Keccak.Rounds
import EthLib.Cryptography.Proofs.Hash.Keccak.Steps
import EthLib.Cryptography.Proofs.Hash.Keccak.Permutation
import Common.Lanes
import LeanVM.ToMathlib.Array

open EthLib.Cryptography.Hash.Keccak (State keccakF)

/-!
# Keccak-f and the `KECCAK` cells, without array updates

The extractor's executable Keccak-f: each step is one `State.ofFn`. ρπ reads lane `j`'s source
and rotation from two arrays (`piTable`, `rhoTable`, from EthLib's `piSource` and `RHO`), ι is
folded into χ, and the round constants are EthLib's `RC` (`rcList`). A cell state's lane `l`
reads limb `laneLimb odd l` of cell `laneCell odd l`. `keccakFD piTable rhoTable rcList = keccakF`
(`keccakFD_eq`; the constant tables are arguments, built once by the caller), and
`stateOfCellsD = stateOfCells` (`stateOfCellsD_eq`).
-/

namespace LeanVM.Extraction.AS.Direct

open LeanVM.Parameters LeanVM.Semantics
open LeanVM.Guest.Value.Keccak (laneCell laneLimb lane_stateOfCells)
open EthLib.Cryptography.Hash.Keccak (RC RHO ROUNDS piSource rotl round rounds theta rho pi chi
  iotaWith laneIndex_val get_theta get_rho get_pi get_chi get_iotaWith RHO_lt keccakF_eq_rounds)

@[expose] public section

/-- Rotate a lane left by `n < 64` bits. -/
def rot (x : UInt64) (n : ℕ) : UInt64 :=
  if n = 0 then x else (x <<< n.toUInt64) ||| (x >>> (64 - n).toUInt64)

/-- EthLib's round constants `RC`, as a list (a literal of the compiled program). -/
def rcList : List UInt64 := RC.toList

/-- EthLib's rotation offsets `RHO`, as a list (a literal of the compiled program). -/
def rhoList : List ℕ := RHO.toList.map UInt64.toNat

/-- The lane that π moves to lane `k < 25`: EthLib's `piSource k`, by its formula. -/
def piInv (k : ℕ) : ℕ := (3 * (k / 5) + k % 5) % 5 + 5 * (k % 5)

/-- θ. -/
def thetaD (a : State) : State :=
  let c : Vector UInt64 5 := Vector.ofFn fun x ↦
    a.getD x ^^^ a.getD (x + 5) ^^^ a.getD (x + 10) ^^^ a.getD (x + 15) ^^^ a.getD (x + 20)
  State.ofFn fun i ↦
    a.getD i ^^^ c.toArray.getD ((i.val + 4) % 5) 0 ^^^ rot (c.toArray.getD ((i.val + 1) % 5) 0) 1

/-- Lane `j`'s source under π, `piInv j`. -/
def piTable : Array ℕ := Array.ofFn (n := 25) fun j ↦ piInv j

/-- Lane `j`'s rotation, its source's (`rhoList`). -/
def rhoTable : Array ℕ := Array.ofFn (n := 25) fun j ↦ rhoList.getD (piInv j) 0

/-- ρ and π: lane `j` is lane `pi[j]` rotated by `rho[j]` (`piTable`, `rhoTable`). -/
def rhoPiD (pi rho : Array ℕ) (t : State) : State :=
  State.ofFn fun j ↦ rot (State.getD t (pi.getD j 0)) (rho.getD j 0)

/-- χ, then ι on lane `0`. -/
def chiIotaD (b : State) (rc : UInt64) : State :=
  State.ofFn fun i ↦
    State.getD b i ^^^ (~~~ State.getD b (i.val - i.val % 5 + (i.val + 1) % 5) &&&
      State.getD b (i.val - i.val % 5 + (i.val + 2) % 5)) ^^^ (if i.val = 0 then rc else 0)

/-- A round with the constant `rc`, each step one `State.ofFn`. -/
def keccakRoundD (pi rho : Array ℕ) (a : State) (rc : UInt64) : State :=
  chiIotaD (rhoPiD pi rho (thetaD a)) rc

/-- Keccak-f[1600] by `keccakRoundD`, the round constants `rcs` (`rcList`) given. -/
def keccakFD (pi rho : Array ℕ) : List UInt64 → State → State
  | [], a => a
  | rc :: rcs, a => keccakFD pi rho rcs (keccakRoundD pi rho a rc)

/-- A round of `keccakRoundD` is EthLib's θ, ρ, π, χ, then ι with `rc`. -/
theorem keccakRoundD_eq (a : State) (rc : UInt64) :
    keccakRoundD piTable rhoTable a rc = iotaWith rc (chi (pi (rho (theta a)))) := by
  -- Below `64`, `rot` is EthLib's `rotl`.
  have hrot : ∀ (x : UInt64) (n : ℕ), n < 64 → rot x n = rotl x n.toUInt64 := by
    intro x n h
    unfold rot rotl
    split
    · subst_vars
      apply UInt64.toBitVec_inj.1
      simp
    · congr 2
      apply UInt64.toNat_inj.1
      rw [UInt64.toNat_sub_of_le]
      · simp; omega
      · rw [UInt64.le_iff_toNat_le]; simp; omega
  -- A lane read by its number is the lane of its coordinates.
  have hlane : ∀ (s : State) (x y : Fin 5), s.lane x y = s.getD (x.val + 5 * y.val) :=
    fun s x y ↦ by rw [State.lane_eq_get, ← State.getD_val, laneIndex_val]
  -- A table built by `Vector.ofFn` reads `f k` below its size.
  have hvec : ∀ (f : Fin 5 → UInt64) (k : ℕ) (hk : k < 5),
      (Vector.ofFn f).toArray.getD k 0 = f ⟨k, hk⟩ := fun f k hk ↦ by
    simp [Array.getD_eq_getD_getElem?, hk]
  -- θ, lane by lane.
  have hth : thetaD a = theta a := by
    apply State.ext_get
    intro i
    have hx1 : (⟨i.val % 5, by omega⟩ - 1 : Fin 5) = ⟨(i.val + 4) % 5, by omega⟩ :=
      Fin.ext (by simp [Fin.sub_def]; omega)
    have hx2 : (⟨i.val % 5, by omega⟩ + 1 : Fin 5) = ⟨(i.val + 1) % 5, by omega⟩ :=
      Fin.ext (by simp [Fin.add_def])
    rw [get_theta, hx1, hx2]
    simp only [thetaD, State.get_ofFn, hvec _ _ (Nat.mod_lt _ (by norm_num : 0 < 5)),
      State.column, hlane, State.getD_val, hrot _ 1 (by norm_num)]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, add_zero, mul_one,
      UInt64.xor_assoc]
    rfl
  -- ρ and π, lane by lane.
  have hrp : ∀ t : State, rhoPiD piTable rhoTable t = pi (rho t) := by
    intro t
    apply State.ext_get
    intro j
    have hs : (piSource j).val = piInv j.val := by
      simp only [piSource, laneIndex_val, piInv]
      omega
    rw [get_pi, get_rho]
    have hk : ∀ (k : Fin 25) (h : k.val < EthLib.Cryptography.Hash.Keccak.LANES),
        rhoList.getD k.val 0 = (RHO[k.val]'h).toNat := by decide
    simp only [rhoPiD, State.get_ofFn, piTable, rhoTable]
    rw [Array.getD_ofFn _ j.isLt, Array.getD_ofFn _ j.isLt, ← hs, State.getD_val,
      hk _ (by simp only [EthLib.Cryptography.Hash.Keccak.LANES]; omega)]
    refine (hrot _ _ (RHO_lt _ _)).trans ?_
    simp only [Nat.toUInt64_eq, UInt64.ofNat_toNat]
  -- χ and ι, lane by lane.
  have hci : ∀ b : State, chiIotaD b rc = iotaWith rc (chi b) := by
    intro b
    apply State.ext_get
    intro i
    rw [get_iotaWith, get_chi]
    have h1 : b.lane (⟨i.val % 5, by omega⟩ + 1) ⟨i.val / 5, by omega⟩ =
        b.getD (i.val - i.val % 5 + (i.val + 1) % 5) := by
      rw [hlane]; congr 1; simp [Fin.add_def]; omega
    have h2 : b.lane (⟨i.val % 5, by omega⟩ + 2) ⟨i.val / 5, by omega⟩ =
        b.getD (i.val - i.val % 5 + (i.val + 2) % 5) := by
      rw [hlane]; congr 1; simp [Fin.add_def]; omega
    rw [h1, h2, chiIotaD, State.get_ofFn, State.getD_val]
    by_cases h : i.val = 0
    · simp [h, UInt64.xor_assoc]
    · simp [h]
  rw [keccakRoundD, hth, hrp, hci]

/-- **The fast Keccak-f[1600] is EthLib's**, over EthLib's constants. -/
theorem keccakFD_eq (a : State) : keccakFD piTable rhoTable rcList a = keccakF a := by
  have hfold : ∀ (l : List (Fin ROUNDS)) (a : State),
      keccakFD piTable rhoTable (l.map fun ir ↦ RC[ir]) a = l.foldl (fun A ir ↦ round ir A) a := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons ir l ih =>
      intro a
      rw [List.map_cons, keccakFD, List.foldl_cons, ih, keccakRoundD_eq]
      rfl
  have hrc : rcList = (List.finRange ROUNDS).map fun ir ↦ RC[ir] := by
    apply List.ext_getElem (by simp [rcList])
    intro n h1 h2
    simp [rcList]
  rw [hrc, hfold, EthLib.Cryptography.Hash.Keccak.keccakF_eq_rounds, rounds, List.drop_zero,
    List.take_of_length_le (by simp)]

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
