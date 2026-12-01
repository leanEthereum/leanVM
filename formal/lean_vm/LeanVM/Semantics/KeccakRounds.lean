module

public import Statement.Keccak
public import EthLib.Cryptography.Proofs.Hash.Keccak.Permutation
import Mathlib.Tactic

open EthLib.Cryptography.Hash.Keccak (State keccakF)

/-!
# The rounds of Keccak-f[1600] on lanes

The statement's Keccak-f[1600] is EthLib's (`keccakF`), and its round `Keccak.round a rc` is
EthLib's θ, ρ, π and χ, then ι with the constant `rc`. The Keccak GKR circuit and the guest
compute the permutation as the `24` rounds over the constants `keccakRC`, each round on the
vector of `25` lanes. This module proves the two agree:

* `keccakF1600_eq_foldl`: Keccak-f[1600] is the fold of `Keccak.round` over `keccakRC`, through
  EthLib's `keccakF.roundsFrom_eq`;
* `round_eq_lanes`: a round with its lanes written out (θ's column parities and their mixes, the
  lane each of ρ and π moves, χ and ι);
* `round_eq_loops`: a round as loops over the lanes, ρ and π as `25` writes at `keccakPi` with the
  offsets `keccakRho`, as the circuit reads it.

`rot` is a rotation by a natural number, which the circuit's proofs use; it is EthLib's `rotl`
below `64` (`rot_eq_rotl`).
-/

@[expose] public section

namespace LeanVM.Semantics.Keccak

open LeanVM.Parameters
open EthLib.Cryptography.Hash.Keccak (State theta rho pi chi iotaWith keccakF rotl RC ROUNDS)

/-- Rotate a lane left by `n < 64` bits. -/
def rot (x : UInt64) (n : ℕ) : UInt64 :=
  if n = 0 then x else (x <<< n.toUInt64) ||| (x >>> (64 - n).toUInt64)

/-- Below `64`, `rot` is EthLib's `rotl`. -/
theorem rot_eq_rotl (x : UInt64) (n : ℕ) (h : n < 64) : rot x n = rotl x n.toUInt64 := by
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

/-- The rotation offsets, by index `x + 5y`. -/
theorem keccakRho_eq :
    keccakRho =
      [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14] :=
  rfl

/-- **A round, its lanes written out.** -/
theorem round_eq_lanes (a : State) (rc : UInt64) :
    round a rc =
    let c0 := State.getD a 0 ^^^ State.getD a 5 ^^^ State.getD a 10 ^^^
        State.getD a 15 ^^^ State.getD a 20
    let c1 := State.getD a 1 ^^^ State.getD a 6 ^^^ State.getD a 11 ^^^
        State.getD a 16 ^^^ State.getD a 21
    let c2 := State.getD a 2 ^^^ State.getD a 7 ^^^ State.getD a 12 ^^^
        State.getD a 17 ^^^ State.getD a 22
    let c3 := State.getD a 3 ^^^ State.getD a 8 ^^^ State.getD a 13 ^^^
        State.getD a 18 ^^^ State.getD a 23
    let c4 := State.getD a 4 ^^^ State.getD a 9 ^^^ State.getD a 14 ^^^
        State.getD a 19 ^^^ State.getD a 24
    let d0 := c4 ^^^ rot c1 1
    let d1 := c0 ^^^ rot c2 1
    let d2 := c1 ^^^ rot c3 1
    let d3 := c2 ^^^ rot c4 1
    let d4 := c3 ^^^ rot c0 1
    let b0 := rot (State.getD a 0 ^^^ d0) 0
    let b1 := rot (State.getD a 6 ^^^ d1) 44
    let b2 := rot (State.getD a 12 ^^^ d2) 43
    let b3 := rot (State.getD a 18 ^^^ d3) 21
    let b4 := rot (State.getD a 24 ^^^ d4) 14
    let b5 := rot (State.getD a 3 ^^^ d3) 28
    let b6 := rot (State.getD a 9 ^^^ d4) 20
    let b7 := rot (State.getD a 10 ^^^ d0) 3
    let b8 := rot (State.getD a 16 ^^^ d1) 45
    let b9 := rot (State.getD a 22 ^^^ d2) 61
    let b10 := rot (State.getD a 1 ^^^ d1) 1
    let b11 := rot (State.getD a 7 ^^^ d2) 6
    let b12 := rot (State.getD a 13 ^^^ d3) 25
    let b13 := rot (State.getD a 19 ^^^ d4) 8
    let b14 := rot (State.getD a 20 ^^^ d0) 18
    let b15 := rot (State.getD a 4 ^^^ d4) 27
    let b16 := rot (State.getD a 5 ^^^ d0) 36
    let b17 := rot (State.getD a 11 ^^^ d1) 10
    let b18 := rot (State.getD a 17 ^^^ d2) 15
    let b19 := rot (State.getD a 23 ^^^ d3) 56
    let b20 := rot (State.getD a 2 ^^^ d2) 62
    let b21 := rot (State.getD a 8 ^^^ d3) 55
    let b22 := rot (State.getD a 14 ^^^ d4) 39
    let b23 := rot (State.getD a 15 ^^^ d0) 41
    let b24 := rot (State.getD a 21 ^^^ d1) 2
    ⟨(b0 ^^^ (~~~ b1 &&& b2)) ^^^ rc,
      b1 ^^^ (~~~ b2 &&& b3),
      b2 ^^^ (~~~ b3 &&& b4),
      b3 ^^^ (~~~ b4 &&& b0),
      b4 ^^^ (~~~ b0 &&& b1),
      b5 ^^^ (~~~ b6 &&& b7),
      b6 ^^^ (~~~ b7 &&& b8),
      b7 ^^^ (~~~ b8 &&& b9),
      b8 ^^^ (~~~ b9 &&& b5),
      b9 ^^^ (~~~ b5 &&& b6),
      b10 ^^^ (~~~ b11 &&& b12),
      b11 ^^^ (~~~ b12 &&& b13),
      b12 ^^^ (~~~ b13 &&& b14),
      b13 ^^^ (~~~ b14 &&& b10),
      b14 ^^^ (~~~ b10 &&& b11),
      b15 ^^^ (~~~ b16 &&& b17),
      b16 ^^^ (~~~ b17 &&& b18),
      b17 ^^^ (~~~ b18 &&& b19),
      b18 ^^^ (~~~ b19 &&& b15),
      b19 ^^^ (~~~ b15 &&& b16),
      b20 ^^^ (~~~ b21 &&& b22),
      b21 ^^^ (~~~ b22 &&& b23),
      b22 ^^^ (~~~ b23 &&& b24),
      b23 ^^^ (~~~ b24 &&& b20),
      b24 ^^^ (~~~ b20 &&& b21)⟩ := by
  simp [round, State.getD, theta, rho, pi, chi, iotaWith, State.xorLane, rot_eq_rotl,
    UInt64.xor_assoc]

/-- Position `p` after writes `g i` at `π i` for each `i` of `l` in turn: the last write there, or
what was there. -/
private theorem getElem_foldl_setIfInBounds {α : Type} {n : ℕ} (π : ℕ → ℕ) (g : ℕ → α) :
    ∀ (l : List ℕ) (b : Vector α n) (p : ℕ) (hp : p < n),
      (l.foldl (fun b i ↦ b.setIfInBounds (π i) (g i)) b)[p] =
        ((l.reverse.find? (π · = p)).map g).getD b[p]
  | [], b, p, hp => by simp
  | i :: l, b, p, hp => by
    rw [List.foldl_cons, getElem_foldl_setIfInBounds π g l _ p hp, List.reverse_cons,
      List.find?_append]
    cases h : l.reverse.find? (π · = p) with
    | none => by_cases hi : π i = p <;> simp [hi]
    | some k => simp

/-- The lane ρ and π move to position `p`: `keccakPi (rhoPiSrc[p]) = p`. -/
private def rhoPiSrc : List ℕ :=
  [0, 6, 12, 18, 24, 3, 9, 10, 16, 22, 1, 7, 13, 19, 20, 4, 5, 11, 17, 23, 2, 8, 14, 15, 21]

private theorem find_keccakPi : ∀ p < 25,
    (List.range 25).reverse.find? (keccakPi · = p) = some (rhoPiSrc.getD p 0) := by decide

private theorem loops_eq_lanes (a : State) (rc : UInt64) :
    (let c : Vector UInt64 5 := Vector.ofFn fun x ↦
        a.getD x ^^^ a.getD (x + 5) ^^^ a.getD (x + 10) ^^^ a.getD (x + 15) ^^^ a.getD (x + 20)
      let cAt := fun x ↦ c.toArray.getD x 0
      let a : State := State.ofFn fun i ↦
        State.getD a i ^^^ cAt ((i.val + 4) % 5) ^^^ rot (cAt ((i.val + 1) % 5)) 1
      let b : State := State.ofFn fun p ↦ ((List.range 25).foldl
        (fun b i ↦ b.setIfInBounds (keccakPi i) (rot (State.getD a i) (keccakRho.getD i 0)))
        (Vector.replicate 25 0))[p]
      let a : State := State.ofFn fun i ↦
        State.getD b i ^^^ (~~~ State.getD b (i.val - i.val % 5 + (i.val + 1) % 5) &&&
          State.getD b (i.val - i.val % 5 + (i.val + 2) % 5))
      a.xorLane 0 rc) =
    let c0 := State.getD a 0 ^^^ State.getD a 5 ^^^ State.getD a 10 ^^^
        State.getD a 15 ^^^ State.getD a 20
    let c1 := State.getD a 1 ^^^ State.getD a 6 ^^^ State.getD a 11 ^^^
        State.getD a 16 ^^^ State.getD a 21
    let c2 := State.getD a 2 ^^^ State.getD a 7 ^^^ State.getD a 12 ^^^
        State.getD a 17 ^^^ State.getD a 22
    let c3 := State.getD a 3 ^^^ State.getD a 8 ^^^ State.getD a 13 ^^^
        State.getD a 18 ^^^ State.getD a 23
    let c4 := State.getD a 4 ^^^ State.getD a 9 ^^^ State.getD a 14 ^^^
        State.getD a 19 ^^^ State.getD a 24
    let d0 := c4 ^^^ rot c1 1
    let d1 := c0 ^^^ rot c2 1
    let d2 := c1 ^^^ rot c3 1
    let d3 := c2 ^^^ rot c4 1
    let d4 := c3 ^^^ rot c0 1
    let b0 := rot (State.getD a 0 ^^^ d0) 0
    let b1 := rot (State.getD a 6 ^^^ d1) 44
    let b2 := rot (State.getD a 12 ^^^ d2) 43
    let b3 := rot (State.getD a 18 ^^^ d3) 21
    let b4 := rot (State.getD a 24 ^^^ d4) 14
    let b5 := rot (State.getD a 3 ^^^ d3) 28
    let b6 := rot (State.getD a 9 ^^^ d4) 20
    let b7 := rot (State.getD a 10 ^^^ d0) 3
    let b8 := rot (State.getD a 16 ^^^ d1) 45
    let b9 := rot (State.getD a 22 ^^^ d2) 61
    let b10 := rot (State.getD a 1 ^^^ d1) 1
    let b11 := rot (State.getD a 7 ^^^ d2) 6
    let b12 := rot (State.getD a 13 ^^^ d3) 25
    let b13 := rot (State.getD a 19 ^^^ d4) 8
    let b14 := rot (State.getD a 20 ^^^ d0) 18
    let b15 := rot (State.getD a 4 ^^^ d4) 27
    let b16 := rot (State.getD a 5 ^^^ d0) 36
    let b17 := rot (State.getD a 11 ^^^ d1) 10
    let b18 := rot (State.getD a 17 ^^^ d2) 15
    let b19 := rot (State.getD a 23 ^^^ d3) 56
    let b20 := rot (State.getD a 2 ^^^ d2) 62
    let b21 := rot (State.getD a 8 ^^^ d3) 55
    let b22 := rot (State.getD a 14 ^^^ d4) 39
    let b23 := rot (State.getD a 15 ^^^ d0) 41
    let b24 := rot (State.getD a 21 ^^^ d1) 2
    ⟨(b0 ^^^ (~~~ b1 &&& b2)) ^^^ rc,
      b1 ^^^ (~~~ b2 &&& b3),
      b2 ^^^ (~~~ b3 &&& b4),
      b3 ^^^ (~~~ b4 &&& b0),
      b4 ^^^ (~~~ b0 &&& b1),
      b5 ^^^ (~~~ b6 &&& b7),
      b6 ^^^ (~~~ b7 &&& b8),
      b7 ^^^ (~~~ b8 &&& b9),
      b8 ^^^ (~~~ b9 &&& b5),
      b9 ^^^ (~~~ b5 &&& b6),
      b10 ^^^ (~~~ b11 &&& b12),
      b11 ^^^ (~~~ b12 &&& b13),
      b12 ^^^ (~~~ b13 &&& b14),
      b13 ^^^ (~~~ b14 &&& b10),
      b14 ^^^ (~~~ b10 &&& b11),
      b15 ^^^ (~~~ b16 &&& b17),
      b16 ^^^ (~~~ b17 &&& b18),
      b17 ^^^ (~~~ b18 &&& b19),
      b18 ^^^ (~~~ b19 &&& b15),
      b19 ^^^ (~~~ b15 &&& b16),
      b20 ^^^ (~~~ b21 &&& b22),
      b21 ^^^ (~~~ b22 &&& b23),
      b22 ^^^ (~~~ b23 &&& b24),
      b23 ^^^ (~~~ b24 &&& b20),
      b24 ^^^ (~~~ b20 &&& b21)⟩ := by
  have hget : ∀ (f : Fin 25 → UInt64) (m : ℕ),
      (State.ofFn f).getD m = if h : m < 25 then f ⟨m, h⟩ else 0 := by
    intro f m
    split_ifs with h
    · exact State.get_ofFn f ⟨m, h⟩
    · exact State.getD_of_le _ (by omega)
  apply State.ext_get
  intro ⟨j, hj⟩
  simp only [State.get_xorLane, State.get_ofFn]
  interval_cases j
  all_goals simp only [hget, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dite_true,
    reduceIte, Nat.succ_ne_zero, OfNat.ofNat_ne_zero, getElem_foldl_setIfInBounds, find_keccakPi,
    rhoPiSrc, List.getD_cons_zero, List.getD_cons_succ, Option.map_some, Option.getD_some,
    keccakRho_eq, Vector.toArray_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, zero_add,
    Nat.zero_mod, tsub_self, Nat.ofNat_pos, Fin.getElem_fin, Vector.getElem_replicate]
  all_goals (simp only [UInt64.xor_assoc]; rfl)

/-- **θ, ρ and π, as loops over the lanes**: EthLib's linear steps are θ by the column parities,
then ρ and π as `25` writes. -/
theorem linear_eq_loops (a : State) :
    pi (rho (theta a)) =
      let c : Vector UInt64 5 := Vector.ofFn fun x ↦
        a.getD x ^^^ a.getD (x + 5) ^^^ a.getD (x + 10) ^^^ a.getD (x + 15) ^^^ a.getD (x + 20)
      let cAt := fun x ↦ c.toArray.getD x 0
      let a : State := State.ofFn fun i ↦
        State.getD a i ^^^ cAt ((i.val + 4) % 5) ^^^ rot (cAt ((i.val + 1) % 5)) 1
      State.ofFn fun p ↦ ((List.range 25).foldl
        (fun b i ↦ b.setIfInBounds (keccakPi i) (rot (State.getD a i) (keccakRho.getD i 0)))
        (Vector.replicate 25 0))[p] := by
  have hget : ∀ (f : Fin 25 → UInt64) (m : ℕ),
      (State.ofFn f).getD m = if h : m < 25 then f ⟨m, h⟩ else 0 := by
    intro f m
    split_ifs with h
    · exact State.get_ofFn f ⟨m, h⟩
    · exact State.getD_of_le _ (by omega)
  apply State.ext_get
  intro ⟨j, hj⟩
  simp only [State.get_ofFn]
  interval_cases j
  all_goals simp only [hget, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true,
    getElem_foldl_setIfInBounds, find_keccakPi, rhoPiSrc, List.getD_cons_zero, List.getD_cons_succ,
    Option.map_some, Option.getD_some, keccakRho_eq, Vector.toArray_ofFn,
    Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, zero_add, Nat.ofNat_pos, Fin.getElem_fin,
    Vector.getElem_replicate]
  all_goals (simp only [State.get, State.getD, pi, rho, theta, rot_eq_rotl, Nat.reduceLT,
    UInt64.xor_assoc]; rfl)

/-- **A round, as loops over the lanes**: θ, then ρ and π as `25` writes, then χ and ι. -/
theorem round_eq_loops (a : State) (rc : UInt64) :
    round a rc =
      let c : Vector UInt64 5 := Vector.ofFn fun x ↦
        a.getD x ^^^ a.getD (x + 5) ^^^ a.getD (x + 10) ^^^ a.getD (x + 15) ^^^ a.getD (x + 20)
      let cAt := fun x ↦ c.toArray.getD x 0
      let a : State := State.ofFn fun i ↦
        State.getD a i ^^^ cAt ((i.val + 4) % 5) ^^^ rot (cAt ((i.val + 1) % 5)) 1
      let b : State := State.ofFn fun p ↦ ((List.range 25).foldl
        (fun b i ↦ b.setIfInBounds (keccakPi i) (rot (State.getD a i) (keccakRho.getD i 0)))
        (Vector.replicate 25 0))[p]
      let a : State := State.ofFn fun i ↦
        State.getD b i ^^^ (~~~ State.getD b (i.val - i.val % 5 + (i.val + 1) % 5) &&&
          State.getD b (i.val - i.val % 5 + (i.val + 2) % 5))
      a.xorLane 0 rc :=
  (round_eq_lanes a rc).trans (loops_eq_lanes a rc).symm

/-- Rounds `i` to `23` of EthLib's Keccak-f[1600] are the fold of `round` over the constants from
`i`. -/
theorem roundsFrom_eq_foldl (i : ℕ) (a : State) :
    keccakF.roundsFrom i a = (keccakRC.drop i).foldl round a := by
  induction h : 24 - i generalizing i a with
  | zero =>
    rw [keccakF.roundsFrom_eq, dite_eq_right (fun hi ↦ by simp [ROUNDS] at hi; omega),
      List.drop_eq_nil_of_le (by rw [show keccakRC.length = 24 from rfl]; omega), List.foldl_nil]
  | succ n ih =>
    have hi : i < ROUNDS := by simp [ROUNDS]; omega
    rw [keccakF.roundsFrom_eq, dite_eq_left hi]
    have hd : keccakRC.drop i = RC[i] :: keccakRC.drop (i + 1) := by
      rw [keccakRC, List.drop_eq_getElem_cons (by simpa using hi)]
      simp
    rw [hd, List.foldl_cons, ← ih (i + 1) _ (by omega)]
    rfl

end LeanVM.Semantics.Keccak

namespace LeanVM.Semantics

open LeanVM.Parameters

/-- **Keccak-f[1600] is the `24` rounds over `keccakRC`**, each `Keccak.round`. -/
theorem keccakF1600_eq_foldl (a : State) : keccakF a = keccakRC.foldl Keccak.round a :=
  Keccak.roundsFrom_eq_foldl 0 a

end LeanVM.Semantics

end
