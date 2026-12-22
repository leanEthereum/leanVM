module

public import Spec.Prover.KeccakLayer

/-!
# A round's linear part one bit position at a time, as the Rust computes it

`positions::linear(a, out, xor)` (`crates/keccak256/src/positions.rs`): `pi(rho(theta(a)))` over
any XOR group `T`, position `j = z + 64 * (x + 5 * y)` bit `z` of lane `x + 5 * y`. It forms the
column parities `c` (`parityC`), θ's effects `d` (`thetaD`, `c[x - 1] ^ c[x + 1]` one position
down), then writes each lane's positions after θ to where ρ and π send them. The Rust's `PI` and
`RHO` are the specification's `keccakPi` and `keccakRho`.

The proofs: position `j` of the result is lane `piInv[j / 64]`'s position after θ that ρ rotates
onto it (`linear_getElem`), so a map that takes `xor` to `xor'` commutes with `linear`
(`linear_map`), and on bits `linear` is the specification's `Keccak.linear` read by
`KeccakGkr.bitOf` (`linear_bits`).
-/

@[expose] public section

namespace ProverAsm.Model.Keccak.Sponge

open LeanVM.Parameters LeanVM.Semantics

section Linear

variable {T : Type} (xor : T → T → T)

/-- `c`: the column parities, `c[64x + z]` the XOR of `a[64(x + 5y) + z]` over the rows `y`. -/
def parityC (a : Vector T 1600) : Vector T 320 :=
  Vector.ofFn fun i ↦
    have : i.val / 64 < 5 := by omega
    have : i.val % 64 < 64 := Nat.mod_lt _ (by decide)
    xor (xor (xor (xor a[64 * (i.val / 64) + i.val % 64] a[64 * (i.val / 64 + 5) + i.val % 64])
      a[64 * (i.val / 64 + 10) + i.val % 64]) a[64 * (i.val / 64 + 15) + i.val % 64])
      a[64 * (i.val / 64 + 20) + i.val % 64]

/-- `d`: θ's effect on each column, `d[64x + z] = c[64(x - 1) + z] ^ c[64(x + 1) + z - 1]`. -/
def thetaD (c : Vector T 320) : Vector T 320 :=
  Vector.ofFn fun i ↦
    have : i.val / 64 < 5 := by omega
    have : i.val % 64 < 64 := Nat.mod_lt _ (by decide)
    xor c[64 * ((i.val / 64 + 4) % 5) + i.val % 64] c[64 * ((i.val / 64 + 1) % 5) + (i.val % 64 + 63) % 64]

/-- `linear(a, out, xor)`: lane by lane, position by position, `a` after θ written to where ρ and π
send it. -/
def linear (a out : Vector T 1600) : Vector T 1600 :=
  let d := thetaD xor (parityC xor a)
  (List.finRange 25).foldl (fun out lane ↦ (List.finRange 64).foldl (fun out z ↦
      out.setIfInBounds (64 * keccakPi lane.val + (z.val + keccakRho.getD lane.val 0) % 64)
        (xor a[64 * lane.val + z.val] d[64 * (lane.val % 5) + z.val])) out) out

end Linear

/-! ## Each position's value -/

/-- Where π takes lane `p`'s value from: `keccakPi (piInv[p]) = p`. -/
def piInv : List Nat :=
  [0, 6, 12, 18, 24, 3, 9, 10, 16, 22, 1, 7, 13, 19, 20, 4, 5, 11, 17, 23, 2, 8, 14, 15, 21]

theorem keccakPi_iff : ∀ i < 25, ∀ p < 25, keccakPi i = p ↔ i = piInv.getD p 0 := by decide

theorem piInv_lt : ∀ p < 25, piInv.getD p 0 < 25 := by decide

theorem keccakRho_lt : ∀ i < 25, keccakRho.getD i 0 < 64 := by decide

/-- After writes `f x` for each `x` of `L`, position `j`: the one write that reaches it, or what
was there. -/
theorem getElem_foldl_update {α β : Type} [DecidableEq β] {n : Nat} (f : β → Vector α n → Vector α n) {j : Nat}
    (hj : j < n) (xj : β) (v : α) :
    ∀ (L : List β), (∀ x ∈ L, ∀ o, (f x o)[j] = if x = xj then v else o[j]) →
      ∀ o, (L.foldl (fun o x ↦ f x o) o)[j] = if xj ∈ L then v else o[j]
  | [], _, o => by simp
  | x :: xs, hf, o => by
    rw [List.foldl_cons, getElem_foldl_update f hj xj v xs (fun y hy ↦ hf y (by simp [hy])),
      hf x (by simp)]
    by_cases h1 : xj ∈ xs
    · simp [h1]
    · by_cases h2 : x = xj
      · simp [h2]
      · simp [h1, h2, Ne.symm h2]

theorem getElem_foldl_keep {α β : Type} {n : Nat} (f : β → Vector α n → Vector α n) {j : Nat}
    (hj : j < n) :
    ∀ (L : List β), (∀ x ∈ L, ∀ o, (f x o)[j] = o[j]) → ∀ o, (L.foldl (fun o x ↦ f x o) o)[j] = o[j]
  | [], _, o => rfl
  | x :: xs, hf, o => by
    rw [List.foldl_cons, getElem_foldl_keep f hj xs (fun y hy ↦ hf y (by simp [hy])), hf x (by simp)]

section Linear

variable {T : Type} (xor : T → T → T)

/-- **Position `j` of `linear`**: lane `piInv[j / 64]`'s position `z` after θ, `z` the one ρ
rotates onto `j % 64`. -/
theorem linear_getElem (a out : Vector T 1600) (j : Nat) (hj : j < 1600) :
    have hp := piInv_lt (j / 64) (by omega)
    (linear xor a out)[j] =
      xor a[64 * piInv.getD (j / 64) 0 + (j % 64 + 64 - keccakRho.getD (piInv.getD (j / 64) 0) 0) % 64]
        (thetaD xor (parityC xor a))[64 * (piInv.getD (j / 64) 0 % 5) +
          (j % 64 + 64 - keccakRho.getD (piInv.getD (j / 64) 0) 0) % 64] := by
  intro hp
  -- Lane `src` is the one π sends to lane `j / 64`, and `r` its ρ rotation.
  obtain ⟨src, hsrc⟩ : ∃ src, piInv.getD (j / 64) 0 = src := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, keccakRho.getD src 0 = r := ⟨_, rfl⟩
  have hs : src < 25 := hsrc ▸ hp
  have hr64 : r < 64 := hr ▸ keccakRho_lt _ hs
  have hpi : keccakPi src = j / 64 := (keccakPi_iff _ hs _ (by omega)).mpr hsrc.symm
  simp only [hsrc, hr]
  -- The writes of lane `lane`, at position `j`.
  have hinner : ∀ (lane : Fin 25) (o : Vector T 1600),
      ((List.finRange 64).foldl (fun out z ↦
        out.setIfInBounds (64 * keccakPi lane.val + (z.val + keccakRho.getD lane.val 0) % 64)
          (xor a[64 * lane.val + z.val] (thetaD xor (parityC xor a))[64 * (lane.val % 5) + z.val])) o)[j] =
        if lane = ⟨src, hs⟩ then
          xor a[64 * src + (j % 64 + 64 - r) % 64]
            (thetaD xor (parityC xor a))[64 * (src % 5) + (j % 64 + 64 - r) % 64]
        else o[j] := by
    intro lane o
    by_cases hl : lane = ⟨src, hs⟩
    · subst hl
      simp only [hpi, hr, ↓reduceIte]
      rw [getElem_foldl_update _ (by omega)
        (⟨(j % 64 + 64 - r) % 64, Nat.mod_lt _ (by decide)⟩ : Fin 64) _ _ (fun z _ o ↦ by
            rw [Vector.getElem_setIfInBounds]
            by_cases hz : z.val = (j % 64 + 64 - r) % 64
            · have hz' : z = ⟨(j % 64 + 64 - r) % 64, Nat.mod_lt _ (by decide)⟩ := Fin.ext hz
              subst hz'
              rw [ite_eq_left (by simp only; omega), ite_eq_left rfl]
            · rw [ite_eq_right (by omega), ite_eq_right (fun h ↦ hz (by rw [h]))]),
        ite_eq_left (List.mem_finRange _)]
    · rw [ite_eq_right hl]
      refine getElem_foldl_keep _ (by omega) _ (fun z _ o ↦ ?_) o
      rw [Vector.getElem_setIfInBounds, ite_eq_right]
      intro h
      apply hl
      apply Fin.ext
      have : keccakPi lane.val = j / 64 := by omega
      exact ((keccakPi_iff _ lane.isLt _ (by omega)).mp this).trans hsrc
  unfold linear
  rw [getElem_foldl_update _ (by omega) ⟨src, hs⟩ _ _ (fun lane _ o ↦ hinner lane o),
    ite_eq_left (List.mem_finRange _)]

/-- **A map that takes `xor` to `xor'` commutes with `linear`.** -/
theorem linear_map {U : Type} (xor' : U → U → U) (f : T → U) (hf : ∀ x y, f (xor x y) = xor' (f x) (f y))
    (a out : Vector T 1600) :
    (linear xor a out).map f = linear xor' (a.map f) (out.map f) := by
  apply Vector.ext
  intro j hj
  rw [Vector.getElem_map, linear_getElem, linear_getElem]
  simp only [hf, thetaD, parityC, Vector.getElem_ofFn, Vector.getElem_map]

end Linear

/-! ## On bits, the specification's linear part -/

open LeanVM.Prover.KeccakGkr in
/-- The bits of a state, position `j` bit `j % 64` of lane `j / 64`. -/
def bitsOf (a : KeccakState) : Vector Bool 1600 := Vector.ofFn fun j ↦ bitOf a j.val

theorem getLsbD_rot (x : UInt64) {r : Nat} (hr : r < 64) {z : Nat} (hz : z < 64) :
    (Keccak.rot x r).toBitVec.getLsbD z = x.toBitVec.getLsbD ((z + 64 - r) % 64) := by
  unfold Keccak.rot
  split
  · subst_vars; congr 1; omega
  · have e1 : (x <<< r.toUInt64 ||| x >>> (64 - r).toUInt64).toBitVec = x.toBitVec.rotateLeft r := by
      rw [BitVec.rotateLeft_def, Nat.mod_eq_of_lt hr]
      simp [UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, Nat.mod_eq_of_lt hr,
        BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
      rw [Nat.mod_eq_of_lt (by omega : 64 - r < 64)]
    rw [e1, BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hr]
    split
    · congr 1; omega
    · simp only [hz, decide_true, Bool.true_and]; congr 1; omega

open LeanVM.Prover.KeccakGkr in
theorem bitOf_lane (a : KeccakState) (m z : Nat) (hz : z < 64) :
    bitOf a (64 * m + z) = (Keccak.lane a m).toBitVec.getLsbD z := by
  unfold bitOf
  rw [show (64 * m + z) / 64 = m by omega, show (64 * m + z) % 64 = z by omega]

theorem lane_eq_getElem (a : KeccakState) {i : Nat} (hi : i < 25) : Keccak.lane a i = a[i] := by
  simp [Keccak.lane, hi]

/-- Bit `z` of column `x`'s parity. -/
def parityBit (a : KeccakState) (x z : Nat) : Bool :=
  (Keccak.lane a x).toBitVec.getLsbD z ^^ (Keccak.lane a (x + 5)).toBitVec.getLsbD z ^^
    (Keccak.lane a (x + 10)).toBitVec.getLsbD z ^^ (Keccak.lane a (x + 15)).toBitVec.getLsbD z ^^
    (Keccak.lane a (x + 20)).toBitVec.getLsbD z

/-- Lane `p` of the specification's linear part: lane `piInv[p]` after θ, rotated by its ρ. -/
theorem linear_lane (a : KeccakState) {p : Nat} (hp : p < 25) :
    (Keccak.linear a)[p] =
      Keccak.rot ((Vector.ofFn fun i : Fin 25 ↦ Keccak.lane a i ^^^
          (Vector.ofFn fun x : Fin 5 ↦ Keccak.lane a x ^^^ Keccak.lane a (x + 5) ^^^
            Keccak.lane a (x + 10) ^^^ Keccak.lane a (x + 15) ^^^ Keccak.lane a (x + 20)).toArray.getD
              ((i.val + 4) % 5) 0 ^^^
          Keccak.rot ((Vector.ofFn fun x : Fin 5 ↦ Keccak.lane a x ^^^ Keccak.lane a (x + 5) ^^^
            Keccak.lane a (x + 10) ^^^ Keccak.lane a (x + 15) ^^^ Keccak.lane a (x + 20)).toArray.getD
              ((i.val + 1) % 5) 0) 1)[piInv.getD p 0]'(piInv_lt p hp))
        (keccakRho.getD (piInv.getD p 0) 0) := by
  unfold Keccak.linear
  rw [getElem_foldl_update _ hp (piInv.getD p 0) _ (List.range 25) (fun i hi o ↦ by
      rw [Vector.getElem_setIfInBounds]
      by_cases h : i = piInv.getD p 0
      · subst h
        rw [ite_eq_left ((keccakPi_iff _ (piInv_lt p hp) _ hp).mpr rfl), ite_eq_left rfl,
          lane_eq_getElem _ (piInv_lt p hp)]
      · rw [ite_eq_right (fun e ↦ h ((keccakPi_iff _ (List.mem_range.mp hi) _ hp).mp e)),
          ite_eq_right h]),
    ite_eq_left (List.mem_range.mpr (piInv_lt p hp))]

/-- **On bits, `linear` is the specification's `Keccak.linear`**, whatever `out` held. -/
theorem linear_bits (a : KeccakState) (out : Vector Bool 1600) :
    linear (· ^^ ·) (bitsOf a) out = bitsOf (Keccak.linear a) := by
  apply Vector.ext
  intro j hj
  rw [linear_getElem]
  obtain ⟨src, hsrc⟩ : ∃ src, piInv.getD (j / 64) 0 = src := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, keccakRho.getD src 0 = r := ⟨_, rfl⟩
  have hs : src < 25 := hsrc ▸ piInv_lt _ (by omega)
  have hr64 : r < 64 := hr ▸ keccakRho_lt _ hs
  simp only [hsrc, hr]
  obtain ⟨z, hz⟩ : ∃ z, (j % 64 + 64 - r) % 64 = z := ⟨_, rfl⟩
  have hz64 : z < 64 := hz ▸ Nat.mod_lt _ (by decide)
  simp only [hz]
  -- Both sides are bit `z` of lane `src` after θ.
  have hR : (bitsOf (Keccak.linear a))[j] = (((Keccak.lane a src).toBitVec.getLsbD z ^^
      parityBit a ((src % 5 + 4) % 5) z) ^^ parityBit a ((src % 5 + 1) % 5) ((z + 63) % 64)) := by
    rw [bitsOf, Vector.getElem_ofFn, LeanVM.Prover.KeccakGkr.bitOf,
      lane_eq_getElem _ (by omega), linear_lane a (by omega), getLsbD_rot _ (by rw [hsrc, hr]; exact hr64) (Nat.mod_lt _ (by decide))]
    simp only [hsrc, hr, hz]
    have h4 : (src + 4) % 5 = (src % 5 + 4) % 5 := by omega
    have h1 : (src + 1) % 5 = (src % 5 + 1) % 5 := by omega
    have h63 : (z + 64 - 1) % 64 = (z + 63) % 64 := by omega
    simp only [Vector.getElem_ofFn, UInt64.toBitVec_xor, BitVec.getLsbD_xor, h4, h1]
    rw [getLsbD_rot _ (by decide) hz64, h63]
    simp [Array.getD, Nat.mod_lt _ (show 0 < 5 by decide), parityBit]
  have hb : ∀ m z' (h : 64 * m + z' < 1600), z' < 64 →
      (bitsOf a)[64 * m + z'] = (Keccak.lane a m).toBitVec.getLsbD z' := by
    intro m z' h hz'
    rw [bitsOf, Vector.getElem_ofFn, bitOf_lane _ _ _ hz']
  have hc : ∀ x z' (h : 64 * x + z' < 320), z' < 64 →
      (parityC (· ^^ ·) (bitsOf a))[64 * x + z'] = parityBit a x z' := by
    intro x z' h hz'
    have hq : (64 * x + z') / 64 = x := by omega
    have hm : (64 * x + z') % 64 = z' := by omega
    simp only [parityC, Vector.getElem_ofFn, hq, hm]
    rw [hb _ _ _ hz', hb _ _ _ hz', hb _ _ _ hz', hb _ _ _ hz', hb _ _ _ hz', parityBit]
  have hq : (64 * (src % 5) + z) / 64 = src % 5 := by omega
  have hm : (64 * (src % 5) + z) % 64 = z := by omega
  rw [hR, hb _ _ _ hz64]
  simp only [thetaD, Vector.getElem_ofFn, hq, hm]
  rw [hc _ _ _ hz64, hc _ _ _ (Nat.mod_lt _ (by decide)), Bool.xor_assoc]

end ProverAsm.Model.Keccak.Sponge

end
