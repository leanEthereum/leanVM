module

public import LeanVM.Protocol.Keccak.Rmfe
public import LeanVM.Protocol.Keccak.Multilinear
import LeanVM.ToMathlib.Finset
public import LeanVM.Protocol.EndToEnd.Front.FlockMech
public import LeanVM.Protocol.Verifier.KeccakPack
public import LeanVM.Protocol.EndToEnd.Complete.Sumcheck
import LeanVM.Protocol.Keccak.Linear

open EthLib.Cryptography.Hash.Keccak (RC State lambda chi iotaWith bitIndex laneIndex_val bit_chi
  bit_iotaWith)

-- LeanVM/Protocol/Keccak/LayerAlg.lean
section

/-!
# A layer: the product polynomial

States are given by segment `m` and step `x` (`States`); `st(m, x, j)` is bit `j` of a state,
EthLib's `State.bit` at `j`. A claim
`(value, μ, point, w)` on states `st` (`ClaimTrue`, `doc/leanvm` eq. `keccak:eq:claim` with the
segment coordinate of §`keccak:segments`) is

  `value = Σ_{z < 2^(P+1)} eq(point, z) Σ_{i < 16} μ_i Σ_{j < 1600} w_j · st(m, x, j)`,

`z = y + 2^P·m` (pack `y`, segment `m`), step `x = i + 16y`. For a layer at `step`, the states
after the round are EthLib's λ, χ, then ι with `layerRC step m`, of the states `T` before it
(`afterRound`); with `b = λ(T)` the bits entering χ and `S_{z,j} = Σ_i b(z, i, j)·emb_i` the
honest product polynomial is (`Gpoly`, eq. `keccak:eq:product`)

  `G = Σ_z eq(point, z) Σ_j w_j (κ·S_{z,j} + (κ + S_{z,j+1})·S_{z,j+2})`,  `κ = Σ_i emb_i`.

* `claimSum_round`: the claim's sum on the states after the round is
  `Σ_i μ_i · projE_i(G) + (Σ_m eq(point_P, m)·ι_m(w)) · Σ_i μ_i` (eq. `keccak:eq:projection`);
* `iota_eq`: the verifier's `iota` is `Σ_m eq(point_P, m)·ι_m(w)`;
* `eval_Gpoly`: `G(s)` is the χ of the packs' states at `s` (eq. `keccak:eq:at-s`);
* `natDegree_Gpoly`: `G` has degree at most `46`.
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Complete Finset Polynomial

@[expose] public section

/-! ## Claims -/

/-- States by segment and step. -/
abbrev States : Type := ℕ → ℕ → State

/-- The state of the index `z` (pack `z mod 2^P`, segment `z / 2^P`) and instance `i`. -/
def stAt (st : States) (P z i : ℕ) : State := st (z / 2 ^ P) (i + 16 * (z % 2 ^ P))

/-- A claim's sum on the states `st`. -/
def claimSum (st : States) (P : ℕ) (point mu w : List E) : E :=
  ∑ z ∈ range (2 ^ (P + 1)), eqAt point z * ∑ i ∈ range 16, mu.getD i 0 *
    ∑ j ∈ range 1600, w.getD j 0 * bitE ((stAt st P z i).bit (Fin.ofNat 1600 j))

/-- **A true claim** on the states `st`. -/
def ClaimTrue (st : States) (P : ℕ) (c : KeccakClaim) : Prop :=
  c.value = claimSum st P c.point c.mu c.weights

/-- A claim's sum reads the states at segments `0, 1` only. -/
theorem claimSum_congr {st st' : States} (P : ℕ)
    (h : ∀ m x, m < 2 → st m x = st' m x) (point mu w : List E) :
    claimSum st P point mu w = claimSum st' P point mu w := by
  unfold claimSum
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hm : z / 2 ^ P < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have := Finset.mem_range.1 hz
    rw [pow_succ] at this
    linarith
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun i _ ↦ congrArg (HMul.hMul _)
    (Finset.sum_congr rfl fun j _ ↦ ?_))
  rw [stAt, stAt, h _ _ hm]

/-- The round constant of segment `m` at layer `step` (`crates/verifier/src/keccak.rs`): round
`12(m + 1) - step - 1`. -/
def layerRC (step m : ℕ) : UInt64 := RC.toList.getD (keccakDepth * (m + 1) - step - 1) 0

/-- The states after the layer's round: EthLib's λ, χ, then ι with the layer's constant. -/
def afterRound (T : States) (step : ℕ) : States := fun m x ↦
  iotaWith (layerRC step m) (chi (lambda (T m x)))

/-! ## The product polynomial -/

/-- A pack's bits entering χ at position `j`, embedded: `Σ_i b(z, i, j)·emb_i`. -/
noncomputable def SP (T : States) (P z j : ℕ) : E[X] :=
  ∑ i ∈ range 16, C (bitE ((lambda (stAt T P z i)).bit (Fin.ofNat 1600 j))) * embP i

/-- `κ = emb(1, …, 1)`. -/
noncomputable def kP : E[X] := ∑ i ∈ range 16, C 1 * embP i

/-- χ on the packs' embeddings at position `j`. -/
noncomputable def Gterm (T : States) (P z j : ℕ) : E[X] :=
  kP * SP T P z j + (kP + SP T P z (keccakAlong j 1)) * SP T P z (keccakAlong j 2)

/-- **The honest product polynomial**. -/
noncomputable def Gpoly (T : States) (P : ℕ) (point w : List E) : E[X] :=
  ∑ z ∈ range (2 ^ (P + 1)), C (eqAt point z) *
    ∑ j ∈ range 1600, C (w.getD j 0) * Gterm T P z j

theorem kP_add_SP (T : States) (P z j : ℕ) :
    kP + SP T P z j =
      ∑ i ∈ range 16, C (1 + bitE ((lambda (stAt T P z i)).bit (Fin.ofNat 1600 j))) * embP i := by
  rw [kP, SP, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [C_add]; ring

/-- The projection of χ on the embeddings is χ on bits. -/
theorem projE_Gterm (T : States) (P z : ℕ) {j i : ℕ} (hj : j < 1600) (hi : i < 16) :
    projE (rmfeProject.getD i 0) (Gterm T P z j) =
      bitE ((chi (lambda (stAt T P z i))).bit (Fin.ofNat 1600 j)) := by
  -- Position `j` is bit `(x, y, z)`; `keccakAlong j k` is bit `(x + k, y, z)`.
  obtain ⟨x, y, c, hjv⟩ : ∃ (x y : Fin 5) (c : Fin 64), (bitIndex x y c).val = j :=
    ⟨⟨j / 64 % 5, by omega⟩, ⟨j / 64 / 5, by omega⟩, ⟨j % 64, by omega⟩,
      by simp only [bitIndex, laneIndex_val]; omega⟩
  have hj' : Fin.ofNat 1600 j = bitIndex x y c := Fin.ext (by rw [Fin.val_ofNat, ← hjv]; omega)
  have ha : ∀ k, Fin.ofNat 1600 (keccakAlong j k) = bitIndex (x + Fin.ofNat 5 k) y c := fun k ↦
    Fin.ext (by rw [Fin.val_ofNat, ← hjv, keccakAlong_bitIndex]; omega)
  rw [Gterm, projE_add, kP_add_SP, kP, SP, SP, projE_bilin hi, projE_bilin hi, hj', ha 1, ha 2,
    bit_chi]
  rw [bitE_xor, bitE_and, bitE_not, one_mul]
  rfl

theorem projE_Gpoly (T : States) (P : ℕ) (point w : List E) {i : ℕ} (hi : i < 16) :
    projE (rmfeProject.getD i 0) (Gpoly T P point w) =
      ∑ z ∈ range (2 ^ (P + 1)), eqAt point z *
        ∑ j ∈ range 1600, w.getD j 0 *
            bitE ((chi (lambda (stAt T P z i))).bit (Fin.ofNat 1600 j)) := by
  rw [Gpoly, projE_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [projE_C_mul, projE_sum]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j hj ↦ ?_)
  rw [projE_C_mul, projE_Gterm T P z (Finset.mem_range.1 hj) hi]

theorem natDegree_SP (T : States) (P z j : ℕ) : (SP T P z j).natDegree ≤ 23 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (natDegree_C_mul_le _ _).trans (embP_natDegree i)

theorem natDegree_kP : kP.natDegree ≤ 23 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (natDegree_C_mul_le _ _).trans (embP_natDegree i)

theorem natDegree_Gterm (T : States) (P z j : ℕ) : (Gterm T P z j).natDegree ≤ 46 := by
  unfold Gterm
  refine natDegree_add_le_of_degree_le ?_ ?_
  · exact natDegree_mul_le_of_le natDegree_kP (natDegree_SP T P z j)
  · exact natDegree_mul_le_of_le (natDegree_add_le_of_degree_le natDegree_kP (natDegree_SP _ _ _ _))
      (natDegree_SP T P z _)

theorem natDegree_Gpoly (T : States) (P : ℕ) (point w : List E) :
    (Gpoly T P point w).natDegree ≤ 46 :=
  natDegree_sum_le_of_forall_le _ _ fun z _ ↦ (natDegree_C_mul_le _ _).trans
    (natDegree_sum_le_of_forall_le _ _ fun j _ ↦ (natDegree_C_mul_le _ _).trans
      (natDegree_Gterm T P z j))

/-! ## The projection check -/

/-- ι's weight: `Σ_{z < 64, RC bit z} w_z`. -/
def iotaW (rc : UInt64) (w : List E) : E :=
  ∑ z ∈ range 64, if rc.toNat.testBit z then w.getD z 0 else 0

theorem sum_iotaB (rc : UInt64) (w : List E) :
    ∑ j ∈ range 1600, w.getD j 0 * bitE (decide (j < 64) && rc.toBitVec.getLsbD j) =
      iotaW rc w := by
  rw [show 1600 = 64 + 1536 from rfl, Finset.sum_range_add]
  have h2 : ∑ x ∈ range 1536,
      w.getD (64 + x) 0 * bitE (decide (64 + x < 64) && rc.toBitVec.getLsbD (64 + x)) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by simp
  rw [h2, add_zero, iotaW]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  have e : rc.toNat.testBit z = rc.toBitVec.getLsbD z := rfl
  rw [e]
  cases rc.toBitVec.getLsbD z <;> simp [hz']

/-- A sum over the (pack, segment) indices of a function of the segment. -/
theorem sum_segment {P : ℕ} {point : List E} (hpt : point.length = P + 1) (f : ℕ → E) :
    ∑ z ∈ range (2 ^ (P + 1)), eqAt point z * f (z / 2 ^ P) =
      ∑ m ∈ range 2, eqAt (point.drop P) m * f m := by
  have hsplit : point = point.take P ++ point.drop P := (List.take_append_drop P point).symm
  have htl : (point.take P).length = P := by simp [hpt]
  rw [pow_succ, mul_comm, Finset.sum_range_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  have h1 : ∀ y ∈ range (2 ^ P), eqAt point (2 ^ P * m + y) * f ((2 ^ P * m + y) / 2 ^ P) =
      eqAt (point.take P) y * (eqAt (point.drop P) m * f m) := by
    intro y hy
    have hy' := Finset.mem_range.1 hy
    have hd : (2 ^ P * m + y) / 2 ^ P = m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hy', zero_add]
    conv_lhs => rw [hsplit]
    rw [eqAt_append, htl, hd, eqAt_mod (point.take P), htl,
      Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy']
    ring
  have hs : ∑ y ∈ range (2 ^ P), eqAt (point.take P) y = 1 := by
    have := sum_eqAt (point.take P); rwa [htl] at this
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, hs, one_mul]

/-- The claim's sum after the round: the projection of `G` and ι's known bits
(eq. `keccak:eq:projection`). -/
theorem claimSum_round (T : States) (step P : ℕ) (point mu w : List E)
    (hpt : point.length = P + 1) :
    claimSum (afterRound T step) P point mu w =
      ∑ i ∈ range 16, mu.getD i 0 * projE (rmfeProject.getD i 0) (Gpoly T P point w) +
        (∑ m ∈ range 2, eqAt (point.drop P) m * iotaW (layerRC step m) w) *
          ∑ i ∈ range 16, mu.getD i 0 := by
  have hb : ∀ z i j, j < 1600 → bitE ((stAt (afterRound T step) P z i).bit (Fin.ofNat 1600 j)) =
      bitE ((chi (lambda (stAt T P z i))).bit (Fin.ofNat 1600 j)) +
        bitE (decide (j < 64) && (layerRC step (z / 2 ^ P)).toBitVec.getLsbD j) := by
    intro z i j hj
    rw [show stAt (afterRound T step) P z i =
      iotaWith (layerRC step (z / 2 ^ P)) (chi (lambda (stAt T P z i))) from rfl, bit_iotaWith,
      bitE_xor, Fin.val_ofNat, Nat.mod_eq_of_lt hj]
  have e1 : claimSum (afterRound T step) P point mu w =
      ∑ z ∈ range (2 ^ (P + 1)), eqAt point z * ∑ i ∈ range 16, mu.getD i 0 *
        ∑ j ∈ range 1600, w.getD j 0 *
          bitE ((chi (lambda (stAt T P z i))).bit (Fin.ofNat 1600 j)) +
      ∑ z ∈ range (2 ^ (P + 1)), eqAt point z * (∑ i ∈ range 16, mu.getD i 0) *
        iotaW (layerRC step (z / 2 ^ P)) w := by
    rw [claimSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have : ∑ i ∈ range 16, mu.getD i 0 * ∑ j ∈ range 1600, w.getD j 0 *
          bitE ((stAt (afterRound T step) P z i).bit (Fin.ofNat 1600 j)) =
        ∑ i ∈ range 16, mu.getD i 0 * ∑ j ∈ range 1600, w.getD j 0 *
          bitE ((chi (lambda (stAt T P z i))).bit (Fin.ofNat 1600 j)) +
        (∑ i ∈ range 16, mu.getD i 0) * iotaW (layerRC step (z / 2 ^ P)) w := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_add, ← sum_iotaB, ← Finset.sum_add_distrib]
      exact congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j hj ↦ by
        rw [hb z i j (Finset.mem_range.1 hj), mul_add])
    rw [this]
    ring
  have p1 : ∑ i ∈ range 16, mu.getD i 0 * projE (rmfeProject.getD i 0) (Gpoly T P point w) =
      ∑ z ∈ range (2 ^ (P + 1)), eqAt point z * ∑ i ∈ range 16, mu.getD i 0 *
        ∑ j ∈ range 1600, w.getD j 0 *
            bitE ((chi (lambda (stAt T P z i))).bit (Fin.ofNat 1600 j)) := by
    have h : ∀ i ∈ range 16, mu.getD i 0 * projE (rmfeProject.getD i 0) (Gpoly T P point w) =
        mu.getD i 0 * ∑ z ∈ range (2 ^ (P + 1)), eqAt point z *
          ∑ j ∈ range 1600, w.getD j 0 *
              bitE ((chi (lambda (stAt T P z i))).bit (Fin.ofNat 1600 j)) :=
      fun i hi ↦ by rw [projE_Gpoly T P point w (Finset.mem_range.1 hi)]
    rw [Finset.sum_congr rfl h]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
  have p2 : ∑ z ∈ range (2 ^ (P + 1)), eqAt point z * (∑ i ∈ range 16, mu.getD i 0) *
        iotaW (layerRC step (z / 2 ^ P)) w =
      (∑ m ∈ range 2, eqAt (point.drop P) m * iotaW (layerRC step m) w) *
        ∑ i ∈ range 16, mu.getD i 0 := by
    rw [← sum_segment hpt (fun m ↦ iotaW (layerRC step m) w), Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  rw [e1, p1, p2]

/-- **The verifier's `iota`** (`keccak.rs`). -/
theorem iota_eq (step P : ℕ) (point w : List E) (hpt : point.length = P + 1) :
    sumE ((List.range keccakSegments).map fun segment ↦
      (eqKernel (point.drop P)).getD segment 0 *
        sumE ((List.range 64).filterMap fun z ↦
          if (RC.toList.getD (keccakDepth * (segment + 1) - step - 1) 0).toNat.testBit z then
            some (w.getD z 0) else none)) =
      ∑ m ∈ range 2, eqAt (point.drop P) m * iotaW (layerRC step m) w := by
  have hl : (point.drop P).length = 1 := by simp [hpt]
  rw [sumE_eq_sum, ← Finset.sum_range_eq_sum_map_range, show keccakSegments = 2 from rfl]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [eqKernel_getD, hl, ite_eq_left (by simpa using hm), sumE_filterMap_range]
  rfl

/-! ## The value at the evaluation point -/

/-- A pack's state entering χ at `s`: `Σ_i emb_i(s)·b(z, i, j)`. -/
noncomputable def Shat0 (T : States) (P : ℕ) (s : E) (z j : ℕ) : E :=
  ∑ i ∈ range 16, (embP i).eval s * bitE ((lambda (stAt T P z i)).bit (Fin.ofNat 1600 j))

/-- `κ(s) = Σ_i emb_i(s)`. -/
noncomputable def kappaAt (s : E) : E := ∑ i ∈ range 16, (embP i).eval s

/-- **`G(s)`** is χ of the packs' states at `s` (eq. `keccak:eq:at-s`). -/
theorem eval_Gpoly (T : States) (P : ℕ) (point w : List E) (s : E) :
    (Gpoly T P point w).eval s =
      ∑ z ∈ range (2 ^ (P + 1)), eqAt point z * ∑ j ∈ range 1600, w.getD j 0 *
        (kappaAt s * Shat0 T P s z j + (kappaAt s + Shat0 T P s z (keccakAlong j 1)) *
          Shat0 T P s z (keccakAlong j 2)) := by
  simp only [Gpoly, Gterm, kP, SP, eval_finsetSum, eval_mul, eval_C, eval_add,
    one_mul, Shat0, kappaAt]
  refine Finset.sum_congr rfl fun z _ ↦ congrArg (HMul.hMul _) (Finset.sum_congr rfl fun j _ ↦
    congrArg (HMul.hMul _) ?_)
  simp only [mul_comm]

/-- The coefficients of `G`, as the honest prover sends them. -/
@[irreducible] noncomputable def gList (G : E[X]) : List E := (List.range 47).map G.coeff

theorem gList_length (G : E[X]) : (gList G).length = 47 := by simp [gList]

theorem gList_getD (G : E[X]) {c : ℕ} (hc : c < 47) : (gList G).getD c 0 = G.coeff c := by
  simp [gList, List.getD_eq_getElem?_getD, hc]

theorem polyEval_gList {G : E[X]} (hG : G.natDegree ≤ 46) (s : E) :
    polyEval (gList G) s = G.eval s := by
  rw [polyEval_eq_sum, gList_length, eval_eq_sum_range' (n := 47) (by omega)]
  exact Finset.sum_congr rfl fun c hc ↦ by rw [gList_getD G (Finset.mem_range.1 hc)]

end
end LeanVM.Protocol.KeccakGkr

end

-- LeanVM/Protocol/Keccak/Rounds.lean
section

/-!
# Sumcheck rounds as specifications

A sumcheck is stated for a family `F q acc` of claims, one per candidate `q` and per list `acc`
of challenges drawn so far: the running claim should be `F q acc`. The family is a valid
sumcheck family when, for each `acc`, `x ↦ F q (acc ++ [x])` is a polynomial of degree `d`
(`PolyLE`) and splits `F q acc` as the round's check reads it.

* `sz_escape`: two distinct polynomials of degree `d` agree at `d` points at most:
  `avgE [p(c) = q(c)] ≤ d/|E|` (`errE d`).
* `roundSpec`: the reads of `sumcheckRoundPoly` keep doom and return a message that passes
  the round's check (`RoundSplit`, by construction: the derived coefficient).
* `sumcheckSpec` (plain rounds, `crates/verifier/src/transcript.rs`): from doom of
  `claim = F q acc`, to doom
  of `final = F q (acc ++ point)`; each challenge escapes at `L₀ · d/|E|`.
* `packSpec` (`keccakPackRounds`, `crates/verifier/src/keccak.rs`): the normalized equality-mode rounds, from doom of `value = F q acc` to doom of `value' = F q (acc ++ point)`. Each challenge uses the conservative bound `L₀ · (d + 1)/|E|`, matching the deployed grinding schedule.
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete Polynomial
open scoped ENNReal

@[expose] public section

/-! ## Schwartz–Zippel -/

/-- The error of a degree-`d` check: `d/|E|`. -/
noncomputable def errE (d : ℕ) : ℝ≥0∞ := d * (Fintype.card E : ℝ≥0∞)⁻¹

theorem errE_mono {d d' : ℕ} (h : d ≤ d') : errE d ≤ errE d' := by
  unfold errE; gcongr

/-- **Schwartz–Zippel** in one variable: distinct polynomials of degree `d` agree at a fraction
`d/|E|` of the points at most. -/
theorem sz_escape {p q : E[X]} (hne : p ≠ q) {d : ℕ} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    avgE (fun c ↦ indE (p.eval c = q.eval c)) ≤ errE d := by
  classical
  rw [← card_filter_eq_avgE, errE, mul_comm]
  gcongr
  have hsub : p - q ≠ 0 := sub_ne_zero.2 hne
  have hdeg : (p - q).natDegree ≤ d := (natDegree_sub_le p q).trans (max_le hp hq)
  have hcard : (Finset.univ.filter fun c ↦ p.eval c = q.eval c).card ≤ (p - q).natDegree := by
    refine card_le_degree_of_subset_roots fun z hz ↦ ?_
    rw [mem_roots hsub, IsRoot, eval_sub, sub_eq_zero]
    exact (Finset.mem_filter.1 hz).2
  exact_mod_cast hcard.trans hdeg

/-- A message as a polynomial. -/
noncomputable def listPoly (l : List E) : E[X] :=
  ∑ c ∈ Finset.range l.length, C (l.getD c 0) * X ^ c

theorem eval_listPoly (l : List E) (x : E) : (listPoly l).eval x = polyEval l x := by
  rw [polyEval_eq_sum, listPoly, eval_finsetSum]
  simp

theorem natDegree_listPoly (l : List E) : (listPoly l).natDegree ≤ l.length - 1 := by
  unfold listPoly
  refine natDegree_sum_le_of_forall_le _ _ fun c hc ↦ ?_
  have := Finset.mem_range.1 hc
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- A message that agrees with a polynomial of degree at most `d` at every point, and the
escape of its challenge when it does not. -/
theorem msg_escape {msg : List E} {d : ℕ} (hd : msg.length - 1 ≤ d) {f : E → E}
    (hf : PolyLE d f) (hne : ¬ ∀ x, polyEval msg x = f x) (g : E → E) {k : ℕ} (hg : PolyLE k g)
    (hg0 : ∃ x, g x ≠ 0) :
    avgE (fun c ↦ indE (g c * polyEval msg c = g c * f c)) ≤ errE (d + k) := by
  obtain ⟨P, hP, hfP⟩ := hf
  obtain ⟨Q, hQ, hgQ⟩ := hg
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := hg0
    exact hx (by simp [hgQ])
  have hne' : listPoly msg ≠ P := by
    rintro h
    exact hne fun x ↦ by rw [← eval_listPoly, h, hfP]
  have hne'' : Q * listPoly msg ≠ Q * P := fun h ↦ hne' (mul_left_cancel₀ hQ0 h)
  refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ?_).trans (sz_escape hne'' (d := d + k) ?_ ?_)
  · rw [eval_mul, eval_mul, eval_listPoly, ← hgQ, ← hfP]; exact hc
  · exact (natDegree_mul_le).trans (by have := natDegree_listPoly msg; omega)
  · exact (natDegree_mul_le).trans (by omega)

/-! ## The round polynomial's reads -/

variable {β : Type} {C : List Ev → Set β} {εmax T : ℝ≥0∞}

/-- `n` reads keep doom; lead `T` (the reads' own lead is `0` when `n > 0`). -/
noncomputable def readNSpec (hst : Stable C) (A : β → Prop) (hT : T ≤ εmax) :
    (n : ℕ) → Spec (VerifierProgram.readScalars n) (Doomed C A) (fun xs h ↦ xs.length = n ∧ Doomed C A h) εmax T T
  | 0 => (Spec.ret (Post := fun xs h ↦ xs.length = 0 ∧ Doomed C A h) []).mono
      (fun _ h ↦ ⟨rfl, h⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1 => (doomReadN hst A hT n).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

theorem split_none (c0 claim : E) (tail : List E) :
    RoundSplit none claim (polyEval (c0 :: (claim + sumE tail) :: tail) 0)
      (polyEval (c0 :: (claim + sumE tail) :: tail) 1) := by
  rw [RoundSplit, polyEval_zero_cons, polyEval_one, sumE_eq_sum]
  simp only [List.sum_cons]
  linear_combination (CharTwo.two_eq_zero (R := E)) * (c0 + tail.sum)

theorem split_some (r claim : E) (tail : List E) :
    RoundSplit (some r) claim (polyEval ((claim + r * sumE tail) :: tail) 0)
      (polyEval ((claim + r * sumE tail) :: tail) 1) := by
  rw [RoundSplit, polyEval_zero_cons, polyEval_one, sumE_eq_sum]
  simp only [List.sum_cons]
  linear_combination (CharTwo.two_eq_zero (R := E)) * (r * claim + r * r * tail.sum + r * tail.sum)

/-- A grind adds no commitment. -/
theorem commits_grindEvs (b : ℕ) : commits (Spec.grindEvs b) = [] := by
  unfold Spec.grindEvs
  split <;> rfl

/-- **A grind keeps doom**, and what else the history carries; the lead is the follower's at
zero bits, `0` otherwise. -/
noncomputable def doomGrind (hst : Stable C) (A : β → Prop) (Q : Prop) (b : ℕ)
    (hT : (2 : ℝ≥0∞)⁻¹ ^ b * T ≤ εmax) :
    Spec (VerifierProgram.grindProofOfWork b) (fun h ↦ Q ∧ Doomed C A h)
      (fun _ h ↦ Q ∧ Doomed C A h) εmax (if b = 0 then T else 0) T :=
  Spec.grindP b (fun _ hp ↦ ⟨hp.1, (Doomed.append hst (commits_grindEvs b)).mpr hp.2⟩) hT

/-- A bound on the follower's lead bounds it discounted. -/
theorem discount_le (b : ℕ) (hT : T ≤ εmax) : (2 : ℝ≥0∞)⁻¹ ^ b * T ≤ εmax :=
  le_trans (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (by norm_num))) hT

/-- The grind before a layer's evaluation point, for the product's degree `46`, is of three
bits. -/
theorem grindingBits_product : grindingBits (productBits - 1) = 3 := by
  have h : Nat.log2 45 = 5 := by
    rw [Nat.log2_eq_iff (by norm_num)]
    norm_num
  simp [grindingBits, securityBits, productBits, embedBits, h]

theorem grindLead_le' (b : ℕ) (hT : T ≤ εmax) : (if b = 0 then T else 0) ≤ εmax := by
  split
  · exact hT
  · exact zero_le

/-- **A round's message**: the reads keep doom, and the message the program builds passes the
round's check; the grind for the round's degree that follows (zero bits at every round the
verifier runs) keeps it. Lead `0`. -/
noncomputable def roundSpec (hst : Stable C) (A : β → Prop) (hT : T ≤ εmax) (count : ℕ)
    (hc : 2 ≤ count) (claim : E) (mode : Option E) :
    Spec (sumcheckRoundPoly count claim mode) (Doomed C A)
      (fun msg h ↦ msg.length = count ∧
        RoundSplit mode claim (polyEval msg 0) (polyEval msg 1) ∧ Doomed C A h) εmax 0 T :=
  match mode with
  | none =>
    (doomRead hst A (grindLead_le' _ hT)).bind' fun c0 ↦
      (readNSpec hst A (grindLead_le' _ hT) (count - 2)).bind' fun tail ↦
      (doomGrind hst A (tail.length = count - 2) (grindingBits (count - 1))
        (discount_le _ hT)).bind' fun _ ↦
      (Spec.ret (c0 :: (claim + sumE tail) :: tail)).mono
        (fun _ h ↦ ⟨by simp [h.1]; omega, split_none c0 claim tail, h.2⟩) (fun _ _ h ↦ h)
        le_rfl le_rfl le_rfl
  | some r =>
    Spec.congr (p := VerifierProgram.readScalars (count - 2 + 1) >>= fun tail ↦
        VerifierProgram.grindProofOfWork (grindingBits (count - 1 + 1)) >>= fun _ ↦
        VerifierProgram.ret ((claim + r * sumE tail) :: tail)) (by
          simp only [sumcheckRoundPoly, show count - 2 + 1 = count - 1 by omega]; rfl) <|
      (doomReadN hst A (grindLead_le' _ hT) (count - 2)).bind' fun tail ↦
      (doomGrind hst A (tail.length = count - 2 + 1) (grindingBits (count - 1 + 1))
        (discount_le _ hT)).bind' fun _ ↦
        (Spec.ret ((claim + r * sumE tail) :: tail)).mono
          (fun _ h ↦ ⟨by simp [h.1]; omega, split_some r claim tail, h.2⟩) (fun _ _ h ↦ h)
          le_rfl le_rfl le_rfl

/-! ## Plain rounds -/

/-- A family of plain sumcheck claims, valid below `N` challenges: in each round the next claim
is a polynomial of degree `d` in the challenge, and its values at `0` and `1` add to the
current one. -/
def PlainFamily (F : β → List E → E) (d N : ℕ) : Prop :=
  ∀ q acc, acc.length < N →
    PolyLE d (fun x ↦ F q (acc ++ [x])) ∧ F q acc = F q (acc ++ [0]) + F q (acc ++ [1])

/-- The escape of a plain round's challenge. -/
theorem plain_escape {F : β → List E → E} {d N : ℕ} (hF : PlainFamily F d N) (R : β → Prop)
    {acc msg : List E} (hacc : acc.length < N) (hd : msg.length - 1 ≤ d) (q : β)
    (hq : ¬ ((∀ x, polyEval msg x = F q (acc ++ [x])) ∧ R q)) :
    avgE (fun c ↦ indE (polyEval msg c = F q (acc ++ [c]) ∧ R q)) ≤ errE d := by
  by_cases hR : R q
  · have hne : ¬ ∀ x, polyEval msg x = F q (acc ++ [x]) := fun h ↦ hq ⟨h, hR⟩
    refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ?_).trans
      (msg_escape hd (hF q acc hacc).1 hne (fun _ ↦ 1) (PolyLE.const 0 1) ⟨0, one_ne_zero⟩)
    simp only [one_mul]
    exact hc.1
  · refine (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2).trans ?_
    exact (avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le

variable [Finite β] {L₀ : ℕ}

/-- **Plain sumcheck rounds** as a specification: from doom of `claim = F q acc` to doom of
`final = F q (acc ++ point)`, each challenge escaping at `L₀ · d/|E|`. Lead `T` (`0` when a
round is left, the follower's otherwise). -/
noncomputable def sumcheckSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (R : β → Prop) {F : β → List E → E} {d N : ℕ} (hF : PlainFamily F d N) {count : ℕ}
    (hc : 2 ≤ count) (hcd : count - 1 ≤ d) (hT : T ≤ εmax)
    (he : (L₀ : ℝ≥0∞) * errE d + T ≤ εmax) :
    (n : ℕ) → (acc : List E) → (claim : E) → acc.length + n ≤ N →
      Spec (sumcheck claim count (List.replicate n none))
        (Doomed C (fun q ↦ claim = F q acc ∧ R q))
        (fun res h ↦ res.1.length = n ∧ Doomed C (fun q ↦ res.2 = F q (acc ++ res.1) ∧ R q) h)
        εmax T T
  | 0, acc, claim, _ =>
    (Spec.ret (Post := fun (res : List E × E) h ↦ res.1.length = 0 ∧
        Doomed C (fun q ↦ res.2 = F q (acc ++ res.1) ∧ R q) h) ([], claim)).mono
      (fun _ h ↦ ⟨rfl, by simpa using h⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1, acc, claim, hN => by
    refine ((roundSpec (T := (L₀ : ℝ≥0∞) * errE d + T) hst _ he count hc claim none).mono
      (fun _ h ↦ h) (fun msg h (hm : msg.length = count ∧ _ ∧ _) ↦ hm) le_rfl zero_le
      le_rfl).bind' fun msg ↦ ?_
    by_cases hm : msg.length = count
    · refine ((doomSample (εmax := εmax) (T := T) hst hcard
        (fun q ↦ (∀ x, polyEval msg x = F q (acc ++ [x])) ∧ R q)
        (fun c q ↦ polyEval msg c = F q (acc ++ [c]) ∧ R q) (errE d)
        (fun q hq ↦ plain_escape hF R (by omega) (by omega) q hq)).mono
          (fun h (hh : msg.length = count ∧
              RoundSplit none claim (polyEval msg 0) (polyEval msg 1) ∧
              Doomed C (fun q ↦ claim = F q acc ∧ R q) h) ↦
            Doomed.mono hh.2.2 fun q ⟨hall, hR⟩ ↦ ⟨by
              have hs := hh.2.1
              rw [RoundSplit, hall, hall] at hs
              rw [← hs]
              exact (hF q acc (by omega)).2.symm, hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c ↦ ?_
      · refine (sumcheckSpec hst hcard R hF hc hcd hT he n (acc ++ [c]) (polyEval msg c)
          (by simp; omega)).bind' fun res ↦ ?_
        exact (Spec.ret (c :: res.1, res.2)).mono
          (fun _ h ↦ ⟨by simp [h.1], by simpa using h.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    · exact Spec.dead.mono (fun _ h ↦ hm h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## Equality-mode rounds (`keccakPackRounds`) -/

/-- A family of equality-mode claims at the point `r`: the next claim is a polynomial of degree
`d` in the challenge, and the claim is its `(1 + r_k)·F(0) + r_k·F(1)`. -/
def EqFamily (F : β → List E → E) (r : List E) (d : ℕ) : Prop :=
  ∀ q acc, (h : acc.length < r.length) →
    PolyLE d (fun x ↦ F q (acc ++ [x])) ∧
      F q acc = (1 + r[acc.length]) * F q (acc ++ [0]) + r[acc.length] * F q (acc ++ [1])

omit [Finite β] in
/-- The escape of a normalized equality-mode round's challenge, with the existing conservative degree bound. -/
theorem eq_escape {F : β → List E → E} {r : List E} {d : ℕ} (hF : EqFamily F r d) (R : β → Prop)
    {acc msg : List E} (hacc : acc.length < r.length) (hd : msg.length - 1 ≤ d)
    (q : β) (hq : ¬ ((∀ x, polyEval msg x = F q (acc ++ [x])) ∧ R q)) :
    avgE (fun c ↦ indE (polyEval msg c = F q (acc ++ [c]) ∧ R q)) ≤ errE (d + 1) := by
  by_cases hR : R q
  · have hne : ¬ ∀ x, polyEval msg x = F q (acc ++ [x]) := fun h ↦ hq ⟨h, hR⟩
    refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ?_).trans
      (msg_escape hd (hF q acc hacc).1 hne (fun _ ↦ 1) (PolyLE.const 1 1) ⟨0, one_ne_zero⟩)
    simp only [one_mul]
    exact hc.1
  · refine (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2).trans ?_
    exact (avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le

/-- **The equality-mode rounds** of `keccakPackRounds` at the point `r`, from the challenges
`acc` drawn (`rs = r.drop acc.length` left): from doom of `value = F q acc` to doom of
`value' = F q (acc ++ point)`, each challenge escaping at `L₀ · (d + 1)/|E|`. Lead `0`
when a round is left. -/
noncomputable def packSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (R : β → Prop) {F : β → List E → E} {r : List E} {d : ℕ} (hF : EqFamily F r d)
    (hd : 2 ≤ d) (hT : T ≤ εmax) (he : (L₀ : ℝ≥0∞) * errE (d + 1) + T ≤ εmax) :
    (rs : List E) → (acc : List E) → (value : E) → rs = r.drop acc.length →
      Spec (keccakPackRounds rs value)
        (Doomed C (fun q ↦ value = F q acc ∧ R q))
        (fun res h ↦ res.2.length = rs.length ∧
          Doomed C (fun q ↦ res.1 = F q (acc ++ res.2) ∧ R q) h)
        εmax T T
  | [], acc, value, _ =>
    (Spec.ret (Post := fun (res : E × List E) h ↦ res.2.length = 0 ∧
        Doomed C (fun q ↦ res.1 = F q (acc ++ res.2) ∧ R q) h)
      (value, [])).mono
      (fun _ h ↦ ⟨rfl, by simpa using h⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | rk :: rs, acc, value, hrs => by
    have hlt : acc.length < r.length := by
      by_contra h
      rw [List.drop_eq_nil_of_le (by omega)] at hrs
      exact List.cons_ne_nil _ _ hrs
    have hrk : r[acc.length] = rk := by
      have := congrArg List.head? hrs
      rw [List.head?_drop, List.getElem?_eq_getElem hlt] at this
      simpa using this.symm
    refine ((roundSpec (T := (L₀ : ℝ≥0∞) * errE (d + 1) + T) hst _ he 3 (by norm_num) value
      (some rk)).mono (fun _ h ↦ h) (fun msg h (hm : msg.length = 3 ∧ _ ∧ _) ↦ hm) le_rfl
      zero_le le_rfl).bind' fun msg ↦ ?_
    by_cases hm : msg.length = 3
    · refine ((doomSample (εmax := εmax) (T := T) hst hcard
        (fun q ↦ (∀ x, polyEval msg x = F q (acc ++ [x])) ∧ R q)
        (fun c q ↦ polyEval msg c =
          F q (acc ++ [c]) ∧ R q) (errE (d + 1))
        (fun q hq ↦ eq_escape hF R hlt (by omega) q hq)).mono
          (fun h (hh : msg.length = 3 ∧
              RoundSplit (some rk) value (polyEval msg 0) (polyEval msg 1) ∧
              Doomed C (fun q ↦ value = F q acc ∧ R q) h) ↦
            Doomed.mono hh.2.2 fun q ⟨hall, hR⟩ ↦ ⟨by
              have hs := hh.2.1
              rw [RoundSplit, hall, hall, ← hrk] at hs
              rw [← hs, (hF q acc hlt).2], hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun c ↦ ?_
      · refine (packSpec hst hcard R hF hd hT he rs (acc ++ [c])
          (polyEval msg c) ?_).mono
          (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
          |>.bind' fun res ↦ ?_
        · rw [List.length_append, List.length_singleton, ← List.drop_drop, ← hrs]
          rfl
        · exact (Spec.ret (res.1, c :: res.2)).mono
            (fun _ h ↦ ⟨by simp [h.1], by simpa using h.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    · exact Spec.dead.mono (fun _ h ↦ hm h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end
end LeanVM.Protocol.KeccakGkr

end

-- LeanVM/Protocol/Keccak/LayerSum.lean
section

/-!
# A layer: the sumchecks and the next claim

After the evaluation point `s`, the packs' states at `s`, `Ŝ_j(z) = Σ_i emb_i(s)·b(z, i, j)`
(`Shat0`), are extended multilinearly in the (pack, segment) point (`Shat`), and

  `g(c) = Σ_j w_j (κ·Ŝ_j(c) + (κ + Ŝ_{j+1}(c))·Ŝ_{j+2}(c))`   (`gt`)

is the summand of the pack rounds (eq. `keccak:eq:after-packs`):

* `FP r acc = Σ_{z} eq(r_{≥|acc|}, z) · g(acc ++ z)` is an equality-mode family of degree two
  at `r` (`FP_eqFamily`), equal to `G(s)` before any challenge (`FP_nil`) and to `g(c)` after all
  (`FP_full`);
* with `c` bound, `FX acc = Σ_u φ(acc ++ u)`,
  `φ(p) = W(p)·(κ·T_0(p) + (κ + T_1(p))·T_2(p))`, `W` and `T_k(p) = Σ_j eq(p, j)·Ŝ_{j+k}(c)` the
  multilinear extensions over the `11` position bits, is a plain family of degree three
  (`FX_plainFamily`), equal to `g(c)` before any challenge (`FX_nil`); `dot_weights`: the
  verifier's `dot(eq[:1600], w)` is `W` (eq. `keccak:eq:terminal`);
* `batch_eq`: `T_0 + β(T_1 + βT_2)` at the position point is the claim's sum on the states before
  the round, with weights `keccakLinearTranspose` of the verifier's batched weights and instance
  weights `emb_i(s)` (eq. `keccak:eq:flat` and step 6).
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Complete Finset Polynomial

@[expose] public section

variable (T : States) (P : ℕ) (s : E) (w : List E)

/-! ## The pack and segment rounds -/

/-- The packs' states at `s`, extended multilinearly in the (pack, segment) point. -/
noncomputable def Shat (j : ℕ) (c : List E) : E :=
  ∑ z ∈ range (2 ^ (P + 1)), eqAt c z * Shat0 T P s z j

/-- χ of the packs' states at the point `c`. -/
noncomputable def gt (c : List E) : E :=
  ∑ j ∈ range 1600, w.getD j 0 * (kappaAt s * Shat T P s j c +
    (kappaAt s + Shat T P s (keccakAlong j 1) c) * Shat T P s (keccakAlong j 2) c)

/-- The pack and segment rounds' family at the claim's point `r`. -/
noncomputable def FP (r acc : List E) : E :=
  ∑ z ∈ range (2 ^ (P + 1 - acc.length)), eqAt (r.drop acc.length) z *
    gt T P s w (acc ++ bitsE z (P + 1 - acc.length))

theorem Shat_bitsE (j : ℕ) {z : ℕ} (hz : z < 2 ^ (P + 1)) :
    Shat T P s j (bitsE z (P + 1)) = Shat0 T P s z j :=
  sum_eqAt_bitsE hz _

/-- Before any challenge, the family is `G(s)`. -/
theorem FP_nil (r : List E) : FP T P s w r [] = (Gpoly T P r w).eval s := by
  rw [eval_Gpoly, FP]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  simp only [List.length_nil, Nat.sub_zero, List.drop_zero, List.nil_append, gt]
  have hz' := Finset.mem_range.1 hz
  simp only [Shat_bitsE T P s _ hz']

/-- After all the challenges, the family is `g(c)`. -/
theorem FP_full (r acc : List E) (hr : r.length = P + 1) (h : acc.length = P + 1) :
    FP T P s w r acc = gt T P s w acc := by
  rw [FP, h, Nat.sub_self, List.drop_eq_nil_of_le (by omega)]
  simp [bitsE]

theorem polyLE_Shat (pre post : List E) (j : ℕ) :
    PolyLE 1 fun x ↦ Shat T P s j (pre ++ x :: post) :=
  polyLE_mle pre post _ _

theorem polyLE_gt (pre post : List E) : PolyLE 2 fun x ↦ gt T P s w (pre ++ x :: post) := by
  refine PolyLE.sum _ fun j _ ↦ PolyLE.const_mul ?_ _
  refine PolyLE.add ((PolyLE.const_mul (polyLE_Shat T P s pre post j) _).mono (by norm_num)) ?_
  exact (PolyLE.mul ((PolyLE.add (PolyLE.const 1 _) (polyLE_Shat T P s pre post _)))
    (polyLE_Shat T P s pre post _))

/-- **The pack and segment rounds' family**: degree two, split by the equality weights. -/
theorem FP_eqFamily {β : Type} (Tq : β → States) (r : List E) (hr : r.length = P + 1) :
    EqFamily (fun q acc ↦ FP (Tq q) P s w r acc) r 2 := by
  intro q acc hacc
  have hm : P + 1 - acc.length = (P + 1 - (acc.length + 1)) + 1 := by omega
  have hdrop : r.drop acc.length = r[acc.length] :: r.drop (acc.length + 1) :=
    List.drop_eq_getElem_cons hacc
  refine ⟨?_, ?_⟩
  · have e : ∀ x, FP (Tq q) P s w r (acc ++ [x]) =
        ∑ z ∈ range (2 ^ (P + 1 - (acc.length + 1))), eqAt (r.drop (acc.length + 1)) z *
          gt (Tq q) P s w (acc ++ x :: bitsE z (P + 1 - (acc.length + 1))) := by
      intro x
      simp only [FP, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    refine PolyLE.congr (f := fun x ↦ ∑ z ∈ range (2 ^ (P + 1 - (acc.length + 1))),
      eqAt (r.drop (acc.length + 1)) z *
        gt (Tq q) P s w (acc ++ x :: bitsE z (P + 1 - (acc.length + 1)))) ?_ fun x ↦ (e x).symm
    exact PolyLE.sum _ fun z _ ↦ PolyLE.const_mul (polyLE_gt (Tq q) P s w acc _) _
  · simp only [FP, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succ, hdrop, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [eqAt_cons, eqAt_cons, bitsE_two_mul, bitsE_two_mul_add_one]
    have h1 : 2 * z % 2 = 0 := by omega
    have h2 : (2 * z + 1) % 2 = 1 := by omega
    have h3 : 2 * z / 2 = z := by omega
    have h4 : (2 * z + 1) / 2 = z := by omega
    simp only [h1, h2, h3, h4, ite_true, zero_ne_one, ite_false, List.append_assoc,
      List.singleton_append]
    ring

/-! ## The position rounds -/

/-- The packs' state at `c`, `k` columns along, extended over the position bits. -/
noncomputable def Tk (c : List E) (k : ℕ) (p : List E) : E :=
  ∑ j ∈ range 1600, eqAt p j * Shat T P s (keccakAlong j k) c

/-- The position weights, extended over the position bits. -/
noncomputable def Wt (p : List E) : E := ∑ j ∈ range 1600, eqAt p j * w.getD j 0

/-- The position rounds' summand. -/
noncomputable def phi (c p : List E) : E :=
  Wt w p * (kappaAt s * Tk T P s c 0 p + (kappaAt s + Tk T P s c 1 p) * Tk T P s c 2 p)

/-- The position rounds' family. -/
noncomputable def FX (c : List E) (acc : List E) : E :=
  ∑ u ∈ range (2 ^ (11 - acc.length)), phi T P s w c (acc ++ bitsE u (11 - acc.length))

theorem sum1600_bitsE {u : ℕ} (hu : u < 2 ^ 11) (f : ℕ → E) :
    ∑ j ∈ range 1600, eqAt (bitsE u 11) j * f j = if u < 1600 then f u else 0 := by
  have h : ∀ j ∈ range 1600, eqAt (bitsE u 11) j * f j = if u = j then f j else 0 := by
    intro j hj
    rw [eqAt_bitsE_lt hu (by have := Finset.mem_range.1 hj; omega)]
    by_cases h : j = u
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
  simp

/-- Before any position challenge, the family is `g(c)`. -/
theorem FX_nil (c : List E) : FX T P s w c [] = gt T P s w c := by
  unfold FX
  simp only [List.length_nil, Nat.sub_zero, List.nil_append]
  rw [show 2 ^ 11 = 1600 + 448 from rfl, Finset.sum_range_add]
  have hrest : ∑ x ∈ range 448, phi T P s w c (bitsE (1600 + x) 11) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    rw [phi, Wt, sum1600_bitsE (by omega), ite_eq_right (by omega), zero_mul]
  rw [hrest, add_zero, gt]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := Finset.mem_range.1 hu
  rw [phi, Wt, Tk, Tk, Tk, sum1600_bitsE (by omega), sum1600_bitsE (by omega),
    sum1600_bitsE (by omega), sum1600_bitsE (by omega), ite_eq_left hu', ite_eq_left hu',
    ite_eq_left hu', ite_eq_left hu', keccakAlong_zero hu']

theorem FX_full (c : List E) (acc : List E) (h : acc.length = 11) :
    FX T P s w c acc = phi T P s w c acc := by
  rw [FX, h, Nat.sub_self]
  simp [bitsE]

theorem polyLE_phi (c pre post : List E) : PolyLE 3 fun x ↦ phi T P s w c (pre ++ x :: post) := by
  unfold phi Wt Tk
  refine PolyLE.mul (d := 1) (d' := 2) (polyLE_mle pre post _ _) ?_
  refine PolyLE.add ((PolyLE.const_mul (polyLE_mle pre post _ _) _).mono (by norm_num)) ?_
  exact PolyLE.mul (PolyLE.add (PolyLE.const 1 _) (polyLE_mle pre post _ _))
    (polyLE_mle pre post _ _)

/-- **The position rounds' family**: degree three, plain. -/
theorem FX_plainFamily {β : Type} (Tq : β → States) (c : List E) :
    PlainFamily (fun q acc ↦ FX (Tq q) P s w c acc) 3 11 := by
  intro q acc hacc
  have hm : 11 - acc.length = (11 - (acc.length + 1)) + 1 := by omega
  refine ⟨?_, ?_⟩
  · have e : ∀ x, FX (Tq q) P s w c (acc ++ [x]) =
        ∑ u ∈ range (2 ^ (11 - (acc.length + 1))),
          phi (Tq q) P s w c (acc ++ x :: bitsE u (11 - (acc.length + 1))) := by
      intro x
      simp only [FX, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    refine PolyLE.congr (f := fun x ↦ ∑ u ∈ range (2 ^ (11 - (acc.length + 1))),
      phi (Tq q) P s w c (acc ++ x :: bitsE u (11 - (acc.length + 1)))) ?_ fun x ↦ (e x).symm
    exact PolyLE.sum _ fun u _ ↦ polyLE_phi (Tq q) P s w c acc _
  · simp only [FX, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [bitsE_two_mul, bitsE_two_mul_add_one]
    simp only [List.append_assoc, List.singleton_append]

/-- **The final check's weight**: the verifier's `dot(eq[:1600], w)` is `W`. -/
theorem dot_weights (p : List E) (hp : p.length = 11) (hw : w.length = 1600) :
    dot ((eqKernel p).take keccakBits) w = Wt w p := by
  rw [show keccakBits = w.length from hw.symm, dot_eqKernel p w (by rw [hp, hw]; norm_num), hw]
  rfl

/-! ## The batched claim -/

theorem list_sum_getD (l : List E) : l.sum = ∑ i ∈ range l.length, l.getD i 0 := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']; simp [add_comm]

theorem kappa_eq (s : E) : sumE (keccakInstanceWeights s) = kappaAt s := by
  rw [sumE_eq_sum, list_sum_getD, keccakInstanceWeights_length, kappaAt]
  exact Finset.sum_congr rfl fun i hi ↦ keccakInstanceWeights_getD s (Finset.mem_range.1 hi)

/-- `T_k` with the shift moved onto the weights. -/
theorem Tk_shift (c p : List E) {k k' : ℕ} (hk : k + k' = 5) :
    Tk T P s c k p = ∑ j ∈ range 1600, eqAt p (keccakAlong j k') * Shat T P s j c := by
  unfold Tk
  calc ∑ j ∈ range 1600, eqAt p j * Shat T P s (keccakAlong j k) c
      = ∑ j ∈ range 1600, eqAt p (keccakAlong (keccakAlong j k) k') *
          Shat T P s (keccakAlong j k) c :=
        Finset.sum_congr rfl fun j _ ↦ by rw [keccakAlong_along hk]
    _ = _ := sum_perm 1600 (fun j ↦ keccakAlong j k) (fun j ↦ keccakAlong j k')
        (fun j hj ↦ keccakAlong_lt k hj) (fun j hj ↦ keccakAlong_lt k' hj)
        (fun j _ ↦ keccakAlong_along (by omega)) (fun j _ ↦ keccakAlong_along hk)
        (fun j ↦ eqAt p (keccakAlong j k') * Shat T P s j c)

/-- The verifier's batched weights (`crates/verifier/src/keccak.rs`). -/
def batchW (p : List E) (beta : E) : List E :=
  (List.range keccakBits).map fun j ↦ (eqKernel p).getD j 0 +
    beta * ((eqKernel p).getD (keccakAlong j 4) 0 + beta * (eqKernel p).getD (keccakAlong j 3) 0)

theorem batchW_getD (p : List E) (hp : p.length = 11) (beta : E) {j : ℕ} (hj : j < 1600) :
    (batchW p beta).getD j 0 =
      eqAt p j + beta * (eqAt p (keccakAlong j 4) + beta * eqAt p (keccakAlong j 3)) := by
  have hA : ∀ k, (eqKernel p).getD (keccakAlong j k) 0 = eqAt p (keccakAlong j k) :=
    fun k ↦ by rw [eqKernel_getD, hp, ite_eq_left (by have := keccakAlong_lt k hj; omega)]
  rw [batchW, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by simpa [keccakBits] using hj)]
  simp only [Option.map_some, Option.getD_some]
  rw [hA 4, hA 3, eqKernel_getD, hp, ite_eq_left (by omega)]

/-- **The batched claim** (eqs. `keccak:eq:flat` and step 6): `T_0 + β(T_1 + βT_2)` at the
position point is the claim's sum on the states before the round, at the pack point `c`, with
instance weights `emb_i(s)` and position weights `Lᵀ` of the batched weights. -/
theorem batch_eq (c p : List E) (hp : p.length = 11) (beta : E) :
    Tk T P s c 0 p + beta * (Tk T P s c 1 p + beta * Tk T P s c 2 p) =
      claimSum T P c (keccakInstanceWeights s) (keccakLinearTranspose (batchW p beta)) := by
  have h0 : Tk T P s c 0 p = ∑ j ∈ range 1600, eqAt p j * Shat T P s j c :=
    Finset.sum_congr rfl fun j hj ↦ by rw [keccakAlong_zero (Finset.mem_range.1 hj)]
  have hcomb : Tk T P s c 0 p + beta * (Tk T P s c 1 p + beta * Tk T P s c 2 p) =
      ∑ j ∈ range 1600, (batchW p beta).getD j 0 * Shat T P s j c := by
    rw [h0, Tk_shift T P s c p (show 1 + 4 = 5 from rfl),
      Tk_shift T P s c p (show 2 + 3 = 5 from rfl)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [batchW_getD p hp beta (Finset.mem_range.1 hj)]
    ring
  have step1 : ∑ j ∈ range 1600, (batchW p beta).getD j 0 * Shat T P s j c =
      ∑ z ∈ range (2 ^ (P + 1)), eqAt c z * ∑ i ∈ range 16, (embP i).eval s *
        ∑ j ∈ range 1600, (batchW p beta).getD j 0 *
            bitE ((lambda (stAt T P z i)).bit (Fin.ofNat 1600 j)) := by
    simp only [Shat, Shat0, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcomb, step1, claimSum]
  refine Finset.sum_congr rfl fun z _ ↦ congrArg (HMul.hMul _)
    (Finset.sum_congr rfl fun i hi ↦ ?_)
  rw [transpose_bits, keccakInstanceWeights_getD s (Finset.mem_range.1 hi)]

end
end LeanVM.Protocol.KeccakGkr

end
