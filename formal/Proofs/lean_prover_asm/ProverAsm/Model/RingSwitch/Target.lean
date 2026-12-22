module

public import ProverAsm.Model.RingSwitch.Map

/-!
# The ring switch's target, as the Rust computes it

`prove_finish_deferred` (`crates/prover/pcs/src/ring_switch.rs`): the 64 slices `s_hat_v` are
transposed to 192 words of `K` (`transpose_s_hat`, `transposeSHat`: bit `i` of word `w` is bit `w`
of slice `i`), and the target is their inner product with the coordinate weights
(`inner_product_base_ext`, `innerProductBaseExt`), `Σ_w Φ(b_w)·t_w`.

`sumcheckClaim_eq` proves it the specification's `ringTarget`: `Φ` is `F_2`-linear, so
`Σ_w Φ(b_w)·t_w = Σ_i x^i·Φ(s_i)` (`transposeSHat_getLsbD`, `ringPhi_eq_sum_bits`), and the
specification's Horner sums at `z_p = x^(2^(64 - 8p))` are that sum (`ringTarget_eq`), since
`x^(2^64) = x`.
-/

@[expose] public section

namespace ProverAsm.Model.RingSwitch

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover Finset

/-- `t |= 1 << i`: bit `i` set in the word `t`. -/
def orBit (i : Nat) (t : K) : K := K.ofLane (t.lane ||| (1 : UInt64) <<< i.toUInt64)

/-- `transpose_s_hat(s_hat_v)`: for every slice `i`, every limb and every set bit `p` of the limb
(the scan), bit `i` set in word `64·limb + p`. -/
def transposeSHat (sHatV : Array E) : Array K :=
  (List.range 64).foldl (fun u i ↦
    (List.finRange 3).foldl (fun u l ↦
      (scanBits 64 ((sHatV.getD i 0).limb l).lane).foldl (fun u p ↦
        u.modify (64 * (l : Nat) + p) (orBit i)) u) u)
    (Array.replicate 192 0)

/-- `e.mul_base(k)`: the product of a scalar of `E` and a word of `K`. -/
def mulBase (e : E) (k : K) : E := e * ofK k

/-- `inner_product_base_ext(witness, b)`: `Σ_i b_i·witness_i`, in order (below `PAR_THRESHOLD`, as
the ring switch's 192 terms are, the sequential sum). -/
def innerProductBaseExt (witness : Array K) (b : Array E) : E :=
  (List.range witness.size).foldl (fun acc i ↦ acc + mulBase (b.getD i 0) (witness.getD i 0)) 0

/-- `prove_finish_deferred`'s `sumcheck_claim`: the transposed slices against the coordinate
weights. -/
def sumcheckClaim (sHatV : Array E) (coordinateWeights : Array E) : E :=
  innerProductBaseExt (transposeSHat sHatV) coordinateWeights

/-! ## The transposition -/

theorem getLsbD_orBit {i : Nat} (hi : i < 64) (t : K) (j : Nat) :
    (orBit i t).toBitVec.getLsbD j = (t.toBitVec.getLsbD j || decide (j = i)) := by
  have h : (orBit i t).toBitVec = t.toBitVec ||| (K.bit i).toBitVec := rfl
  rw [h, BitVec.getLsbD_or, K.getLsbD_bit hi]

theorem orBit_orBit {i : Nat} (hi : i < 64) (t : K) : orBit i (orBit i t) = orBit i t := by
  refine K.ext (BitVec.eq_of_getLsbD_eq fun j _ ↦ ?_)
  rw [getLsbD_orBit hi, getLsbD_orBit hi, Bool.or_assoc, Bool.or_self]

/-- Modifying the entries a list names by an idempotent map. -/
theorem getElem?_foldl_modify {α β : Type} (idx : β → Nat) (h : α → α) (hh : ∀ x, h (h x) = h x) :
    ∀ (L : List β) (u : Array α) (w : Nat),
      (L.foldl (fun u p ↦ u.modify (idx p) h) u)[w]? =
        if ∃ p ∈ L, idx p = w then u[w]?.map h else u[w]?
  | [], u, w => by simp
  | c :: L, u, w => by
    rw [List.foldl_cons, getElem?_foldl_modify idx h hh L, Array.getElem?_modify]
    by_cases hc : idx c = w
    · have hex : ∃ p ∈ c :: L, idx p = w := ⟨c, List.mem_cons_self, hc⟩
      simp only [hc, hex, ↓reduceIte]
      split
      · rw [Option.map_map]
        exact congrArg (Option.map · u[w]?) (funext hh)
      · rfl
    · simp only [hc, ↓reduceIte, List.mem_cons, exists_eq_or_imp, false_or]

theorem size_foldl_modify {α β : Type} (idx : β → Nat) (h : α → α) :
    ∀ (L : List β) (u : Array α), (L.foldl (fun u p ↦ u.modify (idx p) h) u).size = u.size
  | [], _ => rfl
  | c :: L, u => by rw [List.foldl_cons, size_foldl_modify idx h L, Array.size_modify]

/-- The words a slice's set bits name: `64·limb + p` for each set bit `p` of each limb. -/
def bitIndices (e : E) : List Nat :=
  (List.finRange 3).flatMap fun l ↦ (scanBits 64 (e.limb l).lane).map (64 * (l : Nat) + ·)

theorem mem_bitIndices (e : E) (l : Fin 3) (i : Fin 64) :
    (l : Nat) * 64 + i ∈ bitIndices e ↔ bitE e l i := by
  simp only [bitIndices, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, scanBits_64,
    mem_setBits]
  constructor
  · rintro ⟨l', p, ⟨hp, hb⟩, he⟩
    have hl : l' = l := Fin.ext (by omega)
    have hpi : p = i := by omega
    subst hl hpi
    exact hb
  · intro hb
    exact ⟨l, i, ⟨i.isLt, hb⟩, by omega⟩

theorem lt_of_mem_bitIndices {e : E} {w : Nat} (h : w ∈ bitIndices e) : w < 192 := by
  simp only [bitIndices, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, scanBits_64,
    mem_setBits] at h
  obtain ⟨l, p, ⟨hp, _⟩, rfl⟩ := h
  omega

/-- `transposeSHat` as one pass per slice over the words its set bits name. -/
theorem transposeSHat_eq (sHatV : Array E) :
    transposeSHat sHatV = (List.range 64).foldl (fun u i ↦
      (bitIndices (sHatV.getD i 0)).foldl (fun u w ↦ u.modify w (orBit i)) u)
      (Array.replicate 192 0) := by
  simp only [transposeSHat, bitIndices, List.foldl_flatMap, List.foldl_map]

/-- After the first `n` slices, bit `j` of word `w` is bit `w` of slice `j` for `j < n`. -/
private theorem transpose_prefix (sHatV : Array E) :
    ∀ n ≤ 64,
      let u := (List.range n).foldl (fun u i ↦
        (bitIndices (sHatV.getD i 0)).foldl (fun u w ↦ u.modify w (orBit i)) u)
        (Array.replicate 192 (0 : K))
      u.size = 192 ∧ ∀ w < 192, ∀ j < 64,
        (u.getD w 0).toBitVec.getLsbD j = (decide (j < n) && decide (w ∈ bitIndices (sHatV.getD j 0)))
  | 0, _ => by
    refine ⟨by simp, fun w hw j _ ↦ ?_⟩
    simp [Array.getD, hw]
  | n + 1, hn => by
    obtain ⟨hsize, hbits⟩ := transpose_prefix sHatV n (by omega)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hu : (List.range n).foldl _ _ = u at hsize hbits
    refine ⟨by rw [size_foldl_modify, hsize], fun w hw j hj ↦ ?_⟩
    have hw' : w < u.size := by omega
    have hb := hbits w hw j hj
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw', Option.getD_some] at hb
    rw [Array.getD_eq_getD_getElem?, getElem?_foldl_modify _ _ (orBit_orBit (by omega)),
      Array.getElem?_eq_getElem hw']
    simp only [exists_eq_right]
    by_cases hjn : j = n
    · subst hjn
      have hlt : decide (j < j + 1) = true := decide_eq_true (Nat.lt_succ_self j)
      split
      · rename_i hm
        rw [Option.map_some, Option.getD_some, getLsbD_orBit (by omega), decide_eq_true rfl,
          Bool.or_true, hlt, decide_eq_true hm, Bool.true_and]
      · rename_i hm
        rw [Option.getD_some, hb, hlt, decide_eq_false (Nat.lt_irrefl j), decide_eq_false hm,
          Bool.false_and, Bool.true_and]
    · have hlt : decide (j < n + 1) = decide (j < n) := decide_eq_decide.mpr (by omega)
      rw [hlt]
      split
      · rw [Option.map_some, Option.getD_some, getLsbD_orBit (by omega), decide_eq_false hjn,
          Bool.or_false, hb]
      · rw [Option.getD_some, hb]

theorem size_transposeSHat (sHatV : Array E) : (transposeSHat sHatV).size = 192 := by
  rw [transposeSHat_eq]
  exact (transpose_prefix sHatV 64 le_rfl).1

/-- **The transposition**: bit `j` of word `64·l + i` is bit `i` of limb `l` of slice `j`. -/
theorem transposeSHat_getLsbD (sHatV : Array E) (l : Fin 3) (i : Fin 64) {j : Nat} (hj : j < 64) :
    ((transposeSHat sHatV).getD (l * 64 + i) 0).toBitVec.getLsbD j = bitE (sHatV.getD j 0) l i := by
  obtain ⟨_, hbits⟩ := transpose_prefix sHatV 64 le_rfl
  rw [transposeSHat_eq, hbits _ (by omega) j hj, decide_eq_true hj, Bool.true_and,
    ]
  simp only [mem_bitIndices, Bool.decide_eq_true]

/-! ## `ofK` of a word -/

theorem gen_eq : gen = ofK g := rfl

/-- **A word of `K` in `E` is its bits packed by the powers of `x`.** -/
theorem ofK_eq_sum_bits (a : K) :
    ofK a = ∑ j : Fin 64, if a.toBitVec.getLsbD j then gen ^ (j : Nat) else 0 := by
  conv_lhs => rw [K.eq_sum_bits a]
  rw [← algebraMap_apply_eq_ofK, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [apply_ite (algebraMap K E), map_pow, map_zero, algebraMap_apply_eq_ofK, gen_eq]

/-! ## The specification's target -/

theorem frobenius8_eq (v : E) (p : Nat) : frobenius8 v p = v ^ 2 ^ (8 * p) := rfl

theorem repeat_mul_self_eq_pow (n : Nat) (x : E) : Nat.repeat (fun v ↦ v * v) n x = x ^ 2 ^ n := by
  induction n with
  | zero => simp [Nat.repeat]
  | succ n ih => rw [Nat.repeat, ih, ← pow_add, ← two_mul, pow_succ, mul_comm 2]

/-- `x^(2^64) = x`. -/
theorem gen_pow_two_pow_sixtyFour : gen ^ 2 ^ 64 = gen := by
  rw [gen_eq, ← algebraMap_apply_eq_ofK, ← map_pow, ← K.card, FiniteField.pow_card]

/-- `polyEval` is `Σ_i c_i z^i`. -/
theorem polyEval_eq_sum (c : List E) (z : E) :
    polyEval c z = ∑ i ∈ range c.length, c.getD i 0 * z ^ i := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    rw [show polyEval (a :: c) z = polyEval c z * z + a from rfl, ih, List.length_cons,
      Finset.sum_range_succ', Finset.sum_mul]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by ring) rfl

/-- `ringPhi` as its Frobenius sum: `Φ(v) = Σ_p f_p Ψ(v)^(2^(8p))`. -/
theorem ringPhi_eq_sum (f g : List E) (v : E) :
    ringPhi f g v = ∑ p ∈ range f.length, f.getD p 0 * ringPsi v g ^ 2 ^ (8 * p) := by
  have h : ∀ (f : List E) (a ψ : E), (f.foldl (fun (acc : E × E) fP ↦
      (acc.1 + fP * acc.2, Nat.repeat (fun v ↦ v * v) ringMapWidth acc.2)) (a, ψ)) =
      (a + ∑ p ∈ range f.length, f.getD p 0 * ψ ^ 2 ^ (8 * p), ψ ^ 2 ^ (8 * f.length)) := by
    intro f
    induction f with
    | nil => intro a ψ; simp
    | cons c f ih =>
      intro a ψ
      rw [List.foldl_cons, ih, List.length_cons, Finset.sum_range_succ', repeat_mul_self_eq_pow]
      simp only [List.getD_cons_succ, List.getD_cons_zero, mul_zero, pow_zero, pow_one]
      refine Prod.ext ?_ ?_
      · show a + c * ψ + _ = a + (_ + c * ψ)
        rw [show ringMapWidth = 8 from rfl]
        have : ∀ p : Nat, (ψ ^ 2 ^ 8) ^ 2 ^ (8 * p) = ψ ^ 2 ^ (8 * (p + 1)) := fun p ↦ by
          rw [← pow_mul, ← pow_add]; congr 2; ring
        simp only [this]
        ring
      · show (ψ ^ 2 ^ ringMapWidth) ^ 2 ^ (8 * f.length) = ψ ^ 2 ^ (8 * (f.length + 1))
        rw [show ringMapWidth = 8 from rfl, ← pow_mul, ← pow_add]
        congr 2
        ring
  unfold ringPhi
  rw [h, zero_add]

/-- The target's fold, `p` from `k - 1` down to `0`, from `z = x^(2^(8(8 - k)))`. -/
private theorem foldl_target (images f : List E) :
    ∀ k ≤ 8, ∀ acc : E,
      ((List.range k).reverse.foldl (fun (acc : E × E) p ↦
        let z := frobenius8 acc.2 1
        (acc.1 + f.getD p 0 * frobenius8 (polyEval images z) p, z))
        (acc, gen ^ 2 ^ (8 * (8 - k)))).1 =
      acc + ∑ p ∈ range k, f.getD p 0 * polyEval images (gen ^ 2 ^ (8 * (8 - p))) ^ 2 ^ (8 * p)
  | 0, _, acc => by simp
  | k + 1, hk, acc => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons]
    have hz : frobenius8 (gen ^ 2 ^ (8 * (8 - (k + 1)))) 1 = gen ^ 2 ^ (8 * (8 - k)) := by
      rw [frobenius8_eq, ← pow_mul, ← pow_add]
      congr 2
      omega
    simp only [hz]
    rw [foldl_target images f k (by omega), Finset.sum_range_succ, frobenius8_eq]
    ring

/-- The `p`-th Horner sum raised to `2^(8p)` is `Σ_i x^i ψ_i^(2^(8p))`. -/
private theorem horner_frob (ψ : List E) {p : Nat} (hp : p ≤ 8) :
    polyEval ψ (gen ^ 2 ^ (8 * (8 - p))) ^ 2 ^ (8 * p) =
      ∑ i ∈ range ψ.length, gen ^ i * ψ.getD i 0 ^ 2 ^ (8 * p) := by
  rw [polyEval_eq_sum, sum_pow_char_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp : 2 ^ (8 * (8 - p)) * (i * 2 ^ (8 * p)) = 2 ^ 64 * i := by
    rw [mul_comm i, ← mul_assoc, ← pow_add, show 8 * (8 - p) + 8 * p = 64 by omega]
  rw [mul_pow, ← pow_mul (gen ^ 2 ^ (8 * (8 - p))) i (2 ^ (8 * p)),
    ← pow_mul gen (2 ^ (8 * (8 - p))) (i * 2 ^ (8 * p)), hexp, pow_mul gen (2 ^ 64) i,
    gen_pow_two_pow_sixtyFour, mul_comm]

/-- **The target is `Σ_i x^i Φ(s_i)`**: the specification's Horner sums at
`z_p = x^(2^(64 - 8p))`, for eight `f`. -/
theorem ringTarget_eq (s f g : List E) (hf : f.length = 8) :
    ringTarget s f g = ∑ i ∈ range s.length, gen ^ i * ringPhi f g (s.getD i 0) := by
  have h := foldl_target (s.map (ringPsi · g)) f 8 le_rfl 0
  rw [show 8 * (8 - 8) = 0 from rfl, pow_zero, pow_one] at h
  unfold ringTarget
  rw [show ringMapWidth = 8 from rfl, h, zero_add]
  simp only [ringPhi_eq_sum, hf, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [horner_frob _ (by simp at hp; omega), List.length_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hψ : (s.map (ringPsi · g)).getD i 0 = ringPsi (s.getD i 0) g := by
    have h0 := ringPsi_zero g
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases s[i]? <;> simp [h0]
  rw [hψ]
  ring

/-! ## The target -/

/-- A sum over the 192 coordinates, limb by limb. -/
theorem sum_range_192 (F : Nat → E) :
    ∑ w ∈ range 192, F w = ∑ l : Fin 3, ∑ i : Fin 64, F (l * 64 + i) := by
  rw [show 192 = 64 + 64 + 64 from rfl, Finset.sum_range_add, Finset.sum_range_add,
    Fin.sum_univ_three]
  have h : ∀ c, ∑ i : Fin 64, F (c + i) = ∑ i ∈ range 64, F (c + i) :=
    fun c ↦ Fin.sum_univ_eq_sum_range (fun i ↦ F (c + i)) 64
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h, zero_mul, zero_add, one_mul]
  rfl

/-- **`prove_finish_deferred`'s target is the specification's `ringTarget`**: for the 64 slices and
the sixteen challenges, the transposed slices against the coordinate weights are
`ringTarget s f g` with `f` the first eight challenges and `g` the rest. -/
theorem sumcheckClaim_eq (sHatV : Array E) (challenges : List E) (hs : sHatV.size = 64)
    (hc : challenges.length = 16) :
    sumcheckClaim sHatV (buildCoordinateWeights challenges) =
      ringTarget sHatV.toList (challenges.take ringMapWidth) (challenges.drop ringMapWidth) := by
  have hf : (challenges.take ringMapWidth).length = 8 := by simp [ringMapWidth, hc]
  have hget : ∀ j, sHatV.toList.getD j 0 = sHatV.getD j 0 := fun j ↦ by
    rw [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, Array.getElem?_toList]
  rw [ringTarget_eq _ _ _ hf, Array.length_toList, hs, ← Fin.sum_univ_eq_sum_range]
  unfold sumcheckClaim innerProductBaseExt
  rw [foldl_add_eq_sum, zero_add, size_transposeSHat, sum_map_range, sum_range_192]
  have hR : ∀ j : Fin 64, gen ^ (j : Nat) * ringPhi (challenges.take ringMapWidth)
      (challenges.drop ringMapWidth) (sHatV.toList.getD j 0) =
      ∑ l : Fin 3, ∑ i : Fin 64, gen ^ (j : Nat) * if bitE (sHatV.getD j 0) l i then
        ringPhi (challenges.take ringMapWidth) (challenges.drop ringMapWidth)
          (coordinateBasis (l * 64 + i)) else 0 := fun j ↦ by
    rw [hget, ringPhi_eq_sum_bits, Finset.mul_sum]
    simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun j _ ↦ hR j]
  simp only [mulBase, ofK_eq_sum_bits, transposeSHat_getLsbD _ _ _ (Fin.is_lt _),
    getD_buildCoordinateWeights _ (coordinateBasis_lt _ _), applyMap_eq, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]; arg 2; ext l; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  split <;> simp [mul_comm]

end ProverAsm.Model.RingSwitch

end
