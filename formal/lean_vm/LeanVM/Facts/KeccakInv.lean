/-
  LeanVM.Facts.KeccakInv

  The honest prover's inverse permutation inverts Keccak-f[1600]: `keccakF1600 (keccakF1600Inv s)
  = s`, the input it gives a place-mode `KECCAK` row permutes to the state the row reads.
-/

module

public import Statement.Prover.Witness
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# The inverse permutation

`keccakF1600_keccakF1600Inv`: each round undone, then done again, is the identity
(`round_round`): ι is an involution, `KeccakInv.chi` a right inverse of χ (`chi_chiInv`, a
five-bit identity), and `KeccakInv.linear` one of the linear part (`linear_linearInv`): ρ and π
undone by the opposite rotations at the same positions, θ by `P⁻¹` on the column parities.

**θ.** On the column parities, θ is the product by `P = 1 + X + X^4·Z` in
`GF(2)[X, Z]/(X^5 + 1, Z^64 + 1)` and `KeccakInv.linear` the product by `thetaInvCoeffs`, so the
step that matters is `P·(P⁻¹·V) = V` for five words `V` (`mul_eq`). Both products are additive
(`mulQ_xor`, `mulP_xor`) and commute with the shifts `S a b` (row `a` along, rotated by `b`;
`mulQ_shift`, `mulP_shift`), so the identity holds for every word with one bit set, a shift of the
unit `unit0`, from one evaluation at `unit0` (`mul_unit0`, by the kernel); and every `V` is a sum
of those (`lowBits_64`, `single`).
-/

namespace LeanVM.Prover.KeccakInv

open LeanVM.Parameters LeanVM.Semantics

/-! ## Bits of a word -/

private theorem uint_ext {a b : UInt64} (h : ∀ i < 64, a.toBitVec.getLsbD i = b.toBitVec.getLsbD i) :
    a = b :=
  UInt64.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq h)

/-- Bit `i` of a rotation by `n < 64` is bit `i - n` modulo `64` of the word. -/
private theorem getLsbD_rot (x : UInt64) {n i : ℕ} (hn : n < 64) (hi : i < 64) :
    (Keccak.rot x n).toBitVec.getLsbD i = x.toBitVec.getLsbD ((i + 64 - n) % 64) := by
  unfold Keccak.rot
  split
  · subst n
    congr 1
    omega
  · have h1 : (n.toUInt64.toBitVec % 64).toNat = n := by
      simp [Nat.mod_eq_of_lt hn]
    have h2 : ((64 - n).toUInt64.toBitVec % 64).toNat = 64 - n := by
      simp [Nat.mod_eq_of_lt (by omega : 64 - n < 64)]
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
      BitVec.getLsbD_or, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, h1, h2]
    by_cases h : i < n
    · simp only [hi, h, decide_true, Bool.not_true, Bool.and_false, Bool.false_and,
        Bool.false_or]
      congr 1
      omega
    · rw [BitVec.getLsbD_of_ge _ (64 - n + i) (by omega)]
      simp only [hi, h, decide_true, decide_false, Bool.not_false, Bool.and_true, Bool.true_and,
        Bool.or_false]
      congr 1
      omega

private theorem rot_xor (a b : UInt64) {n : ℕ} (hn : n < 64) :
    Keccak.rot (a ^^^ b) n = Keccak.rot a n ^^^ Keccak.rot b n :=
  uint_ext fun i hi ↦ by
    simp only [UInt64.toBitVec_xor, BitVec.getLsbD_xor, getLsbD_rot _ hn hi]

private theorem rot_zero {n : ℕ} (hn : n < 64) : Keccak.rot 0 n = 0 :=
  uint_ext fun i hi ↦ by
    simp only [getLsbD_rot _ hn hi, UInt64.toBitVec_zero, BitVec.getLsbD_zero]

private theorem rot_comm (x : UInt64) {a b : ℕ} (ha : a < 64) (hb : b < 64) :
    Keccak.rot (Keccak.rot x a) b = Keccak.rot (Keccak.rot x b) a :=
  uint_ext fun i hi ↦ by
    rw [getLsbD_rot _ hb hi, getLsbD_rot _ ha (Nat.mod_lt _ (by norm_num)), getLsbD_rot _ ha hi,
      getLsbD_rot _ hb (Nat.mod_lt _ (by norm_num))]
    congr 1
    omega

/-- A rotation by `n < 64` is undone by one by `(64 - n) % 64` before it. -/
private theorem rot_inv (x : UInt64) {n : ℕ} (hn : n < 64) :
    Keccak.rot (Keccak.rot x ((64 - n) % 64)) n = x :=
  uint_ext fun i hi ↦ by
    rw [getLsbD_rot _ hn hi, getLsbD_rot _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))]
    congr 1
    omega

private theorem xor_cancel (a p q r : UInt64) : a ^^^ (p ^^^ q ^^^ r) ^^^ p ^^^ q ^^^ r = a :=
  uint_ext fun i _ ↦ by
    simp only [UInt64.toBitVec_xor, BitVec.getLsbD_xor]
    simp [Bool.xor_comm, Bool.xor_left_comm]

private theorem xor_five (p q r s u A B : UInt64) :
    (p ^^^ A ^^^ B) ^^^ (q ^^^ A ^^^ B) ^^^ (r ^^^ A ^^^ B) ^^^ (s ^^^ A ^^^ B) ^^^ (u ^^^ A ^^^ B) =
      (p ^^^ q ^^^ r ^^^ s ^^^ u) ^^^ A ^^^ B :=
  uint_ext fun i _ ↦ by
    simp only [UInt64.toBitVec_xor, BitVec.getLsbD_xor]
    simp [Bool.xor_comm, Bool.xor_left_comm]

private theorem xor_self_left (a b : UInt64) : a ^^^ a ^^^ b = b := by
  rw [UInt64.xor_self, UInt64.zero_xor]

/-- χ's inverse on a row, as five words. -/
private theorem chi_row (a b c d e : UInt64) :
    (a ^^^ (~~~b &&& (c ^^^ (~~~d &&& e)))) ^^^
      (~~~(b ^^^ (~~~c &&& (d ^^^ (~~~e &&& a)))) &&& (c ^^^ (~~~d &&& (e ^^^ (~~~a &&& b))))) =
      a :=
  uint_ext fun i hi ↦ by
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not, BitVec.getLsbD_xor,
      BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;>
      cases d.toBitVec.getLsbD i <;> cases e.toBitVec.getLsbD i <;> rfl

/-! ## Lanes of a state -/

private theorem lane_eq (a : KeccakState) {i : ℕ} (h : i < 25) : Keccak.lane a i = a[i] := by
  simp [Keccak.lane, h]

private theorem state_ext {a b : KeccakState}
    (h : ∀ i, i < 25 → Keccak.lane a i = Keccak.lane b i) : a = b :=
  Vector.ext fun i hi ↦ by rw [← lane_eq a hi, ← lane_eq b hi, h i hi]

private theorem getD_ofFn {n : ℕ} (f : Fin n → UInt64) {i : ℕ} (h : i < n) :
    (Vector.ofFn f).toArray.getD i 0 = f ⟨i, h⟩ := by
  simp [h]

private theorem lane_ofFn (f : Fin 25 → UInt64) {i : ℕ} (h : i < 25) :
    Keccak.lane (Vector.ofFn f) i = f ⟨i, h⟩ :=
  getD_ofFn f h

private theorem lane_set (a : KeccakState) (v : UInt64) {i : ℕ} (h : i < 25) :
    Keccak.lane (a.setIfInBounds 0 v) i = if 0 = i then v else Keccak.lane a i := by
  rw [lane_eq _ h, Vector.getElem_setIfInBounds h, lane_eq _ h]

/-! ## ι and χ -/

/-- ι with the round constant `rc`. -/
private def iota (a : KeccakState) (rc : UInt64) : KeccakState :=
  a.setIfInBounds 0 (Keccak.lane a 0 ^^^ rc)

/-- χ, as `Keccak.round` applies it. -/
private def chiF (b : KeccakState) : KeccakState := Vector.ofFn fun i ↦
  Keccak.lane b i ^^^ (~~~ Keccak.lane b (i.val - i.val % 5 + (i.val + 1) % 5) &&&
    Keccak.lane b (i.val - i.val % 5 + (i.val + 2) % 5))

private theorem round_eq (a : KeccakState) (rc : UInt64) :
    Keccak.round a rc = iota (chiF (Keccak.linear a)) rc := rfl

private theorem roundInv_eq (a : KeccakState) (rc : UInt64) :
    KeccakInv.round a rc = KeccakInv.linear (KeccakInv.chi (iota a rc)) := rfl

private theorem iota_iota (a : KeccakState) (rc : UInt64) : iota (iota a rc) rc = a :=
  state_ext fun i h ↦ by
    unfold iota
    rw [lane_set _ _ h, lane_set _ _ (by norm_num), lane_set _ _ h]
    by_cases hi : 0 = i
    · subst i
      simp only [↓reduceIte, UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]
    · simp only [hi, ↓reduceIte]

/-- Position `k` along the row of position `j`. -/
private def R (j k : ℕ) : ℕ := j - j % 5 + (j + k) % 5

private theorem R_lt {j : ℕ} (k : ℕ) (h : j < 25) : R j k < 25 := by unfold R; omega
private theorem R_zero (j : ℕ) : R j 0 = j := by unfold R; omega
private theorem R_R (j a b : ℕ) : R (R j a) b = R j (a + b) := by unfold R; omega
private theorem R_five (j : ℕ) : R j 5 = j := by unfold R; omega
private theorem R_six (j : ℕ) : R j 6 = R j 1 := by unfold R; omega

private theorem lane_chiF (b : KeccakState) {i : ℕ} (h : i < 25) :
    Keccak.lane (chiF b) i =
      Keccak.lane b i ^^^ (~~~ Keccak.lane b (R i 1) &&& Keccak.lane b (R i 2)) := by
  rw [chiF, lane_ofFn _ h]
  rfl

private theorem lane_chiInv (c : KeccakState) {j : ℕ} (h : j < 25) :
    Keccak.lane (KeccakInv.chi c) j = Keccak.lane c (R j 0) ^^^ (~~~ Keccak.lane c (R j 1) &&&
      (Keccak.lane c (R j 2) ^^^ (~~~ Keccak.lane c (R j 3) &&& Keccak.lane c (R j 4)))) := by
  rw [KeccakInv.chi, lane_ofFn _ h]
  rfl

private theorem chi_chiInv (c : KeccakState) : chiF (KeccakInv.chi c) = c :=
  state_ext fun i h ↦ by
    rw [lane_chiF _ h, lane_chiInv _ h, lane_chiInv _ (R_lt 1 h), lane_chiInv _ (R_lt 2 h)]
    simp only [R_R, Nat.reduceAdd, R_zero, R_five, R_six]
    exact chi_row _ _ _ _ _

/-! ## Products in `GF(2)[Z]/(Z^64 + 1)` -/

/-- `KeccakInv.rotations u v` from the bits `l` of `v` on, starting at `s`. -/
private def rotFold (u v : UInt64) (l : List ℕ) (s : UInt64) : UInt64 :=
  l.foldl (fun s z ↦ if (v >>> z.toUInt64) &&& 1 = 1 then s ^^^ Keccak.rot u z else s) s

private theorem rotations_eq (u v : UInt64) :
    KeccakInv.rotations u v = rotFold u v (List.range 64) 0 := rfl

private theorem rotFold_xor (a b v : UInt64) :
    ∀ (l : List ℕ), (∀ z ∈ l, z < 64) → ∀ s t : UInt64,
      rotFold (a ^^^ b) v l (s ^^^ t) = rotFold a v l s ^^^ rotFold b v l t
  | [], _, _, _ => rfl
  | z :: l, hl, s, t => by
    have hz : z < 64 := hl z (List.mem_cons_self ..)
    have hl' : ∀ y ∈ l, y < 64 := fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
    simp only [rotFold, List.foldl_cons]
    split
    · rw [show s ^^^ t ^^^ Keccak.rot (a ^^^ b) z =
          (s ^^^ Keccak.rot a z) ^^^ (t ^^^ Keccak.rot b z) by rw [rot_xor _ _ hz]; ac_rfl]
      exact rotFold_xor a b v l hl' _ _
    · exact rotFold_xor a b v l hl' _ _

private theorem rotFold_rot (u v : UInt64) {b : ℕ} (hb : b < 64) :
    ∀ (l : List ℕ), (∀ z ∈ l, z < 64) → ∀ s : UInt64,
      rotFold (Keccak.rot u b) v l (Keccak.rot s b) = Keccak.rot (rotFold u v l s) b
  | [], _, _ => rfl
  | z :: l, hl, s => by
    have hz : z < 64 := hl z (List.mem_cons_self ..)
    have hl' : ∀ y ∈ l, y < 64 := fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
    simp only [rotFold, List.foldl_cons]
    split
    · rw [rot_comm _ hb hz, ← rot_xor _ _ hb]
      exact rotFold_rot u v hb l hl' _
    · exact rotFold_rot u v hb l hl' _

private theorem rotations_xor (a b v : UInt64) :
    KeccakInv.rotations (a ^^^ b) v = KeccakInv.rotations a v ^^^ KeccakInv.rotations b v := by
  have h := rotFold_xor a b v (List.range 64) (fun z hz ↦ List.mem_range.mp hz) 0 0
  rwa [UInt64.xor_zero] at h

private theorem rotations_rot (u v : UInt64) {b : ℕ} (hb : b < 64) :
    KeccakInv.rotations (Keccak.rot u b) v = Keccak.rot (KeccakInv.rotations u v) b := by
  have h := rotFold_rot u v hb (List.range 64) (fun z hz ↦ List.mem_range.mp hz) 0
  rwa [rot_zero hb] at h

/-! ## Products in `GF(2)[X, Z]/(X^5 + 1, Z^64 + 1)` -/

/-- Five words, row `x` the coefficient of `X^x`. -/
private abbrev Row : Type := Fin 5 → UInt64

/-- The product by `P⁻¹` (`thetaInvCoeffs`), as `KeccakInv.linear` computes it. -/
private def mulQ (V : Row) (x : Fin 5) : UInt64 :=
  (List.range 5).foldl (fun s (i : ℕ) ↦
    s ^^^ KeccakInv.rotations (V (x - (Fin.ofNat 5 i))) (KeccakInv.thetaInvCoeffs.getD i 0)) 0

/-- The product by `P = 1 + X + X^4·Z`: θ on the parities. -/
private def mulP (W : Row) (x : Fin 5) : UInt64 := W x ^^^ W (x - 1) ^^^ Keccak.rot (W (x + 1)) 1

/-- The product by `X^a·Z^b`. -/
private def shift (a : Fin 5) (b : ℕ) (V : Row) (x : Fin 5) : UInt64 := Keccak.rot (V (x - a)) b

private def xorR (V V' : Row) : Row := fun y ↦ V y ^^^ V' y

private theorem xorR_apply (V V' : Row) (y : Fin 5) : xorR V V' y = V y ^^^ V' y := rfl

private theorem mulQ_xor (V V' : Row) (x : Fin 5) :
    mulQ (xorR V V') x = mulQ V x ^^^ mulQ V' x := by
  have key : ∀ (l : List ℕ) (s t : UInt64),
      l.foldl (fun s (i : ℕ) ↦ s ^^^ KeccakInv.rotations (xorR V V' (x - (Fin.ofNat 5 i)))
          (KeccakInv.thetaInvCoeffs.getD i 0)) (s ^^^ t) =
        l.foldl (fun s (i : ℕ) ↦ s ^^^ KeccakInv.rotations (V (x - (Fin.ofNat 5 i)))
          (KeccakInv.thetaInvCoeffs.getD i 0)) s ^^^
        l.foldl (fun s (i : ℕ) ↦ s ^^^ KeccakInv.rotations (V' (x - (Fin.ofNat 5 i)))
          (KeccakInv.thetaInvCoeffs.getD i 0)) t := by
    intro l
    induction l with
    | nil => intro s t; rfl
    | cons i l ih =>
      intro s t
      simp only [List.foldl_cons]
      rw [← ih]
      congr 1
      rw [xorR_apply, rotations_xor]
      ac_rfl
  have h := key (List.range 5) 0 0
  rwa [UInt64.xor_zero] at h

private theorem mulQ_shift (a : Fin 5) {b : ℕ} (hb : b < 64) (V : Row) (x : Fin 5) :
    mulQ (shift a b V) x = Keccak.rot (mulQ V (x - a)) b := by
  have key : ∀ (l : List ℕ) (s : UInt64),
      l.foldl (fun s (i : ℕ) ↦ s ^^^ KeccakInv.rotations (shift a b V (x - (Fin.ofNat 5 i)))
          (KeccakInv.thetaInvCoeffs.getD i 0)) (Keccak.rot s b) =
        Keccak.rot (l.foldl (fun s (i : ℕ) ↦ s ^^^ KeccakInv.rotations (V (x - a - (Fin.ofNat 5 i)))
          (KeccakInv.thetaInvCoeffs.getD i 0)) s) b := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons i l ih =>
      intro s
      simp only [List.foldl_cons]
      have h : Keccak.rot s b ^^^ KeccakInv.rotations (shift a b V (x - Fin.ofNat 5 i))
          (KeccakInv.thetaInvCoeffs.getD i 0) = Keccak.rot (s ^^^ KeccakInv.rotations
            (V (x - a - Fin.ofNat 5 i)) (KeccakInv.thetaInvCoeffs.getD i 0)) b := by
        rw [shift, rotations_rot _ _ hb, sub_right_comm, rot_xor _ _ hb]
      rw [h]
      exact ih _
  have h := key (List.range 5) 0
  rwa [rot_zero hb] at h

private theorem mulP_xor (W W' : Row) (x : Fin 5) :
    mulP (xorR W W') x = mulP W x ^^^ mulP W' x := by
  simp only [mulP, xorR_apply, rot_xor _ _ (by norm_num : 1 < 64)]
  ac_rfl

private theorem mulP_shift (a : Fin 5) {b : ℕ} (hb : b < 64) (W : Row) (x : Fin 5) :
    mulP (shift a b W) x = Keccak.rot (mulP W (x - a)) b := by
  simp only [mulP, shift, rot_xor _ _ hb, rot_comm _ hb (by norm_num : 1 < 64)]
  rw [show x - 1 - a = x - a - 1 by abel, show x + 1 - a = x - a + 1 by abel]

/-- `P·(P⁻¹·V)`. -/
private def mulPQ (V : Row) (x : Fin 5) : UInt64 := mulP (mulQ V) x

private theorem mulPQ_xor (V V' : Row) (x : Fin 5) :
    mulPQ (xorR V V') x = mulPQ V x ^^^ mulPQ V' x := by
  rw [mulPQ, show mulQ (xorR V V') = xorR (mulQ V) (mulQ V') from funext (mulQ_xor V V'),
    mulP_xor]
  rfl

private theorem mulPQ_shift (a : Fin 5) {b : ℕ} (hb : b < 64) (V : Row) (x : Fin 5) :
    mulPQ (shift a b V) x = Keccak.rot (mulPQ V (x - a)) b := by
  rw [mulPQ, show mulQ (shift a b V) = shift a b (mulQ V) from funext (mulQ_shift a hb V),
    mulP_shift a hb]
  rfl

private theorem mulPQ_zero (x : Fin 5) : mulPQ (fun _ ↦ 0) x = 0 := by
  have h := mulPQ_xor (fun _ ↦ 0) (fun _ ↦ 0) x
  rw [show xorR (fun _ ↦ (0 : UInt64)) (fun _ ↦ 0) = fun _ ↦ 0 from
    funext fun _ ↦ UInt64.xor_self] at h
  rw [h, UInt64.xor_self]

/-- The unit: bit `0` of row `0`. -/
private def unit0 : Row := fun y ↦ if y = 0 then 1 else 0

/-- **`P·P⁻¹ = 1`**, evaluated at the unit. -/
private theorem mul_unit0 : ∀ x, mulPQ unit0 x = unit0 x := by decide +kernel

/-- Row `a` holding `u`, the others zero. -/
private def single (a : Fin 5) (u : UInt64) : Row := fun y ↦ if y = a then u else 0

private theorem single_xor (a : Fin 5) (u w : UInt64) :
    single a (u ^^^ w) = xorR (single a u) (single a w) := by
  funext y
  simp only [single, xorR_apply]
  split
  · rfl
  · rw [UInt64.xor_zero]

private theorem single_rot (a : Fin 5) {b : ℕ} (hb : b < 64) :
    single a (Keccak.rot 1 b) = shift a b unit0 := by
  funext y
  simp only [single, shift, unit0]
  by_cases h : y = a
  · simp [h]
  · simp [h, sub_eq_zero, rot_zero hb]

/-- The bits of `u` below `n`. -/
private def lowBits (u : UInt64) (n : ℕ) : UInt64 :=
  (List.range n).foldl (fun s z ↦ s ^^^ if u.toBitVec.getLsbD z then Keccak.rot 1 z else 0) 0

private theorem lowBits_succ (u : UInt64) (n : ℕ) :
    lowBits u (n + 1) = lowBits u n ^^^ if u.toBitVec.getLsbD n then Keccak.rot 1 n else 0 := by
  simp only [lowBits, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem getLsbD_lowBits (u : UInt64) {i : ℕ} (hi : i < 64) :
    ∀ n, n ≤ 64 → (lowBits u n).toBitVec.getLsbD i = (decide (i < n) && u.toBitVec.getLsbD i)
  | 0, _ => by simp [lowBits]
  | n + 1, hn => by
    rw [lowBits_succ, UInt64.toBitVec_xor, BitVec.getLsbD_xor, getLsbD_lowBits u hi n (by omega)]
    have h1 : (Keccak.rot 1 n).toBitVec.getLsbD i = decide (i = n) := by
      rw [getLsbD_rot _ (by omega) hi]
      simp only [UInt64.toBitVec_one, BitVec.getLsbD_one]
      by_cases h : i = n
      · subst h
        simp
      · simp only [h, decide_false]
        simp only [decide_eq_false_iff_not, Bool.and_eq_false_imp]
        intro _
        omega
    split
    · rw [h1]
      by_cases h : i = n
      · subst h
        simp_all
      · simp only [h, decide_false, Bool.xor_false]
        congr 1
        simp only [decide_eq_decide]
        omega
    · rw [UInt64.toBitVec_zero, BitVec.getLsbD_zero, Bool.xor_false]
      by_cases h : i = n
      · subst h
        simp_all
      · congr 1
        simp only [decide_eq_decide]
        omega

private theorem lowBits_64 (u : UInt64) : lowBits u 64 = u :=
  uint_ext fun i hi ↦ by rw [getLsbD_lowBits u hi 64 le_rfl]; simp [hi]

private theorem mulPQ_single (a : Fin 5) (u : UInt64) (x : Fin 5) :
    mulPQ (single a u) x = single a u x := by
  rw [← lowBits_64 u]
  suffices ∀ n, n ≤ 64 → ∀ x, mulPQ (single a (lowBits u n)) x = single a (lowBits u n) x from
    this 64 le_rfl x
  intro n
  induction n with
  | zero =>
    intro _ x
    have h0 : single a (lowBits u 0) = fun _ ↦ 0 := by
      funext y
      simp only [single, lowBits, List.range_zero, List.foldl_nil, ite_self]
    rw [h0, mulPQ_zero]
  | succ n ih =>
    intro hn x
    rw [lowBits_succ, single_xor, mulPQ_xor, ih (by omega), xorR_apply]
    congr 1
    split
    · rw [single_rot a (by omega : n < 64), mulPQ_shift a (by omega), mul_unit0]
      rfl
    · have h0 : single a 0 = fun _ ↦ 0 := by
        funext y
        simp only [single, ite_self]
      rw [h0, mulPQ_zero]

/-- **`P·(P⁻¹·V) = V`.** -/
private theorem mul_eq (V : Row) (x : Fin 5) : mulPQ V x = V x := by
  have hV : V = xorR (single 0 (V 0)) (xorR (single 1 (V 1)) (xorR (single 2 (V 2))
      (xorR (single 3 (V 3)) (single 4 (V 4))))) := by
    funext y
    fin_cases y <;> simp [single, xorR]
  rw [hV]
  simp only [mulPQ_xor, mulPQ_single, xorR_apply]

/-! ## The linear part -/

/-- θ, as `Keccak.linear` applies it. -/
private def thetaF (a : KeccakState) : KeccakState := Vector.ofFn fun i ↦
  Keccak.lane a i ^^^ (KeccakInv.parities a).toArray.getD ((i.val + 4) % 5) 0 ^^^
    Keccak.rot ((KeccakInv.parities a).toArray.getD ((i.val + 1) % 5) 0) 1

private theorem linear_eq (a : KeccakState) :
    Keccak.linear a = (List.range 25).foldl (fun b i ↦ b.setIfInBounds (keccakPi i)
      (Keccak.rot (Keccak.lane (thetaF a) i) (keccakRho.getD i 0))) (Vector.replicate 25 0) :=
  rfl

/-- The parities before θ, from those after it: `P⁻¹` times them. -/
private def beforeOf (after : Vector UInt64 5) : Vector UInt64 5 := Vector.ofFn fun x ↦
  (List.range 5).foldl (fun s i ↦
    s ^^^ KeccakInv.rotations (after.toArray.getD ((x.val + 5 - i) % 5) 0)
      (KeccakInv.thetaInvCoeffs.getD i 0)) 0

/-- ρ and π undone. -/
private def unrhoPi (b : KeccakState) : KeccakState := Vector.ofFn fun i ↦
  Keccak.rot (Keccak.lane b (keccakPi i)) ((64 - keccakRho.getD i 0) % 64)

private theorem linearInv_eq (b : KeccakState) :
    KeccakInv.linear b = Vector.ofFn fun j ↦ Keccak.lane (unrhoPi b) j ^^^
      (KeccakInv.parities (unrhoPi b)).toArray.getD (j.val % 5) 0 ^^^
      (beforeOf (KeccakInv.parities (unrhoPi b))).toArray.getD (j.val % 5) 0 :=
  rfl

/-- `P·(P⁻¹·v) = v` on a vector's entries. -/
private theorem beforeOf_eq (v : Vector UInt64 5) {x : ℕ} (hx : x < 5) :
    v.toArray.getD x 0 = (beforeOf v).toArray.getD x 0 ^^^
      (beforeOf v).toArray.getD ((x + 4) % 5) 0 ^^^
      Keccak.rot ((beforeOf v).toArray.getD ((x + 1) % 5) 0) 1 := by
  set V : Row := fun y ↦ v.toArray.getD y 0
  have hB : ∀ y (hy : y < 5), (beforeOf v).toArray.getD y 0 = mulQ V ⟨y, hy⟩ := by
    intro y hy
    rw [beforeOf, getD_ofFn _ hy, mulQ]
    refine List.foldl_ext _ _ _ fun s i hi ↦ ?_
    have hi : i < 5 := List.mem_range.mp hi
    congr 3
    simp only [Fin.sub_def, Fin.val_ofNat]
    congr 1
    omega
  rw [hB x hx, hB _ (Nat.mod_lt _ (by norm_num)), hB _ (Nat.mod_lt _ (by norm_num))]
  have h := mul_eq V ⟨x, hx⟩
  rw [mulPQ, mulP] at h
  rw [show (⟨(x + 4) % 5, Nat.mod_lt _ (by norm_num)⟩ : Fin 5) = ⟨x, hx⟩ - 1 by
      ext; simp only [Fin.sub_def]; simp; omega,
    show (⟨(x + 1) % 5, Nat.mod_lt _ (by norm_num)⟩ : Fin 5) = ⟨x, hx⟩ + 1 by
      ext; simp [Fin.val_add]]
  exact h.symm

/-- The parities after `KeccakInv.linear` are those before θ. -/
private theorem parities_linearInv (b : KeccakState) {x : ℕ} (hx : x < 5) :
    (KeccakInv.parities (KeccakInv.linear b)).toArray.getD x 0 =
      (beforeOf (KeccakInv.parities (unrhoPi b))).toArray.getD x 0 := by
  rw [KeccakInv.parities, getD_ofFn _ hx]
  simp only [linearInv_eq, lane_ofFn _ (by omega : x < 25), lane_ofFn _ (by omega : x + 5 < 25),
    lane_ofFn _ (by omega : x + 10 < 25), lane_ofFn _ (by omega : x + 15 < 25),
    lane_ofFn _ (by omega : x + 20 < 25)]
  rw [show (x + 5) % 5 = x by omega, show (x + 10) % 5 = x by omega,
    show (x + 15) % 5 = x by omega, show (x + 20) % 5 = x by omega, Nat.mod_eq_of_lt hx,
    xor_five, show (KeccakInv.parities (unrhoPi b)).toArray.getD x 0 = _ from getD_ofFn _ hx,
    xor_self_left]

private theorem theta_linearInv (b : KeccakState) :
    thetaF (KeccakInv.linear b) = unrhoPi b :=
  state_ext fun i h ↦ by
    rw [thetaF, lane_ofFn _ h]
    dsimp only
    rw [parities_linearInv _ (Nat.mod_lt _ (by norm_num)),
      parities_linearInv _ (Nat.mod_lt _ (by norm_num)), linearInv_eq, lane_ofFn _ h]
    dsimp only
    rw [beforeOf_eq _ (Nat.mod_lt i (by norm_num : 0 < 5)),
      show (i % 5 + 4) % 5 = (i + 4) % 5 by omega, show (i % 5 + 1) % 5 = (i + 1) % 5 by omega]
    exact xor_cancel _ _ _ _

/-- A fold setting distinct positions: the position `σ i` of a member `i` holds `g i`, one no
member sets keeps its value. -/
private theorem foldl_set_out {n : ℕ} (σ : ℕ → ℕ) (g : ℕ → UInt64) :
    ∀ (l : List ℕ) (init : Vector UInt64 n) (j : ℕ) (hj : j < n), j ∉ l.map σ →
      (l.foldl (fun b i ↦ b.setIfInBounds (σ i) (g i)) init)[j] = init[j]
  | [], _, _, _, _ => rfl
  | x :: l, init, j, hj, hn => by
    rw [List.foldl_cons, foldl_set_out σ g l _ j hj (fun h ↦ hn (List.mem_cons_of_mem _ h)),
      Vector.getElem_setIfInBounds hj]
    split
    · rename_i h
      exact absurd (List.mem_map.mpr ⟨x, List.mem_cons_self .., h⟩) hn
    · rfl

private theorem foldl_set_in {n : ℕ} (σ : ℕ → ℕ) (g : ℕ → UInt64) :
    ∀ (l : List ℕ) (init : Vector UInt64 n), (l.map σ).Nodup → ∀ i ∈ l, ∀ (h : σ i < n),
      (l.foldl (fun b i ↦ b.setIfInBounds (σ i) (g i)) init)[σ i] = g i
  | [], _, _, _, hi, _ => absurd hi List.not_mem_nil
  | x :: l, init, hnd, i, hi, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [foldl_set_out σ g l _ _ h hnd.1, Vector.getElem_setIfInBounds h]
      simp
    · exact foldl_set_in σ g l _ hnd.2 i hi h

private theorem keccakPi_lt : ∀ i < 25, keccakPi i < 25 := by decide
private theorem keccakPi_onto : ∀ j < 25, ∃ i < 25, keccakPi i = j := by decide
private theorem keccakPi_nodup : ((List.range 25).map keccakPi).Nodup := by decide
private theorem keccakRho_lt : ∀ i < 25, keccakRho.getD i 0 < 64 := by decide

private theorem linear_linearInv (b : KeccakState) : Keccak.linear (KeccakInv.linear b) = b :=
  state_ext fun j h ↦ by
    obtain ⟨i, hi, rfl⟩ := keccakPi_onto j h
    rw [linear_eq, theta_linearInv, lane_eq _ h,
      foldl_set_in keccakPi _ _ _ keccakPi_nodup i (List.mem_range.mpr hi) h, unrhoPi,
      lane_ofFn _ hi]
    exact rot_inv _ (keccakRho_lt i hi)

/-! ## The permutation -/

private theorem round_round (a : KeccakState) (rc : UInt64) :
    Keccak.round (KeccakInv.round a rc) rc = a := by
  rw [round_eq, roundInv_eq, linear_linearInv, chi_chiInv, iota_iota]

private theorem foldl_round (s : KeccakState) :
    ∀ l : List UInt64, l.foldl Keccak.round (l.reverse.foldl KeccakInv.round s) = s
  | [] => rfl
  | rc :: l => by
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, round_round]
    exact foldl_round s l

end LeanVM.Prover.KeccakInv

namespace LeanVM.Prover

open LeanVM.Parameters LeanVM.Semantics

/-- **The inverse permutation inverts Keccak-f[1600]**: `keccakF1600Inv s` permutes to `s`. -/
public theorem keccakF1600_keccakF1600Inv (s : KeccakState) : keccakF1600 (keccakF1600Inv s) = s :=
  KeccakInv.foldl_round s keccakRC

end LeanVM.Prover
