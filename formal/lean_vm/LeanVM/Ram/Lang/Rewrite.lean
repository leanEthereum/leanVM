module

public import LeanVM.Ram.Lang.Encoding
public import LeanVM.Ram.Lang.FieldMul
import EthLib.Cryptography.Proofs.Hash.Keccak.State

/-!
# The compiler's rewrites and encoding lemmas

* the encodings of Lean's data (`enc_some`, `enc_cons`, …);
* `Rewrite`: library functions compiled through equal forms, the compiler's rewrites
  (`Ram/Compiler.lean`).
-/

namespace LeanVM.Ram.Lang

open LeanVM.Parameters
open LeanVM.Protocol.Verifier (carryless)

@[expose] public section

theorem u8_lt (x : UInt8) : x.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le x.toNat_lt (by decide)

theorem uint64_toNat_not (a : UInt64) : (~~~a).toNat = a.toNat ^^^ 18446744073709551615 := by
  rw [← UInt64.toNat_toBitVec, UInt64.toBitVec_not, ← BitVec.xor_allOnes, BitVec.toNat_xor,
    BitVec.toNat_allOnes, UInt64.toNat_toBitVec]

/-! ## Encodings -/

section MachineEncoding

variable {α β : Type} [MachineEncoding α] [MachineEncoding β]

@[simp] theorem enc_none : encodeValue (none : Option α) = .constructor 0 [] := rfl
@[simp] theorem enc_some (a : α) : encodeValue (some a) = .constructor 1 [encodeValue a] := rfl
@[simp] theorem enc_nil : encodeValue ([] : List α) = .constructor 0 [] := rfl
@[simp] theorem enc_cons (a : α) (l : List α) : encodeValue (a :: l) = .constructor 1 [encodeValue a, encodeValue l] := rfl
@[simp] theorem enc_pair (a : α) (b : β) : encodeValue (a, b) = .constructor 0 [encodeValue a, encodeValue b] := rfl
@[simp] theorem enc_true : encodeValue true = .constructor 1 [] := rfl
@[simp] theorem enc_false : encodeValue false = .constructor 0 [] := rfl
@[simp] theorem enc_nat (n : ℕ) : encodeValue n = .nat n := rfl
@[simp] theorem enc_word (x : UInt64) : encodeValue x = .nat x.toNat := rfl
@[simp] theorem enc_u8 (x : UInt8) : encodeValue x = .nat x.toNat := rfl
@[simp] theorem enc_k (x : K) : encodeValue x = .nat x.lane.toNat := rfl
@[simp] theorem enc_array (a : Array α) : encodeValue a = .array (a.map encodeValue) := rfl

theorem enc_bool (b : Bool) : encodeValue b = MachineValue.ofBool b := rfl

end MachineEncoding

/-! ## Rewrites: library functions compiled through equal forms -/

namespace Rewrite

theorem arrayZipWith {α β γ : Type} (f : α → β → γ) (a : Array α) (b : Array β) :
    Array.zipWith f a b = (List.zipWith f a.toList b.toList).toArray := by
  apply Array.ext'
  simp [Array.toList_zipWith]

theorem natTwoPow (k : ℕ) : 2 ^ k = 1 <<< k := by simp [Nat.shiftLeft_eq]

/-- Equality of lists, decided by their elements' equality. -/
theorem decideEqList {α : Type} [DecidableEq α] (l₁ l₂ : List α) {inst : Decidable (l₁ = l₂)} :
    @decide (l₁ = l₂) inst = @List.beq α instBEqOfDecidableEq l₁ l₂ := by
  rw [show @List.beq α instBEqOfDecidableEq l₁ l₂ = (l₁ == l₂) from rfl]
  by_cases h : l₁ = l₂ <;> simp [h]

/-- A cast along an equation with a constant motive (a literal pattern's `h ▸`): the value. -/
theorem eqNdrecConst {α β : Sort _} {a b : α} (x : β) (h : a = b) :
    @Eq.ndrec α a (fun _ ↦ β) x b h = x := by
  subst h; rfl

/-- The last element: the head of the reversal (`List.getLast` carries a proof). -/
theorem listGetLastD {α : Type} (l : List α) (d : α) : l.getLastD d = l.reverse.headD d := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_head?_reverse, List.headD_eq_head?_getD]

theorem uint64Default : (default : UInt64) = 0 := rfl

theorem uint8Default : (default : UInt8) = 0 := rfl

/-- `K.ofBits`: the word of the number modulo `2^64`. -/
theorem kOfBits (n : ℕ) : K.ofBits n = K.ofLane n.toUInt64 := rfl

/-- Addition in `E`, limb by limb. -/
theorem eAdd (x y : E) : x + y = E.ofLimbs (x.limb 0 + y.limb 0) (x.limb 1 + y.limb 1) := by
  rw [← ofLimbs_limb x, ← ofLimbs_limb y, add_limbs]; simp

/-- Multiplication in `E`: four products of limbs and one by `g`, `y^2 = x·y + 1`. -/
theorem eMul (x y : E) : x * y =
    let x0 := x.limb 0; let x1 := x.limb 1
    let y0 := y.limb 0; let y1 := y.limb 1
    let c2 := x1 * y1
    E.ofLimbs (x0 * y0 + c2) (x0 * y1 + x1 * y0 + g * c2) := by
  conv_lhs => rw [← ofLimbs_limb x, ← ofLimbs_limb y, mul_limbs]

theorem eZero : (0 : E) = E.ofLimbs 0 0 := by
  apply E.ext; intro i; fin_cases i <;> simp [limb_zero]

/-- `1` of `E`: the limbs `1, 0` (as `E`'s encoding reads it; the generic constructor path does
not). -/
theorem eOne : (1 : E) = E.ofLimbs 1 0 := by
  rw [← ofK_eq_ofLimbs]; exact (map_one (algebraMap K E)).symm

/-- Equality in `E`: of the limbs. -/
theorem decideEqE (x y : E) {inst : Decidable (x = y)} :
    @decide (x = y) inst = decide (x.limb 0 = y.limb 0 ∧ x.limb 1 = y.limb 1) := by
  have : x = y ↔ (x.limb 0 = y.limb 0 ∧ x.limb 1 = y.limb 1) := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h0, h1⟩; apply E.ext; intro i; fin_cases i <;> assumption
  simp only [this]

/-- The values `f i, …, f (n - 1)`. -/
def ofFnFrom {α : Type} {n : ℕ} (f : Fin n → α) (i : ℕ) : List α :=
  if h : i < n then f ⟨i, h⟩ :: ofFnFrom f (i + 1) else []
termination_by n - i

theorem ofFnFrom_eq {α : Type} {n : ℕ} (f : Fin n → α) :
    ∀ k i, n - i = k → ofFnFrom f i = (List.ofFn f).drop i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [ofFnFrom, dite_eq_right_iff.2 (fun h ↦ absurd h (by omega))]
    simp [show n ≤ i by omega]
  | succ k ih =>
    intro i hi
    have hin : i < n := by omega
    rw [ofFnFrom]
    simp only [hin, ↓reduceDIte]
    rw [ih (i + 1) (by omega)]
    have hl : i < (List.ofFn f).length := by simp; omega
    rw [List.drop_eq_getElem_cons hl]
    simp

/-- The indices `i, …, n - 1` of `Fin n` (`List.finRange`'s, without a type parameter: its
element type depends on `n`). -/
def finRangeFrom (n i : ℕ) : List (Fin n) :=
  if h : i < n then ⟨i, h⟩ :: finRangeFrom n (i + 1) else []
termination_by n - i

theorem finRangeFrom_eq (n : ℕ) : ∀ i, finRangeFrom n i = ofFnFrom (fun j : Fin n ↦ j) i := by
  intro i
  induction h : n - i generalizing i with
  | zero =>
    rw [finRangeFrom, ofFnFrom]
    simp [show ¬ i < n by omega]
  | succ k ih =>
    rw [finRangeFrom, ofFnFrom]
    simp only [show i < n by omega, ↓reduceDIte, ih (i + 1) (by omega)]

theorem listFinRange (n : ℕ) : List.finRange n = finRangeFrom n 0 := by
  rw [finRangeFrom_eq, ofFnFrom_eq _ n 0 (by omega), List.drop_zero, List.finRange]

/-- `Array.ofFn` through a list. -/
theorem arrOfFn {α : Type} {n : ℕ} (f : Fin n → α) : Array.ofFn f = (ofFnFrom f 0).toArray := by
  apply Array.ext'
  rw [Array.toList_ofFn, List.toList_toArray, ofFnFrom_eq f n 0 (by omega), List.drop_zero]

/-- `Nat.log2` of a number below `2 ^ 2 ^ k`, the width halved `k` times. -/
def log2Below : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => if n >>> 2 ^ k = 0 then log2Below k n else 2 ^ k + log2Below k (n >>> 2 ^ k)

theorem lt_of_shiftRight_eq_zero {n m : ℕ} (h : n >>> m = 0) : n < 2 ^ m := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff] at h
  rcases h with h | h
  · exact absurd h (by positivity)
  · exact h

theorem le_of_shiftRight_ne_zero {n m : ℕ} (h : n >>> m ≠ 0) : 2 ^ m ≤ n := by
  by_contra h'
  exact h (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (by omega))

/-- The number of halvings for `n`, from `k`: the least `k' ≥ k` with `n < 2 ^ 2 ^ k'`, searched at
most `fuel` steps. -/
def log2Width (n : ℕ) : ℕ → ℕ → ℕ
  | k, 0 => k
  | k, fuel + 1 => if n >>> 2 ^ k = 0 then k else log2Width n (k + 1) fuel

/-- `Nat.log2` in logarithmically many steps: `n < 2 ^ 2 ^ n`, so `n` steps of search suffice. -/
def log2Fast (n : ℕ) : ℕ := log2Below (log2Width n 0 n) n

theorem lt_log2Width (n : ℕ) : ∀ k fuel, n < 2 ^ 2 ^ (k + fuel) → n < 2 ^ 2 ^ log2Width n k fuel
  | k, 0, h => h
  | k, fuel + 1, h => by
    rw [log2Width]
    split
    · exact lt_of_shiftRight_eq_zero (by assumption)
    · exact lt_log2Width n (k + 1) fuel (by rwa [Nat.add_right_comm, Nat.add_assoc])

theorem log2Below_eq : ∀ k n, n < 2 ^ 2 ^ k → log2Below k n = Nat.log2 n
  | 0, n, h => by
    simp only [pow_zero, pow_one] at h
    rw [log2Below]; interval_cases n <;> decide
  | k + 1, n, h => by
    rw [log2Below]
    split
    · exact log2Below_eq k n (lt_of_shiftRight_eq_zero (by assumption))
    · rename_i hs
      have hm := le_of_shiftRight_ne_zero hs
      have hlt : n >>> 2 ^ k < 2 ^ 2 ^ k := by
        rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← two_mul,
          ← pow_succ']
        exact h
      rw [log2Below_eq k _ hlt]
      have hn : n ≠ 0 := by have := Nat.one_le_two_pow (n := 2 ^ k); omega
      have hq : n >>> 2 ^ k ≠ 0 := hs
      have hd : ∀ a, n >>> 2 ^ k < a ↔ n < a * 2 ^ 2 ^ k := fun a ↦ by
        rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity)]
      have hd' : ∀ a, a ≤ n >>> 2 ^ k ↔ a * 2 ^ 2 ^ k ≤ n := fun a ↦ by
        rw [Nat.shiftRight_eq_div_pow, Nat.le_div_iff_mul_le (by positivity)]
      apply le_antisymm
      · rw [Nat.le_log2 hn, pow_add, mul_comm, ← hd']
        exact (Nat.le_log2 hq).mp le_rfl
      · rw [← Nat.lt_succ_iff, Nat.log2_lt hn, Nat.succ_eq_add_one, add_assoc, pow_add,
          mul_comm, ← hd]
        exact Nat.lt_log2_self

theorem natLog2 (n : ℕ) : Nat.log2 n = log2Fast n :=
  (log2Below_eq _ n (lt_log2Width n 0 n (by
    rw [Nat.zero_add]
    exact Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right (by omega) Nat.lt_two_pow_self.le)))).symm

/-- The product `f 0 * … * f (n - 1)`, from the left. -/
def prodRange {M : Type} [CommMonoid M] (f : ℕ → M) : ℕ → M
  | 0 => 1
  | n + 1 => prodRange f n * f n

/-- A product over `range n`: `prodRange`. -/
theorem finsetProdRange {M : Type} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∏ v ∈ Finset.range n, f v = prodRange f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.prod_range_succ, ih, prodRange]

theorem listOfFn {α : Type} {n : ℕ} (f : Fin n → α) : List.ofFn f = ofFnFrom f 0 := by
  rw [ofFnFrom_eq f n 0 (by omega), List.drop_zero]

theorem vecOfFn {α : Type} {n : ℕ} (f : Fin n → α) : Vector.ofFn f = ⟨Array.ofFn f, by simp⟩ := rfl

open EthLib.Cryptography.Hash.Keccak in
/-- A Keccak state built lane by lane: the vector of its lanes. -/
theorem stateOfFn (f : Fin 25 → UInt64) : State.ofFn f = ofLanesVector (Vector.ofFn f) := by
  ext i
  simp only [ofLanesVector, State.get_ofFn]
  exact (Vector.getElem_ofFn i.isLt).symm

open EthLib.Cryptography.Hash.Keccak in
/-- The zero Keccak state: the vector of `25` zeros. -/
theorem stateZero :
    State.zero = ofLanesVector ⟨Array.replicate 25 0, Array.size_replicate⟩ := by
  ext i
  simp [ofLanesVector, Vector.get]

open EthLib.Cryptography.Hash.Keccak in
/-- A Keccak state's lanes: its vector's. -/
theorem stateGet (s : State) : s.get = (lanesVector s).get := by
  funext i
  exact (Vector.getElem_ofFn i.isLt).symm

open EthLib.Cryptography.Hash.Keccak in
/-- Lane `i` of a Keccak state: entry `i` of its vector. -/
theorem stateGetApp (s : State) (i : Fin 25) : s.get i = (lanesVector s)[i.val]'i.isLt := by
  simp [lanesVector]

open EthLib.Cryptography.Hash.Keccak in
/-- A Keccak state's lanes as a list: its vector's. -/
theorem stateToList (s : State) : List.ofFn s.get = (lanesVector s).toList := by
  rw [lanesVector, Vector.toList_ofFn]

open EthLib.Cryptography.Hash.Keccak in
/-- Lane `n` of a Keccak state, `0` past the last: entry `n` of its lanes' array. -/
theorem stateGetD (s : State) (n : ℕ) : s.getD n = (lanesVector s).toArray.getD n 0 := by
  rcases Nat.lt_or_ge n 25 with h | h
  · rw [show n = (⟨n, h⟩ : Fin 25).val from rfl, State.getD_val]
    simp [lanesVector, h]
  · rw [State.getD_of_le s h]
    have : (lanesVector s).toArray.size ≤ n := by simpa using h
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none this]

open EthLib.Cryptography.Hash.Keccak in
/-- A Keccak state of its `25` lanes: the vector of them. -/
theorem stateMk (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
    a23 a24 : UInt64) :
    State.mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23
        a24 =
      ofLanesVector ⟨#[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
        a17, a18, a19, a20, a21, a22, a23, a24], rfl⟩ := rfl

open EthLib.Cryptography.Hash.Keccak in
/-- Lane `0` of a Keccak state: entry `0` of its vector. -/
theorem stateA0 (s : State) : s.a0 = (lanesVector s)[0] := by
  rw [lanesVector, Vector.getElem_ofFn]; rfl

open EthLib.Cryptography.Hash.Keccak in
/-- Lane `1` of a Keccak state: entry `1` of its vector. -/
theorem stateA1 (s : State) : s.a1 = (lanesVector s)[1] := by
  rw [lanesVector, Vector.getElem_ofFn]; rfl

open EthLib.Cryptography.Hash.Keccak in
/-- Lane `2` of a Keccak state: entry `2` of its vector. -/
theorem stateA2 (s : State) : s.a2 = (lanesVector s)[2] := by
  rw [lanesVector, Vector.getElem_ofFn]; rfl

open EthLib.Cryptography.Hash.Keccak in
/-- Lane `3` of a Keccak state: entry `3` of its vector. -/
theorem stateA3 (s : State) : s.a3 = (lanesVector s)[3] := by
  rw [lanesVector, Vector.getElem_ofFn]; rfl

open EthLib.Cryptography.Hash.Keccak in
/-- Lane `4` of a Keccak state: entry `4` of its vector. -/
theorem stateA4 (s : State) : s.a4 = (lanesVector s)[4] := by
  rw [lanesVector, Vector.getElem_ofFn]; rfl

open EthLib.Cryptography.Hash.Keccak in
/-- Lane `5` of a Keccak state: entry `5` of its vector. -/
theorem stateA5 (s : State) : s.a5 = (lanesVector s)[5] := by
  rw [lanesVector, Vector.getElem_ofFn]; rfl

open EthLib.Cryptography.Hash.Keccak in
/-- Lane `6` of a Keccak state: entry `6` of its vector. -/
theorem stateA6 (s : State) : s.a6 = (lanesVector s)[6] := by
  rw [lanesVector, Vector.getElem_ofFn]; rfl

open EthLib.Cryptography.Hash.Keccak in
/-- Lane `7` of a Keccak state: entry `7` of its vector. -/
theorem stateA7 (s : State) : s.a7 = (lanesVector s)[7] := by
  rw [lanesVector, Vector.getElem_ofFn]; rfl

open EthLib.Cryptography.Hash.Keccak in
/-- Lane `8` of a Keccak state: entry `8` of its vector. -/
theorem stateA8 (s : State) : s.a8 = (lanesVector s)[8] := by
  rw [lanesVector, Vector.getElem_ofFn]; rfl

open EthLib.Cryptography.Hash.Keccak in
/-- Lane `9` of a Keccak state: entry `9` of its vector. -/
theorem stateA9 (s : State) : s.a9 = (lanesVector s)[9] := by
  rw [lanesVector, Vector.getElem_ofFn]; rfl

open EthLib.Cryptography.Hash.Keccak in
/-- Lane `10` of a Keccak state: entry `10` of its vector. -/
theorem stateA10 (s : State) : s.a10 = (lanesVector s)[10] := by
  rw [lanesVector, Vector.getElem_ofFn]; rfl

open EthLib.Cryptography.Hash.Keccak in
/-- Lane `11` of a Keccak state: entry `11` of its vector. -/
theorem stateA11 (s : State) : s.a11 = (lanesVector s)[11] := by
  rw [lanesVector, Vector.getElem_ofFn]; rfl

open EthLib.Cryptography.Hash.Keccak in
/-- Lane `12` of a Keccak state: entry `12` of its vector. -/
theorem stateA12 (s : State) : s.a12 = (lanesVector s)[12] := by
  rw [lanesVector, Vector.getElem_ofFn]; rfl

open EthLib.Cryptography.Hash.Keccak in
/-- Lane `13` of a Keccak state: entry `13` of its vector. -/
theorem stateA13 (s : State) : s.a13 = (lanesVector s)[13] := by
  rw [lanesVector, Vector.getElem_ofFn]; rfl

open EthLib.Cryptography.Hash.Keccak in
/-- Lane `14` of a Keccak state: entry `14` of its vector. -/
theorem stateA14 (s : State) : s.a14 = (lanesVector s)[14] := by
  rw [lanesVector, Vector.getElem_ofFn]; rfl

open EthLib.Cryptography.Hash.Keccak in
/-- Lane `15` of a Keccak state: entry `15` of its vector. -/
theorem stateA15 (s : State) : s.a15 = (lanesVector s)[15] := by
  rw [lanesVector, Vector.getElem_ofFn]; rfl

open EthLib.Cryptography.Hash.Keccak in
/-- Lane `16` of a Keccak state: entry `16` of its vector. -/
theorem stateA16 (s : State) : s.a16 = (lanesVector s)[16] := by
  rw [lanesVector, Vector.getElem_ofFn]; rfl

open EthLib.Cryptography.Hash.Keccak in
/-- Lane `17` of a Keccak state: entry `17` of its vector. -/
theorem stateA17 (s : State) : s.a17 = (lanesVector s)[17] := by
  rw [lanesVector, Vector.getElem_ofFn]; rfl

open EthLib.Cryptography.Hash.Keccak in
/-- Lane `18` of a Keccak state: entry `18` of its vector. -/
theorem stateA18 (s : State) : s.a18 = (lanesVector s)[18] := by
  rw [lanesVector, Vector.getElem_ofFn]; rfl

open EthLib.Cryptography.Hash.Keccak in
/-- Lane `19` of a Keccak state: entry `19` of its vector. -/
theorem stateA19 (s : State) : s.a19 = (lanesVector s)[19] := by
  rw [lanesVector, Vector.getElem_ofFn]; rfl

open EthLib.Cryptography.Hash.Keccak in
/-- Lane `20` of a Keccak state: entry `20` of its vector. -/
theorem stateA20 (s : State) : s.a20 = (lanesVector s)[20] := by
  rw [lanesVector, Vector.getElem_ofFn]; rfl

open EthLib.Cryptography.Hash.Keccak in
/-- Lane `21` of a Keccak state: entry `21` of its vector. -/
theorem stateA21 (s : State) : s.a21 = (lanesVector s)[21] := by
  rw [lanesVector, Vector.getElem_ofFn]; rfl

open EthLib.Cryptography.Hash.Keccak in
/-- Lane `22` of a Keccak state: entry `22` of its vector. -/
theorem stateA22 (s : State) : s.a22 = (lanesVector s)[22] := by
  rw [lanesVector, Vector.getElem_ofFn]; rfl

open EthLib.Cryptography.Hash.Keccak in
/-- Lane `23` of a Keccak state: entry `23` of its vector. -/
theorem stateA23 (s : State) : s.a23 = (lanesVector s)[23] := by
  rw [lanesVector, Vector.getElem_ofFn]; rfl

open EthLib.Cryptography.Hash.Keccak in
/-- Lane `24` of a Keccak state: entry `24` of its vector. -/
theorem stateA24 (s : State) : s.a24 = (lanesVector s)[24] := by
  rw [lanesVector, Vector.getElem_ofFn]; rfl

open EthLib.Cryptography.Hash.Keccak in
/-- A word XORed into lane `i` of a Keccak state: the vector of its lanes, each lane tested against
`i`, so that the state is built once and not once per lane. The index and the word are bound
once, so that the code computes them once. -/
theorem stateXorLane (A : State) (i : ℕ) (v : UInt64) :
    A.xorLane i v = let j := i; let w := v; ofLanesVector ⟨#[
      if j = 0 then (lanesVector A)[0] ^^^ w else (lanesVector A)[0],
      if j = 1 then (lanesVector A)[1] ^^^ w else (lanesVector A)[1],
      if j = 2 then (lanesVector A)[2] ^^^ w else (lanesVector A)[2],
      if j = 3 then (lanesVector A)[3] ^^^ w else (lanesVector A)[3],
      if j = 4 then (lanesVector A)[4] ^^^ w else (lanesVector A)[4],
      if j = 5 then (lanesVector A)[5] ^^^ w else (lanesVector A)[5],
      if j = 6 then (lanesVector A)[6] ^^^ w else (lanesVector A)[6],
      if j = 7 then (lanesVector A)[7] ^^^ w else (lanesVector A)[7],
      if j = 8 then (lanesVector A)[8] ^^^ w else (lanesVector A)[8],
      if j = 9 then (lanesVector A)[9] ^^^ w else (lanesVector A)[9],
      if j = 10 then (lanesVector A)[10] ^^^ w else (lanesVector A)[10],
      if j = 11 then (lanesVector A)[11] ^^^ w else (lanesVector A)[11],
      if j = 12 then (lanesVector A)[12] ^^^ w else (lanesVector A)[12],
      if j = 13 then (lanesVector A)[13] ^^^ w else (lanesVector A)[13],
      if j = 14 then (lanesVector A)[14] ^^^ w else (lanesVector A)[14],
      if j = 15 then (lanesVector A)[15] ^^^ w else (lanesVector A)[15],
      if j = 16 then (lanesVector A)[16] ^^^ w else (lanesVector A)[16],
      if j = 17 then (lanesVector A)[17] ^^^ w else (lanesVector A)[17],
      if j = 18 then (lanesVector A)[18] ^^^ w else (lanesVector A)[18],
      if j = 19 then (lanesVector A)[19] ^^^ w else (lanesVector A)[19],
      if j = 20 then (lanesVector A)[20] ^^^ w else (lanesVector A)[20],
      if j = 21 then (lanesVector A)[21] ^^^ w else (lanesVector A)[21],
      if j = 22 then (lanesVector A)[22] ^^^ w else (lanesVector A)[22],
      if j = 23 then (lanesVector A)[23] ^^^ w else (lanesVector A)[23],
      if j = 24 then (lanesVector A)[24] ^^^ w else (lanesVector A)[24]], rfl⟩ := by
  dsimp only
  rw [← stateMk]
  simp only [← stateA0, ← stateA1, ← stateA2, ← stateA3, ← stateA4, ← stateA5, ← stateA6,
    ← stateA7, ← stateA8, ← stateA9, ← stateA10, ← stateA11, ← stateA12, ← stateA13, ← stateA14,
    ← stateA15, ← stateA16, ← stateA17, ← stateA18, ← stateA19, ← stateA20, ← stateA21,
    ← stateA22, ← stateA23, ← stateA24]
  rcases Nat.lt_or_ge i 25 with h | h
  · interval_cases i <;> rfl
  · -- past the last lane every lane's test fails, and the state is unchanged (EthLib)
    simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega,
      show i ≠ 4 by omega, show i ≠ 5 by omega, show i ≠ 6 by omega, show i ≠ 7 by omega,
      show i ≠ 8 by omega, show i ≠ 9 by omega, show i ≠ 10 by omega, show i ≠ 11 by omega,
      show i ≠ 12 by omega, show i ≠ 13 by omega, show i ≠ 14 by omega, show i ≠ 15 by omega,
      show i ≠ 16 by omega, show i ≠ 17 by omega, show i ≠ 18 by omega, show i ≠ 19 by omega,
      show i ≠ 20 by omega, show i ≠ 21 by omega, show i ≠ 22 by omega, show i ≠ 23 by omega,
      show i ≠ 24 by omega, ite_false]
    exact State.xorLane_of_le A h v

/-- Byte `i` of a byte string, `0` past its end: entry `i` of its array. -/
theorem byteAtOrZero (data : ByteArray) (i : ℕ) :
    EthLib.Base.byteAtOrZero data i = data.data.getD i 0 := by
  unfold EthLib.Base.byteAtOrZero
  rw [Array.getD_eq_getD_getElem?]
  split
  · rename_i h
    rw [Array.getElem?_eq_getElem h]
    rfl
  · rename_i h
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt h)]
    rfl

/-- A byte string's slice: through its list. -/
theorem byteArrayExtract (a : ByteArray) (b e : ℕ) :
    a.extract b e = ⟨((a.data.toList.drop b).take (e - b)).toArray⟩ := by
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  apply Array.ext'
  simp [Array.toList_extract, List.extract]

/-- Two byte strings joined: through their lists. -/
theorem byteArrayAppend (a b : ByteArray) :
    a ++ b = ⟨(a.data.toList ++ b.data.toList).toArray⟩ := by
  apply ByteArray.ext
  simp [ByteArray.data_append]

theorem arrMap {α β : Type} (f : α → β) (a : Array α) : a.map f = (a.toList.map f).toArray := by
  apply Array.ext'; simp

/-- An array with an entry set: through its list. -/
theorem arrSetIfInBounds {α : Type} (a : Array α) (i : ℕ) (v : α) :
    a.setIfInBounds i v = (a.toList.set i v).toArray := by
  apply Array.ext'; simp

theorem arrFoldl {α β : Type} (f : β → α → β) (b : β) (a : Array α) :
    a.foldl f b = a.toList.foldl f b := by simp [Array.foldl_toList]

theorem arrFoldr {α β : Type} (f : α → β → β) (b : β) (a : Array α) :
    a.foldr f b = a.toList.foldr f b := by simp [Array.foldr_toList]

theorem arrFilter {α : Type} (p : α → Bool) (a : Array α) :
    a.filter p = (a.toList.filter p).toArray := by
  apply Array.ext'; simp

theorem arrIsEqv {α : Type} [BEq α] (a b : Array α) (r : α → α → Bool) :
    a.isEqv b r = a.toList.isEqv b.toList r := (Array.isEqv_toList a b).symm

theorem arrBEq {α : Type} [BEq α] (a b : Array α) : (a == b) = (a.toList == b.toList) :=
  (Array.beq_toList a b).symm

theorem arrAny {α : Type} (p : α → Bool) (a : Array α) : a.any p = a.toList.any p := by simp

theorem arrAll {α : Type} (p : α → Bool) (a : Array α) : a.all p = a.toList.all p := by simp

theorem arrZipIdx {α : Type} (a : Array α) (k : ℕ) : a.zipIdx k = (a.toList.zipIdx k).toArray := by
  apply Array.ext'; simp

theorem arrMapIdx {α β : Type} (f : ℕ → α → β) (a : Array α) :
    a.mapIdx f = ((a.toList.zipIdx).map fun p ↦ f p.2 p.1).toArray := by
  apply Array.ext'; simp [List.mapIdx_eq_zipIdx_map]

theorem listMapIdx {α β : Type} (f : ℕ → α → β) (l : List α) :
    l.mapIdx f = (l.zipIdx).map fun p ↦ f p.2 p.1 := List.mapIdx_eq_zipIdx_map

/-- `a ^ n` by squaring. -/
def powSq {M : Type} [Monoid M] (a : M) (n : ℕ) : M :=
  if n = 0 then 1 else
    let r := powSq (a * a) (n / 2)
    if n % 2 = 1 then a * r else r
termination_by n
decreasing_by omega

theorem powSq_eq {M : Type} [Monoid M] : ∀ (n : ℕ) (a : M), powSq a n = a ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a
    rw [powSq]
    by_cases h : n = 0
    · simp [h]
    · simp only [h, ↓reduceIte]
      rw [ih (n / 2) (by omega), ← pow_two, ← pow_mul]
      conv_rhs => rw [← Nat.mod_add_div n 2]
      rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2, pow_succ', pow_add]

theorem pow_eq_powSq {M : Type} [Monoid M] (a : M) (n : ℕ) : a ^ n = powSq a n :=
  (powSq_eq n a).symm

theorem natSucc (n : ℕ) : Nat.succ n = n + 1 := rfl

/-- A limb of `E` at a variable index: from the list of the two. -/
theorem eLimbVar (x : E) (i : Fin 2) : x.limb i = [x.limb 0, x.limb 1].getD i.val 0 := by
  fin_cases i <;> rfl

/-- An `if` of functions, applied: each branch applied. -/
theorem iteApp {α β : Type} (c : Prop) [Decidable c] (f g : α → β) (x : α) :
    (if c then f else g) x = if c then f x else g x := by
  split <;> rfl

theorem diteApp {α β : Type} (c : Prop) [Decidable c] (f : c → α → β) (g : ¬c → α → β) (x : α) :
    (if h : c then f h else g h) x = if h : c then f h x else g h x := by
  split <;> rfl

/-- Equality of a subtype's elements: of their values. -/
theorem decideEqSubtype {α : Type} {p : α → Prop} [DecidableEq α] (a b : Subtype p)
    {inst : Decidable (a = b)} : @decide (a = b) inst = decide (a.val = b.val) := by
  simp only [Subtype.ext_iff]

/-- A statement for every `i : Fin n`, decided by `Array.all` over the indices. -/
theorem decideForallFin {n : ℕ} (p : Fin n → Prop) [DecidablePred p] {inst : Decidable (∀ i, p i)} :
    @decide (∀ i, p i) inst = (Array.ofFn (n := n) id).all fun i ↦ decide (p i) := by
  rw [Bool.eq_iff_iff, Array.all_iff_forall]
  simp only [Array.size_ofFn, Array.getElem_ofFn, id, decide_eq_true_eq]
  exact ⟨fun h i hi _ ↦ h _, fun h i ↦ h i.val i.isLt ⟨Nat.zero_le _, i.isLt⟩⟩

/-- Equality in `Fin n`: of the values. -/
theorem decideEqFin {n : ℕ} (a b : Fin n) {inst : Decidable (a = b)} :
    @decide (a = b) inst = decide (a.val = b.val) :=
  decide_eq_decide.2 Fin.val_inj.symm

/-- A statement for every member of a list, decided by `List.all`. -/
theorem decideBAll {α : Type} (l : List α) (p : α → Prop) [DecidablePred p]
    {inst : Decidable (∀ x ∈ l, p x)} : @decide (∀ x ∈ l, p x) inst = l.all fun x ↦ decide (p x) := by
  rw [Bool.eq_iff_iff]; simp [List.all_eq_true]

/-- Membership in a list, decided by `List.elem`. -/
theorem decideMemList {α : Type} [BEq α] [LawfulBEq α] (a : α) (l : List α)
    {inst : Decidable (a ∈ l)} : @decide (a ∈ l) inst = l.elem a := by
  rw [Bool.eq_iff_iff]; simp

/-- Equality of arrays, decided by their lists. -/
theorem decideEqArray {α : Type} [DecidableEq α] (a b : Array α) {inst : Decidable (a = b)} :
    @decide (a = b) inst = @List.beq α instBEqOfDecidableEq a.toList b.toList := by
  rw [show @List.beq α instBEqOfDecidableEq a.toList b.toList = (a.toList == b.toList) from rfl]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

/-- Equality of byte strings: of their lists. -/
theorem decideEqByteArray (a b : ByteArray) [inst : Decidable (a = b)] :
    @decide (a = b) inst = decide (a.data.toList = b.data.toList) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_iff]
  constructor
  · rintro rfl; rfl
  · intro h; exact ByteArray.ext (Array.ext' h)

end Rewrite

end

end LeanVM.Ram.Lang
