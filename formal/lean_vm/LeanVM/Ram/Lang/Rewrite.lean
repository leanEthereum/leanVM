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

/-- `Nat.log2` by halving. -/
def log2Rec (n : ℕ) : ℕ := if 2 ≤ n then log2Rec (n / 2) + 1 else 0
termination_by n
decreasing_by omega

theorem natLog2 (n : ℕ) : Nat.log2 n = log2Rec n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.log2_def, log2Rec]
    split
    · rw [ih (n / 2) (by omega)]
    · rfl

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

theorem arrMap {α β : Type} (f : α → β) (a : Array α) : a.map f = (a.toList.map f).toArray := by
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

end Rewrite

end

end LeanVM.Ram.Lang
