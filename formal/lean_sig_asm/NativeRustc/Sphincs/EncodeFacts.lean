module

public import NativeRustc.Sphincs.Model
public import NativeRustc.Digest

/-!
# The encoding as the machine code computes it

Facts the AArch64 and x86-64 proofs of the encoding share: a digit as the codeword's loops compute
it (`digitByte`, `digits_eq`, `getElem_digits`), the digits' sum bounded (`sum_digits_le`); a
literal insertion sort (`isort`, `perm_isort`) that the kernel runs to recognize the 72 digits'
loads in a sum; the encoder's address as the bytes the code stores (`adrs7_eq`) and its input's
length (`length_encodeInput`).
-/

@[expose] public section

namespace NativeRustc.Sphincs

/-- Digit `t` of the encoding hash `e`, as the codeword's loops store it. -/
def digitByte (e : List UInt8) (t : Nat) : UInt8 :=
  ((e.getD (t / 4) 0) >>> (6 - 2 * (t % 4)).toUInt8) &&& 3

theorem length_digits (e : List UInt8) : (digits e).length = 72 := by simp [digits]

theorem digits_eq (e : List UInt8) : digits e = (List.range 72).map (digitByte e) := rfl

/-- `digits`' element `i`. -/
theorem getElem_digits (e : List UInt8) {i : Nat} (hi : i < 72) :
    (digits e)[i]'(by rw [length_digits]; exact hi) = digitByte e i := by
  simp [digits_eq]

theorem digitByte_le (e : List UInt8) (t : Nat) : (digitByte e t).toNat ≤ 3 := by
  simp only [digitByte, UInt8.toNat_and]
  exact Nat.and_le_right

theorem sum_digits_le (e : List UInt8) : ((digits e).map UInt8.toNat).sum ≤ 216 := by
  rw [digits_eq, List.map_map]
  have : ∀ n, ((List.range n).map (UInt8.toNat ∘ digitByte e)).sum ≤ 3 * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.comp]
      have := digitByte_le e n
      omega
  exact this 72

/-- `encode` from the digits of the encoding hash. -/
theorem encode_eq (seed : List UInt8) (key : OtsKey) (s : List UInt8) (c : UInt32) :
    encode seed key s c =
      let e := encoding seed key s c
      if ((digits e).map UInt8.toNat).sum = 142 then some (digits e) else none := rfl

/-! ## A sort the kernel runs -/

/-- Insertion into a sorted list. -/
def ins (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: ins a l

/-- Insertion sort. -/
def isort : List Nat → List Nat
  | [] => []
  | a :: l => ins a (isort l)

theorem perm_ins (a : Nat) : ∀ l, (ins a l).Perm (a :: l)
  | [] => List.Perm.refl _
  | b :: l => by
    unfold ins
    split
    · exact List.Perm.refl _
    · exact ((perm_ins a l).cons b).trans (List.Perm.swap a b l)

theorem perm_isort : ∀ l, (isort l).Perm l
  | [] => List.Perm.refl _
  | a :: l => (perm_ins a (isort l)).trans ((perm_isort l).cons a)

/-! ## The encoder's address -/

/-- **The encoder's address** (`OtsKey::adrs`, type 7): the layer, the tree, the type, the key
pair, eight zeros. -/
theorem adrs7_eq (key : OtsKey) :
    key.adrs 7 0 0 = key.layer.toUInt8 :: (be64 key.tree ++ (7 :: (be32 key.leaf ++
      List.replicate 8 0))) := by
  simp [OtsKey.adrs, adrs, be32]

theorem length_adrs (layer : Nat) (tree : UInt64) (t : UInt8) (kp w2 w3 : UInt32) :
    (adrs layer tree t kp w2 w3).length = 22 := by
  simp [adrs, be32, be64]

theorem length_encodeInput (seed : List UInt8) (key : OtsKey) (message : List UInt8) (c : UInt32)
    (hs : seed.length = 18) (hm : message.length = 18) :
    (encodeInput seed key message c).length = 62 := by
  simp [encodeInput, OtsKey.adrs, length_adrs, hs, hm, be32]

end NativeRustc.Sphincs
