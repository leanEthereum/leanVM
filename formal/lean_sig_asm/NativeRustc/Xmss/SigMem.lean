module

public import NativeRustc.Xmss.Verify

/-!
# The parsed signature in rustc's layout

`LeanXmssSignature` as rustc lays it out in memory (`sigMem`, 1556 bytes): the 64 chain values
(16 bytes each), the 32 path nodes, the randomizer, the leaf index (`u32`, little-endian). For the
signature parsed from raw signature bytes `sb`: chain value `i` at `16 i` (`sigMem_chain`), path
node `j` at `1024 + 16 j` (`sigMem_node`), the randomizer at `1536` (`sigMem_randomizer`), the
leaf index at `1552` (`sigMem_leafIndex`). The x86-64 proof's frame holds it at `2812`.
-/

namespace NativeRustc.Xmss

open LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-- **`LeanXmssSignature` in rustc's layout**: the chain values, the path, the randomizer, the
leaf index. -/
def sigMem (s : Signature) : List UInt8 :=
  s.chainValues.flatten ++ (s.path.flatten ++ (s.randomizer ++ u32Bytes s.leafIndex))

end

public section

/-! ## Lists of equal chunks -/

theorem length_flatten_uniform {α : Type} {n : Nat} :
    ∀ (L : List (List α)), (∀ x ∈ L, x.length = n) → L.flatten.length = n * L.length
  | [], _ => by simp
  | x :: L, h => by
    rw [List.flatten_cons, List.length_append, h x List.mem_cons_self,
      length_flatten_uniform L fun y hy ↦ h y (List.mem_cons_of_mem _ hy), List.length_cons]
    rw [Nat.mul_succ]
    omega

theorem drop_take_append_left {α : Type} (x y : List α) {k m : Nat} (h : k + m ≤ x.length) :
    ((x ++ y).drop k).take m = (x.drop k).take m := by
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

/-- **Bytes `k .. k + m` of chunk `i`** of a flattened list of `n`-byte chunks. -/
theorem drop_take_flatten {α : Type} {n : Nat} :
    ∀ (L : List (List α)), (∀ x ∈ L, x.length = n) → ∀ {i k m : Nat} (hi : i < L.length),
      k + m ≤ n → (L.flatten.drop (n * i + k)).take m = (L[i].drop k).take m
  | [], _, _, _, _, hi, _ => absurd hi (by simp)
  | x :: L, h, 0, k, m, _, hkm => by
    rw [List.flatten_cons, Nat.mul_zero, Nat.zero_add,
      drop_take_append_left _ _ (by rw [h x List.mem_cons_self]; omega)]
    rfl
  | x :: L, h, i + 1, k, m, hi, hkm => by
    rw [List.flatten_cons, show n * (i + 1) + k = x.length + (n * i + k) by
      rw [h x List.mem_cons_self, Nat.mul_succ]; omega, List.drop_length_add_append,
      drop_take_flatten L (fun y hy ↦ h y (List.mem_cons_of_mem _ hy)) (by simpa using hi) hkm]
    rfl

theorem getD_eq_getElem' {α : Type} (L : List α) (d : α) {i : Nat} (hi : i < L.length) :
    L.getD i d = L[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem length_slice {b : List UInt8} {off len : Nat} (h : off + len ≤ b.length) :
    (slice b off len).length = len := by
  simp only [slice, List.length_take, List.length_drop]
  omega

/-! ## The parsed signature -/

namespace SigMemBytes

variable (sb : List UInt8) (hsb : sb.length = 1556)
include hsb

/-- Chunk `i` of `count` 16-byte slices from `off`. -/
private theorem length_chunk {off count : Nat} (h : off + 16 * count ≤ 1556) :
    ∀ x ∈ (List.range count).map fun i ↦ slice sb (off + 16 * i) 16, x.length = 16 := by
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  rw [List.mem_range] at hi
  exact length_slice (by omega)

theorem length_chainValues_mem : ∀ x ∈ (Signature.fromBytes sb).chainValues, x.length = 16 :=
  length_chunk sb hsb (off := 20) (count := 64) (by omega)

theorem length_path_mem : ∀ x ∈ (Signature.fromBytes sb).path, x.length = 16 :=
  length_chunk sb hsb (off := 1044) (count := 32) (by omega)

theorem length_chainValues_flatten : (Signature.fromBytes sb).chainValues.flatten.length = 1024 := by
  rw [length_flatten_uniform _ (length_chainValues_mem sb hsb)]
  simp [Signature.fromBytes]

theorem length_path_flatten : (Signature.fromBytes sb).path.flatten.length = 512 := by
  rw [length_flatten_uniform _ (length_path_mem sb hsb)]
  simp [Signature.fromBytes]

theorem length_randomizer : (Signature.fromBytes sb).randomizer.length = 16 :=
  length_slice (by omega)

theorem length_sigMem : (sigMem (Signature.fromBytes sb)).length = 1556 := by
  rw [sigMem, List.length_append, List.length_append, List.length_append,
    length_chainValues_flatten sb hsb, length_path_flatten sb hsb, length_randomizer sb hsb,
    length_u32Bytes]

/-- **Chain value `i`** at `16 i`. -/
theorem sigMem_chain {i : Nat} (hi : i < 64) :
    ((sigMem (Signature.fromBytes sb)).drop (16 * i)).take 16 =
      (Signature.fromBytes sb).chainValues.getD i [] := by
  have hl : i < (Signature.fromBytes sb).chainValues.length := by
    simp [Signature.fromBytes, hi]
  rw [sigMem, drop_take_append_left _ _ (by rw [length_chainValues_flatten sb hsb]; omega),
    show 16 * i = 16 * i + 0 from rfl,
    drop_take_flatten _ (length_chainValues_mem sb hsb) hl (by omega),
    List.drop_zero, getD_eq_getElem' _ _ hl]
  exact List.take_of_length_le (by
    rw [length_chainValues_mem sb hsb _ (List.getElem_mem _)])

/-- **Path node `j`** at `1024 + 16 j`. -/
theorem sigMem_node {j : Nat} (hj : j < 32) :
    ((sigMem (Signature.fromBytes sb)).drop (1024 + 16 * j)).take 16 =
      (Signature.fromBytes sb).path.getD j [] := by
  have hl : j < (Signature.fromBytes sb).path.length := by
    simp [Signature.fromBytes, hj]
  rw [sigMem, show 1024 + 16 * j = (Signature.fromBytes sb).chainValues.flatten.length + (16 * j + 0) by
      rw [length_chainValues_flatten sb hsb]; omega,
    List.drop_length_add_append,
    drop_take_append_left _ _ (by rw [length_path_flatten sb hsb]; omega),
    drop_take_flatten _ (length_path_mem sb hsb) hl (by omega),
    List.drop_zero, getD_eq_getElem' _ _ hl]
  exact List.take_of_length_le (by
    rw [length_path_mem sb hsb _ (List.getElem_mem _)])

/-- **The randomizer** at `1536`. -/
theorem sigMem_randomizer :
    ((sigMem (Signature.fromBytes sb)).drop 1536).take 16 = (Signature.fromBytes sb).randomizer := by
  rw [sigMem, show 1536 = (Signature.fromBytes sb).chainValues.flatten.length +
      ((Signature.fromBytes sb).path.flatten.length + 0) by
    rw [length_chainValues_flatten sb hsb, length_path_flatten sb hsb],
    List.drop_length_add_append, List.drop_length_add_append, List.drop_zero,
    List.take_append_of_le_length (by rw [length_randomizer sb hsb]),
    List.take_of_length_le (by rw [length_randomizer sb hsb])]

/-- **The leaf index** at `1552`. -/
theorem sigMem_leafIndex :
    (sigMem (Signature.fromBytes sb)).drop 1552 = u32Bytes (Signature.fromBytes sb).leafIndex := by
  rw [sigMem, show 1552 = (Signature.fromBytes sb).chainValues.flatten.length +
      ((Signature.fromBytes sb).path.flatten.length + ((Signature.fromBytes sb).randomizer.length + 0)) by
    rw [length_chainValues_flatten sb hsb, length_path_flatten sb hsb, length_randomizer sb hsb],
    List.drop_length_add_append, List.drop_length_add_append, List.drop_length_add_append,
    List.drop_zero]

end SigMemBytes

end

end NativeRustc.Xmss
