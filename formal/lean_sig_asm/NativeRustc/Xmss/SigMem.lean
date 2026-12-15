module

public import NativeRustc.Xmss.Verify

/-!
# The parsed signature in rustc's layout

`LeanXmssSignature` as rustc lays it out in memory on x86-64 and AArch64 alike (`sigMem`, 2264
bytes): the 32 path nodes (20 bytes each), the 80 chain values, the leaf index (`u32`,
little-endian), the randomizer. For the signature parsed from raw signature bytes `sb` and the leaf index `e`: path node
`j` at `20 j` (`sigMem_node`), chain value `i` at `640 + 20 i` (`sigMem_chain`), the leaf index at
`2240` (`sigMem_leafIndex`), the randomizer at `2244` (`sigMem_randomizer`). Each architecture's
frame holds it whole.
-/

namespace NativeRustc.Xmss

open LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-- **`LeanXmssSignature` in rustc's layout**: the path, the chain values, the leaf index, the
randomizer. -/
def sigMem (s : Signature) : List UInt8 :=
  s.path.flatten ++ (s.chainValues.flatten ++ (u32Bytes s.leafIndex ++ s.randomizer))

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

variable (e : UInt32) (sb : List UInt8) (hsb : sb.length = 2260)
include hsb

/-- Chunk `i` of `count` 20-byte slices from `off`. -/
private theorem length_chunk {off count : Nat} (h : off + 20 * count ≤ 2260) :
    ∀ x ∈ (List.range count).map fun i ↦ slice sb (off + 20 * i) 20, x.length = 20 := by
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  rw [List.mem_range] at hi
  exact length_slice (by omega)

theorem length_chainValues_mem : ∀ x ∈ (Signature.fromBytes e sb).chainValues, x.length = 20 :=
  length_chunk sb hsb (off := 20) (count := 80) (by omega)

theorem length_path_mem : ∀ x ∈ (Signature.fromBytes e sb).path, x.length = 20 :=
  length_chunk sb hsb (off := 1620) (count := 32) (by omega)

theorem length_chainValues_flatten : (Signature.fromBytes e sb).chainValues.flatten.length = 1600 := by
  rw [length_flatten_uniform _ (length_chainValues_mem e sb hsb)]
  simp [Signature.fromBytes]

theorem length_path_flatten : (Signature.fromBytes e sb).path.flatten.length = 640 := by
  rw [length_flatten_uniform _ (length_path_mem e sb hsb)]
  simp [Signature.fromBytes]

theorem length_randomizer : (Signature.fromBytes e sb).randomizer.length = 20 :=
  length_slice (by omega)

theorem length_sigMem : (sigMem (Signature.fromBytes e sb)).length = 2264 := by
  rw [sigMem, List.length_append, List.length_append, List.length_append,
    length_path_flatten e sb hsb, length_chainValues_flatten e sb hsb, length_u32Bytes,
    length_randomizer e sb hsb]

/-- **Path node `j`** at `20 j`. -/
theorem sigMem_node {j : Nat} (hj : j < 32) :
    ((sigMem (Signature.fromBytes e sb)).drop (20 * j)).take 20 =
      (Signature.fromBytes e sb).path.getD j [] := by
  have hl : j < (Signature.fromBytes e sb).path.length := by
    simp [Signature.fromBytes, hj]
  rw [sigMem, drop_take_append_left _ _ (by rw [length_path_flatten e sb hsb]; omega),
    show 20 * j = 20 * j + 0 from rfl,
    drop_take_flatten _ (length_path_mem e sb hsb) hl (by omega),
    List.drop_zero, getD_eq_getElem' _ _ hl]
  exact List.take_of_length_le (by
    rw [length_path_mem e sb hsb _ (List.getElem_mem _)])

/-- **Chain value `i`** at `640 + 20 i`. -/
theorem sigMem_chain {i : Nat} (hi : i < 80) :
    ((sigMem (Signature.fromBytes e sb)).drop (640 + 20 * i)).take 20 =
      (Signature.fromBytes e sb).chainValues.getD i [] := by
  have hl : i < (Signature.fromBytes e sb).chainValues.length := by
    simp [Signature.fromBytes, hi]
  rw [sigMem, show 640 + 20 * i = (Signature.fromBytes e sb).path.flatten.length + (20 * i + 0) by
      rw [length_path_flatten e sb hsb]; omega,
    List.drop_length_add_append,
    drop_take_append_left _ _ (by rw [length_chainValues_flatten e sb hsb]; omega),
    drop_take_flatten _ (length_chainValues_mem e sb hsb) hl (by omega),
    List.drop_zero, getD_eq_getElem' _ _ hl]
  exact List.take_of_length_le (by
    rw [length_chainValues_mem e sb hsb _ (List.getElem_mem _)])

/-- **The leaf index** at `2240`. -/
theorem sigMem_leafIndex :
    ((sigMem (Signature.fromBytes e sb)).drop 2240).take 4 =
      u32Bytes (Signature.fromBytes e sb).leafIndex := by
  rw [sigMem, show 2240 = (Signature.fromBytes e sb).path.flatten.length +
      ((Signature.fromBytes e sb).chainValues.flatten.length + 0) by
    rw [length_chainValues_flatten e sb hsb, length_path_flatten e sb hsb],
    List.drop_length_add_append, List.drop_length_add_append, List.drop_zero,
    List.take_append_of_le_length (by rw [length_u32Bytes]),
    List.take_of_length_le (by rw [length_u32Bytes])]

/-- **The randomizer** at `2244`. -/
theorem sigMem_randomizer :
    (sigMem (Signature.fromBytes e sb)).drop 2244 = (Signature.fromBytes e sb).randomizer := by
  rw [sigMem, show 2244 = (Signature.fromBytes e sb).path.flatten.length +
      ((Signature.fromBytes e sb).chainValues.flatten.length +
        ((u32Bytes (Signature.fromBytes e sb).leafIndex).length + 0)) by
    rw [length_chainValues_flatten e sb hsb, length_path_flatten e sb hsb, length_u32Bytes],
    List.drop_length_add_append, List.drop_length_add_append, List.drop_length_add_append,
    List.drop_zero]

end SigMemBytes

end

end NativeRustc.Xmss
