module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.After

/-!
# `stack_offsets`' fold: the model's side and the machine's arithmetic

The fold's state after `j` steps (`foldAt`): one step further (`foldAt_succ`), its running total at
most the powers of two's sum (`foldAt_snd_le`), and after all `n` the model's (`stackOffsetsRs_eq`).
A step stores one word of the offsets (`UsizesAt.set`); the machine's `1 << size` (`shl_size`) of
the size's low byte (`load_byte`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Statement.Commit ProverAsm.Statement.Whir ProverAsm.Model.Layout

@[expose] public section

/-- The fold's running total: the start's plus the steps' powers of two. -/
theorem fold_snd (sizes : List Nat) : ∀ (l : List Nat) (acc : List Nat × Nat),
    (l.foldl (offsetsStep sizes) acc).2 = acc.2 + (l.map fun i => 2 ^ sizes.getD i 0).sum
  | [], acc => by simp
  | i :: l, acc => by
    rw [List.foldl_cons, fold_snd sizes l, List.map_cons, List.sum_cons]
    dsimp only [offsetsStep]
    omega

/-- The fold keeps the offsets' count. -/
theorem fold_fst_length (sizes : List Nat) : ∀ (l : List Nat) (acc : List Nat × Nat),
    (l.foldl (offsetsStep sizes) acc).1.length = acc.1.length
  | [], _ => rfl
  | i :: l, acc => by
    rw [List.foldl_cons, fold_fst_length sizes l]
    exact List.length_set

/-- The fold's offsets: `n` of them. -/
theorem foldAt_length (sizes : List Nat) (j : Nat) : (foldAt sizes j).1.length = sizes.length := by
  rw [foldAt, fold_fst_length]; exact List.length_replicate

/-- **One step further.** -/
theorem foldAt_succ (sizes : List Nat) {j : Nat} (hj : j < sizes.length) :
    foldAt sizes (j + 1) = offsetsStep sizes (foldAt sizes j)
      ((offsetsOrder sizes)[j]'(by rw [order_length]; exact hj)) := by
  unfold foldAt
  rw [List.take_succ_eq_append_getElem (by rw [order_length]; exact hj), List.foldl_append]
  rfl

/-- An index of the model's order is a block's. -/
theorem order_lt (sizes : List Nat) {x : Nat} (h : x ∈ offsetsOrder sizes) : x < sizes.length := by
  have := (List.mergeSort_perm (List.range sizes.length) _).mem_iff.mp h
  simpa using this

/-- The blocks' powers of two, by index. -/
theorem range_pow (sizes : List Nat) :
    (List.range sizes.length).map (fun i => 2 ^ sizes.getD i 0) = sizes.map (2 ^ ·) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h2)]
  rfl

/-- **The running total** is at most the powers of two's sum. -/
theorem foldAt_snd_le (sizes : List Nat) (j : Nat) :
    (foldAt sizes j).2 ≤ (sizes.map (2 ^ ·)).sum := by
  rw [foldAt, fold_snd, Nat.zero_add, ← range_pow]
  calc ((List.take j (offsetsOrder sizes)).map fun i => 2 ^ sizes.getD i 0).sum
      ≤ ((offsetsOrder sizes).map fun i => 2 ^ sizes.getD i 0).sum :=
        ((List.take_sublist j _).map _).sum_le_sum fun _ _ => Nat.zero_le _
    _ = _ := ((List.mergeSort_perm _ _).map _).sum_eq

/-- **The model**: the fold's offsets after all `n` steps, and its total's `log2_ceil`. -/
theorem stackOffsetsRs_eq (sizes : List Nat) :
    stackOffsetsRs sizes =
      ((foldAt sizes sizes.length).1, LeanVM.log2Ceil (foldAt sizes sizes.length).2) := by
  rw [foldAt, List.take_of_length_le (by rw [order_length])]
  rfl

/-- **A word stored** among `usize`s, the others kept. -/
theorem UsizesAt.set {d d' : DataMem} {b : BitVec 64} {l : List Nat} {i v : Nat}
    (h : UsizesAt d b l) (hw : UsizeAt d' (b + BitVec.ofNat 64 (8 * i)) v)
    (he : ∀ t < 8 * l.length, (t < 8 * i ∨ 8 * i + 8 ≤ t) →
      d'.get? (b + BitVec.ofNat 64 t) = d.get? (b + BitVec.ofNat 64 t)) :
    UsizesAt d' b (l.set i v) := by
  refine ⟨by simpa using h.1, fun i' hi' => ?_⟩
  rw [List.length_set] at hi'
  by_cases hii : i' = i
  · subst hii
    rw [List.getElem_set_self]
    exact hw
  · rw [List.getElem_set_ne (fun h => hii h.symm)]
    refine Coarsen.UsizeAt.of_eq (h.2 i' hi') fun t ht => ?_
    rw [off, addr_add]
    exact he _ (by omega) (by omega)

/-- **`1 << size`** of a size below `64`, its low byte zero-extended. -/
theorem shl_size {s : Nat} (hs : s < 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 s)) =
      BitVec.ofNat 64 (2 ^ s) := by
  have hc : shiftCount .W64 (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 s)) = s := by
    simp only [shiftCount, shiftMask, UnOp.apply, low, ext]
    simp [Width.bits, Nat.mod_eq_of_lt (show s < 256 by omega)]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp only [BinOp.apply, hc, low, ext]
  apply BitVec.eq_of_toNat_eq
  simp [Width.bits, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

/-- **A byte load** of a `usize` below `256`: the `usize`. -/
theorem load_byte {env : Env} {r off : Nat} {b : BitVec 64} {n v : Nat}
    (hb : env.regions[r]? = some (b, n)) (h : UsizeAt env.mem0 (b + BitVec.ofNat 64 off) v)
    (hv : v < 256) : env.load r off 1 = BitVec.ofNat 64 v := by
  have hbase : env.base r = b := Env.base_eq hb
  have hbs : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 off)
      ((List.range 1).map fun i => byteOf (BitVec.ofNat 64 v) (0 + i)) := by
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [hbase]
    simpa using Coarsen.bytes_of_usizeAt h 0 (by decide)
  rw [Env.load_of_bytesAt (by simp) hbs, ofBytes_byteOf]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  have : v < 2 ^ 64 := by omega
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mul_one]
  omega

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets
