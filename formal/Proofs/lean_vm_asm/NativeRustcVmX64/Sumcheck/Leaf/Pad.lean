module

public import NativeRustcVmX64.Sumcheck.Leaf.Call
public import NativeRustcX64.Hasher.Bytes

/-!
# `keccak256_words::<query_openings's closure>` on x86-64: counts and padding

rustc's counts, checked by the kernel for each width up to `MAX_LEAF_WORDS`: the whole blocks
`8 W / 136` (`nb_val`), `17 nb` and `136 nb` (`nb17_val`, `nb136_val`), the padding word `1`
(`raxP_val`, the bytes `8 W` are whole words) and the padded lane's offset `8 W % 136`
(`r14P_val`). `PAD_LAST`'s byte XOR flips lane 16's top bit (`lane16_xorb`). The lanes before the
last permutation are `finalState`'s argument (`last_state`).
-/

namespace NativeRustcVmX64.Sumcheck.Leaf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Keccak256WordsOfQueryOpenings
open NativeRustcVmX64.Transcript NativeRustcVm.Transcript NativeVm.Model LeanVM.Semantics
open NativeRustcVm.Keccak (wordBlocks padLane finalState)

@[expose] public section

/-- `nbP`'s value. -/
def nbF (x : BitVec 64) : BitVec 64 :=
  BinOp.apply .shr .W32 (BinOp.apply .mul .W32 (UnOp.apply (.zext .W16) .W32 x)
    (BitVec.ofNat 64 61681)) (BitVec.ofNat 64 23)

/-- `q136`'s value. -/
def qF (x : BitVec 64) : BitVec 64 :=
  BinOp.apply .shr .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 4042322161)
    (UnOp.apply .trunc .W32 x)) (BitVec.ofNat 64 39)

/-- `tailS`'s value. -/
def tailF (x : BitVec 64) : BitVec 64 :=
  BinOp.apply .sub .W32 x (UnOp.apply .trunc .W32 (BinOp.apply .add .W64
    (BinOp.apply .shl .W32 (qF x) (BitVec.ofNat 64 7))
    (BinOp.apply .mul .W64 (UnOp.apply .trunc .W32 (qF x)) (BitVec.ofNat 64 8))))

/-- `raxP`'s value. -/
def raxF (x : BitVec 64) : BitVec 64 :=
  BinOp.apply .shl .W64 (BitVec.ofNat 64 1)
    (UnOp.apply .trunc .W32 (BinOp.apply .mul .W64 (tailF x) (BitVec.ofNat 64 8)))

/-- `r14P`'s value. -/
def r14F (x : BitVec 64) : BitVec 64 := BinOp.apply .and .W32 (tailF x) (BitVec.ofNat 64 248)

/-- `17 nb`, as `b100` and `b101` computes it. -/
def n17F (x : BitVec 64) : BitVec 64 :=
  BinOp.apply .add .W64 x (BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 4))

/-- `136 nb`, as `b100` and `b101` computes it. -/
def n136F (x : BitVec 64) : BitVec 64 :=
  BinOp.apply .add .W64 (BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 7))
    (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8))

end

public section

theorem nb_val : ∀ W, W < 65 → nbF (BitVec.ofNat 64 (8 * W)) = BitVec.ofNat 64 (8 * W / 136) := by
  decide +kernel

theorem pad_val : ∀ W, W < 65 → raxF (BitVec.ofNat 64 (8 * W)) = BitVec.ofNat 64 1 ∧
    r14F (BitVec.ofNat 64 (8 * W)) = BitVec.ofNat 64 (8 * W % 136) := by
  decide +kernel

theorem n17_val : ∀ n, n < 4 → n17F (BitVec.ofNat 64 n) = BitVec.ofNat 64 (17 * n) := by
  decide +kernel

theorem n136_val : ∀ n, n < 4 → n136F (BitVec.ofNat 64 n) = BitVec.ofNat 64 (136 * n) := by
  decide +kernel

/-! ## The last state -/

/-- **The lanes before the last permutation**: the last block's words and the padding XORed into
the rate, `finalState`'s argument. -/
theorem last_lane (A : KeccakState) (w : Nat → UInt64) (n len : Nat) (hl : len % 8 = 0) {i : Nat}
    (hi : i < 25) :
    (if i = 16 then (if 16 = len % 136 / 8 then pre A w (17 * n) 17 16 ^^^ 1
        else pre A w (17 * n) 17 16) ^^^ 0x8000000000000000
      else if i = len % 136 / 8 then pre A w (17 * n) 17 i ^^^ 1 else pre A w (17 * n) 17 i) =
      Keccak.lane (Native.Keccak.Proof.xorRate A fun k ↦ w (17 * n + k) ^^^ padLane len k) i := by
  have ht : len % 136 / 8 < 17 := by omega
  have h8 : len % 136 % 8 = 0 := by omega
  rw [Native.Keccak.Proof.lane_xorRate _ _ hi]
  simp only [pre, padLane, h8, Nat.mul_zero]
  have h1 : (1 : UInt64) <<< (0 : Nat).toUInt64 = 1 := by decide
  rw [h1]
  by_cases h16 : i = 16
  · subst h16
    by_cases ht' : 16 = len % 136 / 8
    · simp [← ht', UInt64.xor_assoc]
    · simp [ht', UInt64.xor_assoc]
  · by_cases hit : i = len % 136 / 8
    · subst hit
      simp [h16, ht, UInt64.xor_assoc]
    · by_cases h17 : i < 17
      · simp [h16, hit, h17]
      · simp [h16, hit, h17]

/-! ## `PAD_LAST`'s byte -/

theorem byteOf_xorW8 (x y : BitVec 64) :
    byteOf (BinOp.apply .xor .W8 x y) 0 = byteOf x 0 ^^^ byteOf y 0 := by
  apply UInt8.toNat_inj.mp
  simp only [BinOp.apply, ext, low, byteOf, UInt8.toNat_ofNat', UInt8.toNat_xor, Nat.mul_zero,
    Nat.pow_zero, Nat.div_one]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_mod_two_pow, BitVec.toNat_setWidth, BitVec.toNat_xor, Nat.testBit_xor]
  by_cases hj : j < 8
  · simp [hj, show j < 64 by omega]
  · simp [hj]

theorem byteOf_hi {i : Nat} (hi : i < 8) :
    byteOf (0x8000000000000000 : UInt64).toBitVec i = if i = 7 then 128 else 0 := by
  interval_cases i <;> rfl

theorem wordAt_byte {d : Mem 64} {x : BitVec 64} {y : UInt64}
    (h : NativeRustcVm.WordAt d x y) {i : Nat} (hi : i < 8) :
    d.get? (x + BitVec.ofNat 64 i) = some (byteOf y.toBitVec i) := by
  have := h i (by simp [LeanVM.Protocol.KeccakHash.wordBytes]; omega)
  rw [this]
  congr 1
  have e := Hasher.wordBytes_ofBitVec y.toBitVec
  rw [UInt64.ofBitVec_toBitVec] at e
  simp only [e, List.getElem_map, List.getElem_range]

theorem wordAt_of_bytes {d : Mem 64} {x : BitVec 64} {y : UInt64}
    (h : ∀ i < 8, d.get? (x + BitVec.ofNat 64 i) = some (byteOf y.toBitVec i)) :
    NativeRustcVm.WordAt d x y := fun i hi ↦ by
  have hi' : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
  rw [h i hi']
  congr 1
  have e := Hasher.wordBytes_ofBitVec y.toBitVec
  rw [UInt64.ofBitVec_toBitVec] at e
  simp only [e, List.getElem_map, List.getElem_range]

variable [Labels] {env : Env} {S : SState} {d : MachineData} {m0 : MachineData}

/-- **`PAD_LAST`'s XOR into byte 135**: lane 16's top bit flipped. -/
theorem lane16_xorb (hm : Match env S d) (hb : env.regions[0]? = some (fb m0, 344))
    (hmem : S.mem = [⟨0, 0, 8, .retAddr⟩,
      ⟨0, 223, 1, .bin .xor .W8 (.load 0 223 1) (.lit 18446744073709551488)⟩])
    {x : UInt64} (h0 : NativeRustcVm.WordAt env.mem0 (off (fb m0) 216) x) :
    NativeRustcVm.WordAt d.dmem (off (fb m0) 216) (x ^^^ 0x8000000000000000) := by
  refine wordAt_of_bytes fun i hi ↦ ?_
  rw [show off (fb m0) 216 + BitVec.ofNat 64 i = fb m0 + BitVec.ofNat 64 (216 + i) by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add], hm.mem 0 _ 344 hb (216 + i) (by omega)]
  unfold memByte
  have hf : findWrite 0 (216 + i) S.mem = if i = 7 then
      some (.bin .xor .W8 (.load 0 223 1) (.lit 18446744073709551488), 0) else none := by
    rw [hmem]
    interval_cases i <;> rfl
  rw [hf, UInt64.toBitVec_xor, Hasher.byteOf_xor, byteOf_hi hi]
  have h0i := wordAt_byte h0 hi
  by_cases h7 : i = 7
  · subst h7
    simp only [↓reduceIte, Sym.eval, byteOf_xorW8]
    rw [byteOf_load (t := 0) (by omega) (by omega), Env.base_eq hb,
      show 223 + 0 = 216 + 7 from rfl]
    rw [show fb m0 + BitVec.ofNat 64 (216 + 7) = off (fb m0) 216 + BitVec.ofNat 64 7 by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add], h0i]
    rfl
  · simp only [h7, ↓reduceIte]
    rw [show fb m0 + BitVec.ofNat 64 (216 + i) = off (fb m0) 216 + BitVec.ofNat 64 i by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add], h0i, UInt8.xor_zero]

end

end NativeRustcVmX64.Sumcheck.Leaf
