module

public import NativeRustcVmArm.Transcript.Glue
public import NativeRustcVm.MemLemmas

/-!
# A little-endian word read byte by byte (AArch64)

rustc reads a `u64` from the proof's bytes (`u64::from_le_bytes` of an unaligned slice) with eight
`ldrb`s, combining them with shifts and `orr`s, the high half in 32 bits (`le8`, the value the
symbolic executor gives). When the eight bytes are a word `w`'s, the combination is `w`
(`le8_eval`).
-/

namespace NativeRustcVmArm.Transcript

open NativeRustcArm NativeRustcArm.Sym

@[expose] public section

/-- The word that eight `ldrb`s from offset `o` of region `r` combine to, as `next_scalar` and
`back_digest` compute it. -/
def le8 (r o : Nat) : Sym :=
  .bin .orr .W64
    (.bin .orr .W64
      (.bin .orr .W64 (.un (.ubfm 48 47) .W64 (.load r (o + 2) 1))
        (.un (.shift .LSL 24) .W64 (.load r (o + 3) 1)))
      (.bin .orr .W64 (.load r o 1) (.un (.shift .LSL 8) .W64 (.load r (o + 1) 1))))
    (.un (.shift .LSL 32) .W64
      (.bin .orr .W32
        (.bin .orr .W32 (.un (.ubfm 16 15) .W32 (.load r (o + 6) 1))
          (.un (.shift .LSL 24) .W32 (.load r (o + 7) 1)))
        (.bin .orr .W32 (.load r (o + 4) 1) (.un (.shift .LSL 8) .W32 (.load r (o + 5) 1)))))

end

public section

/-- Byte `i` of a word, zero-extended. -/
theorem byte_eq (w : UInt64) {i : Nat} (hi : i < 8) :
    BitVec.ofInt 64 (Int.ofBytes [(NativeRustcVm.wordBytes w)[i]'(by
      simp [NativeRustcVm.wordBytes, LeanVM.Protocol.KeccakHash.wordBytes]; omega)]) =
      (w.toBitVec >>> (8 * i)) &&& 255#64 := by
  apply BitVec.eq_of_toNat_eq
  simp [Int.ofBytes, NativeRustcVm.wordBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  rw [show 8 * i % 64 = 8 * i by omega, Nat.and_two_pow_sub_one_eq_mod _ 8,
    show ((w.toNat : Int) >>> (8 * i)) = ((w.toNat >>> (8 * i) : Nat) : Int) from rfl]
  omega

/-- The combination of a word's bytes is the word. -/
theorem le8_bv (w : BitVec 64) :
    let x := fun i : Nat => (w >>> (8 * i)) &&& 255#64
    BinOp.apply .orr .W64
      (BinOp.apply .orr .W64
        (BinOp.apply .orr .W64 (UnOp.apply (.ubfm 48 47) .W64 (x 2))
          (UnOp.apply (.shift .LSL 24) .W64 (x 3)))
        (BinOp.apply .orr .W64 (x 0) (UnOp.apply (.shift .LSL 8) .W64 (x 1))))
      (UnOp.apply (.shift .LSL 32) .W64
        (BinOp.apply .orr .W32
          (BinOp.apply .orr .W32 (UnOp.apply (.ubfm 16 15) .W32 (x 6))
            (UnOp.apply (.shift .LSL 24) .W32 (x 7)))
          (BinOp.apply .orr .W32 (x 4) (UnOp.apply (.shift .LSL 8) .W32 (x 5))))) = w := by
  intro x
  have h255 : ∀ k, Nat.testBit 255 k = decide (k < 8) := fun k ↦ by
    simpa using Nat.testBit_two_pow_sub_one 8 k
  simp only [x, BinOp.apply, UnOp.apply, low, ext, shiftW, evalUBFM, RegWidth.bits, BitVec.take]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_ofNat, h255]
  interval_cases j <;> simp (config := { decide := true })

variable [Labels] {env : Env}

omit [Labels] in
/-- A byte of a word, loaded. -/
theorem load1_of_wordAt {r o : Nat} {w : UInt64}
    (h : NativeRustcVm.WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) w) {i : Nat} (hi : i < 8) :
    env.load r (o + i) 1 = (w.toBitVec >>> (8 * i)) &&& 255#64 := by
  have hl : i < (NativeRustcVm.wordBytes w).length := by
    simp [NativeRustcVm.wordBytes, LeanVM.Protocol.KeccakHash.wordBytes]; omega
  rw [Env.load_of_bytesAt (bs := [(NativeRustcVm.wordBytes w)[i]]) (n := 1) rfl ?_, byte_eq w hi]
  intro j hj
  simp only [List.length_singleton, Nat.lt_one_iff] at hj
  subst hj
  have := h i hl
  rw [BitVec.add_zero, ← NativeRustcVm.addr_add_add]
  exact this

/-- **Eight bytes of a word, combined**: the word. -/
theorem le8_eval {r o : Nat} {w : UInt64}
    (h : NativeRustcVm.WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) w) :
    (le8 r o).eval env = w.toBitVec := by
  have e : ∀ i, i < 8 → env.load r (o + i) 1 = (w.toBitVec >>> (8 * i)) &&& 255#64 :=
    fun i hi ↦ load1_of_wordAt h hi
  have e0 : env.load r o 1 = (w.toBitVec >>> (8 * 0)) &&& 255#64 := e 0 (by native_decide)
  simp only [le8, Sym.eval, e0, e 1 (by native_decide), e 2 (by native_decide), e 3 (by native_decide),
    e 4 (by native_decide), e 5 (by native_decide), e 6 (by native_decide), e 7 (by native_decide)]
  exact le8_bv w.toBitVec

/-- **Eight bytes of a word in a machine state's region, combined**: the word. -/
theorem le8_ofMachine {m : MachineData} {rs : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64}
    {r n o : Nat} {b : BitVec 64} (hb : rs[r]? = some (b, n)) {w : UInt64}
    (h : NativeRustcVm.WordAt m.dmem (NativeRustcVm.Transcript.off b o) w) :
    (le8 r o).eval (Env.ofMachine m rs vs) = w.toBitVec :=
  le8_eval (by rw [Env.base_ofMachine m rs vs hb]; exact h)

end

end NativeRustcVmArm.Transcript
