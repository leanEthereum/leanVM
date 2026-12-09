module

public import NativeRustcX64.SphincsVerify.Layers.Idx
public import NativeRustcX64.SphincsVerify.Epilogue

/-!
# Values the layers' blocks compute

The numbers of the 32-bit operations the blocks use (`shr16_toNat`, `and1023_toNat`,
`zext8_toNat`, `trunc32_toNat`), the low bytes of a value as a `u32`'s (`low4_of_toNat`), a word
loaded from its bytes (`load_word_eq`) and a literal stored (`holdsLit`, `bytesAt_lit`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.SphincsVerifyProof.Parse
  LeanVM.Protocol.KeccakHash

public section

theorem shr16_toNat (x : BitVec 64) :
    (BinOp.apply .shr .W32 x (BitVec.ofNat 64 16)).toNat = x.toNat % 2 ^ 32 / 2 ^ 16 := by
  simp [BinOp.apply, ext, low, shiftCount, shiftMask, Width.bits, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  omega

theorem and1023_toNat (x : BitVec 64) :
    (BinOp.apply .and .W32 x (BitVec.ofNat 64 1023)).toNat = x.toNat % 2 ^ 32 % 1024 := by
  simp [BinOp.apply, ext, low, Width.bits, BitVec.toNat_and]
  have := Nat.and_two_pow_sub_one_eq_mod (x.toNat % 4294967296 % 18446744073709551616) 10
  norm_num at this
  rw [this]

theorem zext8_toNat (x : BitVec 64) :
    (UnOp.apply (.zext .W8) .W32 x).toNat = x.toNat % 256 := by
  simp [UnOp.apply, ext, low, Width.bits]
  omega

theorem trunc32_toNat (x : BitVec 64) :
    (UnOp.apply .trunc .W32 x).toNat = x.toNat % 2 ^ 32 := by
  simp [UnOp.apply, ext, low, Width.bits]
  omega

/-- The low four bytes of a value are the little-endian bytes of the `u32` of its low 32 bits. -/
theorem low4_of_toNat (x : BitVec 64) (y : UInt32) (h : y.toNat = x.toNat % 2 ^ 32) :
    Low4 x (leWord32 y) := by
  refine ⟨length_leWord32 y, fun t ht ↦ ?_⟩
  rw [leWord32_eq_u32Bytes, u32Bytes]
  apply UInt8.toNat_inj.mp
  interval_cases t <;>
    simp [leBytes, Sym.byteOf, UInt8.toNat_ofNat', h] <;> omega

/-- A word loaded from its bytes. -/
theorem load_word_eq [Labels] (env : Env) {r o : Nat} {w : UInt64}
    (h : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 o) (wordBytes w)) :
    env.load r o 8 = w.toBitVec := by
  rw [Sym.Env.load_of_bytesAt (length_wordBytes w) h]
  exact ofInt_ofBytes_wordBytes w

/-- The 8 bytes at `o` of region `r` are the literal `c`, stored whole. -/
@[expose] def holdsLit (ws : List Write) (r o c : Nat) : Bool :=
  (List.range 8).all fun i ↦ findWrite r (o + i) ws == some (.lit c, i)

section
variable [Labels] {env : Env} {S : SState} {m : MachineData}

/-- **A literal stored whole**: its bytes. -/
theorem bytesAt_lit (hm : Match env S m) {r o : Nat} {B : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (B, sz)) (hle : o + 8 ≤ sz) {c : Nat}
    (hc : holdsLit S.mem r o c = true) :
    BytesAt m.dmem (B + BitVec.ofNat 64 o) (wordBytes (UInt64.ofNat c)) := by
  intro i hi
  have hi8 : i < 8 := by rwa [length_wordBytes] at hi
  have hc := List.all_eq_true.mp hc i (List.mem_range.mpr hi8)
  rw [beq_iff_eq] at hc
  rw [addr_add, hm.mem r B sz hb (o + i) (by omega)]
  unfold memByte
  rw [hc]
  simp only [Option.some.injEq, Sym.eval]
  exact (getElem_wordBytes (BitVec.ofNat 64 c) hi).symm

end

/-- The 8 bytes at `o` of region `r` are the value `v`, stored whole. -/
@[expose] def holdsVal (ws : List Write) (r o : Nat) (v : Sym) : Bool :=
  (List.range 8).all fun i ↦ findWrite r (o + i) ws == some (v, i)

section
variable [Labels] {env : Env} {S : SState} {m : MachineData}

/-- **A value stored whole**: its bytes. -/
theorem bytesAt_val (hm : Match env S m) {r o : Nat} {B : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (B, sz)) (hle : o + 8 ≤ sz) {v : Sym}
    (hc : holdsVal S.mem r o v = true) :
    BytesAt m.dmem (B + BitVec.ofNat 64 o) (wordBytes (UInt64.ofBitVec (v.eval env))) := by
  intro i hi
  have hi8 : i < 8 := by rwa [length_wordBytes] at hi
  have hc := List.all_eq_true.mp hc i (List.mem_range.mpr hi8)
  rw [beq_iff_eq] at hc
  rw [addr_add, hm.mem r B sz hb (o + i) (by omega)]
  unfold memByte
  rw [hc]
  simp only [Option.some.injEq]
  exact (getElem_wordBytes (v.eval env) hi).symm

end

end

end NativeRustcX64.SphincsVerifyProof.Layers
