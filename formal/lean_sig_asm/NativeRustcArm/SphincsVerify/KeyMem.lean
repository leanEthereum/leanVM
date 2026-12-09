module

public import NativeRustcArm.SphincsVerify.Glue
public import NativeRustcArm.SphincsVerify.Sig
public import NativeRustc.Sphincs.Verify
public import NativeRustcArm.Spec.Sphincs

/-!
# A key struct and a counter written by a block

`key_of_writes`: where a block writes the `OtsKey` struct's three fields (8, 8 and 4 bytes at
`22544`, `22552`, `22560`), `keyOfMem` reads the values' low bytes. `counter_load`: a `u32`'s
`le32` bytes are the low 32 bits of the 4-byte load.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym

public section

/-- The little-endian number of the first `n` bytes of a value. -/
theorem leNat_byteOf (x : BitVec 64) (n : Nat) :
    leNat ((List.range n).map (byteOf x)) = x.toNat % 256 ^ n := by
  have : (List.range n).map (byteOf x) = leBytes x.toNat n := by
    unfold leBytes byteOf
    apply List.map_congr_left
    intro i _
    rw [pow_mul]
    rfl
  rw [this, leNat_bytes]

theorem bytesOf_eq {d : DataMem} {a : BitVec 64} {bs : List UInt8} {n : Nat} (h : BytesAt d a bs)
    (hl : bs.length = n) : bytesOf d a n = bs := by
  subst hl
  exact bytesOf_of_bytesAt h

/-- `keyOfMem` of a struct from its three fields' bytes. -/
theorem keyOfMem_of_bytes {d : DataMem} {p : BitVec 64} {x y z : BitVec 64}
    (h0 : BytesAt d p ((List.range 8).map (byteOf x)))
    (h1 : BytesAt d (p + 8) ((List.range 8).map (byteOf y)))
    (h2 : BytesAt d (p + 16) ((List.range 4).map (byteOf z))) :
    keyOfMem d p = ⟨x.toNat % 256, UInt64.ofNat y.toNat, UInt32.ofNat (z.toNat % 2 ^ 32)⟩ := by
  have a0 : bytesOf d p 1 = [byteOf x 0] := by
    have := bytesOf_of_bytesAt (bytesAt_take h0 1)
    simpa [List.range_succ] using this
  have a1 : bytesOf d (p + 8) 8 = (List.range 8).map (byteOf y) :=
    bytesOf_eq h1 (by simp)
  have a2 : bytesOf d (p + 16) 4 = (List.range 4).map (byteOf z) :=
    bytesOf_eq h2 (by simp)
  unfold keyOfMem
  rw [a0, a1, a2, leNat_byteOf, leNat_byteOf]
  have hy := y.isLt
  have e8 : y.toNat % 256 ^ 8 = y.toNat := Nat.mod_eq_of_lt (by omega)
  rw [e8, show (256 : Nat) ^ 4 = 2 ^ 32 from rfl]
  simp only [leNat, List.foldr, byteOf, Nat.mul_zero, Nat.add_zero]
  rw [UInt8.toNat_ofNat']
  simp

theorem leNat_le32 (c : UInt32) : leNat (le32 c) = c.toNat := by
  have h := c.toNat_lt
  simp only [le32, be32, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    leNat, List.foldr, UInt32.toNat_toUInt8,
    UInt32.toNat_shiftRight]
  have e8 : UInt32.toNat 8 % 32 = 8 := rfl
  have e16 : UInt32.toNat 16 % 32 = 16 := rfl
  have e24 : UInt32.toNat 24 % 32 = 24 := rfl
  rw [e8, e16, e24]
  simp only [Nat.shiftRight_eq_div_pow]
  omega

namespace Run

variable (r : Run) [Labels]

/-- **The key struct written by a block**: `keyOfMem` of the three fields' values. -/
theorem key_of_writes {m m' : MachineData} {vars : Nat → BitVec 64} {S : SState}
    (hm : Match (r.env m vars) S m') {v0 v1 v2 : Sym}
    (h0 : ∀ i < 8, findWrite 0 (22544 + i) S.mem = some (v0, i))
    (h1 : ∀ i < 8, findWrite 0 (22552 + i) S.mem = some (v1, i))
    (h2 : ∀ i < 4, findWrite 0 (22560 + i) S.mem = some (v2, i)) :
    keyOfMem m'.dmem (r.off 22544) = ⟨((v0.eval (r.env m vars)).toNat % 256),
      UInt64.ofNat (v1.eval (r.env m vars)).toNat,
      UInt32.ofNat ((v2.eval (r.env m vars)).toNat % 2 ^ 32)⟩ :=
  keyOfMem_of_bytes (r.write_bytes hm (by omega) h0 rfl)
    (by
      have := r.write_bytes hm (o := 22552) (by omega) h1 rfl
      rwa [show r.off 22552 = r.off 22544 + 8 from (Run.off_add r 22544 8).symm] at this)
    (by
      have := r.write_bytes hm (o := 22560) (by omega) h2 rfl
      rwa [show r.off 22560 = r.off 22544 + 16 from (Run.off_add r 22544 16).symm] at this)

omit [Labels] in
/-- **A counter's load**: a `u32` stored little-endian, loaded. -/
theorem counter_load {m : MachineData} {vars : Nat → BitVec 64} {o : Nat} {c : UInt32}
    (h : BytesAt m.dmem (r.off o) (le32 c)) :
    UInt32.ofNat ((r.env m vars).load 0 o 4).toNat = c := by
  have hb := r.bytes_load (vars := vars) (n := 4) h (by simp [le32, be32]) (by omega)
  have := congrArg leNat hb
  rw [leNat_byteOf, leNat_le32] at this
  have e : ((r.env m vars).load 0 o 4).toNat % 4294967296 = c.toNat := by simpa using this
  have e2 : UInt32.ofNat ((r.env m vars).load 0 o 4).toNat =
      UInt32.ofNat (((r.env m vars).load 0 o 4).toNat % 4294967296) :=
    (UInt32.ofNat_mod_size).symm
  rw [e2, e]
  exact UInt32.ofNat_toNat

end Run

end

end NativeRustcArm.SphincsVerifyProof
