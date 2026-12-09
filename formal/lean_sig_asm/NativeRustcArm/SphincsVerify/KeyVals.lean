module

public import NativeRustcArm.SphincsVerify.Core
public import NativeRustcArm.SphincsVerify.Ubfm

/-!
# The key struct a layer's block writes is the layer's key

`key0_eq`, `key1_eq`, `key2_eq`: the three fields the blocks store, evaluated in the state before
the block (the words `r.w0`, `r.w8`, `r.tree0`, `r.leaf0` in the frame), are `r.key l`.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym

public section

theorem otsKey_eta (k : OtsKey) : k = ⟨k.layer, k.tree, k.leaf⟩ := rfl

namespace Run

variable (r : Run)

theorem key0_mk : r.key 0 = ⟨0, r.tree0, r.leaf0.toUInt32⟩ := by
  rw [otsKey_eta (r.key 0), r.key0_tree, r.key0_leaf]
  rfl

theorem key1_mk : r.key 1 = ⟨1, r.w8 >>> 16, ((r.w8 >>> 8) &&& 255).toUInt32⟩ := by
  rw [otsKey_eta (r.key 1), r.key1_tree, r.key1_leaf]
  rfl

theorem key2_mk : r.key 2 = ⟨2, 0, ((r.w0 >>> 16) &&& 1023).toUInt32⟩ := by
  rw [otsKey_eta (r.key 2), r.key2_tree, r.key2_leaf]
  rfl

variable [Labels]

theorem key0_eq {m : MachineData} {vars : Nat → BitVec 64} (h16 : r.WordAt m 16 r.tree0)
    (h24 : r.WordAt m 24 r.leaf0) :
    (⟨((Sym.lit 0).eval (r.env m vars)).toNat % 256,
      UInt64.ofNat ((Sym.load 0 16 8).eval (r.env m vars)).toNat,
      UInt32.ofNat (((Sym.load 0 24 8).eval (r.env m vars)).toNat % 2 ^ 32)⟩ : OtsKey) = r.key 0 := by
  rw [r.key0_mk]
  have e16 : (r.env m vars).load 0 16 8 = r.tree0.toBitVec := r.load_word h16
  have e24 : (r.env m vars).load 0 24 8 = r.leaf0.toBitVec := r.load_word h24
  simp only [Sym.eval, e16, e24]
  have hl : UInt32.ofNat (r.leaf0.toBitVec.toNat % 2 ^ 32) = r.leaf0.toUInt32 := by
    rw [show (2 : Nat) ^ 32 = 4294967296 from rfl, UInt32.ofNat_mod_size]
    rfl
  rw [hl]
  simp

theorem key1_eq {m : MachineData} {vars : Nat → BitVec 64} (h8 : r.WordAt m 8 r.w8) :
    (⟨((Sym.lit 1).eval (r.env m vars)).toNat % 256,
      UInt64.ofNat ((Sym.un (.ubfm 16 63) .W64 (.load 0 8 8)).eval (r.env m vars)).toNat,
      UInt32.ofNat (((Sym.un (.ubfm 8 15) .W32 (.load 0 8 8)).eval (r.env m vars)).toNat % 2 ^ 32)⟩ :
      OtsKey) = r.key 1 := by
  rw [r.key1_mk]
  have e8 : (r.env m vars).load 0 8 8 = r.w8.toBitVec := r.load_word h8
  sym_simp
  rw [e8]
  have hw := r.w8.toNat_lt
  have u1 := ubfm64 r.w8.toBitVec 16 63 (by omega) (by omega)
  have u2 := ubfm32 (BitVec.setWidth 32 r.w8.toBitVec) 8 15 (by omega) (by omega)
  simp only [BitVec.toNat_setWidth, UInt64.toNat_toBitVec] at u1 u2 ⊢
  rw [u1, u2]
  simp only [OtsKey.mk.injEq]
  refine ⟨by simp, ?_, ?_⟩
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat', UInt64.toNat_shiftRight]
    simp only [Nat.shiftRight_eq_div_pow]
    show _ = r.w8.toNat / 2 ^ (UInt64.toNat 16 % 64)
    rw [show UInt64.toNat 16 % 64 = 16 from rfl]
    omega
  · apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat', UInt64.toNat_toUInt32, UInt64.toNat_and, UInt64.toNat_shiftRight]
    rw [show (255 : UInt64).toNat = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    simp only [Nat.shiftRight_eq_div_pow]
    rw [show UInt64.toNat 8 % 64 = 8 from rfl]
    omega

theorem key2_eq {m : MachineData} {vars : Nat → BitVec 64} (h0 : r.WordAt m 0 r.w0) :
    (⟨((Sym.lit 2).eval (r.env m vars)).toNat % 256,
      UInt64.ofNat ((Sym.lit 0).eval (r.env m vars)).toNat,
      UInt32.ofNat (((Sym.un (.ubfm 16 25) .W32 (.load 0 0 8)).eval (r.env m vars)).toNat % 2 ^ 32)⟩ :
      OtsKey) = r.key 2 := by
  rw [r.key2_mk]
  have e0 : (r.env m vars).load 0 0 8 = r.w0.toBitVec := r.load_word h0
  sym_simp
  rw [e0]
  have hw := r.w0.toNat_lt
  have u2 := ubfm32 (BitVec.setWidth 32 r.w0.toBitVec) 16 25 (by omega) (by omega)
  simp only [BitVec.toNat_setWidth, UInt64.toNat_toBitVec] at u2 ⊢
  rw [u2]
  simp only [OtsKey.mk.injEq]
  refine ⟨by simp, by simp, ?_⟩
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_ofNat', UInt64.toNat_toUInt32, UInt64.toNat_and, UInt64.toNat_shiftRight]
  rw [show (1023 : UInt64).toNat = 2 ^ 10 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.shiftRight_eq_div_pow]
  rw [show UInt64.toNat 16 % 64 = 16 from rfl]
  omega

end Run

end

end NativeRustcArm.SphincsVerifyProof
