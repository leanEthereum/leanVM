module

public import NativeRustcArm.SphincsVerify.KeyMem
public import NativeRustcArm.SphincsVerify.KeyLayers
public import NativeRustcArm.SphincsVerify.Ubfm

/-!
# The key struct a layer's block writes is the layer's key

`key0_eq`, `key1_eq`, `key2_eq`: the three fields the layers' blocks store at `13520`, evaluated in
the state before the block (the index words at `192` and `208`, `200`), are `r.key l`.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym

public section

theorem toNat_mod_and_31 (x : Nat) : x % 4294967296 &&& 31 = x % 32 := by
  have h := Nat.and_two_pow_sub_one_eq_mod (x % 4294967296) 5
  norm_num at h
  rw [h]

theorem otsKey_ext_of {a b : OtsKey} (h1 : a.layer = b.layer) (h2 : a.tree = b.tree)
    (h3 : a.leaf = b.leaf) : a = b := by
  cases a; cases b; simp_all

namespace Run

variable (r : Run) [Labels]

theorem key0_eq {m : MachineData} {vars : Nat → BitVec 64} (h208 : r.WordAt m 208 r.tree0)
    (h200 : r.WordAt m 200 r.leaf0) :
    (⟨((Sym.lit 0).eval (r.env m vars)).toNat % 256,
      UInt64.ofNat ((Sym.load 0 208 8).eval (r.env m vars)).toNat,
      UInt32.ofNat (((Sym.load 0 200 8).eval (r.env m vars)).toNat % 2 ^ 32)⟩ : OtsKey) =
      r.key 0 := by
  have e208 : (r.env m vars).load 0 208 8 = r.tree0.toBitVec := r.load_word h208
  have e200 : (r.env m vars).load 0 200 8 = r.leaf0.toBitVec := r.load_word h200
  have k := r.key0_toNat
  have hl := r.leaf0_toNat_lt
  have ht := r.tree0_toNat_lt
  simp only [Sym.eval, e208, e200]
  apply otsKey_ext_of
  · rfl
  · apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_ofNat', UInt64.toNat_toBitVec]
    omega
  · apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_ofNat', UInt64.toNat_toBitVec]
    omega

theorem key1_eq {m : MachineData} {vars : Nat → BitVec 64} (h208 : r.WordAt m 208 r.tree0) :
    (⟨((Sym.lit 1).eval (r.env m vars)).toNat % 256,
      UInt64.ofNat ((Sym.un (.ubfm 5 63) .W64 (.load 0 208 8)).eval (r.env m vars)).toNat,
      UInt32.ofNat (((Sym.bin .and .W32 (.load 0 208 8) (.lit 31)).eval (r.env m vars)).toNat % 2 ^ 32)⟩ :
      OtsKey) = r.key 1 := by
  have e := r.load_word (vars := vars) h208
  sym_simp
  rw [e]
  have k := r.key1_toNat
  have ht := r.tree0_toNat_lt
  have u1 := ubfm64 r.tree0.toBitVec 5 63 (by omega) (by omega)
  apply otsKey_ext_of
  · rfl
  · apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_ofNat', u1, UInt64.toNat_toBitVec]
    omega
  · apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_ofNat', BitVec.toNat_setWidth, BitVec.toNat_and, Nat.reducePow,
      UInt64.toNat_toBitVec, BitVec.toNat_ofNat, Nat.reduceMod, toNat_mod_and_31]
    omega

theorem key2_eq {m : MachineData} {vars : Nat → BitVec 64} (h192 : r.WordAt m 192 r.treeHi) :
    (⟨((Sym.lit 2).eval (r.env m vars)).toNat % 256,
      UInt64.ofNat ((Sym.lit 0).eval (r.env m vars)).toNat,
      UInt32.ofNat (((Sym.un (.ubfm 10 31) .W32 (.load 0 192 8)).eval (r.env m vars)).toNat % 2 ^ 32)⟩ :
      OtsKey) = r.key 2 := by
  have e := r.load_word (vars := vars) h192
  sym_simp
  rw [e]
  have k := r.key2_toNat
  have ht := r.tree0_toNat_lt
  have hw : r.treeHi.toNat = r.tree0.toNat * 32 := by
    rw [treeHi, UInt64.toNat_shiftLeft]
    simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have u2 := ubfm32 (BitVec.setWidth 32 r.treeHi.toBitVec) 10 31 (by omega) (by omega)
  apply otsKey_ext_of
  · rfl
  · apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_ofNat', BitVec.toNat_ofNat]
    omega
  · apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_ofNat', BitVec.toNat_setWidth, u2, UInt64.toNat_toBitVec, hw]
    omega

end Run
end
end NativeRustcArm.SphincsVerifyProof
