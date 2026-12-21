module

public import NativeRustcArm.SphincsVerify.KeyMem
public import NativeRustcArm.SphincsVerify.KeyLayers
public import NativeRustcArm.SphincsVerify.Ubfm
public import NativeRustcArm.SphincsVerify.Rev

/-!
# The key struct a layer's block writes is the layer's key

`key0_eq`, `key1_eq`, `key2_eq`: the three fields the layers' blocks store at `15256`, evaluated in
the state before the block (the index words at `16`, `24` and the low four bytes at `12`, `36`), are
`r.key l`.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym LeanVM.Protocol.KeccakHash Native.Keccak

public section

theorem otsKey_ext_of {a b : OtsKey} (h1 : a.layer = b.layer) (h2 : a.tree = b.tree)
    (h3 : a.leaf = b.leaf) : a = b := by
  cases a; cases b; simp_all

/-- A word's low four bytes are its first four bytes in memory. -/
theorem wordBytes_take4 (x : UInt64) :
    (wordBytes x).take 4 = (List.range 4).map (byteOf x.toBitVec) := by
  rw [← bytes_word, ← List.map_take]
  rfl

namespace Run

variable (r : Run) [Kraken.Labels]

omit [Kraken.Labels] in
/-- **A word's low four bytes, loaded**: the word modulo `2 ^ 32`. -/
theorem load_low4 {m : MachineData} {vars : Nat → BitVec 64} {o : Nat} {x : UInt64}
    (h : BytesAt m.dmem (r.off o) ((wordBytes x).take 4)) :
    ((r.env m vars).load 0 o 4).toNat % 2 ^ 32 = x.toNat % 2 ^ 32 := by
  have hb := r.bytes_load (vars := vars) (n := 4) h (by simp [NativeRustc.length_wordBytes])
    (by omega)
  have := congrArg leNat hb
  rw [leNat_byteOf, wordBytes_take4, leNat_byteOf] at this
  simpa using this

theorem key0_eq {m : MachineData} {vars : Nat → BitVec 64} (h24 : r.WordAt m 24 r.tree0)
    (h36 : BytesAt m.dmem (r.off 36) ((wordBytes r.leaf0).take 4)) :
    (⟨((Sym.lit 0).eval (r.env m vars)).toNat % 256,
      UInt64.ofNat ((Sym.load 0 24 8).eval (r.env m vars)).toNat,
      UInt32.ofNat (((Sym.load 0 36 4).eval (r.env m vars)).toNat % 2 ^ 32)⟩ : OtsKey) =
      r.key 0 := by
  have e24 : (r.env m vars).load 0 24 8 = r.tree0.toBitVec := r.load_word h24
  have e36 := r.load_low4 (vars := vars) h36
  have k := r.key0_toNat
  have hl := r.leaf0_toNat_lt
  have ht := r.tree0_toNat_lt
  simp only [Sym.eval, e24]
  apply otsKey_ext_of
  · rfl
  · apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_ofNat', UInt64.toNat_toBitVec]
    omega
  · apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat', e36]
    omega

theorem key1_eq {m : MachineData} {vars : Nat → BitVec 64} (h16 : r.WordAt m 16 r.idx) :
    (⟨((Sym.lit 1).eval (r.env m vars)).toNat % 256,
      UInt64.ofNat ((Sym.un (.ubfm 10 63) .W64 (.load 0 16 8)).eval (r.env m vars)).toNat,
      UInt32.ofNat (((Sym.un (.ubfm 5 9) .W32 (.load 0 16 8)).eval (r.env m vars)).toNat % 2 ^ 32)⟩ :
      OtsKey) = r.key 1 := by
  have e := r.load_word (vars := vars) h16
  sym_simp
  rw [e]
  have k := r.key1_toNat
  have hi := r.idx_toNat_eq
  have ht := r.tree0_toNat_lt
  have hl := r.leaf0_toNat_lt
  have u1 := ubfm64 r.idx.toBitVec 10 63 (by omega) (by omega)
  have u2 := ubfm32 (BitVec.setWidth 32 r.idx.toBitVec) 5 9 (by omega) (by omega)
  apply otsKey_ext_of
  · rfl
  · apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_ofNat', u1, UInt64.toNat_toBitVec]
    omega
  · apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_ofNat', BitVec.toNat_setWidth, u2, UInt64.toNat_toBitVec]
    omega

theorem key2_eq {m : MachineData} {vars : Nat → BitVec 64}
    (h12 : BytesAt m.dmem (r.off 12) ((wordBytes r.tree0).take 4)) :
    (⟨((Sym.lit 2).eval (r.env m vars)).toNat % 256,
      UInt64.ofNat ((Sym.lit 0).eval (r.env m vars)).toNat,
      UInt32.ofNat (((Sym.un (.ubfm 5 31) .W32 (.load 0 12 4)).eval (r.env m vars)).toNat % 2 ^ 32)⟩ :
      OtsKey) = r.key 2 := by
  have e := r.load_low4 (vars := vars) h12
  sym_simp
  have k := r.key2_toNat
  have ht := r.tree0_toNat_lt
  have u2 := ubfm32 (BitVec.setWidth 32 ((r.env m vars).load 0 12 4)) 5 31 (by omega) (by omega)
  apply otsKey_ext_of
  · rfl
  · apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_ofNat', BitVec.toNat_ofNat]
    omega
  · apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_ofNat', BitVec.toNat_setWidth, u2]
    omega

end Run
end
end NativeRustcArm.SphincsVerifyProof
