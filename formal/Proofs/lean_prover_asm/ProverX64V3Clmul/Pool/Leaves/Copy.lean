module

public import ProverX64V3Clmul.Pool.Leaves.Mem

/-!
# `build_leaves`' job: a block's copy into a level, byte by byte

A block's step copies its stage's parts into the side's levels (`writeAt` in the model, a stream
copy in the machine). `slotByte_writeAt`: the bytes of a slot buffer with `src` copied in at slot
`pos` are `src`'s bytes from `base + 24 pos` inside the copy, the buffer's elsewhere.
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Model.Bus.Leaves

public section

theorem getD_writeAt {dst src : Array (Option E)} {pos k : Nat} (hk : k < dst.size) :
    (writeAt dst pos src).toList.getD k none =
      if pos ≤ k ∧ k < pos + src.size then src.toList.getD (k - pos) none else dst.toList.getD k none := by
  simp only [List.getD_eq_getElem?_getD, Array.getElem?_toList, getElem?_writeAt,
    Array.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
  split
  · rename_i h
    rw [getElem!_pos src (k - pos) (by omega), Array.getElem?_eq_getElem (by omega), Option.getD_some]
  · rfl

/-- The offset of `p` from `base + c`, `c` at most the offset of `p` from `base`. -/
theorem toNat_sub_add {p base : BitVec 64} {c : Nat} (hc : c ≤ (p - base).toNat) :
    (p - (base + BitVec.ofNat 64 c)).toNat = (p - base).toNat - c := by
  have hlt := (p - base).isLt
  rw [show p - (base + BitVec.ofNat 64 c) = (p - base) - BitVec.ofNat 64 c by bv_omega,
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **A slot buffer with `src` copied in at slot `pos`**, byte by byte: `src`'s bytes from
`base + 24 pos` inside the copy, the buffer's elsewhere. -/
theorem slotByte_writeAt (base : BitVec 64) {dst src : Array (Option E)} {pos : Nat}
    (hsz : pos + src.size ≤ dst.size) (hfit : 24 * dst.size ≤ 2 ^ 64) (p : BitVec 64) :
    slotByte base (writeAt dst pos src) p =
      if (p - (base + BitVec.ofNat 64 (24 * pos))).toNat < 24 * src.size then
        slotByte (base + BitVec.ofNat 64 (24 * pos)) src p
      else slotByte base dst p := by
  have hlt := (p - base).isLt
  have hws : (writeAt dst pos src).size = dst.size := size_writeAt _ _ _
  by_cases hin : 24 * pos ≤ (p - base).toNat ∧ (p - base).toNat < 24 * (pos + src.size)
  · have ho := toNat_sub_add (p := p) (base := base) (c := 24 * pos) hin.1
    have hr : (p - (base + BitVec.ofNat 64 (24 * pos))).toNat < 24 * src.size := by rw [ho]; omega
    rw [ite_t hr]
    unfold slotByte
    rw [hws, ite_t (by omega), ho, ite_t (by omega),
      getD_writeAt (by omega), ite_t ⟨by omega, by omega⟩]
    rw [show ((p - base).toNat - 24 * pos) / 24 = (p - base).toNat / 24 - pos by omega,
      show ((p - base).toNat - 24 * pos) % 24 = (p - base).toNat % 24 by omega]
  · have hr : ¬ (p - (base + BitVec.ofNat 64 (24 * pos))).toNat < 24 * src.size := by
      by_cases hlo : 24 * pos ≤ (p - base).toNat
      · rw [toNat_sub_add hlo]; omega
      · have e : (p - (base + BitVec.ofNat 64 (24 * pos))).toNat = 2 ^ 64 + (p - base).toNat - 24 * pos := by
          rw [show p - (base + BitVec.ofNat 64 (24 * pos)) = (p - base) - BitVec.ofNat 64 (24 * pos) by bv_omega,
            BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 24 * pos) (by omega)]
          omega
        rw [e]; omega
    rw [ite_f hr]
    unfold slotByte
    rw [hws]
    split
    · rename_i h
      rw [getD_writeAt (by omega), ite_f (by omega)]
    · rfl

end

end ProverX64V3Clmul.Pool.Leaves
