module

public import NativeRustcArm.WotsLeaf.Leaf5

/-!
# The leaf's copy to the output (`b43`): the stage

From the digest at `F + 3096` and the digits at `F + 432`, `b43` leaves the tag, the digits and the
first 18 bytes of the digest at the output and jumps to the epilogue (`stage43`).
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

public section

variable [Labels]

/-- A block's writes in the output and the frame's bytes `1800 .. 1890`. -/
theorem writtenO {m0 m : MachineData} (hpre : WotsLeafPre m0) {S : SState}
    (hS : ∀ w ∈ S.mem, (w.r = 1 ∧ w.off + w.n ≤ 91) ∨ (w.r = 0 ∧ 1800 ≤ w.off ∧ w.off + w.n ≤ 1890))
    {a : BitVec 64} (h : Written (Env.ofMachine m (regsO m0)) S a) :
    InRange (outA m0) 91 a ∨ InRange (frA m0 + BitVec.ofNat 64 1800) 90 a := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := h
  rcases hS w hw with ⟨hr, hn⟩ | ⟨hr, ho1, ho2⟩
  · rw [hr] at hb
    have hb' : (regsO m0)[1]? = some (outA m0, 91) := rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans hb'))
    left
    have ho' : (outA m0).toNat + 91 ≤ 2 ^ 64 := g.o
    rw [inRange_iff ho']
    omega
  · rw [hr] at hb
    have hb' : (regsO m0)[0]? = some (frA m0, 3648) := rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans hb'))
    right
    rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
    omega

theorem keep_fo {m0 : MachineData} (hpre : WotsLeafPre m0) {d d' : DataMem} {c : Nat} {bs : List UInt8}
    (hc : c + bs.length ≤ 3648) (hd : c + bs.length ≤ 1800 ∨ 1890 ≤ c)
    (hs : SameOutside d d' (fun p ↦ InRange (outA m0) 91 p ∨ InRange (frA m0 + BitVec.ofNat 64 1800) 90 p))
    (h : BytesAt d (frA m0 + BitVec.ofNat 64 c) bs) : BytesAt d' (frA m0 + BitVec.ofNat 64 c) bs := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs0 := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hos := g.os
  have ho : (outA m0).toNat + 91 ≤ 2 ^ 64 := g.o
  have hq : (outA m0).toNat = m0.regs.X0.toBitVec.toNat := rfl
  intro i hi
  have e2 : frA m0 + BitVec.ofNat 64 c + BitVec.ofNat 64 i = frA m0 + BitVec.ofNat 64 (c + i) :=
    addr_add_add _ _ _
  rw [e2, hs]
  · rw [← e2]; exact h i hi
  · have hfi := toNat_add_ofNat' (a := frA m0) (i := c + i) (by omega)
    rintro (hr | hr)
    · rw [inRange_iff ho, hfi] at hr
      omega
    · rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega), hfi] at hr
      omega

end

end NativeRustcArm.WotsLeaf
