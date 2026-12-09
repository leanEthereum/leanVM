module

public import NativeRustcArm.WotsLeaf.ChainDef
public import NativeRustcArm.WotsLeaf.Frame

/-!
# The chains' invariants survive what the code writes

`keepR`: a range of the frame outside `Roam` keeps its bytes. `CB.roam`: `CB` after a block or a call
that changes `Roam` only and saves the callee-saved registers.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

public section

theorem roam_chg {m0 : MachineData} (g : Geo m0) {p : BitVec 64} (h : Roam m0 p) : ChgW m0 p := by
  rcases h with h | h | h
  · exact chg_sub g (o := 424) (n := 4) (by omega) h
  · exact chg_sub g (o := 504) (n := 3048) (by omega) h
  · exact chg_below g (k := 592) (by omega) h

/-- **Bytes of the frame outside `Roam`** keep their values. -/
theorem keepR {m0 : MachineData} (g : Geo m0) {d d' : DataMem} {c : Nat} {bs : List UInt8}
    (hcl : c + bs.length ≤ 3648)
    (hd : c + bs.length ≤ 424 ∨ (428 ≤ c ∧ c + bs.length ≤ 504) ∨ 3552 ≤ c)
    (hs : SameOutside d d' (Roam m0)) (h : BytesAt d (frA m0 + BitVec.ofNat 64 c) bs) :
    BytesAt d' (frA m0 + BitVec.ofNat 64 c) bs := by
  have hf := frA_toNat g
  have hs0 := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  intro i hi
  have hi' : c + i < 3648 := by omega
  have e1 : frA m0 + BitVec.ofNat 64 c + BitVec.ofNat 64 i = frA m0 + BitVec.ofNat 64 (c + i) :=
    addr_add_add _ _ _
  rw [e1, hs]
  · rw [← e1]; exact h i hi
  · have hq : (frA m0 + BitVec.ofNat 64 (c + i)).toNat = (frA m0).toNat + (c + i) :=
      toNat_add_ofNat' (by omega)
    rintro (hr | hr | hr)
    · rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega), hq] at hr
      omega
    · rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega), hq] at hr
      omega
    · have h1 : (frA m0 - BitVec.ofNat 64 592).toNat = m0.regs.SP.toNat - 3648 - 592 := by
        rw [toNat_sub_ofNat'' (by omega), hf]
      rw [inRange_iff (by omega), h1, hq] at hr
      omega

variable [Labels]

/-- **`CB` after a block or call** that changes `Roam` only, keeps SP, `keptRegs` and the mapped
bytes. -/
theorem CB.roam' {m0 m m' : MachineData} (hpre : WotsLeafPre m0) (h : CB m0 m)
    (hs : SameOutside m.dmem m'.dmem (Roam m0)) (hr : ∀ r ∈ keptRegs, m'.regs.getXReg r = m.regs.getXReg r)
    (hsp : m'.regs.SP = m.regs.SP) (hkp : Kept m.dmem m'.dmem) : CB m0 m' := by
  have g := geo_of hpre
  have hk : ∀ c (bs : List UInt8),
      BytesAt m.dmem (frA m0 + BitVec.ofNat 64 c) bs → c + bs.length ≤ 3648 →
      (c + bs.length ≤ 424 ∨ (428 ≤ c ∧ c + bs.length ≤ 504) ∨ 3552 ≤ c) →
      BytesAt m'.dmem (frA m0 + BitVec.ofNat 64 c) bs := fun c bs hb h1 h2 ↦ keepR g h1 h2 hs hb
  have hr' : ∀ r ∈ keptRegs, (m'.regs.getXReg r).toBitVec = (m.regs.getXReg r).toBitVec :=
    fun r hr' ↦ by rw [hr r hr']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsp]; exact h.sp
  · rw [hr' .X20 (by simp [keptRegs])]; exact h.x20
  · rw [hr' .X26 (by simp [keptRegs])]; exact h.x26
  · rw [hr' .X27 (by simp [keptRegs])]; exact h.x27
  · rw [hr' .X29 (by simp [keptRegs])]; exact h.x29
  · rw [hr' .X22 (by simp [keptRegs])]; exact h.x22
  · exact hk _ _ h.c384 (by simp [wordB]) (by simp [wordB])
  · exact hk _ _ h.c392 (by simp [wordB]) (by simp [wordB])
  · intro q hq
    have h1 := slot_ge q hq
    exact hk _ _ (h.slots q hq) (by simp [wordB]; omega) (by simp [wordB]; omega)
  · exact hk _ _ h.c28 (by simp [layerW]) (by simp [layerW])
  · exact hk _ _ h.c16 (by simp [Sphincs.be64]) (by simp [Sphincs.be64])
  · exact hk _ _ h.c12 (by simp [Sphincs.be32]) (by simp [Sphincs.be32])
  · exact hk _ _ h.c416 (by simp [layerW]) (by simp [layerW])
  · exact hk _ _ h.c408 (by simp [Sphincs.be64]) (by simp [Sphincs.be64])
  · exact hk _ _ h.c400 (by simp [Sphincs.be32]) (by simp [Sphincs.be32])
  · have hD : (digOf m0).length = 72 := by simp [digOf, Sphincs.digits]
    exact hk _ _ h.digits (by omega) (by omega)
  · exact same_chg h.same hs fun p hp ↦ roam_chg g hp
  · exact fun q hq ↦ hkp q (h.kept q hq)

/-- **`CB` after a block or call** that changes `Roam` only and saves the callee-saved registers. -/
theorem CB.roam {m0 m m' : MachineData} (hpre : WotsLeafPre m0) (h : CB m0 m)
    (hs : SameOutside m.dmem m'.dmem (Roam m0)) (hsv : Saved m m') : CB m0 m' :=
  h.roam' hpre hs (fun r hr ↦ hsv.1 r (by simp [keptRegs] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl))
    hsv.2.1 hsv.2.2

end

end NativeRustcArm.WotsLeaf
