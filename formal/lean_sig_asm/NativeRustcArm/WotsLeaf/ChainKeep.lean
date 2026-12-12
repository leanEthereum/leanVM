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
  rcases h with h | h | h | h | h | h
  · exact chg_sub g (o := 96) (n := 8) (by omega) h
  · exact chg_sub g (o := 128) (n := 4) (by omega) h
  · exact chg_sub g (o := 184) (n := 344) (by omega) h
  · exact chg_sub g (o := 832) (n := 648) (by omega) h
  · exact chg_sub g (o := 1512) (n := 416) (by omega) h
  · exact chg_below g (k := 592) (by omega) h

/-- **Bytes of the frame outside `Roam`** keep their values. -/
theorem keepR {m0 : MachineData} (g : Geo m0) {d d' : DataMem} {c : Nat} {bs : List UInt8}
    (hcl : c + bs.length ≤ 2032)
    (hd : c + bs.length ≤ 96 ∨ (104 ≤ c ∧ c + bs.length ≤ 128) ∨ (132 ≤ c ∧ c + bs.length ≤ 184) ∨
      1928 ≤ c)
    (hs : SameOutside d d' (Roam m0)) (h : BytesAt d (frA m0 + BitVec.ofNat 64 c) bs) :
    BytesAt d' (frA m0 + BitVec.ofNat 64 c) bs := by
  have hf := frA_toNat g
  have hs0 := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  intro i hi
  have hi' : c + i < 2032 := by omega
  have e1 : frA m0 + BitVec.ofNat 64 c + BitVec.ofNat 64 i = frA m0 + BitVec.ofNat 64 (c + i) :=
    addr_add_add _ _ _
  rw [e1, hs]
  · rw [← e1]; exact h i hi
  · have hq : (frA m0 + BitVec.ofNat 64 (c + i)).toNat = (frA m0).toNat + (c + i) :=
      toNat_add_ofNat' (by omega)
    rintro (hr | hr | hr | hr | hr | hr)
    · rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega), hq] at hr
      omega
    · rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega), hq] at hr
      omega
    · rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega), hq] at hr
      omega
    · rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega), hq] at hr
      omega
    · rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega), hq] at hr
      omega
    · have h1 : (frA m0 - BitVec.ofNat 64 592).toNat = m0.regs.SP.toNat - 2032 - 592 := by
        rw [toNat_sub_ofNat'' (by omega), hf]
      rw [inRange_iff (by omega), h1, hq] at hr
      omega

variable [Labels]

/-- A block's writes in the ranges the chains' code writes are among `Roam`. -/
theorem written_roam {m0 m : MachineData} (hpre : WotsLeafPre m0) {regions : List (BitVec 64 × Nat)}
    (h0 : regions[0]? = some (frA m0, 2032)) {S : SState}
    (hS : ∀ w ∈ S.mem, w.r = 0 ∧ ((96 ≤ w.off ∧ w.off + w.n ≤ 104) ∨
      (128 ≤ w.off ∧ w.off + w.n ≤ 132) ∨ (184 ≤ w.off ∧ w.off + w.n ≤ 528) ∨
      (832 ≤ w.off ∧ w.off + w.n ≤ 1480) ∨ (1512 ≤ w.off ∧ w.off + w.n ≤ 1928)))
    {a : BitVec 64} (h : Written (Env.ofMachine m regions) S a) : Roam m0 a := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := h
  obtain ⟨hr, ho⟩ := hS w hw
  rw [hr] at hb
  simp only [Env.ofMachine_regions] at hb
  have := Option.some.inj (hb.symm.trans h0)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
  rcases ho with ho | ho | ho | ho | ho
  · left
    rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
    omega
  · right; left
    rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
    omega
  · right; right; left
    rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
    omega
  · right; right; right; left
    rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
    omega
  · right; right; right; right; left
    rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
    omega

omit [Labels] in
/-- **Bytes kept** outside three ranges of the frame. -/
theorem keep_three {d d' : DataMem} {F : BitVec 64} {o1 n1 o2 n2 o3 n3 c : Nat} {bs : List UInt8}
    (hF : F.toNat + 2032 ≤ 2 ^ 64) (hon1 : o1 + n1 ≤ 2032) (hon2 : o2 + n2 ≤ 2032)
    (hon3 : o3 + n3 ≤ 2032) (hcl : c + bs.length ≤ 2032)
    (hd1 : c + bs.length ≤ o1 ∨ o1 + n1 ≤ c) (hd2 : c + bs.length ≤ o2 ∨ o2 + n2 ≤ c)
    (hd3 : c + bs.length ≤ o3 ∨ o3 + n3 ≤ c)
    (hs : SameOutside d d' (fun p ↦ InRange (F + BitVec.ofNat 64 o1) n1 p ∨
      InRange (F + BitVec.ofNat 64 o2) n2 p ∨ InRange (F + BitVec.ofNat 64 o3) n3 p))
    (h : BytesAt d (F + BitVec.ofNat 64 c) bs) : BytesAt d' (F + BitVec.ofNat 64 c) bs := by
  intro i hi
  have hi' : c + i < 2032 := by omega
  have e : F + BitVec.ofNat 64 c + BitVec.ofNat 64 i = F + BitVec.ofNat 64 (c + i) :=
    addr_add_add _ _ _
  rw [e, hs]
  · rw [← e]; exact h i hi
  · rintro (hr | hr | hr)
    · rcases Nat.eq_zero_or_pos n1 with hn | hn
      · subst hn; exact absurd hr (by simp [InRange])
      · rw [inRange_add_iff (by omega) (by omega) hn] at hr
        omega
    · rcases Nat.eq_zero_or_pos n2 with hn | hn
      · subst hn; exact absurd hr (by simp [InRange])
      · rw [inRange_add_iff (by omega) (by omega) hn] at hr
        omega
    · rcases Nat.eq_zero_or_pos n3 with hn | hn
      · subst hn; exact absurd hr (by simp [InRange])
      · rw [inRange_add_iff (by omega) (by omega) hn] at hr
        omega

/-- **`CB` after a block or call** that changes `Roam` only, keeps SP, `keptRegs` and the mapped
bytes. -/
theorem CB.roam' {m0 m m' : MachineData} (hpre : WotsLeafPre m0) (h : CB m0 m)
    (hs : SameOutside m.dmem m'.dmem (Roam m0)) (hr : ∀ r ∈ keptRegs, m'.regs.getXReg r = m.regs.getXReg r)
    (hsp : m'.regs.SP = m.regs.SP) (hkp : Kept m.dmem m'.dmem) : CB m0 m' := by
  have g := geo_of hpre
  have hk : ∀ c (bs : List UInt8),
      BytesAt m.dmem (frA m0 + BitVec.ofNat 64 c) bs → c + bs.length ≤ 2032 →
      (c + bs.length ≤ 96 ∨ (104 ≤ c ∧ c + bs.length ≤ 128) ∨ (132 ≤ c ∧ c + bs.length ≤ 184) ∨
        1928 ≤ c) →
      BytesAt m'.dmem (frA m0 + BitVec.ofNat 64 c) bs := fun c bs hb h1 h2 ↦ keepR g h1 h2 hs hb
  have hr' : ∀ r ∈ keptRegs, (m'.regs.getXReg r).toBitVec = (m.regs.getXReg r).toBitVec :=
    fun r hr' ↦ by rw [hr r hr']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsp]; exact h.sp
  · rw [hr' .X21 (by simp [keptRegs])]; exact h.x21
  · rw [hr' .X22 (by simp [keptRegs])]; exact h.x22
  · rw [hr' .X26 (by simp [keptRegs])]; exact h.x26
  · rw [hr' .X27 (by simp [keptRegs])]; exact h.x27
  · rw [hr' .X28 (by simp [keptRegs])]; exact h.x28
  · rw [hr' .X29 (by simp [keptRegs])]; exact h.x29
  · exact hk _ _ h.c80 (by simp [wordB]) (by simp [wordB])
  · exact hk _ _ h.c88 (by simp [wordB]) (by simp [wordB])
  · exact hk _ _ h.c136 (by simp [wordB]) (by simp [wordB])
  · intro q hq
    have h1 := slot_ge q hq
    exact hk _ _ (h.slots q hq) (by simp [wordB]; omega) (by simp [wordB]; omega)
  · exact hk _ _ h.c20 (by simp [layerW]) (by simp [layerW])
  · exact hk _ _ h.c8 (by simp [Sphincs.be64]) (by simp [Sphincs.be64])
  · exact hk _ _ h.c16 (by simp [Sphincs.be32]) (by simp [Sphincs.be32])
  · exact hk _ _ h.c124 (by simp [layerW]) (by simp [layerW])
  · exact hk _ _ h.c112 (by simp [Sphincs.be64]) (by simp [Sphincs.be64])
  · exact hk _ _ h.c108 (by simp [Sphincs.be32]) (by simp [Sphincs.be32])
  · have hD : (digOf m0).length = 36 := by simp [digOf, Sphincs.digits]
    exact hk _ _ h.digits (by omega) (by omega)
  · exact same_chg h.same hs fun p hp ↦ roam_chg g hp
  · exact fun q hq ↦ hkp q (h.kept q hq)

/-- **`CB` after a block or call** that changes `Roam` only and saves the callee-saved registers. -/
theorem CB.roam {m0 m m' : MachineData} (hpre : WotsLeafPre m0) (h : CB m0 m)
    (hs : SameOutside m.dmem m'.dmem (Roam m0)) (hsv : Saved m m') : CB m0 m' :=
  h.roam' hpre hs (fun r hr ↦ hsv.1 r (by simp [keptRegs] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl))
    hsv.2.1 hsv.2.2

end

end NativeRustcArm.WotsLeaf
