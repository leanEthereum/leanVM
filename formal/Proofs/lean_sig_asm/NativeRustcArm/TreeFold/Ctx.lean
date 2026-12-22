module

public import NativeRustcArm.TreeFold.Geo
public import NativeRustcArm.TreeFold.Bytes
public import NativeRustcArm.Spec.Sphincs
public meta import NativeRustcArm.TreeFold.Exec

/-!
# `tree_fold`: what the loop keeps

`Ctx m0 m x21 x23`: `m` is a state of the function after its prologue, `m0` the entry state: SP and
the registers that hold the function's values (X21, X23 the path pointer and the level, which
vary), the output pointer and the callee-saved registers in their slots, memory as at the entry
but in the stack (`Fr`). The callees change `CallChg`, which holds none of them.
-/

namespace NativeRustcArm.TreeFold

open NativeRustc NativeRustc.Keccak NativeRustcArm.Sym NativeRustcArm NativeRustcArm.Hasher

set_option linter.unusedSectionVars false

@[expose] public section

theorem slot_range : ∀ p ∈ slotList, 528 ≤ p.1 ∧ p.1 + 8 ≤ 624 := by native_decide

/-- The key at X2. -/
def keyOf (m : MachineData) : Sphincs.OtsKey := keyOfMem m.dmem m.regs.X2.toBitVec

/-- What the callees change: below the frame, and the hasher and the digest. -/
def CallChg (m : MachineData) (p : BitVec 64) : Prop :=
  (sp0 m - 1200 ≤ p.toNat ∧ p.toNat < sp0 m - 624) ∨ (sp0 m - 480 ≤ p.toNat ∧ p.toNat < sp0 m - 104)

theorem chg_of_callChg {m : MachineData} {p : BitVec 64} (h : CallChg m p) : Chg m p := by
  unfold CallChg at h; unfold Chg; omega

section
variable [Labels]

/-- **The loop's state**: see the module's description. -/
structure Ctx (m0 m : MachineData) (x21 x23 : BitVec 64) : Prop where
  fr : Fr m0 m
  sp : m.regs.SP.toBitVec = fAt m0
  x19 : (m.regs.getXReg .X19).toBitVec = fAt m0 + BitVec.ofNat 64 40
  x20 : (m.regs.getXReg .X20).toBitVec = m0.regs.X5.toBitVec
  x21 : (m.regs.getXReg .X21).toBitVec = x21
  x22 : (m.regs.getXReg .X22).toBitVec = m0.regs.X1.toBitVec
  x23 : (m.regs.getXReg .X23).toBitVec = x23
  x24 : (m.regs.getXReg .X24).toBitVec = BitVec.ofNat 64 (keyOf m0).leaf.toNat
  x25 : (m.regs.getXReg .X25).toBitVec = fAt m0 + BitVec.ofNat 64 80
  x26 : (m.regs.getXReg .X26).toBitVec = BitVec.ofNat 64 (keyOf m0).layer
  x27 : (m.regs.getXReg .X27).toBitVec = UnOp.apply .rev .W64 (keyOf m0).tree.toBitVec
  x28 : (m.regs.getXReg .X28).toBitVec = BitVec.ofNat 64 2
  x29 : (m.regs.getXReg .X29).toBitVec = fAt m0 + BitVec.ofNat 64 528
  out : BytesAt m.dmem (fAt m0 + BitVec.ofNat 64 8) (regBytes m0.regs.X0.toBitVec)
  slots : ∀ p ∈ slotList,
    BytesAt m.dmem (fAt m0 + BitVec.ofNat 64 p.1) (regBytes (m0.regs.getXReg p.2).toBitVec)

/-- A callee's changes, in `CallChg`, leave `Ctx` as it is. -/
theorem Ctx.call {m0 m m' : MachineData} {x21 x23 : BitVec 64} (hg : Geo m0)
    (hc : Ctx m0 m x21 x23) (hsv : Saved m m') {R : BitVec 64 → Prop}
    (hs : SameOutside m.dmem m'.dmem R) (hR : ∀ p, R p → CallChg m0 p) : Ctx m0 m' x21 x23 where
  fr := hc.fr.call hs (fun p h => chg_of_callChg (hR p h)) hsv
  sp := by rw [hsv.2.1]; exact hc.sp
  x19 := by rw [show m'.regs.getXReg .X19 = m.regs.getXReg .X19 from hsv.1 .X19 rfl]; exact hc.x19
  x20 := by rw [show m'.regs.getXReg .X20 = m.regs.getXReg .X20 from hsv.1 .X20 rfl]; exact hc.x20
  x21 := by rw [show m'.regs.getXReg .X21 = m.regs.getXReg .X21 from hsv.1 .X21 rfl]; exact hc.x21
  x22 := by rw [show m'.regs.getXReg .X22 = m.regs.getXReg .X22 from hsv.1 .X22 rfl]; exact hc.x22
  x23 := by rw [show m'.regs.getXReg .X23 = m.regs.getXReg .X23 from hsv.1 .X23 rfl]; exact hc.x23
  x24 := by rw [show m'.regs.getXReg .X24 = m.regs.getXReg .X24 from hsv.1 .X24 rfl]; exact hc.x24
  x25 := by rw [show m'.regs.getXReg .X25 = m.regs.getXReg .X25 from hsv.1 .X25 rfl]; exact hc.x25
  x26 := by rw [show m'.regs.getXReg .X26 = m.regs.getXReg .X26 from hsv.1 .X26 rfl]; exact hc.x26
  x27 := by rw [show m'.regs.getXReg .X27 = m.regs.getXReg .X27 from hsv.1 .X27 rfl]; exact hc.x27
  x28 := by rw [show m'.regs.getXReg .X28 = m.regs.getXReg .X28 from hsv.1 .X28 rfl]; exact hc.x28
  x29 := by rw [show m'.regs.getXReg .X29 = m.regs.getXReg .X29 from hsv.1 .X29 rfl]; exact hc.x29
  out := hc.out.sameOutside hs fun i hi hr => by
    have h1 := hR _ hr
    unfold CallChg at h1
    simp [regBytes] at hi
    rw [addr_add_addr, fAt_add hg (i := 8 + i) (by omega)] at h1
    have := hg.s
    omega
  slots p hp := (hc.slots p hp).sameOutside hs fun i hi hr => by
    have h1 := hR _ hr
    unfold CallChg at h1
    have hr' := slot_range p hp
    simp [regBytes] at hi
    rw [addr_add_addr, fAt_add hg (i := p.1 + i) (by omega)] at h1
    have := hg.s
    omega



/-- The output pointer's slot and the registers' slots. -/
def Prot (m : MachineData) (p : BitVec 64) : Prop :=
  (sp0 m - 616 ≤ p.toNat ∧ p.toNat < sp0 m - 608) ∨ (sp0 m - 96 ≤ p.toNat ∧ p.toNat < sp0 m)

/-- A block that keeps the function's registers but X23, and changes memory only in the stack
outside the slots, takes `Ctx` to `Ctx` with the new X23. -/
theorem Ctx.blk {m0 m m' : MachineData} {x21 x21' x23 x23' : BitVec 64} (hg : Geo m0)
    (hc : Ctx m0 m x21 x23)
    (hr : ∀ r ∈ [XReg.X19, .X20, .X22, .X24, .X25, .X26, .X27, .X28, .X29],
      m'.regs.getXReg r = m.regs.getXReg r)
    (hx21 : (m'.regs.getXReg .X21).toBitVec = x21')
    (hx23 : (m'.regs.getXReg .X23).toBitVec = x23') (hsp : m'.regs.SP = m.regs.SP)
    {R : BitVec 64 → Prop} (hs : SameOutside m.dmem m'.dmem R)
    (hR : ∀ p, R p → Chg m0 p ∧ ¬Prot m0 p) (hk : Kept m.dmem m'.dmem) : Ctx m0 m' x21' x23' where
  fr := hc.fr.step hs (fun p h => (hR p h).1) hk
  sp := by rw [hsp]; exact hc.sp
  x19 := by rw [hr .X19 (by simp)]; exact hc.x19
  x20 := by rw [hr .X20 (by simp)]; exact hc.x20
  x21 := hx21
  x22 := by rw [hr .X22 (by simp)]; exact hc.x22
  x23 := hx23
  x24 := by rw [hr .X24 (by simp)]; exact hc.x24
  x25 := by rw [hr .X25 (by simp)]; exact hc.x25
  x26 := by rw [hr .X26 (by simp)]; exact hc.x26
  x27 := by rw [hr .X27 (by simp)]; exact hc.x27
  x28 := by rw [hr .X28 (by simp)]; exact hc.x28
  x29 := by rw [hr .X29 (by simp)]; exact hc.x29
  out := hc.out.sameOutside hs fun i hi hr' => by
    have h1 := (hR _ hr').2
    unfold Prot at h1
    simp [regBytes] at hi
    rw [addr_add_addr, fAt_add hg (i := 8 + i) (by omega)] at h1
    have := hg.s
    omega
  slots p hp := (hc.slots p hp).sameOutside hs fun i hi hr' => by
    have h1 := (hR _ hr').2
    unfold Prot at h1
    have hr'' := slot_range p hp
    simp [regBytes] at hi
    rw [addr_add_addr, fAt_add hg (i := p.1 + i) (by omega)] at h1
    have := hg.s
    omega

/-- The round constants are apart from a range inside the stack. -/
theorem rc_apart {m0 : MachineData} (hg : Geo m0) {a : BitVec 64} {n : Nat}
    (h1 : sp0 m0 - 1200 ≤ a.toNat) (h2 : a.toNat + n ≤ sp0 m0) : Apart rcAddr 192 a n := by
  have h := hg.rcs
  unfold OutStack at h
  unfold Apart
  omega

theorem apart_rc {m0 : MachineData} (hg : Geo m0) {a : BitVec 64} {n : Nat}
    (h1 : sp0 m0 - 1200 ≤ a.toNat) (h2 : a.toNat + n ≤ sp0 m0) : Apart a n rcAddr 192 :=
  (rc_apart hg h1 h2).symm

end

end

end NativeRustcArm.TreeFold
