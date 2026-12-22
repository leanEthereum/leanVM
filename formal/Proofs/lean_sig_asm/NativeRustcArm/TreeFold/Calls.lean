module

public import NativeRustcArm.TreeFold.Ctx

/-!
# `tree_fold`: the calls of one level

`Mid m0 kids adrsB x21 x23 A m`: in a level, with the children `kids` at the frame's byte 80, the
address `adrsB` at byte 120, and the hasher at byte 176 having absorbed `A`. A block that loads
the call's arguments and the call itself (`update_stage`) take it to the hasher having absorbed
`A` and the data.
-/

namespace NativeRustcArm.TreeFold

open NativeRustc NativeRustc.Keccak NativeRustcArm.Sym NativeRustcArm NativeRustcArm.Hasher

set_option linter.unusedSectionVars false

@[expose] public section

section
variable [Kraken.Labels]

/-- Inside a level. -/
structure Mid (m0 : MachineData) (kids adrsB : List UInt8) (x21 x23 : BitVec 64) (A : List UInt8)
    (m : MachineData) : Prop where
  ctx : Ctx m0 m x21 x23
  kidsAt : BytesAt m.dmem (fAt m0 + BitVec.ofNat 64 80) kids
  kidsLen : kids.length = 40
  adrsAt : BytesAt m.dmem (fAt m0 + BitVec.ofNat 64 120) adrsB
  adrsLen : adrsB.length = 22
  holds : HasherHolds (bytesOf m.dmem (fAt m0 + BitVec.ofNat 64 176) 344) A

/-- A block that changes no memory and keeps the registers keeps `Ctx`. -/
theorem Ctx.same_mem {m0 m m' : MachineData} {x21 x23 : BitVec 64} (hc : Ctx m0 m x21 x23)
    (hsv : Saved m m') (hd : m'.dmem = m.dmem) : Ctx m0 m' x21 x23 :=
  { fr := ⟨by rw [hd]; exact hc.fr.same, fun p h => by rw [hd]; exact hc.fr.kept p h⟩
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
    out := by rw [hd]; exact hc.out
    slots := fun p hp => by rw [hd]; exact hc.slots p hp }

/-- Facts about the frame as numbers. -/
theorem frame_wf {m0 m : MachineData} {x21 x23 : BitVec 64} (hg : Geo m0)
    (hst : StackOk m0 treeFoldStack) (hc : Ctx m0 m x21 x23) :
    (Env.ofMachine m [(fAt m0, 624)]).WF :=
  Env.wf_of ⟨⟨hc.fr.mapped hst (by rw [fAt_toNat hg]; have := hg.s; omega)
      (by rw [fAt_toNat hg]; have := sp0_lt m0; have := hg.s; omega), by
      show _ + 624 ≤ _; rw [fAt_toNat hg]; have := sp0_lt m0; have := hg.s; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)

theorem base_frame (m : MachineData) (rest : List (BitVec 64 × Nat)) (F : BitVec 64) :
    (Env.ofMachine m ((F, 624) :: rest)).base 0 = F :=
  Env.base_ofMachine m _ _ rfl

theorem rcBytes_length : rcBytes.length = 192 := by
  rw [rcBytes, List.length_flatMap]
  simp only [length_wordBytes]
  rfl


/-- The addresses a block's writes into region 0 (the frame) cover. -/
theorem written_frame {m : MachineData} {F : BitVec 64} {rest : List (BitVec 64 × Nat)} {S : SState}
    {p : BitVec 64} {lo hi : Nat} (hS : ∀ w ∈ S.mem, w.r = 0 ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi)
    (hw : Written (Env.ofMachine m ((F, 624) :: rest)) S p) :
    F.toNat + lo ≤ p.toNat ∧ p.toNat < F.toNat + hi := by
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hw
  obtain ⟨hr, hlo, hhi⟩ := hS w hw
  rw [hr] at hb
  simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
    Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  omega

/-- The environment of the loop head's blocks: the frame and the sibling. -/
abbrev env1 (m0 m : MachineData) (x21 : BitVec 64) : Env :=
  Env.ofMachine m [(fAt m0, 624), (x21, 20)]

theorem env1_base0 (m0 m : MachineData) (x21 : BitVec 64) : (env1 m0 m x21).base 0 = fAt m0 :=
  Env.base_ofMachine _ _ _ rfl

theorem env1_base1 (m0 m : MachineData) (x21 : BitVec 64) : (env1 m0 m x21).base 1 = x21 :=
  Env.base_ofMachine _ _ _ rfl

end

end

end NativeRustcArm.TreeFold
