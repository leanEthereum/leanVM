module

public import NativeRustcX64.Code.Xmss.XmssVerify.Names

public import NativeRustcX64.XmssVerify.ParseRun
public import NativeRustcX64.XmssVerify.Layer

/-!
# `xmss_verify`: the bottom layer's one-time leaf (x86-64)

Block 2: `wots_leaf` of the bottom layer (its output at `136`, the randomizer and the chain values
passed on the stack); block 3: to the failure (block 24) if its tag is not `1` (`FailAt`, the
model's `xmssVerify` false); block 4: the codeword and the leaf copied to `486` (`memcpy`);
block 5: to the loop over the bottom layer's path (`TreeAt0` at level `0`, the leaf at `544`).
-/

namespace NativeRustcX64.Xmss.XmssVerify

open NativeRustcX64.Sym LeanVM.Protocol.KeccakHash NativeRustc.Xmss

set_option Elab.async false

@[expose] public section

/-- At the failure (block 24): the model's verdict is `false`. -/
structure FailAt (w : Inputs) (m₀ m : MachineData) : Prop where
  common : Common m₀ m
  rsp : rspOf m = ad m₀ (fr + 24)
  bad : xmssVerifyBytes w.pk w.msg w.sig = false

/-- The bottom layer's one-time leaf. -/
def leaf0 (w : Inputs) : Option (List UInt8 × List UInt8) :=
  wotsLeaf (pp w) 0 (li w) (msgB w) (bottomL w).randomizer (bottomL w).chainValues

/-- At the head of the loop over the bottom layer's path (block 6), before level `z`, from the
leaf `leaf`. -/
structure TreeAt0 (w : Inputs) (m₀ : MachineData) (leaf : List UInt8) (m : MachineData)
    (z : Nat) : Prop where
  common : Common m₀ m
  rsp : rspOf m = ad m₀ (fr + 24)
  rbp : reg m .rbp = BitVec.ofNat 64 z
  r15 : reg m .r15 = u32W (w8 w)
  r12 : reg m .r12 = ad m₀ (fr + 908 + 16 * z)
  rbx : reg m .rbx = ad m₀ (fr + 136)
  pk : BytesAt m.dmem (ad m₀ (fr + 40)) (pkB w)
  bottom : BytesAt m.dmem (ad m₀ (fr + 908)) (bottomL w).memBytes
  top : BytesAt m.dmem (ad m₀ (fr + 2108)) (topL w).memBytes
  cur : BytesAt m.dmem (ad m₀ (fr + 544)) (pf (pp w) 0 (li w).toNat (bottomL w).path leaf z)

end

public section

theorem st5_facts : (after b2 st5).reg .rdi = some (.ptr 0 136) ∧
    (after b2 st5).reg .rsi = some (.ptr 0 56) ∧ (after b2 st5).reg .rdx = some (.lit 0) ∧
    (after b2 st5).reg .rcx = some (.un .trunc .W32 (.reg .r13)) ∧
    (after b2 st5).reg .r8 = some (.reg .rbx) ∧ (after b2 st5).reg .r9 = some (.lit 32) ∧
    (after b2 st5).reg .rsp = some (.ptr 0 0) ∧ (after b2 st5).reg .r15 = some (.reg .r13) ∧
    (∀ r ∈ [Reg64.r12, .r13], (after b2 st5).reg r = some (.reg r)) ∧
    writesBelow (after b2 st5) [(0, 3312)] = true ∧
    (∀ u < 8, findWrite 0 (8 + u) (after b2 st5).mem = some (.ptr 0 2092, u)) ∧
    (∀ u < 8, findWrite 0 (16 + u) (after b2 st5).mem = some (.ptr 0 1164, u)) := by
  decide +kernel

theorem st5_low : ∀ w ∈ (after b2 st5).mem, w.r = 0 ∧ (w.off + w.n ≤ 24 ∨ 3308 ≤ w.off) := by
  decide +kernel

theorem run_b3' : exec b3 stR = some (after b3 stR,
    .cond (.not (.cmp .eq .W8 (.load 0 136 1) (.lit 1))) NativeRustcX64.Xmss.XmssVerify.label_8) := by
  rw [run_b3]
  rfl

theorem st6_facts : (after b3 stR).reg .rsp = some (.ptr 0 24) ∧ (after b3 stR).mem = [] ∧
    (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], (after b3 stR).reg r = some (.reg r)) := by
  decide +kernel

theorem st7_facts : (after b4 (stF [])).reg .rdi = some (.ptr 0 486) ∧
    (after b4 (stF [])).reg .rsi = some (.ptr 0 137) ∧
    (after b4 (stF [])).reg .rdx = some (.lit 74) ∧
    (after b4 (stF [])).reg .rsp = some (.ptr 0 16) ∧
    (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], (after b4 (stF [])).reg r = some (.reg r)) ∧
    writesBelow (after b4 (stF [])) [(0, 24)] = true := by
  decide +kernel

theorem st8_facts : (after b5 (stF [])).reg .rbp = some (.lit 0) ∧
    (after b5 (stF [])).reg .rbx = some (.ptr 0 136) ∧
    (after b5 (stF [])).reg .rsp = some (.ptr 0 24) ∧
    (after b5 (stF [])).reg .r12 = some (.reg .r12) ∧
    (after b5 (stF [])).reg .r15 = some (.reg .r15) ∧ (after b5 (stF [])).mem = [] := by
  decide +kernel

/-- The leaf index's word is its own zero-extension. -/
theorem u32W_w8 (w : Inputs) : u32W (w8 w) = (w8 w).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have := (li w).toNat_lt
  simp only [u32W, w8, BitVec.toNat_setWidth, UInt64.toNat_toBitVec, UInt32.toNat_toUInt64]
  omega

/-- The leaf index's word truncates back to the leaf index. -/
theorem w8_toUInt32 (w : Inputs) : (w8 w).toUInt32 = li w := by
  apply UInt32.toNat_inj.mp
  have := (li w).toNat_lt
  simp only [w8, UInt64.toNat_toUInt32, UInt32.toNat_toUInt64]
  omega

end

end NativeRustcX64.Xmss.XmssVerify
