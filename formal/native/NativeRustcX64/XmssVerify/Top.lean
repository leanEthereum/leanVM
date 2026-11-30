module

public import NativeRustcX64.Code.Xmss.XmssVerify.Names

public import NativeRustcX64.XmssVerify.BottomRun
public import NativeRustcX64.XmssVerify.Tree0Run

/-!
# `xmss_verify`: the top layer's one-time leaf (x86-64)

Block 13: `wots_leaf` of the top layer (its output at `136`, the message the bottom root at
`544`, the key index the leaf index's high half from `80`, the randomizer and the chain values
passed on the stack); block 14: to the failure (block 24) if its tag is not `1`; block 15: the
leaf into RCX and RDX, to the loop over the top layer's path (`TreeAt1` at level `0`).
-/

namespace NativeRustcX64.Xmss.XmssVerify

open NativeRustcX64.Sym LeanVM.Protocol.KeccakHash NativeRustc NativeRustc.Xmss

set_option Elab.async false

@[expose] public section

/-- The bottom layer's root from its leaf `leaf`. -/
def root0 (w : Inputs) (leaf : List UInt8) : List UInt8 :=
  pf (pp w) 0 (li w).toNat (bottomL w).path leaf 16

/-- The top layer's one-time leaf, its message the bottom root `r0`. -/
def leaf1 (w : Inputs) (r0 : List UInt8) : Option (List UInt8 × List UInt8) :=
  wotsLeaf (pp w) 1 (li1 w) r0 (topL w).randomizer (topL w).chainValues

/-- At the head of the loop over the top layer's path (block 16), before level `z`, from the
leaf `leaf`: R12 `z + 1`, the current node in RCX and RDX, R14 the path's node `z`. -/
structure TreeAt1 (w : Inputs) (m₀ : MachineData) (leaf : List UInt8) (m : MachineData)
    (z : Nat) : Prop where
  common : Common m₀ m
  rsp : rspOf m = ad m₀ (fr + 24)
  r12 : reg m .r12 = BitVec.ofNat 64 (z + 1)
  r13 : reg m .r13 = BitVec.ofNat 64 (li1 w).toNat
  rbp : reg m .rbp = ad m₀ (fr + 104)
  r14 : reg m .r14 = ad m₀ (fr + 2108 + 16 * z)
  rbx : reg m .rbx = ad m₀ (fr + 560)
  r15 : reg m .r15 = ad m₀ (fr + 136)
  pk : BytesAt m.dmem (ad m₀ (fr + 40)) (pkB w)
  top : BytesAt m.dmem (ad m₀ (fr + 2108)) (topL w).memBytes
  cur : regBytes (reg m .rcx) ++ regBytes (reg m .rdx) =
    pf (pp w) 1 (li1 w).toNat (topL w).path leaf z

end

public section

/-- The bottom layer's root. -/
theorem layerRoot0 {w : Inputs} {x leaf : List UInt8} (h : leaf0 w = some (x, leaf)) :
    layerRoot (pp w) 0 (li w) (msgB w) (bottomL w) = some (x, root0 w leaf) := by
  unfold layerRoot
  rw [show wotsLeaf (pp w) 0 (li w) (msgB w) (bottomL w).randomizer (bottomL w).chainValues =
    some (x, leaf) from h]
  simp only [Option.some.injEq, Prod.mk.injEq, true_and]
  exact pathFold_eq _ _ _ _ _ length_path

/-- The top layer's root. -/
theorem layerRoot1 {w : Inputs} {r0 x leaf : List UInt8} (h : leaf1 w r0 = some (x, leaf)) :
    layerRoot (pp w) 1 (li1 w) r0 (topL w) =
      some (x, pf (pp w) 1 (li1 w).toNat (topL w).path leaf 16) := by
  unfold layerRoot
  rw [show wotsLeaf (pp w) 1 (li1 w) r0 (topL w).randomizer (topL w).chainValues =
    some (x, leaf) from h]
  simp only [Option.some.injEq, Prod.mk.injEq, true_and]
  exact pathFold_eq _ _ _ _ _ length_path

theorem layerRoot1_none {w : Inputs} {r0 : List UInt8} (h : leaf1 w r0 = none) :
    layerRoot (pp w) 1 (li1 w) r0 (topL w) = none := by
  unfold layerRoot
  rw [show wotsLeaf (pp w) 1 (li1 w) r0 (topL w).randomizer (topL w).chainValues = none from h]

/-- The top layer's key index: bits 16 to 31 of the leaf index. -/
theorem li1_toNat (w : Inputs) : (li1 w).toNat = (w8 w).toNat % 2 ^ 32 / 2 ^ 16 := by
  rw [li1, layerIndex, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt32.toNat_toUInt64,
    li_toNat]
  show ((w8 w).toNat % 2 ^ 32) >>> 16 % 2 ^ 32 = _
  rw [Nat.shiftRight_eq_div_pow]
  omega

theorem st16_facts : (after b13 (stF [])).reg .rdi = some (.ptr 0 136) ∧
    (after b13 (stF [])).reg .rsi = some (.ptr 0 56) ∧
    (after b13 (stF [])).reg .rdx = some (.lit 1) ∧
    (after b13 (stF [])).reg .rcx = some (.bin .shr .W32 (.reg .r15) (.lit 16)) ∧
    (after b13 (stF [])).reg .r15 = some (.bin .shr .W32 (.reg .r15) (.lit 16)) ∧
    (after b13 (stF [])).reg .r8 = some (.ptr 0 544) ∧
    (after b13 (stF [])).reg .r9 = some (.lit 16) ∧
    (after b13 (stF [])).reg .rsp = some (.ptr 0 0) ∧
    (after b13 (stF [])).reg .r12 = some (.lit 1) ∧
    writesBelow (after b13 (stF [])) [(0, 24)] = true ∧
    (∀ u < 8, findWrite 0 (8 + u) (after b13 (stF [])).mem = some (.ptr 0 3292, u)) ∧
    (∀ u < 8, findWrite 0 (16 + u) (after b13 (stF [])).mem = some (.ptr 0 2364, u)) := by
  decide +kernel

theorem run_b14' : exec b14 stR = some (after b14 stR,
    .cond (.not (.cmp .eq .W8 (.load 0 136 1) (.lit 1))) NativeRustcX64.Xmss.XmssVerify.label_8) := by
  rw [run_b14]
  rfl

theorem st17_facts : (after b14 stR).reg .rsp = some (.ptr 0 24) ∧ (after b14 stR).mem = [] ∧
    (∀ r ∈ [Reg64.r15, .r12], (after b14 stR).reg r = some (.reg r)) := by
  decide +kernel

theorem st18_facts : (after b15 (stF [])).reg .rcx = some (.load 0 195 8) ∧
    (after b15 (stF [])).reg .rdx = some (.load 0 203 8) ∧
    (after b15 (stF [])).reg .r13 = some (.un .trunc .W32 (.reg .r15)) ∧
    (after b15 (stF [])).reg .rsp = some (.ptr 0 24) ∧
    (after b15 (stF [])).reg .rbx = some (.ptr 0 560) ∧
    (after b15 (stF [])).reg .rbp = some (.ptr 0 104) ∧
    (after b15 (stF [])).reg .r14 = some (.ptr 0 2108) ∧
    (after b15 (stF [])).reg .r15 = some (.ptr 0 136) ∧
    (after b15 (stF [])).reg .r12 = some (.reg .r12) ∧ (after b15 (stF [])).mem = [] := by
  decide +kernel

end

end NativeRustcX64.Xmss.XmssVerify
