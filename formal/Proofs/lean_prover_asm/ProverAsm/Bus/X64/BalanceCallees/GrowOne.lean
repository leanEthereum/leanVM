module

public import ProverAsm.Runtime.X64.GrowOne
public meta import ProverAsm.Runtime.X64.GrowOne
public import ProverAsm.Contract.Bus.BalanceCallees
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockGrowOne
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafSourceGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafSourceGrowOne
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne6
public meta import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne6
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafColumnClaimGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafColumnClaimGrowOne

/-!
# `prove_balance`'s copies of `RawVec<T>::grow_one`

`LeafBlock`'s, `(Source, F192)`'s, `(usize, usize)`'s and `ColumnClaim`'s `grow_one`, all `lean_vm_core`'s, meet their
contracts (`Contract.Bus.BalanceCallees`) by `GrowOne.grow_one_fg`, from their two walks (`<copy>WE`, the call of
`lean_vm_core`'s `finish_grow` with the layout's immediates; `<copy>WP`, after the call) and that `finish_grow`'s
contract (`FinishGrow.fg_spec`).
-/

namespace ProverAsm.Bus.X64.BalanceCallees.GrowOne

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime ProverAsm.Runtime.X64.FinishGrow ProverAsm.Runtime.X64.GrowOne
open ProverAsm.Contract.Bus.BalanceCallees ProverX64V3Clmul.Bus ProverX64V3Clmul.Std

set_option Elab.async false

sym_walk leafBlockWE := run LeafLeafBlockGrowOne.code (jumpTable LeafLeafBlockGrowOne.code) []
  (X64.GrowOne.entry 16).i (X64.GrowOne.entry 16).S

sym_walk leafBlockWP := run LeafLeafBlockGrowOne.code (jumpTable LeafLeafBlockGrowOne.code) []
  (X64.GrowOne.post 16).i (X64.GrowOne.post 16).S

sym_walk termWE := run LeafSourceGrowOne.code (jumpTable LeafSourceGrowOne.code) []
  (X64.GrowOne.entry 16).i (X64.GrowOne.entry 16).S

sym_walk termWP := run LeafSourceGrowOne.code (jumpTable LeafSourceGrowOne.code) []
  (X64.GrowOne.post 16).i (X64.GrowOne.post 16).S

sym_walk pairWE := run RawVecGrowOne6.code (jumpTable RawVecGrowOne6.code) []
  (X64.GrowOne.entry 16).i (X64.GrowOne.entry 16).S

sym_walk pairWP := run RawVecGrowOne6.code (jumpTable RawVecGrowOne6.code) []
  (X64.GrowOne.post 16).i (X64.GrowOne.post 16).S

sym_walk columnClaimWE := run LeafColumnClaimGrowOne.code (jumpTable LeafColumnClaimGrowOne.code) []
  (X64.GrowOne.entry 16).i (X64.GrowOne.entry 16).S

sym_walk columnClaimWP := run LeafColumnClaimGrowOne.code (jumpTable LeafColumnClaimGrowOne.code) []
  (X64.GrowOne.post 16).i (X64.GrowOne.post 16).S

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat}

/-- **`RawVec<LeafBlock>::grow_one` meets `LeafBlockGrowOneSpec`**, given `finish_grow`'s contract with 48 bytes
less of stack. -/
theorem leaf_block_grow_one_spec (hp : Placed LeafLeafBlockGrowOne.code k) (hfg : FgSpec fgSym rt Sf 88)
    (hS : Sf + 48 ≤ S) : LeafBlockGrowOneSpec rt S :=
  grow_one_fg hp rfl (leafBlockWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 88) 16]))
    (leafBlockWP.trans rfl) hfg hS (by decide) (by decide) (by decide) (by decide) (.inl rfl)

/-- **`RawVec<(Source, F192)>::grow_one` meets `TermGrowOneSpec`**, given `finish_grow`'s contract with 48 bytes
less of stack. -/
theorem term_grow_one_spec (hp : Placed LeafSourceGrowOne.code k) (hfg : FgSpec fgSym rt Sf 48)
    (hS : Sf + 48 ≤ S) : TermGrowOneSpec rt S :=
  grow_one_fg hp rfl (termWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 48) 16]))
    (termWP.trans rfl) hfg hS (by decide) (by decide) (by decide) (by decide) (.inl rfl)

/-- **`RawVec<(usize, usize)>::grow_one` meets `PairGrowOneSpec`**, given `finish_grow`'s contract with 48 bytes
less of stack. -/
theorem pair_grow_one_spec (hp : Placed RawVecGrowOne6.code k) (hfg : FgSpec fgSym rt Sf 16)
    (hS : Sf + 48 ≤ S) : PairGrowOneSpec rt S :=
  grow_one_fg hp rfl (pairWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 16) 16]))
    (pairWP.trans rfl) hfg hS (by decide) (by decide) (by decide) (by decide) (.inl rfl)

/-- **`RawVec<ColumnClaim>::grow_one` meets `ColumnClaimGrowOneSpec`**, given `finish_grow`'s contract with 48
bytes less of stack. -/
theorem column_claim_grow_one_spec (hp : Placed LeafColumnClaimGrowOne.code k) (hfg : FgSpec fgSym rt Sf 56)
    (hS : Sf + 48 ≤ S) : ColumnClaimGrowOneSpec rt S :=
  grow_one_fg hp rfl (columnClaimWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 56) 16]))
    (columnClaimWP.trans rfl) hfg hS (by decide) (by decide) (by decide) (by decide) (.inl rfl)

end

#guard_axioms leaf_block_grow_one_spec
#guard_axioms term_grow_one_spec
#guard_axioms pair_grow_one_spec
#guard_axioms column_claim_grow_one_spec

end ProverAsm.Bus.X64.BalanceCallees.GrowOne
