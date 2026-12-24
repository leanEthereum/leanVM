module

public import ProverAsm.Runtime.X64.GrowOneCopies
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaOpGrowOne
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintGrowOne
public meta import ProverAsm.Runtime.X64.GrowOneCopies
public meta import Bridge.ProverX64V3Clmul.Code.Isa.IsaOpGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintGrowOne

/-!
# `RawVec<isa::Op>::grow_one` and `RawVec<isa::RHint>::grow_one`

The pin's copies for `isa::Op` (48 bytes) and `isa::RHint` (40 bytes), both aligned to `8`, meet
`GrowOneSpecFor` by `GrowOne.grow_one_fg`, from their two walks, given the pin's `finish_grow`'s
contract (`GrowOneCopies.fg_spec_pin`).
-/

namespace ProverX64V3Clmul.Shim.Callees.GrowOne

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.X64.FinishGrow (FgSpec)
open ProverAsm.Runtime.X64.GrowOne (grow_one_fg callLeaf)
open ProverAsm.Runtime.X64.GrowOneCopies (pinFgSym)
open ProverAsm.Statement.RawVec (GrowOneSpecFor)

set_option Elab.async false

@[expose] public section

/-- `RawVec<isa::Op>::grow_one`. -/
def opSym : Label := "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtCsd8h9mZOP97a_3isa2OpE8grow_oneCs4d0hOShpCcT_17leanvm_prover_pin"

/-- `RawVec<isa::RHint>::grow_one`. -/
def rhintSym : Label := "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtCsd8h9mZOP97a_3isa5RHintE8grow_oneCs4d0hOShpCcT_17leanvm_prover_pin"

sym_walk opWE := run Isa.IsaOpGrowOne.code (jumpTable Isa.IsaOpGrowOne.code) []
  (ProverAsm.Runtime.X64.GrowOne.entry 16).i (ProverAsm.Runtime.X64.GrowOne.entry 16).S

sym_walk opWP := run Isa.IsaOpGrowOne.code (jumpTable Isa.IsaOpGrowOne.code) []
  (ProverAsm.Runtime.X64.GrowOne.post 16).i (ProverAsm.Runtime.X64.GrowOne.post 16).S

sym_walk rhintWE := run Isa.IsaRHintGrowOne.code (jumpTable Isa.IsaRHintGrowOne.code) []
  (ProverAsm.Runtime.X64.GrowOne.entry 16).i (ProverAsm.Runtime.X64.GrowOne.entry 16).S

sym_walk rhintWP := run Isa.IsaRHintGrowOne.code (jumpTable Isa.IsaRHintGrowOne.code) []
  (ProverAsm.Runtime.X64.GrowOne.post 16).i (ProverAsm.Runtime.X64.GrowOne.post 16).S

/-- **`RawVec<isa::Op>::grow_one` meets `GrowOneSpecFor`**, given the pin's `finish_grow`'s
contract with 48 bytes less of stack. -/
theorem op_spec [Host] {k : Nat} (hp : Placed Isa.IsaOpGrowOne.code k) {rt : Runtime} {S Sf : Nat}
    (hfg : FgSpec pinFgSym rt Sf 48) (hS : Sf + 48 ≤ S) : GrowOneSpecFor opSym 48 8 rt S :=
  grow_one_fg hp rfl (opWE.trans (rfl : _ = some [callLeaf pinFgSym 8 (some 48) 16]))
    (opWP.trans rfl) hfg hS (by decide) (by decide) (by decide) (by decide) (.inl rfl)

/-- **`RawVec<isa::RHint>::grow_one` meets `GrowOneSpecFor`**, given the pin's `finish_grow`'s
contract with 48 bytes less of stack. -/
theorem rhint_spec [Host] {k : Nat} (hp : Placed Isa.IsaRHintGrowOne.code k) {rt : Runtime}
    {S Sf : Nat} (hfg : FgSpec pinFgSym rt Sf 40) (hS : Sf + 48 ≤ S) :
    GrowOneSpecFor rhintSym 40 8 rt S :=
  grow_one_fg hp rfl (rhintWE.trans (rfl : _ = some [callLeaf pinFgSym 8 (some 40) 16]))
    (rhintWP.trans rfl) hfg hS (by decide) (by decide) (by decide) (by decide) (.inl rfl)

end

end ProverX64V3Clmul.Shim.Callees.GrowOne
