module

public import NativeRustcVmX64.Field.Frame
public import NativeRustcVmX64.Field.Call
public meta import NativeRustcVmX64.Field.Frame
public import NativeRustcVmX64.Field.RustSym
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul
public meta import Bridge.NativeRustcVmX64.Code.Vm.EWMul
public meta import NativeRustcVmX64.Field.Call
public meta import NativeRustcVmX64.Field.RustSym

namespace NativeRustcVmX64.Field.EWMul

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Field NativeRustcVmX64.Vm.EWMul

@[expose] public section

abbrev slots : List (Reg64 × Nat) :=
  [(.rbp, 120), (.r15, 112), (.r14, 104), (.r13, 96), (.r12, 88), (.rbx, 80)]
abbrev used : List Reg64 := slots.map Prod.fst

abbrev entryS : SState :=
  { init [136, 24, 24] [(.rsp, .ptr 0 128), (.rsi, .ptr 1 0), (.rdx, .ptr 2 0)] with
    roRegions := [1, 2] }

abbrev limbsS : SState :=
  { init [136, 24, 24] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.rbx, .ptr 2 0)] with
    roRegions := [1, 2] }

abbrev reduceBase : SState :=
  init [136, 24] [(.rsp, .ptr 0 8)] [] [] [(.load 0 72 8, 1, 0)]

abbrev reduceS0 : SState :=
  let s := reduceBase.withKnownBytes 0 56 8 (.var 0)
  let s := s.withKnownBytes 0 32 8 (.var 1)
  let s := s.withKnownBytes 0 48 8 (.var 2)
  let s := s.withKnownBytes 0 24 8 (.var 3)
  let s := s.withKnownBytes 0 40 8 (.var 4)
  s.withKnownBytes 0 64 8 (.var 5)

-- The sixth call has just returned. Earlier products live in registers and spill slots.
abbrev p0l : Sym := .var 0
abbrev p0h : Sym := .var 1
abbrev p1l : Sym := .var 2
abbrev p1h : Sym := .var 3
abbrev p2l : Sym := .var 4
abbrev p2h : Sym := .reg .rbx
abbrev e1l : Sym := .var 5
abbrev e1h : Sym := .reg .rbp
abbrev e2l : Sym := .reg .r15
abbrev e2h : Sym := .reg .r13
abbrev e3l : Sym := .reg .rax
abbrev e3h : Sym := .reg .rdx

/-- The high word of a 64 by 64 carry-less product has only 63 bits. Its spill at 63 is zero. -/
def reduceShort (lo hi : Sym) : Sym :=
  let v := xorS hi (xorS (shrS hi 61) (shrS hi 60))
  xorS (xorS (xorS (xorS lo v) (shlS v 1)) (shlS v 3)) (shlS v 4)

/-- The three reductions, after collecting identical carry-less products. -/
def result0 : Sym := reduceShort (xorS (xorS (xorS p0l p1l) p2l) e3l)
  (xorS (xorS (xorS p0h p1h) p2h) e3h)

def result1 : Sym := reduceShort (xorS (xorS p0l e3l) e1l) (xorS (xorS p0h e3h) e1h)

def result2 : Sym := reduceShort (xorS (xorS p0l p1l) e2l) (xorS (xorS p0h p1h) e2h)

/-- The value written by the last store to an output limb. -/
def storeValue (S : SState) (o : Nat) : Sym :=
  ((findWrite 1 o S.mem).map Prod.fst).getD (.lit 0)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 limbsS
sym_block run_b2 := exec b2 limbsS
sym_block run_b3 := exec b3 (midS 128)
sym_block run_b4 := exec b4 (midS 128)
sym_block run_b5 := exec b5 (midS 128)
sym_part finish := exec b6 reduceS0

public theorem finish_exit : finish.exit = .ret (.load 0 128 8) := by native_decide
public theorem finish_rsp : finish.out.reg .rsp = some (.ptr 0 136) := by native_decide
public theorem finish_restores : restores slots used finish.out = true := by native_decide
public theorem finish_mem : ∀ w ∈ finish.out.mem, w.r = 1 ∧ w.off + w.n ≤ 24 := by native_decide

public theorem limb0_store : ∀ i < 8, findWrite 1 (0 + i) finish.out.mem =
    some (storeValue finish.out 0, i) := by native_decide
public theorem limb1_store : ∀ i < 8, findWrite 1 (8 + i) finish.out.mem =
    some (storeValue finish.out 8, i) := by native_decide
public theorem limb2_store : ∀ i < 8, findWrite 1 (16 + i) finish.out.mem =
    some (storeValue finish.out 16, i) := by native_decide

public theorem limb0_check : Lin.check 64 (storeValue finish.out 0) result0 = true := by native_decide
public theorem limb1_check : Lin.check 64 (storeValue finish.out 8) result1 = true := by native_decide
public theorem limb2_check : Lin.check 64 (storeValue finish.out 16) result2 = true := by native_decide

end NativeRustcVmX64.Field.EWMul
