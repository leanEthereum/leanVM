module

public import NativeRustcVmX64.Bus.Fingerprints.Exec
public import NativeRustcVmX64.Bus.Facts
public import Bridge.NativeRustcVmX64.Code.Vm.InputLimbs
public import Bridge.NativeRustcVmX64.Code.Vm.MultilinearEvalByOfMultilinearEval.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.InputLimbs
public meta import NativeRustcVmX64.Transcript.Frame

/-!
# `input_limbs`'s blocks, run by the symbolic executor (x86-64)

Region 0 is the 96-byte frame and the return address; the two values passed to
`multilinear_eval` are at offset 16. `b0` reads the four words of the public input, writes the
first line's ends and calls; `b1` writes the second's and calls on `out + 24`; `b2` zeroes the
third element and returns.
-/

namespace NativeRustcVmX64.Bus.InputLimbs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.InputLimbs
open NativeRustcVmX64.Transcript NativeRustcVmX64.Bus
open NativeRustcVmX64.Bus.Fingerprints (words)

@[expose] public section

abbrev F : Nat := 96

def slots : Slots := [(88, .r15), (80, .r14), (72, .r12), (64, .rbx)]

def entryS : SState := init [104, 32] [(.rsp, .ptr 0 96), (.rsi, .ptr 1 0)]
def secondS : SState := init [104] [(.rsp, .ptr 0 8)]
def finalS : SState := init [104, 72] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

/-- The two values `multilinear_eval` reads: `x` and `y`, their other limbs zero. -/
def lineWords (x y : Sym) : List (Nat × Sym) := words 16 x (.lit 0) (.lit 0) ++ words 40 y (.lit 0) (.lit 0)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 secondS
sym_block run_b2 := exec b2 finalS

public theorem ok_b0 : let s := after b0 entryS
    ProOk F 0 slots s = true ∧ (∀ w ∈ s.mem, w.r = 0) ∧
    Wrote 0 (lineWords (.load 1 0 8) (.load 1 16 8)) s ∧
    s.reg .rdi = some (.reg .rdi) ∧ s.reg .rsi = some (.lit 2) ∧ s.reg .rdx = some (.ptr 0 16) ∧
    s.reg .rcx = some (.lit 2) ∧ s.reg .r8 = some (.reg .rdx) ∧ s.reg .r9 = some (.lit 1) ∧
    s.reg .rbx = some (.reg .rdi) ∧ s.reg .r14 = some (.reg .rdx) ∧
    s.reg .r15 = some (.load 1 8 8) ∧ s.reg .r12 = some (.load 1 24 8) := by
  decide +kernel

public theorem ok_b1 : let s := after b1 secondS
    MidOk F 0 slots s = true ∧ (∀ w ∈ s.mem, w.r = 0) ∧
    Wrote 0 (lineWords (.reg .r15) (.reg .r12)) s ∧
    s.reg .rdi = some (.bin .add .W64 (.reg .rbx) (.lit 24)) ∧ s.reg .rsi = some (.lit 2) ∧
    s.reg .rdx = some (.ptr 0 16) ∧ s.reg .rcx = some (.lit 2) ∧ s.reg .r8 = some (.reg .r14) ∧
    s.reg .r9 = some (.lit 1) ∧ s.reg .rbx = some (.reg .rbx) := by
  decide +kernel

public theorem ok_b2 : let s := after b2 finalS
    EpiOk F slots s = true ∧ (∀ w ∈ s.mem, w.r = 1 ∧ 48 ≤ w.off ∧ w.off + w.n ≤ 72) ∧
    Wrote 1 (words 48 (.lit 0) (.lit 0) (.lit 0)) s := by
  decide +kernel

public theorem exit_b0 : exec b0 entryS =
    some (after b0 entryS, .call NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval.entryLabel) :=
  run_b0.trans (by rw [after_eq run_b0])

public theorem exit_b1 : exec b1 secondS =
    some (after b1 secondS, .call NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval.entryLabel) :=
  run_b1.trans (by rw [after_eq run_b1])

public theorem exit_b2 : exec b2 finalS = some (after b2 finalS, .ret (.load 0 96 8)) :=
  run_b2.trans (by rw [after_eq run_b2])

end NativeRustcVmX64.Bus.InputLimbs
