module

public import NativeRustcVmX64.Whir.MathFrame
public import Bridge.NativeRustcVmX64.Code.Vm.SubspaceTable
public meta import Bridge.NativeRustcVmX64.Code.Vm.SubspaceTable
public meta import NativeRustcVmX64.Whir.MathFrame

/-!
# `subspace_table`'s blocks, run by the symbolic executor (x86-64)

Region 0 contains the frame and the return address. The layer begins at `rsp + 544`,
the table at `rsp + 40`. The frame stores the output, `8μ`, `μ`, the turn and the
table length in its first five words.
-/

namespace NativeRustcVmX64.Whir.SubspaceTable

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.SubspaceTable NativeRustcVmX64.Field
open NativeRustcVmX64.Arrays (keepsRegs keepsAll freeRegs restores)

@[expose] public section

/-- The layer word in the scalar initialization tail. -/
def tAddr : Sym := .bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .rsi) (.lit 8))
/-- The layer word in the square-and-shift loop. -/
def eAddr : Sym := .bin .add .W64 (.reg .r14) (.reg .rbx)
/-- The new root after the layer loop. -/
def rAddr : Sym :=
  .bin .add .W64 (.bin .add .W64 (.ptr 0 8) (.bin .mul .W64 (.load 0 32 8) (.lit 8))) (.lit 544)
/-- The pushed pair. -/
def pAddr : Sym := .bin .add .W64 (.ptr 0 56) (.bin .shl .W64 (.load 0 40 8) (.lit 4))
/-- `8μ` before the outer loop. -/
def mu8S : Sym := .bin .mul .W64 (.reg .rbx) (.lit 8)

/-- At the entry. -/
abbrev entryS : SState := frameS 848
/-- Registers only. -/
def regsS : SState := init []
/-- The output's tag RBX points to. -/
def outS : SState := init [8] [(.rbx, .ptr 0 0)]
/-- Eight layer words from R15. -/
def vecS : SState := init [64] [(.r15, .ptr 0 0)]
/-- The layer word in the scalar initialization tail. -/
def tailS : SState := init [8] [] [] [] [(tAddr, 0, 0)]
/-- The layer word in the square-and-shift loop. -/
def stS : SState := init [8] [] [] [] [(eAddr, 0, 0)]
/-- The frame's first 48 bytes, the new root. -/
def rootS : SState := init [48, 8] [(.rsp, .ptr 0 8)] [] [] [(rAddr, 1, 0)]
/-- The frame's first 48 bytes, the pushed pair. -/
def pushS : SState := init [48, 16] [(.rsp, .ptr 0 8)] [] [] [(pAddr, 1, 0)]

/-- The prologue. -/
def b0a : List Directive := b0.take 10
/-- The arguments, `memset`. -/
def b0b : List Directive := b0.drop 10
/-- The layer word's load. -/
def b13a : List Directive := b13.take 2
/-- `ksquare(v)`. -/
def b13b : List Directive := b13.drop 2
/-- The turn's and the root's loads. -/
def b16a : List Directive := b16.take 2
/-- `kinv(root)`. -/
def b16b : List Directive := b16.drop 2
/-- Write the `Some` discriminant. -/
def b19a : List Directive := b19.take 1
/-- Restore the frame and return. -/
def b19b : List Directive := b19.drop 1

/-- The pushed registers' slots. -/
def slots : List (Nat × Reg64) :=
  [(840, .rbp), (832, .r15), (824, .r14), (816, .r13), (808, .r12), (800, .rbx)]

/-- A block that calls, writing the frame below `L`. -/
abbrev CallsBelow (S₀ S₁ : SState) (L : Nat) : Prop :=
  keepsRegs S₀ S₁ (freeRegs slots) = true ∧ S₁.reg .rsp = some (.ptr 0 0) ∧
    ∀ w ∈ S₁.mem, w.r = 0 ∧ w.off + w.n ≤ L

/-- A block that writes region `r` below `L`, keeping RSP and the free registers. -/
abbrev WritesBelow (S₀ S₁ : SState) (r L : Nat) : Prop :=
  keepsRegs S₀ S₁ (.rsp :: freeRegs slots) = true ∧ ∀ w ∈ S₁.mem, w.r = r ∧ w.off + w.n ≤ L


end

set_option Elab.async false

sym_block run_b0a := exec b0a entryS
sym_block run_b0b := exec b0b (gotMidS 848 "memset")
sym_block run_b1 := exec b1 regsS
sym_block run_b2 := exec b2 regsS
sym_block run_b3 := exec b3 regsS
sym_block run_b4 := exec b4 (midS 848)
sym_block run_b5 := exec b5 vecS
sym_block run_b6 := exec b6 regsS
sym_block run_b7 := exec b7 regsS
sym_block run_b8 := exec b8 tailS
sym_block run_b9 := exec b9 (midS 848)
sym_block run_b10 := exec b10 (midS 848)
sym_block run_b11 := exec b11 (midS 848)
sym_block run_b12 := exec b12 (midS 848)
sym_block run_b13a := exec b13a stS
sym_block run_b13b := exec b13b (midS 848)
sym_block run_b14 := exec b14 (midS 848)
sym_block run_b15 := exec b15 stS
sym_block run_b16a := exec b16a rootS
sym_block run_b16b := exec b16b (midS 848)
sym_block run_b17 := exec b17 pushS
sym_block run_b18 := exec b18 (gotMidS 848 "memcpy")
sym_block run_b19a := exec b19a outS
sym_block run_b19b := exec b19b (midS 848)

public theorem b0a_entry : (∀ p ∈ slots, p.1 + 8 ≤ 848 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b0a entryS).mem = some (.reg p.2, i)) ∧
    (∀ r ∈ freeRegs slots, (after b0a entryS).reg r = some (.reg r)) ∧
    (∀ w ∈ (after b0a entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 848) ∧
    (after b0a entryS).reg .rsp = some (.ptr 0 8) ∧
    (after b0a entryS).reg .rbx = some (.reg .rsi) ∧
    (∀ i < 8, findWrite 0 (8 + i) (after b0a entryS).mem = some (.reg .rdi, i)) := by
  decide +kernel

public theorem b0b_call : CallsBelow (gotMidS 848 "memset") (after b0b (gotMidS 848 "memset")) 8 := by decide +kernel
public theorem b1_keeps : keepsAll regsS (after b1 regsS) (freeRegs slots) = true := by
  decide +kernel
public theorem b2_keeps : keepsAll regsS (after b2 regsS) (freeRegs slots) = true := by
  decide +kernel
public theorem b3_keeps : keepsAll regsS (after b3 regsS) (freeRegs slots) = true := by
  decide +kernel
public theorem b4_keeps : keepsAll (midS 848) (after b4 (midS 848)) (freeRegs slots) = true := by
  decide +kernel
public theorem b5_write : WritesBelow vecS (after b5 vecS) 0 64 ∧
    (∀ k < 8, ∀ i < 8, findWrite 0 (8 * k + i) (after b5 vecS).mem =
      some (.bin .shl .W64 (.lit (2 ^ (k + 1))) (.un .trunc .W32 (.reg .rdx)), i)) := by
  decide +kernel
public theorem b6_keeps : keepsAll regsS (after b6 regsS) (freeRegs slots) = true := by
  decide +kernel
public theorem b7_keeps : keepsAll regsS (after b7 regsS) (freeRegs slots) = true := by
  decide +kernel
public theorem b8_write : WritesBelow tailS (after b8 tailS) 0 8 ∧
    (∀ i < 8, findWrite 0 (0 + i) (after b8 tailS).mem = some (.bin .shl .W64 (.lit 2)
      (.un .trunc .W32 (.bin .add .W64 (.reg .rdx) (.reg .rsi))), i)) := by
  decide +kernel
public theorem b9_call : CallsBelow (midS 848) (after b9 (midS 848)) 552 ∧
    (∀ w ∈ (after b9 (midS 848)).mem, w.off + w.n ≤ 8 ∨ (48 ≤ w.off ∧ w.off + w.n ≤ 56) ∨
      72 ≤ w.off) := by
  decide +kernel
public theorem b10_write : WritesBelow (midS 848) (after b10 (midS 848)) 0 72 ∧
    (∀ w ∈ (after b10 (midS 848)).mem, 56 ≤ w.off) ∧
    (∀ i < 8, findWrite 0 (56 + i) (after b10 (midS 848)).mem = some (.lit 1, i)) ∧
    (∀ i < 8, findWrite 0 (64 + i) (after b10 (midS 848)).mem = some (.reg .rax, i)) := by
  decide +kernel
public theorem b11_write : WritesBelow (midS 848) (after b11 (midS 848)) 0 32 ∧
    (∀ w ∈ (after b11 (midS 848)).mem, 16 ≤ w.off) ∧
    (∀ i < 8, findWrite 0 (24 + i) (after b11 (midS 848)).mem = some (.reg .rbx, i)) ∧
    (∀ i < 8, findWrite 0 (16 + i) (after b11 (midS 848)).mem = some (mu8S, i)) := by
  decide +kernel
public theorem b12_write : WritesBelow (midS 848) (after b12 (midS 848)) 0 48 ∧
    (∀ w ∈ (after b12 (midS 848)).mem, 32 ≤ w.off) ∧
    (∀ i < 8, findWrite 0 (32 + i) (after b12 (midS 848)).mem = some (.reg .r13, i)) ∧
    (∀ i < 8, findWrite 0 (40 + i) (after b12 (midS 848)).mem = some (.reg .r12, i)) := by
  decide +kernel
public theorem b13a_keeps : keepsAll stS (after b13a stS) (freeRegs slots) = true := by
  decide +kernel
public theorem b13b_call : CallsBelow (midS 848) (after b13b (midS 848)) 8 := by decide +kernel
public theorem b14_call : CallsBelow (midS 848) (after b14 (midS 848)) 8 := by decide +kernel
public theorem b15_write : WritesBelow stS (after b15 stS) 0 8 ∧
    (∀ i < 8, findWrite 0 (0 + i) (after b15 stS).mem =
      some (.bin .xor .W64 (.reg .rax) (.reg .r13), i)) := by
  decide +kernel
public theorem b16a_keeps : keepsAll rootS (after b16a rootS) (freeRegs slots) = true := by
  decide +kernel
public theorem b16b_call : CallsBelow (midS 848) (after b16b (midS 848)) 8 := by decide +kernel
public theorem b17_write : WritesBelow pushS (after b17 pushS) 1 16 ∧
    (∀ i < 8, findWrite 1 (0 + i) (after b17 pushS).mem = some (.reg .r15, i)) ∧
    (∀ i < 8, findWrite 1 (8 + i) (after b17 pushS).mem = some (.reg .rax, i)) := by
  decide +kernel
public theorem b18_call : CallsBelow (gotMidS 848 "memcpy") (after b18 (gotMidS 848 "memcpy")) 56 ∧
    (∀ w ∈ (after b18 (gotMidS 848 "memcpy")).mem, w.off + w.n ≤ 8 ∨ 48 ≤ w.off) ∧
    (∀ i < 8, findWrite 0 (48 + i) (after b18 (gotMidS 848 "memcpy")).mem = some (.reg .r12, i)) := by
  decide +kernel
public theorem b19a_write : WritesBelow outS (after b19a outS) 0 8 ∧
    (∀ i < 8, findWrite 0 (0 + i) (after b19a outS).mem = some (.lit 1, i)) := by
  decide +kernel
public theorem b19b_restores : restores slots 848 (after b19b (midS 848)) = true ∧
    (after b19b (midS 848)).mem = [] := by
  decide +kernel

public theorem slots_ok : ∀ p ∈ slots, 800 ≤ p.1 ∧ p.1 + 8 ≤ 848 := by decide

end NativeRustcVmX64.Whir.SubspaceTable
