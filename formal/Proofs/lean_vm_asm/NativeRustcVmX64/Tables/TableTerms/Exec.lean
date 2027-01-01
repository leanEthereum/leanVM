module

public import NativeRustcVmX64.Tables.TableTerms.Body
public import Bridge.NativeRustcVmX64.Code.Vm.TableTerms
public import Bridge.NativeRustcVmX64.Code.Vm.BufEW30Extend.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Dot.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Evaluate.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalars.Names
import NativeRustcVm.Tables.Rep
public meta import Bridge.NativeRustcVmX64.Code.Vm.TableTerms
public meta import NativeRustcVmX64.Rodata

/-!
# Symbolic blocks of x86-64 `table_terms`

Region 0 contains the 272-byte frame and caller return address. In the body RSP is at offset
8, with a callee's return address at 0. The output is at 8, the reusable call result at 16, the
walks of the weights and the heights at 40 and 48, the form powers, the point, its length and the
transcript at 56, 64, 72 and 80, the forms' pointer at 88. The running sum is at 96, 112 and 120,
with the `TABLES` offset at 104; the weighted product at 128 and the three form values from 152.
The saved registers start at 224. Other symbolic regions describe only the memory addressed by each block.
-/

namespace NativeRustcVmX64.Tables.TableTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TableTerms
open NativeRustcVmX64.Transcript NativeRustcVmX64.Tables.Body
open NativeRustcVm.Layout (formBufBytes)
open NativeRustcVm.Tables (tableEvalBytes)

@[expose] public section

def slots : Slots := [(264, .rbp), (256, .r15), (248, .r14), (240, .r13), (232, .r12), (224, .rbx)]

abbrev tablesL : Label := NativeRustcVmX64.itemLabel .tables

def cAl : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)

def sF : SState := init [280] [(.rsp, .ptr 0 8)]

def entryS : SState := init [280, 24] [(.rsp, .ptr 0 272)] [] []
  [(.ptr 0 280, 1, 0), (.ptr 0 288, 1, 8), (.ptr 0 296, 1, 16)]

/-- Table `i`'s `TABLES` entry, at RSI past `TABLES`. -/
def tabS : SState :=
  init [280, 32] [(.rsp, .ptr 0 8)] [] [] [(.bin .add .W64 (.reg .rsi) (.label tablesL), 1, 0)]

/-- Table `i`'s evaluations' entry, at R13. -/
def evS : SState := init [280, lit% tableEvalBytes] [(.rsp, .ptr 0 8)] [] [] [(.reg .r13, 1, 0)]

/-- Table `i`'s three forms, RBX past the first two and the third's length. -/
def formS : SState := init [280, lit% (3 * formBufBytes)] [(.rsp, .ptr 0 8)] [] []
    [(.reg .rbx, 1, lit% (2 * formBufBytes + 8))]

/-- RBX at the frame's second form value. -/
def valS : SState := init [280] [(.rsp, .ptr 0 8)] [] [] [(.reg .rbx, 0, 176)]

/-- Table `i`'s height at the frame's word `48`, its evaluations' entry at R13. -/
def ptS : SState :=
  init [280, 8, 8] [(.rsp, .ptr 0 8)] [] [] [(.load 0 48 8, 1, 0), (.reg .r13, 2, 0)]

def outS : SState := init [280, 32] [(.rsp, .ptr 0 8)] [] [] [(.load 0 8 8, 1, 0)]

def missO (Sy : SState) (os : List Nat) : Bool :=
  os.all fun o ↦ Sy.mem.all fun w ↦ w.r != 0 || decide (w.off + w.n ≤ o) || decide (o + 8 ≤ w.off)

def missR (Sy : SState) (lo hi : Nat) : Bool :=
  Sy.mem.all fun w ↦ w.r != 0 || decide (w.off + w.n ≤ lo) || decide (hi ≤ w.off)

abbrev csR : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

end

set_option Elab.async false

-- Copy the kernel-checked literal into an exposed definition so certificates in callers can
-- reduce it without rerunning the symbolic executor.
open Lean Elab Term in
elab "literal_part " id:ident : term => withoutExporting do
  let t ← elabTerm id none
  let some v := (← getConstInfo t.constName!).value? | throwError "not a symbolic part"
  pure v

sym_part part0 := exec b0 entryS
sym_part part1 := exec b1 tabS
sym_part part2 := exec b2 evS
sym_part part3 := exec b3 sF
sym_part part4 := exec b4 formS
sym_part part5 := exec b5 formS
sym_part part6 := exec b6 formS
sym_part part7 := exec b7 valS
sym_part part8 := exec b8 sF
sym_part part9 := exec b9 ptS
sym_part part10 := exec b10 sF
sym_part part11 := exec b11 sF
sym_part part12 := exec b12 outS
sym_part part13 := exec b13 outS
sym_part part14 := exec b14 sF

@[expose] public section

def S0 : SState := literal_part part0.out

def X0 : Exit := literal_part part0.exit

theorem exit_b0 : exec b0 entryS = some (S0, X0) := part0.run

def S1 : SState := literal_part part1.out

def X1 : Exit := literal_part part1.exit

theorem exit_b1 : exec b1 tabS = some (S1, X1) := part1.run

def S2 : SState := literal_part part2.out

def X2 : Exit := literal_part part2.exit

theorem exit_b2 : exec b2 evS = some (S2, X2) := part2.run

def S3 : SState := literal_part part3.out

def X3 : Exit := literal_part part3.exit

theorem exit_b3 : exec b3 sF = some (S3, X3) := part3.run

def S4 : SState := literal_part part4.out

def X4 : Exit := literal_part part4.exit

theorem exit_b4 : exec b4 formS = some (S4, X4) := part4.run

def S5 : SState := literal_part part5.out

def X5 : Exit := literal_part part5.exit

theorem exit_b5 : exec b5 formS = some (S5, X5) := part5.run

def S6 : SState := literal_part part6.out

def X6 : Exit := literal_part part6.exit

theorem exit_b6 : exec b6 formS = some (S6, X6) := part6.run

def S7 : SState := literal_part part7.out

def X7 : Exit := literal_part part7.exit

theorem exit_b7 : exec b7 valS = some (S7, X7) := part7.run

def S8 : SState := literal_part part8.out

def X8 : Exit := literal_part part8.exit

theorem exit_b8 : exec b8 sF = some (S8, X8) := part8.run

def S9 : SState := literal_part part9.out

def X9 : Exit := literal_part part9.exit

theorem exit_b9 : exec b9 ptS = some (S9, X9) := part9.run

def S10 : SState := literal_part part10.out

def X10 : Exit := literal_part part10.exit

theorem exit_b10 : exec b10 sF = some (S10, X10) := part10.run

def S11 : SState := literal_part part11.out

def X11 : Exit := literal_part part11.exit

theorem exit_b11 : exec b11 sF = some (S11, X11) := part11.run

def S12 : SState := literal_part part12.out

def X12 : Exit := literal_part part12.exit

theorem exit_b12 : exec b12 outS = some (S12, X12) := part12.run

def S13 : SState := literal_part part13.out

def X13 : Exit := literal_part part13.exit

theorem exit_b13 : exec b13 outS = some (S13, X13) := part13.run

def S14 : SState := literal_part part14.out

def X14 : Exit := literal_part part14.exit

theorem exit_b14 : exec b14 sF = some (S14, X14) := part14.run

end

end NativeRustcVmX64.Tables.TableTerms
