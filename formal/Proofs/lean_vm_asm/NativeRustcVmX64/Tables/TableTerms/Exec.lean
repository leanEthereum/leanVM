module

public import NativeRustcVmX64.Tables.TableTerms.Body
public import Bridge.NativeRustcVmX64.Code.Vm.TableTerms
public import Bridge.NativeRustcVmX64.Code.Vm.BufEW30Extend.Names
public import Bridge.NativeRustcVmX64.Code.Vm.ConstraintsW.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Dot.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Evaluate.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalars.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.TableTerms

/-!
# Symbolic blocks of x86-64 `table_terms`

Region 0 contains the 384-byte frame and caller return address. In the body RSP is at offset
8, with a callee's return address at 0. The output is at 40, the walks (the evaluations' entry,
the weight, the height) at 56–80, the powers, the point and the transcript at 80–120; the saved
table cursor, counts and running sum occupy 120–168, and offset 48 holds the current entry's
values, then the forms' pointer. The three-limb intermediates begin at 16 (reusable call
result), 168 (constraint dot), 192 (combined dot), 216 (constraints), and 264 (form
evaluations). The saved registers start at 336. Other symbolic regions describe only the memory
addressed by each block.
-/

namespace NativeRustcVmX64.Tables.TableTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TableTerms
open NativeRustcVmX64.Transcript NativeRustcVmX64.Tables.Body

@[expose] public section

def slots : Slots := [(376, .rbp), (368, .r15), (360, .r14), (352, .r13), (344, .r12), (336, .rbx)]

abbrev tablesL : Label := NativeRustcVmX64.itemLabel .tables

def cAl : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)

def sF : SState := init [392] [(.rsp, .ptr 0 8)]

def entryS : SState := init [392, 32] [(.rsp, .ptr 0 384)] [] []
  [(.ptr 0 392, 1, 0), (.ptr 0 400, 1, 8), (.ptr 0 408, 1, 16), (.ptr 0 416, 1, 24)]

/-- Table `i`'s `TABLES` entry, at R14 + R15 less `16`. -/
def tabS : SState :=
  init [392, 40] [(.rsp, .ptr 0 8)] [] [] [(.bin .add .W64 (.reg .r14) (.reg .r15), 1, 16)]

/-- Table `i`'s evaluations' entry, its address the frame's word `56`. -/
def evS : SState := init [392, 4024] [(.rsp, .ptr 0 8)] [] [] [(.load 0 56 8, 1, 0)]

/-- Table `i`'s three forms, RBP past the first two and the third's length. -/
def formS : SState := init [392, 23736] [(.rsp, .ptr 0 8)] [] [] [(.reg .rbp, 1, 15832)]

/-- R12 at the frame's form evaluations. -/
def formDotS : SState := init [392] [(.rsp, .ptr 0 8)] [] [] [(.reg .r12, 0, 288)]

/-- Table `i`'s height at R12, its evaluations' entry at R14. -/
def ptS : SState := init [392, 8, 8] [(.rsp, .ptr 0 8)] [] [] [(.reg .r12, 1, 0), (.reg .r14, 2, 0)]

def outS : SState := init [392, 32] [(.rsp, .ptr 0 8)] [] [] [(.load 0 40 8, 1, 0)]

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
sym_part part4 := exec b4 tabS
sym_part part5 := exec b5 sF
sym_part part6 := exec b6 formS
sym_part part7 := exec b7 formS
sym_part part8 := exec b8 formS
sym_part part9 := exec b9 formDotS
sym_part part10 := exec b10 sF
sym_part part11 := exec b11 ptS
sym_part part12 := exec b12 sF
sym_part part13 := exec b13 sF
sym_part part14 := exec b14 outS
sym_part part15 := exec b15 outS
sym_part part16 := exec b16 sF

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

theorem exit_b4 : exec b4 tabS = some (S4, X4) := part4.run

def S5 : SState := literal_part part5.out

def X5 : Exit := literal_part part5.exit

theorem exit_b5 : exec b5 sF = some (S5, X5) := part5.run

def S6 : SState := literal_part part6.out

def X6 : Exit := literal_part part6.exit

theorem exit_b6 : exec b6 formS = some (S6, X6) := part6.run

def S7 : SState := literal_part part7.out

def X7 : Exit := literal_part part7.exit

theorem exit_b7 : exec b7 formS = some (S7, X7) := part7.run

def S8 : SState := literal_part part8.out

def X8 : Exit := literal_part part8.exit

theorem exit_b8 : exec b8 formS = some (S8, X8) := part8.run

def S9 : SState := literal_part part9.out

def X9 : Exit := literal_part part9.exit

theorem exit_b9 : exec b9 formDotS = some (S9, X9) := part9.run

def S10 : SState := literal_part part10.out

def X10 : Exit := literal_part part10.exit

theorem exit_b10 : exec b10 sF = some (S10, X10) := part10.run

def S11 : SState := literal_part part11.out

def X11 : Exit := literal_part part11.exit

theorem exit_b11 : exec b11 ptS = some (S11, X11) := part11.run

def S12 : SState := literal_part part12.out

def X12 : Exit := literal_part part12.exit

theorem exit_b12 : exec b12 sF = some (S12, X12) := part12.run

def S13 : SState := literal_part part13.out

def X13 : Exit := literal_part part13.exit

theorem exit_b13 : exec b13 sF = some (S13, X13) := part13.run

def S14 : SState := literal_part part14.out

def X14 : Exit := literal_part part14.exit

theorem exit_b14 : exec b14 outS = some (S14, X14) := part14.run

def S15 : SState := literal_part part15.out

def X15 : Exit := literal_part part15.exit

theorem exit_b15 : exec b15 outS = some (S15, X15) := part15.run

def S16 : SState := literal_part part16.out

def X16 : Exit := literal_part part16.exit

theorem exit_b16 : exec b16 sF = some (S16, X16) := part16.run

end

end NativeRustcVmX64.Tables.TableTerms
