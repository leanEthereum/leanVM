module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Cuts
public import ProverAsm.Bus.X64.LayoutOf.Body.CutsB
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Witness.LayoutLayoutOf
public meta import ProverAsm.Bus.X64.LayoutOf.Tail.Cuts
public meta import ProverAsm.Bus.X64.LayoutOf.Body.CutsB
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Witness.LayoutLayoutOf
import ProverAsm.Heavy

/-!
# `layout_of`, directives 305 to 432: the tables' tuples as coordinates, the cuts

The first call of `tables()`, the loop that makes the coordinates of each table's pushes and pulls (`.LBB327_31`), and
the drop of the tables.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Bus.X64.LayoutOf.Body (veW)
open ProverAsm.Bus.X64.LayoutOf.Fn (edgeCk callCk)

set_option Elab.async false

@[expose] public section

abbrev J := jumpTable code

/-- Two slots of 16 bytes, aligned. -/
def bdA : List (Sym × Nat) := [alignFactAt 0 248 16, alignFactAt 0 488 16]

/-- The word at `o(%rsp)`. -/
def sp (o : Nat) (v : Sym) : Write := ⟨0, o + 8, 8, v⟩

/-- What the frame keeps up to the end: the row counts' address, the heights' buffer, `taus` (ghosts 70 to 75), the
sizes of the memory and of the bytecode, the sign bits for the filter. -/
def kW : List Write := [sp 320 (.ptr 2 0), sp 576 (.var 42), sp 768 (.var 70), sp 776 (.var 71), sp 784 (.var 72),
  sp 792 (.var 73), sp 800 (.var 74), sp 808 (.var 75), sp 528 (.var 3), sp 8 (.var 4)] ++
  Body.sgW

/-- `push` and `pull`: capacity, buffer, length. -/
def ppW (c p n c' p' n' : Sym) : List Write := veW 136 c p n ++ veW 160 c' p' n'

/-- The addresses of the six tables' vtables, by table. -/
def vtL : List Label := [".Lanon.fa7bb112913a791c48da4d7d7df50f96.256", ".Lanon.fa7bb112913a791c48da4d7d7df50f96.256",
  ".Lanon.fa7bb112913a791c48da4d7d7df50f96.258", ".Lanon.fa7bb112913a791c48da4d7d7df50f96.259",
  ".Lanon.fa7bb112913a791c48da4d7d7df50f96.260", ".Lanon.fa7bb112913a791c48da4d7d7df50f96.261"]

/-- The array of the six trait objects. -/
def trW : List Write := [sp 24 (.label (vtL.getD 0 "")), sp 40 (.label (vtL.getD 1 "")),
  sp 56 (.label (vtL.getD 2 "")),
  sp 72 (.label (vtL.getD 3 "")), sp 88 (.label (vtL.getD 4 "")), sp 104 (.label (vtL.getD 5 ""))]

/-- At 305: `push` and `pull` have the framework's blocks. -/
def c305 : Cut2 := mkT [] bdA 305 331 [] [] [] (kW ++ ppW (.var 43) (.var 44) (.lit 3) (.var 46) (.var 47) (.lit 3))

/-- What stays through this part. -/
def wsC : List Write := kW ++ ppW (.var 43) (.var 44) (.lit 3) (.var 46) (.var 47) (.lit 3) ++ trW ++
  veW 336 (.lit 0) (.lit 8) (.lit 0)

/-- After `tables()`: its `Vec<Table>` has capacity 90 and buffer 91. -/
def c331 : Cut2 := mkT [] bdA 331 340 [] [(.r14, .ptr 0 512)] [] (wsC ++ [sp 504 (.var 90), sp 512 (.var 91), sp 520
    (.var 92)])

/-- Its length known. -/
def k331 : Cut2 := mkT [] bdA 331 340 [] [(.r14, .ptr 0 512)] []
  (wsC ++ [sp 504 (.var 90), sp 512 (.var 91), sp 520 (.lit 6)])

/-- After the `malloc` of the six pairs. -/
def c340 : Cut2 := mkT [] bdA 340 2016 [] [(.rax, .var 93), (.rbx, .lit 6), (.r12, .var 91)] []
  (wsC ++ [sp 504 (.var 90)])

/-- What the loop keeps. -/
def wsL : List Write := wsC ++ [sp 504 (.var 90), sp 208 (.var 91), sp 648 (.lit 6), sp 656 (.var 93),
  sp 384 (.var 93)]

/-- The loop's head: ghost 97 tables are done; 98 is 88 bytes into the next table, 94 the place of its pair. -/
def c353 : Cut2 := mkT [] bdA 353 360 [] [(.rbp, .var 98), (.rbx, .var 94), (.r12, .var 97), (.r14, .lit 6),
  (.r15, .ptr 0 592), (.r13, .ptr 0 272)] [] wsL

/-- The table's flushes, 48 bytes from 48 bytes into it, and the pair's place open. -/
def rsC : List (Nat × Nat) := [(95, 48), (94, 48)]

def rgC : List (Reg64 × Sym) := [(.rbp, .ptr 8 40), (.rbx, .ptr 9 0), (.r12, .var 97), (.r14, .lit 6),
  (.r15, .ptr 0 592), (.r13, .ptr 0 272)]

/-- The flushes' two headers: ghosts 99 to 104. -/
def fw : List Write := [⟨8, 0, 8, .var 99⟩, ⟨8, 8, 8, .var 100⟩, ⟨8, 16, 8, .var 101⟩, ⟨8, 24, 8, .var 102⟩,
  ⟨8, 32, 8, .var 103⟩, ⟨8, 40, 8, .var 104⟩]

def o353 : Cut2 := mkT [] bdA 353 360 rsC rgC [] wsL
def p353 : Cut2 := mkT [] bdA 353 360 rsC rgC [] (wsL ++ fw)

/-- After the first call: the pushes. -/
def c360 : Cut2 := mkT [] bdA 360 366 rsC rgC [] (wsL ++ fw ++ veW 488 (.var 105) (.var 106) (.var 107))

/-- After the second: the pulls. -/
def c366 : Cut2 := mkT [] bdA 366 0 rsC rgC [] (wsL ++ fw ++
  veW 488 (.var 105) (.var 106) (.var 107) ++ veW 592 (.var 108) (.var 109) (.var 110))

/-- After the loop. -/
def c398 : Cut2 := mkT [] bdA 398 0 [] [(.rbx, .lit 6), (.r14, .ptr 0 512), (.r12, .var 91)] []
  (wsC ++ [sp 504 (.var 90), sp 384 (.var 93)])

/-- What the drops keep. -/
def wsD : List Write := wsC ++ [sp 504 (.var 90), sp 384 (.var 93), sp 176 (.lit 6)]

/-- The drop loop's head: ghost 95 is the next table, ghost 96 one more than the number of tables left. -/
def c403 : Cut2 := mkT [] bdA 403 409 [] [(.rdi, .var 95), (.rbx, .var 96), (.r14, .ptr 0 512), (.r12, .var 91)] [] wsD

/-- After the drop of one. -/
def c409 : Cut2 := mkT [] bdA 409 0 [] [(.r15, .bin .add .W64 (.var 95) (.lit 104)),
  (.rbx, .bin .sub .W64 (.var 96) (.lit 1)), (.r14, .ptr 0 512), (.r12, .var 91)] [] wsD

/-- All dropped. -/
def c411 : Cut2 := mkT [] bdA 411 416 [] [(.r14, .ptr 0 512), (.r12, .var 91)] [] wsD

/-- The buffer freed. -/
def c416 : Cut2 := mkT [] bdA 416 0 [] [(.r14, .ptr 0 512)] [] wsD

sym_walk w305 := run code J [] c305.i c305.S
sym_walk w331 := run code J [353] k331.i k331.S
sym_walk w340 := run code J [353] c340.i c340.S
sym_walk w353 := run code J [] p353.i p353.S
sym_walk w360 := run code J [] c360.i c360.S
sym_walk w366 := run code J [353, 398] c366.i c366.S
sym_walk w398 := run code J [403] c398.i c398.S
sym_walk w403 := run code J [411] c403.i c403.S
sym_walk w409 := run code J [403] c409.i c409.S
sym_walk w411 := run code J [416] c411.i c411.S
sym_walk w416 := run code J [442] c416.i c416.S

/-! ## The checks -/

theorem bAnd {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by simpa using h

/-- An edge between cuts with no constant and `p` regions kept. -/
def eCk (cs : List (Label × Nat)) (σs : List (Nat × Sym)) (A B : Cut2) (Sy : SState) (lim : List (Nat × Nat × Nat)) :
    Bool :=
  edgeOk2 σs A B (nbT cs) Sy lim && edgeCk 912 (nbT cs) [1] A B σs (nbT cs) lim

/-- A call. -/
def kCk (cs : List (Label × Nat)) (σs : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat))
    (A B : Cut2) (Sy : SState) (lim clim : List (Nat × Nat × Nat)) : Bool :=
  callOk2 σs res resM A B B.rs.length Sy lim clim [] && callCk 912 (nbT cs) [1] A B σs res resM Sy lim clim

def limF : List (Nat × Nat × Nat) := [(0, 0, 912)]

theorem ck305 : kCk [] [] [] [(0, 512, 90), (0, 520, 91), (0, 528, 92)] c305 c331 w305.S0 limF [(0, 512, 536)] = true :=
  by decide +kernel
theorem rg305 : w305.S0.reg .rdi = some (.ptr 0 512) := by decide +kernel
theorem ck331 : kCk [] [] [(.rax, 93)] [] k331 c340 w331.S0 limF [] = true := by decide +kernel
theorem rg331 : w331.S0.reg .rdi = some (.lit 288) := by decide +kernel
theorem rg340 : w340.S0.reg .rdi = some (.lit 8) := by decide +kernel
def σ340 : List (Nat × Sym) := [(94, .var 93), (97, .lit 0), (98, .bin .add .W64 (.var 91) (.lit 88))]
theorem ck340 : eCk [] σ340 c340 c353 w340.S1 limF = true := by decide +kernel
def σo : List (Nat × Sym) := [(95, .bin .sub .W64 (.var 98) (.lit 40))]
theorem cko : eCk [] σo c353 o353 c353.S [] = true := by decide +kernel
def σld : List (Nat × Sym) := [(99, .load 8 0 8), (100, .load 8 8 8), (101, .load 8 16 8), (102, .load 8 24 8),
  (103, .load 8 32 8), (104, .load 8 40 8)]
theorem ckld : eCk [] σld o353 o353 o353.S [] = true := by decide +kernel
theorem ck353 : kCk [] [] [] [(0, 488, 105), (0, 496, 106), (0, 504, 107)] p353 c360 w353.S0 limF
    [(0, 488, 512)] = true := by decide +kernel
theorem rg353 : w353.S0.reg .rdi = some (.ptr 0 488) ∧ w353.S0.reg .rsi = some (.var 100) := by decide +kernel
theorem ck360 : kCk [] [] [] [(0, 592, 108), (0, 600, 109), (0, 608, 110)] c360 c366 w360.S0 limF
    [(0, 592, 616)] = true := by decide +kernel
theorem rg360 : w360.S0.reg .rdi = some (.ptr 0 592) ∧ w360.S0.reg .rsi = some (.var 103) := by decide +kernel
def σ366 : List (Nat × Sym) := [(94, .ptr 9 48), (97, .bin .add .W64 (.var 97) (.lit 1)), (98, .ptr 8 144)]
def limP : List (Nat × Nat × Nat) := [(0, 0, 912), (9, 0, 48)]
theorem ck366a : eCk [] σ366 c366 c353 w366.S0 limP = true := by decide +kernel
/-- The pointer into the tables goes on after the last table too. -/
theorem ck366b : eCk [] σ366 c366 c398 w366.S1 limP = true := by decide +kernel
def pw : List Write := [⟨9, 0, 8, .var 105⟩, ⟨9, 8, 8, .var 106⟩, ⟨9, 16, 8, .var 107⟩, ⟨9, 24, 8, .var 108⟩,
  ⟨9, 32, 8, .var 109⟩, ⟨9, 40, 8, .var 110⟩]
theorem wd360 : fw.all (wordOk [] [] c360.toCut c360.toCut w360.S0) = true := by decide +kernel
theorem wd353 : fw.all (wordOk [] [] p353.toCut p353.toCut w353.S0) = true := by decide +kernel

theorem wdS360 : fw.all (wordOk [] [] c360.toCut c360.toCut c360.S) = true := by decide +kernel

theorem w366a : (pw ++ fw).all (wordOk [] [] c366.toCut c366.toCut w366.S0) = true := by decide +kernel
theorem w366b : (pw ++ fw).all (wordOk [] [] c366.toCut c366.toCut w366.S1) = true := by decide +kernel

def σ398 : List (Nat × Sym) := [(95, .var 91), (96, .lit 7)]
theorem ck398 : eCk [] σ398 c398 c403 w398.S0 limF = true := by decide +kernel
theorem ck403a : eCk [] [] c403 c411 w403.S0 limF = true := by decide +kernel
theorem ck403b : kCk [] [] [] [] c403 c409 w403.S1 limF [] = true := by decide +kernel
theorem rg403 : w403.S1.reg .rdi = some (.var 95) := by decide +kernel
def σ409 : List (Nat × Sym) := [(95, .bin .add .W64 (.var 95) (.lit 104)), (96, .bin .sub .W64 (.var 96) (.lit 1))]
theorem ck409 : eCk [] σ409 c409 c403 w409.S0 limF = true := by decide +kernel
theorem ck411 : kCk [] [] [] [] c411 c416 w411.S1 limF [] = true := by decide +kernel
theorem rg411 : w411.S1.reg .rdi = some (.var 91) := by decide +kernel

/-- The end of a slice of `n` elements of 24 bytes at `p`. -/
def endE (p n : Nat) : Sym := .bin .add .W64 (.var p) (.bin .mul .W64 (.bin .add .W64 (.var n)
  (.bin .mul .W64 (.var n) (.lit 2))) (.lit 8))

theorem ed353 : w353.S0.reg .rdx = some (endE 100 101) := by decide +kernel
theorem ed360 : w360.S0.reg .rdx = some (endE 103 104) := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.Tail
