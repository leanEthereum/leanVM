module

public import NativeRustcVmX64.Sumcheck.Common
public import Bridge.NativeRustcVmX64.Code.Vm.AccumulateSide
public import Bridge.NativeRustcVmX64.Code.Vm.Names
import NativeRustcVm.Bus.Rep

/-!
# `accumulate_side`'s symbolic states (x86-64)

Region 0 contains the 288-byte frame and caller return address. The six saved registers
start at offset 240; RSP is at offset 8 between calls. Stack arguments and other read-only
inputs may alias each other, but not the frame. The final output may alias read-only inputs,
so `b26` is split between reading the tree value and writing the result.
-/

namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.AccumulateSide
open NativeRustcVm.Bus (busLayoutBytes)

@[expose] public section

/-- The frame's bytes, including the slot for the next callee's return address. -/
abbrev F : Nat := 288

def slots : Slots :=
  [(280, .rbp), (272, .r15), (264, .r14), (256, .r13), (248, .r12), (240, .rbx)]

def argAliases : List (Sym × Nat × Int) :=
  (List.range 10).map fun i ↦ (.ptr 0 ((296 + 8 * i : Nat) : Int), 1, ((8 * i : Nat) : Int))

abbrev slA : Sym := .load 1 8 8

def b26a : List Directive := b26.take 14
def b26b : List Directive := b26.drop 14

/-- A word addressed relative to the body RSP, eight bytes above the frame base. -/
abbrev Lw (o : Nat) : Sym := .load 0 (o + 8) 8
abbrev Rg (r : Reg64) : Sym := .reg r

def entryS : SState :=
  { init [296, 80, lit% busLayoutBytes] [(.rsp, .ptr 0 288)] [] [] (argAliases ++ [(slA, 2, 0)])
    with roRegions := [1, 2] }

def fS : SState := init [296] [(.rsp, .ptr 0 8)]

/-- Read-only regions following the frame. -/
def inS (sizes : List Nat) (aliases : List (Sym × Nat × Int) := [])
    (labels : List (Label × Nat) := []) (bounds : List (Sym × Nat) := []) : SState :=
  { init (296 :: sizes) [(.rsp, .ptr 0 8)] labels bounds aliases
    with roRegions := List.range' 1 sizes.length }

def aS : SState := inS [80] argAliases
def betaS : SState := inS [80, 24] (argAliases ++ [(.load 1 48 8, 2, 0)])
def slS : SState := inS [80, lit% busLayoutBytes] (argAliases ++ [(slA, 2, 0)])
def knownS : SState :=
  inS [80, 16, 24] (argAliases ++
    [(.bin .add .W64 (Rg .r15) (Rg .r13), 2, 0), (Rg .r14, 3, 16)])
def onesS : SState := inS [80, 16] (argAliases ++ [(Rg .r15, 2, 0)])
def placeS : SState :=
  inS [80, 104] (argAliases ++ [(.bin .add .W64 slA (Rg .r15), 2, 0)])
def blockS : SState :=
  inS [16] [(.bin .add .W64 (Lw 144) (Rg .r15), 1, 0)]
def tupleS : SState :=
  inS [80, 16] (argAliases ++ [(.bin .add .W64 (Lw 144) (Rg .r15), 2, 0)])
/-- The byte offset of table `r14`'s entry in `TABLES`. -/
def tableOff : Sym := .bin .shl .W64 (Rg .r14) (.lit 5)
def tableS : SState :=
  inS [192, 8] [(Lw 72, 2, 0)] [(NativeRustcVmX64.itemLabel .tables, 1)] [(tableOff, 161)]
def padS : SState :=
  inS [80, 128] (argAliases ++ [(.load 1 0 8, 2, 0)]) [] [(Rg .r14, 6)]
def treeS : SState := inS [80, 24] (argAliases ++ [(.load 1 72 8, 2, 0)])
def outS : SState := init [296, 32] [(.rsp, .ptr 0 8)] [] [] [(Lw 128, 1, 0)]

end

end NativeRustcVmX64.Bus.AccumulateSide
