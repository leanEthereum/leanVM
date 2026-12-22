module

public import ProverX64V3Clmul.BitFold.Copied
public meta import ProverX64V3Clmul.BitFold.Copied
public meta import Elf.X64.Sym.WalkCmd

/-!
# `BitFold::new`, x86v3clmul: the walks of the nibble tables

The walks from `tabDone` (the second `malloc`), `alloc2` and `nib` (an entry of the nibble tables),
and the checks of their leaves against the cuts.
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Field.BitFoldNew (code)

set_option Elab.async false

@[expose] public section

sym_walk wTabDone := run code (jumpTable code) cuts tabDone.i tabDone.S

sym_walk wAlloc2 := run code (jumpTable code) cuts alloc2.i alloc2.S

sym_walk wNib := run code (jumpTable code) cuts nib.i nib.S

/-- `192 len`, the nibble block's bytes. -/
def nibsSym : Sym :=
  .bin .add .W64 (.bin .shl .W64 (.var 3) (.lit 6))
    (.bin .mul .W64 (.bin .shl .W64 (.var 3) (.lit 6)) (.lit 2))

/-- `3 x`, as `leaq (%x,%x,2)`. -/
def x3' (x : Sym) : Sym := .bin .add .W64 x (.bin .mul .W64 x (.lit 2))

/-- The nibble loop's entry: chunk 0, entry 0, the vector's capacity `3 len`, the weights' end. -/
def σN0 : List (Nat × Sym) :=
  [(24, .var 4), (28, .lit 0), (29, .var 26), (30, .lit 0), (32, .bin .add .W64 (.lit 192) (.var 4)),
    (34, x3' (.var 3)), (35, .bin .add .W64 (.var 4) (.bin .shl .W64 (x3' (.var 22)) (.lit 6)))]

/-- The next entry `e + 1`. -/
def e1 : Sym := .bin .add .W64 (.var 28) (.lit 1)

/-- Entry `e + 1`'s place in the nibble block. -/
def nibAt1 : Sym := mkAdd64 (.var 26) (mkBin .shl .W64 e1 (.lit 6))

/-- The next output byte of the chunk. -/
def σNo : List (Nat × Sym) := [(28, e1), (29, nibAt1), (30, .bin .add .W64 (.var 30) (.lit 1))]

/-- The next chunk. -/
def σNj : List (Nat × Sym) :=
  [(24, .var 32), (28, e1), (29, nibAt1), (30, .lit 0), (32, .bin .add .W64 (.lit 192) (.var 32))]

/-- The return's ranges: the frame, the result, the entry. -/
def limR : List (Nat × Nat × Nat) := [(0, 0, 6560), (1, 0, 56), (6, 0, 64)]

/-- The result's words at the return: `n_chunks`, the tables' block, `n_chunks`, the nibble
vector's capacity, block and length, `n_chunks`. -/
def outWords : List (Nat × Sym) :=
  [(0, .var 22), (8, .var 21), (16, .var 22), (24, .var 34), (32, .var 26), (40, e1), (48, .var 22)]

/-- The leaf writes byte `i` of table `h` of the entry as `laneSym`. -/
def nibsOk (S : SState) : Bool :=
  (List.range 8).all fun q ↦ (List.range 8).all fun i ↦
    findWrite 6 (8 * q + i) S.mem == some (laneSym (4 * (q / 4)) (q % 4), i)

end

public theorem nibs_of_ok {S : SState} (h : nibsOk S = true) : ∀ q < 8, ∀ i < 8,
    findWrite 6 (8 * q + i) S.mem = some (laneSym (4 * (q / 4)) (q % 4), i) := by
  intro q hq i hi
  simp only [nibsOk, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h q hq i hi

public theorem ok_tabDone :
    callOk2 [] [(.rax, 26)] [] tabDone alloc2 5 wTabDone.S1 lim0 [] [] = true ∧
    (tabDone.dirty ++ lim0 ++ []).all (covered [] (exOf [(.rax, 26)] []) tabDone alloc2) = true ∧
    writesWithin wTabDone.S1 lim0 = true ∧
    wTabDone.S1.reg .rsp = some (.ptr 0 0) ∧ wTabDone.S1.reg .rdi = some nibsSym := by
  heavy_decide

public theorem ok_alloc2 :
    wAlloc2.S0.reg .rsp = some (.ptr 0 8) ∧
    edgeOkF 18 σN0 alloc2 nib 5 wAlloc2.S1 lim0 = true ∧
    (alloc2.dirty ++ lim0).all (covered σN0 [] alloc2 nib) = true ∧
    writesWithin wAlloc2.S1 lim0 = true := by
  heavy_decide

public theorem ok_nib :
    exitOk frameSize nib.toCut wNib.S0 (.var 16) limR = true ∧ nibsOk wNib.S0 = true ∧
    edgeOkF 18 σNj nib nib 5 wNib.S1 [(0, 0, 6560), (6, 0, 64)] = true ∧
    [(0, 0, 6560)].all (covered σNj [] nib nib) = true ∧
    nibsOk wNib.S1 = true ∧
    edgeOkF 18 σNo nib nib 6 wNib.S2 [(0, 0, 6560), (6, 0, 64)] = true ∧
    [(0, 0, 6560)].all (covered σNo [] nib nib) = true ∧
    nibsOk wNib.S2 = true ∧ writesWithin wNib.S0 limR = true ∧
    writesWithin wNib.S1 [(0, 0, 6560), (6, 0, 64)] = true ∧
    writesWithin wNib.S2 [(0, 0, 6560), (6, 0, 64)] = true ∧
    (∀ q ∈ outWords, ∀ i < 8, findWrite 1 (q.1 + i) wNib.S0.mem = some (q.2, i)) := by
  heavy_decide

end ProverX64V3Clmul.BitFold
