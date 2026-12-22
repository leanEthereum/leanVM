module

public import ProverX64V3Clmul.BitFold.TabVal
public meta import ProverX64V3Clmul.BitFold.TabVal
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.Cfg.EdgeFast

/-!
# `BitFold::new`, x86v3clmul: the subset-sum loop

- `zeroed_step`: after `memset`, the loop's first entry, `v = 1`: the weights of chunk `j` become
  region 5, table `j`'s place in the block region 6;
- `tab_step`: an entry `v` of the loop, to the next one, or, after entry 255, `memcpy` of the stack
  table into the block, at `copied` with tables `0` to `j`.
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Mle
open ProverAsm.Statement.Commit (off)
open LeanVM.Parameters
open ProverX64V3Clmul.Field.BitFoldNew (code)

set_option Elab.async false

@[expose] public section

sym_walk wZeroed := run code (jumpTable code) cuts zeroed.i zeroed.S

sym_walk wTab := run code (jumpTable code) cuts tab.i tab.S

/-- Table `j`'s place in the block: `T + 6216 j`. -/
def tabAt : Sym := .bin .add .W64 (.var 21) (.bin .mul .W64 (.var 23) (.lit 6216))

/-- The loop's entry: `v = 1`, table `j`'s place. -/
def σT0 : List (Nat × Sym) := [(25, tabAt), (40, .lit 1)]

/-- The loop's step: `v + 1`. -/
def σTT : List (Nat × Sym) := [(40, .bin .add .W64 (.var 40) (.lit 1))]

/-- `memcpy`'s range: table `j` in the block. -/
def climC : List (Nat × Nat × Nat) := [(6, 0, 6216)]

/-- A leaf writes `slotSym` on the first 256 entries of the stack table. -/
def slotsOk (S : SState) : Bool :=
  (List.range 256).all fun k ↦ (List.range 3).all fun q ↦ (List.range 8).all fun i ↦
    findWrite 0 (184 + 24 * k + 8 * q + i) S.mem == some (slotSym k q, i)

/-- A leaf writes nothing on the last three entries of the stack table. -/
def noneOk (S : SState) : Bool := (List.range 72).all fun o ↦ findWrite 0 (6328 + o) S.mem == none

end

public theorem slots_of_ok {S : SState} (h : slotsOk S = true) : ∀ k < 256, ∀ q < 3, ∀ i < 8,
    findWrite 0 (184 + 24 * k + 8 * q + i) S.mem = some (slotSym k q, i) := by
  intro k hk q hq i hi
  simp only [slotsOk, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h k hk q hq i hi

public theorem none_of_ok {S : SState} (h : noneOk S = true) : ∀ o < 72,
    findWrite 0 (6328 + o) S.mem = none := by
  intro o ho
  simp only [noneOk, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h o ho

public theorem ok_zeroed :
    edgeOkF 18 σT0 zeroed tab 5 wZeroed.S0 [] = true ∧
    (zeroed.dirty ++ []).all (covered σT0 [] zeroed tab) = true ∧ wZeroed.S0.mem = [] := by
  heavy_decide

public theorem ok_tab :
    edgeOkF 18 σTT tab tab 7 wTab.S0 lim0 = true ∧
    (tab.dirty ++ lim0).all (covered σTT [] tab tab) = true ∧ writesWithin wTab.S0 lim0 = true ∧
    slotsOk wTab.S0 = true ∧ noneOk wTab.S0 = true ∧ slotsOk wTab.S1 = true ∧ noneOk wTab.S1 = true ∧
    callOk2 [] [] [] tab copied 5 wTab.S1 lim0 climC [] = true ∧
    ([(0, 0, 6560)] ++ lim0).all (covered [] [] tab copied) = true ∧
    writesWithin wTab.S1 lim0 = true ∧
    wTab.S1.reg .rsp = some (.ptr 0 0) ∧ wTab.S1.reg .rdi = some tabAt ∧
    wTab.S1.reg .rsi = some (.ptr 0 184) ∧ wTab.S1.reg .rdx = some (.lit 6216) := by
  heavy_decide

end ProverX64V3Clmul.BitFold
