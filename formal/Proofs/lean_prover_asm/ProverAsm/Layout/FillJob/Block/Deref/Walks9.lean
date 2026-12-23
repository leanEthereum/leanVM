module

public import ProverAsm.Layout.FillJob.Block.Deref.Walks
public import ProverAsm.Layout.FillJob.Block.Buf
public import ProverAsm.Layout.FillJob.Block.Reduce
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Rt
public meta import ProverAsm.Layout.FillJob.Block.Deref.Cuts

/-!
# `DEREF`'s block closure: the walks from site 9's value

`wG9`, `wR9`, `wLo9`: from site 9's value (its `gpow[x]` load, after `clmul`, its `TABLES[0][x]` load), the row's
fifteen values stored (`w9_stores`: `rowS` in the buffer's row `j`), then the end or the next row's head. Their
checks, every one `decide +kernel`, in this module with the walks; apart from `Block.Deref.Walks` so that each
module's kernel check fits its memory.
-/

namespace ProverAsm.Layout.FillJob.Block.Deref

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

sym_walk wG9 := run code (jumpTable code) cuts (gC 9).i (gC 9).S
sym_walk wR9 := run code (jumpTable code) cuts (rC 9).i (rC 9).S
sym_walk wLo9 := run code (jumpTable code) (loCuts 9) (loC 9).i (loC 9).S

/-- `wG9`'s leaf 1 to `loopC`. -/
def σG9_1 : List (Nat × Sym) := [(26, (.bin .add .W64 (.var 26) (.lit 1))), (27, (.var 27)), (36, (.var 36)), (24, (.bin .add .W64 (.load 4 8 8) (.bin .mul .W64 (.bin .add .W64 (.bin .shr .W64 (.bin .add .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.var 27)) (.lit 14)) (.bin .mul .W64 (.bin .shr .W64 (.bin .add .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.var 27)) (.lit 14)) (.lit 2))) (.lit 8))))]

theorem wG9_edges :
    (edgeOk2 σG9_1 (gC 9) loopC 6 wG9.S0 dirtyAll) = true := by
  decide +kernel

/-- `wR9`'s leaf 1 to `loopC`. -/
def σR9_1 : List (Nat × Sym) := [(26, (.bin .add .W64 (.var 26) (.lit 1))), (27, (.var 27)), (36, (.var 36)), (24, (.bin .add .W64 (.load 4 8 8) (.bin .mul .W64 (.bin .add .W64 (.bin .shr .W64 (.bin .add .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.var 27)) (.lit 14)) (.bin .mul .W64 (.bin .shr .W64 (.bin .add .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.var 27)) (.lit 14)) (.lit 2))) (.lit 8))))]

theorem wR9_edges :
    (edgeOk2 σR9_1 (rC 9) loopC 6 wR9.S0 dirtyAll) = true := by
  decide +kernel

/-- `wLo9`'s leaf 1 to `loopC`. -/
def σLo9_1 : List (Nat × Sym) := [(26, (.bin .add .W64 (.var 26) (.lit 1))), (27, (.var 27)), (36, (.var 36)), (24, (.bin .add .W64 (.load 4 8 8) (.bin .mul .W64 (.bin .add .W64 (.bin .shr .W64 (.bin .add .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.var 27)) (.lit 14)) (.bin .mul .W64 (.bin .shr .W64 (.bin .add .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.var 27)) (.lit 14)) (.lit 2))) (.lit 8))))]

theorem wLo9_edges :
    (edgeOk2 σLo9_1 (loC 9) loopC 6 wLo9.S0 dirtyAll) = true := by
  decide +kernel

theorem wG9_frame :
    (frameOk1 false wG9.S0) = true := by
  decide +kernel

theorem wR9_frame :
    (frameOk1 false wR9.S0) = true := by
  decide +kernel

theorem wLo9_frame :
    (frameOk1 false wLo9.S0) = true := by
  decide +kernel

/-! ### `wG9`'s stores, site 9's value the `gpow[x]` word: one kernel check per column -/

theorem wG9_stores_0 : ((List.range 32).all fun k =>
    Block.slotOk wG9.S0.mem 0 (336 + 256 * 0) (.var 26) ((rowS (.load 7 0 8)).getD 0 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_stores_1 : ((List.range 32).all fun k =>
    Block.slotOk wG9.S0.mem 0 (336 + 256 * 1) (.var 26) ((rowS (.load 7 0 8)).getD 1 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_stores_2 : ((List.range 32).all fun k =>
    Block.slotOk wG9.S0.mem 0 (336 + 256 * 2) (.var 26) ((rowS (.load 7 0 8)).getD 2 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_stores_3 : ((List.range 32).all fun k =>
    Block.slotOk wG9.S0.mem 0 (336 + 256 * 3) (.var 26) ((rowS (.load 7 0 8)).getD 3 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_stores_4 : ((List.range 32).all fun k =>
    Block.slotOk wG9.S0.mem 0 (336 + 256 * 4) (.var 26) ((rowS (.load 7 0 8)).getD 4 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_stores_5 : ((List.range 32).all fun k =>
    Block.slotOk wG9.S0.mem 0 (336 + 256 * 5) (.var 26) ((rowS (.load 7 0 8)).getD 5 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_stores_6 : ((List.range 32).all fun k =>
    Block.slotOk wG9.S0.mem 0 (336 + 256 * 6) (.var 26) ((rowS (.load 7 0 8)).getD 6 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_stores_7 : ((List.range 32).all fun k =>
    Block.slotOk wG9.S0.mem 0 (336 + 256 * 7) (.var 26) ((rowS (.load 7 0 8)).getD 7 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_stores_8 : ((List.range 32).all fun k =>
    Block.slotOk wG9.S0.mem 0 (336 + 256 * 8) (.var 26) ((rowS (.load 7 0 8)).getD 8 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_stores_9 : ((List.range 32).all fun k =>
    Block.slotOk wG9.S0.mem 0 (336 + 256 * 9) (.var 26) ((rowS (.load 7 0 8)).getD 9 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_stores_10 : ((List.range 32).all fun k =>
    Block.slotOk wG9.S0.mem 0 (336 + 256 * 10) (.var 26) ((rowS (.load 7 0 8)).getD 10 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_stores_11 : ((List.range 32).all fun k =>
    Block.slotOk wG9.S0.mem 0 (336 + 256 * 11) (.var 26) ((rowS (.load 7 0 8)).getD 11 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_stores_12 : ((List.range 32).all fun k =>
    Block.slotOk wG9.S0.mem 0 (336 + 256 * 12) (.var 26) ((rowS (.load 7 0 8)).getD 12 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_stores_13 : ((List.range 32).all fun k =>
    Block.slotOk wG9.S0.mem 0 (336 + 256 * 13) (.var 26) ((rowS (.load 7 0 8)).getD 13 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_stores_14 : ((List.range 32).all fun k =>
    Block.slotOk wG9.S0.mem 0 (336 + 256 * 14) (.var 26) ((rowS (.load 7 0 8)).getD 14 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_stores : Block.storesOk wG9.S0.mem 0 336 (.var 26) (rowS (.load 7 0 8)) = true :=
  Block.storesOk_of_cols fun c hc => match c, hc with
  | 0, _ => wG9_stores_0
  | 1, _ => wG9_stores_1
  | 2, _ => wG9_stores_2
  | 3, _ => wG9_stores_3
  | 4, _ => wG9_stores_4
  | 5, _ => wG9_stores_5
  | 6, _ => wG9_stores_6
  | 7, _ => wG9_stores_7
  | 8, _ => wG9_stores_8
  | 9, _ => wG9_stores_9
  | 10, _ => wG9_stores_10
  | 11, _ => wG9_stores_11
  | 12, _ => wG9_stores_12
  | 13, _ => wG9_stores_13
  | 14, _ => wG9_stores_14

/-! ### `wR9`'s stores, site 9's value the product's reduction: one kernel check per column -/

theorem wR9_stores_0 : ((List.range 32).all fun k =>
    Block.slotOk wR9.S0.mem 0 (336 + 256 * 0) (.var 26) ((rowS (Block.redS (.var 44) (.var 45))).getD 0 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_stores_1 : ((List.range 32).all fun k =>
    Block.slotOk wR9.S0.mem 0 (336 + 256 * 1) (.var 26) ((rowS (Block.redS (.var 44) (.var 45))).getD 1 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_stores_2 : ((List.range 32).all fun k =>
    Block.slotOk wR9.S0.mem 0 (336 + 256 * 2) (.var 26) ((rowS (Block.redS (.var 44) (.var 45))).getD 2 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_stores_3 : ((List.range 32).all fun k =>
    Block.slotOk wR9.S0.mem 0 (336 + 256 * 3) (.var 26) ((rowS (Block.redS (.var 44) (.var 45))).getD 3 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_stores_4 : ((List.range 32).all fun k =>
    Block.slotOk wR9.S0.mem 0 (336 + 256 * 4) (.var 26) ((rowS (Block.redS (.var 44) (.var 45))).getD 4 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_stores_5 : ((List.range 32).all fun k =>
    Block.slotOk wR9.S0.mem 0 (336 + 256 * 5) (.var 26) ((rowS (Block.redS (.var 44) (.var 45))).getD 5 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_stores_6 : ((List.range 32).all fun k =>
    Block.slotOk wR9.S0.mem 0 (336 + 256 * 6) (.var 26) ((rowS (Block.redS (.var 44) (.var 45))).getD 6 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_stores_7 : ((List.range 32).all fun k =>
    Block.slotOk wR9.S0.mem 0 (336 + 256 * 7) (.var 26) ((rowS (Block.redS (.var 44) (.var 45))).getD 7 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_stores_8 : ((List.range 32).all fun k =>
    Block.slotOk wR9.S0.mem 0 (336 + 256 * 8) (.var 26) ((rowS (Block.redS (.var 44) (.var 45))).getD 8 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_stores_9 : ((List.range 32).all fun k =>
    Block.slotOk wR9.S0.mem 0 (336 + 256 * 9) (.var 26) ((rowS (Block.redS (.var 44) (.var 45))).getD 9 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_stores_10 : ((List.range 32).all fun k =>
    Block.slotOk wR9.S0.mem 0 (336 + 256 * 10) (.var 26) ((rowS (Block.redS (.var 44) (.var 45))).getD 10 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_stores_11 : ((List.range 32).all fun k =>
    Block.slotOk wR9.S0.mem 0 (336 + 256 * 11) (.var 26) ((rowS (Block.redS (.var 44) (.var 45))).getD 11 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_stores_12 : ((List.range 32).all fun k =>
    Block.slotOk wR9.S0.mem 0 (336 + 256 * 12) (.var 26) ((rowS (Block.redS (.var 44) (.var 45))).getD 12 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_stores_13 : ((List.range 32).all fun k =>
    Block.slotOk wR9.S0.mem 0 (336 + 256 * 13) (.var 26) ((rowS (Block.redS (.var 44) (.var 45))).getD 13 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_stores_14 : ((List.range 32).all fun k =>
    Block.slotOk wR9.S0.mem 0 (336 + 256 * 14) (.var 26) ((rowS (Block.redS (.var 44) (.var 45))).getD 14 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_stores : Block.storesOk wR9.S0.mem 0 336 (.var 26) (rowS (Block.redS (.var 44) (.var 45))) = true :=
  Block.storesOk_of_cols fun c hc => match c, hc with
  | 0, _ => wR9_stores_0
  | 1, _ => wR9_stores_1
  | 2, _ => wR9_stores_2
  | 3, _ => wR9_stores_3
  | 4, _ => wR9_stores_4
  | 5, _ => wR9_stores_5
  | 6, _ => wR9_stores_6
  | 7, _ => wR9_stores_7
  | 8, _ => wR9_stores_8
  | 9, _ => wR9_stores_9
  | 10, _ => wR9_stores_10
  | 11, _ => wR9_stores_11
  | 12, _ => wR9_stores_12
  | 13, _ => wR9_stores_13
  | 14, _ => wR9_stores_14

/-! ### `wLo9`'s stores, site 9's value the `TABLES[0][x]` word: one kernel check per column -/

theorem wLo9_stores_0 : ((List.range 32).all fun k =>
    Block.slotOk wLo9.S0.mem 0 (336 + 256 * 0) (.var 26) ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 0 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_stores_1 : ((List.range 32).all fun k =>
    Block.slotOk wLo9.S0.mem 0 (336 + 256 * 1) (.var 26) ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 1 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_stores_2 : ((List.range 32).all fun k =>
    Block.slotOk wLo9.S0.mem 0 (336 + 256 * 2) (.var 26) ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 2 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_stores_3 : ((List.range 32).all fun k =>
    Block.slotOk wLo9.S0.mem 0 (336 + 256 * 3) (.var 26) ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 3 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_stores_4 : ((List.range 32).all fun k =>
    Block.slotOk wLo9.S0.mem 0 (336 + 256 * 4) (.var 26) ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 4 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_stores_5 : ((List.range 32).all fun k =>
    Block.slotOk wLo9.S0.mem 0 (336 + 256 * 5) (.var 26) ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 5 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_stores_6 : ((List.range 32).all fun k =>
    Block.slotOk wLo9.S0.mem 0 (336 + 256 * 6) (.var 26) ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 6 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_stores_7 : ((List.range 32).all fun k =>
    Block.slotOk wLo9.S0.mem 0 (336 + 256 * 7) (.var 26) ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 7 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_stores_8 : ((List.range 32).all fun k =>
    Block.slotOk wLo9.S0.mem 0 (336 + 256 * 8) (.var 26) ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 8 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_stores_9 : ((List.range 32).all fun k =>
    Block.slotOk wLo9.S0.mem 0 (336 + 256 * 9) (.var 26) ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 9 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_stores_10 : ((List.range 32).all fun k =>
    Block.slotOk wLo9.S0.mem 0 (336 + 256 * 10) (.var 26) ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 10 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_stores_11 : ((List.range 32).all fun k =>
    Block.slotOk wLo9.S0.mem 0 (336 + 256 * 11) (.var 26) ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 11 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_stores_12 : ((List.range 32).all fun k =>
    Block.slotOk wLo9.S0.mem 0 (336 + 256 * 12) (.var 26) ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 12 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_stores_13 : ((List.range 32).all fun k =>
    Block.slotOk wLo9.S0.mem 0 (336 + 256 * 13) (.var 26) ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 13 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_stores_14 : ((List.range 32).all fun k =>
    Block.slotOk wLo9.S0.mem 0 (336 + 256 * 14) (.var 26) ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 14 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_stores : Block.storesOk wLo9.S0.mem 0 336 (.var 26) (rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)) = true :=
  Block.storesOk_of_cols fun c hc => match c, hc with
  | 0, _ => wLo9_stores_0
  | 1, _ => wLo9_stores_1
  | 2, _ => wLo9_stores_2
  | 3, _ => wLo9_stores_3
  | 4, _ => wLo9_stores_4
  | 5, _ => wLo9_stores_5
  | 6, _ => wLo9_stores_6
  | 7, _ => wLo9_stores_7
  | 8, _ => wLo9_stores_8
  | 9, _ => wLo9_stores_9
  | 10, _ => wLo9_stores_10
  | 11, _ => wLo9_stores_11
  | 12, _ => wLo9_stores_12
  | 13, _ => wLo9_stores_13
  | 14, _ => wLo9_stores_14

/-- **Site 9's walks store the row's fifteen values** at `328(%rsp)` (region 0's `336`), column `c`'s at `256 c + 8 j`;
RSP the frame's. -/
theorem w9_stores :
    Block.storesOk wG9.S0.mem 0 336 (.var 26) (rowS (.load 7 0 8)) = true ∧
      Block.storesOk wR9.S0.mem 0 336 (.var 26) (rowS (Block.redS (.var 44) (.var 45))) = true ∧
      Block.storesOk wLo9.S0.mem 0 336 (.var 26) (rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)) = true ∧
      wG9.S0.reg .rsp = some (.ptr 0 8) ∧ wR9.S0.reg .rsp = some (.ptr 0 8) ∧ wLo9.S0.reg .rsp = some (.ptr 0 8) :=
  ⟨wG9_stores, wR9_stores, wLo9_stores, by decide +kernel, by decide +kernel, by decide +kernel⟩

end

end ProverAsm.Layout.FillJob.Block.Deref
