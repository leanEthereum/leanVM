module

public import Elf.X64.Sym.Cfg.At2
public meta import Elf.X64.Sym.Cfg.At2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutValueColumn
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutValueColumn

/-!
# `value_column`'s cuts and walks

`value_column(from, to, at)` of the pinned assembly (`ProverX64V3Clmul.Verifier.LayoutValueColumn.code`): no frame, no
store on a returning path. The walk from the entry (`wE`) returns for an empty range (leaf 0) and for an aligned lane
(leaf 5), and else stops at directive 22, after the bound check of `from - 42` (leaves 2 and 4), or at the panic
(directive 90). Directive 22 (`c22`, `from - 42` as ghost 19, below 39) loads the jump table's entry and jumps through
it (`w22`, a `jmpAt` leaf: the walk knows no word of the table, so it does not fork). Each arm (`tgt`, directives 26,
36, 44, 52, 60, 68 and 76) compares `to` and `at` and returns a column or goes to the panic (`w26` to `w76`).

The regions: the return address (region 0, ghost 17, 8 bytes) and the jump table (region 1, ghost 18, 156 bytes,
read-only). RDI, RSI and RDX are ghosts 5, 4 and 3.
-/

namespace ProverAsm.Bus.X64.LayoutTables.VC

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutValueColumn

set_option Elab.async false

@[expose] public section

/-- The jump table: its label and size. -/
def labs : List (Label × Nat) := [(".LJTI1183_0", 156)]

/-- The entry: the return address and the jump table. -/
def entry : Cut2 := Cut2.entry 0 [] labs [] 0 [1]

/-- The cuts' directives. -/
def cuts : List Nat := [22, 26, 36, 44, 52, 60, 68, 76, 90]

/-- The callee-saved registers, at their entry ghosts. -/
def calleeSaved : List (Reg64 × Sym) :=
  [(.rbx, .var Reg64.rbx.idx), (.rbp, .var Reg64.rbp.idx), (.r12, .var Reg64.r12.idx),
    (.r13, .var Reg64.r13.idx), (.r14, .var Reg64.r14.idx), (.r15, .var Reg64.r15.idx)]

/-- A cut at directive `i` with the registers `rest`: the entry's regions. -/
def mk (i : Nat) (rest : List (Reg64 × Sym)) (bd : List (Sym × Nat) := []) : Cut2 where
  i := i
  rs := [(17, 8), (18, 156)]
  regs := ((.rsp, .ptr 0 0) :: rest) ++ calleeSaved
  words := [⟨0, 0, 8, .var 16⟩]
  labels := [(".LJTI1183_0", 1)]
  ro := [1]
  bounds := bd

/-- **At the load of the jump table's entry** (directive 22): `from - 42` (ghost 19) below 39. -/
def c22 : Cut2 := mk 22 [(.rdi, .var 19), (.rsi, .var 4), (.rdx, .var 3)] [(.var 19, 39)]

/-- **At an arm** (directive `i`): `to` and `at`. -/
def tgt (i : Nat) : Cut2 := mk i [(.rsi, .var 4), (.rdx, .var 3)]

/-- `from - 42`, ghost 19 at `c22`. -/
def σ22 : List (Nat × Sym) := [(19, .bin .add .W64 (.lit 18446744073709551574) (.var 5))]

sym_walk wE := run code (jumpTable code) cuts entry.i entry.S

sym_walk w22 := run code (jumpTable code) cuts c22.i c22.S

sym_walk w26 := run code (jumpTable code) cuts (tgt 26).i (tgt 26).S

sym_walk w36 := run code (jumpTable code) cuts (tgt 36).i (tgt 36).S

sym_walk w44 := run code (jumpTable code) cuts (tgt 44).i (tgt 44).S

sym_walk w52 := run code (jumpTable code) cuts (tgt 52).i (tgt 52).S

sym_walk w60 := run code (jumpTable code) cuts (tgt 60).i (tgt 60).S

sym_walk w68 := run code (jumpTable code) cuts (tgt 68).i (tgt 68).S

sym_walk w76 := run code (jumpTable code) cuts (tgt 76).i (tgt 76).S

/-! ## The checks -/

/-- A `ret` leaf of an arm: the exit, RAX `1` and RDX the column `n`. -/
def retOk (c : Cut2) (S : SState) (n : Nat) : Bool :=
  exitOk 0 c.toCut S (.var 16) [] && S.reg .rax == some (.lit 1) && S.reg .rdx == some (.lit n)

theorem e0_regs : wE.S0.reg .rax = some (.lit 0) := by decide +kernel

theorem e5_regs : wE.S3.reg .rax = some (.lit 1) ∧
    wE.S3.reg .rdx = some (.bin .add .W64 (.lit 18) (.bin .shr .W64 (.var 5) (.lit 3))) := by
  decide +kernel

theorem r26a : retOk (tgt 26) w26.S1 94 = true := by decide +kernel

theorem r26b : retOk (tgt 26) w26.S4 92 = true := by decide +kernel

theorem r36 : retOk (tgt 36) w36.S2 98 = true := by decide +kernel

theorem r44 : retOk (tgt 44) w44.S2 95 = true := by decide +kernel

theorem r52 : retOk (tgt 52) w52.S2 99 = true := by decide +kernel

theorem r60 : retOk (tgt 60) w60.S2 96 = true := by decide +kernel

theorem r68 : retOk (tgt 68) w68.S2 97 = true := by decide +kernel

theorem r76 : retOk (tgt 76) w76.S2 93 = true := by decide +kernel

theorem e0_exit : exitOk 0 entry.toCut wE.S0 (.var 16) [] = true := by decide +kernel

theorem e5_exit : exitOk 0 entry.toCut wE.S3 (.var 16) [] = true := by decide +kernel

theorem e2_edge : edgeOk2 σ22 entry c22 2 wE.S1 [] = true := by decide +kernel

theorem e4_edge : edgeOk2 σ22 entry c22 2 wE.S2 [] = true := by decide +kernel

theorem w22_within : writesWithin w22.S0 [] = true := by decide +kernel

theorem t_edge : ∀ i ∈ [26, 36, 44, 52, 60, 68, 76], edgeOk2 [] c22 (tgt i) 2 w22.S0 [] = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.VC
