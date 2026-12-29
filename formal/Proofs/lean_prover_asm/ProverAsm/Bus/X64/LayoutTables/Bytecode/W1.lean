module

public import ProverAsm.Bus.X64.LayoutTables.Bytecode.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Bytecode.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Vec
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.G.Vec
public import ProverAsm.Bus.X64.LayoutTables.Recs.Move
public meta import ProverAsm.Bus.X64.LayoutTables.Recs.Move
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Flushes::bytecode`'s walks: the buffer and `gpow(opcode)`
-/

namespace ProverAsm.Bus.X64.LayoutTables.Bytecode

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.FlushesBytecode ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (formWr leafW keyW hasWord wroteLen coveredP)

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

sym_walk wM1 := run code (jumpTable code) cuts m1.i m1.S

sym_walk wB1 := run code (jumpTable code) cuts b1.i b1.S

sym_walk wLh := run code (jumpTable code) cuts lh.i lh.S

sym_walk wMr := run code (jumpTable code) cuts mr.i mr.S

sym_walk wSq := run code (jumpTable code) cuts sq.i sq.S

sym_walk wSr := run code (jumpTable code) cuts sr.i sr.S

theorem entry_regs : wEntry.S0.reg .rsp = some (.ptr 0 0) ∧ wEntry.S0.reg .rdi = some (.lit 24) := by decide +kernel

/-- **`malloc(24)`**, from the entry to `m1`. -/
theorem entry_call : callOk2 [] [(.rax, 50)] [] entry m1 8 wEntry.S0 [(0, 0, 304)] [] [] = true := by decide +kernel

/-- **A block**, from `m1` to `b1`: region 8. -/
theorem m1_edge : edgeOk2 [] m1 b1 8 wM1.S1 [] = true := by decide +kernel

theorem m1_within : writesWithin wM1.S1 [] = true := by decide +kernel

/-- The ghosts after `b1`: the accumulator `E::ONE`, the base `E::GEN`, the counter `opcode`. -/
def σB1 : List (Nat × Sym) :=
  [(24, .lit 1), (25, .lit 0), (26, .lit 0), (27, .lit 2), (28, .lit 0), (29, .lit 0), (30, .var 2)]

/-- **`opcode = 0`**, from `b1` to `e0`. -/
theorem b1_e0 : edgeOk2 σB1 b1 e0 9 wB1.S0 [(0, 0, 304)] = true := by decide +kernel

/-- **To the loop**, from `b1` to `lh`. -/
theorem b1_lh : edgeOk2 σB1 b1 lh 9 wB1.S1 [(0, 0, 304)] = true := by decide +kernel

/-- **An even counter**, from `lh` to `sq`. -/
theorem lh_even : edgeOk2 [] lh sq 9 wLh.S0 [] = true := by decide +kernel

/-- `mul`'s arguments: RDI the frame's 40, RSI the accumulator, RDX the base. -/
theorem lh_regs : wLh.S1.reg .rsp = some (.ptr 0 0) ∧ wLh.S1.reg .rdi = some (.ptr 0 40) ∧
    wLh.S1.reg .rsi = some (.ptr 0 88) ∧ wLh.S1.reg .rdx = some (.ptr 0 8) := by decide +kernel

/-- **`mul`**, from `lh` to `mr`. -/
theorem lh_call :
    callOk2 [] [] [(0, 40, 34), (0, 48, 35), (0, 56, 36)] lh mr 9 wLh.S1 [(0, 0, 304)] [(0, 40, 64)] [] = true := by
  decide +kernel

theorem lh_un :
    ((List.range 24).all fun i => (findWrite 0 (88 + i) wLh.S1.mem).isNone &&
      (findWrite 0 (8 + i) wLh.S1.mem).isNone) = true := by
  decide +kernel

/-- **The product the accumulator**, from `mr` to `sq`. -/
theorem mr_edge : edgeOk2 [(24, .var 34), (25, .var 35), (26, .var 36)] mr sq 9 wMr.S0 [(0, 0, 304)] = true := by
  decide +kernel

theorem sq_regs : wSq.S0.reg .rsp = some (.ptr 0 0) ∧ wSq.S0.reg .rdi = some (.ptr 0 40) ∧
    wSq.S0.reg .rsi = some (.ptr 0 8) := by decide +kernel

/-- **`square`**, from `sq` to `sr`. -/
theorem sq_call :
    callOk2 [] [] [(0, 40, 37), (0, 48, 38), (0, 56, 39)] sq sr 9 wSq.S0 [(0, 0, 304)] [(0, 40, 64)] [] = true := by
  decide +kernel

theorem sq_un : ((List.range 24).all fun i => (findWrite 0 (8 + i) wSq.S0.mem).isNone) = true := by decide +kernel

/-- The ghosts after a turn: the square the base, the counter halved. -/
def σSr : List (Nat × Sym) :=
  [(27, .var 37), (28, .var 38), (29, .var 39), (30, .bin .shr .W64 (.var 30) (.lit 1))]

/-- **The loop's end**, from `sr` to `e0`. -/
theorem sr_e0 : edgeOk2 σSr sr e0 9 wSr.S0 [(0, 0, 304)] = true := by decide +kernel

/-- **The next turn**, from `sr` to `lh`. -/
theorem sr_lh : edgeOk2 σSr sr lh 9 wSr.S0 [(0, 0, 304)] = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Bytecode
