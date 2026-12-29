module

public import ProverAsm.Bus.X64.LayoutTables.MemoryIfAny.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.MemoryIfAny.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Vec
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.G.Vec
public import ProverAsm.Bus.X64.LayoutTables.Recs.Move
public meta import ProverAsm.Bus.X64.LayoutTables.Recs.Move
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Flushes::memory_if_any`'s walks: the counter's start

From the entry: `malloc(8)` (`entry` to `m1`), its null test (`b1`), the key `[count]` and `malloc(544)` (`m2`), the
null test (`b2`), the leaf that builds `col(count, 0)` at the frame's 504 (`e1`), `add(Form::default(), col(count, 0))`
into the frame's 56 (`a1`); then no flag, to `q`, or the loop's head `cL`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.MemoryIfAny

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.FlushesMemoryIfAny ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (formW leafW keyW hasWord wroteLen coveredP)
open ProverAsm.Bus.X64.LayoutTables.Recs (movedRe)

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

sym_walk wM1 := run code (jumpTable code) cuts m1.i m1.S

sym_walk wB1 := run code (jumpTable code) cuts b1.i b1.S

sym_walk wM2 := run code (jumpTable code) cuts m2.i m2.S

sym_walk wB2 := run code (jumpTable code) cuts b2.i b2.S

sym_walk wE1 := run code (jumpTable code) cuts e1.i e1.S

sym_walk wA1 := run code (jumpTable code) cuts a1.i a1.S

theorem entry_regs : wEntry.S0.reg .rsp = some (.ptr 0 0) ∧ wEntry.S0.reg .rdi = some (.lit 8) := by decide +kernel

/-- **`malloc(8)`**, from the entry to `m1`. -/
theorem entry_call : callOk2 [] [(.rax, 50)] [] entry m1 6 wEntry.S0 [(0, 0, 912)] [] [] = true := by decide +kernel

/-- **A block**, from `m1` to `b1`: region 6. -/
theorem m1_edge : edgeOk2 [] m1 b1 6 wM1.S1 [] = true := by decide +kernel

theorem m1_within : writesWithin wM1.S1 [] = true := by decide +kernel

theorem b1_regs : wB1.S0.reg .rsp = some (.ptr 0 0) ∧ wB1.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `b1` to `m2`: the key `[count]` in region 6. -/
theorem b1_call : callOk2 [] [(.rax, 51)] [] b1 m2 7 wB1.S0 [(0, 0, 912), (6, 0, 8)] [] [] = true := by
  decide +kernel

/-- **A block**, from `m2` to `b2`: region 7. -/
theorem m2_edge : edgeOk2 [] m2 b2 7 wM2.S1 [] = true := by decide +kernel

theorem m2_within : writesWithin wM2.S1 [] = true := by decide +kernel

/-- **`col(count, 0)` a record**, from `b2` to `e1`: the leaf writes it at the frame's 504, the edge drops regions 6
and 7. -/
theorem b2_edge : edgeOk2 [] b2 e1 6 wB2.S0 [(0, 0, 912), (7, 0, 544)] = true := by decide +kernel

theorem b2_within : writesWithin wB2.S0 [(0, 0, 912), (7, 0, 544)] = true := by decide +kernel

theorem b2_inline : (formW 504 7 ++ (leafW 7 6 1).take 7 ++ keyW 6 [.var 8]).all (hasWord b2 wB2.S0) = true := by
  decide +kernel

theorem b2_len : wroteLen wB2.S0 7 = true := by decide +kernel

/-- The first `add`'s arguments: RDI the frame's 56, RSI `Form::default()` at 328, RDX the counter at 352. -/
theorem e1_regs : wE1.S0.reg .rsp = some (.ptr 0 0) ∧ wE1.S0.reg .rdi = some (.ptr 0 56) ∧
    wE1.S0.reg .rsi = some (.ptr 0 328) ∧ wE1.S0.reg .rdx = some (.ptr 0 352) := by
  decide +kernel

/-- **The first `add`**, from `e1` to `a1`. -/
theorem e1_call : callOk2 [] [] [] e1 a1 6 wE1.S0 [(0, 0, 912)] [(0, 56, 80), (0, 328, 352), (0, 352, 376)] [] =
    true := by
  decide +kernel

/-- `Form::default()`'s root and length, the counter moved to 352. -/
theorem e1_moved : ([(⟨0, 328, 8, .lit 0⟩ : Write), ⟨0, 344, 8, .lit 0⟩].all (hasWord e1 wE1.S0) &&
    movedRe e1 wE1.S0 504 352) = true := by
  decide +kernel

/-- The ghosts of the loop's head from `a1`: the first flag, the counter's words, the flags' count. -/
def σA1 : List (Nat × Sym) :=
  [(25, .var 4), (26, .load 0 56 8), (27, .load 0 64 8), (28, .load 0 72 8),
    (29, .bin .shr .W64 (.bin .sub .W64 endS (.var 4)) (.lit 3))]

/-- **No flag**, from `a1` to `q` (a null slice, or an empty one). -/
theorem a1_q : edgeOk2 [] a1 q 6 wA1.S0 [(0, 0, 912)] = true ∧ edgeOk2 [] a1 q 6 wA1.S1 [(0, 0, 912)] = true := by
  decide +kernel

theorem a1_qmoved : movedRe a1 wA1.S0 56 272 = true ∧ movedRe a1 wA1.S1 56 272 = true := by decide +kernel

/-- **A flag**, from `a1` to the loop's head. -/
theorem a1_loop : edgeOk2 σA1 a1 cL 6 wA1.S2 [(0, 0, 912)] = true := by decide +kernel

theorem a1_lmoved : movedRe a1 wA1.S2 56 24 = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.MemoryIfAny
