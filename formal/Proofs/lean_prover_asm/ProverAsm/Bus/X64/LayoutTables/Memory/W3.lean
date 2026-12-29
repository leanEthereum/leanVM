module

public import ProverAsm.Bus.X64.LayoutTables.Memory.W2
public meta import ProverAsm.Bus.X64.LayoutTables.Memory.W2

/-!
# `Flushes::memory`'s walks: `pair`, the drop and the return

From `c3`: `Flushes::pair(self, &push, &pull)` (`c3` to `c4`), `drop_glue::<[Form]>(&prefix, 2)` (`c4` to `c5`), the
return (`c5`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Memory

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.FlushesMemory ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (hasWord)

set_option Elab.async false

@[expose] public section

sym_walk wC3 := run code (jumpTable code) cuts c3.i c3.S

sym_walk wC4 := run code (jumpTable code) cuts c4.i c4.S

sym_walk wC5 := run code (jumpTable code) cuts c5.i c5.S

/-- `pair`'s arguments: RDI the `Flushes` (ghost 5), RSI and RDX the rows at the frame's 104 and 152. -/
theorem c3_regs : wC3.S0.reg .rsp = some (.ptr 0 0) ∧ wC3.S0.reg .rdi = some (.var 5) ∧
    wC3.S0.reg .rsi = some (.ptr 0 104) ∧ wC3.S0.reg .rdx = some (.ptr 0 152) := by
  decide +kernel

/-- **`pair`**, from `c3` to `c4`: it writes nothing of the frame. -/
theorem c3_call : callOk2 [] [] [] c3 c4 1 wC3.S0 [(0, 0, 208)] [] [] = true := by decide +kernel

theorem c3_writes : ([(32, 24), (104, 24), (152, 24)].all fun q => untouched wC3.S0 0 q.1 q.2) = true := by
  decide +kernel

/-- The address's copy, as `pair` leaves it. -/
theorem c3_addr : addrW.all (hasWord c3 wC3.S0) = true := by decide +kernel

/-- `drop_glue::<[Form]>`'s arguments: RDI `prefix` at the frame's 32, RSI `2`. -/
theorem c4_regs : wC4.S0.reg .rsp = some (.ptr 0 0) ∧ wC4.S0.reg .rdi = some (.ptr 0 32) ∧
    wC4.S0.reg .rsi = some (.lit 2) := by
  decide +kernel

/-- **`drop_glue::<[Form]>`**, from `c4` to `c5`. -/
theorem c4_call : callOk2 [] [] [] c4 c5 1 wC4.S0 [(0, 0, 208)] [] [] = true := by decide +kernel

theorem c4_writes : ([(32, 48)].all fun q => untouched wC4.S0 0 q.1 q.2) = true := by decide +kernel

/-- **The return**: to the return address, the callee-saved registers restored, the writes the frame's. -/
theorem c5_exit : exitOk 208 c5.toCut wC5.S0 (.var 16) [(0, 0, 208)] = true := by decide +kernel

theorem c5_within : writesWithin wC5.S0 [(0, 0, 208)] = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Memory
