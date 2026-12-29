module

public import ProverAsm.Bus.X64.LayoutTables.Memory.W1
public meta import ProverAsm.Bus.X64.LayoutTables.Memory.W1

/-!
# `Flushes::memory`'s walks: the two rows

From `c1`: the first `counted` into the frame's 104 (`c1` to `c2`); `malloc(8)` (`c2` to `m2`), its null test (`m2`
to `b2`), the key `[count]` and `malloc(544)` (`b2` to `m3`), the null test (`m3` to `b3`), the leaf that builds
`col(count, 0)` at the frame's 80 (`b3` to `x3`); the second `counted` into the frame's 152 (`x3` to `c3`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Memory

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.FlushesMemory ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (formW leafW keyW hasWord wroteLen)

set_option Elab.async false

@[expose] public section

sym_walk wC1 := run code (jumpTable code) cuts c1.i c1.S

sym_walk wC2 := run code (jumpTable code) cuts c2.i c2.S

sym_walk wM2 := run code (jumpTable code) cuts m2.i m2.S

sym_walk wB2 := run code (jumpTable code) cuts b2.i b2.S

sym_walk wM3 := run code (jumpTable code) cuts m3.i m3.S

sym_walk wB3 := run code (jumpTable code) cuts b3.i b3.S

sym_walk wX3 := run code (jumpTable code) cuts x3.i x3.S

/-- The first `counted`'s arguments: RDI the frame's 104, RSI the closure at the frame's 8, RDX the counter at the
frame's 128. -/
theorem c1_regs : wC1.S0.reg .rsp = some (.ptr 0 0) ∧ wC1.S0.reg .rdi = some (.ptr 0 104) ∧
    wC1.S0.reg .rsi = some (.ptr 0 8) ∧ wC1.S0.reg .rdx = some (.ptr 0 128) := by
  decide +kernel

/-- **The first `counted`**, from `c1` to `c2`. -/
theorem c1_call : callOk2 [] [] [] c1 c2 6 wC1.S0 [(0, 0, 208)] [(0, 104, 128)] [] = true := by decide +kernel

/-- The closure's words and the address's copy, as the first `counted` reads them. -/
theorem c1_words : (envW ++ addrW).all (hasWord c1 wC1.S0) = true := by decide +kernel

theorem c1_writes : ([(32, 24), (128, 24)].all fun q => untouched wC1.S0 0 q.1 q.2) = true := by decide +kernel

theorem c2_regs : wC2.S0.reg .rsp = some (.ptr 0 0) ∧ wC2.S0.reg .rdi = some (.lit 8) := by decide +kernel

/-- **`malloc(8)`**, from `c2` to `m2`. -/
theorem c2_call : callOk2 [] [(.rax, 51)] [] c2 m2 6 wC2.S0 [(0, 0, 208)] [] [] = true := by decide +kernel

theorem c2_writes : ([(32, 24), (104, 24)].all fun q => untouched wC2.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `m2` to `b2`: region 6. -/
theorem m2_edge : edgeOk2 [] m2 b2 6 wM2.S1 [] = true := by decide +kernel

theorem m2_within : writesWithin wM2.S1 [] = true := by decide +kernel

theorem b2_regs : wB2.S0.reg .rsp = some (.ptr 0 0) ∧ wB2.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `b2` to `m3`: the key `[count]` in region 6. -/
theorem b2_call : callOk2 [] [(.rax, 52)] [] b2 m3 7 wB2.S0 [(0, 0, 208), (6, 0, 8)] [] [] = true := by
  decide +kernel

theorem b2_writes : ([(32, 24), (104, 24)].all fun q => untouched wB2.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `m3` to `b3`: region 7. -/
theorem m3_edge : edgeOk2 [] m3 b3 7 wM3.S1 [] = true := by decide +kernel

theorem m3_within : writesWithin wM3.S1 [] = true := by decide +kernel

/-- **`col(count, 0)` a record**, from `b3` to `x3`: the leaf writes it at the frame's 80, the edge drops regions 6
and 7. -/
theorem b3_edge : edgeOk2 [] b3 x3 6 wB3.S0 [(0, 0, 208), (7, 0, 544)] = true := by decide +kernel

theorem b3_within : writesWithin wB3.S0 [(0, 0, 208), (7, 0, 544)] = true := by decide +kernel

theorem b3_inline : (formW 80 7 ++ (leafW 7 6 1).take 7 ++ keyW 6 [.var 3]).all (hasWord b3 wB3.S0) = true := by
  decide +kernel

theorem b3_len : wroteLen wB3.S0 7 = true := by decide +kernel

theorem b3_writes : ([(32, 24), (104, 24)].all fun q => untouched wB3.S0 0 q.1 q.2) = true := by decide +kernel

/-- The second `counted`'s arguments: RDI the frame's 152, RSI the closure at the frame's 8, RDX the counter at the
frame's 80. -/
theorem x3_regs : wX3.S0.reg .rsp = some (.ptr 0 0) ∧ wX3.S0.reg .rdi = some (.ptr 0 152) ∧
    wX3.S0.reg .rsi = some (.ptr 0 8) ∧ wX3.S0.reg .rdx = some (.ptr 0 80) := by
  decide +kernel

/-- **The second `counted`**, from `x3` to `c3`. -/
theorem x3_call : callOk2 [] [] [] x3 c3 1 wX3.S0 [(0, 0, 208)] [(0, 152, 176)] [] = true := by decide +kernel

/-- The closure's words and the address's copy, as the second `counted` reads them. -/
theorem x3_words : (envW ++ addrW).all (hasWord x3 wX3.S0) = true := by decide +kernel

theorem x3_writes : ([(32, 24), (80, 24), (104, 24)].all fun q => untouched wX3.S0 0 q.1 q.2) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Memory
