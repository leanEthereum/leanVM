module

public import ProverAsm.Bus.X64.LayoutTables.MemoryIfAny.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.MemoryIfAny.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Vec
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.G.Vec
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Flushes::memory_if_any`'s walks: the rows, `pair` and the return

From `q`: `malloc(544)` (`q1`, `q2`), the leaf that builds `constant(SEP_MEM)` at the frame's 496 and copies the address
(`q3`), the first `counted` into 56 (`r1`); `malloc(8)` (`r2`, `r3`), `malloc(544)` (`r4`, `r5`), the leaf that builds
`col(count, 0)` at 328 (`r6`), the second `counted` into 104 (`t1`); `pair` (`t2`), the drop of `prefix` (`t3`), the
return.
-/

namespace ProverAsm.Bus.X64.LayoutTables.MemoryIfAny

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.FlushesMemoryIfAny ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (formWr constW formW leafW keyW hasWord wroteLen)
open ProverAsm.Bus.X64.LayoutTables.Memory (addrWr envWr)

set_option Elab.async false

@[expose] public section

sym_walk wQ := run code (jumpTable code) cuts q.i q.S

sym_walk wQ1 := run code (jumpTable code) cuts q1.i q1.S

sym_walk wQ2 := run code (jumpTable code) cuts q2.i q2.S

sym_walk wQ3 := run code (jumpTable code) cuts q3.i q3.S

sym_walk wR1 := run code (jumpTable code) cuts r1.i r1.S

sym_walk wR2 := run code (jumpTable code) cuts r2.i r2.S

sym_walk wR3 := run code (jumpTable code) cuts r3.i r3.S

sym_walk wR4 := run code (jumpTable code) cuts r4.i r4.S

sym_walk wR5 := run code (jumpTable code) cuts r5.i r5.S

sym_walk wR6 := run code (jumpTable code) cuts r6.i r6.S

sym_walk wT1 := run code (jumpTable code) cuts t1.i t1.S

sym_walk wT2 := run code (jumpTable code) cuts t2.i t2.S

sym_walk wT3 := run code (jumpTable code) cuts t3.i t3.S

theorem q_regs : wQ.S0.reg .rsp = some (.ptr 0 0) ∧ wQ.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `q` to `q1`. -/
theorem q_call : callOk2 [] [(.rax, 54)] [] q q1 6 wQ.S0 [(0, 0, 912)] [] [] = true := by decide +kernel

theorem q_writes : untouched wQ.S0 0 272 24 = true := by decide +kernel

/-- **A block**, from `q1` to `q2`: region 6. -/
theorem q1_edge : edgeOk2 [] q1 q2 6 wQ1.S1 [] = true := by decide +kernel

theorem q1_within : writesWithin wQ1.S1 [] = true := by decide +kernel

/-- **`constant(SEP_MEM)` and the address copied**, from `q2` to `q3`. -/
theorem q2_edge : edgeOk2 addrLoads q2 q3 6 wQ2.S0 [(0, 0, 912), (6, 0, 544)] = true := by decide +kernel

theorem q2_within : writesWithin wQ2.S0 [(0, 0, 912), (6, 0, 544)] = true := by decide +kernel

theorem q2_const : (formWr 0 496 6 ++ constW 6 (2, 0, 0)).all (hasWord q2 wQ2.S0) = true := by decide +kernel

theorem q2_len : wroteLen wQ2.S0 6 = true := by decide +kernel

theorem q2_writes : untouched wQ2.S0 0 272 24 = true := by decide +kernel

/-- The first `counted`'s arguments: RDI the frame's 56, RSI the closure at 24, RDX the counter at 272. -/
theorem q3_regs : wQ3.S0.reg .rsp = some (.ptr 0 0) ∧ wQ3.S0.reg .rdi = some (.ptr 0 56) ∧
    wQ3.S0.reg .rsi = some (.ptr 0 24) ∧ wQ3.S0.reg .rdx = some (.ptr 0 272) := by decide +kernel

/-- **The first `counted`**, from `q3` to `r1`. -/
theorem q3_call : callOk2 [] [] [] q3 r1 6 wQ3.S0 [(0, 0, 912)] [(0, 56, 80)] [] = true := by decide +kernel

theorem q3_words : (envWr 24 496 9 ++ addrWr 520).all (hasWord q3 wQ3.S0) = true := by decide +kernel

theorem q3_writes : ([(496, 24), (272, 24)].all fun q => untouched wQ3.S0 0 q.1 q.2) = true := by decide +kernel

theorem r1_regs : wR1.S0.reg .rsp = some (.ptr 0 0) ∧ wR1.S0.reg .rdi = some (.lit 8) := by decide +kernel

/-- **`malloc(8)`**, from `r1` to `r2`. -/
theorem r1_call : callOk2 [] [(.rax, 57)] [] r1 r2 6 wR1.S0 [(0, 0, 912)] [] [] = true := by decide +kernel

theorem r1_writes : ([(496, 24), (56, 24)].all fun q => untouched wR1.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `r2` to `r3`: region 6. -/
theorem r2_edge : edgeOk2 [] r2 r3 6 wR2.S1 [] = true := by decide +kernel

theorem r2_within : writesWithin wR2.S1 [] = true := by decide +kernel

theorem r3_regs : wR3.S0.reg .rsp = some (.ptr 0 0) ∧ wR3.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `r3` to `r4`: the key `[count]` in region 6. -/
theorem r3_call : callOk2 [] [(.rax, 58)] [] r3 r4 7 wR3.S0 [(0, 0, 912), (6, 0, 8)] [] [] = true := by decide +kernel

theorem r3_writes : ([(496, 24), (56, 24)].all fun q => untouched wR3.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `r4` to `r5`: region 7. -/
theorem r4_edge : edgeOk2 [] r4 r5 7 wR4.S1 [] = true := by decide +kernel

theorem r4_within : writesWithin wR4.S1 [] = true := by decide +kernel

/-- **`col(count, 0)` a record**, from `r5` to `r6`: the leaf writes it at the frame's 328. -/
theorem r5_edge : edgeOk2 [] r5 r6 6 wR5.S0 [(0, 0, 912), (7, 0, 544)] = true := by decide +kernel

theorem r5_within : writesWithin wR5.S0 [(0, 0, 912), (7, 0, 544)] = true := by decide +kernel

theorem r5_inline : (formW 328 7 ++ (leafW 7 6 1).take 7 ++ keyW 6 [.var 8]).all (hasWord r5 wR5.S0) = true := by
  decide +kernel

theorem r5_len : wroteLen wR5.S0 7 = true := by decide +kernel

theorem r5_writes : ([(496, 24), (56, 24)].all fun q => untouched wR5.S0 0 q.1 q.2) = true := by decide +kernel

/-- The second `counted`'s arguments: RDI the frame's 104, RSI the closure at 24, RDX the counter at 328. -/
theorem r6_regs : wR6.S0.reg .rsp = some (.ptr 0 0) ∧ wR6.S0.reg .rdi = some (.ptr 0 104) ∧
    wR6.S0.reg .rsi = some (.ptr 0 24) ∧ wR6.S0.reg .rdx = some (.ptr 0 328) := by decide +kernel

/-- **The second `counted`**, from `r6` to `t1`. -/
theorem r6_call : callOk2 [] [] [] r6 t1 1 wR6.S0 [(0, 0, 912)] [(0, 104, 128)] [] = true := by decide +kernel

theorem r6_words : (envWr 24 496 9 ++ addrWr 520).all (hasWord r6 wR6.S0) = true := by decide +kernel

theorem r6_writes : ([(496, 24), (328, 24), (56, 24)].all fun q => untouched wR6.S0 0 q.1 q.2) = true := by
  decide +kernel

/-- `pair`'s arguments: RDI the `Flushes` (ghost 5), RSI and RDX the rows at the frame's 56 and 104. -/
theorem t1_regs : wT1.S0.reg .rsp = some (.ptr 0 0) ∧ wT1.S0.reg .rdi = some (.var 5) ∧
    wT1.S0.reg .rsi = some (.ptr 0 56) ∧ wT1.S0.reg .rdx = some (.ptr 0 104) := by decide +kernel

/-- **`pair`**, from `t1` to `t2`. -/
theorem t1_call : callOk2 [] [] [] t1 t2 1 wT1.S0 [(0, 0, 912)] [] [] = true := by decide +kernel

theorem t1_writes : ([(496, 24), (56, 24), (104, 24)].all fun q => untouched wT1.S0 0 q.1 q.2) = true := by
  decide +kernel

theorem t1_addr : (addrWr 520).all (hasWord t1 wT1.S0) = true := by decide +kernel

theorem t2_regs : wT2.S0.reg .rsp = some (.ptr 0 0) ∧ wT2.S0.reg .rdi = some (.ptr 0 496) ∧
    wT2.S0.reg .rsi = some (.lit 2) := by decide +kernel

/-- **`drop_glue::<[Form]>`**, from `t2` to `t3`. -/
theorem t2_call : callOk2 [] [] [] t2 t3 1 wT2.S0 [(0, 0, 912)] [] [] = true := by decide +kernel

theorem t2_writes : untouched wT2.S0 0 496 48 = true := by decide +kernel

/-- **The return**: to the return address, the callee-saved registers restored, the writes the frame's. -/
theorem t3_exit : exitOk 912 t3.toCut wT3.S0 (.var 16) [(0, 0, 912)] = true := by decide +kernel

theorem t3_within : writesWithin wT3.S0 [(0, 0, 912)] = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.MemoryIfAny
