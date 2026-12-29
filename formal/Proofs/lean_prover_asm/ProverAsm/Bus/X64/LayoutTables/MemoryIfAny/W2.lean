module

public import ProverAsm.Bus.X64.LayoutTables.MemoryIfAny.W1
public meta import ProverAsm.Bus.X64.LayoutTables.MemoryIfAny.W1

/-!
# `Flushes::memory_if_any`'s walks: the loop over the flags

From the loop's head `cL`: `prod(flag, count, 1)` into the frame's 104 (`p1`), `malloc(16)` (`p2`, `n2`), the key `[min,
max]` and `malloc(544)` (`p3`, `n3`), the leaf that builds `prod(flag, count, 0)` at 168 and moves the counter to 56 and
the first product to 80 (`n4`), the two `add`s (`s1`, `s2`), then the next flag (`cL`) or `q`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.MemoryIfAny

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.FlushesMemoryIfAny ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (formW leafW keyW hasWord wroteLen coveredP)
open ProverAsm.Bus.X64.LayoutTables.Recs (movedRe)

set_option Elab.async false

@[expose] public section

sym_walk wCL := run code (jumpTable code) cuts cL.i cL.S

sym_walk wP1 := run code (jumpTable code) cuts p1.i p1.S

sym_walk wP2 := run code (jumpTable code) cuts p2.i p2.S

sym_walk wN2 := run code (jumpTable code) cuts n2.i n2.S

sym_walk wP3 := run code (jumpTable code) cuts p3.i p3.S

sym_walk wN3 := run code (jumpTable code) cuts n3.i n3.S

sym_walk wN4 := run code (jumpTable code) cuts n4.i n4.S

sym_walk wS1 := run code (jumpTable code) cuts s1.i s1.S

sym_walk wS2 := run code (jumpTable code) cuts s2.i s2.S

/-- `prod(flag, count, 1)`'s arguments: RDI the frame's 104, RSI the flag, RDX `count`, RCX `1`. -/
theorem cL_regs : wCL.S0.reg .rsp = some (.ptr 0 0) ∧ wCL.S0.reg .rdi = some (.ptr 0 104) ∧
    wCL.S0.reg .rsi = some (.load 6 0 8) ∧ wCL.S0.reg .rdx = some (.var 8) ∧ wCL.S0.reg .rcx = some (.lit 1) := by
  decide +kernel

/-- **`prod(flag, count, 1)`**, from `cL` to `p1`: the flag the ghost 30. -/
theorem cL_call : callOk2 [(30, .load 6 0 8)] [] [] cL p1 6 wCL.S0 [(0, 0, 912)] [(0, 104, 128)] [] = true := by
  decide +kernel

theorem cL_moved : movedRe cL wCL.S0 24 24 = true := by decide +kernel

theorem p1_regs : wP1.S0.reg .rsp = some (.ptr 0 0) ∧ wP1.S0.reg .rdi = some (.lit 16) := by decide +kernel

/-- **`malloc(16)`**, from `p1` to `p2`. -/
theorem p1_call : callOk2 [] [(.rax, 52)] [] p1 p2 6 wP1.S0 [(0, 0, 912)] [] [] = true := by decide +kernel

theorem p1_moved : (movedRe p1 wP1.S0 24 24 && movedRe p1 wP1.S0 104 104) = true := by decide +kernel

/-- **A block**, from `p2` to `n2`: region 6. -/
theorem p2_edge : edgeOk2 [] p2 n2 6 wP2.S1 [] = true := by decide +kernel

theorem p2_within : writesWithin wP2.S1 [] = true := by decide +kernel

theorem n2_regs : wN2.S0.reg .rsp = some (.ptr 0 0) ∧ wN2.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- The key: the smaller and the larger of `count` and the flag. -/
def σKey : List (Nat × Sym) := [(55, minS (.var 8) (.var 30)), (56, maxS (.var 8) (.var 30))]

/-- **`malloc(544)`**, from `n2` to `p3`: the key in region 6. -/
theorem n2_call : callOk2 σKey [(.rax, 53)] [] n2 p3 7 wN2.S0 [(0, 0, 912), (6, 0, 16)] [] [] = true := by
  decide +kernel

theorem n2_moved : (movedRe n2 wN2.S0 24 24 && movedRe n2 wN2.S0 104 104) = true := by decide +kernel

/-- **A block**, from `p3` to `n3`: region 7. -/
theorem p3_edge : edgeOk2 [] p3 n3 7 wP3.S1 [] = true := by decide +kernel

theorem p3_within : writesWithin wP3.S1 [] = true := by decide +kernel

/-- **`prod(flag, count, 0)` a record**, from `n3` to `n4`: the leaf writes it at the frame's 168. -/
theorem n3_edge : edgeOk2 [(31, .ptr 7 0)] n3 n4 6 wN3.S0 [(0, 0, 912), (7, 0, 544)] = true := by decide +kernel

theorem n3_inline : (formW 168 7 ++ (leafW 7 6 2).take 7 ++ keyW 6 [.var 55, .var 56]).all (hasWord n3 wN3.S0) =
    true := by
  decide +kernel

theorem n3_len : wroteLen wN3.S0 7 = true := by decide +kernel

theorem n3_moved : (movedRe n3 wN3.S0 24 56 && movedRe n3 wN3.S0 104 80) = true := by decide +kernel

/-- The `add`s' arguments: RDI the frame's 248, RSI the counter at 56, RDX the product at 80. -/
theorem n4_regs : wN4.S0.reg .rsp = some (.ptr 0 0) ∧ wN4.S0.reg .rdi = some (.ptr 0 248) ∧
    wN4.S0.reg .rsi = some (.ptr 0 56) ∧ wN4.S0.reg .rdx = some (.ptr 0 80) := by
  decide +kernel

/-- **The first `add`**, from `n4` to `s1`. -/
theorem n4_call : callOk2 [] [] [] n4 s1 6 wN4.S0 [(0, 0, 912)] [(0, 248, 272), (0, 56, 80), (0, 80, 104)] [] =
    true := by
  decide +kernel

theorem n4_moved : (movedRe n4 wN4.S0 168 168 && movedRe n4 wN4.S0 56 56 && movedRe n4 wN4.S0 80 80) = true := by
  decide +kernel

theorem s1_regs : wS1.S0.reg .rsp = some (.ptr 0 0) ∧ wS1.S0.reg .rdi = some (.ptr 0 248) ∧
    wS1.S0.reg .rsi = some (.ptr 0 56) ∧ wS1.S0.reg .rdx = some (.ptr 0 80) := by
  decide +kernel

/-- **The second `add`**, from `s1` to `s2`. -/
theorem s1_call : callOk2 [] [] [] s1 s2 6 wS1.S0 [(0, 0, 912)] [(0, 248, 272), (0, 56, 80), (0, 80, 104)] [] =
    true := by
  decide +kernel

theorem s1_moved : (movedRe s1 wS1.S0 248 56 && movedRe s1 wS1.S0 168 80) = true := by decide +kernel

/-- The ghosts of the loop's head from `s2`: the next flag, the counter's words, one flag less. -/
def σS2 : List (Nat × Sym) :=
  [(25, .bin .add .W64 (.lit 8) (.var 25)), (26, .load 0 248 8), (27, .load 0 256 8), (28, .load 0 264 8),
    (29, .bin .sub .W64 (.var 29) (.lit 1))]

/-- **The last flag done**, from `s2` to `q`. -/
theorem s2_q : edgeOk2 [] s2 q 6 wS2.S1 [(0, 0, 912)] = true := by decide +kernel

theorem s2_qmoved : movedRe s2 wS2.S1 248 272 = true := by decide +kernel

/-- **The next flag**, from `s2` to the loop's head. -/
theorem s2_loop : edgeOk2 σS2 s2 cL 6 wS2.S0 [(0, 0, 912)] = true := by decide +kernel

theorem s2_lmoved : movedRe s2 wS2.S0 248 24 = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.MemoryIfAny
