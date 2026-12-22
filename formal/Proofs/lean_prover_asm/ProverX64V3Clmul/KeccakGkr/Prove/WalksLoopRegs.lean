module

public import ProverX64V3Clmul.KeccakGkr.Prove.WalksLoop
public import ProverX64V3Clmul.KeccakGkr.Prove.TailLoopFree
public meta import ProverX64V3Clmul.KeccakGkr.Prove.WalksLoop
public meta import ProverX64V3Clmul.KeccakGkr.Prove.TailLoopFree

/-!
# `Witness::prove`'s layer loop: its leaves' registers and writes (x86-64)

The arguments and the writes of `WalksLoop`'s leaves: a call's leaf writes only the return address
(`limRet`), a leaf at a cut nothing.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

public section

/-- `prove_layer(out, ps, self, scratch, step, claim)`; the span's tag and fields written. -/
theorem r1992 : w1992.S0.reg .rsp = some (.ptr 0 8) ∧ w1992.S0.reg .rdi = some (.ptr 0 592) ∧
    w1992.S0.reg .rsi = some (.ptr 3 0) ∧ w1992.S0.reg .rdx = some (.ptr 2 0) ∧
    w1992.S0.reg .rcx = some (.ptr 0 256) ∧ w1992.S0.reg .r8 = some (.var 76) ∧
    w1992.S0.reg .r9 = some (.ptr 0 1048) := by heavy_decide
theorem ww1992 : writesWithin w1992.S0 [(0, 8, 16), (0, 104, 112), (0, 136, 144)] = true := by
  heavy_decide

theorem wa2002 : writesWithin w2002.S0 [] = true := by heavy_decide
theorem r2002 : w2002.S1.reg .rsp = some (.ptr 0 8) ∧ w2002.S1.reg .rdi = some (.var 71) := by
  heavy_decide
theorem ww2002 : writesWithin w2002.S1 limRet = true := by heavy_decide

theorem r2006a : w2006.S0.reg .rsp = some (.ptr 0 8) ∧ w2006.S0.reg .rdi = some (.ptr 0 1048) ∧
    w2006.S0.reg .rsi = some (.ptr 0 592) ∧ w2006.S0.reg .rdx = some (.lit 456) ∧
    w2006.S0.reg .r15 = some (.bin .add .W64 (.var 76) (.lit 1)) := by heavy_decide
theorem ww2006a : writesWithin w2006.S0 limRet = true := by heavy_decide
theorem r2006b : w2006.S1.reg .rsp = some (.ptr 0 8) ∧ w2006.S1.reg .rdi = some (.var 73) := by
  heavy_decide
theorem ww2006b : writesWithin w2006.S1 limRet = true := by heavy_decide

theorem r2011 : w2011.S0.reg .rsp = some (.ptr 0 8) ∧ w2011.S0.reg .rdi = some (.ptr 0 1048) ∧
    w2011.S0.reg .rsi = some (.ptr 0 592) ∧ w2011.S0.reg .rdx = some (.lit 456) ∧
    w2011.S0.reg .r15 = some (.bin .add .W64 (.var 76) (.lit 1)) := by heavy_decide
theorem ww2011 : writesWithin w2011.S0 limRet = true := by heavy_decide

theorem r1990 : w1990.S1.reg .rsp = some (.ptr 0 8) ∧ w1990.S1.reg .rdi = some (.var 78) := by
  heavy_decide
theorem ww1990 : writesWithin w1990.S1 limRet = true := by heavy_decide
theorem wa1990 : writesWithin w1990.S2 [] = true := by heavy_decide

theorem r2017 : w2017.S0.reg .rsp = some (.ptr 0 8) ∧ w2017.S0.reg .rdi = some (.var 80) := by
  heavy_decide
theorem ww2017 : writesWithin w2017.S0 limRet = true := by heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Prove
