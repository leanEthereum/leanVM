module

public import X86.Auto.MisfitWalks
public import X86.Auto.RulesHD
public import X86.Auto.RulesH
public import X86.Auto.RulesK
public import X86.Auto.Why
public meta import X86.Auto.MisfitWalks
public meta import X86.Auto.Why
public meta import X86.Sym

/-!
# `Advice::misfit`: the edges, each one kernel decision over `MisfitCuts`' inferred templates

The entry's walk reaches the `__rust_alloc` call's cut, the stop at 46 (`Some`, empty name) or `fault` (`None`, empty
name); the alloc's block is given back to the outer bytes, then `memcpy` writes it; back from `memcpy` the walk
reaches the stop at 46 or `fault`; the carved elements chain to the stop at 55 (`next[i]` carved beside `witness[i]`,
`carveOkD`), `fault` is called from four cuts, each returning. Every edge decides: `self`'s fields re-read after a
cut are the template's known words (`defsOf`), the join at 46 has its path-dependent registers named by `autoBorn`
(`Skel.joins`), and `witness[i]` is placed at 48 by its form (`elemForms`, `σ0 = [(27, xw)]`).
-/

namespace X86.Auto.Misfit

open X86 X86.Sym X86.Cfg X86.Code.F.Misfit_51015c8e

@[expose] public section

theorem eE22 : nextOkHD named cE c1 wE.S4 = true := by decide +kernel
theorem eAlloc :
    callOk2H [] [(.rax, 25)] [] c1 c2 (relinE [] c1.toCut c2.toCut w1.S0) (limOf w1.S0) [] = true := by
  decide +kernel
theorem eMemcpy : callOk2H [] [] [] c3 c4 (relinE [] c3.toCut c4.toCut w3.S1) (limOf w3.S1) [] = true := by
  decide +kernel
theorem eE46 : nextOkHD named cE c5 wE.S3 = true := by decide +kernel
theorem e4T46 : nextOkHD [] c4 c5 w4.S3 = true := by decide +kernel
theorem eCarve6 : carveOk c5 c6 27 48 1 xw = true := by decide +kernel
theorem e6T48 : nextOkHD [(27, xw)] c6 c7 w6.S0 = true := by decide +kernel
theorem eCarve8 : carveOkD c7 c8 28 8 2 xn = true := by decide +kernel
theorem e8T54 : nextOkHD [] c8 c9 w8.S1 = true := by decide +kernel
theorem eCarve11 : carveOk c10 c11 48 24 3 xe = true := by decide +kernel
theorem e11T55 : nextOkHD [] c11 c12 w11.S0 = true := by decide +kernel
theorem eFaultE :
    callOk2H named [(.rax, 40)] [] cE c14 (relinE named cE.toCut c14.toCut wE.S0) (limOf wE.S0) [] = true := by
  decide +kernel
theorem eFault4 :
    callOk2H [] [(.rax, 40)] [] c4 c15 (relinE [] c4.toCut c15.toCut w4.S0) (limOf w4.S0) [] = true := by
  decide +kernel
theorem eFault8 :
    callOk2H [] [(.rax, 40)] [] c8 c16 (relinE [] c8.toCut c16.toCut w8.S0) (limOf w8.S0) [] = true := by
  decide +kernel
theorem eFault13 :
    callOk2H [] [(.rax, 40)] [] c13 c17 (relinE [] c13.toCut c17.toCut w13.S0) (limOf w13.S0) [] = true := by
  decide +kernel
theorem eRet14 : retOkW 136 c14 w14.S0 (.var 16) [] = true := by decide +kernel
theorem eRet15 : retOkW 136 c15 w15.S0 (.var 16) [] = true := by decide +kernel
theorem eRet16 : retOkW 136 c16 w16.S0 (.var 16) [] = true := by decide +kernel
theorem eRet17 : retOkW 136 c17 w17.S0 (.var 16) [] = true := by decide +kernel

end

end X86.Auto.Misfit
