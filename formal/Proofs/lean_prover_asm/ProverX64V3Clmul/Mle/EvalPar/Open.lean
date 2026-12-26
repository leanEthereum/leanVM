module

public import ProverAsm.Runtime.OpenSite
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEvalPar

/-!
# `mle_eval_par`'s window from the opening to `drain`'s call: the certificate (x86-64)

Directives 250 to 261 of `mle_eval_par`, and the wake loop (398 to 409). It holds the pool in R13 and has no slot of its own.
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Open
open ProverX64V3Clmul.Field.MultilinearMleEvalPar (code)

@[expose] public section

def openCert : Cert := ⟨261, 409, [.r12], [], [], [(".LMultilinearMleEvalPar_64", 398), (".LMultilinearMleEvalPar_65", 408),
  (".LMultilinearMleEvalPar_66", 404), (".LMultilinearMleEvalPar_67", 259), (".LMultilinearMleEvalPar_99", 533)]⟩

/-- At the read of worker `t + 1`'s flag. -/
def openHead : St := cutOf openCert code 60 250 (openSt .r13 [] openCert)

/-- The callee-saved registers at `drain`'s call: R13 the pool, RBP as at the opening. -/
def openFin : Vals := finalsOf openCert code 60 [] openHead

end

public section

theorem open_check : check openCert openFin code openHead 60 250 (openSt .r13 [] openCert) = true := by decide +kernel

theorem open_fixed : openFin.fixed openCert = true := by decide +kernel

theorem open_pool : openFin.regs.lookup .r13 = some (.var 1) := by decide +kernel

theorem open_bit : openFin.regs.lookup .rbp = some (.var 27) := by decide +kernel

end

end ProverX64V3Clmul.Mle.EvalPar
