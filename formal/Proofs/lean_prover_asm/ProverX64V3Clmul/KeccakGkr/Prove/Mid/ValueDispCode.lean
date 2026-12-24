module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitSites
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueHead
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitSites
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueHead
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `AtInstance::value`'s dispatch: the kit's walks on the pool's path (x86-64)

`valueD : DispCode code valueSite`: `fold_reduce`'s lock (from `POOL`'s test, `1420`), the wake
loop's setup (`1912`) and loop (through RBP, `1923`), `drain`'s call (`1458`), the join (`1462`,
the `CLOSED` loop at `1465`, its spin at `1476`) and the release (`1481`), with every check the kit asks.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessProve
open ProverX64V3Clmul.Runtime.WakeLoop (WakeRegs WakeCode)

set_option Elab.async false

public section

/-- The wake loop's registers. -/
@[expose] def valueR : WakeRegs := ⟨.rbp, .rbx, .r14, .r13, [.r15, .r12]⟩

/-- The pool path's cuts. -/
abbrev vCuts : List Nat := sCuts [1912, 1458, 1923, 1462, 1465, 1476, 1481, 1529]

sym_walk vLock := run code jt vCuts 1420 lockS
sym_walk vSetup := run code jt vCuts 1912 (wake0S .r15)
sym_walk vCall := run code jt vCuts 1458 callS
sym_walk vJ0 := run code jt vCuts 1462 (joinS .r15)
sym_walk vClose := run code jt vCuts 1465 (joinS .r15)
sym_walk vUn := run code jt vCuts 1481 (unS 48 32 .r15)
sym_walk vWHead := run code jt (sCuts [1923, 1458, 1930]) 1923 valueR.wakeS
sym_walk vWPark := run code jt (sCuts [1923, 1458, 1930]) 1930 valueR.parkS
sym_walk vWBack := run code jt (sCuts [1923, 1458, 1930]) 1942 (init [])

/-- A walk's leaves. -/
@[expose] def vlv : Option (List Leaf) → List Leaf
  | some l => l
  | none => []

variable [Kraken.Labels]

/-- The wake loop, through RBP (`syscall`'s address in R13). -/
@[expose] def valueW : WakeCode code valueR where
  jt := jt
  cuts := sCuts [1923, 1458, 1930]
  head := 1923
  park := 1930
  back := 1942
  done := 1458
  h0 := vWHead.S0
  h1 := vWHead.S1
  h2 := vWHead.S2
  wH_eq := vWHead
  h0_S := by decide +kernel
  h1_S := by decide +kernel
  h2_S := by decide +kernel
  p0 := vWPark.S0
  p1 := vWPark.S1
  wP_eq := vWPark
  p0_S := by decide +kernel
  p1_S := by decide +kernel
  o0 := vWBack.S0
  wO_eq := vWBack
  o0_S := by decide +kernel
  saved := by decide

/-- **`fold_reduce`'s walks on the pool's path.** -/
@[expose] def valueD : DispCode code valueSite where
  rs := []
  H := valueHead
  jt := jt
  cuts := vCuts
  pR := .r15
  lim := .rbx
  kr := []
  wake0 := 1912
  lvL := vlv (run code jt vCuts 1420 lockS)
  wL := vLock.trans (by rw [vLock]; rfl)
  okL := by rw [vLock]; decide +kernel
  R := valueR
  Wk := .viaReg valueW
  lvS := vlv (run code jt vCuts 1912 (wake0S .r15))
  wS := vSetup.trans (by rw [vSetup]; rfl)
  okS := by rw [vSetup]; decide +kernel
  okKr := by decide
  lvC := vlv (run code jt vCuts 1458 callS)
  wC := vCall.trans (by rw [vCall]; rfl)
  okC := by rw [vCall]; decide +kernel
  cl := 1465
  un := 1481
  lockO := 32
  lvJ := vlv (run code jt vCuts 1462 (joinS .r15))
  wJ := vJ0.trans (by rw [vJ0]; rfl)
  okJ := by rw [vJ0]; decide +kernel
  lvCl := vlv (run code jt vCuts 1465 (joinS .r15))
  wCl := vClose.trans (by rw [vClose]; rfl)
  okCl := by rw [vClose]; decide +kernel
  lvU := vlv (run code jt vCuts 1481 (unS 48 32 .r15))
  wU := vUn.trans (by rw [vUn]; rfl)
  okU := by rw [vUn]; decide +kernel
  okCR := by decide
  okData := by decide
  okN := by decide
  okSl := by decide
  okHs := by decide
  okIt := by decide
  okLo := by decide
  okCs := by decide

end

end ProverX64V3Clmul.KeccakGkr.Prove
