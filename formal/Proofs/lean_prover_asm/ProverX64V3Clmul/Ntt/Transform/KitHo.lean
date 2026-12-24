module

public import ProverX64V3Clmul.Ntt.Transform.Sites
public import ProverX64V3Clmul.Ntt.Transform.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.Transform.Sites
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts
public import ProverX64V3Clmul.Ntt.Transform.KitTp
public meta import ProverX64V3Clmul.Ntt.Transform.KitTp

/-!
# `transform`'s hand-over: the kit's walks (`hoK`)

The kit's hypotheses on the transpose's dispatch's code (`DispCode`, `InlCode`) hold of
`AdditiveNttF64Transform.code`: the head (291), `POOL`'s test and the lock (305 to the wake loop's
setup at 977), the wake loop through RBX's `syscall` (R12, 988 to 1006, done at `drain`'s call 344),
the join (347, the `CLOSED` loop 350 and its spin 361, the release from 366 to the end 427), the
inline path (418) and the clear (425).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform (code)
open ProverX64V3Clmul.Runtime.WakeLoop (WakeRegs WakeCode WakeCodeG)

set_option Elab.async false

public section


/-- The head's registers at the inline path and the pool: the task count, RBP. -/
@[expose] def hoRs : List (Reg64 × Sym) := [(.r14, .reg .r14), (.rbp, .reg .rbp)]

/-- The wake loop's registers: the counter R15, the limit R14, the workers R12, `syscall` R13. -/
@[expose] def hoR : WakeRegs := ⟨.r15, .r14, .r12, .r13, [.rbx, .rbp]⟩

sym_walk hoHead := run code jt (kCuts [1356, 1246]) 1231 hoK.headS
sym_walk hoLock := run code jt (kCuts [1438, 1284, 1449, 1290, 1301, 1306, 1417]) 1246 (lockS 640)
sym_walk hoSetup := run code jt (kCuts [1438, 1284, 1449, 1290, 1301, 1306, 1417]) 1438 (wake0S .rbx)
sym_walk hoCall := run code jt (kCuts [1438, 1284, 1449, 1290, 1301, 1306, 1417]) 1284 (callS 640)
sym_walk hoJ0 := run code jt (kCuts [1438, 1284, 1449, 1290, 1301, 1306, 1417]) 1287 (joinS .rbx)
sym_walk hoClose := run code jt (kCuts [1438, 1284, 1449, 1290, 1301, 1306, 1417]) 1290 (joinS .rbx)
sym_walk hoUn := run code jt (kCuts [1438, 1284, 1449, 1290, 1301, 1306, 1417]) 1306 (unS 640 16 112 .rbx)
sym_walk hoWHead := run code jt (kCuts [1449, 1284, 1456]) 1449 hoR.wakeS
sym_walk hoWPark := run code jt (kCuts [1449, 1284, 1456]) 1456 hoR.parkS
sym_walk hoWBack := run code jt (kCuts [1449, 1284, 1456]) 1467 (init [])


variable [Kraken.Labels]

/-- The head's walk. -/
@[expose] def hoH : HeadCode code hoK hoRs where
  jt := jt
  cuts := kCuts [1356, 1246]
  sIT := 1497
  sTopo := 1570
  pool := 1246
  cN := .cmp .ult .W64 (.reg .r14) (.lit 2)
  cT := (SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or
    (.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))
  s0 := hoHead.S0
  s1 := hoHead.S1
  s2 := hoHead.S2
  s3 := hoHead.S3
  s4 := hoHead.S3
  wH := hoHead
  cN_eval := fun _ ↦ cN_eval
  cT_eval := cT_eval
  ok := by decide +kernel

/-- The wake loop. -/
@[expose] def hoW : WakeCode code hoR where
  jt := jt
  cuts := kCuts [1449, 1284, 1456]
  head := 1449
  park := 1456
  back := 1467
  done := 1284
  h0 := hoWHead.S0
  h1 := hoWHead.S1
  h2 := hoWHead.S2
  wH_eq := hoWHead
  h0_S := by decide +kernel
  h1_S := by decide +kernel
  h2_S := by decide +kernel
  p0 := hoWPark.S0
  p1 := hoWPark.S1
  wP_eq := hoWPark
  p0_S := by decide +kernel
  p1_S := by decide +kernel
  o0 := hoWBack.S0
  wO_eq := hoWBack
  o0_S := by decide +kernel
  saved := by decide

/-- **The site's walks on the pool's path.** -/
@[expose] def hoD : DispCode code hoK where
  rs := hoRs
  H := hoH
  jt := jt
  cuts := kCuts [1438, 1284, 1449, 1290, 1301, 1306, 1417]
  pR := .rbx
  lim := .r14
  kr := [.rbp]
  wake0 := 1438
  lvL := lvOf (run code jt (kCuts [1438, 1284, 1449, 1290, 1301, 1306, 1417]) 1246 (lockS 640))
  wL := hoLock.trans (by rw [hoLock]; rfl)
  okL := by rw [hoLock]; decide +kernel
  R := hoR
  Wk := .viaReg hoW
  lvS := lvOf (run code jt (kCuts [1438, 1284, 1449, 1290, 1301, 1306, 1417]) 1438 (wake0S .rbx))
  wS := hoSetup.trans (by rw [hoSetup]; rfl)
  okS := by rw [hoSetup]; decide +kernel
  okKr := by decide
  lvC := lvOf (run code jt (kCuts [1438, 1284, 1449, 1290, 1301, 1306, 1417]) 1284 (callS 640))
  wC := hoCall.trans (by rw [hoCall]; rfl)
  okC := by rw [hoCall]; decide +kernel
  cl := 1290
  un := 1306
  lockO := 112
  lvJ := lvOf (run code jt (kCuts [1438, 1284, 1449, 1290, 1301, 1306, 1417]) 1287 (joinS .rbx))
  wJ := hoJ0.trans (by rw [hoJ0]; rfl)
  okJ := by rw [hoJ0]; decide +kernel
  lvCl := lvOf (run code jt (kCuts [1438, 1284, 1449, 1290, 1301, 1306, 1417]) 1290 (joinS .rbx))
  wCl := hoClose.trans (by rw [hoClose]; rfl)
  okCl := by rw [hoClose]; decide +kernel
  lvU := lvOf (run code jt (kCuts [1438, 1284, 1449, 1290, 1301, 1306, 1417]) 1306 (unS 640 16 112 .rbx))
  wU := hoUn.trans (by rw [hoUn]; rfl)
  okU := by rw [hoUn]; decide +kernel
  okCR := by decide
  okData := by decide
  okN := by decide
  okSl := by decide
  okHs := by decide
  okIt := by decide
  okLo := by decide
  okCs := by decide

end

end ProverX64V3Clmul.Ntt.Transform
