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
# `transform`'s deep pass: the kit's walks (`dpK`)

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


/-- The head's registers at the inline path and the pool: the task count, `IN_TASK`'s address,
RBP, R13. -/
@[expose] def dpRs : List (Reg64 × Sym) :=
  [(.r14, .reg .r14), (.rbx, dpK.itS), (.rbp, .reg .rbp), (.r13, .reg .r13)]

/-- The wake loop's registers: the counter R12, the limit R14, the workers R15 (`syscall` through
its GOT slot). -/
@[expose] def dpR : WakeRegs := ⟨.r12, .r14, .r15, .r13, [.rbx, .rbp, .r13]⟩

sym_walk dpHead := run code jt (kCuts [1149, 1036]) 1022 dpK.headS
sym_walk dpLock := run code jt (kCuts [1468, 1075, 1478, 1081, 1092, 1097, 1158]) 1036 (lockS 640)
sym_walk dpSetup := run code jt (kCuts [1468, 1075, 1478, 1081, 1092, 1097, 1158]) 1468 (wake0S .rbx)
sym_walk dpCall := run code jt (kCuts [1468, 1075, 1478, 1081, 1092, 1097, 1158]) 1075 (callS 640)
sym_walk dpJ0 := run code jt (kCuts [1468, 1075, 1478, 1081, 1092, 1097, 1158]) 1078 (joinS .rbx)
sym_walk dpClose := run code jt (kCuts [1468, 1075, 1478, 1081, 1092, 1097, 1158]) 1081 (joinS .rbx)
sym_walk dpUn := run code jt (kCuts [1468, 1075, 1478, 1081, 1092, 1097, 1158]) 1097 (unS 640 16 24 .rbx)
sym_walk dpWHead := run code jt (kCuts [1478, 1075, 1485]) 1478 dpR.wakeS
sym_walk dpWPark := run code jt (kCuts [1478, 1075, 1485]) 1485 dpR.parkSG
sym_walk dpWBack := run code jt (kCuts [1478, 1075, 1485]) 1496 (init [])
sym_walk dpInl := run code jt (kCuts [1156, 1158]) 1149 (inlS 640)
sym_walk dpClr := run code jt (kCuts [1156, 1158]) 1156 (clrS dpK [.rbx])


variable [Kraken.Labels]

/-- The head's walk. -/
@[expose] def dpH : HeadCode code dpK dpRs where
  jt := jt
  cuts := kCuts [1149, 1036]
  sIT := 1497
  sTopo := 1617
  pool := 1036
  cN := .cmp .ult .W64 (.reg .r14) (.lit 2)
  cT := (SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or
    (.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))
  s0 := dpHead.S0
  s1 := dpHead.S1
  s2 := dpHead.S2
  s3 := dpHead.S3
  s4 := dpHead.S3
  wH := dpHead
  cN_eval := fun _ ↦ cN_eval
  cT_eval := cT_eval
  ok := by decide +kernel

/-- The wake loop. -/
@[expose] def dpW : WakeCodeG code dpR where
  jt := jt
  cuts := kCuts [1478, 1075, 1485]
  head := 1478
  park := 1485
  back := 1496
  done := 1075
  h0 := dpWHead.S0
  h1 := dpWHead.S1
  h2 := dpWHead.S2
  wH_eq := dpWHead
  h0_S := by decide +kernel
  h1_S := by decide +kernel
  h2_S := by decide +kernel
  p0 := dpWPark.S0
  p1 := dpWPark.S1
  wP_eq := dpWPark
  p0_S := by decide +kernel
  p1_S := by decide +kernel
  o0 := dpWBack.S0
  wO_eq := dpWBack
  o0_S := by decide +kernel
  saved := by decide

/-- **The site's walks on the pool's path.** -/
@[expose] def dpD : DispCode code dpK where
  rs := dpRs
  H := dpH
  jt := jt
  cuts := kCuts [1468, 1075, 1478, 1081, 1092, 1097, 1158]
  pR := .rbx
  lim := .r14
  kr := [.rbp, .r13]
  wake0 := 1468
  lvL := lvOf (run code jt (kCuts [1468, 1075, 1478, 1081, 1092, 1097, 1158]) 1036 (lockS 640))
  wL := dpLock.trans (by rw [dpLock]; rfl)
  okL := by rw [dpLock]; decide +kernel
  R := dpR
  Wk := .got dpW
  lvS := lvOf (run code jt (kCuts [1468, 1075, 1478, 1081, 1092, 1097, 1158]) 1468 (wake0S .rbx))
  wS := dpSetup.trans (by rw [dpSetup]; rfl)
  okS := by rw [dpSetup]; decide +kernel
  okKr := by decide
  lvC := lvOf (run code jt (kCuts [1468, 1075, 1478, 1081, 1092, 1097, 1158]) 1075 (callS 640))
  wC := dpCall.trans (by rw [dpCall]; rfl)
  okC := by rw [dpCall]; decide +kernel
  cl := 1081
  un := 1097
  lockO := 24
  lvJ := lvOf (run code jt (kCuts [1468, 1075, 1478, 1081, 1092, 1097, 1158]) 1078 (joinS .rbx))
  wJ := dpJ0.trans (by rw [dpJ0]; rfl)
  okJ := by rw [dpJ0]; decide +kernel
  lvCl := lvOf (run code jt (kCuts [1468, 1075, 1478, 1081, 1092, 1097, 1158]) 1081 (joinS .rbx))
  wCl := dpClose.trans (by rw [dpClose]; rfl)
  okCl := by rw [dpClose]; decide +kernel
  lvU := lvOf (run code jt (kCuts [1468, 1075, 1478, 1081, 1092, 1097, 1158]) 1097 (unS 640 16 24 .rbx))
  wU := dpUn.trans (by rw [dpUn]; rfl)
  okU := by rw [dpUn]; decide +kernel
  okCR := by decide
  okData := by decide
  okN := by decide
  okSl := by decide
  okHs := by decide
  okIt := by decide
  okLo := by decide
  okCs := by decide

/-- **The site's inline path and clear.** -/
@[expose] def dpI : InlCode code dpK dpRs where
  jt := jt
  cuts := kCuts [1156, 1158]
  tr := [(.rbx, .it), (.r14, .kept .r14), (.rbp, .kept .rbp), (.r13, .kept .r13)]
  itR := [.rbx]
  lvI := lvOf (run code jt (kCuts [1156, 1158]) 1149 (inlS 640))
  wI := dpInl.trans (by rw [dpInl]; rfl)
  okI := by rw [dpInl]; decide +kernel
  lvT := lvOf (run code jt (kCuts [1156, 1158]) 1156 (clrS dpK [.rbx]))
  wT := dpClr.trans (by rw [dpClr]; rfl)
  okT := by rw [dpClr]; decide +kernel
  lvE := lvOf (run code jt (kCuts [1156, 1158]) 1156 (clrS dpK [.rbx]))
  wE := dpClr.trans (by rw [dpClr]; rfl)
  okE := by rw [dpClr]; decide +kernel
  okItR := by decide
  okRs := by decide
  okSv := by decide

end

end ProverX64V3Clmul.Ntt.Transform
