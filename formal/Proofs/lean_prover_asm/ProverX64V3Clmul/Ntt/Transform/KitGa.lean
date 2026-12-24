module

public import ProverX64V3Clmul.Ntt.Transform.KitTp
public meta import ProverX64V3Clmul.Ntt.Transform.KitTp

/-!
# `transform`'s gathered pass's dispatch: the kit's walks (`gaK`)

The kit's hypotheses on a gathered pass's dispatch's code (`DispCode`, `InlCode`) hold of
`AdditiveNttF64Transform.code`: the head (602, the task count at 612), `POOL`'s test and the lock
(619 to the wake loop's setup at 730), the wake loop through `syscall`'s GOT slot (739 to 757, done
at `drain`'s call 657), the join (660, the `CLOSED` loop 662 and its spin 673, the release from 678
through 445 and the clear 452 to the end 457), the inline path (722) and the clear (452, and 729's
jump to it).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform (code)
open ProverX64V3Clmul.Runtime.WakeLoop (WakeRegs WakeCode WakeCodeG)

set_option Elab.async false

public section

/-- The head's registers at the inline path and the pool: the task count, the batch's test's two
sides, R12. -/
@[expose] def gaRs : List (Reg64 × Sym) :=
  [(.r13, gaK.nS), (.r14, .reg .r14), (.r15, .reg .r15), (.r12, .reg .r12)]

/-- The wake loop's registers: the counter R13, the limit RBX, the workers R15, R12 kept as its
fourth; the `Pool` R14, `CLOSED` in RBP and R12 kept. -/
@[expose] def gaR : WakeRegs := ⟨.r13, .rbx, .r15, .r12, [.r14, .rbp, .r12]⟩

/-- The pool path's walks' cuts: the wake loop's setup and head, `drain`'s call, the join's loop,
spin and release, the release's `is_zero_slow_path` call, the end, the slow paths. -/
abbrev gaLC : List Nat := kCuts [730, 739, 657, 662, 673, 678, 716, 457, 758, 761, 764, 768, 776, 783,
  790, 800, 810]

sym_walk gaHead := run code jt (kCuts [722, 619, 758]) 602 gaK.headS
sym_walk gaLock := run code jt gaLC 619 (lockS 640)
sym_walk gaSetup := run code jt gaLC 730 (wake0S .r14)
sym_walk gaCall := run code jt gaLC 657 (callS 640)
sym_walk gaJ0 := run code jt gaLC 660 (joinS .r14)
sym_walk gaClose := run code jt gaLC 662 (joinS .r14)
sym_walk gaUn := run code jt gaLC 678 (unS 640 16 0 .r14 [] false)
sym_walk gaWHead := run code jt (kCuts [739, 657, 746]) 739 gaR.wakeS
sym_walk gaWPark := run code jt (kCuts [739, 657, 746]) 746 gaR.parkSG
sym_walk gaWBack := run code jt (kCuts [739, 657, 746]) 757 (init [])
sym_walk gaInl := run code jt (kCuts [452, 457]) 722 (inlS 640)
sym_walk gaClr := run code jt (kCuts [452, 457]) 452 (clrS gaK [])
sym_walk gaTb := run code jt (kCuts [457]) 729 (clrS gaK [])


section
variable [Kraken.Labels]

/-- The head's test of the task count it computes against `2`. -/
theorem gaCN_eval (env : Env) (n : Nat) (hn : n < 2 ^ 64) (h : gaK.nS.eval env = BitVec.ofNat 64 n) :
    (SBool.cmp .ult .W64 gaK.nS (.lit 2)).eval env = decide (n < 2) := by
  show CmpOp.apply .ult .W64 (gaK.nS.eval env) (BitVec.ofNat 64 2) = _
  rw [h, ProverX64V3Clmul.Trace.ult_apply hn (by decide)]

end

variable [Kraken.Labels]

/-- The head's walk. -/
@[expose] def gaH : HeadCode code gaK gaRs where
  jt := jt
  cuts := kCuts [722, 619, 758]
  sIT := 1497
  sTopo := 758
  pool := 619
  cN := .cmp .ult .W64 gaK.nS (.lit 2)
  cT := (SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or
    (.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))
  s0 := gaHead.S0
  s1 := gaHead.S1
  s2 := gaHead.S2
  s3 := gaHead.S3
  s4 := gaHead.S3
  wH := gaHead
  cN_eval := fun _ ↦ gaCN_eval
  cT_eval := cT_eval
  ok := by decide +kernel

/-- The wake loop, through `syscall`'s GOT slot. -/
@[expose] def gaW : WakeCodeG code gaR where
  jt := jt
  cuts := kCuts [739, 657, 746]
  head := 739
  park := 746
  back := 757
  done := 657
  h0 := gaWHead.S0
  h1 := gaWHead.S1
  h2 := gaWHead.S2
  wH_eq := gaWHead
  h0_S := by decide +kernel
  h1_S := by decide +kernel
  h2_S := by decide +kernel
  p0 := gaWPark.S0
  p1 := gaWPark.S1
  wP_eq := gaWPark
  p0_S := by decide +kernel
  p1_S := by decide +kernel
  o0 := gaWBack.S0
  wO_eq := gaWBack
  o0_S := by decide +kernel
  saved := by decide

/-- **The site's walks on the pool's path**: `CLOSED` in RBP from the lock on (634), the release
taking the lock from the `Pool` (683, no lock slot). -/
@[expose] def gaD : DispCode code gaK where
  rs := gaRs
  H := gaH
  jt := jt
  cuts := gaLC
  pR := .r14
  lim := .rbx
  kr := [.r12]
  cR := .rbp
  cSet := true
  wake0 := 730
  lvL := lvOf (run code jt gaLC 619 (lockS 640))
  wL := gaLock.trans (by rw [gaLock]; rfl)
  okL := by rw [gaLock]; decide +kernel
  R := gaR
  Wk := .got gaW
  lvS := lvOf (run code jt gaLC 730 (wake0S .r14))
  wS := gaSetup.trans (by rw [gaSetup]; rfl)
  okS := by rw [gaSetup]; decide +kernel
  okKr := by decide
  lvC := lvOf (run code jt gaLC 657 (callS 640))
  wC := gaCall.trans (by rw [gaCall]; rfl)
  okC := by rw [gaCall]; decide +kernel
  cl := 662
  un := 678
  lockO := 0
  lk := false
  lvJ := lvOf (run code jt gaLC 660 (joinS .r14))
  wJ := gaJ0.trans (by rw [gaJ0]; rfl)
  okJ := by rw [gaJ0]; decide +kernel
  lvCl := lvOf (run code jt gaLC 662 (joinS .r14))
  wCl := gaClose.trans (by rw [gaClose]; rfl)
  okCl := by rw [gaClose]; decide +kernel
  lvU := lvOf (run code jt gaLC 678 (unS 640 16 0 .r14 [] false))
  wU := gaUn.trans (by rw [gaUn]; rfl)
  okU := by rw [gaUn]; decide +kernel
  okCR := by decide
  okData := by decide
  okN := by decide
  okSl := by decide
  okHs := by decide
  okIt := by decide
  okLo := by decide
  okCs := by decide

/-- **The site's inline path and clear**: R12, R14 and R15 kept; the call's return (729) jumps to
the clear. -/
@[expose] def gaI : InlCode code gaK gaRs where
  jt := jt
  cuts := kCuts [452, 457]
  cutsT := kCuts [457]
  tr := [(.r12, .kept .r12), (.r14, .kept .r14), (.r15, .kept .r15)]
  itR := []
  lvI := lvOf (run code jt (kCuts [452, 457]) 722 (inlS 640))
  wI := gaInl.trans (by rw [gaInl]; rfl)
  okI := by rw [gaInl]; decide +kernel
  lvT := lvOf (run code jt (kCuts [457]) 729 (clrS gaK []))
  wT := gaTb.trans (by rw [gaTb]; rfl)
  okT := by rw [gaTb]; decide +kernel
  lvE := lvOf (run code jt (kCuts [452, 457]) 452 (clrS gaK []))
  wE := gaClr.trans (by rw [gaClr]; rfl)
  okE := by rw [gaClr]; decide +kernel
  okItR := by decide
  okRs := by decide
  okSv := by decide

end

end ProverX64V3Clmul.Ntt.Transform
