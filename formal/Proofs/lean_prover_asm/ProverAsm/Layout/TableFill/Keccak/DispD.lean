module

public import ProverAsm.Layout.TableFill.Keccak.Disp
public meta import ProverAsm.Layout.TableFill.Keccak.Disp
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `KeccakTable::fill`'s dispatch: the pool path's checks

The pool path's walks and `keccakD`, the kit's `DispCode` at `KECCAK`'s site. Apart from `Keccak.Disp` so that the
pool path's walks and their checks share a module of their own.
-/

namespace ProverAsm.Layout.TableFill.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.DispKit ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.WakeLoop
open ProverX64V3Clmul.Witness.TableFill4 (code)

set_option Elab.async false

@[expose] public section

/-- The pool path's cuts: the wake loop's setup, `drain`'s call, the wake loop, the join's `CLOSED` loop, its
`exited` wait, the release, the clear. -/
abbrev pCuts : List Nat := dCuts [244, 156, 254, 161, 172, 177, 236]

sym_walk dLock := run code jt pCuts 119 (lockS 72480)
sym_walk dSetup := run code jt pCuts 244 (wake0S .r14)
sym_walk dCall := run code jt pCuts 156 (callS 72480)
sym_walk dJoin := run code jt pCuts 159 (joinS .r14)
sym_walk dClose := run code jt pCuts 161 (joinS .r14)
sym_walk dUn := run code jt pCuts 177 (unS 72480 0 24 .r14 [.rbp] true)

/-! ## The pool path's checks, each its own declaration (the kit's `DispCode` fields) -/

theorem lock_ok : leavesOk (lockGood keccakK keccakRs .r14 .r15 [.rbp] 244 .r12 true) lockBad
    (lvOf (run code jt pCuts 119 (lockS 72480))) = true := by
  rw [dLock]; decide +kernel
theorem setup_ok : setupOk keccakR .r14 .r15 (krW [.rbp] .r12 true) (DispWake.got keccakW).sysR
    (DispWake.got keccakW).head (lvOf (run code jt pCuts 244 (wake0S .r14))) = true := by
  rw [dSetup]; decide +kernel
theorem kr_ok : krOk keccakR .r14 (krW [.rbp] .r12 true) = true := by decide +kernel
theorem call_ok : callOk .r14 (krW [.rbp] .r12 true) 159 (lvOf (run code jt pCuts 156 (callS 72480))) = true := by
  rw [dCall]; decide +kernel
theorem join_ok : j0Ok .r14 [.rbp] 161 .r12 true (lvOf (run code jt pCuts 159 (joinS .r14))) = true := by
  rw [dJoin]; decide +kernel
theorem close_ok : leavesOk (closeGood .r14 [.rbp] 177 .r12) (closeBad .r12)
    (lvOf (run code jt pCuts 161 (joinS .r14))) = true := by
  rw [dClose]; decide +kernel
theorem un_ok : leavesOk (unlockGood keccakK [.rbp]) unlockBad
    (lvOf (run code jt pCuts 177 (unS 72480 0 24 .r14 [.rbp] true))) = true := by
  rw [dUn]; decide +kernel
theorem cr_ok : callRegsOk keccakK keccakRs [.rbp] = true := by decide +kernel
theorem n_ok : nOk keccakK keccakRs = true := by decide +kernel
theorem it_ok : itOk keccakK [.rbp] = true := by decide +kernel
theorem cr2_ok : (!true || calleeSaved Reg64.r12 && keccakRs.all fun q ↦ decide (q.1 ≠ .r12)) = true := by
  decide +kernel

variable [Kraken.Labels]

/-- **`KECCAK`'s dispatch on the pool's path**: the lock from `POOL`'s test (`119`) to the wake loop's setup (`244`), the
`Pool` in R14, the workers' bytes in R15, `IN_TASK`'s address in RBP kept, `CLOSED` in R12 from the lock on;
`drain`'s call (`156`, back at `159`); the join's `CLOSED` loop (`161`) and the release (`177`), the lock's address in
the frame word at `24`. -/
def keccakD : DispCode code keccakK where
  rs := keccakRs
  H := keccakH
  jt := jt
  cuts := pCuts
  pR := .r14
  lim := .r15
  kr := [.rbp]
  cR := .r12
  cSet := true
  wake0 := 244
  lvL := lvOf (run code jt pCuts 119 (lockS 72480))
  wL := dLock.trans (by rw [dLock]; rfl)
  okL := lock_ok
  R := keccakR
  Wk := .got keccakW
  lvS := lvOf (run code jt pCuts 244 (wake0S .r14))
  wS := dSetup.trans (by rw [dSetup]; rfl)
  okS := setup_ok
  okKr := kr_ok
  lvC := lvOf (run code jt pCuts 156 (callS 72480))
  wC := dCall.trans (by rw [dCall]; rfl)
  okC := call_ok
  cl := 161
  un := 177
  lockO := 24
  lvJ := lvOf (run code jt pCuts 159 (joinS .r14))
  wJ := dJoin.trans (by rw [dJoin]; rfl)
  okJ := join_ok
  lvCl := lvOf (run code jt pCuts 161 (joinS .r14))
  wCl := dClose.trans (by rw [dClose]; rfl)
  okCl := close_ok
  lvU := lvOf (run code jt pCuts 177 (unS 72480 0 24 .r14 [.rbp] true))
  wU := dUn.trans (by rw [dUn]; rfl)
  okU := un_ok
  okCR := cr_ok
  okData := by decide
  okN := n_ok
  okSl := by decide
  okHs := by decide
  okIt := it_ok
  okLo := by decide
  okCs := by decide
  okCR2 := cr2_ok

end

end ProverAsm.Layout.TableFill.Keccak
