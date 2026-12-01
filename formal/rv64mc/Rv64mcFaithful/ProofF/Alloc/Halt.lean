/-
  Rv64mcFaithful.ProofF.Alloc.Halt

  **The aborting callees of the allocator at the faithful image**: `verifier_rv64::halt` (`li a0, 2; li t0, 0;
  ecall`) ends the run with `a0 = 2` (`HaltH`, at no stack); `core::panicking::panic_fmt` calls it and
  `alloc::raw_vec::capacity_overflow` calls `panic_fmt`, so both abort the same way (`AbortsH`, at any stack).
  These discharge the two hypotheses of `alloc_image` besides `MemcpyH`.

  ## Main results

  * `halt`, `halt_image`: `HaltH` of `halt`
  * `panic_fmt`, `panic_fmt_image`, `capacity_overflow`, `capacity_overflow_image`: their `AbortsH`
-/

import Rv64mcFaithful.ProofF.Alloc.Deallocate.Merge
import Rv64mc.GenF.Link.Misc
import Rv64mc.GenF.Link.Core
import Rv64mc.GenF.Link.Alloc.RawVec
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Alloc.Halt

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift
open Rv64mc.ProofF.Alloc.Deallocate (AbortsH)

/-- **`halt` ends the run with `a0 = 2`**, and needs no stack. -/
theorem halt {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.VerifierRv64.Halt.Link}
    (hp : p[i]? = some (GenF.VerifierRv64.Halt.tmpl L)) : HaltH env p i := by
  intro Q ret top rest regs m _ hstop _
  refine Total.label hp rfl (WinOk.of_ne hp rfl nofun) ?_
  refine Total.set hp rfl (WinOk.of_set hp rfl) ?_
  refine Total.label hp rfl (WinOk.of_ne hp rfl nofun) ?_
  refine Total.set hp rfl (WinOk.of_set hp rfl) ?_
  refine Total.label hp rfl (WinOk.of_ne hp rfl nofun) ?_
  have h5 : stmtCtx.accept 0 (updReg (updReg regs .x10 (0 + 2)) .x5 (0 + 0)) m := by
    simp [stmtCtx, updReg_apply]
  refine Total.ext_done hp rfl h5 (WinOk.of_ne hp rfl nofun)
    (hstop _ _ _ _ ?_ (.inr ⟨0, SafeN.fetch_eq hp rfl, h5⟩))
  simp [updReg_apply, Expr.eval, BinOp.eval]

/-- **`halt` of the faithful image ends the run with `a0 = 2`.** -/
theorem halt_image (env : EnvH) : HaltH env (liftProg GenF.fns) GenF.Idx.VerifierRv64.Halt :=
  halt GenF.VerifierRv64.Halt.tmpl_eq

set_option rv_sym.heap true in
/-- **`panic_fmt` aborts**, from `halt`'s `HaltH`, at any stack. -/
theorem panic_fmt {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} {L : GenF.Core.Panicking.PanicFmt.Link}
    (hp : p[i]? = some (GenF.Core.Panicking.PanicFmt.tmpl L)) (hL : L.WF p) (hH : HaltH env p L.halt.idx) :
    AbortsH env p i need := by
  rv_autoTH hp stop [] with [hL] using [hH]

/-- **`panic_fmt` of the faithful image aborts**, at any stack. -/
theorem panic_fmt_image (env : EnvH) (need : Nat) :
    AbortsH env (liftProg GenF.fns) GenF.Idx.Core.Panicking.PanicFmt need :=
  panic_fmt GenF.Core.Panicking.PanicFmt.tmpl_eq GenF.Core.Panicking.PanicFmt.wf (halt_image env)

set_option rv_sym.heap true in
/-- **`capacity_overflow` aborts**, from `panic_fmt`'s `AbortsH`. -/
theorem capacity_overflow {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat}
    {L : GenF.Alloc.RawVec.CapacityOverflow.Link} (hp : p[i]? = some (GenF.Alloc.RawVec.CapacityOverflow.tmpl L))
    (hL : L.WF p) (hP : AbortsH env p L.panicFmt.idx need) : AbortsH env p i need := by
  rv_autoTH hp stop [] with [hL] using [hP]

/-- **`capacity_overflow` of the faithful image aborts**, at any stack. -/
theorem capacity_overflow_image (env : EnvH) (need : Nat) :
    AbortsH env (liftProg GenF.fns) GenF.Idx.Alloc.RawVec.CapacityOverflow need :=
  capacity_overflow GenF.Alloc.RawVec.CapacityOverflow.tmpl_eq GenF.Alloc.RawVec.CapacityOverflow.wf
    (panic_fmt_image env need)

end Rv64mc.ProofF.Alloc.Halt

/-- info: 'Rv64mc.ProofF.Alloc.Halt.halt_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Alloc.Halt.halt_image

/-- info: 'Rv64mc.ProofF.Alloc.Halt.capacity_overflow_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Alloc.Halt.capacity_overflow_image
