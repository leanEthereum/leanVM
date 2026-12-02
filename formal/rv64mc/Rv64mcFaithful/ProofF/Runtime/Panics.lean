/-
  Rv64mcFaithful.ProofF.Runtime.Panics

  **The faithful image's 13 panic stubs abort** (`AbortsH`: from any state, never return, stop only with `a0 = 2`),
  wave T1's family proof. Each stores its arguments in its frame (if any) and calls the next one down a chain that
  ends in `halt` (`HaltH`) or in `panic_fmt` (`AbortsH`, both proved in `Alloc/Halt.lean`):

  * to `panic_fmt`: `panic`, `panic_bounds_check`, `slice_index_fail`, `unwrap_failed`, `assert_failed_inner`,
    `panic_const_div_by_zero`, `Vec::remove`'s and `Vec::split_off`'s `assert_failed` (frames of 48 bytes);
    `assert_failed::<usize, usize>` calls `assert_failed_inner`;
  * to `halt`: `panic_nounwind_fmt`; `__rdl_alloc_error_handler` (frame 32) calls it, `__rust_alloc_error_handler`
    calls that, and `handle_alloc_error` (frame 16) calls that.

  Each template theorem takes its callee's contract as a hypothesis; each image theorem holds at every stack need
  at least the generated one (`GenF/Needs.lean`), with no hypothesis.

  ## Main results

  * `panic_image`, `panicBoundsCheck_image`, `sliceIndexFail_image`, `unwrapFailed_image`,
    `assertFailedInner_image`, `panicConstDivByZero_image`, `assertFailedUsizeUsize_image`, `removeAssertFailed_image`,
    `splitOffAssertFailed_image`, `panicNounwindFmt_image`, `rdlAllocErrorHandler_image`,
    `rustAllocErrorHandler_image`, `handleAllocError_image`
-/

import Rv64mcFaithful.ProofF.Alloc.Halt
import Rv64mc.GenF.Link.Alloc
import Rv64mc.GenF.Link.Alloc.Vec

namespace Rv64mc.ProofF.Runtime.Panics

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift
open Rv64mc.ProofF.Alloc.Deallocate (AbortsH)
open Rv64mc.ProofF.Alloc.Halt (halt_image panic_fmt_image)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat}

/-! ## The stubs calling `panic_fmt` -/

set_option rv_sym.heap true in
theorem panic {L : GenF.Core.Panicking.Panic.Link} (hp : p[i]? = some (GenF.Core.Panicking.Panic.tmpl L))
    (hL : L.WF p) (hP : AbortsH env p L.panicFmt.idx need) : AbortsH env p i need := by
  rv_autoTH hp stop [] with [hL] using [hP]

set_option rv_sym.heap true in
theorem panicBoundsCheck {L : GenF.Core.Panicking.PanicBoundsCheck.Link}
    (hp : p[i]? = some (GenF.Core.Panicking.PanicBoundsCheck.tmpl L)) (hL : L.WF p)
    (hP : AbortsH env p L.panicFmt.idx need) : AbortsH env p i need := by
  rv_autoTH hp stop [] with [hL] using [hP]

set_option rv_sym.heap true in
theorem sliceIndexFail {L : GenF.Core.Slice.Index.SliceIndexFail.Link}
    (hp : p[i]? = some (GenF.Core.Slice.Index.SliceIndexFail.tmpl L)) (hL : L.WF p)
    (hP : AbortsH env p L.panicFmt.idx need) : AbortsH env p i need := by
  rv_autoTH hp stop [] with [hL] using [hP]

set_option rv_sym.heap true in
theorem unwrapFailed {L : GenF.Core.Result.UnwrapFailed.Link}
    (hp : p[i]? = some (GenF.Core.Result.UnwrapFailed.tmpl L)) (hL : L.WF p)
    (hP : AbortsH env p L.panicFmt.idx need) : AbortsH env p i need := by
  rv_autoTH hp stop [] with [hL] using [hP]

set_option rv_sym.heap true in
theorem assertFailedInner {L : GenF.Core.Panicking.AssertFailedInner.Link}
    (hp : p[i]? = some (GenF.Core.Panicking.AssertFailedInner.tmpl L)) (hL : L.WF p)
    (hP : AbortsH env p L.panicFmt.idx need) : AbortsH env p i need := by
  rv_autoTH hp stop [] with [hL] using [hP]

set_option rv_sym.heap true in
theorem panicConstDivByZero {L : GenF.Core.Panicking.PanicConst.PanicConstDivByZero.Link}
    (hp : p[i]? = some (GenF.Core.Panicking.PanicConst.PanicConstDivByZero.tmpl L)) (hL : L.WF p)
    (hP : AbortsH env p L.panicFmt.idx need) : AbortsH env p i need := by
  rv_autoTH hp stop [] with [hL] using [hP]

set_option rv_sym.heap true in
theorem assertFailedUsizeUsize {L : GenF.Core.Panicking.AssertFailedUsizeUsize.Link}
    (hp : p[i]? = some (GenF.Core.Panicking.AssertFailedUsizeUsize.tmpl L)) (hL : L.WF p)
    (hP : AbortsH env p L.assertFailedInner.idx need) : AbortsH env p i need := by
  rv_autoTH hp stop [] with [hL] using [hP]

set_option rv_sym.heap true in
theorem removeAssertFailed {L : GenF.Alloc.Vec.VecAnyAny.Remove.AssertFailed.Link}
    (hp : p[i]? = some (GenF.Alloc.Vec.VecAnyAny.Remove.AssertFailed.tmpl L)) (hL : L.WF p) (hn : 48 ≤ need)
    (hP : AbortsH env p L.panicFmt.idx (need - 48)) : AbortsH env p i need := by
  rv_autoTH hp stop [] with [hL] using [hP]

set_option rv_sym.heap true in
theorem splitOffAssertFailed {L : GenF.Alloc.Vec.VecAnyAny.SplitOff.AssertFailed.Link}
    (hp : p[i]? = some (GenF.Alloc.Vec.VecAnyAny.SplitOff.AssertFailed.tmpl L)) (hL : L.WF p) (hn : 48 ≤ need)
    (hP : AbortsH env p L.panicFmt.idx (need - 48)) : AbortsH env p i need := by
  rv_autoTH hp stop [] with [hL] using [hP]

/-! ## The stubs ending in `halt` -/

set_option rv_sym.heap true in
theorem panicNounwindFmt {L : GenF.Core.Panicking.PanicNounwindFmt.Link}
    (hp : p[i]? = some (GenF.Core.Panicking.PanicNounwindFmt.tmpl L)) (hL : L.WF p)
    (hH : HaltH env p L.halt.idx) : AbortsH env p i need := by
  rv_autoTH hp stop [] with [hL] using [hH]

set_option rv_sym.heap true in
theorem rdlAllocErrorHandler {L : GenF.Rustc.RdlAllocErrorHandler.Link}
    (hp : p[i]? = some (GenF.Rustc.RdlAllocErrorHandler.tmpl L)) (hL : L.WF p) (hn : 32 ≤ need)
    (hP : AbortsH env p L.panicNounwindFmt.idx (need - 32)) : AbortsH env p i need := by
  rv_autoTH hp stop [] with [hL] using [hP]

set_option rv_sym.heap true in
theorem rustAllocErrorHandler {L : GenF.Rustc.RustAllocErrorHandler.Link}
    (hp : p[i]? = some (GenF.Rustc.RustAllocErrorHandler.tmpl L)) (hL : L.WF p)
    (hP : AbortsH env p L.rdlAllocErrorHandler.idx need) : AbortsH env p i need := by
  rv_autoTH hp stop [] with [hL] using [hP]

set_option rv_sym.heap true in
theorem handleAllocError {L : GenF.Alloc.Alloc.HandleAllocError.Link}
    (hp : p[i]? = some (GenF.Alloc.Alloc.HandleAllocError.tmpl L)) (hL : L.WF p) (hn : 16 ≤ need)
    (hP : AbortsH env p L.rustAllocErrorHandler.idx (need - 16)) : AbortsH env p i need := by
  rv_autoTH hp stop [] with [hL] using [hP]

/-! ## At the image -/

theorem panic_image (env : EnvH) (need : Nat) :
    AbortsH env (liftProg GenF.fns) GenF.Idx.Core.Panicking.Panic need :=
  panic GenF.Core.Panicking.Panic.tmpl_eq GenF.Core.Panicking.Panic.wf (panic_fmt_image env need)

theorem panicBoundsCheck_image (env : EnvH) (need : Nat) :
    AbortsH env (liftProg GenF.fns) GenF.Idx.Core.Panicking.PanicBoundsCheck need :=
  panicBoundsCheck GenF.Core.Panicking.PanicBoundsCheck.tmpl_eq GenF.Core.Panicking.PanicBoundsCheck.wf
    (panic_fmt_image env need)

theorem sliceIndexFail_image (env : EnvH) (need : Nat) :
    AbortsH env (liftProg GenF.fns) GenF.Idx.Core.Slice.Index.SliceIndexFail need :=
  sliceIndexFail GenF.Core.Slice.Index.SliceIndexFail.tmpl_eq GenF.Core.Slice.Index.SliceIndexFail.wf
    (panic_fmt_image env need)

theorem unwrapFailed_image (env : EnvH) (need : Nat) :
    AbortsH env (liftProg GenF.fns) GenF.Idx.Core.Result.UnwrapFailed need :=
  unwrapFailed GenF.Core.Result.UnwrapFailed.tmpl_eq GenF.Core.Result.UnwrapFailed.wf (panic_fmt_image env need)

theorem assertFailedInner_image (env : EnvH) (need : Nat) :
    AbortsH env (liftProg GenF.fns) GenF.Idx.Core.Panicking.AssertFailedInner need :=
  assertFailedInner GenF.Core.Panicking.AssertFailedInner.tmpl_eq GenF.Core.Panicking.AssertFailedInner.wf
    (panic_fmt_image env need)

theorem panicConstDivByZero_image (env : EnvH) (need : Nat) :
    AbortsH env (liftProg GenF.fns) GenF.Idx.Core.Panicking.PanicConst.PanicConstDivByZero need :=
  panicConstDivByZero GenF.Core.Panicking.PanicConst.PanicConstDivByZero.tmpl_eq
    GenF.Core.Panicking.PanicConst.PanicConstDivByZero.wf (panic_fmt_image env need)

theorem assertFailedUsizeUsize_image (env : EnvH) (need : Nat) :
    AbortsH env (liftProg GenF.fns) GenF.Idx.Core.Panicking.AssertFailedUsizeUsize need :=
  assertFailedUsizeUsize GenF.Core.Panicking.AssertFailedUsizeUsize.tmpl_eq
    GenF.Core.Panicking.AssertFailedUsizeUsize.wf (assertFailedInner_image env need)

theorem removeAssertFailed_image (env : EnvH) {need : Nat} (hn : 48 ≤ need) :
    AbortsH env (liftProg GenF.fns) GenF.Idx.Alloc.Vec.VecAnyAny.Remove.AssertFailed need :=
  removeAssertFailed GenF.Alloc.Vec.VecAnyAny.Remove.AssertFailed.tmpl_eq
    GenF.Alloc.Vec.VecAnyAny.Remove.AssertFailed.wf hn (panic_fmt_image env _)

theorem splitOffAssertFailed_image (env : EnvH) {need : Nat} (hn : 48 ≤ need) :
    AbortsH env (liftProg GenF.fns) GenF.Idx.Alloc.Vec.VecAnyAny.SplitOff.AssertFailed need :=
  splitOffAssertFailed GenF.Alloc.Vec.VecAnyAny.SplitOff.AssertFailed.tmpl_eq
    GenF.Alloc.Vec.VecAnyAny.SplitOff.AssertFailed.wf hn (panic_fmt_image env _)

theorem panicNounwindFmt_image (env : EnvH) (need : Nat) :
    AbortsH env (liftProg GenF.fns) GenF.Idx.Core.Panicking.PanicNounwindFmt need :=
  panicNounwindFmt GenF.Core.Panicking.PanicNounwindFmt.tmpl_eq GenF.Core.Panicking.PanicNounwindFmt.wf
    (halt_image env)

theorem rdlAllocErrorHandler_image (env : EnvH) {need : Nat} (hn : 32 ≤ need) :
    AbortsH env (liftProg GenF.fns) GenF.Idx.Rustc.RdlAllocErrorHandler need :=
  rdlAllocErrorHandler GenF.Rustc.RdlAllocErrorHandler.tmpl_eq GenF.Rustc.RdlAllocErrorHandler.wf hn
    (panicNounwindFmt_image env _)

theorem rustAllocErrorHandler_image (env : EnvH) {need : Nat} (hn : 32 ≤ need) :
    AbortsH env (liftProg GenF.fns) GenF.Idx.Rustc.RustAllocErrorHandler need :=
  rustAllocErrorHandler GenF.Rustc.RustAllocErrorHandler.tmpl_eq GenF.Rustc.RustAllocErrorHandler.wf
    (rdlAllocErrorHandler_image env hn)

theorem handleAllocError_image (env : EnvH) {need : Nat} (hn : 48 ≤ need) :
    AbortsH env (liftProg GenF.fns) GenF.Idx.Alloc.Alloc.HandleAllocError need :=
  handleAllocError GenF.Alloc.Alloc.HandleAllocError.tmpl_eq GenF.Alloc.Alloc.HandleAllocError.wf (by omega)
    (rustAllocErrorHandler_image env (by omega))

end Rv64mc.ProofF.Runtime.Panics

/-- info: 'Rv64mc.ProofF.Runtime.Panics.panic_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Runtime.Panics.panic_image

/-- info: 'Rv64mc.ProofF.Runtime.Panics.panicBoundsCheck_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Runtime.Panics.panicBoundsCheck_image

/-- info: 'Rv64mc.ProofF.Runtime.Panics.sliceIndexFail_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Runtime.Panics.sliceIndexFail_image

/-- info: 'Rv64mc.ProofF.Runtime.Panics.unwrapFailed_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Runtime.Panics.unwrapFailed_image

/-- info: 'Rv64mc.ProofF.Runtime.Panics.assertFailedInner_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Runtime.Panics.assertFailedInner_image

/-- info: 'Rv64mc.ProofF.Runtime.Panics.panicConstDivByZero_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Runtime.Panics.panicConstDivByZero_image

/-- info: 'Rv64mc.ProofF.Runtime.Panics.assertFailedUsizeUsize_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Runtime.Panics.assertFailedUsizeUsize_image

/-- info: 'Rv64mc.ProofF.Runtime.Panics.removeAssertFailed_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Runtime.Panics.removeAssertFailed_image

/-- info: 'Rv64mc.ProofF.Runtime.Panics.splitOffAssertFailed_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Runtime.Panics.splitOffAssertFailed_image

/-- info: 'Rv64mc.ProofF.Runtime.Panics.panicNounwindFmt_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Runtime.Panics.panicNounwindFmt_image

/-- info: 'Rv64mc.ProofF.Runtime.Panics.rdlAllocErrorHandler_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Runtime.Panics.rdlAllocErrorHandler_image

/-- info: 'Rv64mc.ProofF.Runtime.Panics.rustAllocErrorHandler_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Runtime.Panics.rustAllocErrorHandler_image

/-- info: 'Rv64mc.ProofF.Runtime.Panics.handleAllocError_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Runtime.Panics.handleAllocError_image
