/-
  Rv64mc.Spec.Runtime.CloneR

  `<Vec<E> as Clone>::clone`'s contract with the result's slot apart from the source (`CloneESpecR`). The template
  writes the slot's header (steps 34 to 36) before it copies the source (`memcpy`, step 40); `CloneESpec` asks both
  `Owned` only, which admits a slot over the source, whose bytes would then be copied after the header overwrote
  them. Every site passes a slot of the caller's frame and a source in the heap (or an empty one): `walk` 353, 429,
  477, `build_layout` 288, `Form::add_scaled` 90, the `Vec<Form>` builders (`spec_extend` 68, `from_elem` 34, 75,
  120, `extend_trusted` 45, `clone` 71), so the slot is apart from the source there.

  ## Main definitions

  * `CloneESpecR`
-/

import Rv64mc.Spec.Runtime.Vec
import Rv64mc.Spec.Transcript.Repr

namespace Rv64mc.Spec.Runtime

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- **`clone`'s contract, the slot apart from the source.** -/
def CloneESpecR (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Holds env p i need
    (fun regs m => SretPre env regs m ∧ env.Owned m (regs .x2) (regs .x11) (Layouts.E.byteSize * (regs .x12).toNat) ∧
      Spec.Transcript.Apart (regs .x10) Layouts.Vec.byteSize (regs .x11) (Layouts.E.byteSize * (regs .x12).toNat))
    (fun regs m _ m' => ∀ xs, EListAt m (regs .x11) xs → regs .x12 = BitVec.ofNat 64 xs.length →
      NewVecE env m m' (regs .x10) xs)
    SretVecOut

end Rv64mc.Spec.Runtime
