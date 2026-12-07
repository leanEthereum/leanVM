/-
  Rv64mc.Proof.Whir.Closure1.Image

  **Closure 1 at the faithful image**: its function in `liftProg Gen.fns` is the template at the image's link
  (`tmpl_eq`, `wf`), so `total` applies with every part proved (`b1_proof`, `b2_proof`, `b3_proof`) and every callee
  at the image, at the deepest callee's need `n = 464` (`RingWeight::evaluate`'s).

  ## Main results

  * `total_image`
-/

import Rv64mc.Proof.Whir.Closure1.Closure1
import Rv64mc.Proof.Whir.Closure1.P1
import Rv64mc.Proof.Whir.Closure1.P2
import Rv64mc.Proof.Whir.Closure1.P3
import Rv64mc.Proof.Whir.RingWeight.Image
import Rv64mc.Proof.Multilinear.EqEval
import Rv64mc.Proof.Multilinear.EqAboveImage
import Rv64mc.Proof.Multilinear.Dot
import Rv64mc.Proof.Field.Clmul
import Rv64mc.Proof.Alloc.DeallocateImage
import Rv64mc.Proof.Alloc.Halt
import Rv64mc.Proof.Mem.Closure
import Rv64mc.Gen.Link.Verifier
import Rv64mc.Gen.Needs
import Rv64mc.Proof.Shared.Contracts.MaskData

namespace Rv64mc.Proof.Whir.Closure1

open MachineChecked.RiscV.Lift

/-- **Closure 1 of the faithful image meets `Closure1C`**, on the image's allocator, with the class masks `0x8888…`
at `0xa0000348` and `0xaaaa…` at `0xa00003e0` in `env.data`, at every stack need from the generated `656`. -/
theorem total_image {env : EnvH} {need : Nat} (hae : env.alloc = AllocEnv.image)
    (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    (hda : Shared.MaskAData env)
    (hn : Gen.Needs.Verifier.VerifyStackedOpening.Closure1 ≤ need) :
    Closure1C env (liftProg Gen.fns) Gen.Idx.Verifier.VerifyStackedOpening.Closure1 need := by
  have htop : env.alloc.top % 8 = 0 := by rw [hae]; decide
  obtain ⟨haff, -, -, -, -⟩ := Mem.Closure.alloc_image_c env htop
  exact total (n := 464) b1_proof b2_proof b3_proof Gen.Verifier.VerifyStackedOpening.Closure1.tmpl_eq
    Gen.Verifier.VerifyStackedOpening.Closure1.wf hae
    (Gen.Verifier.VerifyStackedOpening.Closure1.wf.d_ALLOCATOR.trans rfl) haff
    (Multilinear.EqEval.total_image env hd (by decide))
    (RingWeight.total_image hae hd hda (by decide))
    (Multilinear.EqAbove.total_image env hae hd (by decide)) (Field.Clmul.total_image env hd (by decide))
    (Multilinear.Dot.total_image env hd (by decide)) (Alloc.Deallocate.total_image env (by decide))
    (Alloc.Halt.halt_image env) (by simp only [Gen.Needs.Verifier.VerifyStackedOpening.Closure1] at hn; omega)

end Rv64mc.Proof.Whir.Closure1

/-- info: 'Rv64mc.Proof.Whir.Closure1.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.Closure1.total_image
