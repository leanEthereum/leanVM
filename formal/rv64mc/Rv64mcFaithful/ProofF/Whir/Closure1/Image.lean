/-
  Rv64mcFaithful.ProofF.Whir.Closure1.Image

  **Closure 1 at the faithful image**: its function in `liftProg GenF.fns` is the template at the image's link
  (`tmpl_eq`, `wf`), so `total` applies with every part proved (`b1_proof`, `b2_proof`, `b3_proof`) and every callee
  at the image, at the deepest callee's need `n = 464` (`RingWeight::evaluate`'s). `RingWeight::evaluate`'s contract
  (`RingEvalC`) is not closed yet; it is a hypothesis at its generated need, and drops when its `total_image` lands.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Whir.Closure1.Closure1
import Rv64mcFaithful.ProofF.Whir.Closure1.P1
import Rv64mcFaithful.ProofF.Whir.Closure1.P2
import Rv64mcFaithful.ProofF.Whir.Closure1.P3
import Rv64mcFaithful.ProofF.Multilinear.EqEval
import Rv64mcFaithful.ProofF.Multilinear.EqAboveImage
import Rv64mcFaithful.ProofF.Multilinear.Dot
import Rv64mcFaithful.ProofF.Field.Clmul
import Rv64mcFaithful.ProofF.Alloc.DeallocateImage
import Rv64mcFaithful.ProofF.Alloc.Halt
import Rv64mcFaithful.ProofF.Mem.Closure
import Rv64mc.GenF.Link.Verifier
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Whir.Closure1

open MachineChecked.RiscV.Lift

/-- **Closure 1 of the faithful image meets `Closure1C`**, on the image's allocator, with the class mask `0x8888…`
at `0xa0000348` in `env.data`, from `RingWeight::evaluate`'s contract at its generated need, at every stack need from
the generated `656`. -/
theorem total_image {env : EnvH} {need : Nat} (hae : env.alloc = AllocEnv.image)
    (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    (hRW : RingEvalC env (liftProg GenF.fns) GenF.Idx.Verifier.RingSwitch.RingWeight.Evaluate
      GenF.Needs.Verifier.RingSwitch.RingWeight.Evaluate)
    (hn : GenF.Needs.Verifier.VerifyStackedOpening.Closure1 ≤ need) :
    Closure1C env (liftProg GenF.fns) GenF.Idx.Verifier.VerifyStackedOpening.Closure1 need := by
  have htop : env.alloc.top % 8 = 0 := by rw [hae]; decide
  obtain ⟨haff, -, -, -, -⟩ := Mem.Closure.alloc_image_c env htop
  exact total (n := 464) b1_proof b2_proof b3_proof GenF.Verifier.VerifyStackedOpening.Closure1.tmpl_eq
    GenF.Verifier.VerifyStackedOpening.Closure1.wf hae
    (GenF.Verifier.VerifyStackedOpening.Closure1.wf.d_ALLOCATOR.trans rfl) haff
    (Multilinear.EqEval.total_image env hd (by decide))
    (fun w x live own τ => (hRW w x live own τ).mono_need (by decide))
    (Multilinear.EqAbove.total_image env hae hd (by decide)) (Field.Clmul.total_image env hd (by decide))
    (Multilinear.Dot.total_image env hd (by decide)) (Alloc.Deallocate.total_image env (by decide))
    (Alloc.Halt.halt_image env) (by simp only [GenF.Needs.Verifier.VerifyStackedOpening.Closure1] at hn; omega)

end Rv64mc.ProofF.Whir.Closure1

/-- info: 'Rv64mc.ProofF.Whir.Closure1.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.Closure1.total_image
