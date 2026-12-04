/-
  Rv64mcFaithful.ProofF.Layout.Flushes.BytecodeImage

  `Flushes::bytecode`'s total contract at the faithful image: its function in `liftProg fns` is the template at the
  image's link (`tmpl_eq`, `wf`), whose `ALLOCATOR` is at `0xa0002008` and whose capacity bound's word is at
  `0xa0000388`, so `total` applies with the proved contracts at the image of `allocate_first_fit` and `deallocate`
  (`alloc_image_c`), `E::pow` (`Field.EPow.total_image`), `spec_extend` (`SpecExtend.total_image`), `col`
  (`Col.total_image`), `counted` (`Counted.total_image`) and `halt`.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode
import Rv64mcFaithful.ProofF.Layout.Flushes.CountedImage
import Rv64mcFaithful.ProofF.Layout.SpecExtendImage
import Rv64mcFaithful.ProofF.Field.EPow
import Rv64mcFaithful.ProofF.Alloc.Halt

namespace Rv64mc.ProofF.Layout.Flushes.Bytecode

open MachineChecked.RiscV.Lift Rv64mc.ProofF.Shared.Contracts

/-- **`bytecode` of the faithful image is total** (`BytecodeFC`), on the image's allocator, given the three words of
the static data `E::pow`'s, `col`'s and `counted`'s images and its own capacity bound read, for every `need` at least
its generated stack need. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Verifier.Layout.Flushes.Bytecode ≤ need)
    (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    (hd' : (0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ env.data)
    (hdc : (0xa0000388#64, 0x0555555555555555#64) ∈ env.data) :
    BytecodeFC env (liftProg GenF.fns) GenF.Idx.Verifier.Layout.Flushes.Bytecode need := by
  obtain ⟨hF, hDe, -, -, -⟩ := Mem.Closure.alloc_image_c env (by rw [hae]; decide)
  have hN : 912 ≤ need := hn
  exact total hae GenF.Verifier.Layout.Flushes.Bytecode.tmpl_eq GenF.Verifier.Layout.Flushes.Bytecode.wf rfl hdc
    (needP := 288) (needS := GenF.Needs.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend)
    (needC := GenF.Needs.Verifier.Layout.Col) (needK := GenF.Needs.Verifier.Layout.Flushes.Counted) (needD := 80)
    (by omega)
    (by unfold GenF.Needs.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend; omega)
    (by unfold GenF.Needs.Verifier.Layout.Col; omega)
    (by unfold GenF.Needs.Verifier.Layout.Flushes.Counted; omega) (by omega)
    hF (Field.EPow.total_image env hd hd' le_rfl) (SpecExtend.total_image env hae le_rfl)
    (Col.total_image env hae le_rfl hd hd') (Counted.total_image env hae le_rfl hd hd' hdc) (hDe 80 le_rfl)
    (Alloc.Halt.halt_image env)

end Rv64mc.ProofF.Layout.Flushes.Bytecode

/--
info: 'Rv64mc.ProofF.Layout.Flushes.Bytecode.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Flushes.Bytecode.total_image
