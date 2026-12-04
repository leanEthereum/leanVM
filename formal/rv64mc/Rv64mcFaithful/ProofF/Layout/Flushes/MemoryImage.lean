/-
  Rv64mcFaithful.ProofF.Layout.Flushes.MemoryImage

  `Flushes::memory`'s total contract at the faithful image: its function in `liftProg fns` is the template at the
  image's link (`tmpl_eq`, `wf`), whose `ALLOCATOR` is at `0xa0002008`, so `total` applies with the proved contracts
  at the image of `allocate_first_fit` and `deallocate` (`alloc_image_c`), `col` (`Col.total_image`), `counted`
  (`Counted.total_image`) and `halt`.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Memory
import Rv64mcFaithful.ProofF.Layout.Flushes.CountedImage
import Rv64mcFaithful.ProofF.Alloc.Halt

namespace Rv64mc.ProofF.Layout.Flushes.Memory

open MachineChecked.RiscV.Lift Rv64mc.ProofF.Shared.Contracts

/-- **`memory` of the faithful image is total** (`MemoryC`), on the image's allocator, given the three words of the
static data `col`'s and `counted`'s images need, for every `need` at least its generated stack need. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Verifier.Layout.Flushes.Memory ≤ need)
    (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    (hd' : (0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ env.data)
    (hdc : (0xa0000388#64, 0x0555555555555555#64) ∈ env.data) :
    MemoryC env (liftProg GenF.fns) GenF.Idx.Verifier.Layout.Flushes.Memory need := by
  obtain ⟨hF, hDe, -, -, -⟩ := Mem.Closure.alloc_image_c env (by rw [hae]; decide)
  exact total hae GenF.Verifier.Layout.Flushes.Memory.tmpl_eq GenF.Verifier.Layout.Flushes.Memory.wf rfl
    (needC := GenF.Needs.Verifier.Layout.Col) (needK := GenF.Needs.Verifier.Layout.Flushes.Counted) (needD := 80)
    (by simp only [GenF.Needs.Verifier.Layout.Flushes.Memory, GenF.Needs.Verifier.Layout.Col] at hn ⊢; omega)
    (by simp only [GenF.Needs.Verifier.Layout.Flushes.Memory, GenF.Needs.Verifier.Layout.Flushes.Counted] at hn ⊢
        omega)
    (by simp only [GenF.Needs.Verifier.Layout.Flushes.Memory] at hn; omega)
    hF (Col.total_image env hae le_rfl hd hd') (Counted.total_image env hae le_rfl hd hd' hdc) (hDe 80 le_rfl)
    (Alloc.Halt.halt_image env)

end Rv64mc.ProofF.Layout.Flushes.Memory

/--
info: 'Rv64mc.ProofF.Layout.Flushes.Memory.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Flushes.Memory.total_image
