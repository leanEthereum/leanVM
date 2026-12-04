/-
  Rv64mcFaithful.ProofF.Layout.Flushes.StateDerivedImage

  `Flushes::state_derived`'s total contract at the faithful image: its function in `liftProg fns` is the template at
  the image's link (`tmpl_eq`, `wf`), whose `ALLOCATOR` is at `0xa0002008`, so `total` applies with the proved
  contracts at the image of `allocate_first_fit` and `grow_one` (`alloc_image_c`, on the image's heap, whose end is
  8-aligned), `col` (`Col.total_image`, given the two words of the static data `E::pow`'s image needs) and `halt`.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived
import Rv64mc.GenF.Link.Verifier.Layout.Flushes
import Rv64mc.GenF.Needs
import Rv64mcFaithful.ProofF.Mem.Closure
import Rv64mcFaithful.ProofF.Alloc.Halt
import Rv64mcFaithful.ProofF.Layout.ColImage

namespace Rv64mc.ProofF.Layout.StateDerived

open MachineChecked.RiscV.Lift Rv64mc.ProofF.Shared.Contracts

/-- **`state_derived` of the faithful image is total** (`StateDerivedC`), on the image's allocator, given the two
words of the static data `col`'s image needs, for every `need` at least its generated stack need. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Verifier.Layout.Flushes.StateDerived ≤ need)
    (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    (hd' : (0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ env.data) :
    StateDerivedC env (liftProg GenF.fns) GenF.Idx.Verifier.Layout.Flushes.StateDerived need := by
  obtain ⟨hF, -, -, -, hG⟩ := Mem.Closure.alloc_image_c env (by rw [hae]; decide)
  exact total hae GenF.Verifier.Layout.Flushes.StateDerived.tmpl_eq GenF.Verifier.Layout.Flushes.StateDerived.wf
    rfl (needC := GenF.Needs.Verifier.Layout.Col) (needG := 224)
    (by simp only [GenF.Needs.Verifier.Layout.Flushes.StateDerived, GenF.Needs.Verifier.Layout.Col] at hn ⊢; omega)
    (by simp only [GenF.Needs.Verifier.Layout.Flushes.StateDerived] at hn; omega)
    hF (Col.total_image env hae le_rfl hd hd') (hG 224 (le_refl 224)).2.2.2.1 (Alloc.Halt.halt_image env)

end Rv64mc.ProofF.Layout.StateDerived

/--
info: 'Rv64mc.ProofF.Layout.StateDerived.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.StateDerived.total_image
