/-
  Rv64mcFaithful.ProofF.Layout.Flushes.CountedImage

  `Flushes::counted`'s total contract at the faithful image: its function in `liftProg fns` is the template at the
  image's link (`tmpl_eq`, `wf`), whose `ALLOCATOR` is at `0xa0002008`, so `total` applies with the proved contracts
  at the image of `concat` (`Concat.total_image`, given the word of the static data its bound reads), `deallocate`
  and `grow_one` (`alloc_image_c`, on the image's heap, whose end is 8-aligned) and `col` (`Col.total_image`, given
  the two words of the static data `E::pow`'s image needs).

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Counted
import Rv64mc.GenF.Link.Verifier.Layout.Flushes
import Rv64mc.GenF.Needs
import Rv64mcFaithful.ProofF.Mem.Closure
import Rv64mcFaithful.ProofF.Layout.ColImage
import Rv64mcFaithful.ProofF.Layout.ConcatImage

namespace Rv64mc.ProofF.Layout.Counted

open MachineChecked.RiscV.Lift Rv64mc.ProofF.Shared.Contracts

/-- **`counted` of the faithful image is total** (`CountedC`), on the image's allocator, given the three words of
the static data `concat`'s and `col`'s images need, for every `need` at least its generated stack need. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Verifier.Layout.Flushes.Counted ≤ need)
    (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    (hd' : (0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ env.data)
    (hdc : (0xa0000388#64, 0x0555555555555555#64) ∈ env.data) :
    CountedC env (liftProg GenF.fns) GenF.Idx.Verifier.Layout.Flushes.Counted need := by
  obtain ⟨-, hDe, -, -, hG⟩ := Mem.Closure.alloc_image_c env (by rw [hae]; decide)
  exact total hae GenF.Verifier.Layout.Flushes.Counted.tmpl_eq GenF.Verifier.Layout.Flushes.Counted.wf rfl
    (needK := GenF.Needs.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat) (needD := 80)
    (needC := GenF.Needs.Verifier.Layout.Col) (needG := 224)
    (by simp only [GenF.Needs.Verifier.Layout.Flushes.Counted,
      GenF.Needs.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat] at hn ⊢; omega)
    (by simp only [GenF.Needs.Verifier.Layout.Flushes.Counted] at hn; omega)
    (by simp only [GenF.Needs.Verifier.Layout.Flushes.Counted, GenF.Needs.Verifier.Layout.Col] at hn ⊢; omega)
    (by simp only [GenF.Needs.Verifier.Layout.Flushes.Counted] at hn; omega)
    (Concat.total_image env hae le_rfl hdc) (hDe 80 le_rfl) (Col.total_image env hae le_rfl hd hd')
    (hG 224 (le_refl 224)).2.2.2.1

end Rv64mc.ProofF.Layout.Counted

/--
info: 'Rv64mc.ProofF.Layout.Counted.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Counted.total_image
