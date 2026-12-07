/-
  Rv64mc.Proof.Layout.Flushes.Closure3Image

  `flushes_keccak`'s closure 3's total contract at the faithful image: its function in `liftProg fns` is the template
  at the image's link (`tmpl_eq`, `wf`), whose two `ALLOCATOR` addresses are `0xa0002008`, so `total` applies with
  the proved contracts at the image of `col` and `prod` (`Col.total_image`, `Prod.total_image`, given the two words
  of the static data `E::pow`'s image needs), `add_scaled` (`AddScaled.total_image`), `deallocate` and
  `allocate_first_fit` (`alloc_image_c`, on the image's heap, whose end is 8-aligned) and `halt` (`halt_image`).

  ## Main results

  * `total_image`
-/

import Rv64mc.Proof.Layout.Flushes.Closure3
import Rv64mc.Gen.Link.Verifier.Layout
import Rv64mc.Gen.Needs
import Rv64mc.Proof.Mem.Closure
import Rv64mc.Proof.Alloc.Halt
import Rv64mc.Proof.Layout.ColImage
import Rv64mc.Proof.Layout.ProdImage
import Rv64mc.Proof.Layout.AddScaledImage

namespace Rv64mc.Proof.Layout.Closure3

open MachineChecked.RiscV.Lift Rv64mc.Proof.Shared.Contracts

/-- **Closure 3 of the faithful image is total** (`Closure3C`), on the image's allocator, given the two words of the
static data `E::pow`'s image needs, for every `need` at least its generated stack need. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : Gen.Needs.Verifier.Layout.FlushesKeccak.Closure3 ≤ need)
    (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    (hd' : (0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ env.data) :
    Closure3C env (liftProg Gen.fns) Gen.Idx.Verifier.Layout.FlushesKeccak.Closure3 need := by
  obtain ⟨hF, hDe, -⟩ := Mem.Closure.alloc_image_c env (by rw [hae]; decide)
  exact total hae Gen.Verifier.Layout.FlushesKeccak.Closure3.tmpl_eq Gen.Verifier.Layout.FlushesKeccak.Closure3.wf
    rfl rfl (needC := Gen.Needs.Verifier.Layout.Col) (needP := Gen.Needs.Verifier.Layout.Prod)
    (needS := Gen.Needs.Verifier.Layout.Form.AddScaled) (needD := 80)
    (by simp only [Gen.Needs.Verifier.Layout.FlushesKeccak.Closure3, Gen.Needs.Verifier.Layout.Col] at hn ⊢; omega)
    (by simp only [Gen.Needs.Verifier.Layout.FlushesKeccak.Closure3, Gen.Needs.Verifier.Layout.Prod] at hn ⊢
        omega)
    (by simp only [Gen.Needs.Verifier.Layout.FlushesKeccak.Closure3, Gen.Needs.Verifier.Layout.Form.AddScaled]
          at hn ⊢
        omega)
    (by simp only [Gen.Needs.Verifier.Layout.FlushesKeccak.Closure3] at hn; omega)
    (Col.total_image env hae le_rfl hd hd') (Prod.total_image env hae le_rfl hd hd')
    (AddScaled.total_image env hae hd le_rfl) (hDe 80 le_rfl) hF (Alloc.Halt.halt_image env)

end Rv64mc.Proof.Layout.Closure3

/--
info: 'Rv64mc.Proof.Layout.Closure3.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Layout.Closure3.total_image
