/-
  Rv64mc.Proof.Layout.AddScaledImage

  `Form::add_scaled`'s total contract at the faithful image: its function in `liftProg fns` is the template at the
  image's link (`tmpl_eq`, `wf`), whose `ALLOCATOR` is at `0xa0002008`, so `total` applies with the proved contracts
  at the image of `allocate_first_fit` and `grow_one` (`alloc_image_c`, on the image's heap, whose end is 8-aligned),
  `memcpy`, `clmul` (given its class mask in the static data), `memmove`, `memcmp` and `halt`.

  ## Main results

  * `total_image`
-/

import Rv64mc.Proof.Layout.AddScaled
import Rv64mc.Gen.Link.Verifier.Layout.Form
import Rv64mc.Gen.Needs
import Rv64mc.Proof.Mem.Closure
import Rv64mc.Proof.Mem.Memcmp
import Rv64mc.Proof.Field.Clmul
import Rv64mc.Proof.Alloc.Halt
import Rv64mc.Proof.Layout.AddScaledBudget

namespace Rv64mc.Proof.Layout.AddScaled

open MachineChecked.RiscV.Lift Rv64mc.Proof.Shared.Contracts

/-- **`add_scaled` of the faithful image is total** (`AddScaledC`), on the image's allocator, given `clmul`'s class
mask in the static data, for every `need` at least its generated stack need. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image)
    (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data) {need : Nat}
    (hn : Gen.Needs.Verifier.Layout.Form.AddScaled ≤ need) :
    AddScaledC env (liftProg Gen.fns) Gen.Idx.Verifier.Layout.Form.AddScaled need := by
  obtain ⟨hF, -, -, -, hG⟩ := Mem.Closure.alloc_image_c env (by rw [hae]; decide)
  exact total hae Gen.Verifier.Layout.Form.AddScaled.tmpl_eq Gen.Verifier.Layout.Form.AddScaled.wf rfl
    (needM := 16) (needC := 160) (needG := 224) (needV := 16)
    (by simp only [Gen.Needs.Verifier.Layout.Form.AddScaled] at hn; omega)
    hF (Alloc.Halt.halt_image env) (Mem.Closure.memcpy_image env (le_refl 16))
    (Field.Clmul.total_image env hd (le_refl 160)) (hG 224 (le_refl 224)).2.2.2.2.2.1
    (Mem.Closure.memmove_image env (le_refl 16)) (Mem.Memcmp.memcmp_image env 0)

end Rv64mc.Proof.Layout.AddScaled

/--
info: 'Rv64mc.Proof.Layout.AddScaled.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Layout.AddScaled.total_image
