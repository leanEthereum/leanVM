/-
  Rv64mcFaithful.ProofF.Layout.Flushes.MemoryColsImage

  `Flushes::memory_cols`' total contract at the faithful image: its function in `liftProg fns` is the template at
  the image's link (`tmpl_eq`, `wf`), whose `ALLOCATOR` is at `0xa0002008`, so `total` applies with the proved
  contracts at the image of `allocate_first_fit` and `deallocate` (`alloc_image_c`), `col` (`Col.total_image`),
  `memory` (`Memory.total_image`) and `halt`.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.MemoryCols
import Rv64mcFaithful.ProofF.Layout.Flushes.MemoryImage

namespace Rv64mc.ProofF.Layout.Flushes.MemoryCols

open MachineChecked.RiscV.Lift Rv64mc.ProofF.Shared.Contracts

/-- **`memory_cols` of the faithful image is total** (`MemoryColsC`), on the image's allocator, given the three words
of the static data `col`'s and `memory`'s images need, for every `need` at least its generated stack need. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Verifier.Layout.Flushes.MemoryCols ≤ need)
    (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    (hd' : (0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ env.data)
    (hdc : (0xa0000388#64, 0x0555555555555555#64) ∈ env.data) :
    MemoryColsC env (liftProg GenF.fns) GenF.Idx.Verifier.Layout.Flushes.MemoryCols need := by
  obtain ⟨hF, hDe, -, -, -⟩ := Mem.Closure.alloc_image_c env (by rw [hae]; decide)
  exact total hae GenF.Verifier.Layout.Flushes.MemoryCols.tmpl_eq GenF.Verifier.Layout.Flushes.MemoryCols.wf rfl
    (needC := GenF.Needs.Verifier.Layout.Col) (needM := GenF.Needs.Verifier.Layout.Flushes.Memory) (needD := 80)
    (by simp only [GenF.Needs.Verifier.Layout.Flushes.MemoryCols, GenF.Needs.Verifier.Layout.Col] at hn ⊢; omega)
    (by simp only [GenF.Needs.Verifier.Layout.Flushes.MemoryCols, GenF.Needs.Verifier.Layout.Flushes.Memory] at hn ⊢
        omega)
    (by simp only [GenF.Needs.Verifier.Layout.Flushes.MemoryCols] at hn; omega)
    hF (Col.total_image env hae le_rfl hd hd') (Memory.total_image env hae le_rfl hd hd' hdc) (hDe 80 le_rfl)
    (Alloc.Halt.halt_image env)

end Rv64mc.ProofF.Layout.Flushes.MemoryCols

/--
info: 'Rv64mc.ProofF.Layout.Flushes.MemoryCols.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Flushes.MemoryCols.total_image
