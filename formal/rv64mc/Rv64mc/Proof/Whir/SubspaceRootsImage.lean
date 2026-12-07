/-
  Rv64mc.Proof.Whir.SubspaceRootsImage

  **`subspace_roots` of the faithful image meets `SubspaceRootsC`** (`total_image`), on the image's allocator, from
  `memmove`'s contract (`Shared.MemmoveGH`) and `memcpy`'s (`BytecodeNew.MemcpyGH`, for `grow_one`'s
  reallocation), and the word of static data the code loads its eight-bit mask from; `allocate_first_fit`,
  `deallocate`, `grow_one`, `halt` and `capacity_overflow` are the image's.

  ## Main results

  * `total_image`
-/

import Rv64mc.Proof.Whir.SubspaceRoots
import Rv64mc.Proof.Alloc.AllocateFirstFitImage
import Rv64mc.Proof.Alloc.DeallocateImage
import Rv64mc.Proof.Alloc.ImageM
import Rv64mc.Proof.Alloc.Halt
import Rv64mc.Proof.BytecodeNew.Total
import Rv64mc.Gen.Link.Verifier.Whir
import Rv64mc.Gen.Needs

namespace Rv64mc.Proof.Whir.SubspaceRoots

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.Heap

/-- **`subspace_roots` of the faithful image meets `SubspaceRootsC`**, from `memmove`'s and `memcpy`'s contracts, at
every stack of at least `0x1d0` bytes above `memmove`'s and the allocator's grows' (`max 224 (144 + needC)`), so at
`Gen.Needs.Verifier.Whir.SubspaceRoots` (`0x1d0 + 224`) with both at their image need. -/
theorem total_image {env : EnvH} (hae : env.alloc = AllocEnv.image)
    (hdat : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data) {needM needC : Nat}
    (hM : Shared.MemmoveGH env (liftProg Gen.fns) Gen.Idx.Memmove needM)
    (hC : Rv64mc.Proof.BytecodeNew.MemcpyGH env (liftProg Gen.fns) Gen.Idx.Memcpy needC) {need : Nat}
    (hnM : 0x1d0 + needM ≤ need) (hnC : 0x1d0 + max 224 (144 + needC) ≤ need) :
    SubspaceRootsC env (liftProg Gen.fns) Gen.Idx.Verifier.Whir.SubspaceRoots need := by
  have htop : env.alloc.top % 8 = 0 := by rw [hae]; rfl
  obtain ⟨haff, hde, -, -, hg⟩ := Alloc.alloc_image_m env (BytecodeNew.memcpyH_of_G htop hC)
  exact total Gen.Verifier.Whir.SubspaceRoots.tmpl_eq Gen.Verifier.Whir.SubspaceRoots.wf hae rfl rfl hdat haff
    (Alloc.Halt.halt_image env) (Alloc.Halt.capacity_overflow_image env 0) hM
    (hg (max 224 (144 + needC)) (by omega) (by omega)).2.1 (hde 80 le_rfl) hnM (by omega) (by omega)

/-- The theorem applies at the generated need, with `memmove` and `memcpy` at theirs. -/
example {env : EnvH} (hae : env.alloc = AllocEnv.image) (hdat : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    (hM : Shared.MemmoveGH env (liftProg Gen.fns) Gen.Idx.Memmove 16)
    (hC : Rv64mc.Proof.BytecodeNew.MemcpyGH env (liftProg Gen.fns) Gen.Idx.Memcpy 16) :
    SubspaceRootsC env (liftProg Gen.fns) Gen.Idx.Verifier.Whir.SubspaceRoots
      Gen.Needs.Verifier.Whir.SubspaceRoots :=
  total_image hae hdat hM hC (by decide) (by decide)

end Rv64mc.Proof.Whir.SubspaceRoots

/-- info: 'Rv64mc.Proof.Whir.SubspaceRoots.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.SubspaceRoots.total_image
