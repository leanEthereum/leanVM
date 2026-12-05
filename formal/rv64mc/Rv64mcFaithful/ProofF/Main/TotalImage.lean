/-
  Rv64mcFaithful.ProofF.Main.TotalImage

  **`main` of the faithful image meets `MainC`** (`BoolVerdict` side: this module imports the budget modules). Its
  function in `liftProg fns` is the template at the image's link (`tmpl_eq`, `wf`), whose `ALLOCATOR` is at
  `0xa0002008`, so `total` applies with the callees' contracts at the image: `Bytecode::new`'s
  (`Hash.Closed.newContract_image_le`, from `TAG`'s two words and `keccak_f`'s tables in the static data),
  `allocate_first_fit`'s, `deallocate`'s, `capacity_overflow`'s and `halt`'s, with `walk`'s `WalkC` a hypothesis. The
  budget facts are discharged here only, by `mainFits`.

  ## Main results

  * `total_image`: `MainC` at the image, from `WalkC`
-/

import Rv64mcFaithful.ProofF.Main.Total
import Rv64mcFaithful.ProofF.Main.FitsBudget
import Rv64mcFaithful.ProofF.Hash.Closed
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Alloc.DeallocateImage
import Rv64mcFaithful.ProofF.Alloc.Halt
import Rv64mc.GenF.Link.Misc

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift
open Rv64mc.ProofF.Shared (KeccakFData)
open Rv64mc.ProofF.Walk (WalkC)

/-- **`main` of the faithful image meets `MainC`**, for every stack of at least `GenF.Needs.Main` bytes, on an
environment whose static data hold `TAG`'s two words, `keccak_f`'s tables and the two words `main` loads (the
stream's and the paths' capacity bounds), from `walk`'s `WalkC` at its stack. -/
theorem total_image (env : EnvH) (htag0 : (0xa0000fc0#64, 0x762d6d766e61656c#64) ∈ env.data)
    (htag1 : (0xa0000fc8#64, 0x31#64) ∈ env.data) (hdata : KeccakFData env) (hsl : env.stackLimit.toNat % 8 = 0)
    (hd1 : (0xa0000388#64, 0x0555555555555555#64) ∈ env.data)
    (hd2 : (0xa0000330#64, 0x0249249249249249#64) ∈ env.data) {need : Nat} (hn : GenF.Needs.Main ≤ need)
    (hW : WalkC env (liftProg GenF.fns) GenF.Idx.Verifier.Walk GenF.Needs.Verifier.Walk) :
    MainC env (liftProg GenF.fns) GenF.Idx.Main need := by
  intro he
  have hn' : 36688 ≤ need := hn
  have hC : Callees env (liftProg GenF.fns) GenF.Main.link need :=
    { new := ⟨_, Hash.Closed.newContract_image_le he htag0 htag1 hdata hsl le_rfl, by
        unfold BytecodeNew.needNew; omega⟩
      aff := Alloc.AllocateFirstFit.total_image env
      dealloc := ⟨80, Alloc.Deallocate.total_image env le_rfl, by omega⟩
      walk := ⟨_, hW, by unfold GenF.Needs.Verifier.Walk; omega⟩
      capOvf := Alloc.Halt.capacity_overflow_image env 0
      halt := Alloc.Halt.halt_image env }
  exact total GenF.Main.tmpl_eq GenF.Main.wf (GenF.Main.wf_d_ALLOCATOR.trans rfl) hn
    (GenF.Main.wf_d_c8_d6dfd6bc ▸ hd1) (GenF.Main.wf_d_c8_b47f51f3 ▸ hd2) hC mainFits he

/-- info: 'Rv64mc.ProofF.Main.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms total_image

end Rv64mc.ProofF.Main
