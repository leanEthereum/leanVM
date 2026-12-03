/-
  Rv64mcFaithful.ProofF.Keccak.OpenImage

  **`keccak::open` of the faithful image meets `OpenC`** (`total_image`), for every `need` at least its own
  `GenF.Needs` value, on the image's allocator. Its callees are discharged by their image theorems where they exist:
  the allocator's `allocate_first_fit`, `deallocate` and `halt`, T's `memset` and `memcpy`, and the panics; the class
  mask the loops load is `ClassMaskData`'s word.

  It still takes: T's announced `TranscriptAtH.keep` (`TrKeepT`); the contracts with no image theorem yet, each at its
  callee's `GenF.Needs` value: T's `SumcheckC` and F's `EqKernelC` (K's verbatim copy in `Pending.lean`); the part not
  proved yet, `LaneGoal` at the image; and environment facts: the image's allocator and `ClassMaskData`.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Keccak.Open
import Rv64mcFaithful.ProofF.Keccak.Data
import Rv64mcFaithful.ProofF.Mem.Memset
import Rv64mcFaithful.ProofF.Mem.Closure
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Alloc.DeallocateImage
import Rv64mcFaithful.ProofF.Alloc.Halt
import Rv64mcFaithful.ProofF.Runtime.Panics
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending
open Rv64mc.ProofF.Keccak.VerifyLayer (TrKeepT)

/-- **`keccak::open` of the faithful image meets `OpenC`**, from T's announced `TranscriptAtH.keep`, the contracts
with no image theorem yet, `LaneGoal` at the image and environment facts. -/
theorem total_image (hTK : TrKeepT) (env : EnvH) (hae : env.alloc = AllocEnv.image) (hcm : ClassMaskData env)
    (hSC : SumcheckC env (liftProg GenF.fns) GenF.Idx.Verifier.Transcript.Sumcheck
      GenF.Needs.Verifier.Transcript.Sumcheck)
    (hEK : EqKernelC env (liftProg GenF.fns) GenF.Idx.Verifier.Multilinear.EqKernel
      GenF.Needs.Verifier.Multilinear.EqKernel)
    {need : Nat} (hn : GenF.Needs.Verifier.Keccak.Open ≤ need)
    (hL : LaneGoal env (liftProg GenF.fns) GenF.Idx.Verifier.Keccak.Open GenF.Verifier.Keccak.Open.link
      GenF.Needs.Verifier.Transcript.Sumcheck GenF.Needs.Verifier.Multilinear.EqKernel GenF.Needs.Memcpy need) :
    OpenC env (liftProg GenF.fns) GenF.Idx.Verifier.Keccak.Open need := by
  simp only [GenF.Needs.Verifier.Keccak.Open] at hn
  refine total_of hTK hL fun top m hw hal hroom => ⟨GenF.Verifier.Keccak.Open.tmpl_eq,
    GenF.Verifier.Keccak.Open.wf, hae, rfl, Alloc.AllocateFirstFit.total_image env, hSC, hEK,
    Mem.Memset.memset_image env 0, Mem.Closure.memcpy_image env le_rfl, Alloc.Deallocate.total_image env le_rfl,
    Runtime.Panics.sliceIndexFail_image env 0, Runtime.Panics.panicBoundsCheck_image env 0,
    Alloc.Halt.halt_image env, fun k hk => ?_, ?_, ?_, ?_, ?_, hal, hw⟩
  · simp only [GenF.Verifier.Keccak.Open.d_c8_d07a1b83_words, List.length_cons, List.length_nil] at hk
    obtain rfl : k = 0 := by omega
    exact hcm
  all_goals try simp only [GenF.Needs.Verifier.Transcript.Sumcheck, GenF.Needs.Verifier.Multilinear.EqKernel,
    GenF.Needs.Memcpy]
  all_goals omega

end Rv64mc.ProofF.Keccak.Open

/-- info: 'Rv64mc.ProofF.Keccak.Open.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.Open.total_image
