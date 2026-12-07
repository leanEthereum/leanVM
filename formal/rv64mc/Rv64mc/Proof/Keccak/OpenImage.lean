/-
  Rv64mc.Proof.Keccak.OpenImage

  **`keccak::open` of the faithful image meets `OpenC`** (`total_image`), for every `need` at least its own
  `Gen.Needs` value, on the image's allocator. Its callees are discharged by their image theorems where they exist:
  the allocator's `allocate_first_fit`, `deallocate` and `halt`, T's `memset` and `memcpy`, and the panics; the class
  mask the loops load is `ClassMaskData`'s word.

  It still takes: T's announced `TranscriptAtH.keep` (`TrKeepT`); the contracts with no image theorem yet, each at its
  callee's `Gen.Needs` value: T's `SumcheckC` and F's `EqKernelC` (K's verbatim copy in `Pending.lean`); and
  environment facts: the image's allocator and `ClassMaskData`.

  ## Main results

  * `total_image`
-/

import Rv64mc.Proof.Keccak.Open
import Rv64mc.Proof.Keccak.Data
import Rv64mc.Proof.Mem.Memset
import Rv64mc.Proof.Mem.Closure
import Rv64mc.Proof.Alloc.AllocateFirstFitImage
import Rv64mc.Proof.Alloc.DeallocateImage
import Rv64mc.Proof.Alloc.Halt
import Rv64mc.Proof.Runtime.Panics
import Rv64mc.Gen.Needs

namespace Rv64mc.Proof.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.Proof.Shared Rv64mc.Proof.Keccak.Pending
open Rv64mc.Proof.Keccak.VerifyLayer (TrKeepT)

/-- **`keccak::open` of the faithful image meets `OpenC`**, from T's announced `TranscriptAtH.keep`, the contracts
with no image theorem yet and environment facts. -/
theorem total_image (hTK : TrKeepT) (env : EnvH) (hae : env.alloc = AllocEnv.image) (hcm : ClassMaskData env)
    (hSC : SumcheckC env (liftProg Gen.fns) Gen.Idx.Verifier.Transcript.Sumcheck
      Gen.Needs.Verifier.Transcript.Sumcheck)
    (hEK : EqKernelC env (liftProg Gen.fns) Gen.Idx.Verifier.Multilinear.EqKernel
      Gen.Needs.Verifier.Multilinear.EqKernel)
    {need : Nat} (hn : Gen.Needs.Verifier.Keccak.Open ≤ need) :
    OpenC env (liftProg Gen.fns) Gen.Idx.Verifier.Keccak.Open need := by
  simp only [Gen.Needs.Verifier.Keccak.Open] at hn
  refine total_of (nS := Gen.Needs.Verifier.Transcript.Sumcheck) (nE := Gen.Needs.Verifier.Multilinear.EqKernel)
    (nC := Gen.Needs.Memcpy) hTK fun top m hw hal hroom => ⟨Gen.Verifier.Keccak.Open.tmpl_eq,
    Gen.Verifier.Keccak.Open.wf, hae, rfl, Alloc.AllocateFirstFit.total_image env, hSC, hEK,
    Mem.Memset.memset_image env 0, Mem.Closure.memcpy_image env le_rfl, Alloc.Deallocate.total_image env le_rfl,
    Runtime.Panics.sliceIndexFail_image env 0, Runtime.Panics.panicBoundsCheck_image env 0,
    Alloc.Halt.halt_image env, fun k hk => ?_, ?_, ?_, ?_, ?_, hal, hw⟩
  · simp only [Gen.Verifier.Keccak.Open.d_c8_d07a1b83_words, List.length_cons, List.length_nil] at hk
    obtain rfl : k = 0 := by omega
    exact hcm
  all_goals try simp only [Gen.Needs.Verifier.Transcript.Sumcheck, Gen.Needs.Verifier.Multilinear.EqKernel,
    Gen.Needs.Memcpy]
  all_goals omega

end Rv64mc.Proof.Keccak.Open

/-- info: 'Rv64mc.Proof.Keccak.Open.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.Open.total_image
