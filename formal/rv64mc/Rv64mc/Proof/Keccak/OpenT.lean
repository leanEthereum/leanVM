/-
  Rv64mc.Proof.Keccak.OpenT

  `verifier::keccak::open(transcript, shape, claim, first, count, value) -> Result<(Vec<E>, [E; 64], E),
  VerifierError>` is total (`specT`, in `OpenT.Base`): from the transcript (`a1`) `TranscriptAtT` and owned with its
  proof, the `1064`-byte result (`a0`) in a window, aligned, owned, apart from both, and the claim (`a4`) `ClaimT`,
  owned, apart from the transcript and the result, it returns with the transcript `TranscriptAtT` and owned again,
  its proof's address kept, and, unless the result holds `Err` (the niche `-1`), the slot's challenges at the
  result's start a vector (`VecT`), writing at most the result, the sponge and the stream offset besides what it
  allocates, or ends the run with `a0 = 2`. Safety only.

  The parts are in `OpenT.Head` (the return, `vec![None; slot_bits]`, `sumcheck`, the two `eq_kernel`s, the row's
  `memset`), `OpenT.Loop` and `OpenT.Inner` (the three nested loops over the segments, the claim's lanes and a lane's
  weights, each by `Total.loop`, and the row's copy into the result); `total` composes them after the prologue.

  ## Main results

  * `total`
-/

import Rv64mc.Proof.Keccak.OpenT.Inner

namespace Rv64mc.Proof.Keccak.OpenT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Keccak.Open (Link tmpl)

set_option rv_sym.heap true in
/-- **`keccak::open` is total**: the prologue, then the parts. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE needC needF needK needS needP needM needY : Nat}
    (hnE : 1296 + needE ≤ need) (hnC : 1296 + needC ≤ need) (hnF : 1296 + needF ≤ need)
    (hnK : 1296 + needK ≤ need) (hnS : 1296 + needS ≤ need) (hnP : 1296 + needP ≤ need)
    (hnM : 1296 + needM ≤ need) (hnY : 1296 + needY ≤ need)
    (hfe : Runtime.FromElemOptT.FromElemOptSpecT env p L.fromElemGlobal.idx needE)
    (hsc : Transcript.SumcheckT.specT env p L.sumcheck.idx needC)
    (hsf : Aborts env p L.sliceIndexFail.idx needF)
    (hek : Multilinear.EqKernelT.specT env p L.eqKernel.idx needK)
    (hms : Runtime.MemsetT.MemsetSafeT env p L.memset.idx needS)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needY) :
    specT env p i need := by
  rv_autoT hp stop [90] with [hL, (by omega : env.stackLimit.toNat + 1296 ≤ top.toNat)]
  all_goals
    have hC : Ctx env top regs m := hpre_2 ▸ ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13,
      hpre_14⟩, ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, ⟨hpre_21, hpre_22⟩, hpre_23, hpre_24,
      ⟨hpre_25, hpre_26, ⟨hpre_27, ⟨hpre_28, hpre_29, hpre_30, hpre_31⟩, hpre_32⟩,
        ⟨hpre_33, ⟨hpre_34, hpre_35, hpre_36, hpre_37⟩, hpre_38⟩,
        ⟨hpre_39, ⟨hpre_40, hpre_41, hpre_42, hpre_43⟩, hpre_44⟩⟩,
      ⟨hpre_45, hpre_46⟩, hpre_47, hpre_48⟩
    clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18
      hpre_19 hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hpre_25 hpre_26 hpre_27 hpre_28 hpre_29 hpre_30 hpre_31
      hpre_32 hpre_33 hpre_34 hpre_35 hpre_36 hpre_37 hpre_38 hpre_39 hpre_40 hpre_41 hpre_42 hpre_43 hpre_44
      hpre_45 hpre_46 hpre_47 hpre_48
    have hn : 1296 ≤ need := by omega
    have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
    have hret := ret_ok env p i L hp hk hpre_3 hn hpre_49 hpre_50 hpre_2
    have hfin := p326 env p i L hp hL hnY hmc hpre_3 hpre_49 hpre_50 hC
      (p338 env p i L hp hlim hpre_49 hpre_50 hC hret)
    have hout := outer env p i L hp hL hnM hnP hmul hpb hstop hpre_3 hpre_49 hpre_50 hC hfin
    have h90 := p90 env p i L hp hL hnE hfe hstop hpre_3 hpre_49 hpre_50 hC
      (p98 env p i L hp hL hnC hsc hstop hpre_3 hpre_49 hpre_50 hC (e360 env p i L hp hlim hpre_50 hC hret)
        (p126 env p i L hp hL hnF hsf hstop hpre_3 hpre_49 hpre_50 hC
          (p136 env p i L hp hL hnK hek hstop hpre_3 hpre_49 hpre_50 hC
            (p158 env p i L hp hL hnK hek hstop hpre_3 hpre_49 hpre_50 hC
              (p172 env p i L hp hL hnS hms hpre_3 hpre_49 hpre_50 hC
                (p182 env p i L hp hlim hpre_49 hpre_50 hC hfin
                  (p194 env p i L hp hlim hpre_49 hpre_50 hC fun R M h => hout _ R M ⟨_, h, rfl⟩)))))))
    refine h90 _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    iterate 10 · rv_closeT
    · simp only [Runtime.SavedT.Saved]
      simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
    · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
    · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
    · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2
    · simp (disch := decide) only [CntW, Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]

end Rv64mc.Proof.Keccak.OpenT

/-- info: 'Rv64mc.Proof.Keccak.OpenT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenT.total
