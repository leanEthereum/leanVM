/-
  Rv64mc.Proof.WalkC.P48S4

  `walk`'s parts `P48`, `S3` and `S4` combined (pc 258 from `I129C` to `I285C` at pc 570, or the exits at 472 and
  384): `p48D`, `s3D` and `s4D` chained through this worker's strengthened joins `I138D` and `I252D` (`S3Defs`), so
  that the assembly sees only `Defs.lean`'s cuts.

  ## Main definitions

  * `P48S4C`

  ## Main results

  * `p48s4C`
-/

import Rv64mc.Proof.WalkC.P48
import Rv64mc.Proof.WalkC.S3
import Rv64mc.Proof.WalkC.S4

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Goes)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

/-- `P48`, `S3`, `S4` in one: from `I129C` to `I285C`, `X236C` or `X192C`. -/
def P48S4C (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartC env p i need 258 I129C [(570, I285C), (472, X236C), (384, X192C)]

/-- **`P48S4C`** from `p48D`, `s3D`, `s4D`. -/
theorem p48s4C (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need need48 needK needG needC needS needW needD n54 : Nat} (hn : 1264 + need48 ≤ need)
    (hnK : 1264 + needK ≤ need) (hnG : 1264 + needG ≤ need) (hnC : 1264 + needC ≤ need)
    (hnS : 1264 + needS ≤ need) (hnW : 1264 + needW ≤ need) (hnD : 1264 + needD ≤ need)
    (hn54 : 1264 + n54 ≤ need)
    (h48S : WS48 env p L.verifyBusBalance.idx need48)
    (h48T : Bus.BusBalT.specTC env p L.verifyBusBalance.idx need48)
    (h48F : Bus.BusBalW.FnTB env p L.verifyBusBalance.idx need48)
    (hnc : HoldsT env p L.nConstraints.idx needK Layout.TableB.OpPre
      (fun r m r' m' => Spec.Layout.Table.NConstraintsPost r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hncT : Layout.TableT.nConstraintsSpecT env p L.nConstraints.idx needK)
    (hgb : HoldsT env p L.grindingBits.idx needG (fun _ _ => True)
      (fun regs m r' m' => Spec.Transcript.GrindingBits.Post regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hgbT : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needG)
    (hgc : HoldsT env p L.grindCheck.idx needC (Transcript.GrindCheckB.PreBP env)
      (fun r m r' m' => Transcript.GrindCheckB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      GrindCheck.Out)
    (hgcT : Transcript.GrindCheckT.specT env p L.grindCheck.idx needC)
    (hgcF : GrindCheck.spec env p L.grindCheck.idx needC)
    (hsa : HoldsT env p L.sample.idx needS (Transcript.SampleT.PreT env)
      (fun r m r' m' => Transcript.SampleB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Sample.Out)
    (hsaT : Transcript.SampleT.specT env p L.sample.idx needS) (hsaF : Sample.spec env p L.sample.idx needS)
    (hpw : HoldsT env p L.powers.idx needW (Field.PowersB.PreB env)
      (fun regs m r' m' => Field.PowersT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Field.PowersB.powBudget regs m)
      (Spec.Whir.SretOut Layouts.Vec.byteSize))
    (hpwT : Field.PowersT.SpecT env p L.powers.idx needW)
    (hdot : HoldsT env p L.dot.idx needD (Multilinear.DotSafeT.PreS env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hdotT : Multilinear.DotOwnT.specT env p L.dot.idx needD)
    (hne : Keccak.VerifyKeccakT.NeSpecT env p L.dot.idx needD)
    (h54 : WalkB.H54Pt env p L.tableSumcheck.idx n54)
    (hF : Bus.TableSumcheckB.BF.FnTF env p L.tableSumcheck.idx n54) : P48S4C env p i need := by
  intro bc pi pf Q ret top rest regs m hstk hal hW h2 hC hCB hA hCF houts
  have g570 : Goes env p i Q ret top rest regs m 570 (I285C bc pi pf) := houts (570, I285C) (by simp)
  have g472 : Goes env p i Q ret top rest regs m 472 (X236C bc pi pf) := houts (472, X236C) (by simp)
  have g384 : Goes env p i Q ret top rest regs m 384 (X192C bc pi pf) := houts (384, X192C) (by simp)
  have g504 : Goes env p i Q ret top rest regs m 504 (I252D bc pi pf) :=
    s4D p i L hp hL hnD hn54 hdot hdotT hne h54 hF bc pi pf hstk hal hW h2 hC hCB hA hCF fun o ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · exact g570
      · exact g384
  have g276 : Goes env p i Q ret top rest regs m 276 (I138D bc pi pf) :=
    s3D p i L hp hL hnK hnG hnC hnS hnW hnc hncT hgb hgbT hgc hgcT hgcF hsa hsaT hsaF hpw hpwT bc pi pf hstk hal hW
      h2 hC hCB hA hCF fun o ho => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · exact g504
        · exact g384
  exact p48D p i L hp hL hn h48S h48T h48F bc pi pf hstk hal hW h2 hC hCB hA hCF fun o ho => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact g276
    · exact g472

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.p48s4C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.p48s4C
