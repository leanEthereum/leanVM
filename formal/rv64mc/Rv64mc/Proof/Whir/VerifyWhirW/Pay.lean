/-
  Rv64mc.Proof.Whir.VerifyWhirW.Pay

  The open callee obligations of `verify_whir`'s functional proof (batch 1's finding F1, D1) discharged from track
  P3q's contracts with the error's payload: `NsPay` from `NextScalarsPE.specE` (an `Ok` slot's first word is a
  capacity below `2^63`, never the niche), `RoPay` from `ReadOodPE.specE`, `MkPay` from `MerklePE.specAlNE`,
  `DcF` from `DerivePE.FnE` (`dcF_ofE`), and `BasisOk` at the entry from `PreB` and `WhirPreAl` (`basisOk_of_pre`,
  after `EvaluateBasisC.basisOk_of`). `sample_queries`' and `sumcheck`'s are discharged where their forms are built
  (`MidD.sqFE_of`, a form asking the nonzero block length; `FinK.fkScF_ofE`), so no callee obligation is open.

  ## Main results

  * `nsPay_of`, `roPay_of`, `mkPay_of`, `dcF_ofE`, `basisOk_of_pre`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.MidDefs
import Rv64mc.Proof.Whir.VerifyWhirW.RoundN
import Rv64mc.Proof.Whir.VerifyWhirW.Entry
import Rv64mc.Proof.Transcript.NextScalarsPE
import Rv64mc.Proof.Whir.ReadOodPE
import Rv64mc.Proof.Transcript.MerklePE
import Rv64mc.Proof.Whir.DeriveConfigPE
import Rv64mc.Proof.Whir.EvaluateBasisC

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime Rv64mc.Spec.Whir

variable {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}

theorem nsPay_of (h : Transcript.NextScalarsPE.specE env p i need) : NsPay env p i need := fun t =>
  (h t).mono (fun _ _ h => h) (fun regs m r' m' _ ⟨hP, hE⟩ he => by
    unfold NextScalars.Post at hP
    split at hE
    · exact hE
    · rename_i xs t' heq
      rw [heq] at hP
      obtain ⟨⟨ptr, cap, hv, -⟩, -⟩ := hP
      exact absurd he (vec_tag hv)) fun _ _ _ _ h => h

theorem roPay_of (h : Proof.Whir.ReadOodPE.specE env p i need) : RoPay env p i need := fun t =>
  (h t).mono (fun _ _ h => h) (fun _ _ _ _ _ hq => hq.2) fun _ _ _ _ h => h

theorem mkPay_of (h : Proof.Transcript.MerklePE.specAlNE env p i need) : MkPay env p i need := fun t root qs =>
  (h t root qs).mono (fun _ _ h => h) (fun _ _ _ _ _ hq => hq.2) fun _ _ _ _ h => h

/-- `DcF` from `DcW` and `derive_config`'s functional total contract with the error's payload. -/
theorem dcF_ofE (hB : VerifyWhirB.DcW env p i need) (hE : Proof.Whir.DeriveConfigPE.FnE env p i need) :
    DcF env p i need :=
  (hB.and_both hE).mono
    (fun _ _ _ _ ⟨⟨he, hs', hst, hn, hP, hal⟩, hw⟩ => ⟨⟨he, hs', hst, hn, ⟨hP, hP.1⟩, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hR⟩, hc⟩ => ⟨⟨ha, hf, hs, hR.2.1, hR.1.2, hR.2.2⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- **`BasisOk` at `verify_whir`'s entry**: `WhirPre`'s `BasisEnvAt` (the captures at `x16`), `CtxB.sc` and the
    scales' length word from `CapT`. -/
theorem basisOk_of_pre {t : Model.TState} {target : E} {root : List (BitVec 8)}
    {cs : List (Model.StackWeightRust × E)} {scales : List E} {regs : Reg → Word} {m : MachineState}
    (hB : VerifyWhirB.PreB env regs m) (hW : StackedOpening.WhirPreAl env t target root cs scales regs m) :
    BasisOk cs scales (VerifyWhirB.LOf regs) := by
  have hsc := hB.2.sc
  have hsl : m.getMem (m.getMem (regs .x16 + 16#64) + 16#64) = m.getMem (regs .x16 + 8#64) :=
    hB.1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, ⟨-, hc, hcnt, -, sp, scap, hsv, -⟩⟩ := hW.1.1
  have hcL := hc.1
  have hcl : cs.length < 2 ^ 64 := by
    unfold Env.Live at hcL; have := (env.next m).isLt
    simp only [Layouts.StackClaim.byteSize] at hcL; omega
  simp only [StackedOpening.basisClaims, StackedOpening.basisCount, StackedOpening.basisScales,
    BitVec.add_zero] at hc hcnt hsv hsl hsc
  have hn : (m.getMem (regs .x16 + 8#64)).toNat = cs.length := by
    rw [hcnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl]
  have hs : scales.length = cs.length := by
    have := EvaluateBasisC.vec_len hsv
    simp only [List.length_map] at this
    rw [← this, hsl, hn]
  unfold VerifyWhirB.nOf at hsc
  rw [hn] at hsc
  exact EvaluateBasisC.basisOk_of hc hsc hs

end Rv64mc.Proof.Whir.VerifyWhirW
