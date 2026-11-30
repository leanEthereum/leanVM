/-
  Rv64mc.Proof.Keccak.VerifyKeccakB.TailCalls

  The callees of `verify_keccak`'s last parts (labels 441 to 65) with no abort, sealed as `VerifyKeccakT`'s are: each
  wrapper's precondition is `VerifyKeccakT`'s sealed one with what the callee's no-abort contract reads (the counts,
  the claim's shape, the slices' `Placed`) and `XK` within a running bound `c`; its postcondition is
  `VerifyKeccakT`'s with `NEXT` within `c` plus the callee's budget and what the later code reads (the tag, the
  lengths). `tag_callC` and `tag_callR` keep the transcript's tag across a call writing the frame or the result.

  ## Main definitions

  * `ScPreB`, `ScPostB`, `OpPreC`, `OpPostC`, `McPreB`, `McPostB`, `NssPreB`, `NssPostB`, `MlPreB`, `MlPostB`,
    `DtPreC`, `DtPostC`, `CrPreB`, `CrPostB`

  ## Main results

  * `tag_callC`, `tag_callR`, `scB_sealed`, `opB_sealed`, `mcB_sealed`, `nssB_sealed`, `mlB_sealed`, `dtB_sealed`,
    `crB_sealed`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakB.Defs
import Rv64mc.Proof.Keccak.VerifyKeccakT.Inputs
import Rv64mc.Proof.Keccak.VerifyKeccakT.Tail3

namespace Rv64mc.Proof.Keccak.VerifyKeccakB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerB (ClaimOk)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}

/-- **The tag kept by a call writing only the frame.** -/
theorem tag_callC {out' : Word → Prop} (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hf : env.Frame (top + 18446744073709549072#64) out' M X)
    (hout : ∀ a, out' a → top.toNat - 2544 ≤ a.toNat ∧ a.toNat < top.toNat) :
    X.getMem (regs .x11) = M.getMem (regs .x11) := by
  have hlay := env.layout
  have h1 := hC.tO.1.1
  have hn0 := hB.1.1.1
  have hnM := hB.1.1.2.1
  have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
  simp only [Layouts.Transcript.byteSize] at h1
  rcases h1 with h | h
  · exact hf.getMem_below_next hnM (by omega) fun ho => by have := hout _ ho; omega
  · exact hf.getMem_above (by omega) (by omega) fun ho => by have := hout _ ho; omega

/-- **The tag kept by a call writing only the result.** -/
theorem tag_callR {out' : Word → Prop} (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hf : env.Frame (top + 18446744073709549072#64) out' M X)
    (hout : ∀ a, out' a → InRange (regs .x10) 88 a) :
    X.getMem (regs .x11) = M.getMem (regs .x11) := by
  have hlay := env.layout
  have h1 := hC.tO.1.1
  have hA := hC.apST
  have hn0 := hB.1.1.1
  have hnM := hB.1.1.2.1
  have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
  unfold Apart at hA
  simp only [Layouts.Transcript.byteSize] at h1 hA
  have hno : ¬ out' (regs .x11) := fun ho => by have := hout _ ho; unfold InRange at this; omega
  rcases h1 with h | h
  · exact hf.getMem_below_next hnM (by omega) hno
  · exact hf.getMem_above (by omega) (by omega) hno

/-! ### `sumcheck` -/

/-- `sumcheck`'s arguments with no abort, sealed: `ScPre`, count `3`, `4` rounds, `XK` within `c`. -/
@[irreducible] def ScPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word) (c : Nat)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  ScPre env ret top regs m s r M' ∧ r .x14 = 3#64 ∧ r .x16 = 4#64 ∧ XK env regs m c M'

/-- After `sumcheck` with no abort, sealed: `ScPost`, `NEXT` within `c + bSc4`, unless `Err` the tag `0` and `4`
    challenges. -/
@[irreducible] def ScPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word) (c : Nat)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  ScPost env ret top regs m s r M' r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + (c + bSc4) ∧
    (m'.getMem (top + s) ≠ 18446744073709551615#64 →
      m'.getMem (regs .x11) = 0#64 ∧ (m'.getMem (top + s + 16#64)).toNat = 4)

/-- **`sumcheck`'s no-abort contract at a call** into `top + s`, from `ScPreB` to `ScPostB`. -/
theorem scB_sealed {p : Lprog (Op Reg) Reg} {j needC : Nat} (hsc : OpenB.ScW env p j needC)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) {s : Word} (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + 40 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0) {c : Nat}
    (hfit : (env.next m).toNat + (c + bSc4) ≤ env.heapEnd.toNat) :
    HoldsT env p j needC (ScPreB env ret top regs m s c) (ScPostB env ret top regs m s c)
      Transcript.SumcheckT.Out := by
  have hsl := slot_eq hlim hs1
  have hbud : ∀ r : Reg → Word, ∀ M', r .x14 = 3#64 → r .x16 = 4#64 →
      Transcript.SumcheckB.scBudget r M' = bSc4 := fun r M' e14 e16 => by
    simp only [Transcript.SumcheckB.scBudget, bSc4, e14, e16, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  refine Isa.TContract.mono hsc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold ScPreB at hcp
    obtain ⟨hcp, e14, e16, hx⟩ := hcp
    unfold ScPre at hcp
    obtain ⟨e2, e10, e11, heq, hB⟩ := hcp
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hC.tO hB hlim htop (a := top + s) (n := 40) (by omega) (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Transcript.SumcheckT.PreT, e2, e10, e11]
      exact ⟨hB.2.1, hB.2.2.1.mono (by tn), hw, by rw [hsl]; omega, ho, hap1, hap2, heq⟩
    · rw [e11]; exact hx.2
    · rw [e11]; exact sp_at hCB hC hB hlim
    · rw [e14]; decide
    · unfold Fits; rw [hbud r M' e14 e16]; have := hx.1; omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold ScPreB at hcp
    obtain ⟨hcp, e14, e16, hx⟩ := hcp
    have hcp' := hcp
    unfold ScPre at hcp'
    obtain ⟨e2, e10, e11, -, hB⟩ := hcp'
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    obtain ⟨⟨hP, htg⟩, hn⟩ := hP
    rw [hbud r M' e14 e16] at hn
    unfold ScPostB ScPost
    rw [Transcript.SumcheckT.PostT, e10, e11] at hP
    rw [e10, e11] at htg
    obtain ⟨b, f⟩ := tr_post hC.tO hB hlim hs1 hs2 hf hc hst e10 e11 hP.1.1
    refine ⟨⟨b, f, fun h => (hP.2.2.2 h).1⟩, by have := hx.1; omega, fun h => ⟨htg h, ?_⟩⟩
    have hl := (hP.2.2.2 h).2
    rw [Runtime.VecHdrT.vecLen_eq, e16] at hl
    rw [hl]; rfl

/-! ### `keccak::open` -/

/-- `open`'s arguments with no abort, sealed: `OpPre`, `log_steps` and `depth`, `first + count ≤ 2`, the claim
    `ClaimOk` with `n` points, `XK` within `c`. -/
@[irreducible] def OpPreC (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s cl : Word)
    (c : Nat) (r : Reg → Word) (M' : MachineState) : Prop :=
  OpPre env ret top regs m s cl r M' ∧ r .x12 = regs .x15 ∧ r .x13 = regs .x13 ∧
    (r .x15).toNat + (r .x16).toNat ≤ 2 ∧ ClaimOk M' (top + cl) (nK regs) ∧ XK env regs m c M'

/-- After `open` with no abort, sealed: `OpPost`, `NEXT` within `c + bOp`, unless `Err` the slot's `6` challenges and
    the tag `0`. -/
@[irreducible] def OpPostC (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word) (c : Nat)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  OpPost env ret top regs m s r M' r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + (c + bOp) ∧
    (m'.getMem (top + s) ≠ 18446744073709551615#64 →
      m'.getMem (top + s + 16#64) = 6#64 ∧ m'.getMem (regs .x11) = 0#64)

/-- **`open`'s no-abort contract at a call** into `top + s` on the claim `top + cl`, from `OpPreC` to `OpPostC`. -/
theorem opB_sealed {p : Lprog (Op Reg) Reg} {j needO : Nat} (hop : OpW env p j needO)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m) (h4 : 4 ≤ (regs .x15).toNat)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    {s cl : Word} (hs1 : 18446744073709549072 ≤ s.toNat) (hs2 : s.toNat + 1064 ≤ 18446744073709551512)
    (hs8 : s.toNat % 8 = 0)
    (hc1 : 18446744073709549072 ≤ cl.toNat) (hc2 : cl.toNat + 88 ≤ 18446744073709551512)
    (hcs : cl.toNat + 88 ≤ s.toNat ∨ s.toNat + 1064 ≤ cl.toNat) {c : Nat}
    (hfit : (env.next m).toNat + (c + bOp) ≤ env.heapEnd.toNat) :
    HoldsT env p j needO (OpPreC env ret top regs m s cl c) (OpPostC env ret top regs m s c) OpenT.Out := by
  have hsl := slot_eq hlim hs1
  have hcl := slot_eq hlim hc1
  refine Isa.TContract.mono hop (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold OpPreC at hcp
    obtain ⟨hcp, e12, e13, hfc, hok, hx⟩ := hcp
    unfold OpPre at hcp
    obtain ⟨e2, e10, e11, e14, hcl', hB⟩ := hcp
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hC.tO hB hlim htop (a := top + s) (n := 1064) (by omega) (by omega)
    obtain ⟨-, hoc, hapc, -⟩ := frs hC.tO hB hlim htop (a := top + cl) (n := 88) (by omega) (by omega)
    obtain ⟨hmu, hpt, hwt⟩ := hok
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfc, ?_⟩
    · unfold OpenT.PreT
      rw [e2, e10, e11, e14]
      refine ⟨hB.2.1, hB.2.2.1.mono (by tn), hw, by rw [hsl]; omega, ho, hap1, hap2, hcl', hoc, hapc, ?_⟩
      unfold Apart; rw [hsl, hcl]; omega
    · rw [e11]; exact hx.2
    · rw [e11]; exact sp_at hCB hC hB hlim
    · rw [e13]; exact hCB.d1
    · rw [e13]; exact hCB.d2
    · rw [e12]; exact h4
    · rw [e14, e12, hpt]; unfold nK; omega
    · rw [e14]; exact hwt
    · unfold Fits OpenB.opBudget; have := hx.1; unfold bOp at hfit; omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold OpPreC at hcp
    obtain ⟨hcp, -, -, -, -, hx⟩ := hcp
    unfold OpPre at hcp
    obtain ⟨e2, e10, e11, -, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    obtain ⟨⟨hP, hX'⟩, hn⟩ := hP
    unfold OpPostC OpPost
    unfold OpenT.PostT at hP
    unfold OpenB.PostX at hX'
    rw [e10, e11] at hP hX'
    obtain ⟨b, f⟩ := tr_post hC.tO hB hlim hs1 hs2 hf hc hst e10 e11 hP.1.1
    refine ⟨⟨b, f, hP.2.2.2⟩, ?_, hX'⟩
    unfold OpenB.opBudget at hn; unfold bOp; have := hx.1; omega

/-! ### `memcpy` -/

/-- The row's copy with `XK`, sealed. -/
@[irreducible] def McPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (c : Nat)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  McPre env ret top regs m r M' ∧ XK env regs m c M'

/-- After the row's copy, sealed: `McPost`, `XK` kept. -/
@[irreducible] def McPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (c : Nat)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  McPost env ret top regs m r M' r' m' ∧ XK env regs m c m'

/-- **`memcpy`'s contract at the row's copy**, from `McPreB` to `McPostB`. -/
theorem mcB_sealed {p : Lprog (Op Reg) Reg} {j needY : Nat} (hmc : McW env p j needY)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) {c : Nat} :
    HoldsT env p j needY (McPreB env ret top regs m c) (McPostB env ret top regs m c) CopyOut := by
  have e10 : (top + 18446744073709549424#64).toNat = top.toNat - 2544 + 352 := by tn
  have e11 : (top + 18446744073709550472#64).toNat = top.toNat - 2544 + 1400 := by tn
  have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
  refine Isa.TContract.mono hmc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold McPreB McPre at hcp
    obtain ⟨⟨e2, h10, h11, h12, hB⟩, -⟩ := hcp
    have hlay := env.layout
    unfold CopyPreT CopyPre NoWrap OffStack
    rw [e2, h10, h11, h12, e10, e11, hsp]
    simp only [show (1024#64 : Word).toNat = 1024 from rfl]
    refine ⟨⟨by omega, by omega, fun _ b h1 h2 => ?_⟩, .inr ⟨.inr ⟨by omega, by omega⟩, .inr (by omega),
      Runtime.MemsetT.InWin.inWindow (Or.inr ⟨by omega, by omega⟩) hW', .inr (by omega)⟩⟩
    unfold InRange at h1 h2
    rw [e10] at h1
    rw [e11] at h2
    omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold McPreB McPre at hcp
    obtain ⟨⟨e2, h10, -, h12, hB⟩, hx⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    obtain ⟨-, hn⟩ := hP
    unfold McPostB McPost
    have hin : ∀ a, CopyOut r M' a → top.toNat - 2544 + 352 ≤ a.toNat ∧ a.toNat < top.toNat - 2544 + 352 + 1024 :=
      fun a h => by
        have := Runtime.VecHdrT.copyOut_in (P := top + 18446744073709549424#64) (n := 1024) h10
          (by rw [h12]; rfl) (by rw [e10]; omega) h
        rw [e10] at this
        exact this
    have hso : ∀ a, CopyOut r M' a → top.toNat - 2544 ≤ a.toNat ∧ a.toNat + 104 < top.toNat := fun a h => by
      have := hin a h; omega
    have hnM := hB.1.1.2.1
    refine ⟨⟨base_post hB hlim hf hc hst (fun a h => .inl (hso a h))
      (sponge_keep (out' := CopyOut r M') hB hlim (fun a h1 h2 => ?_) hso),
      fkeep_of hC.tO hB hlim hf fun a h => .inl ?_⟩, by have := hx.1; omega,
      (tag_callC hC hB hlim hf fun a h => ⟨(hso a h).1, by have := hso a h; omega⟩).trans hx.2⟩
    · rcases h1 with h1 | h1
      · exact hf.getMem_below_next hnM h1 h2
      · exact hf.getMem_above (by omega) h1 h2
    · have := hin a h
      simp only [BitVec.toNat_ofNat]
      omega

/-! ### `next_scalars` -/

/-- `next_scalars`' arguments with no abort, sealed: `TrPre`, count `64`, `XK` within `c`. -/
@[irreducible] def NssPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word) (c : Nat)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  TrPre env ret top regs m s r M' ∧ r .x12 = 64#64 ∧ XK env regs m c M'

/-- After `next_scalars` with no abort, sealed: `NssPost`, `XK` within `c + bNs64`, unless `Err` `64` scalars. -/
@[irreducible] def NssPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word) (c : Nat)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  NssPost env ret top regs m s r M' r' m' ∧ XK env regs m (c + bNs64) m' ∧
    (m'.getMem (top + s) ≠ 18446744073709551615#64 → (m'.getMem (top + s + 16#64)).toNat = 64)

/-- **`next_scalars`' no-abort contract at a call** into `top + s`, from `NssPreB` to `NssPostB`. -/
theorem nssB_sealed {p : Lprog (Op Reg) Reg} {j needS : Nat} (hns : VerifyLayerB.NsW env p j needS)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) {s : Word} (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + 24 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0) {c : Nat}
    (hfit : (env.next m).toNat + (c + bNs64) ≤ env.heapEnd.toNat) :
    HoldsT env p j needS (NssPreB env ret top regs m s c) (NssPostB env ret top regs m s c)
      (NextScalar.Out Layouts.ResultVecE.byteSize) := by
  have hsl := slot_eq hlim hs1
  have hbud : ∀ r : Reg → Word, ∀ M', r .x12 = 64#64 → Transcript.NextScalarsB.nsBudget r M' = bNs64 :=
    fun r M' e12 => by
      simp only [Transcript.NextScalarsB.nsBudget, bNs64, e12, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  refine Isa.TContract.mono hns (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold NssPreB at hcp
    obtain ⟨hcp, e12, hx⟩ := hcp
    unfold TrPre at hcp
    obtain ⟨e2, e10, e11, hB⟩ := hcp
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hC.tO hB hlim htop (a := top + s) (n := 24) (by omega) (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold Transcript.NextScalarsT.PreT Transcript.NextScalarT.PreT Transcript.NextSafeT.PreT
      rw [e2, e10, e11]
      exact ⟨⟨hB.2.1, hB.2.2.1.mono (by tn), hw, by rw [hsl]; omega, hap1, hap2⟩, ho⟩
    · rw [e11]; exact hx.2
    · rw [e11]; exact sp_at hCB hC hB hlim
    · unfold Fits; rw [hbud r M' e12]; have := hx.1; omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold NssPreB at hcp
    obtain ⟨hcp, e12, hx⟩ := hcp
    unfold TrPre at hcp
    obtain ⟨e2, e10, e11, hB⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    obtain ⟨⟨⟨hP, hg⟩, hl⟩, hn⟩ := hP
    rw [hbud r M' e12] at hn
    unfold NssPostB NssPost
    unfold Transcript.NextScalarsT.PostT Transcript.NextScalarsT.OkVec at hP
    unfold Transcript.NextScalarsEB.LenEq at hl
    rw [e10, e11] at hP
    rw [e10, e12] at hl
    rw [e11] at hg
    obtain ⟨b, f⟩ := tr_post hC.tO hB hlim hs1 hs2 hf hc hst e10 e11 hP.1.1
    exact ⟨⟨b, f, hP.2.2.2⟩, ⟨by have := hx.1; omega, hg⟩, hl⟩

/-! ### `multilinear_eval` -/

/-- `multilinear_eval`'s arguments with no abort, sealed: `MlPre`, `16` values and `4` coordinates both `Placed`,
    `XK` within `c`. -/
@[irreducible] def MlPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word) (c : Nat)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  MlPre env ret top regs m s r M' ∧ (r .x12).toNat = 16 ∧ (r .x14).toNat = 4 ∧
    Runtime.WinB.Placed env M' (r .x11) (16 * (r .x12).toNat) ∧
    Runtime.WinB.Placed env M' (r .x13) (16 * (r .x14).toNat) ∧ XK env regs m c M'

/-- After `multilinear_eval` with no abort, sealed: `SPost`, `XK` within `c + bMl`. -/
@[irreducible] def MlPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word) (c : Nat)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  SPost env ret top regs m s r M' r' m' ∧ XK env regs m (c + bMl) m'

/-- **`multilinear_eval`'s no-abort contract at a call** into `top + s`, from `MlPreB` to `MlPostB`. -/
theorem mlB_sealed {p : Lprog (Op Reg) Reg} {j needL : Nat} (hml : MlW env p j needL)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) {s : Word} (hs1 : 18446744073709549072 ≤ s.toNat)
    (hs2 : s.toNat + 24 ≤ 18446744073709551512) (hs8 : s.toNat % 8 = 0) {c : Nat}
    (hfit : (env.next m).toNat + (c + bMl) ≤ env.heapEnd.toNat) :
    HoldsT env p j needL (MlPreB env ret top regs m s c) (MlPostB env ret top regs m s c) (Spec.Whir.SretOut 24) := by
  have hsl := slot_eq hlim hs1
  have hbud : ∀ r : Reg → Word, ∀ M', (r .x12).toNat = 16 → (r .x14).toNat = 4 →
      Multilinear.MultilinearEvalEB.mleBudget r M' = bMl := fun r M' e12 e14 => by
    simp only [Multilinear.MultilinearEvalEB.mleBudget, bMl, e12, e14]
  refine Isa.TContract.mono hml (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold MlPreB at hcp
    obtain ⟨hcp, e12, e14, hp1, hp2, hx⟩ := hcp
    unfold MlPre at hcp
    obtain ⟨e2, e10, h1, h2, hB⟩ := hcp
    obtain ⟨hw, ho, -, -⟩ := frs hC.tO hB hlim htop (a := top + s) (n := 24) (by omega) (by omega)
    refine ⟨⟨?_, ?_⟩, .inr hp1, .inr hp2⟩
    · unfold Multilinear.MultilinearEvalET.PreT
      rw [e2, e10]
      exact ⟨hw, by rw [hsl]; omega, ho, h1, h2⟩
    · unfold Fits; rw [hbud r M' e12 e14]; have := hx.1; omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold MlPreB at hcp
    obtain ⟨hcp, e12, e14, -, -, hx⟩ := hcp
    unfold MlPre at hcp
    obtain ⟨e2, e10, -, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    have hn := hP.2
    rw [hbud r M' e12 e14] at hn
    unfold MlPostB SPost
    refine ⟨sret_post hC.tO hB hlim hs1 hs2 hf hc hst e10 (fun a h => h), by have := hx.1; omega,
      (tag_callC hC hB hlim hf fun a h => ?_).trans hx.2⟩
    unfold Spec.Whir.SretOut InRange at h
    rw [e10, hsl] at h
    omega

/-! ### `dot` -/

/-- `dot`'s arguments with no abort, sealed: the stack pointer, `DotSafeT.PreS` (one length), `BaseM`, `XK`. -/
@[irreducible] def DtPreC (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (c : Nat)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709549072#64 ∧ Multilinear.DotSafeT.PreS env r M' ∧ BaseM env ret top regs m M' ∧
    XK env regs m c M'

/-- After `dot` with no abort, sealed: `TrPost`, `XK` kept. -/
@[irreducible] def DtPostC (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (c : Nat)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  TrPost env ret top regs m r M' r' m' ∧ XK env regs m c m'

/-- **`dot`'s no-abort contract at a call**, from `DtPreC` to `DtPostC`. -/
theorem dtB_sealed {p : Lprog (Op Reg) Reg} {j needD : Nat} (hdt : DtW env p j needD)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) {c : Nat} :
    HoldsT env p j needD (DtPreC env ret top regs m c) (DtPostC env ret top regs m c) := by
  have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
  refine Isa.TContract.mono hdt (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold DtPreC at hcp; exact hcp.2.1
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold DtPreC at hcp
    obtain ⟨e2, -, hB, hx⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold DtPostC TrPost
    obtain ⟨b, k⟩ := base_none hB hlim hf hc hst (fun a h => hf.getMem_above (by omega) h id)
    exact ⟨⟨b, fun a h1 h2 _ => k a (.inr h1)⟩, by have := hx.1; have := hP.2; omega,
      (tag_callC hC hB hlim hf fun a h => h.elim).trans hx.2⟩

/-! ### `concat` into the result -/

/-- `concat`'s arguments into the result with no abort, sealed: `CrPre`, the three slices `n + 9` elements in all,
    `XK` within `c`. -/
@[irreducible] def CrPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (a : Word) (c : Nat)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  CrPre env ret top regs m a r M' ∧ Runtime.ConcatSliceET.lenSum M' (top + a) 3 = nK regs + 9 ∧
    XK env regs m c M'

/-- After `concat` into the result with no abort, sealed: `CrPost`, `XK` within `c + bCc (n + 9) 3`, the point's
    `n + 9` elements. -/
@[irreducible] def CrPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (c : Nat)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  CrPost env ret top regs m r M' r' m' ∧ XK env regs m (c + bCc (nK regs + 9) 3) m' ∧
    (m'.getMem (regs .x10 + 16#64)).toNat = nK regs + 9

/-- **`concat`'s no-abort contract at its call into the result**, from `CrPreB` to `CrPostB`. -/
theorem crB_sealed {p : Lprog (Op Reg) Reg} {j needC : Nat} (hcc : CcW env p j needC)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) {a : Word} (ha1 : 18446744073709549072 ≤ a.toNat)
    (ha2 : a.toNat + 48 ≤ 18446744073709551512) (ha8 : a.toNat % 8 = 0) {c : Nat}
    (hfit : (env.next m).toNat + (c + bCc (nK regs + 9) 3) ≤ env.heapEnd.toNat) :
    HoldsT env p j needC (CrPreB env ret top regs m a c) (CrPostB env ret top regs m c) SretVecOut := by
  have hal' := slot_eq hlim ha1
  have hbud : ∀ r : Reg → Word, ∀ M', r .x11 = top + a → r .x12 = 3#64 →
      Runtime.ConcatSliceET.lenSum M' (top + a) 3 = nK regs + 9 →
      Runtime.ConcatSliceEB.csBudget r M' = bCc (nK regs + 9) 3 := fun r M' e11 e12 hl => by
    simp only [Runtime.ConcatSliceEB.csBudget, bCc, e11, e12, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, hl]
  refine Isa.TContract.mono hcc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold CrPreB at hcp
    obtain ⟨hcp, hl, hx⟩ := hcp
    have hcp' := hcp
    unfold CrPre at hcp'
    obtain ⟨e2, e10, e11, e12, hsl', hB⟩ := hcp'
    obtain ⟨hwa, hoa, -, -⟩ := frs hC.tO hB hlim htop (a := top + a) (n := 16 * (r .x12).toNat)
      (by omega) (by rw [e12]; simp only [BitVec.toNat_ofNat]; omega)
    have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
    refine ⟨?_, ?_⟩
    · unfold Runtime.ConcatSliceET.PreT SretPre
      rw [e2, e10, e11]
      rw [e12] at hoa hwa ⊢
      refine ⟨⟨?_, hC.oS.2.trans_le' (by simp only [Layouts.Vec.byteSize]; omega)⟩,
        hC.wS.sub (Nat.le_refl _) (by omega), hC.aS, by decide, hoa, hwa, by rw [hal']; omega, hsl'⟩
      rcases hC.oS.1 with h | h
      · exact .inl (by simp only [Layouts.Vec.byteSize]; have := hB.1.1.1; omega)
      · exact .inr (by rw [hsp]; omega)
    · unfold Fits; rw [hbud r M' e11 e12 hl]; have := hx.1; omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold CrPreB at hcp
    obtain ⟨hcp, hl, hx⟩ := hcp
    have hcp' := hcp
    unfold CrPre at hcp'
    obtain ⟨e2, e10, e11, e12, -, hB⟩ := hcp'
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    obtain ⟨hP, hn⟩ := hP
    rw [hbud r M' e11 e12 hl] at hn
    unfold CrPostB CrPost
    unfold Runtime.ConcatSliceET.PostT at hP
    rw [e10, e11, e12] at hP
    have ho : ∀ a, SretVecOut r M' a → InRange (regs .x10) 88 a := fun a h => by
      unfold SretVecOut InRange at h
      rw [e10] at h
      simp only [Layouts.Vec.byteSize] at h
      unfold InRange; omega
    obtain ⟨b, k⟩ := base_call_res hB hC hlim hf hc hst ho
    refine ⟨⟨b, fun x h1 h2 _ => k x (.inr h1) fun h => ?_, hP.1⟩, ⟨by have := hx.1; omega,
      (tag_callR hC hB hlim hf ho).trans hx.2⟩, ?_⟩
    · have h' := ho x h
      unfold InRange at h'
      have hn0 := hB.1.1.1
      have hnM := hB.1.1.2.1
      have hlay := env.layout
      rcases hC.oS.1 with h3 | h3 <;> omega
    · have := hP.2.1
      rw [Runtime.VecHdrT.vecLen_eq] at this
      rw [this, show (3#64 : Word).toNat = 3 from rfl, hl]

end Rv64mc.Proof.Keccak.VerifyKeccakB
