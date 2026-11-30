/-
  Rv64mc.Proof.Bus.GkrB.Values

  The values' first part of `verify_gkr_grand_products` with no abort (`GkrT.ValuesOk`'s `va_ok`, instructions 287
  to 351 or 378). The callees' second contracts at their calls: `grind_check` of `0` bits (`gcV_sealed`, the tag `0`
  before and after), `samples(step)` (`saV_sealed`: within `bSa`, the tag `0` after, the samples' length the step)
  and the shunt's `next` over the children (`seV_sealed`: within `bSe` from the children's lengths at most `4`
  (`ChLen`) and the samples' at most `2`, both buffers `Placed`, the tag kept). `grinding_bits` takes the numerator
  `step << (layer = step)`, at most `4`, so its bits are `0` (`gb_small`). The running bound after the values'
  `alloc(64)` and `t` evaluations is `cV d t`, within `c6 d` for `t ≤ 4`.

  ## Main definitions

  * `GcPreV`, `GcPostV`, `SaPreV`, `SaPostV`, `SePreV`, `SePostV`, `cV`, `VInvB`

  ## Main results

  * `gcV_sealed`, `saV_sealed`, `seV_sealed`, `va_okB`
-/

import Rv64mc.Proof.Bus.GkrB.Fin

namespace Rv64mc.Proof.Bus.GkrB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Bus.GkrT (Ctx BaseM VecOk FKeep FKeepP HKeep Blk ChOk GInv TInv VInv GcPre TrhPost SaPre SaPost
  SePre SePost SeOut frs tr_low tr_out base_post base_frame base_none fkeep_of fkeepP_of hkeep_of vecOk_of sliceE_of
  bs_slot bq_base bq_slot bq_fresh bq_fresh0 next_slot next_q next_q0 rd_set rd_qf rd_qf0 rd_fq rd_fq0 rd_q0 rd_0q
  rd_lo hk_lo chOk_hk sh4 sh43 kp_above fk_se fk00 fk_sa BQ)
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-! ### The callees at their calls -/

/-- `grind_check`'s arguments with no abort, sealed: `GcPre`, `0` bits, the tag `0`. -/
@[irreducible] def GcPreV (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  GcPre env ret top regs m r M' ∧ r .x11 = 0#64 ∧ M'.getMem (regs .x12) = 0#64

/-- After `grind_check` with no abort, sealed: `TrhPost`, the tag `0`, `NEXT` kept. -/
@[irreducible] def GcPostV (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  TrhPost env ret top regs m r M' r' m' ∧ m'.getMem (regs .x12) = 0#64 ∧ (env.next m').toNat ≤ (env.next M').toNat

/-- **`grind_check`'s second contract at its call**, from `GcPreV` to `GcPostV`. -/
theorem gcV_sealed {p : Lprog (Op Reg) Reg} {j needG : Nat} (hgc : GcW env p j needG)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hC : Ctx env top regs m) (hCB : CtxB env regs m) :
    HoldsT env p j needG (GcPreV env ret top regs m) (GcPostV env ret top regs m) GrindCheck.Out := by
  have hO := hC.tO
  refine Isa.TContract.mono hgc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold GcPreV GcPre at hcp
    obtain ⟨⟨e2, e10, hB⟩, -, htg⟩ := hcp
    unfold Transcript.GrindCheckB.PreBP Transcript.GrindCheckB.PreB Transcript.GrindCheckT.PreT
    rw [e2, e10]
    exact ⟨⟨⟨hB.2.1, hB.2.2.1.mono (by tn)⟩, htg⟩, sp_at hCB hC hB hlim⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold GcPreV GcPre at hcp
    obtain ⟨⟨e2, e10, hB⟩, e11, -⟩ := hcp
    have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    obtain ⟨⟨hPT, hG⟩, hn⟩ := hP
    unfold GcPostV TrhPost
    rw [Transcript.GrindCheckT.PostT, e10] at hPT
    rw [e10] at hG
    have ho : ∀ a, GrindCheck.Out r M' a → InRange (regs .x12) Layouts.Sponge.byteSize a ∨
        a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset := fun a h => by
      unfold GrindCheck.Out at h; rwa [e10] at h
    exact ⟨⟨base_post hB hlim hf hc hst (fun a h => tr_out (ho a h)) hPT.1.1,
      fkeep_of hO hB hlim hf fun a h => .inr (ho a h), hkeep_of hO hB hlim hf fun a h => .inr (ho a h)⟩,
      hG e11, by omega⟩

/-- `samples`' arguments with no abort, sealed: `SaPre`, the count the step, the heap holding `bSa`. -/
@[irreducible] def SaPreV (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (layer : Word)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  SaPre env ret top regs m r M' ∧ r .x12 = 2#64 - (layer &&& 1#64) ∧ (env.next M').toNat + bSa ≤ env.heapEnd.toNat

/-- After `samples` with no abort, sealed: `SaPost`, within `bSa`, the tag `0`, the samples' length the step. -/
@[irreducible] def SaPostV (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (layer : Word)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  SaPost env ret top regs m r M' r' m' ∧ (env.next m').toNat ≤ (env.next M').toNat + bSa ∧
    m'.getMem (regs .x12) = 0#64 ∧ m'.getMem (top + 18446744073709551440#64) = 2#64 - (layer &&& 1#64)

/-- **`samples`' second contract at its call**, from `SaPreV` to `SaPostV`. -/
theorem saV_sealed {p : Lprog (Op Reg) Reg} {j needS : Nat} (layer : Word) (hsa : SmW env p j needS)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needS (SaPreV env ret top regs m layer) (SaPostV env ret top regs m layer)
      (NextScalar.Out Layouts.Vec.byteSize) := by
  have hsl : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by tn
  have h24 : Layouts.Vec.byteSize = 24 := rfl
  have hst2 := step_mem (layer := layer)
  refine Isa.TContract.mono hsa (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold SaPreV SaPre at hcp
    obtain ⟨⟨e2, e10, e11, hB⟩, e12, hfit⟩ := hcp
    obtain ⟨hw, ho, hap1, -⟩ := frs hO hB hlim htop (a := top + 18446744073709551424#64) (n := 24) (by omega)
      (by omega)
    unfold Transcript.SamplesB.PreB Fits Transcript.SamplesB.samplesBudget
    rw [Transcript.SamplesT.PreT, e2, e10, e11, e12, h24]
    refine ⟨⟨ho, hw, by rw [hsl]; omega, hB.2.1.1, (hB.2.2.1.mono (by tn)).sponge, ?_⟩, ?_⟩
    · unfold Apart at hap1 ⊢
      simp only [Layouts.Transcript.byteSize, Layouts.Sponge.byteSize] at hap1 ⊢
      omega
    · unfold bSa at hfit; omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold SaPreV SaPre at hcp
    obtain ⟨⟨e2, e10, e11, hB⟩, e12, -⟩ := hcp
    have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    obtain ⟨⟨hPT, hG⟩, hn⟩ := hP
    unfold SaPostV SaPost
    rw [Transcript.SamplesT.PostT, e10, e11] at hPT
    rw [e11, e12] at hG
    unfold Transcript.SamplesB.samplesBudget at hn
    rw [e12] at hn
    have ho : ∀ a, NextScalar.Out Layouts.Vec.byteSize r M' a → (top.toNat - 192 ≤ a.toNat ∧
        a.toNat < top.toNat - 168) ∨ InRange (regs .x12) Layouts.Sponge.byteSize a ∨
        a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset := fun a h => by
      unfold NextScalar.Out at h
      rw [e10, e11] at h
      rcases h with h | h | h
      · unfold InRange at h; rw [hsl, h24] at h; exact .inl (by omega)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    have hne : 2#64 - (layer &&& 1#64) ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    refine ⟨⟨base_post hB hlim hf hc hst (fun a h => ?_) hPT.2.2, fkeep_of hO hB hlim hf ho,
      hkeep_of hO hB hlim hf fun a h => ?_, ?_⟩, by unfold bSa; omega, hG hne, ?_⟩
    · rcases ho a h with h | h | h
      · exact .inl (by omega)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · rcases ho a h with h | h | h
      · exact .inl (by omega)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · have := vecOk_of hPT.1
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using this
    · have := hPT.2.1
      rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc, e12] at this
      simpa only [BitVec.reduceAdd] using this

/-- A vector's elements `Placed` (or none), from its header words' `VecOk`. -/
theorem placedV_of {c q l : Word} (h : VecOk env M c q l) : l.toNat = 0 ∨ Placed env M q (16 * l.toNat) := by
  obtain ⟨hb, hl, -⟩ := h
  rcases hb with hb | ⟨-, h2, -⟩
  · exact .inl (by omega)
  · unfold Env.Live at h2
    exact .inr (.inl (by omega))

/-- `multilinear_eval`'s budget at a child of at most `4` elements and a point of at most `2`. -/
theorem mle_le {a b : Nat} (ha : a ≤ 4) (hb : b ≤ 2) :
    64 * a + 160 + Field.ScaledNewB.scaledBudget * b ≤ bSe := by
  unfold bSe
  have := Nat.mul_le_mul_left Field.ScaledNewB.scaledBudget hb
  generalize Field.ScaledNewB.scaledBudget * b = x at *
  generalize Field.ScaledNewB.scaledBudget * 2 = y at *
  omega

/-- The shunt's `next` with no abort at a call, sealed: `SePre`, the children's lengths `ChLen`, the samples'
    length at most `2`, the heap holding `bSe`. -/
@[irreducible] def SePreV (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (S H q : Word)
    (k j : Nat) (r : Reg → Word) (M' : MachineState) : Prop :=
  SePre env ret top regs m S H q k j r M' ∧ ChLen M' q k ∧
    (M'.getMem (top + 18446744073709551440#64)).toNat ≤ 2 ∧ (env.next M').toNat + bSe ≤ env.heapEnd.toNat

/-- After the shunt's `next` with no abort, sealed: `SePost`, within `bSe`, the tag kept. -/
@[irreducible] def SePostV (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (S H q : Word)
    (k j : Nat) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  SePost env ret top regs m S H q k j r M' r' m' ∧ (env.next m').toNat ≤ (env.next M').toNat + bSe ∧
    m'.getMem (regs .x12) = M'.getMem (regs .x12)

/-- `shBudget` within `bSe` at the call: none at the end, otherwise the child's length (`ChLen`) and the point's. -/
theorem sh_le {r : Reg → Word} {M' : MachineState} {H q : Word} {k j : Nat} (e11 : r .x11 = H)
    (hc0 : M'.getMem H = q + BitVec.ofNat 64 (24 * j)) (hc8 : M'.getMem (H + 8#64) = q + BitVec.ofNat 64 (24 * k))
    (hc16 : M'.getMem (H + 16#64) = top + 18446744073709551424#64) (hjk : j ≤ k) (hL : ChLen M' q k)
    (hpt : (M'.getMem (top + 18446744073709551440#64)).toNat ≤ 2) :
    Multilinear.ShuntEvalB.shBudget r M' ≤ bSe := by
  unfold Multilinear.ShuntEvalB.shBudget
  rw [e11, hc0, hc8, hc16]
  split
  · exact Nat.zero_le _
  · rename_i hne
    have hj : j < k := by
      rcases Nat.lt_or_eq_of_le hjk with h | h
      · exact h
      · exact absurd (by rw [h]) hne
    have e1 : q + BitVec.ofNat 64 (24 * j) + 16#64 = q + BitVec.ofNat 64 (24 * j + 16) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have e2 : top + 18446744073709551424#64 + 16#64 = top + 18446744073709551440#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [e1, e2]
    exact mle_le (hL j hj) hpt

/-- **The shunt's `next` over the children with no abort at a call**, from `SePreV` to `SePostV`, for a slot `S`
    and a shunt `H` of the frame apart from each other and from the residual. -/
theorem seV_sealed {p : Lprog (Op Reg) Reg} {i needE : Nat} (hse : SeW env p i needE)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (hge : 0x10000000 ≤ (env.next m).toNat)
    {S H : Word} (kS kH : Nat) (eS : S.toNat = top.toNat - 416 + kS) (eH : H.toNat = top.toNat - 416 + kH)
    (hkS : kS + 24 + 104 ≤ 416) (hkH : kH + 32 + 104 ≤ 416) (aS : kS % 8 = 0) (aH : kH % 8 = 0)
    (apSH : kS + 24 ≤ kH ∨ kH + 8 ≤ kS) (apRH : kH + 8 ≤ 248 ∨ 264 ≤ kH) (q : Word) (k j : Nat) :
    HoldsT env p i needE (SePreV env ret top regs m S H q k j) (SePostV env ret top regs m S H q k j)
      Multilinear.ShuntEvalT.OutT := by
  have eR : (top + 18446744073709551448#64).toNat = top.toNat - 168 := by tn
  have eY : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by tn
  have h8 : (H + 8#64).toNat = H.toNat + 8 := toNat_add_ofNat (by omega)
  have h16 : (H + 16#64).toNat = H.toNat + 16 := toNat_add_ofNat (by omega)
  have h24 : (H + 24#64).toNat = H.toNat + 24 := toNat_add_ofNat (by omega)
  have eP8 : top + 18446744073709551424#64 + 8#64 = top + 18446744073709551432#64 := by rw [BitVec.add_assoc]; rfl
  have eP16 : top + 18446744073709551424#64 + 16#64 = top + 18446744073709551440#64 := by
    rw [BitVec.add_assoc]; rfl
  refine Isa.TContract.mono hse (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold SePreV SePre at hcp
    obtain ⟨⟨e2, e10, e11, hc0, hc8, hc16, hc24, hV, hBl, hCh, hjk, hk3, hB⟩, hCL, hpt, hfit⟩ := hcp
    have hsh := sh_le e11 hc0 hc8 hc16 hjk hCL hpt
    have hnx := hB.1.1.2.1
    obtain ⟨hwH, hoH, -, -⟩ := frs hO hB hlim htop (a := H) (n := 32) (by omega) (by omega)
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := S) (n := 24) (by omega) (by omega)
    obtain ⟨hwR, hoR, -, -⟩ := frs hO hB hlim htop (a := top + 18446744073709551448#64) (n := 16)
      (by omega) (by omega)
    obtain ⟨hwY, hoY, -, -⟩ := frs hO hB hlim htop (a := top + 18446744073709551424#64) (n := 24)
      (by omega) (by omega)
    have hV' : VecOk env M' (M'.getMem (top + 18446744073709551424#64))
        (M'.getMem (top + 18446744073709551424#64 + 8#64)) (M'.getMem (top + 18446744073709551424#64 + 16#64)) := by
      rw [eP8, eP16]; exact hV
    have hq8 : ∀ o, o < 24 → q + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 o = q + BitVec.ofNat 64 (24 * j + o) :=
      fun o _ => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold Multilinear.ShuntEvalB.PreB
    refine ⟨?_, by unfold Fits; omega, ?_, ?_⟩
    · unfold Multilinear.ShuntEvalT.PreT Multilinear.ShuntEvalT.Obj
      rw [e2, e10, e11, hc0, hc8, hc16, hc24]
      refine ⟨⟨hwS, by omega, hoS⟩, ⟨hwH, by omega, hoH⟩, by omega, by rw [eR]; omega, ?_,
        ⟨hwY, by omega, hoY⟩, sliceE_of hV' hnx, ⟨hwR, by omega, hoR⟩⟩
      by_cases hj : j = k
      · exact .inl (by rw [hj])
      · right
        have hB' := hBl.resolve_left (by omega)
        have e0 : (q + BitVec.ofNat 64 (24 * j)).toNat = q.toNat + 24 * j := by
          have := hB'.2.1; rw [toNat_add_ofNat (by omega)]
        have hv := hCh j (by omega)
        refine ⟨⟨.inl ⟨by have := hB'.1; omega, by have := hB'.2.1; omega⟩, by have := hB'.2.2; omega,
          .inl (by have := hB'.2.1; omega), by have := hB'.2.1; omega⟩, ?_⟩
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl,
          hq8 8 (by omega), hq8 16 (by omega)]
        exact sliceE_of hv hnx
    · rw [e11, hc16]; exact placedV_of hV'
    · rw [e11, hc0, hc8]
      by_cases hj : j = k
      · exact .inl (by rw [hj])
      · right
        have hv := hCh j (by omega)
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl,
          hq8 8 (by omega), hq8 16 (by omega)]
        exact placedV_of hv
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold SePreV SePre at hcp
    obtain ⟨⟨e2, e10, e11, hc0, hc8, hc16, hc24, -, hBl, -, hjk, hk3, hB⟩, hCL, hpt, -⟩ := hcp
    have hsh := sh_le e11 hc0 hc8 hc16 hjk hCL hpt
    have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold SePostV SePost
    obtain ⟨⟨hA1, hA2⟩, hn⟩ := hP
    simp only [e10, e11, hc0, hc8] at hA1 hA2
    have ho : ∀ a, Multilinear.ShuntEvalT.OutT r M' a → SeOut top S H a.toNat := fun a h => by
      unfold Multilinear.ShuntEvalT.OutT at h
      rw [e10, e11, hc24] at h
      rcases h with h | h | h
      · unfold InRange at h; exact .inl h
      · rw [h]; exact .inr (.inl rfl)
      · unfold InRange at h; rw [eR] at h; exact .inr (.inr ⟨h.1, by omega⟩)
    have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
    have hout : ∀ a, Multilinear.ShuntEvalT.OutT r M' a → top.toNat - 416 ≤ a.toNat ∧ a.toNat + 104 < top.toNat :=
      fun a h => by have := ho a h; unfold SeOut at this; omega
    have hbf := base_frame hB hlim hf hc hst hout fun a ha ho =>
      hf.getMem_above (by omega) (BitVec.le_def.1 ha) ho
    have hlay := env.layout
    have hnm := hB.1.1.1
    have hnx := hB.1.1.2.1
    have hw := (tr_low hO hB).1
    refine ⟨⟨hbf.1, fkeepP_of hO hB hlim hf fun a h => .inl (ho a h),
      hkeep_of hO hB hlim hf fun a h => .inl (hout a h).1, fun h => hA1 (by rw [h]), fun h => ?_⟩, by omega,
      hbf.2 _ (by rcases hw with h | h <;> omega) fun h => by have := hout _ h; rcases hw with h | h <;> omega⟩
    have hB' := hBl.resolve_left (by omega)
    have hne : q + BitVec.ofNat 64 (24 * j) ≠ q + BitVec.ofNat 64 (24 * k) := fun he => by
      have := congrArg BitVec.toNat he
      rw [toNat_add_ofNat (by have := hB'.2.1; omega), toNat_add_ofNat (by have := hB'.2.1; omega)] at this
      omega
    rw [hA2 hne, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * j + 24 = 24 * (j + 1) by omega]

/-! ### The running bound, the children's lengths, the tag -/

/-- The running bound after the values' `alloc(64)` and `t` evaluations. -/
def cV (d t : Nat) : Nat := c5 d + 71 + t * bSe

/-- `samples`' `Fits` from `c4`. -/
theorem fit_saV {N N0 d hE : Nat} (hN : N ≤ N0 + c4 d) (hf : N0 + pL d ≤ hE) : N + bSa ≤ hE := by
  obtain ⟨-, -, -, -, h4, -, -, -, hp⟩ := c_vals d
  unfold bSa; omega

/-- After `samples`, within `c5`. -/
theorem sa_nextV {N N1 N0 d : Nat} (hN : N ≤ N0 + c4 d) (h1 : N1 ≤ N + bSa) : N1 ≤ N0 + c5 d := by
  unfold c5; omega

/-- The first evaluation's `Fits` from `c5`. -/
theorem fit_se0 {N N0 d hE : Nat} (hN : N ≤ N0 + c5 d) (hf : N0 + pL d ≤ hE) : N + bSe ≤ hE := by
  obtain ⟨hs, -, -, -, -, h5, -, -, hp⟩ := c_vals d
  omega

/-- After the first evaluation and no value, within `c6`. -/
theorem se0_c6 {N N1 N0 d : Nat} (hN : N ≤ N0 + c5 d) (h1 : N1 ≤ N + bSe) : N1 ≤ N0 + c6 d := by
  obtain ⟨hs, -, -, -, -, h5, h6, -, -⟩ := c_vals d
  omega

/-- `alloc(64)`'s `Fits` after the first evaluation. -/
theorem fit_alV {N N1 N0 d hE : Nat} (hN : N ≤ N0 + c5 d) (h1 : N1 ≤ N + bSe) (hf : N0 + pL d ≤ hE) :
    N1 + 71 ≤ hE := by
  obtain ⟨hs, -, -, -, -, h5, -, -, hp⟩ := c_vals d
  omega

/-- After `alloc(64)`, within `cV d 1`. -/
theorem al_nextV {N N1 N2 N0 d : Nat} (hN : N ≤ N0 + c5 d) (h1 : N1 ≤ N + bSe) (h2 : N2 ≤ N1 + 71) :
    N2 ≤ N0 + cV d 1 := by
  unfold cV; omega

/-- An evaluation's `Fits` within `cV d t`, `t ≤ 3`. -/
theorem fit_seV {N N0 d hE t : Nat} (hN : N ≤ N0 + cV d t) (hf : N0 + pL d ≤ hE) (ht : t ≤ 3) : N + bSe ≤ hE := by
  obtain ⟨hs, -, -, -, -, h5, -, -, hp⟩ := c_vals d
  have : t * bSe ≤ 3 * bSe := Nat.mul_le_mul_right _ ht
  unfold cV at hN
  rw [hs] at this hN
  rw [hs]
  omega

/-- After an evaluation, within `cV d (t + 1)`. -/
theorem cv_step {N N1 N0 d t : Nat} (hN : N ≤ N0 + cV d t) (h1 : N1 ≤ N + bSe) : N1 ≤ N0 + cV d (t + 1) := by
  unfold cV at *; rw [Nat.succ_mul]; omega

/-- `cV d t` within `c6 d` for `t ≤ 4`. -/
theorem cv_c6 {N N0 d t : Nat} (hN : N ≤ N0 + cV d t) (ht : t ≤ 4) : N ≤ N0 + c6 d := by
  obtain ⟨hs, -, -, -, -, h5, h6, -, -⟩ := c_vals d
  have : t * bSe ≤ 4 * bSe := Nat.mul_le_mul_right _ ht
  unfold cV at hN
  rw [hs] at this hN
  omega

/-- The step is at most `2`. -/
theorem step_le2 {layer : Word} : (2#64 - (layer &&& 1#64)).toNat ≤ 2 := by
  rcases step_mem (layer := layer) with h | h <;> omega

/-- The value grind's numerator `step << (layer = step)` is at most `8`. -/
theorem num_le {s b : Word} (hs : s.toNat ≤ 2) : (s <<< (BinOp.ult.eval b 1#64 &&& 63#64).toNat).toNat ≤ 8 := by
  have h01 : BinOp.ult.eval b 1#64 = 0#64 ∨ BinOp.ult.eval b 1#64 = 1#64 := by
    simp only [BinOp.eval]; split <;> simp
  rcases h01 with h | h <;> rw [h]
  · rw [show ((0#64 : Word) &&& 63#64).toNat = 0 from rfl, BitVec.shiftLeft_zero]; omega
  · rw [show ((1#64 : Word) &&& 63#64).toNat = 1 from rfl, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

/-- `ChLen` kept by a memory agreeing on the lengths' words. -/
theorem vchLen_keep {M' : MachineState} {q : Word} {k : Nat} (h : ChLen M q k)
    (hk : ∀ j, j < k → M'.getMem (q + BitVec.ofNat 64 (24 * j + 16)) = M.getMem (q + BitVec.ofNat 64 (24 * j + 16))) :
    ChLen M' q k := fun j hj => by rw [hk j hj]; exact h j hj

/-- `ChLen` kept by a memory keeping the function's heap (`HKeep`). -/
theorem vchLen_hk {X : MachineState} {q : Word} {k : Nat} (hH : HKeep env m M X) (hk3 : k ≤ 3)
    (hq : k = 0 ∨ Blk env m M q 96) (h : ChLen M q k) : ChLen X q k := by
  rcases hq with rfl | hq
  · exact fun j hj => absurd hj (by omega)
  · have hw : q.toNat + 96 < 2 ^ 64 := by have := (env.next M).isLt; have := hq.2.1; omega
    refine vchLen_keep h fun j hj => hH _ ?_ ?_
    · rw [toNat_add_ofNat (by omega)]; have := hq.1; omega
    · rw [toNat_add_ofNat (by omega)]; have := hq.2.1; omega

/-- The tag's word below `NEXT` or in or above the frame. -/
theorem vtag_in (hO : OwnedT env m top (regs .x12)) (hB : BaseM env ret top regs m M) :
    (regs .x12).toNat < (env.next M).toNat ∨ top.toNat - 416 ≤ (regs .x12).toNat := by
  have := hB.1.1.1
  rcases (tr_low hO hB).1 with h | h <;> omega

/-- The tag through a store into a block the function allocated. -/
theorem vtag_q {q v : Word} {n k : Nat} {X : MachineState} (hO : OwnedT env m top (regs .x12))
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (hq0 : (env.next m).toNat ≤ q.toNat) (hq : q.toNat + n ≤ env.heapEnd.toNat) (hk : k + 8 ≤ n) :
    (X.setMem (q + BitVec.ofNat 64 k) v).getMem (regs .x12) = X.getMem (regs .x12) := by
  have hlay := env.layout
  have := env.heapEnd.isLt
  refine rd_set ?_
  rw [toNat_add_ofNat (by omega)]
  rcases (tr_low hO hB).1 with h | h <;> omega

/-- The tag through a store at a block's start. -/
theorem vtag_q0 {q v : Word} {n : Nat} {X : MachineState} (hO : OwnedT env m top (regs .x12))
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (hq0 : (env.next m).toNat ≤ q.toNat) (hq : q.toNat + n ≤ env.heapEnd.toNat) (hn : 8 ≤ n) :
    (X.setMem q v).getMem (regs .x12) = X.getMem (regs .x12) := by
  have hlay := env.layout
  refine rd_set ?_
  rcases (tr_low hO hB).1 with h | h <;> omega

/-! ### The values' first part -/

/-- **The values' loop head with no abort** (instruction 351), `t + 1` values collected: `VInv`, `LX` within
    `cV d (t + 1)`, the challenges' length, the samples' length the step, the children's lengths. -/
def VInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (N0 : Nat) (layer : Word) (k : Nat)
    (q : Word) (t : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  VInv env ret top regs m layer k q t R M ∧ LX env top regs N0 layer (cV (dN regs) (t + 1)) M ∧
    (R .x25).toNat + layer.toNat = dN regs ∧
    (M.getMem (top + 18446744073709551440#64)).toNat = (2#64 - (layer &&& 1#64)).toNat ∧ ChLen M q k

set_option hygiene false in
/-- `BaseM` across a chain of stores into the frame below the slots. -/
local macro "bmf" : tactic => `(tactic| repeat (refine bs_slot hC.tO hlim (by decide) (by decide) ?_))

set_option hygiene false in
/-- Frame reads in `va_okB` back to its entry memory, through the shunt's `next` (`f4`), the stores, `samples`
    (`f3`), `grind_check` (`f2`) and `grinding_bits` (`keep1_1`). -/
local macro "frd" : tactic => `(tactic| ((try simp (disch := decide) only [fk_se f4 hlim]) <;> rdf <;>
  try simp (disch := decide) only [fk_sa f3 hlim, fk00 f2 hlim, kp_above keep1_1 hlim]))

set_option hygiene false in
/-- The tag through stores into the frame. -/
local macro "tgf" : tactic => `(tactic| simp (disch := decide) only [tag_slot hC.tO b3 hlim])

set_option rv_sym.heap true in
/-- **The values' first part with no abort** (instruction 287): the grind of `0` bits, the samples, the shunt over
    `multilinear_eval` set up and its first `next`, to no values (378), the values' loop (351) with the first, or an
    error's stores. -/
theorem va_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needG needS needE needA : Nat} (hnB : 416 + needB ≤ need)
    (hnG : 416 + needG ≤ need) (hnS : 416 + needS ≤ need) (hnE : 416 + needE ≤ need) (hnA : 416 + needA ≤ need)
    (hgb : GbW env p L.grindingBits.idx needB) (hgc : GcW env p L.grindCheck.idx needG)
    (hsa : SmW env p L.samples.idx needS)
    (hse : SeW env p L.genericShuntMapIterVecEVH6bb279b2_AsIterator_Next.idx needE)
    (hal : AlW env p L.alloc.idx needA)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) (layer : Word) (N0 : Nat) (k : Nat)
    (hT : ∀ R M, TInvB env ret top regs m N0 layer R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 756, ret, top⟩ :: rest, R, M⟩)
    (hV : ∀ q R M, VInvB env ret top regs m N0 layer k q 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 702, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, GInvB env ret top regs m N0 layer k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 574, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h9, hl0, h18, h19, h23, h24, hk3, hB, h30, h68, hVc, hBl, hCh⟩, hLX, hx25, hCL⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hgc' := gcV_sealed (ret := ret) hgc hlim hC hCB
  have hsa' := saV_sealed (ret := ret) layer hsa hC.tO hlim hW.top_le h16
  have hse' := seV_sealed (ret := ret) hse hC.tO hlim hW.top_le h16 hW.next_ge (S := top + 18446744073709551336#64)
    (H := top + 18446744073709551384#64) 136 184 (by tn) (by tn) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (R .x20) k 0
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x23 = BitVec.ofNat 64 k ∧ R .x24 = BitVec.ofNat 64 k <<< 4 :=
    ⟨h2, h8, h9, h18, h19, h23, h24⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs00 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  have e4 := sh4 hk3
  have hfit := lx_fit hLX hl0
  have hX := PLift.up (And.intro hB (And.intro h30 (And.intro h68 (And.intro hVc (And.intro hBl (And.intro hCh
    (And.intro hLX (And.intro hCL hfit))))))))
  clear hB h2 h8 h9 h18 h19 h23 h24 h30 h68 hVc hBl hCh hLX hCL hfit
  rv_introT hR
  rv_symT hp stop [840, 870, 756, 702] with [hL, hlim] using [hgb, hgc', hsa', hse', hal]
  all_goals obtain ⟨b1, k1⟩ := base_none hX.down.1 hlim hret1_14 hret1_18 hret1_15 keep1_1
  · unfold GcPreV GcPre
    obtain ⟨hB, -, h68, -⟩ := hX.down
    refine ⟨⟨rfl, rfl, b1⟩, ?_, ?_⟩
    · show BitVec.ofNat 64 (Model.grindingBitsRust (0#64 ++ _)) <<< 32 >>> 32 = 0#64
      rw [gb_small (num_le (by rw [h68]; exact step_le2))]
      rfl
    · rw [k1 _ (vtag_in hC.tO hB)]; exact hX.down.2.2.2.2.2.2.1.2.1
  · unfold GcPostV TrhPost at hret2_16
    exact err_okB env p i L hp hstk (by omega) hW h16 hC hfin 840 (by omega) _ _ ⟨rfl, rfl, hret2_16.1.1⟩
  · unfold GcPostV TrhPost at hret2_16
    obtain ⟨-, -, h68, -, -, -, hLX, -, hfit⟩ := hX.down
    unfold SaPreV SaPre
    exact ⟨⟨rfl, rfl, rfl, hret2_16.1.1⟩, h68, fit_saV (by have := hret2_16.2.2; have := hLX.1; omega) hfit⟩
  all_goals
    unfold GcPostV TrhPost at hret2_16
    obtain ⟨⟨b2, f2, kh2⟩, tg2, n2⟩ := hret2_16
    unfold SaPostV SaPost at hret3_16
    obtain ⟨⟨b3, f3, kh3, vy⟩, n3, tg3, sl3⟩ := hret3_16
    obtain ⟨-, h30, h68, hVc, hBl, hCh, hLX, hCL, hfit⟩ := hX.down
    have hq1 := chOk_hk (fun a _ h2 => keep1_2 a (.inl h2)) hret1_14.1 hk3 hBl hCh
    have hq2 := chOk_hk kh2 hret2_14.1 hk3 hq1.1 hq1.2
    have hq3 := chOk_hk kh3 hret3_14.1 hk3 hq2.1 hq2.2
    have hl1 := vchLen_hk (fun a _ h2 => keep1_2 a (.inl h2)) hk3 hBl hCL
    have hl2 := vchLen_hk kh2 hk3 hq1.1 hl1
    have hl3 := vchLen_hk kh3 hk3 hq2.1 hl2
    have hn3 : (env.next M).toNat ≤ (env.next m3).toNat := by
      have := hret1_14.1; have := hret2_14.1; have := hret3_14.1; omega
    have hm2 : (env.next m2).toNat ≤ N0 + c4 (dN regs) := by have := hLX.1; omega
    have hL4 := hLX.2.2.2
    have hs38 := hLX.2.2.1
  · unfold SePreV SePre
    refine ⟨⟨rfl, rfl, rfl, by rdf; simp, by rdf; rw [sh43], by rdf, by rdf, ?_, ?_, ?_, Nat.zero_le _, hk3,
      by bmf; exact b3⟩, ?_, ?_, ?_⟩
    · rdf; exact vy.mono (by nxf; exact le_refl _)
    · exact (chOk_hk (hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hret3_14.2.1)
        (by nxf; exact le_refl _) hk3 hq3.1 hq3.2).1
    · exact (chOk_hk (hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hret3_14.2.1)
        (by nxf; exact le_refl _) hk3 hq3.1 hq3.2).2
    · exact vchLen_hk (hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hret3_14.2.1) hk3 hq3.1
        hl3
    · rdf; rw [sl3]; exact step_le2
    · nxf; exact fit_se0 (sa_nextV hm2 n3) hfit
  all_goals
    unfold SePostV SePost at hret4_16
    obtain ⟨⟨b4, f4, kh4, hnone, hsome⟩, n4, tg4⟩ := hret4_16
    simp (disch := decide) only [next_slot hlim] at n4
    have hn4 : (env.next M).toNat ≤ (env.next m4).toNat := by
      have := hret4_14.1; simp (disch := decide) only [next_slot hlim] at this; omega
  · exact err_okB env p i L hp hstk (by omega) hW h16 hC hfin 870 (by omega) _ _ ⟨rfl, rfl, b4⟩
  · refine hT _ _ ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, b4, by frd; exact h30, by frd; exact h68, ?_, ?_,
      ⟨.inl rfl, Nat.zero_le _, show (0#64 : Word).toNat * 16 < 2 ^ 63 by decide⟩⟩, ⟨?_, ?_, ?_, hLX.2.2.2⟩, hx25, ?_⟩
    · frd; exact hVc.mono hn4
    · frd; exact vy.mono (by have := hret4_14.1; simp (disch := decide) only [next_slot hlim] at this; omega)
    · exact se0_c6 (sa_nextV hm2 n3) n4
    · rw [tg4]; tgf; exact tg3
    · frd; exact hLX.2.2.1
    · frd; rw [sl3]
  · simp only [Runtime.AllocB.allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat]
    have := fit_alV (sa_nextV hm2 n3) n4 hfit
    omega
  · exact absurd (congrArg BitVec.toNat hc) (by simp only [BitVec.toNat_ofNat]; omega)
  · have hk0 : k ≠ 0 := fun h => hc_2 (hnone (by omega))
    have hcur := hsome (by omega)
    obtain ⟨b5, k5⟩ := base_none b4 hlim hret5_14 hret5_20 hret5_15 keep5_1
    simp only [Runtime.AllocB.allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat] at hret5_19
    have hQ : (r5 .x10).toNat + 64 ≤ env.heapEnd.toNat := by
      have := hret5_14.2.1; simp only [BitVec.toNat_ofNat] at hret5_18; omega
    have hQw : (r5 .x10).toNat + 64 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
    simp only [BitVec.toNat_ofNat] at hret5_18
    have hq0 : (env.next m).toNat ≤ (r5 .x10).toNat := by omega
    have hq : BQ env ret top regs m (r5 .x10) 64 m5 := ⟨b5, by omega, by omega⟩
    have hq4 := chOk_hk kh4 hret4_14.1 hk3
      ((chOk_hk (hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hret3_14.2.1)
        (by nxf; exact le_refl _) hk3 hq3.1 hq3.2).1)
      ((chOk_hk (hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hret3_14.2.1)
        (by nxf; exact le_refl _) hk3 hq3.1 hq3.2).2)
    have hl4 := vchLen_hk kh4 hk3
      ((chOk_hk (hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hret3_14.2.1)
        (by nxf; exact le_refl _) hk3 hq3.1 hq3.2).1)
      (vchLen_hk (hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hret3_14.2.1) hk3 hq3.1 hl3)
    have hB4 := hq4.1.resolve_left hk0
    have hn5 : (env.next m4).toNat ≤ (env.next m5).toNat := hret5_14.1
    refine hV (R .x20) _ _ ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, by omega, hk3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ⟨show _ ≤ (r5 .x10).toNat by omega, ?_, hret5_17⟩,
      show _ ≤ (r5 .x10).toNat by have := hB4.2.1; omega⟩, ⟨?_, ?_, ?_, hL4⟩, hx25, ?_, ?_⟩
    · refine bq_base (q := r5 .x10) (n := 64) ?_
      iterate 7 refine bq_slot hC.tO hlim (by decide) (by decide) ?_
      refine bq_fresh hC.tO hlim 8 (by decide) ?_
      refine bq_fresh0 hC.tO hlim (by decide) ?_
      exact hq
    · rdq; rw [kp_above keep5_1 hlim (by decide)]; frd; exact h30
    · rdq; rw [kp_above keep5_1 hlim (by decide)]; frd; exact h68
    · rdq; simp (disch := decide) only [kp_above keep5_1 hlim]; frd
      exact hVc.mono (by nxq; omega)
    · rdq; simp (disch := decide) only [kp_above keep5_1 hlim]; frd
      exact vy.mono (by nxq; have := hret4_14.1; simp (disch := decide) only [next_slot hlim] at this; omega)
    · rdq; exact hcur
    · rdq; frd; rw [sh43]
    · rdq; frd
    · rdq; frd
    · refine (chOk_hk (fun a h1 h2 => ?_) (by nxq; omega) hk3 hq4.1 hq4.2).1.resolve_left hk0
      have ha : a.toNat < env.heapEnd.toNat := by omega
      simp (disch := decide) only [rd_lo ha hlim]
      rw [rd_set (by rw [toNat_add_ofNat (by omega)]; omega), rd_set (by omega)]
      exact keep5_2 a (.inl h2)
    · refine (chOk_hk (fun a h1 h2 => ?_) (by nxq; omega) hk3 hq4.1 hq4.2).2
      have ha : a.toNat < env.heapEnd.toNat := by omega
      simp (disch := decide) only [rd_lo ha hlim]
      rw [rd_set (by rw [toNat_add_ofNat (by omega)]; omega), rd_set (by omega)]
      exact keep5_2 a (.inl h2)
    · rdq
    · rdq; rfl
    · rdq; rfl
    · show (r5 .x10).toNat + 64 ≤ _
      nxq; omega
    · nxq; exact al_nextV (sa_nextV hm2 n3) n4 hret5_19
    · simp (disch := first | decide | omega) only [tag_slot hC.tO b3 hlim, vtag_q hC.tO b3 hlim hq0 hQ,
        vtag_q0 hC.tO b3 hlim hq0 hQ]
      rw [k5 _ (vtag_in hC.tO b4), tg4]; tgf; exact tg3
    · rdq; rw [kp_above keep5_1 hlim (by decide)]; frd; exact hs38
    · rdq; rw [kp_above keep5_1 hlim (by decide)]; frd; rw [sl3]
    · refine vchLen_hk (fun a h1 h2 => ?_) hk3 hq4.1 hl4
      have ha : a.toNat < env.heapEnd.toNat := by omega
      simp (disch := decide) only [rd_lo ha hlim]
      rw [rd_set (by rw [toNat_add_ofNat (by omega)]; omega), rd_set (by omega)]
      exact keep5_2 a (.inl h2)

end Rv64mc.Proof.Bus.GkrB

/-- info: 'Rv64mc.Proof.Bus.GkrB.va_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrB.va_okB
