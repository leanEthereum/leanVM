/-
  Rv64mc.Proof.Bus.GkrB.Head

  The layer loop's first calls in `verify_gkr_grand_products` with no abort (`GkrT.Head`'s `hd_ok`, instructions 81 to
  123): the combiner's grind (`gc_sealedB`: of the head's `0` bits, so no ground challenge waiting after it) and
  sample (`smp_sealedB`), the claim (`poly_eval`, `NEXT` kept), the equalities (`fi_sealedB`: `from_iter` over the
  point of `n = depth - layer` elements, within `96 n + 224`, the result of `n` elements) and `sumcheck` over them
  (`sc_sealedB`: `n` rounds of count `(1 << step) + 1`, `3` or `5`, within `bSc n`, the challenges of `n` elements),
  to its `Ok` (`SInvB`, within `c2 depth` from the head's `NEXT`) or an error's stores.

  The point's buffer is `Placed` at the head (`hpl`): `from_iter`'s second contract asks it even for an empty point.

  ## Main definitions

  * `GcPreB`, `TrPostB`, `FiPreB`, `FiPostB`, `ScPreB`, `ScPostB`

  ## Main results

  * `gc_sealedB`, `smp_sealedB`, `fi_sealedB`, `sc_sealedB`, `src_len`, `cnt_mem`, `hd_okB`
-/

import Rv64mc.Proof.Bus.GkrB.Fin

namespace Rv64mc.Proof.Bus.GkrB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (Ctx BaseM HInv SInv SlOk VecOk FKeep GcPre TrPost FiPre FiPost ScPre ScPost frs tr_out
  tr_low base_post base_slot base_none fkeep_of sret_out sponge_keep ns_out vecOk_of srcT_of)
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-! ### The callees' second contracts at their calls -/

/-- `grind_check`'s arguments with no abort, sealed: `GcPre`, no ground challenge waiting, `0` bits. -/
@[irreducible] def GcPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  GcPre env ret top regs m r M' ∧ M'.getMem (regs .x12) = 0#64 ∧ r .x11 = 0#64

/-- After a transcript call with no abort, sealed: `TrPost`, no ground challenge waiting, `NEXT` kept. -/
@[irreducible] def TrPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  TrPost env ret top regs m r M' r' m' ∧ m'.getMem (regs .x12) = 0#64 ∧ (env.next m').toNat ≤ (env.next M').toNat

/-- **`grind_check`'s second contract at its call**, from `GcPreB` to `TrPostB`: of `0` bits, it leaves no ground
    challenge waiting. -/
theorem gc_sealedB {p : Lprog (Op Reg) Reg} {j needG : Nat} (hgc : GcW env p j needG) (hC : Ctx env top regs m)
    (hCB : CtxB env regs m) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) :
    HoldsT env p j needG (GcPreB env ret top regs m) (TrPostB env ret top regs m) GrindCheck.Out := by
  have hO := hC.tO
  refine Isa.TContract.mono hgc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold GcPreB GcPre at hcp
    obtain ⟨⟨e2, e10, hB⟩, htag, -⟩ := hcp
    unfold Transcript.GrindCheckB.PreBP Transcript.GrindCheckB.PreB
    rw [Transcript.GrindCheckT.PreT, e2, e10]
    exact ⟨⟨⟨hB.2.1, hB.2.2.1.mono (by tn)⟩, htag⟩, sp_at hCB hC hB hlim⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold GcPreB GcPre at hcp
    obtain ⟨⟨e2, e10, hB⟩, -, e11⟩ := hcp
    have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
    subst e2'
    obtain ⟨⟨hPT, hg⟩, hn⟩ := hP
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold TrPostB TrPost
    rw [Transcript.GrindCheckT.PostT, e10] at hPT
    have hg' := hg e11
    rw [e10] at hg'
    have ho : ∀ a, GrindCheck.Out r M' a → InRange (regs .x12) Layouts.Sponge.byteSize a ∨
        a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset := fun a h => by
      unfold GrindCheck.Out at h; rwa [e10] at h
    exact ⟨⟨base_post hB hlim hf hc hst (fun a h => tr_out (ho a h)) hPT.1.1,
      fkeep_of hO hB hlim hf fun a h => .inr (ho a h)⟩, hg', by omega⟩

/-- **`Sponge::sample`'s second contract at its call**, from `GcPre` to `TrPostB`. -/
theorem smp_sealedB {p : Lprog (Op Reg) Reg} {j needS : Nat} (hsa : SaW env p j needS)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) :
    HoldsT env p j needS (GcPre env ret top regs m) (TrPostB env ret top regs m) Sample.Out := by
  refine Isa.TContract.mono hsa (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold GcPre at hcp
    obtain ⟨e2, e10, hB⟩ := hcp
    rw [Transcript.SampleT.PreT, e2, e10]
    exact ⟨hB.2.1.1, (hB.2.2.1.mono (by tn)).sponge⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold GcPre at hcp
    obtain ⟨e2, e10, hB⟩ := hcp
    have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
    subst e2'
    obtain ⟨⟨hS, hg⟩, hn⟩ := hP
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold TrPostB TrPost
    rw [e10] at hS hg
    have ho : ∀ a, Sample.Out r M' a → InRange (regs .x12) Layouts.Sponge.byteSize a := fun a h => by
      unfold Sample.Out at h; rwa [e10] at h
    exact ⟨⟨base_post hB hlim hf hc hst (fun a h => tr_out (.inl (ho a h))) hS,
      fkeep_of hO hB hlim hf fun a h => .inr (.inl (ho a h))⟩, hg, by omega⟩

/-- `from_iter`'s arguments with no abort over a source of `n` elements, sealed: `FiPre`, the source's `16 n` bytes,
    the heap holding `96 n + 224`, the source `Placed`. -/
@[irreducible] def FiPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (n : Nat)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  FiPre env ret top regs m r M' ∧ (r .x12).toNat - (r .x11).toNat = 16 * n ∧
    (env.next M').toNat + (96 * n + 224) ≤ env.heapEnd.toNat ∧ Runtime.WinB.Placed env M' (r .x11) (16 * n)

/-- After `from_iter` with no abort, sealed: `FiPost`, the tag kept, within `96 n + 224`, the equalities (length at
    `sp + 0x80`) of `n` elements. -/
@[irreducible] def FiPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (n : Nat)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  FiPost env ret top regs m r M' r' m' ∧ m'.getMem (regs .x12) = M'.getMem (regs .x12) ∧
    (env.next m').toNat ≤ (env.next M').toNat + (96 * n + 224) ∧
    (m'.getMem (top + 18446744073709551328#64)).toNat = n

/-- **`from_iter`'s second contract at its call**, from `FiPreB` to `FiPostB`. -/
theorem fi_sealedB {p : Lprog (Op Reg) Reg} {j needF : Nat} (n : Nat) (hfi : FoW env p j needF)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needF (FiPreB env ret top regs m n) (FiPostB env ret top regs m n) SretVecOut := by
  have hsl : (top + 18446744073709551312#64).toNat = top.toNat - 304 := by tn
  refine Isa.TContract.mono hfi (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold FiPreB FiPre at hcp
    obtain ⟨⟨e2, e10, hsrc, hB⟩, hlen, hfit, hpl⟩ := hcp
    obtain ⟨hw, ho, -, -⟩ := frs hO hB hlim htop (a := top + 18446744073709551312#64) (n := 24) (by omega)
      (by omega)
    unfold Runtime.FromIterOptB.FromIterPreB Runtime.FromIterOptT.FromIterPreT SretPre Fits
      Runtime.FromIterOptB.fioBudget
    rw [e2, e10, hlen, Nat.mul_div_cancel_left n (by decide)]
    exact ⟨⟨ho, hw, by rw [hsl]; omega, hsrc⟩, hfit, hpl⟩
  · have he := hpre.1.1
    have hW' := hpre.2
    have hcp := hpre.1.2.2.2.2.1
    unfold FiPreB FiPre at hcp
    obtain ⟨⟨e2, e10, -, hB⟩, hlen, -, -⟩ := hcp
    have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold FiPostB FiPost
    obtain ⟨⟨hV, hl16, -⟩, hn⟩ := hP
    unfold Runtime.FromIterOptB.fioBudget at hn
    rw [hlen, Nat.mul_div_cancel_left n (by decide)] at hn
    rw [e10] at hV hl16
    have hso : ∀ a, SretVecOut r M' a → top.toNat - 416 ≤ a.toNat ∧ a.toNat + 104 < top.toNat := fun a h =>
      sret_out (k := 112) hlim (by rw [e10, hsl]; omega) (by omega) h
    have el : top + 18446744073709551312#64 + 16#64 = top + 18446744073709551328#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [Runtime.VecHdrT.vecLen_eq, el, hlen] at hl16
    have hlay := env.layout
    have hn0 := hB.1.1.1
    have hnM := hB.1.1.2.1
    have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
    refine ⟨⟨base_post hB hlim hf hc hst (fun a h => .inl (hso a h))
      (sponge_keep (out' := SretVecOut r M') hB hlim (fun a h1 h2 => ?_) hso),
      fkeep_of (lo := top.toNat - 304) (hi := top.toNat - 280) hO hB hlim hf fun a h => .inl (by
        have h' : InRange (r .x10) Layouts.Vec.byteSize a := h
        rw [e10] at h'
        unfold InRange at h'
        have h24 : Layouts.Vec.byteSize = 24 := rfl
        rw [hsl, h24] at h'
        constructor <;> omega), ?_⟩, ?_, by omega, by omega⟩
    · rcases h1 with h1 | h1
      · exact hf.getMem_below_next hB.1.1.2.1 h1 h2
      · exact hf.getMem_above (by tn) h1 h2
    · obtain ⟨-, ⟨-, -, hb, hcap⟩, hl⟩ := hV
      have ec : rvCapAt (top + 18446744073709551312#64) = top + 18446744073709551312#64 := by
        simp only [rvCapAt, Layouts.RawVecInner.cap]; exact BitVec.add_zero _
      have ep : rvPtrAt (top + 18446744073709551312#64) = top + 18446744073709551320#64 := by
        simp only [rvPtrAt, Layouts.RawVecInner.ptr, BitVec.add_assoc]; rfl
      rw [ec, ep] at hb
      rw [ec] at hcap
      rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, el] at hl
      rcases hb with h0 | ⟨h1, h2, h3⟩
      · left
        have : (m'.getMem (top + 18446744073709551328#64)).toNat = 0 := by omega
        exact BitVec.eq_of_toNat_eq this
      · right
        unfold Env.Live at h2
        refine ⟨?_, h3⟩
        rw [inWindow_iff]
        have := hW'.heapEnd_le
        have := hf.2.1
        left; constructor <;> omega
    · have hw := (tr_low hO hB).1
      have hlT := hB.2.1.2.1.lt
      simp only [Layouts.Transcript.byteSize] at hlT
      rcases hw with h | h
      · exact hf.getMem_below_next hnM (by omega) fun h' => by have := hso _ h'; omega
      · exact hf.getMem_above (by omega) (by omega) fun h' => by have := hso _ h'; omega

/-- `sumcheck`'s arguments with no abort over `n` rounds, sealed: `ScPre`, no ground challenge waiting, the count
    `3` or `5`, the rounds `n`, the heap holding `bSc n`. -/
@[irreducible] def ScPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (n : Nat)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  ScPre env ret top regs m r M' ∧ M'.getMem (regs .x12) = 0#64 ∧ (r .x14 = 3#64 ∨ r .x14 = 5#64) ∧
    (r .x16).toNat = n ∧ (env.next M').toNat + bSc n ≤ env.heapEnd.toNat

/-- After `sumcheck` with no abort, sealed: `ScPost`, unless `Err` no ground challenge waiting and the challenges
    (length at `sp + 0x98`) of `n` elements, within `bSc n`. -/
@[irreducible] def ScPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (n : Nat)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  ScPost env ret top regs m r M' r' m' ∧
    (m'.getMem (top + 18446744073709551336#64) ≠ 18446744073709551615#64 →
      m'.getMem (regs .x12) = 0#64 ∧ (m'.getMem (top + 18446744073709551352#64)).toNat = n) ∧
    (env.next m').toNat ≤ (env.next M').toNat + bSc n

/-- **`sumcheck`'s second contract at its call**, from `ScPreB` to `ScPostB`. -/
theorem sc_sealedB {p : Lprog (Op Reg) Reg} {j needC : Nat} (n : Nat) (hsc : ScW env p j needC)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needC (ScPreB env ret top regs m n) (ScPostB env ret top regs m n) Transcript.SumcheckT.Out := by
  have hO := hC.tO
  have hsl : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
  refine Isa.TContract.mono hsc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold ScPreB ScPre at hcp
    obtain ⟨⟨e2, e10, e11, heq, hB⟩, htag, h14, h16, hfit⟩ := hcp
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := top + 18446744073709551336#64) (n := 40)
      (by omega) (by omega)
    have hsrp : Transcript.SumcheckB.srpS (r .x14).toNat ≤ 3329 :=
      srpS_le (by rcases h14 with h | h <;> rw [h] <;> decide)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Transcript.SumcheckT.PreT, e2, e10, e11]
      exact ⟨hB.2.1, hB.2.2.1.mono (by tn), hw, by rw [hsl]; omega, ho, hap1, hap2, heq⟩
    · rw [e11]; exact htag
    · rw [e11]; exact sp_at hCB hC hB hlim
    · rcases h14 with h | h <;> rw [h] <;> decide
    · have : n * Transcript.SumcheckB.srpS (r .x14).toNat ≤ n * 3329 := Nat.mul_le_mul_left n hsrp
      unfold Fits Transcript.SumcheckB.scBudget
      rw [h16]
      unfold bSc at hfit
      omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold ScPreB ScPre at hcp
    obtain ⟨⟨e2, e10, e11, -, hB⟩, -, h14, h16, -⟩ := hcp
    have hsrp : Transcript.SumcheckB.srpS (r .x14).toNat ≤ 3329 :=
      srpS_le (by rcases h14 with h | h <;> rw [h] <;> decide)
    have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
    subst e2'
    obtain ⟨⟨hPT, hg⟩, hn⟩ := hP
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold ScPostB ScPost
    rw [Transcript.SumcheckT.PostT, e10, e11] at hPT
    rw [e10, e11] at hg
    refine ⟨⟨base_post hB hlim hf hc hst (fun a h => ns_out (k := 136) (n := 40) hlim (by rw [e10]; tn)
      (by omega) e11 h) hPT.1.1, fkeep_of (lo := top.toNat - 280) (hi := top.toNat - 240) hO hB hlim hf
      fun a h => ?_, fun h => ?_⟩, fun h => ⟨hg h, ?_⟩, ?_⟩
    · unfold Transcript.SumcheckT.Out NextScalar.Out at h
      rw [e10, e11] at h
      rcases h with h | h | h
      · unfold InRange at h; rw [hsl] at h; exact .inl (by omega)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · have := vecOk_of (hPT.2.2.2 h).1
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using this
    · have hl := (hPT.2.2.2 h).2
      rw [Runtime.VecHdrT.vecLen_eq] at hl
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hl
      rw [hl, h16]
    · have : n * Transcript.SumcheckB.srpS (r .x14).toNat ≤ n * 3329 := Nat.mul_le_mul_left n hsrp
      unfold Transcript.SumcheckB.scBudget at hn
      rw [h16] at hn
      unfold bSc
      omega

/-! ### The arithmetic -/

/-- The point's source as the code computes its end: `16 l` bytes. -/
theorem src_len {q l : Word} (h : SlOk env M q l) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    (q + l <<< 4).toNat - q.toNat = 16 * l.toNat := by
  obtain ⟨c, hb, hl, hc⟩ := h
  have hlay := env.layout
  have hsh : (l <<< 4).toNat = 16 * l.toNat := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rcases hb with h0 | ⟨h1, h2, h3⟩
  · have hl0 : l.toNat = 0 := by omega
    rw [BitVec.toNat_add, hsh, hl0, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt q.isLt]
    omega
  · unfold Env.Live at h2
    rw [BitVec.toNat_add, hsh]
    have := q.isLt
    have := env.heapEnd.isLt
    omega

/-- `Placed` at a later memory. -/
theorem placed_mono {X Y : MachineState} {a : Word} {k : Nat} (h : Runtime.WinB.Placed env X a k)
    (hn : (env.next X).toNat ≤ (env.next Y).toNat) : Runtime.WinB.Placed env Y a k :=
  h.imp_left fun h => by omega

/-- `from_iter`'s `Fits` from the head's room. -/
theorem fit_fi {N N0 n d hE : Nat} (hN : N ≤ N0) (h : N0 + pL d ≤ hE) (hn : n ≤ d) : N + (96 * n + 224) ≤ hE := by
  have := (c_vals d).2.2.2.2.2.2.2.2
  omega

/-- `sumcheck`'s `Fits` from the head's room. -/
theorem fit_sc {N N0 n d hE : Nat} (hN : N ≤ N0 + (96 * n + 224)) (h : N0 + pL d ≤ hE) (hn : n ≤ d) :
    N + bSc n ≤ hE := by
  have := (c_vals d).2.2.2.2.2.2.2.2
  unfold bSc
  omega

/-- `NEXT` within `c2` after `sumcheck`. -/
theorem fit_c2 {N N0 n d : Nat} (hN : N ≤ N0 + (96 * n + 224) + bSc n) (hn : n ≤ d) : N ≤ N0 + c2 d := by
  have := (c_vals d).2.2.1
  unfold bSc at hN
  omega

/-- **`sumcheck`'s count** `(1 << step) + 1` as the code computes it: `3` or `5`. -/
theorem cnt_mem (layer : Word) :
    1#64 <<< ((2#64 - (layer &&& 1#64)) &&& 63#64).toNat + 1#64 = 3#64 ∨
      1#64 <<< ((2#64 - (layer &&& 1#64)) &&& 63#64).toNat + 1#64 = 5#64 := by
  rcases step_mem (layer := layer) with h | h
  · left
    rw [show 2#64 - (layer &&& 1#64) = 1#64 from BitVec.eq_of_toNat_eq (by rw [h]; rfl)]
    decide
  · right
    rw [show 2#64 - (layer &&& 1#64) = 2#64 from BitVec.eq_of_toNat_eq (by rw [h]; rfl)]
    decide

/-- The tag kept by a call or stores keeping every word below `NEXT` and of the frame. -/
theorem tag_noneH {X Y : MachineState} (hO : OwnedT env m top (regs .x12)) (hB : BaseM env ret top regs m X)
    (hk : ∀ a : Word, (a.toNat < (env.next X).toNat ∨ top.toNat - 416 ≤ a.toNat) → Y.getMem a = X.getMem a) :
    Y.getMem (regs .x12) = X.getMem (regs .x12) :=
  hk _ (by have := hB.1.1.1; rcases (tr_low hO hB).1 with h | h <;> omega)

set_option rv_sym.heap true in
/-- **The combiner, the claim and `sumcheck` with no abort**: from the loop's head (instruction 81) to `sumcheck`'s
    `Ok` (instruction 123), or an error's stores (instructions 420, 430). -/
theorem hd_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG needS needP needF needC : Nat} (hnG : 416 + needG ≤ need)
    (hnS : 416 + needS ≤ need) (hnP : 416 + needP ≤ need) (hnF : 416 + needF ≤ need) (hnC : 416 + needC ≤ need)
    (hgc : GcW env p L.grindCheck.idx needG) (hsa : SaW env p L.sample.idx needS)
    (hpe : PeW env p L.polyEval.idx needP) (hfi : FoW env p L.fromIter.idx needF)
    (hsc : ScW env p L.sumcheck.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) (layer : Word)
    (hk : ∀ N0 R M, SInvB env ret top regs m N0 layer R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 246, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, HInvB env ret top regs m layer R M → Runtime.WinB.Placed env M (R .x25) (16 * (R .x20).toNat) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h9, h18, h19, h22, hl0, hB, h30, hV, hP⟩, h11, htag, hs38, hlen, hfit⟩ hpl
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hgc' := gc_sealedB (ret := ret) hgc hC hCB hlim
  have hsa' := smp_sealedB (ret := ret) hsa hC.tO hlim
  have hfi' := fi_sealedB (ret := ret) (R .x20).toNat hfi hC.tO hlim hW.top_le h16
  have hsc' := sc_sealedB (ret := ret) (R .x20).toNat hsc hC hCB hlim hW.top_le h16
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x22 = 2#64 ∧ R .x11 = 0#64 := ⟨h2, h8, h9, h18, h19, h22, h11⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hl1 : 1 ≤ layer.toNat := by
    have : layer.toNat ≠ 0 := fun h' => hl0 (BitVec.eq_of_toNat_eq (by rw [h']; rfl))
    omega
  have hroom : (env.next M).toNat + pL (dN regs) ≤ env.heapEnd.toNat := head_fit hfit hl1
  have hnd : (R .x20).toNat ≤ dN regs := by omega
  have hX := PLift.up (And.intro hB (And.intro h30 (And.intro hV (And.intro hP (And.intro htag
    (And.intro hs38 (And.intro hpl (And.intro hfit (And.intro hroom hnd)))))))))
  clear hB h2 h8 h9 h18 h19 h22 h30 hV hP h11 htag hs38 hpl hfit hroom hnd
  rv_introT hR
  rv_symT hp stop [246, 840, 860] with [hL, hlim] using [hgc', hsa', hpe, hfi', hsc']
  all_goals have e68 : (top + 18446744073709551304#64).toNat = top.toNat - 312 := by tn
  all_goals have e50 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  · obtain ⟨hB, -, -, -, htag, -⟩ := hX.down
    unfold GcPreB GcPre
    exact ⟨⟨rfl, rfl, (base_slot hC.tO hB hlim (by omega) (by omega)).1⟩,
      (tag_slot (c := 18446744073709551304#64) hC.tO hB hlim (by decide) (by decide)).trans htag, rfl⟩
  · unfold TrPostB TrPost at hret1_16
    exact err_okB env p i L hp hstk (by omega) hW h16 hC hfin 840 (by omega) _ _ ⟨rfl, rfl, hret1_16.1.1⟩
  · unfold TrPostB TrPost at hret1_16; unfold GcPre; exact ⟨rfl, rfl, hret1_16.1.1⟩
  · obtain ⟨-, -, ⟨c, hb, hl, -⟩, -⟩ := hX.down
    have n1 := Tactic.next_setMem (env := env) (N := M) (a := top + 18446744073709551304#64)
      (v := 2#64 - (layer &&& 1#64))
      (Tactic.next_ne_of_stack (by rw [e68]; omega))
    have n2 := Tactic.next_setMem (env := env) (N := m2) (a := top + 18446744073709551280#64) (v := r2 .x10)
      (Tactic.next_ne_of_stack (by rw [e50]; omega))
    have g1 := hret1_14.1
    have g2 := hret2_14.1
    have gx := hret2_14.2.1
    rw [n1] at g1
    refine Multilinear.OwnSliceT.OwnSlice.of_bufT (hb.mono ?_) hl ?_ <;> rw [n2] <;> omega
  · obtain ⟨-, -, -, ⟨c, hP⟩, -, -, hpl, -, hroom, hnd⟩ := hX.down
    unfold TrPostB TrPost at hret2_16 hret1_16
    have n1 := Tactic.next_setMem (env := env) (N := M) (a := top + 18446744073709551304#64)
      (v := 2#64 - (layer &&& 1#64))
      (Tactic.next_ne_of_stack (by rw [e68]; omega))
    have n2 := Tactic.next_setMem (env := env) (N := m2) (a := top + 18446744073709551280#64) (v := r2 .x10)
      (Tactic.next_ne_of_stack (by rw [e50]; omega))
    have g1 := hret1_14.1
    have g2 := hret2_14.1
    have g3 := hret3_14.1
    rw [n1] at g1
    rw [n2] at g3
    obtain ⟨b2, -⟩ := base_slot (a := top + 18446744073709551280#64) (v := r2 .x10) hC.tO hret2_16.1.1 hlim
      (by omega) (by omega)
    obtain ⟨b3, -⟩ := base_none b2 hlim hret3_14 hret3_17 hret3_15 keep3_1
    have hnx3 : (env.next M).toNat ≤ (env.next m3).toNat := by omega
    have hN3 : (env.next m3).toNat ≤ (env.next M).toNat := by
      have q1 := hret1_16.2.2; have := hret2_16.2.2; rw [n1] at q1; omega
    have hS : SlOk env m3 (R .x25) (R .x20) := ⟨c, hP.mono hnx3⟩
    unfold FiPreB FiPre
    exact ⟨⟨rfl, rfl, srcT_of hS hret3_14.2.1, b3⟩, src_len hS hret3_14.2.1, fit_fi hN3 hroom hnd,
      placed_mono hpl hnx3⟩
  · obtain ⟨-, -, -, -, -, -, -, -, hroom, hnd⟩ := hX.down
    unfold TrPostB TrPost at hret2_16 hret1_16
    unfold FiPostB FiPost at hret4_16
    have n1 := Tactic.next_setMem (env := env) (N := M) (a := top + 18446744073709551304#64)
      (v := 2#64 - (layer &&& 1#64))
      (Tactic.next_ne_of_stack (by rw [e68]; omega))
    obtain ⟨b2, -⟩ := base_slot (a := top + 18446744073709551280#64) (v := r2 .x10) hC.tO hret2_16.1.1 hlim
      (by omega) (by omega)
    obtain ⟨-, k3⟩ := base_none b2 hlim hret3_14 hret3_17 hret3_15 keep3_1
    have rd1 : MachineState.getMem m1 (top + 18446744073709551304#64) = 2#64 - (layer &&& 1#64) :=
      (hret1_16.1.2.hi (by rw [e68]; omega) (Nat.zero_le _) (by rw [e68]; omega)).trans
        MachineState.getMem_setMem_eq
    have hN4 : (env.next m4).toNat ≤ (env.next M).toNat + (96 * (R .x20).toNat + 224) := by
      have q1 := hret1_16.2.2; have := hret2_16.2.2; have := hret4_16.2.2.1; rw [n1] at q1; omega
    unfold ScPreB ScPre
    refine ⟨⟨rfl, rfl, rfl, hret4_16.1.2.2, hret4_16.1.1⟩, ?_, ?_, hret4_16.2.2.2, fit_sc hN4 hroom hnd⟩
    · exact hret4_16.2.1.trans ((tag_noneH hC.tO b2 k3).trans ((tag_slot (c := 18446744073709551280#64) hC.tO
        hret2_16.1.1 hlim (by decide) (by decide)).trans hret2_16.2.1))
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      rw [rd1]
      exact cnt_mem layer
  · unfold ScPostB ScPost at hret5_16
    exact err_okB env p i L hp hstk (by omega) hW h16 hC hfin 860 (by omega) _ _ ⟨rfl, rfl, hret5_16.1.1⟩
  · obtain ⟨-, h30, -, -, -, hs38, -, hfit, -, hnd⟩ := hX.down
    unfold ScPostB ScPost at hret5_16; unfold FiPostB FiPost at hret4_16; unfold TrPostB TrPost at hret1_16 hret2_16
    have n1 := Tactic.next_setMem (env := env) (N := M) (a := top + 18446744073709551304#64)
      (v := 2#64 - (layer &&& 1#64))
      (Tactic.next_ne_of_stack (by rw [e68]; omega))
    have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
    have rd : ∀ a : Word, top.toNat - 416 ≤ a.toNat → a.toNat + 8 ≤ top.toNat - 304 →
        a.toNat ≠ top.toNat - 336 → MachineState.getMem m5 a = (M.setMem (top + 18446744073709551304#64)
          (2#64 - (layer &&& 1#64))).getMem a := fun a h1 h2 h3 => by
      have i1 : a.toNat + 8 ≤ top.toNat - 280 :=
        Nat.le_trans h2 (Nat.sub_le_sub_left (show 280 ≤ 304 by decide) _)
      have i4 : a.toNat < top.toNat := by have := Nat.sub_le top.toNat 304; omega
      have i5 : (top + 18446744073709551200#64).toNat ≤ a.toNat := by rw [hsp]; exact h1
      rw [hret5_16.1.2.1.lo h1 i1 (Nat.sub_le _ _), hret4_16.1.2.1.lo h1 h2 (Nat.sub_le _ _),
        keep3_1 a (Tactic.le_of_toNat i5),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e50]; clear * - h3; omega)),
        hret2_16.1.2.hi h1 (Nat.zero_le _) i4, hret1_16.1.2.hi h1 (Nat.zero_le _) i4]
    obtain ⟨htg, hl5⟩ := hret5_16.2.1 hc
    have hN5 : (env.next m5).toNat ≤ (env.next M).toNat + (96 * (R .x20).toNat + 224) + bSc (R .x20).toNat := by
      have q1 := hret1_16.2.2; have := hret2_16.2.2; have := hret4_16.2.2.1; have := hret5_16.2.2
      rw [n1] at q1; omega
    refine hk (env.next M).toNat _ _ ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, hret5_16.1.1, ?_, ?_, hret5_16.1.2.2 hc⟩,
      ⟨fit_c2 hN5 hnd, htg, ?_, hfit⟩, ?_⟩
    · rw [rd _ (by tn) (by tn) (by tn), Transcript.getMem_setMem_off (by decide)]; exact h30
    · rw [rd _ (by tn) (by tn) (by tn), MachineState.getMem_setMem_eq]
    · rw [rd _ (by tn) (by tn) (by tn), Transcript.getMem_setMem_off (by decide)]; exact hs38
    · show (MachineState.getMem m5 (top + 18446744073709551352#64)).toNat + layer.toNat = dN regs
      omega

end Rv64mc.Proof.Bus.GkrB

/-- info: 'Rv64mc.Proof.Bus.GkrB.hd_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrB.hd_okB
