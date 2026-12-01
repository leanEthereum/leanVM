/-
  Rv64mc.Proof.Bus.GkrT.Head

  The layer loop's first calls in `verify_gkr_grand_products` (instructions 81 to 123): the combiner's grind
  (`grind_check`) and sample (`Sponge::sample`), the claim (`poly_eval` over the values), the equalities
  (`spec_from_iter_nested` over the point, `Vec<Option<E>>`) and `sumcheck` over them, to its `Ok` (`SInv`) or an
  error's stores. `grind_check`, `sample`, `spec_from_iter_nested` and `sumcheck` go through sealed contracts
  (`gc_sealed`, `smp_sealed`, `fi_sealed`, `sc_sealed`) whose pre and post carry `BaseM`.

  ## Main definitions

  * `GcPre`, `TrPost`, `SmpPre`, `FiPre`, `FiPost`, `ScPre`, `ScPost`, `SInv`

  ## Main results

  * `tr_out`, `gc_sealed`, `smp_sealed`, `sret_out`, `sret_in`, `fi_sealed`, `sc_sealed`, `srcT_of`, `hd_ok`
-/

import Rv64mc.Proof.Bus.GkrT.Entry
import Rv64mc.Proof.Transcript.GrindCheckT
import Rv64mc.Proof.Runtime.FromIterOptT

namespace Rv64mc.Proof.Bus.GkrT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- A transcript call's arguments, sealed: the stack pointer, the transcript in `a0`, `BaseM`. -/
@[irreducible] def GcPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709551200#64 ∧ r .x10 = regs .x12 ∧ BaseM env ret top regs m M'

/-- After a transcript call, sealed: `BaseM` of the memory it returns, the frame kept. -/
@[irreducible] def TrPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (_r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top 0 0 M' m'

/-- A transcript call's `out` (the sponge, the stream offset) as `base_call` asks. -/
theorem tr_out {a : Word} (h : InRange (regs .x12) Layouts.Sponge.byteSize a ∨
    a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset) :
    (top.toNat - 416 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) ∨ InRange (regs .x12) Layouts.Sponge.byteSize a ∨
      a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset := .inr h

/-- **`grind_check`'s contract at its calls**, from `GcPre` to `TrPost`. -/
theorem gc_sealed {p : Lprog (Op Reg) Reg} {j needG : Nat} (hgc : Transcript.GrindCheckT.specT env p j needG)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) :
    HoldsT env p j needG (GcPre env ret top regs m) (TrPost env ret top regs m) GrindCheck.Out
      (Stop := AbortStop) := by
  refine Isa.TContract.mono hgc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold GcPre at hcp
    obtain ⟨e2, e10, hB⟩ := hcp
    rw [Transcript.GrindCheckT.PreT, e2, e10]
    exact ⟨hB.2.1, hB.2.2.1.mono (by tn)⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold GcPre at hcp
    obtain ⟨e2, e10, hB⟩ := hcp
    have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold TrPost
    rw [Transcript.GrindCheckT.PostT, e10] at hP
    have ho : ∀ a, GrindCheck.Out r M' a → InRange (regs .x12) Layouts.Sponge.byteSize a ∨
        a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset := fun a h => by
      unfold GrindCheck.Out at h; rwa [e10] at h
    exact ⟨base_post hB hlim hf hc hst (fun a h => tr_out (ho a h)) hP.1.1,
      fkeep_of hO hB hlim hf fun a h => .inr (ho a h)⟩

/-- **`Sponge::sample`'s contract at its call**, from `GcPre` (the sponge is the transcript's first field) to
    `TrPost`. -/
theorem smp_sealed {p : Lprog (Op Reg) Reg} {j needS : Nat} (hsa : Transcript.SampleT.specT env p j needS)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) :
    HoldsT env p j needS (GcPre env ret top regs m) (TrPost env ret top regs m) Sample.Out
      (Stop := AbortStop) := by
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
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold TrPost
    rw [Transcript.SampleT.PostT, e10] at hP
    have ho : ∀ a, Sample.Out r M' a → InRange (regs .x12) Layouts.Sponge.byteSize a := fun a h => by
      unfold Sample.Out at h; rwa [e10] at h
    exact ⟨base_post hB hlim hf hc hst (fun a h => tr_out (.inl (ho a h))) hP,
      fkeep_of hO hB hlim hf fun a h => .inr (.inl (ho a h))⟩

/-- A builder's `SretVecOut` at a slot `sp + k` of the frame. -/
theorem sret_out {r : Reg → Word} {M' : MachineState} {k : Nat} {a : Word}
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (h10 : (r .x10).toNat = top.toNat - 416 + k)
    (hk : k + 24 + 104 ≤ 416) (h : SretVecOut r M' a) : top.toNat - 416 ≤ a.toNat ∧ a.toNat + 104 < top.toNat := by
  unfold SretVecOut InRange at h
  simp only [Layouts.Vec.byteSize] at h
  omega

/-- A builder's `SretVecOut` at a slot `sp + k`, as a range. -/
theorem sret_in {r : Reg → Word} {M' : MachineState} {k : Nat} {a : Word}
    (h10 : (r .x10).toNat = top.toNat - 416 + k) (h : SretVecOut r M' a) :
    top.toNat - 416 + k ≤ a.toNat ∧ a.toNat < top.toNat - 416 + k + 24 := by
  unfold SretVecOut InRange at h
  simp only [Layouts.Vec.byteSize] at h
  omega

/-- `spec_from_iter_nested`'s arguments, sealed: the stack pointer, the slot `sp + 0x70`, the source `SrcT`,
    `BaseM`. -/
@[irreducible] def FiPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709551200#64 ∧ r .x10 = top + 18446744073709551312#64 ∧
    Runtime.FromIterOptT.SrcT env (r .x11) (r .x12) ∧ BaseM env ret top regs m M'

/-- After `spec_from_iter_nested`, sealed: `BaseM`, the frame but the slot kept, the equalities' buffer (`sp + 0x78`,
    length at `sp + 0x80`)
    empty or in the windows and aligned, as `sumcheck` asks. -/
@[irreducible] def FiPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (_r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top (top.toNat - 304) (top.toNat - 280) M' m' ∧
    (m'.getMem (top + 18446744073709551328#64) = 0#64 ∨
    inWindow (m'.getMem (top + 18446744073709551320#64)) (24 * (m'.getMem (top + 18446744073709551328#64)).toNat)
      = true ∧ (m'.getMem (top + 18446744073709551320#64)).toNat % 8 = 0)

/-- **`spec_from_iter_nested`'s contract at its call**, from `FiPre` to `FiPost`. -/
theorem fi_sealed {p : Lprog (Op Reg) Reg} {j needF : Nat}
    (hfi : Runtime.FromIterOptT.FromIterSpecT env p j needF) (hO : OwnedT env m top (regs .x12))
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needF (FiPre env ret top regs m) (FiPost env ret top regs m) SretVecOut
      (Stop := AbortStop) := by
  have hsl : (top + 18446744073709551312#64).toNat = top.toNat - 304 := by tn
  refine Isa.TContract.mono hfi (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold FiPre at hcp
    obtain ⟨e2, e10, hsrc, hB⟩ := hcp
    obtain ⟨hw, ho, -, -⟩ := frs hO hB hlim htop (a := top + 18446744073709551312#64) (n := 24) (by omega)
      (by omega)
    unfold Runtime.FromIterOptT.FromIterPreT SretPre
    rw [e2, e10]
    exact ⟨ho, hw, by rw [hsl]; omega, hsrc⟩
  · have he := hpre.1.1
    have hW' := hpre.2
    have hcp := hpre.1.2.2.2.2.1
    unfold FiPre at hcp
    obtain ⟨e2, e10, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold FiPost
    obtain ⟨hV, -, -⟩ := hP
    rw [e10] at hV
    have hso : ∀ a, SretVecOut r M' a → top.toNat - 416 ≤ a.toNat ∧ a.toNat + 104 < top.toNat := fun a h =>
      sret_out (k := 112) hlim (by rw [e10, hsl]; omega) (by omega) h
    refine ⟨base_post hB hlim hf hc hst (fun a h => .inl (hso a h))
      (sponge_keep (out' := SretVecOut r M') hB hlim (fun a h1 h2 => ?_) hso),
      fkeep_of (lo := top.toNat - 304) (hi := top.toNat - 280) hO hB hlim hf fun a h => .inl (by
        have h' : InRange (r .x10) Layouts.Vec.byteSize a := h
        rw [e10] at h'
        unfold InRange at h'
        have h24 : Layouts.Vec.byteSize = 24 := rfl
        rw [hsl, h24] at h'
        constructor <;> omega), ?_⟩
    · rcases h1 with h1 | h1
      · exact hf.getMem_below_next hB.1.1.2.1 h1 h2
      · exact hf.getMem_above (by tn) h1 h2
    · obtain ⟨-, ⟨-, -, hb, hcap⟩, hl⟩ := hV
      have ec : rvCapAt (top + 18446744073709551312#64) = top + 18446744073709551312#64 := by
        simp only [rvCapAt, Layouts.RawVecInner.cap]; exact BitVec.add_zero _
      have ep : rvPtrAt (top + 18446744073709551312#64) = top + 18446744073709551320#64 := by
        simp only [rvPtrAt, Layouts.RawVecInner.ptr, BitVec.add_assoc]; rfl
      have el : top + 18446744073709551312#64 + 16#64 = top + 18446744073709551328#64 := by
        rw [BitVec.add_assoc]; rfl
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

/-- `sumcheck`'s arguments, sealed: the stack pointer, the result `sp + 0x88`, the transcript, the equalities
    (`a5`, `a6`) as `SumcheckT.PreT` asks, `BaseM`. -/
@[irreducible] def ScPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709551200#64 ∧ r .x10 = top + 18446744073709551336#64 ∧ r .x11 = regs .x12 ∧
    (r .x16 = 0#64 ∨ inWindow (r .x15) (24 * (r .x16).toNat) = true ∧ (r .x15).toNat % 8 = 0) ∧
    BaseM env ret top regs m M'

/-- After `sumcheck`, sealed: `BaseM`, the frame but the result kept, and unless `Err` the challenges at `sp + 0x88` a
    vector's words. -/
@[irreducible] def ScPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (_r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top (top.toNat - 280) (top.toNat - 240) M' m' ∧
    (m'.getMem (top + 18446744073709551336#64) ≠ 18446744073709551615#64 →
    VecOk env m' (m'.getMem (top + 18446744073709551336#64)) (m'.getMem (top + 18446744073709551344#64))
      (m'.getMem (top + 18446744073709551352#64)))

/-- **`sumcheck`'s contract at its call**, from `ScPre` to `ScPost`. -/
theorem sc_sealed {p : Lprog (Op Reg) Reg} {j needC : Nat} (hsc : Transcript.SumcheckT.specT env p j needC)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needC (ScPre env ret top regs m) (ScPost env ret top regs m) Transcript.SumcheckT.Out
      (Stop := AbortStop) := by
  have hsl : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
  refine Isa.TContract.mono hsc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold ScPre at hcp
    obtain ⟨e2, e10, e11, heq, hB⟩ := hcp
    obtain ⟨hw, ho, hap1, hap2⟩ := frs hO hB hlim htop (a := top + 18446744073709551336#64) (n := 40)
      (by omega) (by omega)
    rw [Transcript.SumcheckT.PreT, e2, e10, e11]
    exact ⟨hB.2.1, hB.2.2.1.mono (by tn), hw, by rw [hsl]; omega, ho, hap1, hap2, heq⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold ScPre at hcp
    obtain ⟨e2, e10, e11, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold ScPost
    rw [Transcript.SumcheckT.PostT, e10, e11] at hP
    refine ⟨base_post hB hlim hf hc hst (fun a h => ns_out (k := 136) (n := 40) hlim (by rw [e10]; tn) (by omega)
      e11 h) hP.1.1, fkeep_of (lo := top.toNat - 280) (hi := top.toNat - 240) hO hB hlim hf fun a h => ?_,
      fun h => ?_⟩
    · unfold Transcript.SumcheckT.Out NextScalar.Out at h
      rw [e10, e11] at h
      rcases h with h | h | h
      · unfold InRange at h; rw [hsl] at h; exact .inl (by omega)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    have := vecOk_of (hP.2.2.2 h).1
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using this

/-- **The point's elements as `spec_from_iter_nested`'s source**, as the code computes its end. -/
theorem srcT_of {q l : Word} (h : SlOk env M q l) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    Runtime.FromIterOptT.SrcT env q (q + l <<< 4) := by
  obtain ⟨c, hb, hl, hc⟩ := h
  have hlay := env.layout
  have hsh : (l <<< 4).toNat = 16 * l.toNat := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rcases hb with h0 | ⟨h1, h2, h3⟩
  · have hl0 : l.toNat = 0 := by omega
    have e : q + l <<< 4 = q := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hsh, hl0, Nat.mul_zero, Nat.add_zero]
      exact Nat.mod_eq_of_lt q.isLt
    rw [e]
    exact ⟨Nat.le_refl _, by simp, .inl rfl⟩
  · unfold Env.Live at h2
    have e : (q + l <<< 4).toNat = q.toNat + 16 * l.toNat := by
      rw [BitVec.toNat_add, hsh]; have := q.isLt; omega
    refine ⟨by omega, by omega, .inr ⟨.inl ⟨h1, by omega⟩, h3⟩⟩

/-- After `sumcheck`'s `Ok` (instruction 123), `layer` left: the stack pointer, the result `x8`, `layer`, the
    transcript, the niche `-1`; `BaseM`; the allocation bound; the step `2 - layer % 2` at `sp + 0x68`; the
    challenges `(x10, x21, x25)` a vector's words. -/
def SInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (layer : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ layer ≠ 0#64 ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ BaseM env ret top regs m M ∧
    M.getMem (top + 18446744073709551248#64) = 9223372036854775800#64 ∧
    M.getMem (top + 18446744073709551304#64) = 2#64 - (layer &&& 1#64) ∧ VecOk env M (R .x10) (R .x21) (R .x25)

set_option rv_sym.heap true in
/-- **The combiner, the claim and `sumcheck`**: from the loop's head (instruction 81) to `sumcheck`'s `Ok`
    (instruction 123), or an error's stores (instructions 420, 430). -/
theorem hd_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG needS needP needF needC : Nat} (hnG : 416 + needG ≤ need)
    (hnS : 416 + needS ≤ need) (hnP : 416 + needP ≤ need) (hnF : 416 + needF ≤ need) (hnC : 416 + needC ≤ need)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needG)
    (hsa : Transcript.SampleT.specT env p L.sample.idx needS)
    (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP)
    (hfi : Runtime.FromIterOptT.FromIterSpecT env p L.fromIter.idx needF)
    (hsc : Transcript.SumcheckT.specT env p L.sumcheck.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) (layer : Word)
    (hk : ∀ R M, SInv env ret top regs m layer R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 246, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, HInv env ret top regs m layer R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h9, h18, h19, h22, hl0, hB, h30, hV, hP⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hgc' := gc_sealed (ret := ret) hgc hC.tO hlim
  have hsa' := smp_sealed (ret := ret) hsa hC.tO hlim
  have hpe' := Multilinear.PolyEvalSafeT.polySafe hpe
  have hfi' := fi_sealed (ret := ret) hfi hC.tO hlim hW.top_le h16
  have hsc' := sc_sealed (ret := ret) hsc hC.tO hlim hW.top_le h16
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x22 = 2#64 := ⟨h2, h8, h9, h18, h19, h22⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro h30 (And.intro hV hP)))
  clear hB h2 h8 h9 h18 h19 h22 h30 hV hP
  rv_introT hR
  rv_symT hp stop [246, 840, 860] with [hL, hlim] using [hgc', hsa', hpe', hfi', hsc']
  all_goals have e68 : (top + 18446744073709551304#64).toNat = top.toNat - 312 := by tn
  all_goals have e50 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  · unfold GcPre; exact ⟨rfl, rfl, (base_slot hC.tO hX.down.1 hlim (by omega) (by omega)).1⟩
  · unfold TrPost at hret1_16
    exact err_ok env p i L hp hstk (by omega) hW h16 hC hfin 840 (by omega) _ _ ⟨rfl, rfl, hret1_16.1⟩
  · unfold TrPost at hret1_16; unfold GcPre; exact ⟨rfl, rfl, hret1_16.1⟩
  · obtain ⟨c, hb, hl, -⟩ := hX.down.2.2.1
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
  · unfold TrPost at hret2_16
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
    obtain ⟨b2, -⟩ := base_slot (a := top + 18446744073709551280#64) (v := r2 .x10) hC.tO hret2_16.1 hlim
      (by omega) (by omega)
    obtain ⟨b3, -⟩ := base_none b2 hlim hret3_14 hret3_16 hret3_15 keep3_1
    obtain ⟨c, hP⟩ := hX.down.2.2.2
    unfold FiPre
    exact ⟨rfl, rfl, srcT_of ⟨c, hP.mono (by omega)⟩ hret3_14.2.1, b3⟩
  · unfold FiPost at hret4_16; unfold ScPre; exact ⟨rfl, rfl, rfl, hret4_16.2.2, hret4_16.1⟩
  · unfold ScPost at hret5_16
    exact err_ok env p i L hp hstk (by omega) hW h16 hC hfin 860 (by omega) _ _ ⟨rfl, rfl, hret5_16.1⟩
  · unfold ScPost at hret5_16; unfold FiPost at hret4_16; unfold TrPost at hret1_16 hret2_16
    have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
    have rd : ∀ a : Word, top.toNat - 416 ≤ a.toNat → a.toNat + 8 ≤ top.toNat - 304 →
        a.toNat ≠ top.toNat - 336 → MachineState.getMem m5 a = (M.setMem (top + 18446744073709551304#64)
          (2#64 - (layer &&& 1#64))).getMem a := fun a h1 h2 h3 => by
      have i1 : a.toNat + 8 ≤ top.toNat - 280 :=
        Nat.le_trans h2 (Nat.sub_le_sub_left (show 280 ≤ 304 by decide) _)
      have i4 : a.toNat < top.toNat := by have := Nat.sub_le top.toNat 304; omega
      have i5 : (top + 18446744073709551200#64).toNat ≤ a.toNat := by rw [hsp]; exact h1
      rw [hret5_16.2.1.lo h1 i1 (Nat.sub_le _ _), hret4_16.2.1.lo h1 h2 (Nat.sub_le _ _),
        keep3_1 a (Tactic.le_of_toNat i5),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e50]; clear * - h3; omega)),
        hret2_16.2.hi h1 (Nat.zero_le _) i4, hret1_16.2.hi h1 (Nat.zero_le _) i4]
    refine hk _ _ ⟨rfl, rfl, rfl, hl0, rfl, rfl, hret5_16.1, ?_, ?_, hret5_16.2.2 ?_⟩
    · rw [rd _ (by tn) (by tn) (by tn), Transcript.getMem_setMem_off (by decide)]; exact hX.down.2.1
    · rw [rd _ (by tn) (by tn) (by tn), MachineState.getMem_setMem_eq]
    · exact hc

end Rv64mc.Proof.Bus.GkrT
