/-
  Rv64mc.Proof.Bus.BusBalB.PAWrC

  `verify_bus_balance`'s calls in the claims parts with no abort, each sealed as `BusBalT`'s wrappers (`Cl1`, `Cw`)
  with the heap below `NEXT` kept (`HK`), `NEXT`'s rise within the callee's budget and the transcript's tag kept:
  `try_map` (`tm_sealedB`), `Vec<ColumnClaim>::from` (`fr_sealedB`), the claim closure (`cc_sealedB`),
  `RawVec<ColumnClaim>::grow_one` (`go_sealedB`) and `index_mle` (`im_sealedB`, from its point `OwnSlice`).

  ## Main definitions

  * `TmPreB`, `TmPostB`, `FrPreB`, `FrPostB`, `CcPreB`, `CcPostB`, `GoPreB`, `GoPostB`

  ## Main results

  * `nt_call`, `tm_sealedB`, `fr_sealedB`, `cc_sealedB`, `go_sealedB`, `im_sealedB`
-/

import Rv64mc.Proof.Bus.BusBalB.PAWrT

namespace Rv64mc.Proof.Bus.BusBalB.PA

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Bus.GkrT (HKeep)
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Multilinear.DotSafeT (elemsAt elemsAt_length sliceArgs_elemsAt)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **A call writing only the frame**: the heap below `NEXT` and the transcript's tag kept. -/
theorem nt_call {out' : Word → Prop} {M X : MachineState} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hf : env.Frame (top + 18446744073709550464#64) out' M X)
    (hout : ∀ a, out' a → top.toNat - 1152 ≤ a.toNat ∧ a.toNat < top.toNat) :
    HK env M X ∧ X.getMem (regs .x12) = M.getMem (regs .x12) := by
  have hl := env.layout
  have hT := hC.hT
  have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  refine ⟨hk_frame hf hnx fun a h => by have := hout a h; omega,
    hf.getMem_above (by omega) (by omega) fun h => by have := hout _ h; omega⟩

/-- `try_map`'s arguments with no abort, sealed: `TmPre`, at least two values, the heap holding its budget. -/
@[irreducible] def TmPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  TmPre env ret top regs m r M' ∧ 1 < (M'.getMem (M'.getMem (r .x11 + 24#64) + 16#64)).toNat ∧
    (env.next M').toNat + TryMapB.tmBudget r M' ≤ env.heapEnd.toNat

/-- After `try_map` with no abort, sealed: `TmPost`, the heap and the tag kept, `NEXT` within its budget. -/
@[irreducible] def TmPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  TmPost env ret top regs m r M' r' m' ∧ HK env M' m' ∧
    (env.next m').toNat ≤ (env.next M').toNat + TryMapB.tmBudget r M' ∧
    m'.getMem (regs .x12) = M'.getMem (regs .x12)

/-- **`try_map`'s contract with no abort at its call**, from `TmPreB` to `TmPostB`. -/
theorem tm_sealedB {p : Lprog (Op Reg) Reg} {j needT : Nat} (htm : TmW env p j needT) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needT (TmPreB env ret top regs m) (TmPostB env ret top regs m)
      (fun regs _ => InRange (regs .x10) (2 * Layouts.ColumnClaim.byteSize)) := by
  have hO := hC.tO
  refine Isa.TContract.mono htm (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold TmPreB at hcp
    obtain ⟨htp, h1, hfit⟩ := hcp
    unfold TmPre at htp
    obtain ⟨e2, ⟨l1, l2, al⟩, ⟨c1, c2, ca⟩, hb, ⟨v1, v2, -⟩, hv, hB⟩ := htp
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 96) l1 (by omega)
    obtain ⟨hwC, hoC, -, -⟩ := frs hO hB hlim htop (a := r .x11) (n := 32) c1 (by omega)
    obtain ⟨-, hoV, -, -⟩ := frs hO hB hlim htop (a := M'.getMem (r .x11 + 24#64)) (n := 24) v1 (by omega)
    refine ⟨?_, h1, hfit⟩
    unfold TryMapT.PreT TryMapT.ClosureT
    rw [e2]
    exact ⟨hoS, hwS, al, hwC, ca, hoC, hb, hv, hoV⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold TmPreB at hcp
    obtain ⟨htp, -, -⟩ := hcp
    unfold TmPre at htp
    obtain ⟨e2, hS, -, -, -, -, hB⟩ := htp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold TmPostB TmPost
    obtain ⟨hPT, hN⟩ := hP
    unfold TryMapT.PostT TryMapT.ClaimT at hPT
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 96) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => h
    obtain ⟨hk, ht⟩ := nt_call hC hlim hB.1.1.2.1 hf fun a h => by
      unfold InRange at h; have := hS.1; have := hS.2.1; simp only [Layouts.ColumnClaim.byteSize] at h; omega
    exact ⟨⟨b, k1, k2, hPT.1.1, hPT.2.1⟩, hk, hN, ht⟩

/-- `From`'s arguments with no abort, sealed: `FrPre`, the heap holding `103`. -/
@[irreducible] def FrPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  FrPre env ret top regs m r M' ∧ (env.next M').toNat + 103 ≤ env.heapEnd.toNat

/-- After `From` with no abort, sealed: `FrPost`, the heap and the tag kept, `NEXT` within `103`. -/
@[irreducible] def FrPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  FrPost env ret top regs m r M' r' m' ∧ HK env M' m' ∧ (env.next m').toNat ≤ (env.next M').toNat + 103 ∧
    m'.getMem (regs .x12) = M'.getMem (regs .x12)

/-- **`From`'s contract with no abort at its call**, from `FrPreB` to `FrPostB`. -/
theorem fr_sealedB {p : Lprog (Op Reg) Reg} {j needF : Nat} (hfr : FrW env p j needF) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needF (FrPreB env ret top regs m) (FrPostB env ret top regs m) SretVecOut := by
  have hO := hC.tO
  refine Isa.TContract.mono hfr (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold FrPreB at hcp
    obtain ⟨hfp, hfit⟩ := hcp
    unfold FrPre at hfp
    obtain ⟨e2, ⟨l1, l2, al⟩, ⟨c1, c2, -⟩, hB⟩ := hfp
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 24) l1 (by omega)
    obtain ⟨hwC, hoC, -, -⟩ := frs hO hB hlim htop (a := r .x11) (n := 96) c1 (by omega)
    refine ⟨?_, hfit⟩
    unfold ClaimsFromT.FromPreT SretPre
    rw [e2]
    exact ⟨hoS, hwS, al, hwC, hoC⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold FrPreB at hcp
    obtain ⟨hfp, -⟩ := hcp
    unfold FrPre at hfp
    obtain ⟨e2, hS, -, hB⟩ := hfp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold FrPostB FrPost
    obtain ⟨hPT, hN⟩ := hP
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 24) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => h
    obtain ⟨hk, ht⟩ := nt_call hC hlim hB.1.1.2.1 hf fun a h => by
      unfold SretVecOut InRange at h; have := hS.1; have := hS.2.1; simp only [Layouts.Vec.byteSize] at h; omega
    exact ⟨⟨b, k1, k2, hPT⟩, hk, hN, ht⟩

/-- The claim closure's arguments with no abort, sealed: `CcPre`, the heap holding its budget. -/
@[irreducible] def CcPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  CcPre env ret top regs m r M' ∧ (env.next M').toNat + ColumnClaimB.claimBudget r M' ≤ env.heapEnd.toNat

/-- After the claim closure with no abort, sealed: `CcPost`, the heap and the tag kept, `NEXT` within its
    budget. -/
@[irreducible] def CcPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  CcPost env ret top regs m r M' r' m' ∧ HK env M' m' ∧
    (env.next m').toNat ≤ (env.next M').toNat + ColumnClaimB.claimBudget r M' ∧
    m'.getMem (regs .x12) = M'.getMem (regs .x12)

/-- **The claim closure's contract with no abort at its calls**, from `CcPreB` to `CcPostB`. -/
theorem cc_sealedB {p : Lprog (Op Reg) Reg} {j needC : Nat} (hcc : CcW env p j needC) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needC (CcPreB env ret top regs m) (CcPostB env ret top regs m)
      (fun regs _ => InRange (regs .x10) Layouts.ColumnClaim.byteSize) := by
  have hO := hC.tO
  refine Isa.TContract.mono hcc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold CcPreB at hcp
    obtain ⟨hcp', hfit⟩ := hcp
    unfold CcPre at hcp'
    obtain ⟨e2, ⟨l1, l2, al⟩, hb, hB⟩ := hcp'
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 48) l1 (by omega)
    refine ⟨?_, hfit⟩
    unfold ColumnClaimT.ClaimPreT
    rw [e2]
    exact ⟨hoS, hwS, al, hb⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold CcPreB at hcp
    obtain ⟨hcp', -⟩ := hcp
    unfold CcPre at hcp'
    obtain ⟨e2, hS, -, hB⟩ := hcp'
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold CcPostB CcPost
    obtain ⟨hPT, hN⟩ := hP
    unfold ColumnClaimT.ClaimPostT at hPT
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 48) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => h
    obtain ⟨hk, ht⟩ := nt_call hC hlim hB.1.1.2.1 hf fun a h => by
      unfold InRange at h; have := hS.1; have := hS.2.1; simp only [Layouts.ColumnClaim.byteSize] at h; omega
    exact ⟨⟨b, k1, k2, hPT.1⟩, hk, hN, ht⟩

/-- `grow_one`'s arguments with no abort, sealed: `GoPre`, the heap holding its budget, `3 cap + 9` claims below
    `2^63` bytes. -/
@[irreducible] def GoPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  GoPre env ret top regs m r M' ∧
    (3 * (M'.getMem (rvCapAt (r .x10))).toNat + 9) * Layouts.ColumnClaim.byteSize < 2 ^ 63 ∧
    (env.next M').toNat + Runtime.GrowOneB.growOneBudget Layouts.ColumnClaim.byteSize r M' ≤ env.heapEnd.toNat

/-- After `grow_one` with no abort, sealed: `GoPost`, the heap and the tag kept, `NEXT` within its budget. -/
@[irreducible] def GoPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  GoPost env ret top regs m r M' r' m' ∧ HK env M' m' ∧
    (env.next m').toNat ≤ (env.next M').toNat + Runtime.GrowOneB.growOneBudget Layouts.ColumnClaim.byteSize r M' ∧
    m'.getMem (regs .x12) = M'.getMem (regs .x12)

/-- **`grow_one`'s contract with no abort at its calls**, from `GoPreB` to `GoPostB`. -/
theorem go_sealedB {p : Lprog (Op Reg) Reg} {j needG : Nat} (hgo : GoW env p j needG) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needG (GoPreB env ret top regs m) (GoPostB env ret top regs m) GrowOut := by
  have hO := hC.tO
  refine Isa.TContract.mono hgo (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold GoPreB at hcp
    obtain ⟨hgp, hsz, hfit⟩ := hcp
    unfold GoPre at hgp
    obtain ⟨e2, ⟨l1, l2, al⟩, hV, hB⟩ := hgp
    obtain ⟨-, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 16) l1 (by omega)
    obtain ⟨-, hR, -⟩ := hV
    refine ⟨?_, hsz, by decide, hfit⟩
    unfold Runtime.GrowAmortizedT.GrowPreT GrowPre
    rw [e2]
    exact ⟨⟨hoS, by decide, by decide, by decide, hR.2.2.1.live, hR.2.2.2⟩, hR⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold GoPreB at hcp
    obtain ⟨hgp, -, -⟩ := hcp
    unfold GoPre at hgp
    obtain ⟨e2, hS, -, hB⟩ := hgp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold GoPostB GoPost
    obtain ⟨⟨hPT, -⟩, hN⟩ := hP
    have hl := hS.2.1
    have hout : ∀ a, GrowOut r M' a → InRange (r .x10) 16 a := fun a h => by
      unfold GrowOut at h
      unfold InRange
      rcases h with h | h <;> rw [h]
      · simp only [rvCapAt, Layouts.RawVecInner.cap, BitVec.add_zero]; omega
      · simp only [rvPtrAt, Layouts.RawVecInner.ptr]; rw [toNat_add_ofNat (by omega)]; omega
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 16) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by omega) hout
    obtain ⟨hk, ht⟩ := nt_call hC hlim hB.1.1.2.1 hf fun a h => by
      have := hout a h; unfold InRange at this; have := hS.1; omega
    exact ⟨⟨b, k1, k2, hPT⟩, hk, hN, ht⟩

/-- **`index_mle`'s safety with its heap use**: from the point `OwnSlice` it returns, `NEXT` kept. -/
theorem im_sealedB {p : Lprog (Op Reg) Reg} {i need : Nat} (h : ImW env p i need) :
    HoldsT env p i need (fun regs m => OwnSlice env m (regs .x2) (regs .x10) (regs .x11).toNat)
      (fun _ m _ m' => (env.next m').toNat ≤ (env.next m).toNat) :=
  fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩ hstop hk =>
    h (elemsAt m (regs .x10) (regs .x11).toNat) Q ret top rest regs m
      ⟨⟨he, hs, hst, hn, ⟨sliceArgs_elemsAt (Multilinear.EqEvalSafeT.lt_of_ownSlice hP),
        by rw [elemsAt_length]; exact hP⟩, hal⟩, hW⟩ hstop
      fun r' m' ⟨⟨ha', hf, hs', ⟨_, hN⟩⟩, hc⟩ => hk r' m' ⟨⟨ha', hf, hs', by omega⟩, hc⟩

end Rv64mc.Proof.Bus.BusBalB.PA
