/-
  Rv64mc.Proof.WalkB.S5TK

  The callees' no-abort contracts at the calls of `walk`'s part `S5X` after the column claims' loop (template labels
  382 to 524), sealed as `WalkT.S5K`'s are, each carrying `XT5` (the claims fitting, the ground state, `NEXT` within
  the call's charge) and what the tail reads of its result:

  * `Sponge::sample` (`saKB`, `BoolB1c.sampleW`'s statement, combined with `WalkT.saK` by `HoldsT.and_both`): the
    ground state after it from `SampleB.PostB`;
  * `Digest::halves` (`hvKB`, `BoolB3b.digestHalvesW`'s statement, with `WalkT.hvK`);
  * `committed(0)` (`cmKB`, `BoolB3b.committedW`'s and `LayoutLeafT.committed`'s statements): `committed`'s
    functional result for column `MEMORY_0` of the Model layout at `sp + 0x200`;
  * `from_elem` (`feKB`, `BoolB1a3.fromElemEW`'s), the vector's length word the argument;
  * `clone` (`ckKB`, `BoolB1a3.cloneEW`'s), the clone's length word the source's;
  * `multilinear_eval::<K>` (`meKB`, `BoolB1bI.multilinearEvalKW`'s), the clone's length word kept;
  * `grow_one<ColumnClaim>` (`gwKB`, `BoolB1a2.growOneColumnClaimW`'s), the claims copied into the new buffer.

  The sealing of `from_elem`, `clone`, `multilinear_eval::<K>` and `grow_one` copies `WalkT.S5K`'s, since the total
  contracts `WalkT.S5K` seals are not available at every heap end.

  ## Main definitions

  * `SaPB`, `SaQB`, `HvPB`, `HvQB`, `CmPB`, `CmQB`, `FePB`, `FeQB`, `CkPB`, `CkQB`, `MePB`, `MeQB`, `GwPB`, `GwQB`

  ## Main results

  * `saKB`, `hvKB`, `cmKB`, `feKB`, `ckKB`, `meKB`, `gwKB`
-/

import Rv64mc.Proof.WalkB.S5TDefs
import Rv64mc.Proof.WalkB.S7XB

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Spec.Layout (ResultPlacementAt)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Layout.FormReprT (vecT_keep vecT_buf)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Layout.LayoutOkB (LayoutOkI)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.WalkT (tr sp St5 T5 H5 W5 SaP SaQ HvP HvQ FeP FeQ CkP CkQ MeP MeQ GwP GwQ HvSafePre CmPre)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState} {Ms : MachineState}
  {c0 q0 rq rn c q l l0 : Word} {L : Model.LayoutRust} {n : Nat}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A word at or above `t - lo`, `lo` below the transcript's offset, is in the frame and not the ground word. -/
theorem outF {t a lo : Nat} (h : t - lo ≤ a) (hl : lo < 1112) (ht : 1264 ≤ t) : t - 1264 ≤ a ∧ a ≠ t - 1112 := by
  omega

/-- `ColFit5` moved to another address whose two words are the claim's. -/
theorem colFit_move {M X : MachineState} {a b : Word} (h : ColFit5 L M a)
    (h16 : X.getMem (b + 16#64) = M.getMem (a + 16#64)) (h24 : X.getMem (b + 24#64) = M.getMem (a + 24#64)) :
    ColFit5 L X b :=
  ⟨by rw [h24]; exact h.1, fun q hq => by rw [h16]; rw [h24] at hq; exact h.2 q hq⟩

/-! ## `Sponge::sample` -/

/-- `Sponge::sample`'s arguments with no abort: `SaP`, `XT5`. -/
@[irreducible] def SaPB (L : Model.LayoutRust) (n : Nat) (env : Env) (ret top : Word) (regs : Reg → Word)
    (m Ms : MachineState) (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  SaP env ret top regs m Ms c0 q0 rq rn c q l l0 r M ∧ XT5 env top L q l n M

/-- After `Sponge::sample` with no abort: `SaQ`, `XT5`. -/
@[irreducible] def SaQB (L : Model.LayoutRust) (n : Nat) (env : Env) (ret top : Word) (regs : Reg → Word)
    (m Ms : MachineState) (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState) (r' : Reg → Word)
    (M' : MachineState) : Prop :=
  SaQ env ret top regs m Ms c0 q0 rq rn c q l l0 r M r' M' ∧ XT5 env top L q l n M'

/-- **`Sponge::sample` with no abort at label 386.** -/
theorem saKB {p : Lprog (Op Reg) Reg} {j needS : Nat}
    (hsa : HoldsT env p j needS (Transcript.SampleT.PreT env)
      (fun r m r' m' => Transcript.SampleB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Sample.Out)
    (hC : WalkT.Ctx env top regs m) (hH : H5 env top regs m Ms c0 q0)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) :
    HoldsT env p j needS (SaPB L n env ret top regs m Ms c0 q0 rq rn c q l l0)
      (SaQB L n env ret top regs m Ms c0 q0 rq rn c q l l0) Sample.Out := by
  have htl := top.isLt
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have hT : Transcript.SampleT.specT env p j needS := Isa.TContract.mono hsa (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ⟨⟨ha, hf, hst, hP.1.1⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h.elim)
  have hTs := WalkT.saK (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l) (l0 := l0) hT hC hH hlim
  refine Isa.TContract.mono (hsa.and_both hTs) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold SaPB at hcp
    obtain ⟨hsp, -⟩ := hcp
    refine ⟨?_, hsp⟩
    unfold SaP at hsp
    obtain ⟨e2, e10, hT5⟩ := hsp
    unfold Transcript.SampleT.PreT
    rw [e10, e2]
    have ho := hT5.st.base.2.2.1.1
    refine ⟨hT5.st.base.2.1.1, ?_⟩
    unfold Env.Owned at ho ⊢
    simp only [Layouts.Sponge.byteSize, Layouts.Transcript.byteSize] at ho ⊢
    omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold SaPB at hcp
    obtain ⟨hsp, hX⟩ := hcp
    have hsp' := hsp
    unfold SaP at hsp'
    obtain ⟨e2, e10, hT5⟩ := hsp'
    have e2' : top' = sp top := hpre.1.1.2.symm.trans e2
    subst e2'
    obtain ⟨⟨hB, hnx⟩, hQ⟩ := hP
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold SaQB
    refine ⟨hQ, hX.callG hT5.st hlim hf (fun a h => ?_) (hnx.trans (by rw [Nat.add_zero]; exact hX.nx)) ?_⟩
    · unfold Sample.Out InRange at h; rw [e10, etr] at h; omega
    · have := hB.2; rwa [e10] at this

/-! ## `Digest::halves` -/

/-- `Digest::halves`' arguments with no abort: `HvP`, `XT5`. -/
@[irreducible] def HvPB (L : Model.LayoutRust) (n : Nat) (env : Env) (ret top : Word) (regs : Reg → Word)
    (m Ms : MachineState) (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  HvP env ret top regs m Ms c0 q0 rq rn c q l l0 r M ∧ XT5 env top L q l n M

/-- After `Digest::halves` with no abort: `HvQ`, `XT5`. -/
@[irreducible] def HvQB (L : Model.LayoutRust) (n : Nat) (env : Env) (ret top : Word) (regs : Reg → Word)
    (m Ms : MachineState) (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState) (r' : Reg → Word)
    (M' : MachineState) : Prop :=
  HvQ env ret top regs m Ms c0 q0 rq rn c q l l0 r M r' M' ∧ XT5 env top L q l n M'

/-- **`Digest::halves` with no abort at label 392.** -/
theorem hvKB {p : Lprog (Op Reg) Reg} {j needH : Nat}
    (hhv : HoldsT env p j needH (HvSafePre env) (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Rv64mc.Spec.Hash.DigestHalves.Out)
    (hC : WalkT.Ctx env top regs m) (hH : H5 env top regs m Ms c0 q0)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needH (HvPB L n env ret top regs m Ms c0 q0 rq rn c q l l0)
      (HvQB L n env ret top regs m Ms c0 q0 rq rn c q l l0) Rv64mc.Spec.Hash.DigestHalves.Out := by
  have htl := top.isLt
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have hT : HoldsT env p j needH (HvSafePre env) (fun _ _ _ _ => True) Rv64mc.Spec.Hash.DigestHalves.Out :=
    Isa.TContract.mono hhv (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hst, _⟩, hc⟩ => ⟨⟨ha, hf, hst, trivial⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
  have hTs := WalkT.hvK (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l) (l0 := l0) hT hC hH hlim
    htop hal
  refine Isa.TContract.mono (hhv.and_both hTs) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold HvPB at hcp
    obtain ⟨hsp', -⟩ := hcp
    refine ⟨?_, hsp'⟩
    unfold HvP at hsp'
    obtain ⟨e2, e10, e11, -⟩ := hsp'
    have hoI := hC.oI
    unfold HvSafePre
    unfold OffStack at hoI ⊢
    simp only [Layouts.E.byteSize, Layouts.Digest.byteSize] at hoI ⊢
    refine ⟨⟨.inr (by rw [e2, e10, hsp, es]; omega), by rw [e10, es]; omega⟩,
      .inr ⟨by rw [e10, es]; omega, by rw [e10, es]; omega⟩, by rw [e10, es]; omega, by rw [e11]; exact hC.wI, ?_⟩
    rw [e2, e11, hsp]
    omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold HvPB at hcp
    obtain ⟨hsp', hX⟩ := hcp
    have hsp2 := hsp'
    unfold HvP at hsp2
    obtain ⟨e2, e10, -, hT5⟩ := hsp2
    have e2' : top' = sp top := hpre.1.1.2.symm.trans e2
    subst e2'
    obtain ⟨⟨-, hnx⟩, hQ⟩ := hP
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold HvQB
    refine ⟨hQ, hX.call hT5.st hlim hf (fun a h => ?_) (hnx.trans (by rw [Nat.add_zero]; exact hX.nx))⟩
    unfold Rv64mc.Spec.Hash.DigestHalves.Out InRange at h; rw [e10, es] at h
    exact outF h.1 (by decide) (by omega)

/-! ## `committed(0)` -/

/-- `committed`'s arguments with no abort at label 402: the slot `sp + 0x2c0`, the `Layout`'s placements (words at
    `sp + 0x268`, `0x270`), column `0`, `T5`, `XT5`, the Model layout `L` at `sp + 0x200`. -/
@[irreducible] def CmPB (L : Model.LayoutRust) (n : Nat) (env : Env) (ret top : Word) (regs : Reg → Word)
    (m Ms : MachineState) (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = top + 18446744073709551056#64 ∧ r .x11 = M.getMem (top + 18446744073709550968#64) ∧
    r .x12 = M.getMem (top + 18446744073709550976#64) ∧ r .x13 = 0#64 ∧
    T5 env ret top regs m Ms c0 q0 rq rn M c q l l0 ∧ XT5 env top L q l n M ∧ ∃ bc, BuiltLayoutAt env M (lay top) L bc

/-- After `committed` with no abort at label 402: `T5`, `XT5`, the result `committed(0)`'s in `L`. -/
@[irreducible] def CmQB (L : Model.LayoutRust) (n : Nat) (env : Env) (ret top : Word) (regs : Reg → Word)
    (m Ms : MachineState) (c0 q0 rq rn c q l l0 : Word) (_r : Reg → Word) (_M : MachineState) (_r' : Reg → Word)
    (M' : MachineState) : Prop :=
  T5 env ret top regs m Ms c0 q0 rq rn M' c q l l0 ∧ XT5 env top L q l n M' ∧
    ResultPlacementAt M' (top + 18446744073709551056#64) (L.placements.getD 0 none)

/-- **`committed(0)` with no abort at label 402**, from `committedW`'s and `LayoutLeafT.committed`'s statements. -/
theorem cmKB {p : Lprog (Op Reg) Reg} {j needC : Nat} (hcmF : Layout.CommittedT.specT env p j needC)
    (hcmW : HoldsT env p j needC (CmPreB env) (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Spec.Layout.Committed.Out)
    (hC : WalkT.Ctx env top regs m) (hH : H5 env top regs m Ms c0 q0)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needC (CmPB L n env ret top regs m Ms c0 q0 rq rn c q l l0)
      (CmQB L n env ret top regs m Ms c0 q0 rq rn c q l l0) Spec.Layout.Committed.Out := by
  have hl := env.layout
  have htl := top.isLt
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have hc2 := (hcmW.pre_mono (Pre' := fun r M => Layout.CommittedT.PreT env L.placements r M ∧ CmPreB env r M)
    fun _ _ h => h.2).and_post (((hcmF L.placements).pre_mono fun _ _ h => h.1).mono_stop
      (Stop' := AbortStop) fun _ _ _ _ _ h => h.elim)
  refine Isa.TContract.mono hc2 (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h.elim)
  · unfold CmPB at hcp
    obtain ⟨e2, e10, e11, e12, -, hT5, -, bc, hBl⟩ := hcp
    have hnM : (env.next M').toNat ≤ env.heapEnd.toNat := hT5.st.base.1.1.2.1
    have hs := WalkT.cmLay5 (hH.get hT5.st.rel).1 hnM
    rw [← e11, ← e12] at hs
    obtain ⟨p112, hlt, hel⟩ := placements_at hBl
    have hlv := placements_live hBl
    unfold Env.Live at hlv
    simp only [lay, BitVec.add_assoc, BitVec.reduceAdd] at p112 hel hlv
    rw [← e11] at hel hlv
    rw [← e12] at p112
    have hcm : CmPre env r M' := by unfold CmPre; rw [e10]; exact ⟨hs, .inr ⟨by omega, by omega⟩, by rw [es]; omega⟩
    have hhe := env.heapEnd.isLt
    have hown : env.Owned M' (r .x2) (r .x10) Layouts.ResultPlacement.byteSize := by
      unfold Env.Owned; rw [e10, e2, es, hsp]; simp only [Layouts.ResultPlacement.byteSize]; omega
    refine ⟨⟨⟨⟨p112, by simp only [Layouts.OptionPlacement.byteSize]; omega, hel⟩, hown⟩, hcm.1, hcm.2.1, hcm.2.2⟩,
      hcm, ?_, by rw [e10]; exact .inr (by rw [es]; omega)⟩
    rcases Nat.eq_zero_or_pos (r .x12).toNat with h0 | h0
    · exact .inl h0
    · right; unfold Placed; left
      rw [p112, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · have he2 := hpre.1.1.2
    have hcp := hpre.1.2.2.2.2.1
    unfold CmPB at hcp
    obtain ⟨e2, e10, -, -, e13, hT5, hX, -⟩ := hcp
    have e2' : top' = sp top := he2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    obtain ⟨⟨-, hnx⟩, hRes⟩ := hP
    have hO : ∀ a, Rv64mc.Spec.Layout.Committed.Out r M' a → top.toNat - 560 ≤ a.toNat ∧ a.toNat < top.toNat - 536 :=
      fun a h => by
        unfold Rv64mc.Spec.Layout.Committed.Out InRange at h; rw [e10, es] at h
        simp only [Layouts.ResultPlacement.byteSize] at h; omega
    unfold CmQB
    refine ⟨(hT5.callK hC hH hlim hf hc hst (fun a h => ⟨(Nat.sub_le_sub_left (by decide) _).trans (hO a h).1,
      by have := hO a h; omega⟩) (fun b hb h => by have := hO b h; unfold W5 at hb; omega)
      fun a h => by have := hO a h; omega).1,
      hX.call hT5.st hlim hf (fun a h => outF (hO a h).1 (by decide) (by omega))
        (hnx.trans (by rw [Nat.add_zero]; exact hX.nx)), ?_⟩
    unfold Spec.Layout.Committed.Post at hRes
    rw [e10, e13] at hRes
    exact hRes

/-! ## `from_elem` -/

/-- `from_elem`'s arguments with no abort at label 419: `FeP`, `XT5`, the length at most `30`, the heap holding
    `cFe5`. -/
@[irreducible] def FePB (L : Model.LayoutRust) (n : Nat) (env : Env) (ret top : Word) (regs : Reg → Word)
    (m Ms : MachineState) (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  FeP env ret top regs m Ms c0 q0 rq rn c q l l0 r M ∧ XT5 env top L q l n M ∧ (r .x12).toNat ≤ 30 ∧
    (env.next M).toNat + cFe5 ≤ env.heapEnd.toNat

/-- After `from_elem` with no abort at label 419: `FeQ`, `XT5` within `cFe5`, the length word the argument. -/
@[irreducible] def FeQB (L : Model.LayoutRust) (n : Nat) (env : Env) (ret top : Word) (regs : Reg → Word)
    (m Ms : MachineState) (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState) (r' : Reg → Word)
    (M' : MachineState) : Prop :=
  FeQ env ret top regs m Ms c0 q0 rq rn c q l l0 r M r' M' ∧ XT5 env top L q l (n + cFe5) M' ∧
    M'.getMem (top + 18446744073709551360#64) = r .x12

/-- **`from_elem` with no abort at label 419.** -/
theorem feKB {p : Lprog (Op Reg) Reg} {j needF : Nat}
    (hfe : HoldsT env p j needF (Runtime.FromElemB.FromElemPreB env)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.FromElemB.feBudget regs m) SretVecOut)
    (hC : WalkT.Ctx env top regs m) (hH : H5 env top regs m Ms c0 q0)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needF (FePB L n env ret top regs m Ms c0 q0 rq rn c q l l0)
      (FeQB L n env ret top regs m Ms c0 q0 rq rn c q l l0) SretVecOut := by
  have htl := top.isLt
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551344#64).toNat = top.toNat - 272 := by tn
  refine Isa.TContract.mono hfe (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold FePB at hcp
    obtain ⟨hfp, -, h30, hfit⟩ := hcp
    unfold FeP at hfp
    obtain ⟨e2, e10, -⟩ := hfp
    refine ⟨⟨⟨.inr (by rw [e2, e10, es, hsp]; omega), by rw [e10, es]; simp only [Layouts.Vec.byteSize]; omega⟩, ?_,
      by rw [e10, es]; omega⟩, ?_⟩
    · unfold InWin; rw [e10, es]; simp only [Layouts.Vec.byteSize]; right; omega
    · unfold Fits Runtime.FromElemB.feBudget; unfold cFe5 at hfit; omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold FePB at hcp
    obtain ⟨hfp, hX, h30, -⟩ := hcp
    unfold FeP at hfp
    obtain ⟨e2, e10, hT⟩ := hfp
    have e2' : top' = sp top := hpre.1.1.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    have hO : ∀ a, SretVecOut r M' a → top.toNat - 272 ≤ a.toNat ∧ a.toNat < top.toNat - 248 := fun a h => by
      unfold SretVecOut InRange at h; rw [e10, es] at h; simp only [Layouts.Vec.byteSize] at h; omega
    obtain ⟨hT', -, -⟩ := hT.callK hC hH hlim hf hc hst (fun a h => ⟨(Nat.sub_le_sub_left (by decide) _).trans
      (hO a h).1, by have := hO a h; omega⟩) (fun b hb h => by have := hO b h; unfold W5 at hb; omega)
      fun a h => by have := hO a h; omega
    obtain ⟨⟨hV, hlen, hfr⟩, hnx⟩ := hP
    have hb := (vecT_buf hV).1
    have hl' : m'.getMem (top + 18446744073709551360#64) = r .x12 := by
      rw [← hlen, Runtime.VecHdrT.vecLen_eq, e10]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hp' : vecPtr m' (r .x10) = m'.getMem (top + 18446744073709551352#64) := by
      rw [Runtime.VecHdrT.vecPtr_eq, e10]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hlen, hp'] at hb
    rw [hp'] at hfr
    have hXn := hX.call hT.st hlim hf (fun a h => outF (hO a h).1 (by decide) (by omega)) (n' := n + cFe5)
      (by unfold Runtime.FromElemB.feBudget at hnx; have := hX.nx; unfold cFe5; omega)
    unfold FeQB FeQ
    rw [hl']
    refine ⟨⟨hT', hb, hfr.imp id fun ⟨f1, f2⟩ => ⟨?_, ?_, ?_, by rw [Nat.mul_comm]; exact f2⟩⟩, hXn, rfl⟩
    · rcases hT.st.cl.1 with h0 | ⟨-, h2, -⟩
      · exact .inl h0
      · unfold Env.Live at h2; right; rw [Nat.mul_comm] at h2; omega
    · have := hT.st.rel.1; omega
    · have := hT.st.base.1.1.1; omega

/-! ## `clone` -/

/-- `clone`'s arguments with no abort at labels 429 and 474: `CkP`, `XT5`, the source at most `30` long, the heap
    holding `cC5`. -/
@[irreducible] def CkPB (L : Model.LayoutRust) (n : Nat) (env : Env) (ret top : Word) (regs : Reg → Word)
    (m Ms : MachineState) (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  CkP env ret top regs m Ms c0 q0 rq rn c q l l0 r M ∧ XT5 env top L q l n M ∧ (r .x12).toNat ≤ 30 ∧
    (env.next M).toNat + cC5 ≤ env.heapEnd.toNat

/-- After `clone` with no abort: `CkQ`, `XT5` within `cC5`, the clone's length word (`sp + 0x468`) the source's. -/
@[irreducible] def CkQB (L : Model.LayoutRust) (n : Nat) (env : Env) (ret top : Word) (regs : Reg → Word)
    (m Ms : MachineState) (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState) (r' : Reg → Word)
    (M' : MachineState) : Prop :=
  CkQ env ret top regs m Ms c0 q0 rq rn c q l l0 r M r' M' ∧ XT5 env top L q l (n + cC5) M' ∧
    M'.getMem (top + 18446744073709551480#64) = r .x12

/-- **`clone` with no abort at labels 429 and 474.** -/
theorem ckKB {p : Lprog (Op Reg) Reg} {j needC : Nat}
    (hcl : HoldsT env p j needC (Runtime.CloneB.ClonePreB env 16)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.CloneB.cloneBudget 16 regs m) SretVecOut)
    (hC : WalkT.Ctx env top regs m) (hH : H5 env top regs m Ms c0 q0)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needC (CkPB L n env ret top regs m Ms c0 q0 rq rn c q l l0)
      (CkQB L n env ret top regs m Ms c0 q0 rq rn c q l l0) SretVecOut := by
  have htl := top.isLt
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
  refine Isa.TContract.mono hcl (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold CkPB at hcp
    obtain ⟨hkp, -, h30, hfit⟩ := hcp
    unfold CkP at hkp
    obtain ⟨e2, e10, hb, -⟩ := hkp
    refine ⟨⟨⟨.inr (by rw [e2, e10, es, hsp]; omega), by rw [e10, es]; simp only [Layouts.Vec.byteSize]; omega⟩, ?_,
      by rw [e10, es]; omega, hb⟩, ?_⟩
    · unfold InWin; rw [e10, es]; simp only [Layouts.Vec.byteSize]; right; omega
    · unfold Fits Runtime.CloneB.cloneBudget; unfold cC5 at hfit; omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold CkPB at hcp
    obtain ⟨hkp, hX, h30, -⟩ := hcp
    unfold CkP at hkp
    obtain ⟨e2, e10, hb, hT⟩ := hkp
    have e2' : top' = sp top := hpre.1.1.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    have hO : ∀ a, SretVecOut r M' a → top.toNat - 152 ≤ a.toNat ∧ a.toNat < top.toNat - 128 := fun a h => by
      unfold SretVecOut InRange at h; rw [e10, es] at h; simp only [Layouts.Vec.byteSize] at h; omega
    obtain ⟨hT', -, -⟩ := hT.callK hC hH hlim hf hc hst (fun a h => ⟨(Nat.sub_le_sub_left (by decide) _).trans
      (hO a h).1, by have := hO a h; omega⟩) (fun b hb h => by have := hO b h; unfold W5 at hb; omega)
      fun a h => by have := hO a h; omega
    obtain ⟨⟨hV, hlen, -⟩, hnx⟩ := hP
    unfold CkQB CkQ
    refine ⟨⟨hT', by rw [← e10]; exact hV, hb.mono hf.1⟩,
      hX.call hT.st hlim hf (fun a h => outF (hO a h).1 (by decide) (by omega))
        (by unfold Runtime.CloneB.cloneBudget at hnx; have := hX.nx; unfold cC5; omega), ?_⟩
    rw [e10, Runtime.VecHdrT.vecLen_eq] at hlen
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hlen
    exact hlen

/-! ## `multilinear_eval::<K>` -/

/-- `multilinear_eval::<K>`'s arguments with no abort: `MeP`, `XT5`, the heap holding `cMl5`. -/
@[irreducible] def MePB (L : Model.LayoutRust) (n : Nat) (env : Env) (ret top : Word) (regs : Reg → Word)
    (m Ms : MachineState) (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  MeP env ret top regs m Ms c0 q0 rq rn c q l l0 r M ∧ XT5 env top L q l n M ∧
    (env.next M).toNat + cMl5 ≤ env.heapEnd.toNat

/-- After `multilinear_eval::<K>` with no abort: `MeQ`, `XT5` within `cMl5`, the clone's length word kept. -/
@[irreducible] def MeQB (L : Model.LayoutRust) (n : Nat) (env : Env) (ret top : Word) (regs : Reg → Word)
    (m Ms : MachineState) (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState) (r' : Reg → Word)
    (M' : MachineState) : Prop :=
  MeQ env ret top regs m Ms c0 q0 rq rn c q l l0 r M r' M' ∧ XT5 env top L q l (n + cMl5) M' ∧
    M'.getMem (top + 18446744073709551480#64) = M.getMem (top + 18446744073709551480#64)

/-- **`multilinear_eval::<K>` with no abort at labels 436 and 483.** -/
theorem meKB {p : Lprog (Op Reg) Reg} {j needE : Nat}
    (hme : HoldsT env p j needE (Multilinear.MultilinearEvalKB.PreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + Multilinear.MultilinearEvalKB.mlkBudget)
      (Rv64mc.Spec.Whir.SretOut 24))
    (hC : WalkT.Ctx env top regs m) (hH : H5 env top regs m Ms c0 q0)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needE (MePB L n env ret top regs m Ms c0 q0 rq rn c q l l0)
      (MeQB L n env ret top regs m Ms c0 q0 rq rn c q l l0) (Rv64mc.Spec.Whir.SretOut 24) := by
  have htl := top.isLt
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have ev : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
  have e136 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by tn
  refine Isa.TContract.mono hme (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold MePB at hcp
    obtain ⟨hmp, -, hfit⟩ := hcp
    unfold MeP at hmp
    obtain ⟨e2, e10, -⟩ := hmp
    refine ⟨⟨?_, by rw [e10, es]; omega, .inr (by rw [e2, e10, es, hsp]; omega), by rw [e10, es]; omega⟩, hfit⟩
    unfold InWin; rw [e10, es]; right; omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold MePB at hcp
    obtain ⟨hmp, hX, -⟩ := hcp
    unfold MeP at hmp
    obtain ⟨e2, e10, hT, hV, hb⟩ := hmp
    have e2' : top' = sp top := hpre.1.1.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    have hO : ∀ a, Rv64mc.Spec.Whir.SretOut 24 r M' a → top.toNat - 560 ≤ a.toNat ∧ a.toNat < top.toNat - 536 :=
      fun a h => by unfold Rv64mc.Spec.Whir.SretOut InRange at h; rw [e10, es] at h; omega
    obtain ⟨hT', rd, -⟩ := hT.callK hC hH hlim hf hc hst (fun a h => ⟨(Nat.sub_le_sub_left (by decide) _).trans
      (hO a h).1, by have := hO a h; omega⟩) (fun b hb h => by have := hO b h; unfold W5 at hb; omega)
      fun a h => by have := hO a h; omega
    obtain ⟨-, hnx⟩ := hP
    unfold MeQB MeQ
    exact ⟨⟨hT', vecT_keep hV hf.1 fun b b1 b2 => rd b (by omega) fun h => by have := hO b h; omega, hb.mono hf.1⟩,
      hX.call hT.st hlim hf (fun a h => outF (hO a h).1 (by decide) (by omega)) (n' := n + cMl5)
        (hnx.trans (Nat.add_le_add_right hX.nx _)), rd _ (by rw [e136]; omega) fun h => by
          have := hO _ h; rw [e136] at this; omega⟩

/-! ## `grow_one` -/

/-- `grow_one`'s arguments with no abort: `GwP`, `XT5`, the capacity (`sp + 0x3c8`) at most `158`, the heap
    holding `cGr5`. -/
@[irreducible] def GwPB (L : Model.LayoutRust) (n : Nat) (env : Env) (ret top : Word) (regs : Reg → Word)
    (m Ms : MachineState) (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  GwP env ret top regs m Ms c0 q0 rq rn c q l l0 r M ∧ XT5 env top L q l n M ∧ c.toNat ≤ 158 ∧
    (env.next M).toNat + cGr5 ≤ env.heapEnd.toNat

/-- After `grow_one` with no abort: `GwQ`, `XT5` of the claims in the new buffer (pointer at `sp + 0x3d0`) within
    `cGr5`. -/
@[irreducible] def GwQB (L : Model.LayoutRust) (n : Nat) (env : Env) (ret top : Word) (regs : Reg → Word)
    (m Ms : MachineState) (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState) (r' : Reg → Word)
    (M' : MachineState) : Prop :=
  GwQ env ret top regs m Ms c0 q0 rq rn c q l l0 r M r' M' ∧
    XT5 env top L (M'.getMem (top + 18446744073709551328#64)) l (n + cGr5) M'

/-- **`grow_one` with no abort at labels 454 and 505.** -/
theorem gwKB {p : Lprog (Op Reg) Reg} {j needG : Nat}
    (hgo : HoldsT env p j needG (Runtime.GrowOneB.GrowOnePreB env Layouts.ColumnClaim.byteAlign
        Layouts.ColumnClaim.byteSize)
      (fun regs m r' m' => Runtime.GrowOneB.GrowOnePostB env Layouts.ColumnClaim.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat +
          Runtime.GrowOneB.growOneBudget Layouts.ColumnClaim.byteSize regs m) GrowOut)
    (hC : WalkT.Ctx env top regs m) (hH : H5 env top regs m Ms c0 q0)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needG (GwPB L n env ret top regs m Ms c0 q0 rq rn c q l l0)
      (GwQB L n env ret top regs m Ms c0 q0 rq rn c q l l0) GrowOut := by
  have htl := top.isLt
  have hlay := env.layout
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have e320 : (top + 18446744073709551320#64).toNat = top.toNat - 296 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have rc : rvCapAt (top + 18446744073709551320#64) = top + 18446744073709551320#64 := by
    rw [Runtime.GrowOne.rvCapAt_eq]
  have rp : rvPtrAt (top + 18446744073709551320#64) = top + 18446744073709551328#64 := by
    simp only [Runtime.GrowOne.rvPtrAt_eq, BitVec.add_assoc, BitVec.reduceAdd]
  have hsz : Layouts.ColumnClaim.byteSize = 48 := rfl
  have hag : Layouts.ColumnClaim.byteAlign = 8 := rfl
  refine Isa.TContract.mono hgo (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold GwPB at hcp
    obtain ⟨hgp, -, h158, hfit⟩ := hcp
    unfold GwP at hgp
    obtain ⟨e2, e10, hT, -⟩ := hgp
    obtain ⟨cb, -, c63, -⟩ := hT.st.cl
    rw [hsz, hag]
    unfold Runtime.GrowOneB.GrowOnePreB Runtime.GrowAmortizedT.GrowPreT GrowPre RawVecT Fits
      Runtime.GrowOneB.growOneBudget
    rw [e10, rc, rp, hT.wc, hT.wq]
    refine ⟨⟨⟨⟨.inr (by rw [e2, e320, hsp]; omega), by rw [e320]; simp only [Layouts.RawVecInner.byteSize]; omega⟩,
      by decide, by decide, by decide, ?_, by omega⟩, ?_, by rw [e320]; omega, cb, by omega⟩, by omega, by decide,
      by unfold cGr5 at hfit; omega⟩
    · rcases cb with h0 | ⟨-, h2, -⟩
      · exact .inl h0
      · exact .inr h2
    · unfold InWin; rw [e320]; simp only [Layouts.RawVecInner.byteSize]; right; omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold GwPB at hcp
    obtain ⟨hgp, hX, h158, -⟩ := hcp
    unfold GwP at hgp
    obtain ⟨e2, e10, hT, hb⟩ := hgp
    have e2' : top' = sp top := hpre.1.1.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    obtain ⟨⟨⟨⟨hg1, hg2, hg3⟩, ⟨-, -, hb', h63⟩⟩, -⟩, hnx⟩ := hP
    simp only [hsz] at hg1 hg2 hg3 hb' h63 hnx
    simp only [e10, rc, rp] at hg1 hg2 hg3 hb' h63 hnx
    rw [hT.wc, hT.wq] at hg3
    rw [hT.wc] at hg1
    have e328 : (top + 18446744073709551320#64 + 8#64).toNat = top.toNat - 288 := by
      rw [BitVec.toNat_add, e320, BitVec.toNat_ofNat]; omega
    have ho : ∀ a, GrowOut r M' a → a.toNat = top.toNat - 296 ∨ a.toNat = top.toNat - 288 := fun a ha => by
      rcases WalkT.growOut_at (b := top + 18446744073709551320#64) ha e10 with e | e <;> rw [e]
      · exact .inl e320
      · exact .inr e328
    have hl := hT.st.cl.2.1
    obtain ⟨hS', rd⟩ := hT.st.grow hC hH hlim htop hf hc hst ho (by omega) hg2 hg3 hb' h63
    have k : ∀ c : Word, top.toNat - 1264 ≤ (top + c).toNat → (top + c).toNat ≠ top.toNat - 296 →
        (top + c).toNat ≠ top.toNat - 288 → m'.getMem (top + c) = M'.getMem (top + c) := fun c h1 h2 h3 =>
      rd _ h1 fun h => by rcases ho _ h with e | e <;> omega
    have w28 := hT.w28
    have w30 := hT.w30
    have w70 := hT.w70
    have wl := hT.wl
    rw [← k _ (by tn) (by tn) (by tn)] at w28 w30 w70 wl
    have hcb := hT.st.cl.1
    have hXn : XT5 env top L (m'.getMem (top + 18446744073709551328#64)) l (n + cGr5) m' := by
      refine ⟨?_, ?_, fun j hj => colFit_move (hX.fit j hj) ?_ ?_⟩
      · have := hX.gr
        unfold Ground at this ⊢
        rw [rd _ (by rw [etr]; omega) fun h => by rcases ho _ h with e | e <;> omega]
        exact this
      · have := hX.nx; unfold Runtime.GrowOneB.growOneBudget at hnx; rw [e10, rc, hT.wc] at hnx; unfold cGr5; omega
      · exact grown_word hcb hb' (by omega) hg3 (by omega) (by omega) rfl
      · exact grown_word hcb hb' (by omega) hg3 (by omega) (by omega) rfl
    unfold GwQB GwQ
    exact ⟨⟨⟨_, _, ⟨hS', w28, w30, w70, rfl, rfl, wl⟩, by omega⟩, hb.mono hf.1,
      fun a h1 h2 h3 => rd a h1 fun h => by rcases ho a h with e | e <;> omega⟩, hXn⟩

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.saKB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.saKB

/-- info: 'Rv64mc.Proof.WalkB.hvKB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.hvKB

/-- info: 'Rv64mc.Proof.WalkB.cmKB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.cmKB

/-- info: 'Rv64mc.Proof.WalkB.feKB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.feKB

/-- info: 'Rv64mc.Proof.WalkB.ckKB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.ckKB

/-- info: 'Rv64mc.Proof.WalkB.meKB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.meKB

/-- info: 'Rv64mc.Proof.WalkB.gwKB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.gwKB
