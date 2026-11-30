/-
  Rv64mc.Proof.WalkC.S5TFK

  The callees' contracts at the calls of the tail of `walk`'s combined part `S5C` (template labels 382 to 524): each
  the no-abort one `WalkB` seals (`WalkB.saKB`, `hvKB`, `cmKB`, `feKB`, `ckKB`, `meKB`) with the callee's functional
  one, combined (`HoldsT.and_both`, `HoldsT.of_holds`) and sealed:

  * `Sponge::sample` (`saKC`, with `Sample.spec`): the challenge's limbs, the sponge sampled;
  * `Digest::halves` (`hvKC`, with `DigestHalves.spec`): the halves of the public input's digest at the slot;
  * `committed(0)` (`cmKC`, `CommittedT.specT` a second time, over the placements of the functional layout `G`):
    `committed`'s result for column `0` of `G`;
  * `from_elem` (`feKC`, with `FromElemEW.FnT`): `n` zeros;
  * `clone` (`ckKC`, with `CloneEF.CloneSpecF`): the source's elements copied;
  * `multilinear_eval::<K>` (`meKC`, with `MultilinearEvalKW.FnT`): the line through the two `K`s at the point.

  ## Main definitions

  * `SaPC`, `SaQC`, `HvPC`, `HvQC`, `CmPC`, `CmQC`, `FeQC`, `CkPC`, `CkQC`, `MeQC`

  ## Main results

  * `saKC`, `hvKC`, `cmKC`, `feKC`, `ckKC`, `meKC`
-/

import Rv64mc.Proof.WalkC.S5TFDefs
import Rv64mc.Proof.WalkB.S5TE
import Rv64mc.Proof.Runtime.CloneEF
import Rv64mc.Proof.Runtime.FromElemEW
import Rv64mc.Spec.Hash.DigestHalves
import Rv64mc.Spec.Transcript.Sample

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Spec.Layout (ResultPlacementAt)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.WalkT (tr sp T5 H5 SaP FeP CkP MeP HvP)
open Rv64mc.Proof.WalkB (SaPB SaQB HvPB HvQB CmPB CmQB FePB FeQB CkPB CkQB MePB MeQB saKB hvKB cmKB feKB ckKB meKB
  placements_at placements_live)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState} {Ms : MachineState}
  {c0 q0 rq rn c q l l0 : Word} {L : Model.LayoutRust} {n : Nat}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **A total contract restated**, the postcondition read with the precondition. -/
theorem sealP {p : Lprog (Op Reg) Reg} {j k : Nat} {Pre Pre' : (Reg → Word) → MachineState → Prop}
    {Post Post' : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Out : (Reg → Word) → MachineState → Word → Prop}
    {Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    (h : HoldsT env p j k Pre Post Out Stop) (hpre : ∀ r m, Pre' r m → Pre r m)
    (hpost : ∀ r m r' m', Pre' r m → Post r m r' m' → Post' r m r' m') : HoldsT env p j k Pre' Post' Out Stop :=
  Isa.TContract.mono (h.pre_mono hpre) (fun _ _ _ _ h => h)
    (fun _ _ r M r' M' hp ⟨⟨ha, hf, hs, hP⟩, hc⟩ => ⟨⟨ha, hf, hs, hpost r M r' M' hp.1.2.2.2.2.1 hP⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h)

/-! ## `Sponge::sample` -/

/-- `Sponge::sample`'s arguments: `SaPB`, the sponge `s` at the transcript. -/
@[irreducible] def SaPC (s : Model.SpongeRust) (L : Model.LayoutRust) (n : Nat) (env : Env) (ret top : Word)
    (regs : Reg → Word) (m Ms : MachineState) (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState) :
    Prop :=
  SaPB L n env ret top regs m Ms c0 q0 rq rn c q l l0 r M ∧ SpongeAt M (tr top) s

/-- After `Sponge::sample`: `SaQB`, the challenge's limbs, the sponge sampled. -/
@[irreducible] def SaQC (s : Model.SpongeRust) (L : Model.LayoutRust) (n : Nat) (env : Env) (ret top : Word)
    (regs : Reg → Word) (m Ms : MachineState) (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState)
    (r' : Reg → Word) (M' : MachineState) : Prop :=
  SaQB L n env ret top regs m Ms c0 q0 rq rn c q l l0 r M r' M' ∧ r' .x10 = (Model.limbs s.sample.1).1 ∧
    r' .x11 = (Model.limbs s.sample.1).2 ∧ SpongeAt M' (tr top) s.sample.2

/-- **`Sponge::sample` with no abort and its challenge at label 386.** -/
theorem saKC {p : Lprog (Op Reg) Reg} {j needS : Nat}
    (hsa : HoldsT env p j needS (Transcript.SampleT.PreT env)
      (fun r m r' m' => Transcript.SampleB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Sample.Out)
    (hsaF : Sample.spec env p j needS) (hC : WalkT.Ctx env top regs m) (hH : H5 env top regs m Ms c0 q0)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (s : Model.SpongeRust) :
    HoldsT env p j needS (SaPC s L n env ret top regs m Ms c0 q0 rq rn c q l l0)
      (SaQC s L n env ret top regs m Ms c0 q0 rq rn c q l l0) Sample.Out := by
  have htl := top.isLt
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  refine sealP (((saKB (L := L) (n := n) (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l)
    (l0 := l0) hsa hC hH hlim)).of_holds (hsaF s)) (fun r M h => ?_) fun r M r' M' hp h => ?_
  · unfold SaPC at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨h1, ?_⟩
    have h1' := h1
    unfold SaPB SaP at h1'
    obtain ⟨⟨e2, e10, -⟩, -⟩ := h1'
    unfold Sample.Pre InFrame
    rw [e10, e2, esp, etr]
    simp only [Layouts.Sponge.byteSize]
    exact ⟨h2, by omega, by omega⟩
  · obtain ⟨hq, h1, h2, h3⟩ := h
    unfold SaPC at hp
    have e10 : r .x10 = tr top := by unfold SaPB SaP at hp; exact hp.1.1.2.1
    unfold SaQC
    rw [e10] at h3
    exact ⟨hq, h1, h2, h3⟩

/-! ## `Digest::halves` -/

/-- `Digest::halves`' arguments: `HvPB`, the digest `d` at `a1`, owned. -/
@[irreducible] def HvPC (d : List (BitVec 8)) (L : Model.LayoutRust) (n : Nat) (env : Env) (ret top : Word)
    (regs : Reg → Word) (m Ms : MachineState) (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState) :
    Prop :=
  HvPB L n env ret top regs m Ms c0 q0 rq rn c q l l0 r M ∧ DigestAt M (r .x11) d ∧
    env.Owned M (r .x2) (r .x11) Layouts.Digest.byteSize

/-- After `Digest::halves`: `HvQB`, the halves at the slot. -/
@[irreducible] def HvQC (d : List (BitVec 8)) (L : Model.LayoutRust) (n : Nat) (env : Env) (ret top : Word)
    (regs : Reg → Word) (m Ms : MachineState) (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState)
    (r' : Reg → Word) (M' : MachineState) : Prop :=
  HvQB L n env ret top regs m Ms c0 q0 rq rn c q l l0 r M r' M' ∧
    EAt M' (top + 18446744073709551056#64) (Model.digestHalvesRust d).1 ∧
    EAt M' (top + 18446744073709551072#64) (Model.digestHalvesRust d).2

/-- **`Digest::halves` with no abort and its value at label 392.** -/
theorem hvKC {p : Lprog (Op Reg) Reg} {j needH : Nat}
    (hhv : HoldsT env p j needH (WalkT.HvSafePre env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) Rv64mc.Spec.Hash.DigestHalves.Out)
    (hhvF : Rv64mc.Spec.Hash.DigestHalves.spec env p j needH) (hC : WalkT.Ctx env top regs m)
    (hH : H5 env top regs m Ms c0 q0) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (d : List (BitVec 8)) :
    HoldsT env p j needH (HvPC d L n env ret top regs m Ms c0 q0 rq rn c q l l0)
      (HvQC d L n env ret top regs m Ms c0 q0 rq rn c q l l0) Rv64mc.Spec.Hash.DigestHalves.Out := by
  have htl := top.isLt
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  refine sealP ((hvKB (L := L) (n := n) (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l)
    (l0 := l0) hhv hC hH hlim htop hal).of_holds (hhvF d)) (fun r M h => ?_) fun r M r' M' hp h => ?_
  · unfold HvPC at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, h2, h3, ?_⟩
    have h1' := h1
    unfold HvPB HvP at h1'
    obtain ⟨⟨e2, e10, -⟩, -⟩ := h1'
    unfold Env.Owned
    rw [e10, e2, es, hsp]
    simp only [Layouts.E.byteSize]
    omega
  · obtain ⟨hq, h1, h2⟩ := h
    unfold HvPC at hp
    have e10 : r .x10 = top + 18446744073709551056#64 := by unfold HvPB HvP at hp; exact hp.1.1.2.1
    unfold HvQC
    rw [e10] at h1 h2
    refine ⟨hq, h1, ?_⟩
    have e : top + 18446744073709551056#64 + BitVec.ofNat 64 Layouts.E.byteSize = top + 18446744073709551072#64 := by
      simp only [Layouts.E.byteSize, BitVec.add_assoc, BitVec.reduceAdd]
    rw [e] at h2
    exact h2

/-! ## `committed(0)` -/

/-- `committed`'s arguments: `CmPB`, the `Layout` at `sp + 0x200` also the functional layout `G`'s. -/
@[irreducible] def CmPC (G : Model.LayoutRust) (L : Model.LayoutRust) (n : Nat) (env : Env) (ret top : Word)
    (regs : Reg → Word) (m Ms : MachineState) (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState) :
    Prop :=
  CmPB L n env ret top regs m Ms c0 q0 rq rn c q l l0 r M ∧ ∃ bc, BuiltLayoutAt env M (WalkW.lay top) G bc

/-- After `committed`: `CmQB`, the result `committed(0)`'s in `G`. -/
@[irreducible] def CmQC (G : Model.LayoutRust) (L : Model.LayoutRust) (n : Nat) (env : Env) (ret top : Word)
    (regs : Reg → Word) (m Ms : MachineState) (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState)
    (r' : Reg → Word) (M' : MachineState) : Prop :=
  CmQB L n env ret top regs m Ms c0 q0 rq rn c q l l0 r M r' M' ∧
    ResultPlacementAt M' (top + 18446744073709551056#64) (G.placements.getD 0 none)

/-- **`committed(0)` with no abort and its value in `G` at label 402.** -/
theorem cmKC {p : Lprog (Op Reg) Reg} {j needC : Nat} (hcmF : Layout.CommittedT.specT env p j needC)
    (hcmW : HoldsT env p j needC (WalkB.CmPreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) Spec.Layout.Committed.Out)
    (hC : WalkT.Ctx env top regs m) (hH : H5 env top regs m Ms c0 q0)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (G : Model.LayoutRust) :
    HoldsT env p j needC (CmPC G L n env ret top regs m Ms c0 q0 rq rn c q l l0)
      (CmQC G L n env ret top regs m Ms c0 q0 rq rn c q l l0) Spec.Layout.Committed.Out := by
  have hl := env.layout
  have htl := top.isLt
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have hG := ((hcmF G.placements).mono_stop (Stop' := AbortStop) fun _ _ _ _ _ h => h.elim).pre_mono
    (Pre' := fun r M => CmPC G L n env ret top regs m Ms c0 q0 rq rn c q l l0 r M) fun r M' h => by
    unfold CmPC CmPB at h
    obtain ⟨⟨e2, e10, e11, e12, -, hT5, -, -⟩, bc, hBl⟩ := h
    have hnM : (env.next M').toNat ≤ env.heapEnd.toNat := hT5.st.base.1.1.2.1
    have hs := WalkT.cmLay5 (hH.get hT5.st.rel).1 hnM
    rw [← e11, ← e12] at hs
    obtain ⟨p112, hlt, hel⟩ := placements_at hBl
    have hlv := placements_live hBl
    unfold Env.Live at hlv
    simp only [WalkW.lay, BitVec.add_assoc, BitVec.reduceAdd] at p112 hel hlv
    rw [← e11] at hel hlv
    rw [← e12] at p112
    have hcm : WalkT.CmPre env r M' := by
      unfold WalkT.CmPre; rw [e10]; exact ⟨hs, .inr ⟨by omega, by omega⟩, by rw [es]; omega⟩
    have hown : env.Owned M' (r .x2) (r .x10) Layouts.ResultPlacement.byteSize := by
      unfold Env.Owned; rw [e10, e2, es, hsp]; simp only [Layouts.ResultPlacement.byteSize]; omega
    exact ⟨⟨⟨p112, by simp only [Layouts.OptionPlacement.byteSize]; omega, hel⟩, hown⟩, hcm.1, hcm.2.1, hcm.2.2⟩
  refine sealP ((cmKB (L := L) (n := n) (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l) (l0 := l0)
    hcmF hcmW hC hH hlim htop hal).and_both hG) (fun r M h => ⟨by unfold CmPC at h; exact h.1, h⟩)
    fun r M r' M' hp h => ?_
  obtain ⟨hq, h1⟩ := h
  unfold CmPC CmPB at hp
  obtain ⟨⟨-, e10, -, -, e13, -⟩, -⟩ := hp
  unfold Spec.Layout.Committed.Post at h1
  rw [e10, e13] at h1
  unfold CmQC
  exact ⟨hq, h1⟩

/-! ## `from_elem` -/

/-- After `from_elem`: `FeQB`, the buffer holding `n` copies of `E::new(a1, 0)`. -/
@[irreducible] def FeQC (L : Model.LayoutRust) (n : Nat) (env : Env) (ret top : Word) (regs : Reg → Word)
    (m Ms : MachineState) (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState) (r' : Reg → Word)
    (M' : MachineState) : Prop :=
  FeQB L n env ret top regs m Ms c0 q0 rq rn c q l l0 r M r' M' ∧
    EListAt M' (M'.getMem (top + 18446744073709551352#64)) (List.replicate (r .x12).toNat (r .x11, 0#64)) ∧
    ((r .x12).toNat = 0 ∨ env.Fresh M M' (M'.getMem (top + 18446744073709551352#64)) ((r .x12).toNat * 16))

/-- **`from_elem` with no abort and its elements at label 419.** -/
theorem feKC {p : Lprog (Op Reg) Reg} {j needF : Nat}
    (hfe : HoldsT env p j needF (Runtime.FromElemB.FromElemPreB env)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.FromElemB.feBudget regs m) SretVecOut)
    (hfeF : Runtime.FromElemEW.FnT env p j needF) (hC : WalkT.Ctx env top regs m) (hH : H5 env top regs m Ms c0 q0)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needF (FePB L n env ret top regs m Ms c0 q0 rq rn c q l l0)
      (FeQC L n env ret top regs m Ms c0 q0 rq rn c q l l0) SretVecOut := by
  have htl := top.isLt
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551344#64).toNat = top.toNat - 272 := by tn
  have hF := hfeF.pre_mono (Pre' := fun r M => FePB L n env ret top regs m Ms c0 q0 rq rn c q l l0 r M)
    fun r M' h => by
    unfold FePB at h
    obtain ⟨hfp, -, -, -⟩ := h
    unfold FeP at hfp
    obtain ⟨e2, e10, -⟩ := hfp
    refine ⟨⟨.inr (by rw [e2, e10, es, hsp]; omega), by rw [e10, es]; simp only [Layouts.Vec.byteSize]; omega⟩, ?_,
      by rw [e10, es]; omega⟩
    unfold InWin; rw [e10, es]; simp only [Layouts.Vec.byteSize]; right; omega
  refine sealP ((feKB (L := L) (n := n) (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l) (l0 := l0)
    hfe hC hH hlim htop hal).and_both hF) (fun r M h => ⟨h, h⟩) fun r M r' M' hp h => ?_
  obtain ⟨hq, ⟨-, -, hfr⟩, h1⟩ := h
  have e10 : r .x10 = top + 18446744073709551344#64 := by unfold FePB FeP at hp; exact hp.1.2.1
  unfold Runtime.FromElemEW.Post at h1
  have hp' : vecPtr M' (r .x10) = M'.getMem (top + 18446744073709551352#64) := by
    rw [Runtime.VecHdrT.vecPtr_eq, e10]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hp'] at h1 hfr
  unfold FeQC
  exact ⟨hq, h1, hfr⟩

/-! ## `clone` -/

/-- `clone`'s arguments: `CkPB`, the source's elements `es`, apart from the result's slot. -/
@[irreducible] def CkPC (es : List (Word × Word)) (L : Model.LayoutRust) (n : Nat) (env : Env) (ret top : Word)
    (regs : Reg → Word) (m Ms : MachineState) (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState) :
    Prop :=
  CkPB L n env ret top regs m Ms c0 q0 rq rn c q l l0 r M ∧ Runtime.CloneEF.Src es r M

/-- After `clone`: `CkQB`, the clone (at `sp + 0x458`) holding `es`, its capacity the length. -/
@[irreducible] def CkQC (es : List (Word × Word)) (L : Model.LayoutRust) (n : Nat) (env : Env) (ret top : Word)
    (regs : Reg → Word) (m Ms : MachineState) (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState)
    (r' : Reg → Word) (M' : MachineState) : Prop :=
  CkQB L n env ret top regs m Ms c0 q0 rq rn c q l l0 r M r' M' ∧
    EListAt M' (vecPtr M' (top + 18446744073709551464#64)) es ∧
    vecCap M' (top + 18446744073709551464#64) = r .x12 ∧
    ((r .x12).toNat = 0 ∨ env.Fresh M M' (vecPtr M' (top + 18446744073709551464#64)) ((r .x12).toNat * 16))

/-- **`clone` with no abort and its elements at labels 429 and 474.** -/
theorem ckKC {p : Lprog (Op Reg) Reg} {j needC : Nat}
    (hcl : HoldsT env p j needC (Runtime.CloneB.ClonePreB env 16)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.CloneB.cloneBudget 16 regs m) SretVecOut)
    (hclF : Runtime.CloneEF.CloneSpecF env p j needC) (hC : WalkT.Ctx env top regs m)
    (hH : H5 env top regs m Ms c0 q0) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (es : List (Word × Word)) :
    HoldsT env p j needC (CkPC es L n env ret top regs m Ms c0 q0 rq rn c q l l0)
      (CkQC es L n env ret top regs m Ms c0 q0 rq rn c q l l0) SretVecOut := by
  have htl := top.isLt
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es' : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
  have hF := (hclF es).pre_mono (Pre' := fun r M => CkPC es L n env ret top regs m Ms c0 q0 rq rn c q l l0 r M)
    fun r M' h => by
    unfold CkPC CkPB at h
    obtain ⟨⟨hkp, -, -, -⟩, hs⟩ := h
    unfold CkP at hkp
    obtain ⟨e2, e10, hb, -⟩ := hkp
    refine ⟨⟨⟨.inr (by rw [e2, e10, es', hsp]; omega), by rw [e10, es']; simp only [Layouts.Vec.byteSize]; omega⟩,
      ?_, by rw [e10, es']; omega, hb⟩, hs⟩
    unfold InWin; rw [e10, es']; simp only [Layouts.Vec.byteSize]; right; omega
  refine sealP ((ckKB (L := L) (n := n) (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l) (l0 := l0)
    hcl hC hH hlim htop hal).and_both hF) (fun r M h => ⟨by unfold CkPC at h; exact h.1, h⟩)
    fun r M r' M' hp h => ?_
  obtain ⟨hq, ⟨-, -, hfr⟩, h1⟩ := h
  have e10 : r .x10 = top + 18446744073709551464#64 := by unfold CkPC CkPB CkP at hp; exact hp.1.1.2.1
  obtain ⟨h2, h3⟩ := Runtime.CloneEF.dst_elim h1
  rw [e10] at h2 h3 hfr
  unfold CkQC
  exact ⟨hq, h2, h3, hfr⟩

/-! ## `multilinear_eval::<K>` -/

/-- After `multilinear_eval::<K>`: `MeQB`, the line through `K(a1)`, `K(a2)` at `(a3, a4)` at the slot. -/
@[irreducible] def MeQC (L : Model.LayoutRust) (n : Nat) (env : Env) (ret top : Word) (regs : Reg → Word)
    (m Ms : MachineState) (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState) (r' : Reg → Word)
    (M' : MachineState) : Prop :=
  MeQB L n env ret top regs m Ms c0 q0 rq rn c q l l0 r M r' M' ∧
    Rv64mc.Spec.Whir.ResultEAt M' (top + 18446744073709551056#64) (Model.multilinearEvalRust [Model.eNew (r .x11),
      Model.eNew (r .x12)] [Model.ofLimbsW (r .x13, r .x14)])

/-- **`multilinear_eval::<K>` with no abort and its value at labels 436 and 483.** -/
theorem meKC {p : Lprog (Op Reg) Reg} {j needE : Nat}
    (hme : HoldsT env p j needE (Multilinear.MultilinearEvalKB.PreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + Multilinear.MultilinearEvalKB.mlkBudget)
      (Rv64mc.Spec.Whir.SretOut 24))
    (hmeF : Multilinear.MultilinearEvalKW.FnT env p j needE) (hC : WalkT.Ctx env top regs m)
    (hH : H5 env top regs m Ms c0 q0) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needE (MePB L n env ret top regs m Ms c0 q0 rq rn c q l l0)
      (MeQC L n env ret top regs m Ms c0 q0 rq rn c q l l0) (Rv64mc.Spec.Whir.SretOut 24) := by
  have htl := top.isLt
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have hF := hmeF.pre_mono (Pre' := fun r M => MePB L n env ret top regs m Ms c0 q0 rq rn c q l l0 r M)
    fun r M' h => by
    unfold MePB at h
    obtain ⟨hmp, -, -⟩ := h
    unfold MeP at hmp
    obtain ⟨e2, e10, -⟩ := hmp
    refine ⟨?_, by rw [e10, es]; omega, .inr (by rw [e2, e10, es, hsp]; omega), by rw [e10, es]; omega⟩
    unfold InWin; rw [e10, es]; right; omega
  refine sealP ((meKB (L := L) (n := n) (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l) (l0 := l0)
    hme hC hH hlim htop hal).and_both hF) (fun r M h => ⟨h, h⟩) fun r M r' M' hp h => ?_
  obtain ⟨hq, h1⟩ := h
  have e10 : r .x10 = top + 18446744073709551056#64 := by unfold MePB MeP at hp; exact hp.1.2.1
  unfold Spec.Multilinear.MultilinearEvalKV.Post at h1
  rw [e10] at h1
  unfold MeQC
  exact ⟨hq, h1⟩

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.saKC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.saKC

/-- info: 'Rv64mc.Proof.WalkC.cmKC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.cmKC

/-- info: 'Rv64mc.Proof.WalkC.ckKC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.ckKC
