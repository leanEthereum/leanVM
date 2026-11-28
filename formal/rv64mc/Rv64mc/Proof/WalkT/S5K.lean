/-
  Rv64mc.Proof.WalkT.S5K

  The callees' contracts at the calls of `walk`'s part `S5` after the column claims' loop (template labels 382 to
  524), sealed: each from the stack pointer, its slot and `T5`, to `T5` again and what the part reads of its result.
  `Sponge::sample` of the transcript (`saK`), `Digest::halves` of the public input into `sp + 0x2c0` (`hvK`, from
  `hvSafe`), `committed` into `sp + 0x2c0` (`cmK`, from `cmSafe`), `from_elem` into `sp + 0x3e0` (`feK`: its buffer
  above the claims' and the first state's `NEXT`), `clone` into `sp + 0x458` (`ckK`), `multilinear_eval::<K>` into
  `sp + 0x2c0` (`meK`), `grow_one` of the claims' header (`gwK`, through `St5.grow`).

  ## Main definitions

  * `SaP`, `SaQ`, `HvP`, `HvQ`, `CmP`, `CmQ`, `FeP`, `FeQ`, `CkP`, `CkQ`, `MeP`, `MeQ`, `GwP`, `GwQ`

  ## Main results

  * `saK`, `hvK`, `cmK`, `feK`, `ckK`, `meK`, `gwK`
-/

import Rv64mc.Proof.WalkT.S5J
import Rv64mc.Proof.WalkT.S5R
import Rv64mc.Proof.WalkT.S5Halves
import Rv64mc.Proof.WalkT.S7Committed
import Rv64mc.Proof.Transcript.SampleT
import Rv64mc.Proof.Runtime.FromElemT
import Rv64mc.Proof.Runtime.CloneT
import Rv64mc.Proof.Multilinear.MultilinearEvalKT
import Rv64mc.Proof.Runtime.GrowOneT

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Layout.FormReprT (vecT_keep vecT_buf)
open Rv64mc.Proof.Runtime.CloneT (CloneSpecT ClonePostT)
open Rv64mc.Proof.Runtime.MemsetT (InWin)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState} {Ms : MachineState}
  {c0 q0 rq rn c q l l0 : Word}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `Sponge::sample`'s arguments at label 386: the transcript's sponge, `T5`. -/
@[irreducible] def SaP (env : Env) (ret top : Word) (regs : Reg → Word) (m Ms : MachineState)
    (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = tr top ∧ T5 env ret top regs m Ms c0 q0 rq rn M c q l l0

/-- After `Sponge::sample` at label 386: `T5`. -/
@[irreducible] def SaQ (env : Env) (ret top : Word) (regs : Reg → Word) (m Ms : MachineState)
    (c0 q0 rq rn c q l l0 : Word) (_r : Reg → Word) (_M : MachineState) (_r' : Reg → Word) (M' : MachineState) :
    Prop :=
  T5 env ret top regs m Ms c0 q0 rq rn M' c q l l0

/-- **`Sponge::sample`'s contract at label 386.** -/
theorem saK {p : Lprog (Op Reg) Reg} {j needS : Nat} (hsa : Transcript.SampleT.specT env p j needS)
    (hC : Ctx env top regs m) (hH : H5 env top regs m Ms c0 q0) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) :
    HoldsT env p j needS (SaP env ret top regs m Ms c0 q0 rq rn c q l l0)
      (SaQ env ret top regs m Ms c0 q0 rq rn c q l l0) Rv64mc.Spec.Transcript.Sample.Out (Stop := AbortStop) := by
  refine Isa.TContract.mono hsa (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold SaP at hcp
    obtain ⟨e2, e10, hT⟩ := hcp
    unfold Transcript.SampleT.PreT
    rw [e10, e2]
    have ho := hT.st.base.2.2.1.1
    refine ⟨hT.st.base.2.1.1, ?_⟩
    unfold Env.Owned at ho ⊢
    simp only [Layouts.Sponge.byteSize, Layouts.Transcript.byteSize] at ho ⊢
    omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold SaP at hcp
    obtain ⟨e2, e10, hT⟩ := hcp
    have e2' : top' = sp top := hpre.1.1.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold Transcript.SampleT.PostT at hP
    rw [e10] at hP
    unfold SaQ
    exact hT.sample hC hH hlim hf hc hst
      (fun a h => by unfold Rv64mc.Spec.Transcript.Sample.Out at h; rwa [e10] at h) hP

/-- `Digest::halves`' arguments at label 392: the slot `sp + 0x2c0`, the public input, `T5`. -/
@[irreducible] def HvP (env : Env) (ret top : Word) (regs : Reg → Word) (m Ms : MachineState)
    (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = top + 18446744073709551056#64 ∧ r .x11 = regs .x12 ∧
    T5 env ret top regs m Ms c0 q0 rq rn M c q l l0

/-- After `Digest::halves` at label 392: `T5`. -/
@[irreducible] def HvQ (env : Env) (ret top : Word) (regs : Reg → Word) (m Ms : MachineState)
    (c0 q0 rq rn c q l l0 : Word) (_r : Reg → Word) (_M : MachineState) (_r' : Reg → Word) (M' : MachineState) :
    Prop :=
  T5 env ret top regs m Ms c0 q0 rq rn M' c q l l0

/-- **`Digest::halves`' contract at label 392**, from `hvSafe`'s. -/
theorem hvK {p : Lprog (Op Reg) Reg} {j needH : Nat}
    (hhv : HoldsT env p j needH (HvSafePre env) (fun _ _ _ _ => True) Rv64mc.Spec.Hash.DigestHalves.Out)
    (hC : Ctx env top regs m) (hH : H5 env top regs m Ms c0 q0) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needH (HvP env ret top regs m Ms c0 q0 rq rn c q l l0)
      (HvQ env ret top regs m Ms c0 q0 rq rn c q l l0) Rv64mc.Spec.Hash.DigestHalves.Out (Stop := AbortStop) := by
  have htl := top.isLt
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  refine Isa.TContract.mono hhv (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, _⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h.elim)
  · unfold HvP at hcp
    obtain ⟨e2, e10, e11, -⟩ := hcp
    have hoI := hC.oI
    unfold HvSafePre
    unfold OffStack at hoI ⊢
    simp only [Layouts.E.byteSize, Layouts.Digest.byteSize] at hoI ⊢
    refine ⟨⟨.inr (by rw [e2, e10, hsp, es]; omega), by rw [e10, es]; omega⟩,
      .inr ⟨by rw [e10, es]; omega, by rw [e10, es]; omega⟩, by rw [e10, es]; omega, by rw [e11]; exact hC.wI, ?_⟩
    rw [e2, e11, hsp]
    omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold HvP at hcp
    obtain ⟨e2, e10, -, hT⟩ := hcp
    have e2' : top' = sp top := hpre.1.1.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    have hO : ∀ a, Rv64mc.Spec.Hash.DigestHalves.Out r M' a → top.toNat - 560 ≤ a.toNat ∧ a.toNat < top.toNat - 528 :=
      fun a h => by
        unfold Rv64mc.Spec.Hash.DigestHalves.Out InRange at h; rw [e10, es] at h
        simp only [Layouts.E.byteSize] at h; omega
    unfold HvQ
    exact (hT.callK hC hH hlim hf hc hst (fun a h => ⟨(Nat.sub_le_sub_left (by decide) _).trans (hO a h).1,
      by have := hO a h; omega⟩) (fun b hb h => by have := hO b h; unfold W5 at hb; omega)
      fun a h => by have := hO a h; omega).1

/-- `committed`'s arguments at label 402: the slot `sp + 0x2c0`, the placements none or in a window and aligned,
    `T5`. -/
@[irreducible] def CmP (env : Env) (ret top : Word) (regs : Reg → Word) (m Ms : MachineState)
    (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = top + 18446744073709551056#64 ∧
    ((r .x12).toNat = 0 ∨ (InWin env (r .x11) (24 * (r .x12).toNat) ∧ (r .x11).toNat % 8 = 0)) ∧
    T5 env ret top regs m Ms c0 q0 rq rn M c q l l0

/-- After `committed` at label 402: `T5`. -/
@[irreducible] def CmQ (env : Env) (ret top : Word) (regs : Reg → Word) (m Ms : MachineState)
    (c0 q0 rq rn c q l l0 : Word) (_r : Reg → Word) (_M : MachineState) (_r' : Reg → Word) (M' : MachineState) :
    Prop :=
  T5 env ret top regs m Ms c0 q0 rq rn M' c q l l0

/-- **`committed`'s contract at label 402**, from `cmSafe`'s. -/
theorem cmK {p : Lprog (Op Reg) Reg} {j needC : Nat}
    (hcm : HoldsT env p j needC (CmPre env) (fun _ _ _ _ => True) Rv64mc.Spec.Layout.Committed.Out)
    (hC : Ctx env top regs m) (hH : H5 env top regs m Ms c0 q0) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needC (CmP env ret top regs m Ms c0 q0 rq rn c q l l0)
      (CmQ env ret top regs m Ms c0 q0 rq rn c q l l0) Rv64mc.Spec.Layout.Committed.Out (Stop := AbortStop) := by
  have htl := top.isLt
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  refine Isa.TContract.mono hcm (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, _⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h.elim)
  · unfold CmP at hcp
    obtain ⟨-, e10, hs, -⟩ := hcp
    unfold CmPre
    rw [e10]
    exact ⟨hs, .inr ⟨by rw [es]; omega, by rw [es]; omega⟩, by rw [es]; omega⟩
  · have hcp := hpre.1.2.2.2.2.1
    unfold CmP at hcp
    obtain ⟨e2, e10, -, hT⟩ := hcp
    have e2' : top' = sp top := hpre.1.1.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    have hO : ∀ a, Rv64mc.Spec.Layout.Committed.Out r M' a → top.toNat - 560 ≤ a.toNat ∧ a.toNat < top.toNat - 536 :=
      fun a h => by
        unfold Rv64mc.Spec.Layout.Committed.Out InRange at h; rw [e10, es] at h
        simp only [Layouts.ResultPlacement.byteSize] at h; omega
    unfold CmQ
    exact (hT.callK hC hH hlim hf hc hst (fun a h => ⟨(Nat.sub_le_sub_left (by decide) _).trans (hO a h).1,
      by have := hO a h; omega⟩) (fun b hb h => by have := hO b h; unfold W5 at hb; omega)
      fun a h => by have := hO a h; omega).1

/-- **The placements' slice** (words at `sp + 0x268`, `0x270`) of the `Layout`: none, or in a window and aligned. -/
theorem cmLay5 {M : MachineState} (h : LayS env top regs M) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    (M.getMem (top + 18446744073709550976#64)).toNat = 0 ∨
      (InWin env (M.getMem (top + 18446744073709550968#64)) (24 * (M.getMem (top + 18446744073709550976#64)).toNat) ∧
        (M.getMem (top + 18446744073709550968#64)).toNat % 8 = 0) := by
  obtain ⟨⟨lm, -, -, -, -, ⟨-, ⟨-, -, hb, -⟩, hl⟩, -⟩, -⟩ := h
  simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero,
    BitVec.add_assoc, BitVec.reduceAdd] at hb
  rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq] at hl
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hl
  rcases Nat.eq_zero_or_pos (M.getMem (top + 18446744073709550976#64)).toNat with h0 | h0
  · exact .inl h0
  · rcases hb with hb | ⟨h1, h2, h3⟩
    · omega
    · unfold Env.Live at h2
      exact .inr ⟨.inl ⟨h1, by omega⟩, h3⟩

/-- `from_elem`'s arguments at label 419: the slot `sp + 0x3e0`, `T5`. -/
@[irreducible] def FeP (env : Env) (ret top : Word) (regs : Reg → Word) (m Ms : MachineState)
    (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = top + 18446744073709551344#64 ∧ T5 env ret top regs m Ms c0 q0 rq rn M c q l l0

/-- After `from_elem` at label 419: `T5`, the vector's buffer (length at `sp + 0x3f0`, pointer at `sp + 0x3e8`),
    unless empty above the claims' buffer, the first state's `NEXT` and the entry's, below `NEXT`. -/
@[irreducible] def FeQ (env : Env) (ret top : Word) (regs : Reg → Word) (m Ms : MachineState)
    (c0 q0 rq rn c q l l0 : Word) (_r : Reg → Word) (_M : MachineState) (_r' : Reg → Word) (M' : MachineState) :
    Prop :=
  T5 env ret top regs m Ms c0 q0 rq rn M' c q l l0 ∧
    BufT env M' (M'.getMem (top + 18446744073709551360#64)) (M'.getMem (top + 18446744073709551352#64)) 16 ∧
    ((M'.getMem (top + 18446744073709551360#64)).toNat = 0 ∨
      ((c.toNat = 0 ∨ q.toNat + 48 * c.toNat ≤ (M'.getMem (top + 18446744073709551352#64)).toNat) ∧
        (env.next Ms).toNat ≤ (M'.getMem (top + 18446744073709551352#64)).toNat ∧
        (env.next m).toNat ≤ (M'.getMem (top + 18446744073709551352#64)).toNat ∧
        (M'.getMem (top + 18446744073709551352#64)).toNat + 16 * (M'.getMem (top + 18446744073709551360#64)).toNat ≤
          (env.next M').toNat))

/-- **`from_elem`'s contract at label 419.** -/
theorem feK {p : Lprog (Op Reg) Reg} {j needF : Nat} (hfe : Runtime.FromElemT.FromElemSpecT env p j needF)
    (hC : Ctx env top regs m) (hH : H5 env top regs m Ms c0 q0) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needF (FeP env ret top regs m Ms c0 q0 rq rn c q l l0)
      (FeQ env ret top regs m Ms c0 q0 rq rn c q l l0) SretVecOut (Stop := AbortStop) := by
  have htl := top.isLt
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551344#64).toNat = top.toNat - 272 := by tn
  refine Isa.TContract.mono hfe (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold FeP at hcp
    obtain ⟨e2, e10, -⟩ := hcp
    refine ⟨⟨.inr (by rw [e2, e10, es, hsp]; omega), by rw [e10, es]; simp only [Layouts.Vec.byteSize]; omega⟩, ?_,
      by rw [e10, es]; omega⟩
    unfold InWin; rw [e10, es]; simp only [Layouts.Vec.byteSize]; right; omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold FeP at hcp
    obtain ⟨e2, e10, hT⟩ := hcp
    have e2' : top' = sp top := hpre.1.1.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    have hO : ∀ a, SretVecOut r M' a → top.toNat - 272 ≤ a.toNat ∧ a.toNat < top.toNat - 248 := fun a h => by
      unfold SretVecOut InRange at h; rw [e10, es] at h; simp only [Layouts.Vec.byteSize] at h; omega
    obtain ⟨hT', -, -⟩ := hT.callK hC hH hlim hf hc hst (fun a h => ⟨(Nat.sub_le_sub_left (by decide) _).trans
      (hO a h).1, by have := hO a h; omega⟩) (fun b hb h => by have := hO b h; unfold W5 at hb; omega)
      fun a h => by have := hO a h; omega
    obtain ⟨hV, hlen, hfr⟩ := hP
    have hb := (vecT_buf hV).1
    have hl' : m'.getMem (top + 18446744073709551360#64) = r .x12 := by
      rw [← hlen, Runtime.VecHdrT.vecLen_eq, e10]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hp' : vecPtr m' (r .x10) = m'.getMem (top + 18446744073709551352#64) := by
      rw [Runtime.VecHdrT.vecPtr_eq, e10]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hlen, hp'] at hb
    rw [hp'] at hfr
    unfold FeQ
    rw [hl']
    refine ⟨hT', hb, hfr.imp id fun ⟨f1, f2⟩ => ⟨?_, ?_, ?_, by rw [Nat.mul_comm]; exact f2⟩⟩
    · rcases hT.st.cl.1 with h0 | ⟨-, h2, -⟩
      · exact .inl h0
      · unfold Env.Live at h2; right; rw [Nat.mul_comm] at h2; omega
    · have := hT.st.rel.1; omega
    · have := hT.st.base.1.1.1; omega

/-- `clone`'s arguments at labels 429 and 474: into `sp + 0x458`, the source's buffer, `T5`. -/
@[irreducible] def CkP (env : Env) (ret top : Word) (regs : Reg → Word) (m Ms : MachineState)
    (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = top + 18446744073709551464#64 ∧ BufT env M (r .x12) (r .x11) 16 ∧
    T5 env ret top regs m Ms c0 q0 rq rn M c q l l0

/-- After `clone` at labels 429 and 474: `T5`, the clone a `Vec<E>`, the source's buffer. -/
@[irreducible] def CkQ (env : Env) (ret top : Word) (regs : Reg → Word) (m Ms : MachineState)
    (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (_M : MachineState) (_r' : Reg → Word) (M' : MachineState) :
    Prop :=
  T5 env ret top regs m Ms c0 q0 rq rn M' c q l l0 ∧ VecT env M' (top + 18446744073709551464#64) 16 ∧
    BufT env M' (r .x12) (r .x11) 16

/-- **`clone`'s contract at labels 429 and 474.** -/
theorem ckK {p : Lprog (Op Reg) Reg} {j needC : Nat} (hcl : CloneSpecT env 16 p j needC)
    (hC : Ctx env top regs m) (hH : H5 env top regs m Ms c0 q0) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needC (CkP env ret top regs m Ms c0 q0 rq rn c q l l0)
      (CkQ env ret top regs m Ms c0 q0 rq rn c q l l0) SretVecOut (Stop := AbortStop) := by
  have htl := top.isLt
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
  refine Isa.TContract.mono hcl (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold CkP at hcp
    obtain ⟨e2, e10, hb, -⟩ := hcp
    refine ⟨⟨.inr (by rw [e2, e10, es, hsp]; omega), by rw [e10, es]; simp only [Layouts.Vec.byteSize]; omega⟩, ?_,
      by rw [e10, es]; omega, hb⟩
    unfold InWin; rw [e10, es]; simp only [Layouts.Vec.byteSize]; right; omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold CkP at hcp
    obtain ⟨e2, e10, hb, hT⟩ := hcp
    have e2' : top' = sp top := hpre.1.1.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    have hO : ∀ a, SretVecOut r M' a → top.toNat - 152 ≤ a.toNat ∧ a.toNat < top.toNat - 128 := fun a h => by
      unfold SretVecOut InRange at h; rw [e10, es] at h; simp only [Layouts.Vec.byteSize] at h; omega
    obtain ⟨hT', -, -⟩ := hT.callK hC hH hlim hf hc hst (fun a h => ⟨(Nat.sub_le_sub_left (by decide) _).trans
      (hO a h).1, by have := hO a h; omega⟩) (fun b hb h => by have := hO b h; unfold W5 at hb; omega)
      fun a h => by have := hO a h; omega
    unfold CkQ
    exact ⟨hT', by rw [← e10]; exact hP.1, hb.mono hf.1⟩

/-- `multilinear_eval::<K>`'s arguments at labels 436 and 483: the slot `sp + 0x2c0`, `T5`, the clone at
    `sp + 0x458`, the point's buffer (length in `s11`, pointer in `s6`). -/
@[irreducible] def MeP (env : Env) (ret top : Word) (regs : Reg → Word) (m Ms : MachineState)
    (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = top + 18446744073709551056#64 ∧ T5 env ret top regs m Ms c0 q0 rq rn M c q l l0 ∧
    VecT env M (top + 18446744073709551464#64) 16 ∧ BufT env M (r .x27) (r .x22) 16

/-- After `multilinear_eval::<K>` at labels 436 and 483: `T5`, the clone, the point's buffer. -/
@[irreducible] def MeQ (env : Env) (ret top : Word) (regs : Reg → Word) (m Ms : MachineState)
    (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (_M : MachineState) (_r' : Reg → Word) (M' : MachineState) :
    Prop :=
  T5 env ret top regs m Ms c0 q0 rq rn M' c q l l0 ∧ VecT env M' (top + 18446744073709551464#64) 16 ∧
    BufT env M' (r .x27) (r .x22) 16

/-- **`multilinear_eval::<K>`'s contract at labels 436 and 483.** -/
theorem meK {p : Lprog (Op Reg) Reg} {j needE : Nat} (hme : Multilinear.MultilinearEvalKT.specT env p j needE)
    (hC : Ctx env top regs m) (hH : H5 env top regs m Ms c0 q0) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needE (MeP env ret top regs m Ms c0 q0 rq rn c q l l0)
      (MeQ env ret top regs m Ms c0 q0 rq rn c q l l0) (Rv64mc.Spec.Whir.SretOut 24) (Stop := AbortStop) := by
  have htl := top.isLt
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have ev : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
  refine Isa.TContract.mono hme (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, _⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold MeP at hcp
    obtain ⟨e2, e10, -⟩ := hcp
    refine ⟨?_, by rw [e10, es]; omega, .inr (by rw [e2, e10, es, hsp]; omega), by rw [e10, es]; omega⟩
    unfold InWin; rw [e10, es]; right; omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold MeP at hcp
    obtain ⟨e2, e10, hT, hV, hb⟩ := hcp
    have e2' : top' = sp top := hpre.1.1.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    have hO : ∀ a, Rv64mc.Spec.Whir.SretOut 24 r M' a → top.toNat - 560 ≤ a.toNat ∧ a.toNat < top.toNat - 536 :=
      fun a h => by unfold Rv64mc.Spec.Whir.SretOut InRange at h; rw [e10, es] at h; omega
    obtain ⟨hT', rd, -⟩ := hT.callK hC hH hlim hf hc hst (fun a h => ⟨(Nat.sub_le_sub_left (by decide) _).trans
      (hO a h).1, by have := hO a h; omega⟩) (fun b hb h => by have := hO b h; unfold W5 at hb; omega)
      fun a h => by have := hO a h; omega
    unfold MeQ
    exact ⟨hT', vecT_keep hV hf.1 fun b b1 b2 => rd b (by omega) fun h => by have := hO b h; omega, hb.mono hf.1⟩

/-- `grow_one`'s arguments at labels 454 and 505: the claims' header `sp + 0x3c8`, `T5`, the point's buffer. -/
@[irreducible] def GwP (env : Env) (ret top : Word) (regs : Reg → Word) (m Ms : MachineState)
    (c0 q0 rq rn c q l l0 : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = top + 18446744073709551320#64 ∧ T5 env ret top regs m Ms c0 q0 rq rn M c q l l0 ∧
    BufT env M (r .x27) (r .x22) 16

/-- After `grow_one` at labels 454 and 505: `T5` with a grown claims' buffer, room for one more claim, the point's
    buffer, every other word of the frame kept. -/
@[irreducible] def GwQ (env : Env) (ret top : Word) (regs : Reg → Word) (m Ms : MachineState)
    (c0 q0 rq rn _c _q l l0 : Word) (r : Reg → Word) (M : MachineState) (_r' : Reg → Word) (M' : MachineState) :
    Prop :=
  (∃ c' q', T5 env ret top regs m Ms c0 q0 rq rn M' c' q' l l0 ∧ l.toNat < c'.toNat) ∧
    BufT env M' (r .x27) (r .x22) 16 ∧
    ∀ a : Word, top.toNat - 1264 ≤ a.toNat → a.toNat ≠ top.toNat - 296 → a.toNat ≠ top.toNat - 288 →
      M'.getMem a = M.getMem a

/-- **`grow_one`'s contract at labels 454 and 505**, through `St5.grow`. -/
theorem gwK {p : Lprog (Op Reg) Reg} {j needG : Nat}
    (hgo : Runtime.GrowOneT.GrowOneSpecT env 8 48 p j needG)
    (hC : Ctx env top regs m) (hH : H5 env top regs m Ms c0 q0) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needG (GwP env ret top regs m Ms c0 q0 rq rn c q l l0)
      (GwQ env ret top regs m Ms c0 q0 rq rn c q l l0) GrowOut (Stop := AbortStop) := by
  have htl := top.isLt
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have e320 : (top + 18446744073709551320#64).toNat = top.toNat - 296 := by tn
  have rc : rvCapAt (top + 18446744073709551320#64) = top + 18446744073709551320#64 := by
    rw [Runtime.GrowOne.rvCapAt_eq]
  have rp : rvPtrAt (top + 18446744073709551320#64) = top + 18446744073709551328#64 := by
    simp only [Runtime.GrowOne.rvPtrAt_eq, BitVec.add_assoc, BitVec.reduceAdd]
  refine Isa.TContract.mono hgo (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold GwP at hcp
    obtain ⟨e2, e10, hT, -⟩ := hcp
    obtain ⟨cb, -, c63, -⟩ := hT.st.cl
    unfold Runtime.GrowAmortizedT.GrowPreT GrowPre RawVecT
    rw [e10, rc, rp, hT.wc, hT.wq]
    refine ⟨⟨⟨.inr (by rw [e2, e320, hsp]; omega), by rw [e320]; simp only [Layouts.RawVecInner.byteSize]; omega⟩,
      by decide, by decide, by decide, ?_, by omega⟩, ?_, by rw [e320]; omega, cb, by omega⟩
    · rcases cb with h0 | ⟨-, h2, -⟩
      · exact .inl h0
      · exact .inr h2
    · unfold InWin; rw [e320]; simp only [Layouts.RawVecInner.byteSize]; right; omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold GwP at hcp
    obtain ⟨e2, e10, hT, hb⟩ := hcp
    have e2' : top' = sp top := hpre.1.1.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    obtain ⟨⟨hg1, hg2, hg3⟩, ⟨-, -, hb', h63⟩⟩ := hP
    simp only [e10, rc, rp] at hg1 hg2 hg3 hb' h63
    rw [hT.wc, hT.wq] at hg3
    rw [hT.wc] at hg1
    have e328 : (top + 18446744073709551320#64 + 8#64).toNat = top.toNat - 288 := by
      rw [BitVec.toNat_add, e320, BitVec.toNat_ofNat]; omega
    have ho : ∀ a, GrowOut r M' a → a.toNat = top.toNat - 296 ∨ a.toNat = top.toNat - 288 := fun a ha => by
      rcases growOut_at (b := top + 18446744073709551320#64) ha e10 with e | e <;> rw [e]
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
    unfold GwQ
    exact ⟨⟨_, _, ⟨hS', w28, w30, w70, rfl, rfl, wl⟩, by omega⟩, hb.mono hf.1,
      fun a h1 h2 h3 => rd a h1 fun h => by rcases ho a h with e | e <;> omega⟩

end Rv64mc.Proof.WalkT
