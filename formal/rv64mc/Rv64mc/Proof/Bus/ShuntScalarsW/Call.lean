/-
  Rv64mc.Proof.Bus.ShuntScalarsW.Call

  What the shunt's functional proof (`ShuntScalarsW`) takes of `next_scalars` at its one call, and what its run
  carries to the return.

  * `NsQ`: `next_scalars`' functional postcondition with the error's payload (`NextScalarsPE.PostE`) at the call's
    slot `top - 112`, transcript `T` and count `c`, sealed.
  * `sealedF`: `next_scalars`' total and partial contracts combined (`HoldsT.of_holds_out`) at the call, with its
    arguments sealed (`CallPreF`).
  * `Fun`: the functional half of `PostF` (sealed), `PostKF`: `ShuntScalarsT.PostK` with it.

  ## Main definitions

  * `NsQ`, `CallPreF`, `Fun`, `PostKF`, `CtxF`

  ## Main results

  * `sealedF`, `fun_intro`, `fun_elim`, `fresh_cap`
-/

import Rv64mc.Proof.Bus.ShuntScalarsW.Defs
import Rv64mc.Proof.Transcript.NextScalarsPE
import Rv64mc.Proof.Transcript.Common

namespace Rv64mc.Proof.Bus.ShuntScalarsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.ShuntScalarsT (PreT PostT OutT PostK)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT

/-- `next_scalars`' functional postcondition at the call: the slot `top - 112`, the transcript `T`, the count `c`,
    the memory `M1` at the call. -/
@[irreducible] def NsQ (env : Env) (t : Model.TState) (top T c : Word) (M1 M : MachineState) : Prop :=
  match (Model.TM.nextScalars c.toNat).run t with
  | some (xs, t') => Spec.Multilinear.FreshVecE env M1 M (top + 18446744073709551504#64) xs ∧ TranscriptAt env M T t'
  | none => M.getMem (top + 18446744073709551504#64) = 18446744073709551615#64 ∧
      M.getMem (top + 18446744073709551512#64) ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag

theorem nsQ_some {env : Env} {t t' : Model.TState} {top T c : Word} {M1 M : MachineState} {xs : List E}
    (h : NsQ env t top T c M1 M) (hr : (Model.TM.nextScalars c.toNat).run t = some (xs, t')) :
    Spec.Multilinear.FreshVecE env M1 M (top + 18446744073709551504#64) xs ∧ TranscriptAt env M T t' := by
  unfold NsQ at h; rw [hr] at h; exact h

theorem nsQ_none {env : Env} {t : Model.TState} {top T c : Word} {M1 M : MachineState}
    (h : NsQ env t top T c M1 M) (hr : (Model.TM.nextScalars c.toNat).run t = none) :
    M.getMem (top + 18446744073709551504#64) = 18446744073709551615#64 ∧
      M.getMem (top + 18446744073709551512#64) ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag := by
  unfold NsQ at h; rw [hr] at h; exact h

/-- `next_scalars`' arguments at the one call: the stack pointer and the slot `top - 112`, the transcript `T`, the
    count `c`, the memory `M1`. -/
@[irreducible] def CallPreF (top T c : Word) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709551504#64 ∧ r .x10 = top + 18446744073709551504#64 ∧ r .x11 = T ∧ r .x12 = c ∧
    M' = M1

/-- **`next_scalars`' functional contract at the one call**: `ShuntScalarsT.sealed`'s facts, the transcript at `t`
    in a caller's frame, its proof safe. -/
theorem sealedF {env : Env} {p : Lprog (Op Reg) Reg} {j needS : Nat} {top T c : Word} {M1 : MachineState}
    {t : Model.TState} (hns : Transcript.NextScalarsT.specT env p j needS)
    (hnsE : Transcript.NextScalarsPE.specE env p j needS) (hT1 : TranscriptAtT env M1 T) (hOt : OwnedT env M1 top T)
    (hO1 : OwnedT env M1 (top + 18446744073709551504#64) T) (hnx1 : (env.next M1).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 112 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hTF : TranscriptAt env M1 T t) (hfr : InFrame top T Layouts.Transcript.byteSize)
    (hq : ProofSafe env M1 top T) :
    HoldsT env p j needS (CallPreF top T c M1)
      (fun r M r' M' => Transcript.NextScalarsT.PostT env r M r' M' ∧ NsQ env t top T c M1 M')
      (NextScalar.Out Layouts.ResultVecE.byteSize) (Stop := AbortStop) := by
  have hlay := env.layout
  have hsp : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine Isa.TContract.mono (hns.of_holds_out (hnsE t))
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' M'' ⟨⟨_, _, _, _, hcp, _⟩, _⟩ ⟨⟨ha, hf, hs', hPT, hPE⟩, hcode⟩ =>
      ⟨⟨ha, hf, hs', hPT, ?_⟩, hcode⟩) (fun _ _ _ _ _ _ _ h => h)
  · unfold CallPreF at hcp
    obtain ⟨e2, e10, e11, -, eM⟩ := hcp
    subst eM
    have hOt' := hOt
    obtain ⟨⟨ho1, ho2⟩, ⟨ho3, ho4⟩⟩ := hOt'
    simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at ho1 ho2 ho3 ho4
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [e11]; exact hT1
    · rw [e11, e2]; exact hO1
    · rw [e10]; exact Or.inr ⟨by omega, by simp only [Layouts.ResultE.byteSize]; omega⟩
    · rw [e10, hsp]; omega
    · rw [e10, e11]; unfold Apart; simp only [Layouts.ResultE.byteSize, Layouts.Transcript.byteSize]
      rcases ho1 with h | h <;> omega
    · rw [e10, e11]; unfold Apart; simp only [Layouts.ResultE.byteSize, Layouts.Proof.byteSize]
      rcases ho3 with h | h <;> omega
    · rw [e10, e2]; exact ⟨Or.inr (Nat.le_refl _), by simp only [Layouts.ResultE.byteSize]; omega⟩
    · have hfr' := hfr
      obtain ⟨hf1, hf2⟩ := hfr'
      simp only [Layouts.Transcript.byteSize] at hf2
      have hq' : proofAddr M' T = M'.getMem (T + 328#64) := rfl
      refine ⟨by rw [e11]; exact hTF, ⟨by rw [e2, e11, hsp]; omega, by rw [e11]; omega⟩,
        ⟨by rw [e2, e10], by rw [e10, hsp]; simp only [Layouts.ResultVecE.byteSize]; omega⟩, ?_, ?_, ?_⟩
      · rw [e2, e11]; unfold ProofSafe at hq ⊢; rcases hq with h | h
        · exact .inl h
        · exact .inr (by rw [hsp]; omega)
      · rw [e10, e11]; unfold Apart; simp only [Layouts.ResultVecE.byteSize, Layouts.Transcript.byteSize]
        rcases ho1 with h | h <;> omega
      · rw [e10, e11, hq']; unfold Apart; simp only [Layouts.ResultVecE.byteSize, Layouts.Proof.byteSize]
        rcases ho3 with h | h <;> omega
  · unfold CallPreF at hcp
    obtain ⟨-, e10, e11, e12, eM⟩ := hcp
    subst eM
    obtain ⟨hP, hE⟩ := hPE
    unfold Spec.Transcript.NextScalars.Post at hP
    rw [e10, e11, e12] at hP
    rw [e10, e12] at hE
    have e8 : top + 18446744073709551504#64 + 8#64 = top + 18446744073709551512#64 := by
      rw [BitVec.add_assoc]; rfl
    unfold NsQ
    rcases hr : (Model.TM.nextScalars c.toNat).run t with _ | ⟨xs, t'⟩ <;> rw [hr] at hP
    · rw [hr] at hE
      rw [e8] at hE
      exact ⟨by simpa using hP, hE⟩
    · exact hP

/-- The functional half of `PostF`, sealed. -/
@[irreducible] def Fun (env : Env) (t : Model.TState) (regs : Reg → Word) (m m' : MachineState) : Prop :=
  (m.getMem (regs .x11 + 16#64) < m.getMem (regs .x11 + 24#64) → Step env t regs m m') ∧
    (¬ m.getMem (regs .x11 + 16#64) < m.getMem (regs .x11 + 24#64) →
      TranscriptAt env m' (m.getMem (regs .x11)) t ∧
        m'.getMem (m.getMem (regs .x11 + 32#64)) = m.getMem (m.getMem (regs .x11 + 32#64)))

theorem fun_intro {env : Env} {t : Model.TState} {regs : Reg → Word} {m m' : MachineState}
    (h1 : m.getMem (regs .x11 + 16#64) < m.getMem (regs .x11 + 24#64) → Step env t regs m m')
    (h2 : ¬ m.getMem (regs .x11 + 16#64) < m.getMem (regs .x11 + 24#64) →
      TranscriptAt env m' (m.getMem (regs .x11)) t ∧
        m'.getMem (m.getMem (regs .x11 + 32#64)) = m.getMem (m.getMem (regs .x11 + 32#64))) :
    Fun env t regs m m' := by
  unfold Fun; exact ⟨h1, h2⟩

theorem fun_elim {env : Env} {t : Model.TState} {regs : Reg → Word} {m m' : MachineState}
    (h : Fun env t regs m m') :
    (m.getMem (regs .x11 + 16#64) < m.getMem (regs .x11 + 24#64) → Step env t regs m m') ∧
    (¬ m.getMem (regs .x11 + 16#64) < m.getMem (regs .x11 + 24#64) →
      TranscriptAt env m' (m.getMem (regs .x11)) t ∧
        m'.getMem (m.getMem (regs .x11 + 32#64)) = m.getMem (m.getMem (regs .x11 + 32#64))) := by
  unfold Fun at h; exact h

/-- What the run gives: `ShuntScalarsT.PostK` and `Fun`. -/
def PostKF (env : Env) (t : Model.TState) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostK env regs m r' m' ∧ Fun env t regs m m'

/-- `PreF`'s functional facts at the stack top `top`, held whole. -/
structure CtxF (env : Env) (t : Model.TState) (top : Word) (regs : Reg → Word) (m : MachineState) : Prop where
  tF : TranscriptAt env m (m.getMem (regs .x11)) t
  fT : InFrame top (m.getMem (regs .x11)) Layouts.Transcript.byteSize
  pS : ProofSafe env m top (m.getMem (regs .x11))
  aSR : Apart (regs .x10) 24 (m.getMem (regs .x11 + 32#64)) 16
  tA : top.toNat ≤ (regs .x11).toNat
  tS : top.toNat ≤ (regs .x10).toNat
  tR : top.toNat ≤ (m.getMem (regs .x11 + 32#64)).toNat
  tC : top.toNat ≤ (m.getMem (regs .x11 + 8#64)).toNat

/-- A fresh vector's capacity word is not `Err`'s niche. -/
theorem fresh_cap {env : Env} {m M : MachineState} {a : Word} {xs : List E}
    (h : Spec.Multilinear.FreshVecE env m M a xs) : M.getMem a ≠ 18446744073709551615#64 := by
  obtain ⟨ptr, cap, hv, -⟩ := h
  have := hv.cap_eq
  simp only [vecCap, Layouts.Vec.cap, BitVec.add_zero] at this
  rw [this]
  intro he
  have := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat] at this
  have := hv.cap_lt
  omega

end Rv64mc.Proof.Bus.ShuntScalarsW
