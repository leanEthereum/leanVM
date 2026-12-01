/-
  Rv64mc.Proof.Transcript.NextScalarsP.Defs

  What the parts of `next_scalars`' partial proof share: the entry's facts (`Ctx`), what every part keeps of the
  registers (`BaseR`) and of the memory (`BaseM`: the frame writing at most the slot, the sponge and the stream
  offset, the static data, the saved registers' slots), the transcript at a state `Like` the entry's (`TrM`), and the
  exit (`fin_ok`, instruction 73): the residual's word decides `Ok` of the vector (capacity, pointer, length in `a0`,
  `a1`, `s3`) or `Err`, each against the Model's run.

  ## Main definitions

  * `Ctx`, `BaseR`, `BaseM`, `TrM`, `VecOk`, `FinInv`

  ## Main results

  * `ctx_of`, `TrM.at`, `fin_ok`
-/

import Rv64mc.Proof.Transcript.NextScalarsP.Model
import Rv64mc.Proof.Whir.ReadOodP.Defs
import Rv64mc.Gen.Tmpl.Verifier.Transcript.Transcript.NextScalars
import Rv64mc.Tactic.Sym

namespace Rv64mc.Proof.Transcript.NextScalarsP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Transcript.NextScalars
open Rv64mc.Proof.Transcript
open Rv64mc.Gen.Verifier.Transcript.Transcript.NextScalars (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- What `next_scalars` writes besides its stack and its allocations. -/
abbrev NOut : (Reg → Word) → MachineState → Word → Prop := NextScalar.Out Layouts.ResultVecE.byteSize

/-- The entry's facts the parts carry whole: the transcript `t0`, it and the slot in a caller's frame, its proof
    safe, the slot apart from both. -/
structure Ctx (env : Env) (top : Word) (t0 : Model.TState) (regs : Reg → Word) (m : MachineState) : Prop where
  tT : TranscriptAt env m (regs .x11) t0
  fT : InFrame top (regs .x11) Layouts.Transcript.byteSize
  fS : InFrame top (regs .x10) Layouts.ResultVecE.byteSize
  pS : ProofSafe env m top (regs .x11)
  aST : Apart (regs .x10) Layouts.ResultVecE.byteSize (regs .x11) Layouts.Transcript.byteSize
  aSP : Apart (regs .x10) Layouts.ResultVecE.byteSize (proofAddr m (regs .x11)) Layouts.Proof.byteSize

theorem ctx_of {t0 : Model.TState} {regs : Reg → Word} {m : MachineState} {top : Word} (hx2 : regs .x2 = top)
    (h : Pre env t0 regs m) : Ctx env top t0 regs m := by
  obtain ⟨hT, hfT, hfS, hq, hST, hSP⟩ := h
  rw [hx2] at hfT hfS hq
  exact ⟨hT, hfT, hfS, hq, hST, hSP⟩

/-- What every part keeps of the registers: the stack pointer, the slot's address, the registers no part writes. -/
def BaseR (top : Word) (regs : Reg → Word) (R : Reg → Word) : Prop :=
  R .x2 = top + 18446744073709551424#64 ∧ R .x8 = regs .x10 ∧
    R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧
    R .x27 = regs .x27

/-- What every part keeps of the memory: the frame, the static data, the saved registers' slots. -/
def BaseM (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (M : MachineState) : Prop :=
  env.Frame top (NOut regs m) m M ∧ env.Static M ∧
    M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    M.getMem (top + 18446744073709551576#64) = regs .x19 ∧ M.getMem (top + 18446744073709551568#64) = regs .x20 ∧
    M.getMem (top + 18446744073709551560#64) = regs .x21

/-- **The transcript at `T` in `M` at the state `t`**, `Like` the entry's `t0`: its sponge and its stream offset. -/
def TrM (t0 : Model.TState) (T : Word) (t : Model.TState) (M : MachineState) : Prop :=
  Like t0 t ∧ SpongeAt M (T + BitVec.ofNat 64 Layouts.Transcript.sponge) t.sponge ∧
    M.getMem (T + BitVec.ofNat 64 Layouts.Transcript.stream_offset) = BitVec.ofNat 64 t.streamOffset ∧
    t.streamOffset ≤ t.proof.stream.length

theorem TrM.of_at {t0 t : Model.TState} {T : Word} {M : MachineState} (hl : Like t0 t)
    (h : TranscriptAt env M T t) : TrM t0 T t M :=
  ⟨hl, h.sponge, h.streamOffset, h.stream_le⟩

/-- **`TrM` is the transcript**, through the frame from the entry. -/
theorem TrM.at {ret top : Word} {regs : Reg → Word} {m M : MachineState} {t0 t : Model.TState}
    (hC : Ctx env top t0 regs m) (hB : BaseM env ret top regs m M) (h : TrM t0 (regs .x11) t M)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat) :
    TranscriptAt env M (regs .x11) t :=
  tr_frame hC.tT h.1 hB.1 h.2.1 h.2.2.1 h.2.2.2 hC.fT hC.fS.1 hC.pS hC.aST hC.aSP hnx hlim

/-- The vector's facts at the exit: `xs` at `ptr`, within the capacity, fresh unless empty. -/
def VecOk (env : Env) (m : MachineState) (cap : Nat) (ptr : Word) (xs : List E) (M : MachineState) : Prop :=
  xs.length ≤ cap ∧ cap < 2 ^ 63 ∧ (cap = 0 ∨ env.Fresh m M ptr (Layouts.E.byteSize * cap)) ∧
    EListAt M ptr (xs.map Model.limbs)

/-- The exit (instruction 73): `BaseR`, the vector's capacity, pointer and length in `a0`, `a1`, `s3`, `BaseM`;
    with the residual (`sp + 8`) still `Ok`'s niche, the transcript at `t` and the Model's run `xs` and `t`, the
    vector `VecOk`; otherwise the Model's run fails. -/
def FinInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t0 t : Model.TState) (cap : Nat)
    (ptr : Word) (xs : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  BaseR top regs R ∧ R .x10 = BitVec.ofNat 64 cap ∧ R .x11 = ptr ∧ R .x19 = BitVec.ofNat 64 xs.length ∧
    BaseM env ret top regs m M ∧
    (M.getMem (top + 18446744073709551432#64) = 18446744073709551615#64 →
      TrM t0 (regs .x11) t M ∧ (Model.TM.nextScalars (regs .x12).toNat).run t0 = some (xs, t) ∧
        VecOk env m cap ptr xs M) ∧
    (M.getMem (top + 18446744073709551432#64) ≠ 18446744073709551615#64 →
      (Model.TM.nextScalars (regs .x12).toNat).run t0 = none)

set_option rv_sym.heap true in
/-- **The exit**: `Ok` of the vector or `Err` into the slot, the return. -/
theorem fin_ok (hp : p[i]? = some (tmpl L)) {need : Nat} {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t0 : Model.TState}
    (hk : ∀ r' m', Holds.post env (Post env t0) (NOut) ret top regs m r' m' →
      rvIsa.SafeN p sp1Ctx G n Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 192 ≤ need) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hC : Ctx env top t0 regs m) :
    ∀ t cap ptr xs R M, FinInv env ret top regs m t0 t cap ptr xs R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 146, ret, top⟩ :: rest, R, M⟩ := by
  intro t cap ptr xs R M hinv
  obtain ⟨-, -, -, -, hB, hok, herr⟩ := id hinv
  have hF := hB.1
  rv_intro hinv
  rv_sym hp with [(by omega : env.stackLimit.toNat + 192 ≤ top.toNat)]
  all_goals
    have hlay := env.layout
    have hlim : env.stackLimit.toNat ≤ top.toNat := by omega
    obtain ⟨hSt, hSl⟩ := hC.fS
    obtain ⟨hTt, hTl⟩ := hC.fT
    have hST := hC.aST
    have hSP := hC.aSP
    unfold Apart at hST hSP
    simp only [Layouts.Transcript.byteSize, Layouts.ResultVecE.byteSize, Layouts.Proof.byteSize] at hSl hTl hST hSP
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hF.2.1
    have o0 : NOut regs m (regs .x10) := Or.inl ⟨Nat.le_refl _, by simp only [Layouts.ResultVecE.byteSize]; omega⟩
    have o8 : NOut regs m (regs .x10 + 8#64) := Or.inl (by
      simp only [InRange, Layouts.ResultVecE.byteSize]; rw [e8]; omega)
    have o16 : NOut regs m (regs .x10 + 16#64) := Or.inl (by
      simp only [InRange, Layouts.ResultVecE.byteSize]; rw [e16]; omega)
    have n0 : regs .x10 ≠ env.nextAddr := Tactic.ne_of_toNat (by omega)
    have n8 : regs .x10 + 8#64 ≠ env.nextAddr := Tactic.ne_of_toNat (by omega)
    have n16 : regs .x10 + 16#64 ≠ env.nextAddr := Tactic.ne_of_toNat (by omega)
    have hne8 : regs .x10 ≠ regs .x10 + 8#64 := Tactic.ne_of_toNat (by omega)
    have hne16 : regs .x10 ≠ regs .x10 + 16#64 := Tactic.ne_of_toNat (by omega)
    have hne816 : regs .x10 + 8#64 ≠ regs .x10 + 16#64 := Tactic.ne_of_toNat (by omega)
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF o0 n0) o8 n8) o16 n16
  · obtain ⟨hTr, hrun, hlc, hcap, hfr, hel⟩ := hok hc
    rw [hrun]
    have hkS : ∀ b : Word, b.toNat < top.toNat → (((M.setMem (regs .x10) (BitVec.ofNat 64 cap)).setMem
        (regs .x10 + 8#64) ptr).setMem (regs .x10 + 16#64) (BitVec.ofNat 64 xs.length)).getMem b = M.getMem b :=
      fun b hb => by
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    refine ⟨⟨ptr, cap, ⟨?_, ?_, ?_, by simpa using hlc, hcap, hel.keep fun b hb => hkS b ?_⟩, ?_⟩, ?_⟩
    · simp only [vecPtr, Layouts.Vec.ptr]
      rw [MachineState.getMem_setMem_ne hne816, MachineState.getMem_setMem_eq]
    · simp only [vecCap, Layouts.Vec.cap, BitVec.add_zero]
      rw [MachineState.getMem_setMem_ne hne16, MachineState.getMem_setMem_ne hne8, MachineState.getMem_setMem_eq]
    · simp only [vecLen, Layouts.Vec.len, List.length_map]
      rw [MachineState.getMem_setMem_eq]
    · unfold InRange at hb
      simp only [List.length_map, Layouts.E.byteSize] at hb
      rcases hfr with hfr | hfr
      · omega
      · unfold Env.Fresh at hfr; simp only [Layouts.E.byteSize] at hfr; omega
    · rcases hfr with hfr | hfr
      · exact Or.inl hfr
      · refine Or.inr ⟨hfr.1, ?_⟩
        rw [Tactic.next_setMem n16, Tactic.next_setMem n8, Tactic.next_setMem n0]
        exact hfr.2
    · have hTM := hTr.at hC hB hnx hlim
      have h328 : (regs .x11 + 328#64).toNat = (regs .x11).toNat + 328 := toNat_add_ofNat (by omega)
      have hq328 : M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) :=
        hF.getMem_above hlim (by omega) fun h => by
          simp only [NOut, NextScalar.Out, InRange, Layouts.ResultVecE.byteSize, Layouts.Sponge.byteSize,
            Layouts.Transcript.stream_offset] at h
          rcases h with h | h | h
          · omega
          · omega
          · have := congrArg BitVec.toNat h
            rw [h328, toNat_add_ofNat (by omega)] at this; omega
      have hnT : ∀ b : Word, b.toNat < (regs .x10).toNat + 24 → (regs .x10).toNat ≤ b.toNat →
          ¬ InRange (regs .x11) Layouts.Transcript.byteSize b := fun b h1 h2 h => by
        unfold InRange at h; simp only [Layouts.Transcript.byteSize] at h; omega
      have hnP : ∀ b : Word, b.toNat < (regs .x10).toNat + 24 → (regs .x10).toNat ≤ b.toNat →
          ¬ InRange (M.getMem (regs .x11 + BitVec.ofNat 64 Layouts.Transcript.proof)) Layouts.Proof.byteSize b :=
        fun b h1 h2 h => by
          simp only [Layouts.Transcript.proof] at h
          rw [hq328] at h; unfold InRange at h; unfold proofAddr at hSP
          simp only [Layouts.Proof.byteSize] at h; simp only [Layouts.Transcript.proof] at hSP; omega
      refine hTM.keep (by simpa using hTl) ?_ ?_ (heapKept_store (heapKept_store (heapKept_store heapKept_refl
        hlim hSt hnM) hlim (by omega) hnM) hlim (by omega) hnM)
      · exact keeps_store (keeps_store (keeps_store keeps_refl (hnT _ (by omega) (by omega)))
          (hnT _ (by omega) (by omega))) (hnT _ (by omega) (by omega))
      · exact keeps_store (keeps_store (keeps_store keeps_refl (hnP _ (by omega) (by omega)))
          (hnP _ (by omega) (by omega))) (hnP _ (by omega) (by omega))
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF o0 n0) o8 n8) o16 n16
  · rw [herr hc]

end Rv64mc.Proof.Transcript.NextScalarsP
