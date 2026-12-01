/-
  Rv64mc.Proof.Transcript.DuplexB

  `Sponge::duplex` never aborts (`specB`): `DuplexT`'s total contract with no stopping set, under the same
  precondition (`DuplexT.PreT`: the sponge `SpongeT`, so at most four scalars wait and `slice_index_fail` is not
  reached), returning the sponge `SpongeT` with no scalar waiting (`n_pending`, at `320`, cleared) and its ground tag
  (at `0`) kept, what `Sponge::absorb`'s bounds check and its callers' ground state read. The proof is `DuplexT`'s,
  the slice check's failing path closed by the count `SpongeT` bounds. It does not allocate.

  ## Main definitions

  * `PostB`, `specB`

  ## Main results

  * `tail_ok`, `mid_ok`, `total`, `preT_lower`
-/

import Rv64mc.Proof.Transcript.DuplexT
import Rv64mc.Proof.Transcript.TranscriptOkB

namespace Rv64mc.Proof.Transcript.DuplexB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT
open Rv64mc.Proof.Transcript.DuplexT (PreT TailInv getMem_owned)
open Rv64mc.Gen.Verifier.Transcript.Sponge.Duplex (Link tmpl)

/-- The postcondition with no abort: the sponge `SpongeT`, no scalar waiting, the ground tag kept. -/
def PostB (env : Env) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  SpongeT env m' (regs .x10) ∧ m'.getMem (regs .x10 + 320#64) = 0#64 ∧ m'.getMem (regs .x10) = m.getMem (regs .x10)

/-- **`Sponge::duplex` with no abort**: `DuplexT.PreT` to `PostB`, writing at most the sponge. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostB env) Rv64mc.Spec.Transcript.Duplex.Out

set_option rv_sym.heap true in
/-- From the permutation's call: `keccak_f`, the copy back, `n_pending` cleared, the return. -/
theorem tail_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needK : Nat} (hnC : 224 + needC ≤ need) (hnK : 224 + needK ≤ need)
    (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needC)
    (hkf : Hash.KeccakFT.KeccakFSafeT env p L.keccakF.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostB env) Rv64mc.Spec.Transcript.Duplex.Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hs : SpongeT env m (regs .x10)) (ho : env.Owned m top (regs .x10) 328) :
    ∀ R M, TailInv env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 100, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  obtain ⟨ha8, hw, hn4, hg⟩ := hs
  rv_introT hinv
  rv_symT hp with [hL, (by omega : env.stackLimit.toNat + 224 ≤ top.toNat), hW.top_le,
    (rfl : Spec.Hash.KeccakF.stateBytes = 200), (by decide : (200#64).toNat = 200)] using [hcp, hkf]
  · have h24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by unfold InWin at hw; omega)
    have hsp : (top + 18446744073709551392#64).toNat = top.toNat - 224 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have := hW.top_le
    have := ho.1
    have := env.layout
    have := hW.nextAddr_ge
    unfold InWin at hw
    simp only [OffStack, inWindow_iff, h24, hsp, show (200#64).toNat = 200 from rfl]
    refine Or.inr ⟨by omega, by omega, by omega, by omega⟩
  all_goals
    have hMa := getMem_owned hinv_14 hnx (by omega) ho (by decide)
    have hsp : (top + 18446744073709551392#64).toNat = top.toNat - 224 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have := ho.1
    have := hinv_14.1
    have := hret1_14.1
    have := env.layout
    have h24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by unfold InWin at hw; omega)
    rw [keep2_2 _ (by omega) (by
        simp only [CopyOut, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
          toNat_alignToDword, h24, BitVec.toNat_ofNat]
        omega),
      keep1_2 _ (by omega) (by
        simp only [Spec.Hash.KeccakF.Out, Spec.Hash.KeccakF.stateBytes, InRange, Lprog.updReg_apply, Tactic.rf,
          reduceCtorEq, ↓reduceIte, hsp]
        omega), hMa]
  · exact hg

set_option rv_sym.heap true in
/-- From the waiting scalars' count: their lanes written into the buffer, on each of the five counts; a count past
    four is not reached. -/
theorem mid_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needK needF : Nat} (hnC : 224 + needC ≤ need) (hnK : 224 + needK ≤ need)
    (hnF : 224 + needF ≤ need)
    (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needC)
    (hkf : Hash.KeccakFT.KeccakFSafeT env p L.keccakF.idx needK)
    (hfail : Aborts env p L.sliceIndexFail.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostB env) Rv64mc.Spec.Transcript.Duplex.Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hs : SpongeT env m (regs .x10)) (ho : env.Owned m top (regs .x10) 328) :
    ∀ R M, TailInv env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 32, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  have hc4 : (M.getMem (regs .x10 + 320#64)).toNat ≤ 4 := by
    have hf := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e : M.getMem (regs .x10 + BitVec.ofNat 64 320) = m.getMem (regs .x10 + BitVec.ofNat 64 320) :=
      TranscriptReprT.getMem_owned_out hf hnx (by omega) ho (by omega) id
    exact (show (320#64 : Word) = BitVec.ofNat 64 320 from rfl) ▸ e ▸ hs.2.2.1
  rv_introT hinv
  rv_symT hp stop [100] with [hL, (by omega : env.stackLimit.toNat + 224 ≤ top.toNat), hW.top_le] using [hfail]
  on_goal 1 =>
    intro _ _ _ _ _ _
    have := BitVec.le_def.1 hc
    simp only [BitVec.toNat_ofNat] at this
    omega
  all_goals
    refine tail_ok env p i L hp hL hnC hnK hcp hkf hk hstk hst hnx hal hW hs ho _ _ ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rv_closeT

set_option rv_sym.heap true in
/-- **`Sponge::duplex` never aborts.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needS needK needF : Nat} (hnC : 224 + needC ≤ need) (hnS : 224 + needS ≤ need)
    (hnK : 224 + needK ≤ need) (hnF : 224 + needF ≤ need)
    (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needC)
    (hset : Runtime.MemsetBytesT.MemsetSpecT env p L.memset.idx needS)
    (hkf : Hash.KeccakFT.KeccakFSafeT env p L.keccakF.idx needK)
    (hfail : Aborts env p L.sliceIndexFail.idx needF) : specB env p i need := by
  rv_autoT hp stop [32] with [hL, (by omega : env.stackLimit.toNat + 224 ≤ top.toNat), hpre_13.top_le,
    (by decide : (200#64).toNat = 200)] using [hcp, hset]
  · have h24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
    have hsp : (top + 18446744073709551392#64).toNat = top.toNat - 224 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have := hpre_13.top_le
    have := hpre_13.heapEnd_le
    have := hpre_2 ▸ hpre_10
    have := env.layout
    have := hpre_13.nextAddr_ge
    simp only [OffStack, inWindow_iff, h24, hsp, show (200#64).toNat = 200 from rfl]
    refine Or.inr ⟨by omega, by omega, by omega, by omega⟩
  · refine mid_ok env p i L hp hL hnC hnK hnF hcp hkf hfail hk hpre_3 hpre_4 hpre_5 hpre_12 hpre_13
      ⟨hpre_6, hpre_7, hpre_8, hpre_9⟩ (hpre_2 ▸ ⟨hpre_10, hpre_11⟩) _ _ ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try rv_closeT
    all_goals
      have hsp : (top + 18446744073709551392#64).toNat = top.toNat - 224 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have h8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have h16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have h24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [keep2_1 _ (BitVec.le_def.2 (by omega)) (by
          simp only [CopyOut, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
            toNat_alignToDword, hsp, BitVec.toNat_ofNat]; omega),
        keep1_1 _ (BitVec.le_def.2 (by omega)) (by
          simp only [CopyOut, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
            toNat_alignToDword, hsp, BitVec.toNat_ofNat]; omega)]
      simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]

variable {env : Env}

/-- `DuplexT.PreT` at a heap end no lower than `NEXT`: the sponge owned. -/
theorem preT_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreT env) ret top regs m) (hle : (env.next m).toNat ≤ hE.toNat) :
    PreT (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨hS, ho⟩, -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  exact ⟨TranscriptOkB.SpongeT.lower hS ho hlim hn hle, ho⟩

end Rv64mc.Proof.Transcript.DuplexB

/-- info: 'Rv64mc.Proof.Transcript.DuplexB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.DuplexB.total
