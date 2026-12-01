/-
  Rv64mc.Proof.Transcript.GrindCheckB

  `Transcript::grind_check` never aborts when no ground challenge waits (`specB`): `GrindCheckT`'s total contract with
  no stopping set, under `PreB`, `GrindCheckT.PreT`, the ground state `none` (`TranscriptOkB.Ground`: `absorb_nonce`'s
  `absorb` asserts it), returning `GrindCheckT.PostT` with the ground
  state kept `none` on zero bits (no nonce, no permutation). After a grind of nonzero bits the protocol samples next,
  which takes any ground state (`SampleB`), so no caller reads it there. The proof is `GrindCheckT`'s, the
  invariants carrying the tag (`MidInvB`, `TailInvB`) over `TranscriptOkB.nextKeep` and `AbsorbNonceB`. It does not
  allocate.

  ## Main definitions

  * `PreB`, `PreBP` (the stream `Placed` besides, for `HoldsT.within`), `PostB`, `specB`, `PostKB`, `MidInvB`,
    `TailInvB`

  ## Main results

  * `tail_ok`, `mid_ok`, `kept`, `total`, `totalP`, `preBP_lower`
-/

import Rv64mc.Proof.Transcript.GrindCheckT
import Rv64mc.Proof.Transcript.AbsorbNonceB
import Rv64mc.Proof.Multilinear.OwnSliceB

namespace Rv64mc.Proof.Transcript.GrindCheckB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Transcript.GrindCheckT (PreT PostT out_miss)
open Rv64mc.Gen.Verifier.Transcript.Transcript.GrindCheck (Link tmpl)

/-- The precondition with no abort: `GrindCheckT.PreT`, no ground challenge waiting. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Ground m (regs .x10) false

/-- `PreB` and the stream `Placed`, for `HoldsT.within`. -/
def PreBP (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreB env regs m ∧ StreamPlaced env m (regs .x10)

/-- The postcondition with no abort: `GrindCheckT.PostT`, and on zero bits no ground challenge waiting. -/
def PostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ (regs .x11 = 0#64 → Ground m' (regs .x10) false)

/-- **`Transcript::grind_check` with no abort**: `PreB` to `PostB`, writing at most the sponge and the stream
    offset. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostB env) GrindCheck.Out

/-- What the run gives, from which `PostB` follows with the frame: the sponge `SpongeT`, on zero bits no ground
    challenge waiting. -/
def PostKB (env : Env) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  SpongeT env m' (regs .x10) ∧ (regs .x11 = 0#64 → m'.getMem (regs .x10) = 0#64)

/-- The state after `next` (instruction 13): the registers kept, the frame, the code, the static data, the saved
    registers' slots, the sponge `SpongeT` and owned, no ground challenge waiting. -/
def TailInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551552#64 ∧ R .x9 = regs .x11 ∧ R .x18 = regs .x10 ∧
    R .x19 = regs .x19 ∧ R .x20 = regs .x20 ∧ R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧
    R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧
    env.Frame top (GrindCheck.Out regs m) m M ∧ M.code = m.code ∧ env.Static M ∧
    M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    SpongeT env M (regs .x10) ∧ env.Owned M top (regs .x10) Layouts.Sponge.byteSize ∧ M.getMem (regs .x10) = 0#64

set_option rv_sym.heap true in
/-- From `next`'s return: on `Ok`, the nonce absorbed and the proof of work checked; the return. -/
theorem tail_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA : Nat} (hnA : 64 + needA ≤ need) (han : AbsorbNonceB.specB env p L.absorbNonce.idx needA)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hb : regs .x11 ≠ 0#64)
    (hk : ∀ r' m', HoldsT.post env (PostKB env) GrindCheck.Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hw : InWin env (regs .x10) 360) :
    ∀ R M, TailInvB env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 26, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  have hlt := hw.lt
  have := hW.top_le
  unfold InWin at hw
  rv_introT hinv
  have han' : HoldsT env p L.absorbNonce.idx needA
      (fun regs m => AbsorbNonceT.PreT env regs m ∧ m.getMem (regs .x10) = 0#64)
      (fun regs _ _ m' => SpongeT env m' (regs .x10) ∧ m'.getMem (regs .x10) = 1#64) AbsorbNonce.Out := han
  rv_symT hp with [hL, (by omega : env.stackLimit.toNat + 64 ≤ top.toNat)] using [han']
  all_goals
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals try rv_closeT
  all_goals try exact fun h => absurd h hb
  all_goals
    refine Env.Frame.trans hinv_13 hret1_14 (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) fun b hb =>
      Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    simpa only [AbsorbNonce.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using hb

/-- The state before `next`'s call (instruction 11): the registers, the frame, the code, the static data, the saved
    registers' slots, the transcript `TranscriptAtT` and owned, no ground challenge waiting. -/
def MidInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551552#64 ∧ R .x9 = regs .x11 ∧ R .x18 = regs .x10 ∧
    R .x10 = top + 18446744073709551560#64 ∧ R .x11 = regs .x10 ∧
    R .x19 = regs .x19 ∧ R .x20 = regs .x20 ∧ R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧
    R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧
    env.Frame top Tactic.F m M ∧ M.code = m.code ∧ env.Static M ∧
    M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    TranscriptAtT env M (regs .x10) ∧ OwnedT env M top (regs .x10) ∧ M.getMem (regs .x10) = 0#64

set_option hygiene false in
/-- A saved register's slot of the frame is kept by `next`, which writes its result's slot and the stream offset. -/
local macro "slot_keep" : tactic => `(tactic| (
  rw [keep1_1 _ (BitVec.le_def.2 (by simp only [hsp, h8, h16, h24, h32]; omega)) (by
    simp only [Next.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hsp,
      Layouts.ResultE.byteSize, not_or]
    refine ⟨by simp only [h8, h16, h24, h32]; omega, fun h => ?_⟩
    have := congrArg BitVec.toNat h
    simp only [h8, h16, h24, h32, h336] at this
    omega)]))

set_option rv_sym.heap true in
/-- From `next`'s call to its return. -/
theorem mid_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needA : Nat} (hnN : 64 + needN ≤ need) (hnA : 64 + needA ≤ need)
    (hnx : NextSafeT.specT env p L.next.idx needN) (han : AbsorbNonceB.specB env p L.absorbNonce.idx needA)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hb : regs .x11 ≠ 0#64)
    (hk : ∀ r' m', HoldsT.post env (PostKB env) GrindCheck.Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx' : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hw : InWin env (regs .x10) 360) :
    ∀ R M, MidInvB env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 22, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  have hT := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hO := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hg := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rv_introT hinv
  have hnk := TranscriptOkB.nextKeep hnx
  rv_symT hp stop [26] with [hL, (by omega : env.stackLimit.toNat + 64 ≤ top.toNat)] using [hnk]
  refine tail_ok env p i L hp hL hnA han hb hk hstk hal hW hw _ _ ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 12 · rv_closeT
  all_goals
    have hsp : (top + 18446744073709551552#64).toNat = top.toNat - 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h56 : (top + 18446744073709551560#64).toNat = top.toNat - 56 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hx := hO.1.1
    have hx2 := hO.1.2
    have := env.layout
    have := hinv_15.2.1
    simp only [Layouts.Transcript.byteSize] at hx hx2
    have h336 : (regs .x10 + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = (regs .x10).toNat + 336 :=
      toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)
  · refine Env.Frame.trans (Env.Frame.trans (Env.Frame.refl hnx') hinv_15 (Nat.le_refl _) fun _ h => h.elim)
      hret1_14 (by omega) fun b hb => ?_
    simp only [Next.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, h56,
      Layouts.ResultE.byteSize] at hb
    rcases hb with hb | hb
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr hb)))
  · rw [hret1_31, hinv_16]
  · exact hret1_15
  · slot_keep; exact hinv_18
  · slot_keep; exact hinv_19
  · slot_keep; exact hinv_20
  · slot_keep; exact hinv_21
  · exact ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩
  · exact (OwnedT.of_next hO hret1_14.1 hret1_29).sponge
  · exact hret1_30.trans hg

set_option rv_sym.heap true in
/-- **`Transcript::grind_check` returns `PostKB`.** -/
theorem kept (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needA : Nat} (hnN : 64 + needN ≤ need) (hnA : 64 + needA ≤ need)
    (hnx : NextSafeT.specT env p L.next.idx needN) (han : AbsorbNonceB.specB env p L.absorbNonce.idx needA) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ m.getMem (regs .x10) = 0#64) (PostKB env)
      GrindCheck.Out := by
  rv_autoT hp stop [22] with [hL, (by omega : env.stackLimit.toNat + 64 ≤ top.toNat)]
  have hT : TranscriptAtT env m (regs .x10) :=
    ⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13, hpre_14⟩
  have hO : OwnedT env m top (regs .x10) := hpre_2 ▸ ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩
  refine mid_ok env p i L hp hL hnN hnA hnx han hc hk hpre_3 hpre_5 hpre_20 hpre_21 hpre_10 _ _ ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 21 · rv_closeT
  · refine (hT.frameF hO ?_ hpre_5 (by omega)).1
    rv_closeT
  · refine (hT.frameF hO ?_ hpre_5 (by omega)).2.1
    rv_closeT
  · have hown := TranscriptOkB.owned_lt hO.1 (by decide)
    simp (disch := first | decide | assumption | omega) only [TranscriptOkB.getMem_setMem_frame (k := 64)]
    exact hpre_19

/-- **`Transcript::grind_check` never aborts with no ground challenge waiting**, from `kept` and
    `GrindCheck.Out`'s frame (`TranscriptAtT.frameS`). -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needA : Nat} (hnN : 64 + needN ≤ need) (hnA : 64 + needA ≤ need)
    (hnx : NextSafeT.specT env p L.next.idx needN) (han : AbsorbNonceB.specB env p L.absorbNonce.idx needA) :
    specB env p i need :=
  Isa.TContract.mono (kept env p i L hp hL hnN hnA hnx han)
    (fun _ _ _ _ h => h)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, ⟨hP, _⟩, _⟩, _⟩ ⟨⟨ha, hf, hst', hK, hz⟩, hc⟩ => by
      have hT := hP.1.frameS hK (he.2 ▸ hP.2) hf hn (by omega) (out_miss hP).1 (out_miss hP).2
      exact ⟨⟨ha, hf, hst', ⟨hT.1, he.2 ▸ hT.2.1, hT.2.2⟩, hz⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

variable {env : Env}

/-- **`Transcript::grind_check` never aborts from `PreBP`**: `total`, its precondition strengthened. -/
theorem totalP {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need) :
    HoldsT env p i need (PreBP env) (PostB env) GrindCheck.Out :=
  Isa.TContract.mono h (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, _⟩, hal⟩, hW⟩ => ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

/-- `PreBP` at a heap end no lower than `NEXT`: the transcript and its proof owned, the stream `Placed`. -/
theorem preBP_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreBP env) ret top regs m) (hle : (env.next m).toNat ≤ hE.toNat) :
    PreBP (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨⟨hT, hO⟩, hg⟩, hsp⟩, -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  exact ⟨⟨⟨TranscriptOkB.TranscriptAtT.lower hT hO hsp hlim hn hle, hO⟩, hg⟩, hsp⟩

end Rv64mc.Proof.Transcript.GrindCheckB

/-- info: 'Rv64mc.Proof.Transcript.GrindCheckB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.GrindCheckB.total
