/-
  Rv64mc.Proof.Transcript.SumcheckRoundPolyW.ArmA

  `sumcheck_round_poly`'s functional proof where `eq_factor` is `Some(e)`: `SumcheckRoundPolyT`'s `a_ns`, `a_as`,
  `a_mul`, `a_cat` re-run with values. `next_scalars(count - 1)` gives the tail and the transcript's next state (or the
  run fails and the slot gets `Err`); `alloc(16)` and `E::sum` the block and the tail's sum; `E::mul` and the two
  XORs the coefficient `claim + e * sum(tail)`, stored into the block (the transcript carried by `TrW`, the block
  allocated after it); `concat` the polynomial `[claim + e * sum(tail)] ++ tail`, to the join with the mirror's run
  reduced to `grind_check`'s.

  ## Main definitions

  * `SRegs`

  ## Main results

  * `a_nsW`, `a_asW`, `a_mulW`, `a_catW`
-/

import Rv64mc.Proof.Transcript.SumcheckRoundPolyW.Inv

namespace Rv64mc.Proof.Transcript.SumcheckRoundPolyW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.NextScalarsT (Ctx OkVec PostK)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (Mem BaseM BRegs ARegs HdrV HRegs Blk CRegs Hdrs HdrStores
  base_call sponge_keep hdrV_of_vecT sum_pre heap2 hdr_stores)
open Rv64mc.Gen.Verifier.Transcript.Transcript.SumcheckRoundPoly (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The registers the `Some` arm carries: the claim's limbs (`s3`, `s2`), `e`'s (`s6`, `s7`), the count less one
    (`s4`) and the tag (`s9`). -/
def SRegs (claim e : E) (regs : Reg → Word) (R : Reg → Word) : Prop :=
  R .x19 = (Model.limbs claim).1 ∧ R .x18 = (Model.limbs claim).2 ∧ R .x22 = (Model.limbs e).1 ∧
    R .x23 = (Model.limbs e).2 ∧ R .x20 = regs .x12 + 18446744073709551615#64 ∧ R .x25 = 1#64

set_option rv_sym.heap true in
/-- `next_scalars(count - 1)` into the frame (instruction 28), then the branch on its tag: `Err` (instruction 132)
    where the run fails, the allocation (34) with the tail and the transcript's next state where it succeeds. -/
theorem a_nsW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 176 + needN ≤ need)
    (hns : NsF env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {claim e : E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hS : NextScalar.SlotArgs env Layouts.ResultVecE.byteSize regs m) (h2 : regs .x2 = top)
    (herr : R0 t claim (some e) regs = none → ∀ R M, BRegs top regs R ∧ R .x10 = 18446744073709551615#64 ∧
      BaseM env ret top regs m M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 264, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, (HRegs env top regs R M ∧ BaseM env ret top regs m M) ∧ SRegs claim e regs R ∧
      (∃ tail t2, R0 t claim (some e) regs = fin (bitsOf (regs .x12).toNat 1) ([claim + e * Model.sumRust tail] ++ tail)
        t2 ∧ TranscriptAt env M (regs .x11) t2 ∧ TailAt env M (R .x21) (R .x26) tail) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 68, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (ARegs top regs R ∧ BaseM env ret top regs m M) ∧ SRegs claim e regs R ∧
      R .x12 = regs .x12 + 18446744073709551615#64 ∧ TranscriptAt env M (regs .x11) t →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 54, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB⟩, hSR, h12, hT⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hX : True → _ := fun _ => And.intro hT (slot_args (n := Layouts.ResultVecE.byteSize) (r := Tactic.rf (R .x0)
    (R .x1) (top + 18446744073709551440#64) (R .x3) (R .x4) (R .x5) (R .x6) (R .x7) (R .x8) (R .x9)
    (top + 18446744073709551464#64) (regs .x11) (R .x12) (R .x13) (R .x14) (R .x15) (R .x16) (R .x17) (R .x18)
    (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25) (R .x26) (R .x27) (R .x28) (R .x29) (R .x30)
    (R .x31)) hB hS h2 hlim (by decide) rfl rfl rfl)
  clear hT
  have hY : True → _ := fun _ => h12
  clear h12
  rv_introT hR
  rv_introT hSR
  rv_symT hp stop [68, 264] with [hL, hlim] using [nsW hns t]
  all_goals try (obtain ⟨-, ⟨⟨_, _, _, _⟩, _, _, _, _, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩, -⟩ := hB
                 assumption)
  · obtain ⟨hT, hSA⟩ := hX trivial
    rw [nsS]
    simp only [NextScalars.Pre, NextScalar.SlotArgs, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      at hSA ⊢
    exact ⟨hT, hSA⟩
  all_goals
    obtain ⟨hB1, -⟩ := base_call hB hlim hret1_14 hret1_32 hret1_15 (fun a ha => by
      simp only [NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.ResultVecE.byteSize] at ha
      have e : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
      rcases ha with h | h | h
      · rw [e] at h; exact .inl ⟨by omega, by omega⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)) keep1_1 ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩
    have hq := hret1_31
    rw [nsQ] at hq
    simp only [NextScalars.Post, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.add_zero,
      Layouts.ResultVecE.tagOffset, Layouts.ResultVecE.Err.tag, StateT.run] at hq
    rw [hY trivial, sub1_word] at hq
  · cases hr : Model.TM.nextScalars (Model.usizeSub (regs .x12).toNat 1) t with
    | none =>
      exact herr (run_some_none hr) _ _ ⟨⟨rfl, rfl, rfl⟩, rfl, hB1⟩
    | some r =>
      rw [hr] at hq
      have := (tail_of hq.1).2
      rw [hc] at this
      exact absurd this (by decide)
  · cases hr : Model.TM.nextScalars (Model.usizeSub (regs .x12).toNat 1) t with
    | none =>
      rw [hr] at hq
      exact absurd hq hc
    | some r =>
      rw [hr] at hq
      exact hok _ _ ⟨⟨⟨⟨rfl, rfl, rfl⟩, hdrV_of_vecT (hret1_30 hc)⟩, hB1⟩,
        ⟨hSR_1, hSR_2, hSR_3, hSR_4, hSR_5, hSR_6⟩, r.1, r.2, run_some_some hr, hq.2, (tail_of hq.1).1⟩

/-- The transcript at `t2` carried by `TrW` from `M1`, which lies between the entry and `M` and reads the entry's
    proof. -/
def TrB (env : Env) (m : MachineState) (a : Word) (t2 : Model.TState) (M1 M : MachineState) : Prop :=
  TrW env a t2 M1 M ∧ (env.next m).toNat ≤ (env.next M1).toNat ∧ proofAddr M1 a = proofAddr m a

/-- The proof the transcript reads, as `TrW.call` and `TrW.store` ask it. -/
theorem trB_proof {env : Env} {m M1 M : MachineState} {top a : Word} {t2 : Model.TState}
    (h : TrB env m a t2 M1 M) (hq : ProofSafe env m top a) :
    env.Live M1 (proofAddr M1 a) Layouts.Proof.byteSize ∨ top.toNat ≤ (proofAddr M1 a).toNat := by
  unfold ProofSafe at hq
  rw [h.2.2]
  rcases hq with hq | hq
  · exact .inl (by unfold Env.Live at hq ⊢; have := h.2.1; omega)
  · exact .inr hq

/-- **`TrB` across a call from `sp`** whose `out` lies in the frame below `top`. -/
theorem trB_call {env : Env} {m M1 M X : MachineState} {top : Word} {regs : Reg → Word} {t2 : Model.TState}
    {out : Word → Prop} (hTr : TrB env m (regs .x11) t2 M1 M)
    (hS : NextScalar.SlotArgs env Layouts.ResultVecE.byteSize regs m) (h2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) (hf : env.Frame (top + 18446744073709551440#64) out M X)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hout : ∀ b, out b → top.toNat - 176 ≤ b.toNat ∧ b.toNat < top.toNat) : TrB env m (regs .x11) t2 M1 X := by
  have hlay := env.layout
  have hsp : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
  have hta : top.toNat ≤ (regs .x11).toNat := by have := hS.1.1; rw [h2] at this; exact this
  have hq := hS.2.2.1
  rw [h2] at hq
  have hpq := trB_proof hTr hq
  have h11 := hTr.1.2.1.1
  refine ⟨hTr.1.call hf hnx (by omega) (by omega) (hpq.imp id fun h => by omega) fun b hb => ?_, hTr.2⟩
  have := hout b hb
  refine ⟨by omega, fun h => by unfold InRange at h; omega, fun h => ?_⟩
  unfold InRange at h
  rcases hpq with hpq | hpq
  · unfold Env.Live at hpq; omega
  · omega

set_option rv_sym.heap true in
/-- `alloc(16)` (instruction 34; the panic on a null pointer refuted), `E::sum` over the tail with its value, to
    `E::mul`'s call (48); the transcript carried from before the allocation. -/
theorem a_asW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needE : Nat} (hnA : 176 + needA ≤ need) (hnE : 176 + needE ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hes : SumF env p L.sumCopiedIterE.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {claim e : E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hS : NextScalar.SlotArgs env Layouts.ResultVecE.byteSize regs m) (h2 : regs .x2 = top)
    (hnext : ∀ R M, ((HRegs env top regs R M ∧ Blk env m M (R .x24) 16) ∧ BaseM env ret top regs m M) ∧
      SRegs claim e regs R ∧ R .x10 = (Model.limbs e).1 ∧ R .x11 = (Model.limbs e).2 ∧ (∃ tail t2 M1,
        R0 t claim (some e) regs =
        fin (bitsOf (regs .x12).toNat 1) ([claim + e * Model.sumRust tail] ++ tail) t2 ∧
        TrB env m (regs .x11) t2 M1 M ∧ (env.next M1).toNat ≤ (R .x24).toNat ∧
        TailAt env M (R .x21) (R .x26) tail ∧
        (tail = [] ∨ env.Live M1 (R .x21) (Layouts.E.byteSize * tail.length)) ∧
        R .x12 = (Model.eSum (tail.map Model.limbs)).1 ∧ R .x13 = (Model.eSum (tail.map Model.limbs)).2) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (HRegs env top regs R M ∧ BaseM env ret top regs m M) ∧ SRegs claim e regs R ∧
      (∃ tail t2, R0 t claim (some e) regs = fin (bitsOf (regs .x12).toNat 1) ([claim + e * Model.sumRust tail] ++ tail)
        t2 ∧ TranscriptAt env M (regs .x11) t2 ∧ TailAt env M (R .x21) (R .x26) tail) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 68, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨hR, hV⟩, hB⟩, hSR, tail, t2, hrun, hT, hTl⟩
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hes' := sumW hes (R .x26) (tail.map Model.limbs)
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  have hTl0 := hTl
  have hX : True → _ := fun _ => And.intro hrun (And.intro hT (And.intro hTl0 hB))
  clear hrun hT hTl0
  rv_introT hR
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hnM := hB.1.1.2.1
  have hY := PLift.up (And.intro hV hB)
  clear hV hB
  rv_symT hp stop [96] with [hL, hlim] using [hac, hes']
  · exact absurd (congrArg BitVec.toNat hc) (by simp only [BitVec.toNat_ofNat]; omega)
  · exact sum_pre hY.down.1 hret1_14.1 hret1_14.2.1
  · rw [sumS]
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    exact ⟨(tail_call hTl hret1_14 hnM fun _ h => h.elim).1, by rw [List.length_map]; exact hTl.2.1⟩
  obtain ⟨hV, hB⟩ := hY.down
  have hB1 := (base_call hB hlim hret1_14 hret1_19 hret1_15 (fun _ h => h.elim) (fun a h _ => keep1_1 a h)
    (sponge_keep (out' := fun _ => False) hB hlim (fun a h _ => keep1_2 a h) fun _ h => h.elim)).1
  have hB3 := (base_call hB1 hlim hret3_14 hret3_17 hret3_15 (fun _ h => h.elim) (fun a h _ => keep3_1 a h)
    (sponge_keep (out' := fun _ => False) hB1 hlim (fun a h _ => keep3_2 a h) fun _ h => h.elim)).1
  obtain ⟨hrun, hT, hTl1, hB0⟩ := hX trivial
  have hq := hret3_16
  rw [sumQ] at hq
  simp only [Spec.Field.ESumCopied.Post] at hq
  have hTr : TrB env m (regs .x11) t2 M M := ⟨TrW.refl hT, hn0, hB0.2.2.2⟩
  have hTr3 := trB_call (trB_call hTr hS h2 hlim hret1_14 hnM fun _ h => h.elim) hS h2 hlim hret3_14
    hret1_14.2.1 fun _ h => h.elim
  have hTl3 := tail_call (tail_call hTl1 hret1_14 hnM fun _ h => h.elim) hret3_14 hret1_14.2.1 fun _ h => h.elim
  refine hnext _ _ ⟨⟨⟨⟨⟨rfl, rfl, rfl⟩, ?_⟩, ?_⟩, hB3⟩, hSR, hSR.2.2.1, hSR.2.2.2.1, tail, t2, M, hrun,
    hTr3, hret1_16, hTl3, hTl1.2.2, hq.1, hq.2⟩
  · obtain ⟨hb, hc', hl⟩ := hV
    exact ⟨hb.mono (by have := hret1_14.1; have := hret3_14.1; omega), hc', hl⟩
  · show Blk env m m3 (r1 .x10) 16
    have := hB.1.1.1
    have := hret1_16
    have := hret3_14.1
    simp only [BitVec.toNat_ofNat] at hret1_18
    exact ⟨by omega, by omega, hret1_17⟩

set_option rv_sym.heap true in
/-- `E::mul` (instruction 48), the coefficient `claim + e * sum(tail)` into the block, the two headers into the
    frame, to `concat`'s call (63), with both vectors' elements and the transcript. -/
theorem a_mulW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 176 + needM ≤ need) (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {claim e : E}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hS : NextScalar.SlotArgs env Layouts.ResultVecE.byteSize regs m)
    (h2 : regs .x2 = top)
    (hnext : ∀ R M, (CRegs top regs R ∧ BaseM env ret top regs m M ∧ Hdrs env top M) ∧ SRegs claim e regs R ∧
      (∃ tail t2, R0 t claim (some e) regs =
        fin (bitsOf (regs .x12).toNat 1) ([claim + e * Model.sumRust tail] ++ tail) t2 ∧
        TranscriptAt env M (regs .x11) t2 ∧ ConcatVec.Holds M (top + 18446744073709551464#64)
          [claim + e * Model.sumRust tail] ∧ ConcatVec.Holds M (top + 18446744073709551488#64) tail) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 126, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, ((HRegs env top regs R M ∧ Blk env m M (R .x24) 16) ∧ BaseM env ret top regs m M) ∧
      SRegs claim e regs R ∧ R .x10 = (Model.limbs e).1 ∧ R .x11 = (Model.limbs e).2 ∧ (∃ tail t2 M1,
        R0 t claim (some e) regs = fin (bitsOf (regs .x12).toNat 1) ([claim + e * Model.sumRust tail] ++ tail) t2 ∧
        TrB env m (regs .x11) t2 M1 M ∧ (env.next M1).toNat ≤ (R .x24).toNat ∧
        TailAt env M (R .x21) (R .x26) tail ∧
        (tail = [] ∨ env.Live M1 (R .x21) (Layouts.E.byteSize * tail.length)) ∧
        R .x12 = (Model.eSum (tail.map Model.limbs)).1 ∧ R .x13 = (Model.eSum (tail.map Model.limbs)).2) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨⟨hR, hV⟩, hK⟩, hB⟩, hSR, h10, h11, tail, t2, M1, hrun, hTr, hb1, hTl, hl1, h12, h13⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnx := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next m).toNat := hW.next_ge
  have hhe := hW.heapEnd_le
  obtain ⟨hk1, hk2, hk3⟩ := hK
  have hX : True → _ := fun _ => And.intro hrun (And.intro hTr (And.intro hTl (And.intro hl1 hSR)))
  clear hrun hTr hTl hl1
  rv_introT hR
  rv_introT h10
  rv_introT h11
  rv_introT h12
  rv_introT h13
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hY := PLift.up (And.intro hV hB)
  clear hV hB
  rv_symT hp stop [126] with [hL, hlim] using [hmul]
  obtain ⟨hV, hB⟩ := hY.down
  have hB1 := (base_call hB hlim hret1_14 hret1_18 hret1_15 (fun _ h => h.elim) (fun a h _ => keep1_1 a h)
    (sponge_keep (out' := fun _ => False) hB hlim (fun a h _ => keep1_2 a h) fun _ h => h.elim)).1
  have hn1 := hret1_14.1
  have hnx0 : (env.next m).toNat ≤ env.heapEnd.toNat := by have := hB.1.1.1; omega
  obtain ⟨hbV, hcV, hlV⟩ := hV
  obtain ⟨hrun, hTr, hTl, hl1, hSR⟩ := hX trivial
  have hlay := env.layout
  have hTr1 := trB_call hTr hS h2 hlim hret1_14 hnx fun _ h => h.elim
  have hTl1 := tail_call hTl hret1_14 hnx fun _ h => h.elim
  have hta : top.toNat ≤ (regs .x11).toNat := by have := hS.1.1; rw [h2] at this; exact this
  have ha : (regs .x11).toNat + Layouts.Transcript.byteSize < 2 ^ 64 := hS.1.2
  have hq := hS.2.2.1
  rw [h2] at hq
  have hpq := trB_proof hTr1 hq
  have hnx1 : (env.next M1).toNat ≤ env.heapEnd.toNat := by have := hTr.1.2.1.1; omega
  have hbe : (R .x24).toNat + 16 ≤ env.heapEnd.toNat := by omega
  have hv : Model.limbs (claim + e * Model.sumRust tail) =
      ((Model.eMul (R .x10, R .x11) (R .x12, R .x13)).1 ^^^ R .x19,
        (Model.eMul (R .x10, R .x11) (R .x12, R .x13)).2 ^^^ R .x18) := by
    rw [coef_some, h10_1, h11_1, h12_1, h13_1, hSR.1, hSR.2.1]
  refine hnext _ _ ⟨⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, ?_⟩, hSR, tail, t2, hrun, ?_, holds_first hv hbe hlim,
    holds_tail ?_ hlim⟩
  · exact (fun h => hdr_stores h.1 hC.tO hlim hW.top_le h16 hnx0 h.2.1 (by decide)
      ⟨hbV.mono (by rw [h.2.2]; omega), hcV, hlV⟩) (heap2 hB1 hC.tO hlim hge ⟨hk1, by omega, hk3⟩)
  · exact TrW.get (hdr6 (P := fun N => TrW env (regs .x11) t2 M1 N)
      (fun N c v h1 h3 h => trW_st h (by omega) hta hpq (StoreOk.frame hnx1 h1 h3))
      (blk2 (P := fun N => TrW env (regs .x11) t2 M1 N) (fun N c v hc h => trW_st h (by omega) hta hpq hc) hTr1.1
        hb1 hbe) hlim) ha
  · exact hdr6 (P := fun N => TailAt env N (R .x21) (R .x26) tail)
      (fun N c v h1 h3 h => tail_st h hl1 (StoreOk.frame (top := top) hnx1 h1 h3))
      (blk2 (P := fun N => TailAt env N (R .x21) (R .x26) tail) (top := top) (fun N c v hc h => tail_st h hl1 hc) hTl1
        hb1 hbe)
      hlim

set_option rv_sym.heap true in
/-- `concat` of the two headers into the frame (instruction 64), to the join (117), with the polynomial
    `[claim + e * sum(tail)] ++ tail` at `sp`. -/
theorem a_catW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 176 + needC ≤ need)
    (hcat : Runtime.ConcatVecEW.FnT env p L.concat.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {claim e : E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hS : NextScalar.SlotArgs env Layouts.ResultVecE.byteSize regs m) (h2 : regs .x2 = top)
    (hnext : ∀ R M, (BRegs top regs R ∧ BaseM env ret top regs m M ∧
      VecT env M (top + 18446744073709551440#64) 16) ∧
      JW env t claim (some e) regs m top (Model.grindingBitsRust (BitVec.ofNat 128 (R .x20 + R .x25).toNat)) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 234, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (CRegs top regs R ∧ BaseM env ret top regs m M ∧ Hdrs env top M) ∧ SRegs claim e regs R ∧
      (∃ tail t2, R0 t claim (some e) regs =
        fin (bitsOf (regs .x12).toNat 1) ([claim + e * Model.sumRust tail] ++ tail) t2 ∧
        TranscriptAt env M (regs .x11) t2 ∧ ConcatVec.Holds M (top + 18446744073709551464#64)
          [claim + e * Model.sumRust tail] ∧ ConcatVec.Holds M (top + 18446744073709551488#64) tail) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 126, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hH⟩, hSR, tail, t2, hrun, hT, hx, hy⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hbits : bitsOf (regs .x12).toNat 1 = Model.grindingBitsRust (BitVec.ofNat 128 (R .x20 + R .x25).toNat) := by
    rw [hSR.2.2.2.2.1, hSR.2.2.2.2.2, num_word]; rfl
  have hX : True → _ := fun _ => And.intro hrun (And.intro hT (And.intro hx (And.intro hy (And.intro hB hbits))))
  clear hrun hT hx hy hbits
  rv_introT hR
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  obtain ⟨hH1, hH2⟩ := hH
  have hY := PLift.up hB
  clear hB
  have e24 : top + 18446744073709551464#64 + 24#64 = top + 18446744073709551488#64 := by rw [BitVec.add_assoc]; rfl
  have l1 := hH1.2.2
  have l2 := hH2.2.2
  simp only [vecLen, vecCap, Layouts.Vec.len, Layouts.Vec.cap, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
    at l1 l2
  rv_symT hp stop [234] with [hL, hlim] using [catW hcat [claim + e * Model.sumRust tail] tail]
  · exact hY.down.1.1.2.1
  · rw [e24]; exact hH2.2.1.2.2.1
  · rw [e24]; exact hH2.2.1.2.2.2
  · obtain ⟨-, -, hx, hy, -⟩ := hX trivial
    rw [catS]
    simp only [ConcatVec.Pre, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    exact ⟨hx, by rw [e24]; exact hy⟩
  have hB := hY.down
  obtain ⟨hrun, hT, -, -, hB0, hbits⟩ := hX trivial
  have hq := hret1_24
  rw [catQ] at hq
  simp only [ConcatVec.Post, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hq
  refine hnext _ _ ⟨⟨⟨rfl, rfl, rfl⟩, (base_call hB hlim hret1_14 hret1_25 hret1_15 (fun a ha => by
    simp only [SretVecOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Vec.byteSize] at ha
    have e : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
    rw [e] at ha
    exact .inl ⟨by omega, by omega⟩) keep1_1 (sponge_keep hB hlim keep1_2 fun a ha => by
      simp only [SretVecOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Vec.byteSize] at ha
      have e : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
      rw [e] at ha
      omega)).1, ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩⟩,
    [claim + e * Model.sumRust tail] ++ tail, t2, hbits ▸ hrun, tr_call hB0 hT hS h2 hlim hret1_14 fun a ha => by
      simp only [SretVecOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Vec.byteSize] at ha
      have e : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
      rw [e] at ha
      omega, polyAt_of hq hn0⟩

end Rv64mc.Proof.Transcript.SumcheckRoundPolyW
