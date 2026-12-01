/-
  Rv64mc.Proof.Transcript.SumcheckRoundPolyW.ArmB

  `sumcheck_round_poly`'s functional proof where `eq_factor` is `None`: `SumcheckRoundPolyT`'s `b_n1`, `b_ns`, `b_as`,
  `b_cat` re-run with values. `next_scalar` gives the constant coefficient `k` (or the run fails), `next_scalars(count -
  2)` the tail, `alloc(32)` and `E::sum` the block and the tail's sum, stored with `k` as `[k, claim + sum(tail)]`;
  `concat` the polynomial `[k, claim + sum(tail)] ++ tail`, to the join.

  ## Main definitions

  * `NRegs`

  ## Main results

  * `res_some`, `res_none`, `b_n1W`, `b_nsW`, `b_asW`, `b_catW`
-/

import Rv64mc.Proof.Transcript.SumcheckRoundPolyW.ArmA

namespace Rv64mc.Proof.Transcript.SumcheckRoundPolyW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.NextScalarsT (Ctx OkVec PostK)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (Mem BaseM BRegs ARegs HdrV HRegs Blk CRegs Hdrs HdrStores
  base_call sponge_keep hdrV_of_vecT sum_pre heap2 heap4 hdr_stores)
open Rv64mc.Gen.Verifier.Transcript.Transcript.SumcheckRoundPoly (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The registers the `None` arm carries: the claim's limbs (`s3`, `s2`), the count (`s4`) and the tag (`s9`). -/
def NRegs (claim : E) (regs : Reg → Word) (R : Reg → Word) : Prop :=
  R .x19 = (Model.limbs claim).1 ∧ R .x18 = (Model.limbs claim).2 ∧ R .x20 = regs .x12 ∧ R .x25 = 0#64

theorem res_some {M : MachineState} {top : Word} {v : E} (h : ResultEAt M (top + 18446744073709551464#64) (some v)) :
    M.getMem (top + 18446744073709551464#64) = 0#64 ∧ M.getMem (top + 18446744073709551472#64) = (Model.limbs v).1 ∧
      M.getMem (top + 18446744073709551480#64) = (Model.limbs v).2 := by
  obtain ⟨h0, h1, h2⟩ := h
  simp only [Layouts.ResultE.tagOffset, Layouts.ResultE.Ok.tag, Layouts.ResultE.Ok.f0, Layouts.E.c0, Layouts.E.c1,
    BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

theorem res_none {M : MachineState} {top : Word} (h : ResultEAt M (top + 18446744073709551464#64) none) :
    M.getMem (top + 18446744073709551464#64) = 1#64 := by
  obtain ⟨h0, -⟩ := h
  simpa only [Layouts.ResultE.tagOffset, Layouts.ResultE.Err.tag, BitVec.add_zero] using h0

set_option rv_sym.heap true in
/-- `next_scalar` into the frame (instruction 69), then the branch on its tag: `Err` (instruction 74) where the run
    fails, `next_scalars(count - 2)` (79) with the constant coefficient and the transcript's next state. -/
theorem b_n1W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 176 + needS ≤ need)
    (hn1 : N1F env p L.nextScalar.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {claim : E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hS : NextScalar.SlotArgs env Layouts.ResultVecE.byteSize regs m) (h2 : regs .x2 = top)
    (herr : R0 t claim none regs = none → ∀ R M, BRegs top regs R ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 148, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, (BRegs top regs R ∧ BaseM env ret top regs m M) ∧ NRegs claim regs R ∧
      (∃ k t1, Model.TM.nextScalar.run t = some (k, t1) ∧ R .x24 = (Model.limbs k).1 ∧
        R .x23 = (Model.limbs k).2 ∧ TranscriptAt env M (regs .x11) t1) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 158, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (ARegs top regs R ∧ BaseM env ret top regs m M) ∧ NRegs claim regs R ∧
      TranscriptAt env M (regs .x11) t →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 136, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB⟩, hNR, hT⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hX : True → _ := fun _ => And.intro hT (slot_args (n := Layouts.ResultE.byteSize) (r := Tactic.rf (R .x0)
    (R .x1) (top + 18446744073709551440#64) (R .x3) (R .x4) (R .x5) (R .x6) (R .x7) (R .x8) (R .x9)
    (top + 18446744073709551464#64) (regs .x11) (R .x12) (R .x13) (R .x14) (R .x15) (R .x16) (R .x17) (R .x18)
    (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25) (R .x26) (R .x27) (R .x28) (R .x29) (R .x30)
    (R .x31)) hB hS h2 hlim (by decide) rfl rfl rfl)
  clear hT
  rv_introT hR
  rv_symT hp stop [148, 158] with [hL, hlim] using [n1W hn1 t]
  all_goals try (obtain ⟨-, ⟨⟨_, _, _, _⟩, _, _, _, _, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩, -⟩ := hB
                 assumption)
  · obtain ⟨hT, hSA⟩ := hX trivial
    rw [n1S]
    simp only [NextScalar.Pre, NextScalar.SlotArgs, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      at hSA ⊢
    exact ⟨hT, hSA⟩
  all_goals
    obtain ⟨hB1, -⟩ := base_call hB hlim hret1_14 hret1_31 hret1_15 (fun a ha => by
      simp only [NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.ResultE.byteSize] at ha
      have e : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
      rcases ha with h | h | h
      · rw [e] at h; exact .inl ⟨by omega, by omega⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)) keep1_1 ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩
    have hq := hret1_30
    rw [n1Q] at hq
    simp only [NextScalar.Post, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, StateT.run] at hq
  · cases hr : Model.TM.nextScalar t with
    | none =>
      rw [hr] at hq
      exact absurd (res_none hq) (by rw [hc]; decide)
    | some r =>
      rw [hr] at hq
      obtain ⟨h0, h1, h3⟩ := res_some hq.1
      exact hok _ _ ⟨⟨⟨rfl, rfl, rfl⟩, hB1⟩, hNR, r.1, r.2, hr, h1, h3, hq.2⟩
  · cases hr : Model.TM.nextScalar t with
    | none =>
      exact herr (run_none_none hr) _ _ ⟨⟨rfl, rfl, rfl⟩, hB1⟩
    | some r =>
      rw [hr] at hq
      exact absurd (res_some hq.1).1 hc

theorem nsQ_none {env : Env} {t : Model.TState} {r : Reg → Word} {M m1 : MachineState} {r1 : Reg → Word}
    (hq : NsQ env t r M r1 m1) (hr : Model.TM.nextScalars (r .x12).toNat t = none) :
    m1.getMem (r .x10) = 18446744073709551615#64 := by
  rw [nsQ, NextScalars.Post, StateT.run, hr] at hq
  simpa using hq

theorem nsQ_some {env : Env} {t : Model.TState} {r : Reg → Word} {M m1 : MachineState} {r1 : Reg → Word}
    {p : List E × Model.TState} (hq : NsQ env t r M r1 m1) (hr : Model.TM.nextScalars (r .x12).toNat t = some p) :
    Spec.Multilinear.FreshVecE env M m1 (r .x10) p.1 ∧ TranscriptAt env m1 (r .x11) p.2 := by
  rw [nsQ, NextScalars.Post, StateT.run, hr] at hq
  exact hq

theorem ns2_none {x : Word} {claim k : E} {t t1 : Model.TState} (h1 : Model.TM.nextScalar.run t = some (k, t1))
    (hr : Model.TM.nextScalars (x + 18446744073709551614#64).toNat t1 = none) :
    (Model.TM.sumcheckRoundPoly x.toNat claim none).run t = none := by
  rw [sub2_word] at hr
  exact run_none_some_none (c := x.toNat) h1 hr

theorem ns2_some {x : Word} {claim k : E} {t t1 : Model.TState} {r : List E × Model.TState}
    (h1 : Model.TM.nextScalar.run t = some (k, t1))
    (hr : Model.TM.nextScalars (x + 18446744073709551614#64).toNat t1 = some r) :
    (Model.TM.sumcheckRoundPoly x.toNat claim none).run t =
      fin (bitsOf x.toNat 0) ([k, claim + Model.sumRust r.1] ++ r.1) r.2 := by
  rw [sub2_word] at hr
  exact run_none_some_some (c := x.toNat) (tail := r.1) (t2 := r.2) h1 hr

set_option rv_sym.heap true in
/-- `next_scalars(count - 2)` into the frame (instruction 79), then the branch on its tag: `Err` (instruction 132)
    where the run fails, the allocation (89) with the tail and the transcript's next state. -/
theorem b_nsW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 176 + needN ≤ need)
    (hns : NsF env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {claim : E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hS : NextScalar.SlotArgs env Layouts.ResultVecE.byteSize regs m) (h2 : regs .x2 = top)
    (herr : R0 t claim none regs = none → ∀ R M, BRegs top regs R ∧ R .x10 = 18446744073709551615#64 ∧
      BaseM env ret top regs m M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 264, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, (HRegs env top regs R M ∧ BaseM env ret top regs m M) ∧ NRegs claim regs R ∧
      (∃ k tail t2, R0 t claim none regs = fin (bitsOf (regs .x12).toNat 0) ([k, claim + Model.sumRust tail] ++ tail)
        t2 ∧ R .x24 = (Model.limbs k).1 ∧ R .x23 = (Model.limbs k).2 ∧ TranscriptAt env M (regs .x11) t2 ∧
        TailAt env M (R .x21) (R .x26) tail) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 178, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (BRegs top regs R ∧ BaseM env ret top regs m M) ∧ NRegs claim regs R ∧
      (∃ k t1, Model.TM.nextScalar.run t = some (k, t1) ∧ R .x24 = (Model.limbs k).1 ∧
        R .x23 = (Model.limbs k).2 ∧ TranscriptAt env M (regs .x11) t1) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 158, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB⟩, hNR, k, t1, h1, h24, h23, hT⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hX : True → _ := fun _ => And.intro hT (slot_args (n := Layouts.ResultVecE.byteSize) (r := Tactic.rf (R .x0)
    (R .x1) (top + 18446744073709551440#64) (R .x3) (R .x4) (R .x5) (R .x6) (R .x7) (R .x8) (R .x9)
    (top + 18446744073709551464#64) (regs .x11) (R .x12) (R .x13) (R .x14) (R .x15) (R .x16) (R .x17) (R .x18)
    (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25) (R .x26) (R .x27) (R .x28) (R .x29) (R .x30)
    (R .x31)) hB hS h2 hlim (by decide) rfl rfl rfl)
  have hY : True → _ := fun _ => And.intro h1 (And.intro h24 (And.intro h23 hNR))
  clear hT h1 h24 h23
  rv_introT hR
  rv_symT hp stop [178, 264] with [hL, hlim] using [nsW hns t1]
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
    obtain ⟨h1, h24, h23, hNR⟩ := hY trivial
    have hq := hret1_31
  · cases hr : Model.TM.nextScalars (R .x20 + 18446744073709551614#64).toNat t1 with
    | none =>
      exact herr (ns2_none h1 (by rw [← hNR.2.2.1]; exact hr)) _ _ ⟨⟨rfl, rfl, rfl⟩, rfl, hB1⟩
    | some r =>
      have := (tail_of (nsQ_some hq hr).1).2
      rw [hc, show (18446744073709551615#64 : Word).toNat = 18446744073709551615 from rfl] at this
      omega
  · cases hr : Model.TM.nextScalars (R .x20 + 18446744073709551614#64).toNat t1 with
    | none =>
      exact absurd (nsQ_none hq hr) hc
    | some r =>
      have hq := nsQ_some hq hr
      exact hok _ _ ⟨⟨⟨⟨rfl, rfl, rfl⟩, hdrV_of_vecT (hret1_30 hc)⟩, hB1⟩, hNR, k, r.1, r.2,
        ns2_some h1 (by rw [← hNR.2.2.1]; exact hr), h24, h23, hq.2, (tail_of hq.1).1⟩

set_option rv_sym.heap true in
/-- `alloc(32)` (instruction 89; the panic on a null pointer refuted), `E::sum` over the tail with its value, the
    coefficients `[k, claim + sum(tail)]` into the block, the two headers into the frame, to `concat`'s call (114). -/
theorem b_asW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needE : Nat} (hnA : 176 + needA ≤ need) (hnE : 176 + needE ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hes : SumF env p L.sumCopiedIterE.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {claim : E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hS : NextScalar.SlotArgs env Layouts.ResultVecE.byteSize regs m)
    (h2 : regs .x2 = top)
    (hnext : ∀ R M, (CRegs top regs R ∧ BaseM env ret top regs m M ∧ Hdrs env top M) ∧ NRegs claim regs R ∧
      (∃ k tail t2, R0 t claim none regs =
        fin (bitsOf (regs .x12).toNat 0) ([k, claim + Model.sumRust tail] ++ tail) t2 ∧
        TranscriptAt env M (regs .x11) t2 ∧ ConcatVec.Holds M (top + 18446744073709551464#64)
          [k, claim + Model.sumRust tail] ∧ ConcatVec.Holds M (top + 18446744073709551488#64) tail) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 228, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (HRegs env top regs R M ∧ BaseM env ret top regs m M) ∧ NRegs claim regs R ∧
      (∃ k tail t2, R0 t claim none regs = fin (bitsOf (regs .x12).toNat 0) ([k, claim + Model.sumRust tail] ++ tail)
        t2 ∧ R .x24 = (Model.limbs k).1 ∧ R .x23 = (Model.limbs k).2 ∧ TranscriptAt env M (regs .x11) t2 ∧
        TailAt env M (R .x21) (R .x26) tail) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 178, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨hR, hV⟩, hB⟩, hNR, k, tail, t2, hrun, h24, h23, hT, hTl⟩
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hes' := sumW hes (R .x26) (tail.map Model.limbs)
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  have hge0 : 268435456 ≤ (env.next m).toNat := hW.next_ge
  have hhe := hW.heapEnd_le
  have hTl0 := hTl
  have hX : True → _ := fun _ => And.intro hrun (And.intro hT (And.intro hTl0 (And.intro hB
    (And.intro h24 (And.intro h23 hNR)))))
  clear hrun hT hTl0 h24 h23
  rv_introT hR
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hnM := hB.1.1.2.1
  have hY := PLift.up (And.intro hV hB)
  clear hV hB
  rv_symT hp stop [228] with [hL, hlim] using [hac, hes']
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
  have hn3 := hret3_14.1
  have hn1 := hret1_14.1
  have hnx0 : (env.next m).toNat ≤ env.heapEnd.toNat := by have := hB.1.1.1; omega
  have := hB.1.1.1
  have := hret1_16
  simp only [BitVec.toNat_ofNat] at hret1_18
  obtain ⟨hbV, hcV, hlV⟩ := hV
  obtain ⟨hrun, hT, hTl1, hB0, h24, h23, hNR⟩ := hX trivial
  have hq := hret3_16
  rw [sumQ] at hq
  simp only [Spec.Field.ESumCopied.Post] at hq
  have hlay := env.layout
  have hTr : TrB env m (regs .x11) t2 M M := ⟨TrW.refl hT, hn0, hB0.2.2.2⟩
  have hTr3 := trB_call (trB_call hTr hS h2 hlim hret1_14 hnM fun _ h => h.elim) hS h2 hlim hret3_14
    hret1_14.2.1 fun _ h => h.elim
  have hTl3 := tail_call (tail_call hTl1 hret1_14 hnM fun _ h => h.elim) hret3_14 hret1_14.2.1 fun _ h => h.elim
  have hta : top.toNat ≤ (regs .x11).toNat := by have := hS.1.1; rw [h2] at this; exact this
  have ha : (regs .x11).toNat + Layouts.Transcript.byteSize < 2 ^ 64 := hS.1.2
  have hqs := hS.2.2.1
  rw [h2] at hqs
  have hpq := trB_proof hTr3 hqs
  have hnx1 : (env.next M).toNat ≤ env.heapEnd.toNat := hnM
  have hb1 : (env.next M).toNat ≤ (r1 .x10).toNat := hret1_16
  have hbe : (r1 .x10).toNat + 32 ≤ env.heapEnd.toNat := by have := hret3_14.2.1; omega
  have hl1 : tail = [] ∨ env.Live M (R .x21) (Layouts.E.byteSize * tail.length) := hTl1.2.2
  have hx : Model.limbs k = (R .x24, R .x23) := by rw [h24, h23]
  have hy : Model.limbs (claim + Model.sumRust tail) = (r3 .x10 ^^^ R .x19, r3 .x11 ^^^ R .x18) := by
    rw [coef_none, hq.1, hq.2, hNR.1, hNR.2.1]
  refine hnext _ _ ⟨⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, ?_⟩, hNR, k, tail, t2, hrun, ?_, holds_first2 hx hy hbe hlim,
    holds_tail ?_ hlim⟩
  · exact (fun h => hdr_stores h.1 hC.tO hlim hW.top_le h16 hnx0 h.2.1 (by decide)
      ⟨hbV.mono (by rw [h.2.2]; omega), hcV, hlV⟩) (heap4 hB3 hC.tO hlim hge0 ⟨by omega, by omega, hret1_17⟩)
  · exact TrW.get (hdr6 (P := fun N => TrW env (regs .x11) t2 M N)
      (fun N c v h1 h3 h => trW_st h (by omega) hta hpq (StoreOk.frame hnx1 h1 h3))
      (blk4 (P := fun N => TrW env (regs .x11) t2 M N) (fun N c v hc h => trW_st h (by omega) hta hpq hc) hTr3.1
        hb1 hbe) hlim) ha
  · exact hdr6 (P := fun N => TailAt env N (R .x21) (R .x26) tail)
      (fun N c v h1 h3 h => tail_st h hl1 (StoreOk.frame (top := top) hnx1 h1 h3))
      (blk4 (P := fun N => TailAt env N (R .x21) (R .x26) tail) (top := top) (fun N c v hc h => tail_st h hl1 hc)
        hTl3 hb1 hbe) hlim

set_option rv_sym.heap true in
/-- `concat` of the two headers into the frame (instruction 115), the count less one, to the join (117), with
    the polynomial `[k, claim + sum(tail)] ++ tail` at `sp`. -/
theorem b_catW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 176 + needC ≤ need)
    (hcat : Runtime.ConcatVecEW.FnT env p L.concat.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {claim : E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hS : NextScalar.SlotArgs env Layouts.ResultVecE.byteSize regs m) (h2 : regs .x2 = top)
    (hnext : ∀ R M, (BRegs top regs R ∧ BaseM env ret top regs m M ∧
      VecT env M (top + 18446744073709551440#64) 16) ∧
      JW env t claim none regs m top (Model.grindingBitsRust (BitVec.ofNat 128 (R .x20 + R .x25).toNat)) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 234, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (CRegs top regs R ∧ BaseM env ret top regs m M ∧ Hdrs env top M) ∧ NRegs claim regs R ∧
      (∃ k tail t2, R0 t claim none regs =
        fin (bitsOf (regs .x12).toNat 0) ([k, claim + Model.sumRust tail] ++ tail) t2 ∧
        TranscriptAt env M (regs .x11) t2 ∧ ConcatVec.Holds M (top + 18446744073709551464#64)
          [k, claim + Model.sumRust tail] ∧ ConcatVec.Holds M (top + 18446744073709551488#64) tail) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 228, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hH⟩, hNR, k, tail, t2, hrun, hT, hx, hy⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hbits : bitsOf (regs .x12).toNat 0 =
      Model.grindingBitsRust (BitVec.ofNat 128 (R .x20 + 18446744073709551615#64 + R .x25).toNat) := by
    rw [hNR.2.2.1, hNR.2.2.2, num_word]; rfl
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
  rv_symT hp stop [234] with [hL, hlim] using [catW hcat [k, claim + Model.sumRust tail] tail]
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
    [k, claim + Model.sumRust tail] ++ tail, t2, hrun.trans (by rw [hbits]; rfl),
    tr_call hB0 hT hS h2 hlim hret1_14 fun a ha => by
      simp only [SretVecOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Vec.byteSize] at ha
      have e : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
      rw [e] at ha
      omega, polyAt_of hq hn0⟩

end Rv64mc.Proof.Transcript.SumcheckRoundPolyW
