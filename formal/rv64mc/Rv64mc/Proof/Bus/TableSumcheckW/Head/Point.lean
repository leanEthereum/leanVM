/-
  Rv64mc.Proof.Bus.TableSumcheckW.Head.Point

  `point = challenges.into_iter().rev().collect()` in `table_sumcheck`'s functional proof (instructions 65 to 141),
  `TableSumcheckT.Point`'s parts with values: the point's buffer and `reserve` (`pt1_okF`, to `S111F`: the challenges
  and the claim's limbs kept, the first at `sp + 8`, the second in `x18`), the spills (`pt2_okF`, the second limb to
  `sp`), the challenges copied in reverse (`l2F`: the first `j` elements of the challenges reversed at the point's
  buffer), to instruction 142 (`S142F`: the point, the claim, the transcript, the rest of the run `afterPoint`).

  A memory reached across these steps agrees with an earlier one at or above `top`, below a bound `lo` of the heap
  (the challenges, below the point's buffer), and at the claim's first limb (`Ag`).

  ## Main definitions

  * `Ag`, `S111F`, `L2F`, `S142F`

  ## Main results

  * `Ag.trans`, `Ag.set`, `Ag.set3`, `Ag.call`, `Ag.trF`, `Ag.elist`, `rs_afterF`, `rev_step`, `pt1_okF`, `l2F`,
    `pt2_okF`
-/

import Rv64mc.Proof.Bus.TableSumcheckW.Head.Ent

namespace Rv64mc.Proof.Bus.TableSumcheckW.Head

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.TableSumcheckT (Ctx BaseM tr Out KRegs F1 S65 S111 S142 L2 FW PointOk RsPost RsPre rs_seal
  rspre_of base_slot base_callF base_call slot_apart store2 rev_ne rev_x20 count_eq spill spill_ok)
open Rv64mc.Spec.Bus
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`X` agrees with `M`** at or above `top`, below `lo`, and at the claim's first limb (`sp + 8`). -/
def Ag (top : Word) (lo : Nat) (M X : MachineState) : Prop :=
  ∀ b : Word, top.toNat ≤ b.toNat ∨ b.toNat < lo ∨ b = top + 18446744073709551288#64 → X.getMem b = M.getMem b

theorem Ag.trans {top : Word} {lo : Nat} {M X Y : MachineState} (h1 : Ag top lo M X) (h2 : Ag top lo X Y) :
    Ag top lo M Y :=
  fun b hb => (h2 b hb).trans (h1 b hb)

/-- A store of the frame or the heap, at or above `lo`, below `top`, not at `sp + 8`. -/
theorem Ag.set {top : Word} {lo : Nat} {M : MachineState} {a v : Word} (hlo : lo ≤ a.toNat)
    (hhi : a.toNat + 8 ≤ top.toNat) (h8 : a ≠ top + 18446744073709551288#64) : Ag top lo M (M.setMem a v) :=
  fun b hb => MachineState.getMem_setMem_ne fun e => by
    subst e
    rcases hb with h | h | h
    · omega
    · omega
    · exact h8 h

/-- Three stores of the frame or the heap. -/
theorem Ag.set3 {top : Word} {lo : Nat} {M : MachineState} {a1 a2 a3 v1 v2 v3 : Word} (l1 : lo ≤ a1.toNat)
    (u1 : a1.toNat + 8 ≤ top.toNat) (l2 : lo ≤ a2.toNat) (u2 : a2.toNat + 8 ≤ top.toNat) (l3 : lo ≤ a3.toNat)
    (u3 : a3.toNat + 8 ≤ top.toNat) (e1 : a1 ≠ top + 18446744073709551288#64)
    (e2 : a2 ≠ top + 18446744073709551288#64) (e3 : a3 ≠ top + 18446744073709551288#64) :
    Ag top lo M (((M.setMem a1 v1).setMem a2 v2).setMem a3 v3) :=
  ((Ag.set l1 u1 e1).trans (Ag.set l2 u2 e2)).trans (Ag.set l3 u3 e3)

/-- **A call from `sp`** writing at most `out`, words of the frame below the slots other than `sp + 8`. -/
theorem Ag.call {env : Env} {top : Word} {lo : Nat} {M X : MachineState} {out : Word → Prop}
    (hf : env.Frame (top + 18446744073709551280#64) out M X) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (hk : ∀ a : Word, top + 18446744073709551280#64 ≤ a → ¬ out a → X.getMem a = M.getMem a)
    (hout : ∀ a, out a → env.stackLimit.toNat ≤ a.toNat ∧ a.toNat + 8 ≤ top.toNat ∧
      a ≠ top + 18446744073709551288#64)
    (hlo : lo ≤ (env.next M).toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) : Ag top lo M X := by
  have hl := env.layout
  have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  intro b hb
  rcases hb with h | h | h
  · exact hk b (Tactic.le_of_toNat (by omega)) fun ho => by have := hout b ho; omega
  · exact hf.getMem_below_next hnx (by omega) fun ho => by have := hout b ho; omega
  · subst h
    exact hk _ (Tactic.le_of_toNat (by rw [hsp]; tn)) fun ho => (hout _ ho).2.2 rfl

/-- **The transcript kept** across an agreement. -/
theorem Ag.trF {env : Env} {a : Arg} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {lo : Nat}
    {tc : Model.TState} (h : Ag top lo M X) (hA : PreA env a regs m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hT : TrF env a top m M tc) (hB : BaseM env ret top regs m X) :
    TrF env a top m X tc :=
  trF_keep hA hC hx2 hlim hT hB fun b hb => h b (.inl hb)

/-- **`E`s below `lo` kept** across an agreement. -/
theorem Ag.elist {top C : Word} {lo : Nat} {M X : MachineState} {es : List (Word × Word)} (h : Ag top lo M X)
    (he : EListAt M C es) (hc : es = [] ∨ C.toNat + 16 * es.length ≤ lo) : EListAt X C es := by
  refine he.keep fun b hb => h b (.inr (.inl ?_))
  unfold InRange at hb
  simp only [Layouts.E.byteSize] at hb
  rcases hc with hc | hc
  · subst hc; simp at hb; omega
  · omega

/-- Two frame words at different offsets are different. -/
theorem ne_off {top c d : Word} (h : c ≠ d) : top + c ≠ top + d := fun e => h ((BitVec.add_right_inj top).1 e)

/-- **`E`s of the heap kept by a store of the stack.** -/
theorem elist_set_stack {env : Env} {M : MachineState} {C a v : Word} {es : List E}
    (he : EListAt M C (es.map Model.limbs)) (hc : es = [] ∨ env.Live M C (16 * es.length))
    (ha : env.stackLimit.toNat ≤ a.toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    EListAt (M.setMem a v) C (es.map Model.limbs) := by
  have hl := env.layout
  rcases hc with hc | hc
  · subst hc; exact ⟨he.1, fun k hk => by simp at hk⟩
  · refine he.keep fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)
    unfold InRange at hb
    unfold Env.Live at hc
    simp only [List.length_map, Layouts.E.byteSize] at hb
    omega

/-- After `reserve` with values (instruction 111): `S111`; the challenges `ch` at `C` (`n` of them, below the point's
    buffer unless none), the claim's first limb at `sp + 8` and its second in `x18`, the transcript at `tc`, and the run
    from there `afterPoint` at the challenges reversed. -/
def S111F (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (C n : Word)
    (R : Reg → Word) (M : MachineState) : Prop :=
  S111 env ret top regs m C n R M ∧ ∃ (ch : List E) (claim : E) (tc : Model.TState),
    a.G = (afterPoint a.tables a.heights a.forms a.cps a.fps a.eqp claim ch.reverse).run tc ∧
    TrF env a top m M tc ∧ n.toNat = ch.length ∧ EListAt M C (ch.map Model.limbs) ∧
    (ch = [] ∨ C.toNat + 16 * ch.length ≤ (M.getMem (top + 18446744073709551432#64)).toNat) ∧
    M.getMem (top + 18446744073709551288#64) = (Model.limbs claim).1 ∧ R .x18 = (Model.limbs claim).2

/-- **After `reserve`** (`TableSumcheckT.rs_after`), the point's pointer kept. -/
theorem rs_afterF {env : Env} {ret top : Word} {regs : Reg → Word} {m M4 m3 : MachineState} {n P : Word}
    {r r3 : Reg → Word} (hC : Ctx env top regs m) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (hB : BaseM env ret top regs m M4) (hF : F1 top regs M4)
    (h78 : M4.getMem (top + 18446744073709551400#64) = regs .x13)
    (h88 : M4.getMem (top + 18446744073709551416#64) = regs .x14)
    (hc4 : M4.getMem (top + 18446744073709551424#64) = n) (hp4 : M4.getMem (top + 18446744073709551432#64) = P)
    (hl4 : M4.getMem (top + 18446744073709551440#64) = 0#64) (hPt : PointOk env m M4 P n)
    (hr10 : r .x10 = top + 18446744073709551424#64) (hr11 : r .x11 = n)
    (hf : env.Frame (top + 18446744073709551280#64) (GrowOut r M4) M4 m3) (hc : m3.code = M4.code)
    (hs : env.Static m3) (hpost : RsPost env r M4 r3 m3)
    (hk : ∀ a : Word, top + 18446744073709551280#64 ≤ a → ¬ GrowOut r M4 a → m3.getMem a = M4.getMem a) :
    BaseM env ret top regs m m3 ∧ F1 top regs m3 ∧
      m3.getMem (top + 18446744073709551400#64) = regs .x13 ∧
      m3.getMem (top + 18446744073709551416#64) = regs .x14 ∧
      m3.getMem (top + 18446744073709551440#64) = 0#64 ∧
      PointOk env m m3 (m3.getMem (top + 18446744073709551432#64)) n ∧
      m3.getMem (top + 18446744073709551432#64) = P := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := TableSumcheckT.rs_after hC hx2 hlim hB hF h78 h88 hc4 hp4 hl4 hPt hr10 hr11 hf
    hc hs hpost hk
  refine ⟨b1, b2, b3, b4, b5, b6, ?_⟩
  unfold RsPost at hpost
  obtain ⟨⟨-, hkeep, -⟩, -⟩ := hpost
  rw [hr10, hr11] at hkeep
  have hl0 : vecLen M4 (top + 18446744073709551424#64) = 0#64 := by
    rw [Runtime.VecHdrT.vecLen_eq]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hl4
  have hcn : vecCap M4 (top + 18446744073709551424#64) = n := by rw [Runtime.VecHdrT.vecCap_eq]; exact hc4
  obtain ⟨-, hpk⟩ := hkeep (by rw [hl0, hcn]; simp)
  simp only [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc, BitVec.reduceAdd] at hpk
  rw [hpk, hp4]

set_option hygiene false in
/-- A frame word read through the header's stores and the call before them (`rdw`), then `h`. -/
local macro "rd4" h:term : tactic => `(tactic| (
  simp (disch := decide) only [Transcript.getMem_setMem_off]
  rw [rdw _ (by tn)]
  simp (disch := decide) only [Transcript.getMem_setMem_off]
  exact $h))

set_option hygiene false in
/-- The point's buffer after `alloc` and the header's three stores. -/
local macro "alloc_pre" : tactic => `(tactic| (
    obtain ⟨hB1, rd1⟩ := base_callF hC b0 hlim hret1_14 hret1_19 hret1_15 (fun _ h => h.elim)
      (fun a ha _ => keep1_1 a ha) hx2
    have hb1 : BufT env m1 (M.getMem (top + 18446744073709551440#64)) (r1 .x10) 16 := by
      have := hW.next_ge
      rw [hsh] at hret1_18
      exact .inr ⟨by omega, by unfold Env.Live; omega, hret1_17⟩
    obtain ⟨b2, n2⟩ := base_slot (a := top + 18446744073709551424#64)
      (v := M.getMem (top + 18446744073709551440#64)) hC hB1 hlim (by tn) (by tn)
    obtain ⟨b3, n3⟩ := base_slot (a := top + 18446744073709551432#64) (v := r1 .x10) hC b2 hlim (by tn) (by tn)
    obtain ⟨b4, n4⟩ := base_slot (a := top + 18446744073709551440#64) (v := 0#64) hC b3 hlim (by tn) (by tn)))

set_option rv_sym.heap true in
/-- **The point's buffer and header with values** (instructions 65 to 110): to `reserve`'s return. -/
theorem pt1_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needR needH : Nat} (hnA : 336 + needA ≤ need) (hnR : 336 + needR ≤ need)
    (hnH : 336 + needH ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hA : PreA env a regs m) (hx2 : regs .x2 = top)
    (hok : ∀ C n R M, S111F env a ret top regs m C n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 222, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S65F env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, h8, h21, hV, h78, h88, hB, hF⟩, ch, cl, tc, hG, hTr, hlen, hEl, hLv, hc1, hc2⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hres' := rs_seal hres
  obtain ⟨hbuf, hlc, hcs⟩ := Layout.FormReprT.vecT_buf hV
  rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq] at hbuf
  rw [Runtime.VecHdrT.vecLen_eq] at hlc
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbuf hlc
  have hn16 : 16 * (M.getMem (top + 18446744073709551440#64)).toNat < 2 ^ 63 := by omega
  have hCw : (M.getMem (top + 18446744073709551440#64)).toNat = 0 ∨
      InWin env (M.getMem (top + 18446744073709551432#64)) (16 * (M.getMem (top + 18446744073709551440#64)).toNat) ∧
        (M.getMem (top + 18446744073709551432#64)).toNat % 8 = 0 := by
    have := hB.1.1.2.1
    rcases hbuf with h0 | ⟨h1, h2, h3⟩
    · exact .inl h0
    · unfold Env.Live at h2; exact .inr ⟨.inl ⟨h1, by omega⟩, h3⟩
  have hsh : ((M.getMem (top + 18446744073709551440#64)) <<< 4).toNat =
      16 * (M.getMem (top + 18446744073709551440#64)).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  rw [h8] at hEl hLv
  rw [h21] at hlen
  have hR' := And.intro hR (And.intro h8 h21)
  clear hR h8 h21 hbuf hlc hcs hV
  rv_introT hR'
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro h78 (And.intro h88
    (And.intro hTr (And.intro hEl (And.intro hLv (And.intro hc1 hc2))))))))
  clear hB hF h78 h88 hTr hEl hLv hc1 hc2
  rv_symT hp stop [222] with [hL, hlim, hsh, hn16] using [hal', hres', hhe]
  all_goals
    obtain ⟨hB, hF, h78, h88, hTr, hEl, hLv, hc1, hc2⟩ := hX.down
    obtain ⟨b0, n0⟩ := base_slot (a := top + 18446744073709551288#64)
      (v := M.getMem (top + 18446744073709551448#64)) hC hB hlim (by tn) (by tn)
    have hTr0 : TrF env a top m (M.setMem (top + 18446744073709551288#64)
        (M.getMem (top + 18446744073709551448#64))) tc :=
      trF_keep hA hC hx2 (by omega) hTr b0 fun b hb => above_set (by tn) hb
    have hEl0 : EListAt (M.setMem (top + 18446744073709551288#64) (M.getMem (top + 18446744073709551448#64)))
        (M.getMem (top + 18446744073709551432#64)) (ch.map Model.limbs) :=
      elist_set_stack hEl hLv (by tn) hnM
  · alloc_pre
    refine rspre_of (cap := M.getMem (top + 18446744073709551440#64)) (ptr := r1 .x10)
      (a := top + 18446744073709551424#64) (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hlim hW.top_le (by tn) (by tn)
      (by tn) ?_ ?_ ?_ (hb1.mono (by rw [n4, n3, n2])) (by omega) <;>
    simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
      MachineState.getMem_setMem_eq]
  · alloc_pre
    obtain ⟨f70, f58, f80⟩ := hF
    have rdw : ∀ c : Word, top.toNat - 336 ≤ (top + c).toNat → m1.getMem (top + c) =
        (M.setMem (top + 18446744073709551288#64) (M.getMem (top + 18446744073709551448#64))).getMem (top + c) :=
      fun c h => rd1 _ h id
    have hnx4 := b4.1.1.2.1
    rw [n4, n3, n2] at hnx4
    rw [hsh] at hret1_18
    obtain ⟨B3, F3, a78, a88, a0, pt, hpp⟩ := rs_afterF (n := M.getMem (top + 18446744073709551440#64))
      (P := r1 .x10) hC hx2 hlim b4 ⟨by rd4 f70, by rd4 f58, by rd4 f80⟩ (by rd4 h78) (by rd4 h88)
      (by simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq])
      (by simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq])
      (by simp only [MachineState.getMem_setMem_eq]) (.inr ⟨.inl ⟨by have := hW.next_ge; omega, by omega⟩, hret1_17,
        by omega, by rw [n4, n3, n2]; omega⟩)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hret3_14 hret3_17 hret3_15 hret3_16
      keep3_1
    have ag : Ag top (env.next M).toNat (M.setMem (top + 18446744073709551288#64)
        (M.getMem (top + 18446744073709551448#64))) m3 := by
      have hnx1 := hret1_14.1
      have hnx1' := hret1_14.2.1
      refine Ag.trans (X := ((m1.setMem (top + 18446744073709551424#64)
        (M.getMem (top + 18446744073709551440#64))).setMem
        (top + 18446744073709551432#64) (r1 .x10)).setMem (top + 18446744073709551440#64) 0#64)
        (Ag.trans (X := m1) (Ag.call hret1_14 hlim (fun a ha _ => keep1_1 a ha) (fun _ h => h.elim) (by rw [n0])
          (by rw [n0]; exact hnM)) (Ag.set3 (by tn) (by tn) (by tn) (by tn) (by tn) (by tn) (ne_off (by decide))
          (ne_off (by decide)) (ne_off (by decide))))
        (Ag.call hret3_14 hlim keep3_1 (fun a ha => ?_) (by rw [n4, n3, n2]; rw [n0] at hnx1; omega)
          (by rw [n4, n3, n2]; exact hnx4))
      simp only [GrowOut, Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, Lprog.updReg_apply, Tactic.rf,
        reduceCtorEq, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at ha
      rcases ha with rfl | rfl <;> exact ⟨by tn, by tn, ne_off (by decide)⟩
    have hcE : ch.map Model.limbs = [] ∨
        (M.getMem (top + 18446744073709551432#64)).toNat + 16 * (ch.map Model.limbs).length ≤ (env.next M).toNat := by
      rcases hLv with h | h
      · exact .inl (by rw [h]; rfl)
      · right; unfold Env.Live at h; simp only [List.length_map]; omega
    refine hok _ _ _ _ ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, B3, F3, a78, a88, a0, pt, hCw,
      hn16⟩, ch, cl, tc, hG, ag.trF hA hC hx2 (by omega) hTr0 B3, hlen, ag.elist hEl0 hcE, ?_, ?_, ?_⟩
    · simp only [Tactic.rf]
      rw [hpp]
      exact hLv.imp id fun h => by unfold Env.Live at h; omega
    · rw [ag _ (.inr (.inr rfl)), MachineState.getMem_setMem_eq, hc1]
    · simp only [Tactic.rf]; exact hc2
  · refine rspre_of (cap := 0#64) (ptr := 8#64)
      (a := top + 18446744073709551424#64) (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hlim hW.top_le (by tn) (by tn)
      (by tn) ?_ ?_ ?_ (.inl rfl) (by decide) <;>
    simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
      MachineState.getMem_setMem_eq]
  · have hz : M.getMem (top + 18446744073709551440#64) = 0#64 := by
      have e := congrArg BitVec.toNat hc
      rw [BitVec.toNat_add, hsh] at e
      exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
    obtain ⟨f70, f58, f80⟩ := hF
    obtain ⟨c2, n2⟩ := base_slot (a := top + 18446744073709551424#64) (v := 0#64) hC b0 hlim (by tn) (by tn)
    obtain ⟨c3, n3⟩ := base_slot (a := top + 18446744073709551432#64) (v := 8#64) hC c2 hlim (by tn) (by tn)
    obtain ⟨c4, n4⟩ := base_slot (a := top + 18446744073709551440#64) (v := 0#64) hC c3 hlim (by tn) (by tn)
    obtain ⟨B3, F3, a78, a88, a0, pt, hpp⟩ := rs_afterF (n := M.getMem (top + 18446744073709551440#64)) (P := 8#64)
      hC hx2 hlim c4
      ⟨by simp (disch := decide) only [Transcript.getMem_setMem_off]; exact f70,
        by simp (disch := decide) only [Transcript.getMem_setMem_off]; exact f58,
        by simp (disch := decide) only [Transcript.getMem_setMem_off]; exact f80⟩
      (by simp (disch := decide) only [Transcript.getMem_setMem_off]; exact h78)
      (by simp (disch := decide) only [Transcript.getMem_setMem_off]; exact h88)
      (by simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]; exact hz.symm)
      (by simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq])
      (by simp only [MachineState.getMem_setMem_eq])
      (.inl (by rw [hz]; rfl))
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hret4_14 hret4_17 hret4_15 hret4_16
      keep4_1
    have hch : ch = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen, hz]; rfl)
    have ag : Ag top (env.next M).toNat (M.setMem (top + 18446744073709551288#64)
        (M.getMem (top + 18446744073709551448#64))) m4 := by
      refine Ag.trans (X := (((M.setMem (top + 18446744073709551288#64)
        (M.getMem (top + 18446744073709551448#64))).setMem
        (top + 18446744073709551424#64) 0#64).setMem (top + 18446744073709551432#64) 8#64).setMem
        (top + 18446744073709551440#64) 0#64) (Ag.set3 (by tn) (by tn) (by tn) (by tn) (by tn) (by tn)
          (ne_off (by decide)) (ne_off (by decide)) (ne_off (by decide)))
        (Ag.call hret4_14 hlim keep4_1 (fun a ha => ?_) (by rw [n4, n3, n2, n0]) (by rw [n4, n3, n2, n0]; exact hnM))
      simp only [GrowOut, Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, Lprog.updReg_apply, Tactic.rf,
        reduceCtorEq, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at ha
      rcases ha with rfl | rfl <;> exact ⟨by tn, by tn, ne_off (by decide)⟩
    refine hok _ _ _ _ ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, B3, F3, a78, a88, a0, pt, hCw,
      hn16⟩, ch, cl, tc, hG, ag.trF hA hC hx2 (by omega) hTr0 B3, hlen,
      ag.elist hEl0 (.inl (by rw [hch]; rfl)), .inl hch, ?_, ?_⟩
    · rw [ag _ (.inr (.inr rfl)), MachineState.getMem_setMem_eq, hc1]
    · simp only [Tactic.rf]; exact hc2

/-- The reversal's loop head with values (instruction 133): `L2`; the challenges `ch` at `C` (`N` of them, below the
    point's buffer `P`), the first `j` elements of the challenges reversed at `P`, the claim, the transcript at `tc`,
    the run from there `afterPoint` at the challenges reversed. -/
def L2F (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N C : Word) (j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  L2 env ret top regs m P N C j R M ∧ ∃ (ch : List E) (claim : E) (tc : Model.TState),
    a.G = (afterPoint a.tables a.heights a.forms a.cps a.fps a.eqp claim ch.reverse).run tc ∧
    TrF env a top m M tc ∧ N.toNat = ch.length ∧ EListAt M C (ch.map Model.limbs) ∧
    C.toNat + 16 * ch.length ≤ P.toNat ∧ EListAt M P ((ch.reverse.take j).map Model.limbs) ∧ ClaimF top M claim

/-- Instruction 142 with values: `S142`; the point `pt` at `(P, N)`, the claim, the transcript at `tc`, and the run
    from there `afterPoint` at `pt`. -/
def S142F (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N : Word)
    (R : Reg → Word) (M : MachineState) : Prop :=
  S142 env ret top regs m P N R M ∧ ∃ (pt : List E) (claim : E) (tc : Model.TState),
    a.G = (afterPoint a.tables a.heights a.forms a.cps a.fps a.eqp claim pt).run tc ∧
    TrF env a top m M tc ∧ ClaimF top M claim ∧ SliceArgs EListAt M P N (pt.map Model.limbs)

/-- **One challenge copied**: the element `N - 1 - j` of the challenges, the `j`-th of the reversed, appended at the
    point's buffer. -/
theorem rev_step {M : MachineState} {C P x20 x10 : Word} {ch : List E} {j : Nat}
    (hC : EListAt M C (ch.map Model.limbs)) (hP : EListAt M P ((ch.reverse.take j).map Model.limbs))
    (hj : j < ch.length) (h20 : x20.toNat + 8 = C.toNat + 16 * (ch.length - j))
    (h10 : x10.toNat = P.toNat + 8 + 16 * j) (hlt : P.toNat + 16 * ch.length < 2 ^ 64) :
    EListAt ((M.setMem (x10 + 18446744073709551608#64) (M.getMem (x20 + 18446744073709551608#64))).setMem x10
      (M.getMem x20)) P ((ch.reverse.take (j + 1)).map Model.limbs) := by
  have hi : ch.length - 1 - j < ch.length := by omega
  obtain ⟨e1, e2⟩ := Multilinear.MultilinearEvalEW.elist_get hC hi (x := x20 + 18446744073709551608#64) (y := x20)
    (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by omega)
  have hjr : j < ch.reverse.length := by simpa using hj
  have hv : ch.getD (ch.length - 1 - j) 0 = ch.reverse[j] := by
    rw [List.getElem_reverse, List.getD_eq_getElem _ _ hi]
  rw [e1, e2, hv, ← List.take_concat_get hjr, List.concat_eq_append]
  have hl : (ch.reverse.take j).length = j := by simp only [List.length_take, List.length_reverse]; omega
  exact Multilinear.MultilinearEvalEW.elist_snoc2 hP (by rw [hl]; omega) (by rw [hl]; omega)

/-- The reversal's exit: the source cursor at the challenges' base after the last one. -/
theorem rev_end {x20 C : Word} {N j : Nat} (h20 : x20.toNat + 8 = C.toNat + 16 * (N - j)) (hj : j < N)
    (hC8 : 8 ≤ C.toNat) (he : x20 + 18446744073709551600#64 = C + 18446744073709551608#64) : j + 1 = N := by
  have e := congrArg BitVec.toNat he
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat] at e
  omega

set_option rv_sym.heap true in
/-- **The reversal's loop with values**, from its head: one challenge copied, back to the head or on to
    instruction 142. -/
theorem l2F (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (hA : PreA env a regs m)
    (hx2 : regs .x2 = top) {P N C : Word}
    (hok : ∀ R M, S142F env a ret top regs m P N R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 284, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ j, k = N.toNat - j ∧ L2F env a ret top regs m P N C j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 266, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => ∃ j, k = N.toNat - j ∧ L2F env a ret top regs m P N C j R M)
    fun k R M ⟨j, hk, hI, ch, cl, tc, hG, hTr, hN, hEC, hCP, hEP, hCl⟩ ih => ?_
  obtain ⟨hR, h10, h20, hj, hB, hF, hPw, hPa, hP1, hP2, hCw, hCa⟩ := hI
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hlP := hPw.lt
  have hlC := hCw.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hnM := hB.1.1.2.1
  rw [hN] at h20 hj hP2 hlP
  have hst := rev_step hEC hEP hj h20 h10 hlP
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hTr (And.intro hEC (And.intro hCl hst)))))
  clear hB hF hTr hEC hCl hst hEP
  rv_introT hR
  rv_symT hp stop [266, 284] with [hlim]
  all_goals
    obtain ⟨hB, hF, hTr, hEC, hCl, hst⟩ := hX.down
    have hx8 : (R .x10 + 18446744073709551608#64).toNat = P.toNat + 16 * j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨b2, F2, n2⟩ := store2 (v := M.getMem (R .x20 + 18446744073709551608#64)) (w := M.getMem (R .x20))
      hC hB hF hlim (a := R .x10 + 18446744073709551608#64) (b := R .x10) (by omega) (by omega) (by omega)
    have hCge : 8 ≤ C.toNat := by unfold InWin at hCw; omega
    have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
    have ag : Ag top P.toNat M ((M.setMem (R .x10 + 18446744073709551608#64)
        (M.getMem (R .x20 + 18446744073709551608#64))).setMem (R .x10) (M.getMem (R .x20))) :=
      (Ag.set (by omega) (by omega) (Tactic.ne_of_toNat (by rw [hx8]; tn))).trans
        (Ag.set (by omega) (by omega) (Tactic.ne_of_toNat (by tn)))
    have hCl' : ClaimF top ((M.setMem (R .x10 + 18446744073709551608#64)
        (M.getMem (R .x20 + 18446744073709551608#64))).setMem (R .x10) (M.getMem (R .x20))) cl :=
      ⟨(ag _ (.inr (.inr rfl))).trans hCl.1, by
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hsp]; omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hsp, hx8]; omega))]
        exact hCl.2⟩
    have hTr' := ag.trF hA hC hx2 (by omega) hTr b2
    have hEC' := ag.elist hEC (.inr (by simp only [List.length_map]; omega))
  · have hj1 := rev_ne h20 hj hCge hc
    refine ih (k - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨⟨⟨rfl, rfl, rfl⟩, ?_, by rw [hN]; exact rev_x20 h20 hj1,
      by rw [hN]; exact hj1,
      b2, F2, hPw, hPa, hP1, by rw [n2]; rw [hN]; exact hP2, hCw, hCa⟩, ch, cl, tc, hG, hTr', hN, hEC', hCP, hst, hCl'⟩⟩
    simp only [Tactic.rf]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · have hjN : j + 1 = ch.length := rev_end h20 hj hCge hc
    rw [hjN, List.take_of_length_le (by simp)] at hst
    refine hok _ _ ⟨⟨⟨rfl, rfl⟩, b2, F2, .inr ⟨hPw, hPa, hP1, by rw [n2]; rw [hN]; exact hP2⟩⟩, ch.reverse, cl, tc,
      hG, hTr', hCl', ⟨?_, hst⟩⟩
    rw [List.length_map, List.length_reverse, ← hN, BitVec.ofNat_toNat, BitVec.setWidth_eq]

set_option rv_sym.heap true in
/-- **The spills and the reversal's set-up with values** (instructions 111 to 132, or 141): to the loop's head
    (instruction 133) or, with no challenges, to instruction 142. -/
theorem pt2_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (hA : PreA env a regs m)
    (hx2 : regs .x2 = top) {C n : Word}
    (hloop : ∀ P R M, L2F env a ret top regs m P n C 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 266, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ P R M, S142F env a ret top regs m P n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 284, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S111F env a ret top regs m C n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 222, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hF, h78, h88, ha0, hPt, hCw, hn16⟩, ch, cl, tc, hG, hTr, hN, hEC, hCP, hc1, hc2⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  rv_introT hR
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro h78 (And.intro h88 (And.intro hPt
    (And.intro hTr (And.intro hEC (And.intro hCP (And.intro hc1 hc2)))))))))
  clear hB hF h78 h88 hPt hTr hEC hCP hc1 hc2
  rv_symT hp stop [266, 284] with [hlim]
  all_goals
    obtain ⟨hB, hF, h78, h88, hPt, hTr, hEC, hCP, hc1, hc2⟩ := hX.down
    have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
    have ag : ∀ N : Word, Ag top (env.next M).toNat M
        (spill M top regs (M.getMem (top + 18446744073709551432#64)) (R .x18) N) := fun N => by
      have hs : ∀ c : Word, c ∈ [18446744073709551352#64, 18446744073709551344#64, 18446744073709551336#64,
          18446744073709551328#64, 18446744073709551304#64, 18446744073709551296#64, 18446744073709551320#64,
          18446744073709551312#64, 18446744073709551280#64, 18446744073709551376#64] →
          ∀ X : MachineState, ∀ v : Word, Ag top (env.next M).toNat X (X.setMem (top + c) v) := by
        intro c hc X v
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact Ag.set (by tn) (by tn) (ne_off (by decide))
      unfold spill
      exact (((((((((hs _ (by simp) _ _).trans (hs _ (by simp) _ _)).trans (hs _ (by simp) _ _)).trans
        (hs _ (by simp) _ _)).trans (hs _ (by simp) _ _)).trans (hs _ (by simp) _ _)).trans
        (hs _ (by simp) _ _)).trans (hs _ (by simp) _ _)).trans (hs _ (by simp) _ _)).trans (hs _ (by simp) _ _)
    have hsp0 : ∀ N : Word, (spill M top regs (M.getMem (top + 18446744073709551432#64)) (R .x18) N).getMem
        (top + 18446744073709551280#64) = (Model.limbs cl).2 := fun N => by
      unfold spill
      rw [Transcript.getMem_setMem_off (by decide), MachineState.getMem_setMem_eq]
      exact hc2
  · subst hc
    have hch : ch = [] := List.eq_nil_of_length_eq_zero (by rw [← hN]; rfl)
    subst hch
    rw [ha0]
    obtain ⟨b, F, nx⟩ := spill_ok (P := M.getMem (top + 18446744073709551432#64)) (y := R .x18) (N := 0#64)
      hC hB hF h78 h88 hlim
    refine hok _ _ (spill M top regs (M.getMem (top + 18446744073709551432#64)) (R .x18) 0#64)
      ⟨⟨⟨?_, ?_⟩, b, F, .inl (by decide)⟩, [], cl, tc, hG, (ag 0#64).trF hA hC hx2 (by omega) hTr b,
        ⟨(ag _ _ (.inr (.inr rfl))).trans hc1, hsp0 _⟩, rfl, by simpa using (BitVec.isLt _), fun k hk => by
          simp at hk⟩ <;> simp only [Tactic.rf]
  · have hn1 : n.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    rw [ha0, count_eq hn1 hn16]
    obtain ⟨b, F, nx⟩ := spill_ok (P := M.getMem (top + 18446744073709551432#64)) (y := R .x18) (N := n)
      hC hB hF h78 h88 hlim
    have hCP' : C.toNat + 16 * ch.length ≤ (M.getMem (top + 18446744073709551432#64)).toNat :=
      hCP.resolve_left fun h => hn1 (by rw [hN, h]; rfl)
    obtain h0 | ⟨hPw, hPa, hP1, hP2⟩ := hPt
    · exact absurd h0 hn1
    obtain h0 | ⟨hCw', hCa⟩ := hCw
    · exact absurd h0 hn1
    have hsh : (n <<< 4).toNat = 16 * n.toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
    have hlP := hPw.lt
    have hlC := hCw'.lt
    have hC8 : 8 ≤ C.toNat := by unfold InWin at hCw'; omega
    have hE' := (ag n).elist hEC (.inr (by simp only [List.length_map]; omega))
    refine hloop _ _ (spill M top regs (M.getMem (top + 18446744073709551432#64)) (R .x18) n)
      ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, by omega, b, F, hPw, hPa, hP1, by rw [nx]; exact hP2, hCw', hCa⟩, ch, cl, tc, hG,
        (ag n).trF hA hC hx2 (by omega) hTr b, hN, hE', hCP', ⟨by simpa using (BitVec.isLt _), fun k hk => by
          simp at hk⟩, ⟨(ag _ _ (.inr (.inr rfl))).trans hc1, hsp0 _⟩⟩
    all_goals simp only [Tactic.rf]
    · have z : (0#64 : Word) <<< 4 = 0#64 := rfl
      rw [z, BitVec.zero_add, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [BitVec.toNat_add, hsh, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

end Rv64mc.Proof.Bus.TableSumcheckW.Head

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Head.pt1_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Head.pt1_okF

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Head.l2F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Head.l2F

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Head.pt2_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Head.pt2_okF
