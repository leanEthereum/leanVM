/-
  Rv64mc.Proof.Bus.TableSumcheckB.Point

  `point = challenges.into_iter().rev().collect()` in `table_sumcheck`'s proof with no abort (`TableSumcheckT.Point`'s,
  instructions 65 to 141): the buffer (`alloc(16 n)` within `16 n + 7`, or dangling when `n = 0`), `reserve` (within
  `48 n + 135`: the capacity `n`, the length `0`), the spills, then the challenges copied in reverse (`l2B`), to
  instruction 142 (`S142B`). The challenges' count `n` is the point's length, at most the equality point's (`NX`),
  so `NEXT` stays within `c4`; the capacity check before `alloc` passes (`16 n < 2^63`) and `alloc` returns a block
  at or above `NEXT`, never null, so neither reaches `handle_error`. Nothing written reaches the transcript's ground
  tag (`tag_set`, `tag_call`).

  ## Main definitions

  * `RsPreB`, `RsPostB`, `S111B`, `L2B`

  ## Main results

  * `tag_set`, `tag_call`, `rs_sealB`, `rspre_ofB`, `rsPost_ofB`, `l2B`, `pt1_okB`, `pt2_okB`, `pt_okB`
-/

import Rv64mc.Proof.Bus.TableSumcheckB.Ent

namespace Rv64mc.Proof.Bus.TableSumcheckB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Bus.TableSumcheckT
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ### The ground tag -/

/-- **The tag kept by a store below `top`** (the frame, or what the function allocated). -/
theorem tag_set {env : Env} {top : Word} {regs : Reg → Word} {m M : MachineState} {a v : Word}
    (hC : Ctx env top regs m) (hg : Ground M (tr m top) false) (ha : a.toNat < top.toNat) :
    Ground (M.setMem a v) (tr m top) false := by
  have := hC.hT
  unfold Ground at hg ⊢
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  exact hg

/-- **The tag kept by a call** writing, besides what `Frame` keeps, only below `top`. -/
theorem tag_call {env : Env} {top : Word} {regs : Reg → Word} {m M X : MachineState} {out' : Word → Prop}
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (hout : ∀ a, out' a → a.toNat < top.toNat)
    (hk : ∀ a : Word, top + 18446744073709551280#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a)
    (hg : Ground M (tr m top) false) : Ground X (tr m top) false := by
  have := hC.hT
  have e : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  unfold Ground at hg ⊢
  rw [hk _ (Tactic.le_of_toNat (by omega)) fun h => by have := hout _ h; omega]
  exact hg

/-! ### `reserve` -/

/-- `Vec<E>::reserve`'s precondition with no abort, sealed. -/
@[irreducible] def RsPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Runtime.ReserveB.ReservePreB env 8 16 regs m

/-- `Vec<E>::reserve`'s postcondition with no abort and its heap use, sealed. -/
@[irreducible] def RsPostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Runtime.ReserveB.ReservePostB env 16 regs m r' m' ∧
    (env.next m').toNat ≤ (env.next m).toNat + Runtime.ReserveB.reserveBudget 16 regs m

/-- `Vec<E>::reserve`'s second contract, sealed. -/
theorem rs_sealB {env : Env} {p : Lprog (Op Reg) Reg} {j n : Nat} (h : RsW env p j n) :
    HoldsT env p j n (RsPreB env) (RsPostB env) GrowOut := by
  unfold RsPreB RsPostB; exact h

/-- **`reserve`'s precondition with no abort** for a header in the frame below the slots, of capacity `cap` and
    length `0`, reserving at most `cap`. -/
theorem rspre_ofB {env : Env} {M : MachineState} {top a cap ptr : Word} {r : Reg → Word}
    (h2 : r .x2 = top + 18446744073709551280#64) (h10 : r .x10 = a)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (h1 : top.toNat - 336 ≤ a.toNat) (h3 : a.toNat + 136 ≤ top.toNat) (hal : a.toNat % 8 = 0)
    (hc : M.getMem a = cap) (hp : M.getMem (a + 8#64) = ptr) (hl : M.getMem (a + 16#64) = 0#64)
    (hb : BufT env M cap ptr 16) (hcs : cap.toNat * 16 < 2 ^ 63) (h11 : (r .x11).toNat ≤ cap.toNat)
    (hfit : (env.next M).toNat + (48 * cap.toNat + 135) ≤ env.heapEnd.toNat) : RsPreB env r M := by
  have h := rspre_of h2 h10 hlim htop h1 h3 hal hc hp hl hb hcs
  have hE := env.layout
  unfold RsPre at h
  unfold RsPreB Runtime.ReserveB.ReservePreB Fits Runtime.ReserveB.reserveBudget
  have hlen : vecLen M (r .x10) = 0#64 := by rw [h10]; exact hl
  have hcap : vecCap M (r .x10) = cap := by rw [h10, Runtime.VecHdrT.vecCap_eq, hc]
  rw [hlen, hcap]
  have z : (0#64 : Word).toNat = 0 := rfl
  rw [z]
  exact ⟨h.1, h.2, by omega, by omega⟩

/-- **`reserve`'s postcondition** as `TableSumcheckT.rs_after` takes it, and its heap use. -/
theorem rsPost_ofB {env : Env} {r r' : Reg → Word} {M m' : MachineState} (h : RsPostB env r M r' m') :
    RsPost env r M r' m' ∧
      (env.next m').toNat ≤ (env.next M).toNat + Runtime.ReserveB.reserveBudget 16 r M := by
  unfold RsPostB at h
  unfold RsPost
  exact ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩

/-! ### The point's buffer -/

/-- The room for `c4` from the entry's fit. -/
theorem fit_c4E {env : Env} {top : Word} {regs : Reg → Word} {m : MachineState} (hCB : CtxB env top regs m)
    (hx2 : regs .x2 = top) : (env.next m).toNat + c4 (eqN regs m) ≤ env.heapEnd.toNat := by
  have h := hCB.fit
  have : c4 (m.getMem top).toNat ≤ ts (m.getMem top).toNat (nT regs) (nF regs) := by
    obtain ⟨-, -, -, h4, -, h6, -, -⟩ := ts_vals (m.getMem top).toNat (nT regs) (nF regs)
    have : c6 (m.getMem top).toNat (nT regs) ≤ ts (m.getMem top).toNat (nT regs) (nF regs) := by unfold ts cR; omega
    omega
  show (env.next m).toNat + c4 (m.getMem (regs .x2)).toNat ≤ _
  rw [hx2]; omega

/-- `c4` in closed form beside `c2`. -/
theorem c4_eq (e : Nat) : c4 e = c2 e + (16 * e + 7) + (48 * e + 135) := rfl

/-- `reserve`'s write set on the point's header (`sp + 0x90`) lies below `top`. -/
theorem grow_lt {r : Reg → Word} {M : MachineState} {top a : Word} (hr10 : r .x10 = top + 18446744073709551424#64)
    (hlim : 336 ≤ top.toNat) (ha : GrowOut r M a) : a.toNat < top.toNat := by
  have e90 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by tn
  have e98 : (top + 18446744073709551424#64 + 8#64).toNat = top.toNat - 184 := by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; tn
  simp only [GrowOut, Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, hr10] at ha
  rcases ha with h | h <;> rw [h] <;> omega

/-- `reserve`'s budget on the point's header: capacity `n`, length `0`, `n` more. -/
theorem rs_budget {r : Reg → Word} {M4 : MachineState} {top n : Word} (hr10 : r .x10 = top + 18446744073709551424#64)
    (hr11 : r .x11 = n) (hc4 : M4.getMem (top + 18446744073709551424#64) = n)
    (hl4 : M4.getMem (top + 18446744073709551440#64) = 0#64) :
    Runtime.ReserveB.reserveBudget 16 r M4 = 48 * n.toNat + 135 := by
  unfold Runtime.ReserveB.reserveBudget
  have hlen : vecLen M4 (r .x10) = 0#64 := by
    rw [hr10, Runtime.VecHdrT.vecLen_eq]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hl4
  have hcap : vecCap M4 (r .x10) = n := by rw [hr10, Runtime.VecHdrT.vecCap_eq]; exact hc4
  have z : (0#64 : Word).toNat = 0 := rfl
  rw [hlen, hcap, hr11, z]
  omega

/-- `NEXT` after `reserve` on the point's header. -/
theorem rs_next {env : Env} {r : Reg → Word} {M4 m' : MachineState} {top n : Word}
    (h : (env.next m').toNat ≤ (env.next M4).toNat + Runtime.ReserveB.reserveBudget 16 r M4)
    (hr10 : r .x10 = top + 18446744073709551424#64) (hr11 : r .x11 = n)
    (hc4 : M4.getMem (top + 18446744073709551424#64) = n) (hl4 : M4.getMem (top + 18446744073709551440#64) = 0#64) :
    (env.next m').toNat ≤ (env.next M4).toNat + (48 * n.toNat + 135) := by
  rw [rs_budget hr10 hr11 hc4 hl4] at h; exact h

/-- After `reserve` with no abort (instruction 111): `S111`, `TX` within `c4`, the challenges' count `NX`. -/
def S111B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (C n : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  S111 env ret top regs m C n R M ∧ TX env top m (c4 (eqN regs m)) M ∧ NX regs m n.toNat

set_option hygiene false in
/-- A frame word read through the header's stores and the call before them (`rdw`), then `h`. -/
local macro "rd4" h:term : tactic => `(tactic| (
  simp (disch := decide) only [Transcript.getMem_setMem_off]
  rw [rdw _ (by tn)]
  simp (disch := decide) only [Transcript.getMem_setMem_off]
  exact $h))

set_option hygiene false in
/-- The point's buffer after `alloc` and the header's three stores (`TableSumcheckT.Point`'s `alloc_pre`), the tag
    kept. -/
local macro "alloc_preB" : tactic => `(tactic| (
    obtain ⟨hB1, rd1⟩ := base_callF hC b0 hlim hret1_14 hret1_20 hret1_15 (fun _ h => h.elim)
      (fun a ha _ => keep1_1 a ha) hx2
    have g1 := tag_call (out' := fun _ => False) hC hlim (fun _ h => h.elim) (fun a ha _ => keep1_1 a ha) g0
    have hb1 : BufT env m1 (M.getMem (top + 18446744073709551440#64)) (r1 .x10) 16 := by
      have := hW.next_ge
      rw [hsh] at hret1_18
      exact .inr ⟨by omega, by unfold Env.Live; omega, hret1_17⟩
    obtain ⟨b2, n2⟩ := base_slot (a := top + 18446744073709551424#64)
      (v := M.getMem (top + 18446744073709551440#64)) hC hB1 hlim (by tn) (by tn)
    obtain ⟨b3, n3⟩ := base_slot (a := top + 18446744073709551432#64) (v := r1 .x10) hC b2 hlim (by tn) (by tn)
    obtain ⟨b4, n4⟩ := base_slot (a := top + 18446744073709551440#64) (v := 0#64) hC b3 hlim (by tn) (by tn)
    have g4 := tag_set (a := top + 18446744073709551440#64) (v := 0#64) hC (tag_set
      (a := top + 18446744073709551432#64) (v := r1 .x10) hC (tag_set (a := top + 18446744073709551424#64)
        (v := M.getMem (top + 18446744073709551440#64)) hC g1 (by tn)) (by tn)) (by tn)
    have hN1 := hret1_19
    unfold Runtime.AllocB.allocBudget at hN1
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hN1
    rw [hsh] at hN1))

set_option rv_sym.heap true in
/-- **The point's buffer and header with no abort** (instructions 65 to 110): to `reserve`'s return. -/
theorem pt1_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needR : Nat} (hnA : 336 + needA ≤ need) (hnR : 336 + needR ≤ need)
    (hal : AlW env p L.alloc.idx needA) (hres : RsW env p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top)
    (hok : ∀ C n R M, S111B env ret top regs m C n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 222, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S65B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, h8, h21, hV, h78, h88, hB, hF⟩, hTX, hNX⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hres' := rs_sealB hres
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
  rw [h21] at hNX
  have hfit := fit_c4E hCB hx2
  have hne := hNX.2
  have hR' := And.intro hR (And.intro h8 h21)
  clear hR h8 h21 hbuf hlc hcs hV
  rv_introT hR'
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro h78 (And.intro h88 (And.intro hTX hNX)))))
  clear hB hF h78 h88 hTX hNX
  rv_symT hp stop [222, 138, 434] with [hL, hlim, hsh, hn16] using [hal, hres']
  all_goals
    obtain ⟨hB, hF, h78, h88, hTX, hNX⟩ := hX.down
    obtain ⟨b0, n0⟩ := base_slot (a := top + 18446744073709551288#64)
      (v := M.getMem (top + 18446744073709551448#64)) hC hB hlim (by tn) (by tn)
    have g0 := tag_set (a := top + 18446744073709551288#64) (v := M.getMem (top + 18446744073709551448#64)) hC
      hTX.1 (by tn)
    have hc4 := c4_eq (eqN regs m)
    have hN0 := hTX.2
  · unfold Runtime.AllocB.allocBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [hsh]; omega
  · exfalso
    have h0 := congrArg BitVec.toNat hc
    have z : (0#64 : Word).toNat = 0 := rfl
    have := hW.next_ge
    rw [z] at h0
    omega
  · alloc_preB
    refine rspre_ofB (cap := M.getMem (top + 18446744073709551440#64)) (ptr := r1 .x10)
      (a := top + 18446744073709551424#64) (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hlim hW.top_le (by tn) (by tn)
      (by tn) ?_ ?_ ?_ (hb1.mono (by rw [n4, n3, n2])) (by omega)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact Nat.le_refl _)
      (by rw [n4, n3, n2]; omega) <;>
    simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
      MachineState.getMem_setMem_eq]
  · alloc_preB
    obtain ⟨f70, f58, f80⟩ := hF
    have rdw : ∀ c : Word, top.toNat - 336 ≤ (top + c).toNat → m1.getMem (top + c) =
        (M.setMem (top + 18446744073709551288#64) (M.getMem (top + 18446744073709551448#64))).getMem (top + c) :=
      fun c h => rd1 _ h id
    have hnx4 := b4.1.1.2.1
    rw [n4, n3, n2] at hnx4
    rw [hsh] at hret1_18
    obtain ⟨hpost, hN2⟩ := rsPost_ofB hret2_16
    have hr10 : (updReg (Tactic.rf (r1 .x0) L.s4.hi (top + 18446744073709551280#64) (r1 .x3) (r1 .x4) (r1 .x5)
        (r1 .x6) (r1 .x7) (M.getMem (top + 18446744073709551432#64)) (regs .x10) (top + 18446744073709551424#64)
        (M.getMem (top + 18446744073709551440#64)) (r1 .x12) (r1 .x13) (r1 .x14) (r1 .x15) (r1 .x16) (r1 .x17)
        (M.getMem (top + 18446744073709551456#64)) (regs .x28) (M.getMem (top + 18446744073709551440#64) <<< 4)
        (M.getMem (top + 18446744073709551440#64)) (regs .x30) (regs .x29) (regs .x17) (regs .x15) (regs .x11)
        (regs .x12) (r1 .x28) (r1 .x29) (r1 .x30) (r1 .x31)) .x1 (L.base + 444#64)) .x10 =
        top + 18446744073709551424#64 := by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    have hr11 : (updReg (Tactic.rf (r1 .x0) L.s4.hi (top + 18446744073709551280#64) (r1 .x3) (r1 .x4) (r1 .x5)
        (r1 .x6) (r1 .x7) (M.getMem (top + 18446744073709551432#64)) (regs .x10) (top + 18446744073709551424#64)
        (M.getMem (top + 18446744073709551440#64)) (r1 .x12) (r1 .x13) (r1 .x14) (r1 .x15) (r1 .x16) (r1 .x17)
        (M.getMem (top + 18446744073709551456#64)) (regs .x28) (M.getMem (top + 18446744073709551440#64) <<< 4)
        (M.getMem (top + 18446744073709551440#64)) (regs .x30) (regs .x29) (regs .x17) (regs .x15) (regs .x11)
        (regs .x12) (r1 .x28) (r1 .x29) (r1 .x30) (r1 .x31)) .x1 (L.base + 444#64)) .x11 =
        M.getMem (top + 18446744073709551440#64) := by
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    have hc4' : ((((m1.setMem (top + 18446744073709551424#64) (M.getMem (top + 18446744073709551440#64))).setMem
        (top + 18446744073709551432#64) (r1 .x10)).setMem (top + 18446744073709551440#64) 0#64).getMem
        (top + 18446744073709551424#64)) = M.getMem (top + 18446744073709551440#64) := by
      simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    have hl4 : ((((m1.setMem (top + 18446744073709551424#64) (M.getMem (top + 18446744073709551440#64))).setMem
        (top + 18446744073709551432#64) (r1 .x10)).setMem (top + 18446744073709551440#64) 0#64).getMem
        (top + 18446744073709551440#64)) = 0#64 := by simp only [MachineState.getMem_setMem_eq]
    rw [rs_budget hr10 hr11 hc4' hl4, n4, n3, n2] at hN2
    have g2 := tag_call hC hlim (fun a ha => grow_lt hr10 (by omega) ha) keep2_1 g4
    obtain ⟨B3, F3, a78, a88, a0, pt⟩ := rs_after (n := M.getMem (top + 18446744073709551440#64)) (P := r1 .x10)
      hC hx2 hlim b4 ⟨by rd4 f70, by rd4 f58, by rd4 f80⟩ (by rd4 h78) (by rd4 h88) hc4'
      (by simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]) hl4
      (.inr ⟨.inl ⟨by have := hW.next_ge; omega, by omega⟩, hret1_17, by omega, by rw [n4, n3, n2]; omega⟩)
      hr10 hr11 hret2_14 hret2_17 hret2_15 hpost keep2_1
    exact hok _ _ _ _ ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, B3, F3, a78, a88, a0, pt, hCw,
      hn16⟩, ⟨g2, by omega⟩, hNX⟩
  pick_goal 3
  · exfalso
    have h1 := BitVec.lt_def.1 hc
    rw [hsh] at h1
    have z : (9223372036854775800#64 : Word).toNat = 9223372036854775800 := rfl
    rw [z] at h1
    omega
  all_goals
    have hz : M.getMem (top + 18446744073709551440#64) = 0#64 := by
      have e := congrArg BitVec.toNat hc
      rw [BitVec.toNat_add, hsh] at e
      exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
    obtain ⟨c2', n2⟩ := base_slot (a := top + 18446744073709551424#64) (v := 0#64) hC b0 hlim (by tn) (by tn)
    obtain ⟨c3', n3⟩ := base_slot (a := top + 18446744073709551432#64) (v := 8#64) hC c2' hlim (by tn) (by tn)
    obtain ⟨c4', n4⟩ := base_slot (a := top + 18446744073709551440#64) (v := 0#64) hC c3' hlim (by tn) (by tn)
    have hn0 : (M.getMem (top + 18446744073709551440#64)).toNat = 0 := by rw [hz]; rfl
  · refine rspre_ofB (cap := 0#64) (ptr := 8#64)
      (a := top + 18446744073709551424#64) (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hlim hW.top_le (by tn) (by tn)
      (by tn) ?_ ?_ ?_ (.inl rfl) (by decide)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [hn0]; exact Nat.le_refl _)
      (by rw [n4, n3, n2, n0]; have z : (0#64 : Word).toNat = 0 := rfl; rw [z]; omega) <;>
    simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
      MachineState.getMem_setMem_eq]
  · obtain ⟨f70, f58, f80⟩ := hF
    obtain ⟨hpost, hN3⟩ := rsPost_ofB hret3_16
    have hN3' := rs_next (top := top) (n := M.getMem (top + 18446744073709551440#64)) hN3
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]; exact hz.symm)
      (by simp only [MachineState.getMem_setMem_eq])
    rw [n4, n3, n2, n0, hn0] at hN3'
    have g3 := tag_call hC hlim (fun a ha => grow_lt (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
      ↓reduceIte]) (by omega) ha) keep3_1 (tag_set hC (tag_set hC (tag_set hC g0 (by tn)) (by tn)) (by tn))
    obtain ⟨B3, F3, a78, a88, a0, pt⟩ := rs_after (n := M.getMem (top + 18446744073709551440#64)) (P := 8#64)
      hC hx2 hlim c4'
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
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hret3_14 hret3_17 hret3_15 hpost
      keep3_1
    exact hok _ _ _ _ ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, B3, F3, a78, a88, a0, pt, hCw,
      hn16⟩, ⟨g3, by omega⟩, hNX⟩

/-! ### The reversal -/

/-- The reversal's loop head with no abort: `L2`, `TX` within `c4`, the point's length `NX`. -/
def L2B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N C : Word) (j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  L2 env ret top regs m P N C j R M ∧ TX env top m (c4 (eqN regs m)) M ∧ NX regs m N.toNat

set_option rv_sym.heap true in
/-- **The reversal's loop with no abort**, from its head: one challenge copied, back to the head or on to
    instruction 142. -/
theorem l2B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) {P N C : Word}
    (hok : ∀ R M, S142B env ret top regs m P N R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 284, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ j, k = N.toNat - j ∧ L2B env ret top regs m P N C j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 266, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => ∃ j, k = N.toNat - j ∧ L2B env ret top regs m P N C j R M)
    fun k R M ⟨j, hk, hI, hTX, hNX⟩ ih => ?_
  obtain ⟨hR, h10, h20, hj, hB, hF, hPw, hPa, hP1, hP2, hCw, hCa⟩ := hI
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hlP := hPw.lt
  have hlC := hCw.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hTX hNX)))
  clear hB hF hTX hNX
  rv_introT hR
  rv_symT hp stop [266, 284] with [hlim]
  all_goals
    obtain ⟨hB, hF, hTX, hNX⟩ := hX.down
    have hx8 : (R .x10 + 18446744073709551608#64).toNat = P.toNat + 16 * j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨b2, F2, n2⟩ := store2 (v := M.getMem (R .x20 + 18446744073709551608#64)) (w := M.getMem (R .x20))
      hC hB hF hlim (a := R .x10 + 18446744073709551608#64) (b := R .x10) (by omega) (by omega) (by omega)
    have hCge : 8 ≤ C.toNat := by unfold InWin at hCw; omega
    have hT2 : TX env top m (c4 (eqN regs m)) ((M.setMem (R .x10 + 18446744073709551608#64)
        (M.getMem (R .x20 + 18446744073709551608#64))).setMem (R .x10) (M.getMem (R .x20))) :=
      ⟨tag_set hC (tag_set hC hTX.1 (by omega)) (by omega), by rw [n2]; exact hTX.2⟩
  · have hj1 := rev_ne h20 hj hCge hc
    refine ih (k - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨⟨rfl, rfl, rfl⟩, ?_, rev_x20 h20 hj1, hj1, b2, F2, hPw, hPa,
      hP1, by rw [n2]; exact hP2, hCw, hCa⟩, hT2, hNX⟩
    simp only [Tactic.rf]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · exact hok _ _ ⟨⟨⟨rfl, rfl⟩, b2, F2, .inr ⟨hPw, hPa, hP1, by rw [n2]; exact hP2⟩⟩, hT2, hNX⟩

/-- The tag kept by the spills. -/
theorem tag_spill {env : Env} {top : Word} {regs : Reg → Word} {m M : MachineState} {P y N : Word}
    (hC : Ctx env top regs m) (hlim : 336 ≤ top.toNat) (hg : Ground M (tr m top) false) :
    Ground (spill M top regs P y N) (tr m top) false := by
  simp only [spill]
  iterate 10 refine tag_set hC ?_ (by tn)
  exact hg

set_option rv_sym.heap true in
/-- **The spills and the reversal's set-up with no abort** (instructions 111 to 132, or 141): to the loop's head
    (instruction 133) or, with no challenges, to instruction 142. -/
theorem pt2_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) {C n : Word}
    (hloop : ∀ P R M, L2B env ret top regs m P n C 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 266, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ P R M, S142B env ret top regs m P n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 284, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S111B env ret top regs m C n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 222, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hF, h78, h88, ha0, hPt, hCw, hn16⟩, hTX, hNX⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  rv_introT hR
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro h78 (And.intro h88 (And.intro hPt (And.intro hTX
    hNX))))))
  clear hB hF h78 h88 hPt hTX hNX
  rv_symT hp stop [266, 284] with [hlim]
  all_goals obtain ⟨hB, hF, h78, h88, hPt, hTX, hNX⟩ := hX.down
  · subst hc
    rw [ha0]
    obtain ⟨b, F, nx⟩ := spill_ok (P := M.getMem (top + 18446744073709551432#64)) (y := R .x18) (N := 0#64)
      hC hB hF h78 h88 hlim
    refine hok _ _ (spill M top regs (M.getMem (top + 18446744073709551432#64)) (R .x18) 0#64)
      ⟨⟨⟨?_, ?_⟩, b, F, .inl (by decide)⟩, ⟨tag_spill hC (by omega) hTX.1, by rw [nx]; exact hTX.2⟩, hNX⟩ <;>
      simp only [Tactic.rf]
  · have hn1 : n.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    rw [ha0, count_eq hn1 hn16]
    obtain ⟨b, F, nx⟩ := spill_ok (P := M.getMem (top + 18446744073709551432#64)) (y := R .x18) (N := n)
      hC hB hF h78 h88 hlim
    obtain h0 | ⟨hPw, hPa, hP1, hP2⟩ := hPt
    · exact absurd h0 hn1
    obtain h0 | ⟨hCw', hCa⟩ := hCw
    · exact absurd h0 hn1
    have hsh : (n <<< 4).toNat = 16 * n.toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
    have hlP := hPw.lt
    have hlC := hCw'.lt
    have hC8 : 8 ≤ C.toNat := by unfold InWin at hCw'; omega
    refine hloop _ _ (spill M top regs (M.getMem (top + 18446744073709551432#64)) (R .x18) n)
      ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, by omega, b, F, hPw, hPa, hP1, by rw [nx]; exact hP2, hCw', hCa⟩,
        ⟨tag_spill hC (by omega) hTX.1, by rw [nx]; exact hTX.2⟩, hNX⟩
    all_goals simp only [Tactic.rf]
    · have z : (0#64 : Word) <<< 4 = 0#64 := rfl
      rw [z, BitVec.zero_add, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [BitVec.toNat_add, hsh, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- **The point with no abort** (instructions 65 to 141): `S65B` to `S142B`. -/
theorem pt_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needR : Nat} (hnA : 336 + needA ≤ need) (hnR : 336 + needR ≤ need)
    (hal : AlW env p L.alloc.idx needA) (hres : RsW env p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top)
    (hok : ∀ P N R M, S142B env ret top regs m P N R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 284, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S65B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩ :=
  pt1_okB env p i L hp hL hnA hnR hal hres hstk h16 hW hC hCB hx2 fun _ n R M h =>
    pt2_okB env p i L hp hstk (by omega) h16 hW hC
      (fun _ R M h => l2B env p i L hp hstk (by omega) h16 hW hC (hok _ n) _ R M ⟨0, rfl, h⟩) (hok · n) R M h

end Rv64mc.Proof.Bus.TableSumcheckB

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.pt_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.pt_okB
