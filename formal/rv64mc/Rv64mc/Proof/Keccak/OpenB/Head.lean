/-
  Rv64mc.Proof.Keccak.OpenB.Head

  The first parts of `keccak::open`'s no-abort proof (`OpenB`), `OpenT.Head`'s with the stop `False` and the callees'
  second contracts: `vec![None; 6]` (`p90B`, `FeoW`), the slot's `sumcheck` of six rounds of count `3` (`p98B`, `ScW`:
  no ground challenge waiting, the stream `Placed` by `sp_at`), the point's length check, refuted for a point of
  `log_steps - 3` elements (`p126B`), the segments' `eq_kernel` of one coordinate (`p136B`, `EkW`: the point's suffix
  `Placed`). Each invariant is `OpenT`'s with `HW`, `NEXT` within the budgets so far (the next callee's `Fits`), and
  the lengths later parts read: `vec!`'s `6`, the slot's `6` in `s2`, the segments' `2`.

  ## Main definitions

  * `S90B`, `S98B`, `S126B`, `S136B`, `S158B`

  ## Main results

  * `p90B`, `p98B`, `p126B`, `p136B`
-/

import Rv64mc.Proof.Keccak.OpenB.Defs

namespace Rv64mc.Proof.Keccak.OpenB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (HdrV)
open Rv64mc.Proof.Keccak.OpenT (Ctx BaseM CntW S90 S98 S126 S136 S158 S172 SW fr base_call sponge_keep slot_in
  frame_not_tr keepW keepV sret24 base_slot' next_setMem_frame notIn frame_toNat)
open Rv64mc.Gen.Verifier.Keccak.Open (Link tmpl)

/-- A callee's result slot (`SretVecOut`, `SretOut`) as an `InRange` of its address. -/
local macro "sout " h:ident : tactic =>
  `(tactic| (simp only [SretVecOut, Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
    Layouts.Vec.byteSize] at $h:ident; exact $h:ident))

/-- `OpenT.S90`, the slot's bits `6` in `a2`, `HW`, `NEXT` as at the entry. -/
def S90B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  S90 env ret top regs m R M ∧ R .x12 = 6#64 ∧ HW top regs M ∧ (env.next M).toNat ≤ (env.next m).toNat

/-- `OpenT.S98`, `HW`, the vector's length `6` at `sp + 0x88`, `NEXT` within `vec!`'s budget. -/
def S98B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  S98 env ret top regs m R M ∧ HW top regs M ∧ M.getMem (top + 18446744073709550456#64) = 6#64 ∧
    (env.next M).toNat ≤ (env.next m).toNat + feoB

set_option rv_sym.heap true in
/-- `vec![None; 6]` into `sp + 0x78` with no abort (`OpenT.p90`). -/
theorem p90B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 1296 + needE ≤ need) (hfe : FeoW env p L.fromElemGlobal.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hok : ∀ R M, S98B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S90B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 90, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hK⟩, h12, hH, hN⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  have hfit := hCB.fit
  have hR' := And.intro hR h12
  rv_introT hR'
  have hX := PLift.up (And.intro hB (And.intro hK hH))
  clear hB hK hH
  rv_symT hp stop [98] with [hL, hlim] using [hfe]
  · simp only [Fits, Runtime.FromElemOptB.feoBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    unfold feoB at hfit
    omega
  obtain ⟨hB, hK, hH⟩ := hX.down
  have htop : 1296 ≤ top.toNat := by omega
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_25 hret1_15 (fun a ha => .inl (slot_in (k := 1176)
    (c := 18446744073709550440#64) (n := 24) (by decide) (by decide) (by decide) (by omega) (by sout ha)).2)
    keep1_1 (sponge_keep hB hC hlim (fun a h1 h2 => keep1_2 a h1 h2) fun a ha => .inl (slot_in (k := 1176)
      (c := 18446744073709550440#64) (n := 24) (by decide) (by decide) (by decide) (by omega) (by sout ha)).2)
  have hg := keep1_2 _ (tag_lt hC hB htop) fun h => tag_notIn (c := 18446744073709550440#64) (n := 24) hC hB hlim
    (by decide) (by decide) (by sout h)
  have h24 := hret1_24
  simp only [Runtime.FromElemOptB.feoBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h24
  simp only [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc, BitVec.reduceAdd] at hret1_22
  exact hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hB1, Eq.trans (by keptS rd) hK,
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩⟩, hw_keep hH (by keptS rd) hg, hret1_22,
    by unfold feoB; omega⟩

/-- `OpenT.S126`, the slot's length `6` in `s2`, `HW`, `NEXT` within `vec!`'s and `sumcheck`'s budgets. -/
def S126B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  S126 env ret top regs m R M ∧ R .x18 = 6#64 ∧ HW top regs M ∧ (env.next M).toNat ≤ (env.next m).toNat + (feoB + scB)

set_option rv_sym.heap true in
/-- The slot's `sumcheck` into `sp + 0xa8` with no abort (`OpenT.p98`): its six rounds of count `3`, no ground
    challenge waiting, the stream `Placed`, within the budget. -/
theorem p98B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 1296 + needC ≤ need) (hsc : ScW env p L.sumcheck.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (herr : ∀ R M, (R .x2 = top + 18446744073709550320#64 ∧ R .x9 = regs .x10 ∧ R .x10 = 18446744073709551615#64) ∧
      BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 360, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, S126B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 126, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S98B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hK, hV⟩, hH, h88, hN⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hc0 hn0
  have hef := OpenT.eq_vec24 hV hWM hnM
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hef
  have hsp := sp_at hCB hC hB hlim
  have hg := hH.2
  have hfit := hCB.fit
  rv_introT hR
  have hX := PLift.up (And.intro hK hH.1)
  clear hV hK hH
  rv_symT hp stop [360, 126] with [hL, hlim] using [hsc]
  · exact hB.2.1.1.2.2.2
  · simp only [Transcript.SumcheckB.scBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [h88]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    unfold scB at hfit
    omega
  all_goals
    obtain ⟨hK, hF⟩ := hX.down
    have hT1 : TranscriptAtT env m1 (regs .x11) :=
      ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
    have hso : ∀ a, Transcript.SumcheckT.Out (updReg (Tactic.rf (R .x0) L.s1.hi (top + 18446744073709550320#64)
        (R .x3) (R .x4) (R .x5) (R .x6) (R .x7) (regs .x14) (regs .x10) (top + 18446744073709550488#64) (regs .x11)
        (regs .x17) (regs .x28) (3#64) (M.getMem (top + 18446744073709550448#64))
        (M.getMem (top + 18446744073709550456#64)) (R .x17) (R .x18) (regs .x28) (regs .x17) (R .x21) (regs .x12)
        (regs .x11) (R .x24) (R .x25) (R .x26) (R .x27) (R .x28) (R .x29) (R .x30) (R .x31)) .x1
        (L.base + 232#64)) M a → ((top.toNat - 1128 ≤ a.toNat ∧ a.toNat < top.toNat - 1128 + 40) ∧
          (top.toNat - 1296 ≤ a.toNat ∧ a.toNat + 104 < top.toNat)) ∨
        InRange (regs .x11) Layouts.Sponge.byteSize a ∨
          a = regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset := fun a ha => by
      simp only [Transcript.SumcheckT.Out, NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
        ↓reduceIte] at ha
      rcases ha with h | h | h
      · exact .inl (slot_in (k := 1128) (c := 18446744073709550488#64) (n := 40) (by decide) (by decide)
          (by decide) (by omega) h)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_33 hret1_15 (fun a ha => by
      rcases hso a ha with h | h | h
      · exact .inl h.2
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))) keep1_1 hT1.1
    have rdf : ∀ (c : Word) (k : Nat), c.toNat + k = 18446744073709551616 → 1136 ≤ k → k ≤ 1296 →
        m1.getMem (top + c) = M.getMem (top + c) := fun c k hck hk1 hk2 =>
      rd _ (by rw [fr (k := k) hck (by omega)]; omega) fun h => by
        rcases hso _ h with h | h | h
        · rw [fr (k := k) hck (by omega)] at h; omega
        · exact frame_not_tr hC.tO hlim (le_trans hn0 hnM) (by rw [fr (k := k) hck (by omega)]; omega)
            (by rw [fr (k := k) hck (by omega)]; omega) (.inl h)
        · exact frame_not_tr hC.tO hlim (le_trans hn0 hnM) (by rw [fr (k := k) hck (by omega)]; omega)
            (by rw [fr (k := k) hck (by omega)]; omega) (.inr h)
    have hK1 : CntW top regs m1 := (rdf 18446744073709550424#64 1192 (by decide) (by decide) (by decide)).trans hK
    have hF1 := (rdf 18446744073709550416#64 1200 (by decide) (by decide) (by decide)).trans hF
    have h32 := hret1_32
    simp only [Transcript.SumcheckB.scBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h32
    rw [h88] at h32
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h32
  · exact herr _ _ ⟨⟨rfl, rfl, rfl⟩, hB1⟩
  · have hv := Transcript.SumcheckT.hdrV_at 18446744073709550488#64 (hret1_30 hc).1
    simp only [BitVec.reduceAdd] at hv
    have hl := (hret1_30 hc).2
    simp only [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc, BitVec.reduceAdd] at hl
    rw [h88] at hl
    exact hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, hv, hB1, hK1⟩, hl, ⟨hF1, hret1_31 hc⟩, by unfold scB; omega⟩

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `OpenT.S136`, the slot's length `6` in `s2`, `HW`, `NEXT` within `vec!`'s and `sumcheck`'s budgets. -/
def S136B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  S136 env ret top regs m R M ∧ R .x18 = 6#64 ∧ HW top regs M ∧ (env.next M).toNat ≤ (env.next m).toNat + (feoB + scB)

-- the run through the first slice check, with the budget and ground-tag facts in context, needs more than the default
set_option maxHeartbeats 300000 in
set_option rv_sym.heap true in
/-- The point's length against `pack_bits` with no abort (`OpenT.p126`): the point has `log_steps - 3` elements. -/
theorem p126B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF : Nat} (hnF : 1296 + needF ≤ need)
    (hsf : Aborts env p L.sliceIndexFail.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hok : ∀ R M, S136B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 136, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S126B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 126, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hv, hB, hK⟩, h18, hH, hN⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have h40 := OpenT.claim_rdc hB hC (by omega) (c := 40#64) (by decide)
  obtain ⟨w40, a40⟩ := OpenT.claim_dw hC hW (c := 40#64) (by decide) (by decide)
  have hpl : (M.getMem (regs .x14 + 40#64)).toNat + 3 = (regs .x12).toNat := by rw [h40]; exact hCB.pl
  have hl4 := hCB.l4
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hv (And.intro hK (And.intro hH (And.intro hN h18)))))
  clear hB hv hK hH hN h18
  rv_symT hp stop [136] with [hL, hlim] using [hsf]
  obtain ⟨hB, hv, hK, hH, hN, h18⟩ := hX.down
  have hk : ∀ c : Word, c ≠ 18446744073709550352#64 → c ≠ 18446744073709550376#64 →
      ((M.setMem (top + 18446744073709550352#64) (R .x12)).setMem (top + 18446744073709550376#64)
        (regs .x10)).getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    rw [Transcript.getMem_setMem_off h2, Transcript.getMem_setMem_off h1]
  have hn2 : (env.next M).toNat = (env.next ((M.setMem (top + 18446744073709550352#64) (R .x12)).setMem
      (top + 18446744073709550376#64) (regs .x10))).toNat := by
    simp (disch := first | exact hlim | decide) only [next_setMem_frame]
  refine hok _ _ ⟨⟨⟨rfl, rfl, rfl⟩, h40, rfl, hc, ?_,
    base_slot' (a := top + 18446744073709550376#64) (v := regs .x10)
      (base_slot' (a := top + 18446744073709550352#64) (v := R .x12) hB hC.tO hlim hnx (by tn) (by tn))
      hC.tO hlim hnx (by tn) (by tn), Eq.trans (hk _ (by decide) (by decide)) hK, ?_⟩, h18,
    hw_keep hH (hk _ (by decide) (by decide))
      (by rw [tag_store hC hB hlim (by decide), tag_store hC hB hlim (by decide)]), by rw [← hn2]; exact hN⟩
  · rw [Transcript.getMem_setMem_off (by decide), MachineState.getMem_setMem_eq]
    exact ⟨hv.1.mono (le_of_eq hn2), hv.2⟩
  · simp (disch := decide) only [OpenT.SW, MachineState.getMem_setMem_eq]

/-- `OpenT.S158`, the slot's length `6` in `s2`, `HW`, the segments' length `2` at `sp + 0x88`, `NEXT` within the
    budgets so far. -/
def S158B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  S158 env ret top regs m R M ∧ R .x18 = 6#64 ∧ HW top regs M ∧ M.getMem (top + 18446744073709550456#64) = 2#64 ∧
    (env.next M).toNat ≤ (env.next m).toNat + (feoB + scB + eq1B)

-- the run through the second slice check, with the budget and ground-tag facts in context, needs more than the default
set_option maxHeartbeats 300000 in
set_option rv_sym.heap true in
/-- The segments' `eq_kernel` over `claim.point[pack_bits..]` with no abort (`OpenT.p136`): one coordinate, the
    point's buffer live. -/
theorem p136B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 1296 + needE ≤ need) (hek : EkW env p L.eqKernel.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hok : ∀ R M, S158B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 158, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S136B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 136, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, h11, h10, hle, hv, hB, hK, hS⟩, h18, hH, hN⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have htop : 1296 ≤ top.toNat := by omega
  have h32 := OpenT.claim_rdc hB hC (by omega) (c := 32#64) (by decide)
  obtain ⟨w32, a32⟩ := OpenT.claim_dw hC hW (c := 32#64) (by decide) (by decide)
  have hpt := OpenT.vec_slice hC.cC.2.2.2.1 hnx
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpt
  have hsl := OpenT.suffix_slice (q := m.getMem (regs .x14 + 32#64)) (l := m.getMem (regs .x14 + 40#64))
    (k := R .x10) (hpt.imp_right fun h => h.2) (by rw [← h11]; exact BitVec.le_def.1 hle)
  rw [← h32, ← h11] at hsl
  have hl1 : (R .x11 - R .x10).toNat = 1 := by rw [h11, h10]; exact len1 hCB.pl hCB.l4
  have hpl : Runtime.WinB.Placed env M (M.getMem (regs .x14 + 32#64) + R .x10 <<< 4)
      (16 * (R .x11 - R .x10).toNat) := by
    rw [h32]
    rcases hpt with h0 | ⟨hlv, -⟩
    · exfalso; have := hCB.pl; have := hCB.l4; omega
    · rw [h11]
      exact suffix_placed hlv hn0 (by rw [← h11]; exact BitVec.le_def.1 hle)
  have hfit := hCB.fit
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hv (And.intro hK (And.intro hS (And.intro hsl (And.intro h18
    (And.intro hH (And.intro hN (And.intro hl1 hpl)))))))))
  clear hB hv hK hS hpt hsl h11 h10 hle h32 h18 hH hN hl1 hpl hfit
  rv_symT hp stop [158] with [hL, hlim] using [hek]
  all_goals
    obtain ⟨hB, hv, hK, hS, hsl, h18, hH, hN, hl1, hpl⟩ := hX.down
    have hn2 : env.next ((M.setMem (top + 18446744073709550344#64) (M.getMem (top + 18446744073709550512#64))).setMem
        (top + 18446744073709550336#64) (M.getMem (top + 18446744073709550520#64))) = env.next M := by
      simp (disch := first | exact hlim | decide) only [next_setMem_frame]
  · exact hsl
  · simp only [Multilinear.EqKernelB.eqBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [hl1]
    have hfit := hCB.fit
    unfold eq1B at hfit
    omega
  · exact .inr (by unfold Runtime.WinB.Placed at hpl ⊢; rw [hn2]; exact hpl)
  have b2 := base_slot' (a := top + 18446744073709550336#64) (v := M.getMem (top + 18446744073709550520#64))
    (base_slot' (a := top + 18446744073709550344#64) (v := M.getMem (top + 18446744073709550512#64)) hB hC.tO hlim
      hnx (by tn) (by tn)) hC.tO hlim hnx (by tn) (by tn)
  obtain ⟨hB1, rd⟩ := base_call b2 hC hlim hret1_14 hret1_25 hret1_15 (fun a ha => .inl (slot_in (k := 1176)
    (c := 18446744073709550440#64) (n := 24) (by decide) (by decide) (by decide) htop (by sout ha)).2)
    keep1_1 (sponge_keep b2 hC hlim (fun a h1 h2 => keep1_2 a h1 h2) fun a ha => .inl (slot_in (k := 1176)
      (c := 18446744073709550440#64) (n := 24) (by decide) (by decide) (by decide) htop (by sout ha)).2)
  have rd' : ∀ a : Word, top.toNat - 1296 ≤ a.toNat → (a.toNat < top.toNat - 1176 ∨ top.toNat - 1176 + 24 ≤ a.toNat)
      → m1.getMem a = ((M.setMem (top + 18446744073709550344#64) (M.getMem (top + 18446744073709550512#64))).setMem
        (top + 18446744073709550336#64) (M.getMem (top + 18446744073709550520#64))).getMem a := fun a h1 h2 =>
    rd a h1 fun h => by
      have := (sret24 (k := 1176) (c := 18446744073709550440#64) (by simp only [Lprog.updReg_apply, Tactic.rf,
        reduceCtorEq, ↓reduceIte]) (by decide) htop (by decide) h)
      omega
  have k20 := keepW (k := 1264) (c := 18446744073709550352#64) (by decide) (by decide) htop rd' (by omega)
  have k68 := keepW (k := 1192) (c := 18446744073709550424#64) (by decide) (by decide) htop rd' (by omega)
  have k38 := keepW (k := 1240) (c := 18446744073709550376#64) (by decide) (by decide) htop rd' (by omega)
  have k60 := keepW (k := 1200) (c := 18446744073709550416#64) (by decide) (by decide) htop rd' (by omega)
  simp (disch := decide) only [Transcript.getMem_setMem_off] at k20 k68 k38 k60
  have hg := keep1_2 _ (tag_lt hC b2 htop) fun h => tag_notIn (c := 18446744073709550440#64) (n := 24) hC b2 hlim
    (by decide) (by decide) (by sout h)
  rw [tag_store hC hB hlim (by decide), tag_store hC hB hlim (by decide)] at hg
  have e1 : R .x11 - R .x10 = 1#64 := BitVec.eq_of_toNat_eq (by rw [hl1]; rfl)
  have h22 := hret1_22
  rw [e1, Runtime.VecHdrT.vecLen_eq] at h22
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h22
  have h24 := hret1_24
  simp only [Multilinear.EqKernelB.eqBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h24
  rw [hl1] at h24
  refine hok _ _ ⟨⟨⟨rfl, rfl, rfl⟩, ?_, hB1, k68.trans hK, k38.trans hS,
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩⟩, h18, hw_keep hH k60 hg, h22,
    by have hfit := hCB.fit; unfold eq1B; omega⟩
  rw [k20]
  have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := by
    have := hret1_14.1
    rw [hn2] at this
    exact this
  exact ⟨hv.1.mono hn1, hv.2⟩

end Rv64mc.Proof.Keccak.OpenB
