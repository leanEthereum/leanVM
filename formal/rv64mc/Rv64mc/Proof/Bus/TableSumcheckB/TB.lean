/-
  Rv64mc.Proof.Bus.TableSumcheckB.TB

  A pass of `table_sumcheck`'s terminal loop with no abort, its constraints (instructions 349 to 371):
  `TableSumcheckT.tb_ok` with `Table::constraints`' and `dot`'s second contracts. `constraints` gets its no-abort
  precondition from the row's values (`RowsX`: `TABLE_WIDTHS[op]` of them, `Placed`; `TABLE_WIDTHS[4] = 14`), its
  opcode `x25` the table's, and the heap's room from the pass's budget (`room`); its result has `N_CONSTRAINTS[op]`
  elements (`LenNc`), the constraint powers' range's length in `x21`, so `dot` gets slices of one length. What a
  pass's middle carries besides `PM` is `PMB`: the rows' values and the ground tag, kept across calls and stores.

  ## Main definitions

  * `PMB`, `CsPreB`, `CsPostB`, `DtPre`, `S349X`, `S372B`

  ## Main results

  * `rowsX_keepR`, `pmB_call`, `pmB_slot`, `pmB_buf`, `room`, `wOf_pos`, `csB_seal`, `dt_seal`, `dtpre_of`,
    `tb_okB`
-/

import Rv64mc.Proof.Bus.TableSumcheckB.Defs

namespace Rv64mc.Proof.Bus.TableSumcheckB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.SavedT (Saved)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Keccak.TryFromFnT (SliceT)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Bus.TableSumcheckT
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {W RP : Word} {n : Nat}

/-! ### What a pass's middle carries -/

/-- **`PM`, the rows' values and no ground challenge waiting.** -/
def PMB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n : Nat)
    (M : MachineState) : Prop :=
  PM env ret top regs m W RP n M ∧ RowsX env regs m M RP n ∧ Ground M (tr m top) false

/-- **`RowsX` kept** by a memory agreeing on the rows' buffer, `NEXT` no lower. -/
theorem rowsX_keepR {X : MachineState} (h : RowsX env regs m M RP n) (hRo : RowsOk env m M RP (regs .x12) n)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : (regs .x12).toNat ≠ 0 → ∀ b : Word, b.toNat < RP.toNat + 48 * (regs .x12).toNat →
      X.getMem b = M.getMem b) :
    RowsX env regs m X RP n := fun j hj => by
  obtain ⟨h1, -, h3, -⟩ := hRo
  rcases h1 with h0 | ⟨hw, -, -, -⟩
  · omega
  have hlt := hw.lt
  have hk' := hk (by omega)
  have e : (RP + BitVec.ofNat 64 (48 * j)).toNat = RP.toNat + 48 * j := toNat_add_ofNat (by omega)
  have e24 : (RP + BitVec.ofNat 64 (48 * j) + 24#64).toNat = RP.toNat + 48 * j + 24 := by
    rw [toNat_add_ofNat (by omega), e]
  have k8 := hk' (RP + BitVec.ofNat 64 (48 * j) + 24#64 + 8#64) (by rw [toNat_add_ofNat (by omega), e24]; omega)
  have k16 := hk' (RP + BitVec.ofNat 64 (48 * j) + 24#64 + 16#64) (by rw [toNat_add_ofNat (by omega), e24]; omega)
  obtain ⟨hl, hp⟩ := h j hj
  rw [Runtime.VecHdrT.vecLen_eq] at hl ⊢
  rw [Runtime.VecHdrT.vecPtr_eq] at hp ⊢
  rw [k16, k8]
  exact ⟨hl, hp.imp (fun h => by omega) id⟩

/-- **`PMB` across a call** from `sp` writing at most the frame's slot `[sp + 0x90, sp + 0xa8)` and what it
    allocates (`pm_call`). -/
theorem pmB_call {X : MachineState} {out' : Word → Prop} (hC : Ctx env top regs m)
    (hP : PMB env ret top regs m W RP n M) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551280#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → top.toNat - 192 ≤ a.toNat ∧ a.toNat < top.toNat - 168)
    (hk : ∀ a : Word, top + 18446744073709551280#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a)
    (hx2 : regs .x2 = top) :
    PMB env ret top regs m W RP n X ∧
      ∀ a : Word, top.toNat - 336 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a := by
  obtain ⟨hP, hRX, hG⟩ := hP
  have hl := env.layout
  have hnM := hP.1.1.1.2.1
  have hRo := hP.2.2.2.1
  obtain ⟨P1, rd⟩ := pm_call hC hP hlim hf hc hs hout hk hx2
  have hnX := P1.1.1.1.2.1
  refine ⟨⟨P1, rowsX_keepR hRX hRo hf.1 fun h0 b hb => ?_, ?_⟩, rd⟩
  · rcases hRo.1 with h | ⟨-, -, -, hR⟩
    · omega
    exact hf.getMem_below_next hnM (by omega) fun ha => by have := hout b ha; omega
  · unfold Ground at hG ⊢
    rw [← hG]
    exact tag_keep hC hlim hnX (fun a ha => .inl (by have := hout a ha; omega)) rd

/-- **`PMB` across a store into the frame** at `top + c` (`pm_slot`). -/
theorem pmB_slot {c v : Word} (hC : Ctx env top regs m) (hP : PMB env ret top regs m W RP n M)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) (hc1 : c ∉ TableSumcheckT.tcCs)
    (hc2 : c ∉ [18446744073709551488#64, 18446744073709551496#64, 18446744073709551504#64])
    (hlo : top.toNat - 336 ≤ (top + c).toNat) (hhi : (top + c).toNat + 112 ≤ top.toNat) :
    PMB env ret top regs m W RP n (M.setMem (top + c) v) ∧ env.next (M.setMem (top + c) v) = env.next M := by
  obtain ⟨hP, hRX, hG⟩ := hP
  have hl := env.layout
  have hnM := hP.1.1.1.2.1
  have hRo := hP.2.2.2.1
  have hT := hC.hT
  obtain ⟨P1, n1⟩ := pm_slot hC hP hlim hc1 hc2 hlo hhi
  refine ⟨⟨P1, rowsX_keepR hRX hRo (by rw [n1]) fun h0 b hb => ?_, ?_⟩, n1⟩
  · rcases hRo.1 with h | ⟨-, -, -, hR⟩
    · omega
    exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  · unfold Ground at hG ⊢
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    exact hG

/-- **`PMB` across a store into what the pass allocated** (`pm_buf`). -/
theorem pmB_buf {a v : Word} (hC : Ctx env top regs m) (hP : PMB env ret top regs m W RP n M)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) (hlo : (env.next m).toNat ≤ a.toNat)
    (hhi : a.toNat + 8 ≤ (env.next M).toNat)
    (hR : (regs .x12).toNat = 0 ∨ RP.toNat + 48 * (regs .x12).toNat ≤ a.toNat) :
    PMB env ret top regs m W RP n (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  obtain ⟨hP, hRX, hG⟩ := hP
  have hl := env.layout
  have hnM := hP.1.1.1.2.1
  have hRo := hP.2.2.2.1
  have hT := hC.hT
  obtain ⟨P1, n1⟩ := pm_buf hC hP hlim hlo hhi hR
  refine ⟨⟨P1, rowsX_keepR hRX hRo (by rw [n1]) fun h0 b hb =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), ?_⟩, n1⟩
  unfold Ground at hG ⊢
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  exact hG

/-- **The room for a pass** `t` below the tables' count. -/
theorem room (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {t : Nat} (ht : t + 1 ≤ nT regs) :
    (env.next m).toNat + cR (eqN regs m) (nT regs) + t * pT (nF regs) + pT (nF regs) ≤ env.heapEnd.toNat := by
  have h := hCB.fit
  unfold ts at h
  simp only [eqN, hx2]
  exact fit_le (by omega) ht

/-- Every table's width is positive. -/
theorem wOf_pos {k : Nat} (hk : k < 6) : 0 < wOf k := by
  interval_cases k <;> decide

/-! ### The callees' contracts, sealed -/

/-- `Table::constraints`' no-abort precondition, sealed. -/
@[irreducible] def CsPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Layout.ConstraintsB.PreB env regs m

/-- `Table::constraints`' result with its length and its empty pointer `8`, its heap use, sealed. -/
@[irreducible] def CsPostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  (Layout.ConstraintsOwnT.PostT env regs m r' m' ∧ Layout.ConstraintsBL.LenNc regs m') ∧
    (env.next m').toNat ≤ (env.next m).toNat + 39

/-- **`Table::constraints`' no-abort contract, sealed**: its result with its length and its empty pointer `8`. -/
theorem csB_seal {p : Lprog (Op Reg) Reg} {j k : Nat} (h : CsW env p j k) :
    HoldsT env p j k (CsPreB env) (CsPostB env) SretVecOut := by
  unfold CsPreB CsPostB; exact h

/-- `dot`'s no-abort precondition, sealed. -/
@[irreducible] def DtPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Multilinear.DotSafeT.PreS env regs m

theorem dt_seal {p : Lprog (Op Reg) Reg} {j k : Nat} (h : DtW env p j k) :
    HoldsT env p j k (DtPre env) (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) := by
  unfold DtPre; exact h

/-- **`dot`'s precondition** from two owned slices of one length. -/
theorem dtpre_of {r : Reg → Word} {X : MachineState} (h13 : r .x13 = r .x11)
    (o1 : env.Owned X (r .x2) (r .x10) (16 * (r .x11).toNat)) (o2 : env.Owned X (r .x2) (r .x12) (16 * (r .x13).toNat))
    (w1 : (r .x11).toNat = 0 ∨ InWin env (r .x10) (16 * (r .x11).toNat) ∧ (r .x10).toNat % 8 = 0)
    (w2 : (r .x13).toNat = 0 ∨ InWin env (r .x12) (16 * (r .x13).toNat) ∧ (r .x12).toNat % 8 = 0) :
    DtPre env r X := by
  unfold DtPre Multilinear.DotSafeT.PreS
  rw [h13] at o2 w2
  refine ⟨h13, o1, o2, ?_⟩
  rcases w1 with h | h
  · exact .inl h
  · rcases w2 with h' | h'
    · exact .inl h'
    · exact .inr ⟨h.1, h.2, h'.1, h'.2⟩

/-! ### The constraints -/

/-- **`S349B` and the table's opcode in `x25`** (loaded by the pass's start, `ta_ok`). -/
def S349X (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  S349B env ret top regs m W RP n Z t R M ∧ (R .x25).toNat = opN regs m t

/-- Instruction 372, after the constraints' `dot`: `S372`, `PMB`'s additions, `NEXT` within `cR + t pT + 39`, the
    zip's length, the next cursor (`x18`). -/
def S372B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  S372 env ret top regs m W RP n Z t R M ∧ RowsX env regs m M RP n ∧ Ground M (tr m top) false ∧
    (env.next M).toNat ≤ (env.next m).toNat + (cR (eqN regs m) (nT regs) + t * pT (nF regs) + 39) ∧
    n = min (nT regs) (nH regs) ∧ Z = zN regs ∧ (R .x18).toNat = ncSum regs m (t + 1)

set_option rv_sym.heap true in
/-- **The constraints and their `dot` with no abort** (instructions 349 to 371). -/
theorem tb_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needD : Nat} (hnC : 336 + needC ≤ need) (hnD : 336 + needD ≤ need)
    (hcs : CsW env p L.constraints.idx needC)
    (hdot : DtW env p L.dot.idx needD)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {W RP : Word} {n Z t : Nat}
    (hok : ∀ R M, S372B env ret top regs m W RP n Z t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 744, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S349X env ret top regs m W RP n Z t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 698, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨hR, h22, h24, h27, h2021, h18, htZ, hZL, hZn, hZf, hP⟩, ⟨hG, hNx⟩, hRX, hn, hZ, h20, h21, _⟩, h25⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hcs' := csB_seal hcs
  have hdot' := dt_seal hdot
  have hc0 := hP.1.1.2.1
  have hn0 := hP.1.1.1.1
  have hs0 := hP.1.1.2.2.1
  have hnM := hP.1.1.1.2.1
  have hRo := hP.2.2.2.1
  obtain ⟨-, hRw, hRa⟩ := hRo.win (j := t) (by omega)
  have hlR := hRw.lt
  have h28 : M.getMem (top + 18446744073709551320#64) = regs .x17 := hP.2.1.2.2.2.1
  have h20' : M.getMem (top + 18446744073709551312#64) = regs .x15 := hP.2.1.2.2.2.2.1
  have hX := PLift.up (And.intro hP (And.intro hRX hG))
  clear hP hRX hG
  have e48 : (R .x22 <<< 5 + R .x24).toNat = 48 * t := by
    rw [BitVec.toNat_add, shl_toNat (by omega), h22, h24]; omega
  have ea : (RP + (R .x22 <<< 5 + R .x24) + 32#64).toNat = RP.toNat + (48 * t + 32) := by
    rw [BitVec.toNat_add, BitVec.toNat_add, e48, BitVec.toNat_ofNat]; omega
  have eb : (RP + (R .x22 <<< 5 + R .x24) + 40#64).toNat = RP.toNat + (48 * t + 40) := by
    rw [BitVec.toNat_add, BitVec.toNat_add, e48, BitVec.toNat_ofNat]; omega
  have e192 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by tn
  have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  rv_introT hR
  rv_symT hp stop [744] with [hL, hlim] using [hcs', hdot']
  · obtain ⟨-, hRX, -⟩ := hX.down
    have e0 : (RP + BitVec.ofNat 64 (48 * t)).toNat = RP.toNat + 48 * t := toNat_add_ofNat (by omega)
    have e24 : (RP + BitVec.ofNat 64 (48 * t) + 24#64).toNat = RP.toNat + 48 * t + 24 := by
      rw [toNat_add_ofNat (by omega), e0]
    have eA : RP + (R .x22 <<< 5 + R .x24) + 32#64 = RP + BitVec.ofNat 64 (48 * t) + 24#64 + 8#64 :=
      BitVec.eq_of_toNat_eq (by rw [ea, toNat_add_ofNat (by omega), e24]; omega)
    have eB : RP + (R .x22 <<< 5 + R .x24) + 40#64 = RP + BitVec.ofNat 64 (48 * t) + 24#64 + 16#64 :=
      BitVec.eq_of_toNat_eq (by rw [eb, toNat_add_ofNat (by omega), e24]; omega)
    obtain ⟨hlen, hpl⟩ := hRX t (by omega)
    rw [Runtime.VecHdrT.vecLen_eq, ← eB] at hlen
    rw [Runtime.VecHdrT.vecPtr_eq, ← eA] at hpl
    have hr := room hCB hx2 (t := t) (by omega)
    have h39 : 39 ≤ pT (nF regs) := by unfold pT; omega
    unfold CsPreB Layout.ConstraintsB.PreB
    refine ⟨?_, ?_, ?_, ?_⟩
    · have key : ∀ r : Reg → Word, CsPre env r M → Layout.ConstraintsT.PreT env r M := fun r h => by
        unfold CsPre at h; exact h
      refine key _ (cspre_of hW hlim h16 ?_ ?_ ?_) <;> simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
        ↓reduceIte]
      exact (row_slice (j := t) hRo (by omega) hnM (by rw [ea]; omega) (by rw [eb]; omega)).1
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      rw [hlen, h25]
      intro h4
      rw [h4]
      decide
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      rw [hlen]
      exact hpl
    · unfold Fits Layout.JumpConstraintsB.jcBudget
      omega
  · have hn1 := hret1_14.1
    have hn1' := hret1_14.2.1
    unfold CsPostB Layout.ConstraintsOwnT.PostT Layout.ConstraintsT.PostT Layout.ConstraintsBL.LenNc at hret1_16
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hret1_16
    obtain ⟨⟨⟨⟨hV, -⟩, h8⟩, hLen⟩, -⟩ := hret1_16
    obtain ⟨hbuf, -, -⟩ := Layout.FormReprT.vecT_buf hV
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq] at hbuf h8
    rw [Runtime.VecHdrT.vecLen_eq] at hLen
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbuf h8 hLen
    have hge := hW.next_ge
    have hE := env.heapEnd.isLt
    obtain ⟨o, w1⟩ := cp_slice (X := m1) (sp := top + 18446744073709551280#64) (o := R .x20)
      (k := (R .x21).toNat) hC.cp (by omega) (by omega) (by omega)
    refine dtpre_of ?_ ?_ ?_ ?_ ?_ <;> simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    · exact BitVec.eq_of_toNat_eq (by rw [hLen, h25, h21])
    · rw [h28]; exact o
    · rcases hbuf with h0 | ⟨-, hlv, -⟩
      · rw [h0, h8 h0]; refine ⟨.inl ?_, ?_⟩ <;> simp only [BitVec.toNat_ofNat] <;> omega
      · unfold Env.Live at hlv; exact ⟨.inl (by omega), by omega⟩
    · rw [h28]; exact w1
    · rcases hbuf with h0 | ⟨h1, hlv, h3⟩
      · exact .inl h0
      · unfold Env.Live at hlv; exact .inr ⟨.inl ⟨h1, by omega⟩, h3⟩
  · obtain ⟨hP, hRX, hG⟩ := hX.down
    obtain ⟨P1, -⟩ := pmB_call hC ⟨hP, hRX, hG⟩ hlim hret1_14 hret1_17 hret1_15 (fun a ha => by
      simp only [SretVecOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.Vec.byteSize] at ha
      rw [e192] at ha; exact ⟨by omega, by omega⟩) keep1_1 hx2
    obtain ⟨P2, -⟩ := pmB_call hC P1 hlim hret2_14 hret2_17 hret2_15 (fun _ h => h.elim)
      (fun a h _ => keep2_1 a h) hx2
    unfold CsPostB at hret1_16
    have hn1 := hret1_16.2
    obtain h0 | ⟨hFw, -⟩ := hC.forms.1
    · omega
    have hlF := hFw.lt
    refine hok _ _ ⟨⟨⟨rfl, rfl, ?_⟩, ?_, ?_, ?_, ?_, htZ, hZL, hZn, hZf, P2.1⟩, P2.2.1, P2.2.2, by omega, hn, hZ, ?_⟩
    · rw [Tactic.rf_get_x26]
    · rw [Tactic.rf_get_x8, BitVec.toNat_add, e48]; omega
    · rw [Tactic.rf_get_x24, h20', BitVec.toNat_add, BitVec.toNat_add, shl_toNat (by omega), h22, h24]; omega
    · rw [Tactic.rf_get_x22]; exact h22
    · rw [Tactic.rf_get_x27]; exact h27
    · rw [Tactic.rf_get_x18]
      show _ = ncSum regs m t + ncOf (opN regs m t)
      omega

end Rv64mc.Proof.Bus.TableSumcheckB

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.tb_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.tb_okB
