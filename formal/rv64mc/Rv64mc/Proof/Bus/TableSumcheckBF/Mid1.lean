/-
  Rv64mc.Proof.Bus.TableSumcheckBF.Mid1

  `TableSumcheckBP.Mid1` restated in namespace `BF`, over `TableSumcheckBF.Defs`' `RowsXP`.

  A pass of `table_sumcheck`'s terminal loop with the rows' points (`TableSumcheckBP`), its start and constraints:
  `TableSumcheckB`'s `ta_okB` and `tb_okB` over the invariants with the points. What a pass's middle carries is `PMP`
  (`PMB` with `RowsXP`), kept across calls and stores by `rowsXP_keepR` as `PMB` is by `rowsX_keepR`.

  ## Main definitions

  * `PMP`, `S349XP`, `S372P`

  ## Main results

  * `ta_okP`, `pmP_call`, `pmP_slot`, `pmP_buf`, `tb_okP`
-/

import Rv64mc.Proof.Bus.TableSumcheckBF.Defs

namespace Rv64mc.Proof.Bus.TableSumcheckB.BF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.SavedT (Saved)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Keccak.TryFromFnT (SliceT)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Spec.Bus (FormsAt)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Bus.TableSumcheckT
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

-- One executor run over the pass's start, with the facts refuting `slice_index_fail` carried through it.
set_option maxHeartbeats 360000 in
set_option rv_sym.heap true in
/-- **A pass's start with no abort** (instructions 330 to 348): the spills, the weight, the kind, `n_constraints`,
    the range check refuted. -/
theorem ta_okP (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 336 + needC ≤ need)
    (hnc : NcW env p L.nConstraints.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {W RP : Word} {n Z t : Nat}
    (hok : ∀ R M, S349P env ret top regs m W RP n Z t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 698, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, L6P env ret top regs m W RP n Z t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 660, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hI, hTX, hRX, hnm, hZ, h20⟩
  have hP := pm_of hI
  obtain ⟨hR, h22, h27, htZ, hZL, hZn, hZf, -⟩ := hI
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  obtain ⟨hB, -, -, -, hWt⟩ := id hP
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  clear hB
  obtain h0 | ⟨hTw, hTa⟩ := hC.tab
  · have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat] at this
    omega
  have hlT := hTw.lt
  obtain h0 | ⟨hWw, hWa, -, -⟩ := hWt
  · omega
  have hlW := hWw.lt
  have hX := PLift.up (And.intro hP (And.intro hTX (And.intro hRX hZ)))
  clear hP hTX hRX
  obtain ⟨hB, ⟨-, -, h30, -⟩, -, -, -⟩ := id hX.down.1
  have htH : t < nH regs := by rw [hZ] at htZ; simp only [zN] at htZ; omega
  have htT : t < nT regs := by rw [hZ] at htZ; simp only [zN] at htZ; omega
  have hlow : (regs .x11).toNat + 80 * (regs .x12).toNat ≤ (env.next m).toNat :=
    hCB.shape.tabLow.resolve_left (by omega)
  have hs4 : (R .x22 <<< 4).toNat = 16 * t := by rw [shl_toNat (by omega), h22]; rfl
  have hs6 : (R .x22 <<< 6).toNat = 64 * t := by rw [shl_toNat (by omega), h22]; rfl
  have e3 : (regs .x11 + (R .x22 <<< 6 + R .x22 <<< 4) + 72#64).toNat = (regs .x11).toNat + (80 * t + 72) := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, hs4, hs6, BitVec.toNat_ofNat]; omega
  have e400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
  have e408 : (top + 18446744073709551408#64).toNat = top.toNat - 208 := by tn
  have e416 : (top + 18446744073709551416#64).toNat = top.toNat - 200 := by tn
  have hop : M.getMem (regs .x11 + (R .x22 <<< 6 + R .x22 <<< 4) + 72#64) =
      m.getMem (regs .x11 + BitVec.ofNat 64 (80 * t + 72)) := by
    rw [keep_low hC hx2 hB (by omega) (by omega) (by rw [e3]; omega)]
    exact congrArg (MachineState.getMem m) (BitVec.eq_of_toNat_eq (by rw [e3, toNat_add_ofNat (by omega)]))
  have hsum := (ncSum_mono (regs := regs) (m := m) (by omega : t + 1 ≤ zN regs)).trans hCB.shape.nc
  rw [ncSum] at hsum
  simp only [ncOf, opN] at hsum
  have h28 := (regs .x28).isLt
  have hY := PLift.up (And.intro hop hsum)
  clear hop hsum hB hlow htT hs6
  rv_introT hR
  rv_symT hp stop [698, 994] with [hL, hlim] using [hnc]
  all_goals obtain ⟨hop, hsum⟩ := hY.down
  rotate_right 4
  · rw [hop]; exact hCB.shape.op t htH
  · exfalso
    rw [hop, BitVec.lt_def, add_toNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc
    omega
  · exfalso
    rw [hop, h30, BitVec.lt_def, add_toNat (by omega)] at hc
    omega
  · obtain ⟨hP, hTX, hRX, -⟩ := hX.down
    have hRo := hP.2.2.2.1
    obtain ⟨P1, n1⟩ := pm_slot (c := 18446744073709551408#64) (v := R .x13) hC hP hlim (by decide) (by decide)
      (by tn) (by tn)
    obtain ⟨P2, n2⟩ := pm_slot (c := 18446744073709551416#64) (v := R .x14) hC P1 hlim (by decide) (by decide)
      (by tn) (by tn)
    obtain ⟨P3, n3⟩ := pm_slot (c := 18446744073709551400#64) (v := ((M.setMem (top + 18446744073709551408#64)
      (R .x13)).setMem (top + 18446744073709551416#64) (R .x14)).getMem (W + R .x22 <<< 4)) hC P2 hlim
      (by decide) (by decide) (by tn) (by tn)
    obtain ⟨P4, -⟩ := pm_call hC P3 hlim hret1_14 hret1_18 hret1_15 (fun _ h => h.elim) (fun a h _ => keep1_1 a h)
      hx2
    have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
    have htr := hC.hT
    have htl := (hC.lts (by omega)).2.1
    have hG : Ground m1 (tr m top) false := by
      show MachineState.getMem m1 _ = 0#64
      rw [keep1_1 _ (Tactic.le_of_toNat (by rw [hsp]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
      exact hTX.1
    have hk : ∀ b : Word, b.toNat < (env.next M).toNat → MachineState.getMem m1 b = M.getMem b := fun b hb => by
      rw [keep1_2 b (.inl (by rw [n3, n2, n1]; exact hb)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := by
      have := hret1_14.1; rw [n3, n2, n1] at this; exact this
    have e := nowrap hc_1
    rw [BitVec.le_def, h30] at hc
    refine hok _ _ ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, htZ, hZL, hZn, hZf, P4⟩, ⟨hG, ?_⟩,
      rowsXP_keep hRX hRo hn1 hk, hnm, hZ, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · rw [Tactic.rf_get_x26]
    · rw [Tactic.rf_get_x22]; exact h22
    · rw [Tactic.rf_get_x24, shl_toNat (by omega), h22]; rfl
    · rw [Tactic.rf_get_x27]; exact h27
    · rw [Tactic.rf_get_x20, Tactic.rf_get_x21, Tactic.rf_get_x18, e]; omega
    · rw [Tactic.rf_get_x18]; exact hc
    · have := hTX.2; omega
    · rw [Tactic.rf_get_x20]; exact h20
    · rw [Tactic.rf_get_x21, hop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · rw [Tactic.rf_get_x25, hop]
  all_goals
    have e1 : (W + R .x22 <<< 4).toNat = W.toNat + 16 * t := by rw [BitVec.toNat_add, hs4]; omega
    have e2 : (W + R .x22 <<< 4 + 8#64).toNat = W.toNat + (16 * t + 8) := by
      rw [BitVec.toNat_add, e1, BitVec.toNat_ofNat]; omega
    first
      | exact inWin_at hWw hW e1 (by omega)
      | exact inWin_at hWw hW e2 (by omega)
      | (rw [e1]; have := hWa; omega)
      | (rw [e2]; have := hWa; omega)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {W RP : Word} {n : Nat}

/-! ### What a pass's middle carries -/

/-- **`PM`, the rows' values and points and no ground challenge waiting.** -/
def PMP (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n : Nat)
    (M : MachineState) : Prop :=
  PM env ret top regs m W RP n M ∧ RowsXP env regs m M RP n ∧ Ground M (tr m top) false

/-- **`PMP` across a call** from `sp` writing at most the frame's slot `[sp + 0x90, sp + 0xa8)` and what it
    allocates (`pm_call`). -/
theorem pmP_call {X : MachineState} {out' : Word → Prop} (hC : Ctx env top regs m)
    (hP : PMP env ret top regs m W RP n M) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551280#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → top.toNat - 192 ≤ a.toNat ∧ a.toNat < top.toNat - 168)
    (hk : ∀ a : Word, top + 18446744073709551280#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a)
    (hx2 : regs .x2 = top) :
    PMP env ret top regs m W RP n X ∧
      ∀ a : Word, top.toNat - 336 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a := by
  obtain ⟨hP, hRX, hG⟩ := hP
  have hl := env.layout
  have hnM := hP.1.1.1.2.1
  have hRo := hP.2.2.2.1
  obtain ⟨P1, rd⟩ := pm_call hC hP hlim hf hc hs hout hk hx2
  have hnX := P1.1.1.1.2.1
  refine ⟨⟨P1, rowsXP_keepR hRX hRo hf.1 fun h0 b hb => ?_, ?_⟩, rd⟩
  · rcases hRo.1 with h | ⟨-, -, -, hR⟩
    · omega
    exact hf.getMem_below_next hnM (by omega) fun ha => by have := hout b ha; omega
  · unfold Ground at hG ⊢
    rw [← hG]
    exact tag_keep hC hlim hnX (fun a ha => .inl (by have := hout a ha; omega)) rd

/-- **`PMP` across a store into the frame** at `top + c` (`pm_slot`). -/
theorem pmP_slot {c v : Word} (hC : Ctx env top regs m) (hP : PMP env ret top regs m W RP n M)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) (hc1 : c ∉ TableSumcheckT.tcCs)
    (hc2 : c ∉ [18446744073709551488#64, 18446744073709551496#64, 18446744073709551504#64])
    (hlo : top.toNat - 336 ≤ (top + c).toNat) (hhi : (top + c).toNat + 112 ≤ top.toNat) :
    PMP env ret top regs m W RP n (M.setMem (top + c) v) ∧ env.next (M.setMem (top + c) v) = env.next M := by
  obtain ⟨hP, hRX, hG⟩ := hP
  have hl := env.layout
  have hnM := hP.1.1.1.2.1
  have hRo := hP.2.2.2.1
  have hT := hC.hT
  obtain ⟨P1, n1⟩ := pm_slot hC hP hlim hc1 hc2 hlo hhi
  refine ⟨⟨P1, rowsXP_keepR hRX hRo (by rw [n1]) fun h0 b hb => ?_, ?_⟩, n1⟩
  · rcases hRo.1 with h | ⟨-, -, -, hR⟩
    · omega
    exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  · unfold Ground at hG ⊢
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    exact hG

/-- **`PMP` across a store into what the pass allocated** (`pm_buf`). -/
theorem pmP_buf {a v : Word} (hC : Ctx env top regs m) (hP : PMP env ret top regs m W RP n M)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) (hlo : (env.next m).toNat ≤ a.toNat)
    (hhi : a.toNat + 8 ≤ (env.next M).toNat)
    (hR : (regs .x12).toNat = 0 ∨ RP.toNat + 48 * (regs .x12).toNat ≤ a.toNat) :
    PMP env ret top regs m W RP n (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  obtain ⟨hP, hRX, hG⟩ := hP
  have hl := env.layout
  have hnM := hP.1.1.1.2.1
  have hRo := hP.2.2.2.1
  have hT := hC.hT
  obtain ⟨P1, n1⟩ := pm_buf hC hP hlim hlo hhi hR
  refine ⟨⟨P1, rowsXP_keepR hRX hRo (by rw [n1]) fun h0 b hb =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), ?_⟩, n1⟩
  unfold Ground at hG ⊢
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  exact hG

/-! ### The constraints -/

/-- **`S349P` and the table's opcode in `x25`** (loaded by the pass's start, `ta_ok`). -/
def S349XP (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  S349P env ret top regs m W RP n Z t R M ∧ (R .x25).toNat = opN regs m t

/-- Instruction 372, after the constraints' `dot`: `S372`, `PMP`'s additions, `NEXT` within `cR + t pT + 39`, the
    zip's length, the next cursor (`x18`). -/
def S372P (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  S372 env ret top regs m W RP n Z t R M ∧ RowsXP env regs m M RP n ∧ Ground M (tr m top) false ∧
    (env.next M).toNat ≤ (env.next m).toNat + (cR (eqN regs m) (nT regs) + t * pT (nF regs) + 39) ∧
    n = min (nT regs) (nH regs) ∧ Z = zN regs ∧ (R .x18).toNat = ncSum regs m (t + 1)

set_option rv_sym.heap true in
/-- **The constraints and their `dot` with no abort** (instructions 349 to 371). -/
theorem tb_okP (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needD : Nat} (hnC : 336 + needC ≤ need) (hnD : 336 + needD ≤ need)
    (hcs : CsW env p L.constraints.idx needC)
    (hdot : DtW env p L.dot.idx needD)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {W RP : Word} {n Z t : Nat}
    (hok : ∀ R M, S372P env ret top regs m W RP n Z t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 744, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S349XP env ret top regs m W RP n Z t R M →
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
    obtain ⟨hlen, hpl⟩ := hRX.rx t (by omega)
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
    obtain ⟨P1, -⟩ := pmP_call hC ⟨hP, hRX, hG⟩ hlim hret1_14 hret1_17 hret1_15 (fun a ha => by
      simp only [SretVecOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.Vec.byteSize] at ha
      rw [e192] at ha; exact ⟨by omega, by omega⟩) keep1_1 hx2
    obtain ⟨P2, -⟩ := pmP_call hC P1 hlim hret2_14 hret2_17 hret2_15 (fun _ h => h.elim)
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


end Rv64mc.Proof.Bus.TableSumcheckB.BF

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.BF.tb_okP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.BF.tb_okP
