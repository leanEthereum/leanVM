/-
  Rv64mc.Proof.Bus.TableSumcheckB.W

  `weights` in `table_sumcheck`'s proof with no abort (`TableSumcheckT.W`'s, instructions 142 to 202):
  `vec![ONE; tables.len()]` (`w0_okB`, within `64 t + 160`, so `NEXT` within `c5`), then for each of the point's
  `N` variables (`l3B`) the product into every weight of a height (`l4B`, `E::mul` keeping `NEXT`), to instruction
  203 (`S203B`). Both bounds checks pass: `equality_point[variable]` since `variable < N ≤ eqN` (`NX`), and
  `weights[index]` since every height index is below `nH ≤ nT` (`Shape.hT`), so neither reaches
  `panic_bounds_check`. The stores write the frame and the weights' fresh buffer, below the transcript's ground tag.

  ## Main definitions

  * `L3B`, `L4B`

  ## Main results

  * `mul_next`, `tx_step`, `w0_okB`, `l4B`, `nx_okB`, `l3B`, `w_okB`
-/

import Rv64mc.Proof.Bus.TableSumcheckB.Point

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

/-- `E::mul`'s second contract as the weights' loop takes it: `NEXT` kept. -/
theorem mul_next {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : MuW env p i need) :
    HoldsT env p i need (fun _ _ => True) (fun _ m _ m' => (env.next m').toNat ≤ (env.next m).toNat) :=
  fun Q ret top rest regs m hpre hstop hk =>
    h Q ret top rest regs m hpre hstop fun r' m' ⟨⟨h1, h2, h3, h4⟩, h5⟩ =>
      hk r' m' ⟨⟨h1, h2, h3, by have := h4.2; omega⟩, h5⟩

/-- The room for `c5` from the entry's fit. -/
theorem fit_c5E {env : Env} {top : Word} {regs : Reg → Word} {m : MachineState} (hCB : CtxB env top regs m)
    (hx2 : regs .x2 = top) : (env.next m).toNat + c5 (eqN regs m) (nT regs) ≤ env.heapEnd.toNat := by
  have h := hCB.fit
  have : c5 (m.getMem top).toNat (nT regs) ≤ ts (m.getMem top).toNat (nT regs) (nF regs) := by
    obtain ⟨-, -, -, -, h5, h6, -, -⟩ := ts_vals (m.getMem top).toNat (nT regs) (nF regs)
    have : c6 (m.getMem top).toNat (nT regs) ≤ ts (m.getMem top).toNat (nT regs) (nF regs) := by
      unfold ts cR; omega
    omega
  show (env.next m).toNat + c5 (m.getMem (regs .x2)).toNat (nT regs) ≤ _
  rw [hx2]; omega

/-- `c5` beside `c4`. -/
theorem c5_eq (e t : Nat) : c5 e t = c4 e + (64 * t + 160) := rfl

/-- The weights' outer loop head with no abort: `L3`, `TX` within `c5`, the point's length `NX`. -/
def L3B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W : Word) (v : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  L3 env ret top regs m P N W v R M ∧ TX env top m (c5 (eqN regs m) (nT regs)) M ∧ NX regs m N.toNat

set_option rv_sym.heap true in
/-- **`vec![ONE; tables.len()]` with no abort** (instructions 142 to 162): to the outer loop's head, or with no
    variables to instruction 203. -/
theorem w0_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF : Nat} (hnF : 336 + needF ≤ need)
    (hfe : FeW env p L.e_AsSpecFromElem_FromElemGlobal.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {P N : Word}
    (hloop : ∀ W R M, L3B env ret top regs m P N W 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 332, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ W R M, S203B env ret top regs m P N W R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 406, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S142B env ret top regs m P N R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 284, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hF, hPt⟩, hTX, hNX⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hfit : (env.next m).toNat + c5 (eqN regs m) (regs .x12).toNat ≤ env.heapEnd.toNat := fit_c5E hCB hx2
  have hc5 : c5 (eqN regs m) (regs .x12).toNat = c4 (eqN regs m) + (64 * (regs .x12).toNat + 160) := rfl
  have hN0 := hTX.2
  rv_introT hR
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hPt (And.intro hTX hNX))))
  clear hB hF hPt hTX hNX
  rv_symT hp stop [332, 406] with [hL, hlim] using [hfe]
  all_goals
    obtain ⟨hB, hF, hPt, hTX, hNX⟩ := hX.down
    obtain ⟨b1, n1⟩ := base_slot (a := top + 18446744073709551360#64) (v := regs .x12) hC hB hlim (by tn) (by tn)
  · unfold Fits Runtime.FromElemB.feBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [n1]; omega
  all_goals
    have F1 := hF.store (c := 18446744073709551360#64) (v := regs .x12) (by decide)
    obtain ⟨hB1, rd1⟩ := base_callF hC b1 hlim hret1_14 hret1_25 hret1_15 (fun a ha => by
      simp only [SretVecOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.Vec.byteSize] at ha
      rw [show (top + 18446744073709551464#64).toNat = top.toNat - 152 by tn] at ha
      exact .inl ⟨by omega, by omega⟩) keep1_1 hx2
    have nso : ∀ a : Word, top.toNat - 336 ≤ a.toNat →
        (a.toNat + 8 ≤ top.toNat - 152 ∨ top.toNat - 128 ≤ a.toNat) →
        m1.getMem a = (M.setMem (top + 18446744073709551360#64) (regs .x12)).getMem a := fun a h1 h2 =>
      rd1 a h1 fun ha => by
        simp only [SretVecOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
          Layouts.Vec.byteSize] at ha
        rw [show (top + 18446744073709551464#64).toNat = top.toNat - 152 by tn] at ha
        omega
    have F2 : FW top regs P N m1 := F1.keep (by omega) fun a h1 h2 => nso a h1 (by omega)
    have hV : VecT env m1 (top + 18446744073709551464#64) 16 :=
      ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
    have hW1 := pok_of_vec hV hret1_22 hret1_23 (hn0.trans_eq (congrArg _ n1).symm) hret1_14.2.1
    rw [Runtime.VecHdrT.vecPtr_eq] at hW1
    rw [Runtime.VecHdrT.vecLen_eq] at hret1_22
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hW1 hret1_22
    have W1 : WW top regs (m1.getMem (top + 18446744073709551472#64)) m1 := by
      refine ⟨?_, rfl, hret1_22⟩
      rw [nso _ (by tn) (by left; tn), MachineState.getMem_setMem_eq]
    have hP1 : PointOk env m m1 P N := hPt.mono (by have := hret1_14.1; rw [n1] at this; omega)
    have g1 := tag_call hC hlim (fun a ha => by
      simp only [SretVecOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.Vec.byteSize] at ha
      rw [show (top + 18446744073709551464#64).toNat = top.toNat - 152 by tn] at ha
      omega) keep1_1 (tag_set (a := top + 18446744073709551360#64) (v := regs .x12) hC hTX.1 (by tn))
    have hN1 := hret1_24
    unfold Runtime.FromElemB.feBudget at hN1
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hN1
    have hT1 : TX env top m (c5 (eqN regs m) (nT regs)) m1 := ⟨g1, by show _ ≤ _ + c5 _ (regs .x12).toNat; omega⟩
  · obtain ⟨f70, f58, f80, f78, f88, f48, f38, f30, f18, f10, f28, f20, f40, f60⟩ := F2
    rw [hF.2.2.2.2.2.2.2.2.2.2.2.2.2] at hc
    exact hok _ _ _
      ⟨⟨rfl, hB1, ⟨f70, f58, f80, f78, f88, f48, f38, f30, f18, f10, f28, f20, f40, f60⟩, W1, hP1, hW1⟩, hT1, hNX⟩
  · obtain ⟨b2, n2⟩ := base_slot (a := top + 18446744073709551384#64)
      (v := m1.getMem (top + 18446744073709551472#64) + 8#64) hC hB1 hlim (by tn) (by tn)
    have F3 := F2.store (c := 18446744073709551384#64) (v := m1.getMem (top + 18446744073709551472#64) + 8#64)
      (by decide)
    have hN : N.toNat ≠ 0 := fun h => hc (by rw [hF.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact BitVec.eq_of_toNat_eq h)
    obtain h0 | ⟨hPw, hPa, hPl, hPh⟩ := hP1
    · exact absurd h0 hN
    have hlP := hPw.lt
    obtain ⟨f70, f58, f80, f78, f88, f48, f38, f30, f18, f10, f28, f20, f40, f60⟩ := F2
    obtain ⟨w1, w2, w3⟩ := W1
    refine hloop (m1.getMem (top + 18446744073709551472#64)) _ _
      ⟨⟨⟨rfl, ?_, ?_⟩, ?_, ?_, ?_, by omega, by omega, b2, F3, ?_, ?_, ?_, ?_⟩,
        ⟨tag_set hC hT1.1 (by tn), by rw [n2]; exact hT1.2⟩, hNX⟩
    all_goals try simp only [Tactic.rf]
    · exact w3
    · rw [hF.2.2.1]
    · rfl
    · rw [hF.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega
    · rw [hF.2.2.2.2.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.2.2.2.2, BitVec.toNat_add, BitVec.toNat_shiftLeft,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
      omega
    · exact ⟨by rw [Transcript.getMem_setMem_off (by decide)]; exact w1,
        by rw [Transcript.getMem_setMem_off (by decide)], by rw [Transcript.getMem_setMem_off (by decide)]; exact w3⟩
    · exact MachineState.getMem_setMem_eq
    · exact .inr ⟨hPw, hPa, hPl, by rw [n2]; exact hPh⟩
    · exact hW1.mono (by rw [n2])

/-- The weights' inner loop head with no abort: `L4`, `TX` within `c5`, the point's length `NX`. -/
def L4B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W : Word) (v j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  L4 env ret top regs m P N W v j R M ∧ TX env top m (c5 (eqN regs m) (nT regs)) M ∧ NX regs m N.toNat

/-- **`TX` across `E::mul`** (keeping `NEXT` and every word from `sp` up) **and the product's two stores** into what
    the function allocated. -/
theorem tx_step {env : Env} {top : Word} {regs : Reg → Word} {m M X : MachineState} {a b v w : Word} {c : Nat}
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) (hT : TX env top m c M)
    (hn : (env.next X).toNat ≤ (env.next M).toNat)
    (hk : ∀ a : Word, top + 18446744073709551280#64 ≤ a → X.getMem a = M.getMem a)
    (ha : a.toNat + 16 ≤ env.heapEnd.toNat) (hb : b.toNat = a.toNat + 8) :
    TX env top m c ((X.setMem a v).setMem b w) := by
  have hl := env.layout
  have na : a ≠ env.nextAddr := fun e => by rw [e] at ha; omega
  have nb : b ≠ env.nextAddr := fun e => by rw [e] at hb; omega
  refine ⟨tag_set hC (tag_set hC (tag_call (out' := fun _ => False) hC hlim (fun _ h => h.elim)
    (fun a h _ => hk a h) hT.1) (by omega)) (by omega), ?_⟩
  rw [Tactic.next_setMem nb, Tactic.next_setMem na]
  have := hT.2
  omega

set_option hygiene false in
/-- After `E::mul` in the weights' inner loop: the product's stores' facts (`wstep`, `tx_step`). -/
local macro "wpre" r:ident hf:ident hn:ident hc:ident hs:ident hk:ident : tactic => `(tactic| (
      obtain ⟨hB, hF, hWW, h68, hPt, hWt, hTX, hNX⟩ := hX.down
      have hjx : j < (regs .x12).toNat := by
        have := last_eq (n := regs .x14) (by omega) (by omega)
        rw [BitVec.lt_def] at hc_1; omega
      have h25 := h25.resolve_left (by omega)
      have hWb : W.toNat + 16 * (regs .x12).toNat ≤ env.heapEnd.toNat := by
        have := hB.1.1.2.1
        rcases hWt with h0 | ⟨-, -, -, h⟩
        · omega
        · omega
      have e8 : (R .x25 + 18446744073709551608#64).toNat = W.toNat + 16 * j := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hT2 := tx_step (v := $r .x10) (w := $r .x11) (a := R .x25 + 18446744073709551608#64) (b := R .x25) hC
        hlim hTX $hn $hk (by have : j + 1 ≤ (regs .x12).toNat := hjx; omega) (by omega)
      obtain ⟨b2, F2, W2, h682, P2, W2'⟩ := wstep (v := $r .x10) (w := $r .x11)
        (a := R .x25 + 18446744073709551608#64) (b := R .x25) hC hx2 hlim hB hF hWW h68 hPt hWt
        $hf $hc $hs $hk e8 (by omega) hjx))

set_option hygiene false in
/-- The weights' inner loop's exit after `E::mul`: on to instruction 163. -/
local macro "wok" : tactic => `(tactic| (
      refine hok _ _ ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, hvN, hvE, b2, F2, W2, h682, P2, W2'⟩, hT2, hNX⟩, hvE'⟩
      all_goals simp only [Tactic.rf]
      · exact h8
      · exact h24
      · exact h18))

set_option hygiene false in
/-- The weights' inner loop's step after `E::mul`: back to the head. -/
local macro "wloop" : tactic => `(tactic| (
      have e22 : (R .x22 + 18446744073709551608#64).toNat = 8 * ((regs .x14).toNat - (j + 1)) := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hj1 : j + 1 < (regs .x14).toNat := by
        refine Nat.lt_of_le_of_ne (by omega) fun h => hc (BitVec.eq_of_toNat_eq ?_)
        rw [e22]; simp only [BitVec.toNat_ofNat]; omega
      refine ih (k - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, hvN, hvE, b2, F2, W2,
        h682, P2, W2'⟩, hvE', ?_, ?_, ?_, hj1⟩, hT2, hNX⟩
      all_goals simp only [Tactic.rf]
      · exact h8
      · exact h24
      · exact h18
      · exact e22
      · right; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **The weights' inner loop with no abort**, from its head: the weight of height `j` times the variable's factor
    (`E::mul`), back to the head or on to instruction 163; the bounds check passes since the heights' last index
    is below `nH ≤ nT`, the weights' length. -/
theorem l4B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 336 + needM ≤ need) (hmul : MuW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {P N W : Word} {v : Nat}
    (hok : ∀ R M, L3B env ret top regs m P N W v R M ∧ v < (m.getMem top).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 326, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ j, k = (regs .x14).toNat - j ∧ L4B env ret top regs m P N W v j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 394, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa)
    (fun k R M => ∃ j, k = (regs .x14).toNat - j ∧ L4B env ret top regs m P N W v j R M)
    fun k R M ⟨j, hk, hI, hTX, hNX⟩ ih => ?_
  obtain ⟨⟨hR, h8, h24, h18, hvN, hvE, hB, hF, hWW, h68, hPt, hWt⟩, hvE', h22, h25, h19, hj⟩ := hI
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hmul' := mul_next hmul
  have hHT : (regs .x14).toNat ≤ (regs .x12).toNat := hCB.shape.hT
  clear hCB
  obtain h0 | ⟨hHw, hHa⟩ := hC.log
  · exact absurd (congrArg BitVec.toNat h0) (by simp only [BitVec.toNat_ofNat]; omega)
  have hlH := hHw.lt
  have hend := hW.heapEnd_le
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hWW (And.intro h68 (And.intro hPt (And.intro hWt
    (And.intro hTX hNX)))))))
  clear hB hF hWW h68 hPt hWt hTX hNX
  rv_introT hR
  rv_symT hp stop [394, 326, 986] through [366] with [hL, hlim] using [hmul']
  · exfalso
    have := last_eq (n := regs .x14) (by omega) (by omega)
    rw [BitVec.le_def] at hc
    omega
  all_goals try (
    obtain ⟨-, -, -, -, -, hWt, -, -⟩ := hX.down
    have hjx : j < (regs .x12).toNat := by
      have := last_eq (n := regs .x14) (by omega) (by omega)
      rw [BitVec.lt_def] at hc_1; omega
    rcases hWt with h0 | ⟨hWw, hWa, hW1, hW2⟩
    · omega
    have hlW := hWw.lt
    unfold InWin at hWw
    first
      | (rw [inWindow_iff, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      | (rw [inWindow_iff]; omega)
      | omega)
  · wpre r1 hret1_14 hret1_16 hret1_17 hret1_15 keep1_1
    wok
  · wpre r1 hret1_14 hret1_16 hret1_17 hret1_15 keep1_1
    wloop
  · wpre r2 hret2_14 hret2_16 hret2_17 hret2_15 keep2_1
    wok
  · wpre r2 hret2_14 hret2_16 hret2_17 hret2_15 keep2_1
    wloop

set_option rv_sym.heap true in
/-- **The next variable with no abort** (instructions 163 to 165): back to the outer loop's head, or after the last
    on to instruction 203. -/
theorem nx_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) {P N W : Word} {v : Nat}
    (hnext : ∀ R M, L3B env ret top regs m P N W (v + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 332, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, S203B env ret top regs m P N W R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 406, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, L3B env ret top regs m P N W v R M ∧ v < (m.getMem top).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 326, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨hR, h8, h24, h18, hvN, hvE, hB, hF, hWW, h68, hPt, hWt⟩, hTX, hNX⟩, hvE'⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hWW (And.intro h68 (And.intro hPt (And.intro hWt
    (And.intro hTX hNX)))))))
  have hc0 := hB.1.2.1
  clear hB hF hWW h68 hPt hWt hTX hNX
  rv_introT hR
  rv_symT hp stop [332, 406] with [hlim]
  all_goals
    obtain ⟨hB, hF, hWW, h68, hPt, hWt, hTX, hNX⟩ := hX.down
    have hPb : P.toNat + 16 * N.toNat < 2 ^ 64 := by
      rcases hPt with h0 | ⟨h, -⟩
      · omega
      · exact h.lt
    have e24 : (R .x24 + 16#64).toNat = P.toNat + 16 * (v + 1) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · exact hok _ _ ⟨⟨rfl, hB, hF, hWW, hPt, hWt⟩, hTX, hNX⟩
  · have hv1 : v + 1 < N.toNat :=
      Nat.lt_of_le_of_ne (by omega) fun h => hc (BitVec.eq_of_toNat_eq (by rw [e24, h18, h]))
    refine hnext _ _ ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, h18, hv1, by omega, hB, hF, hWW, h68, hPt, hWt⟩, hTX, hNX⟩
    all_goals simp only [Tactic.rf]
    · rw [BitVec.toNat_add, h8, BitVec.toNat_ofNat]; omega
    · exact e24

/- The executor's run over the outer loop's body (the variable's check, the equality point's and the point's loads,
   to the inner loop's head or the next variable) costs more than the default heartbeats, even with every window it
   asks given beforehand. -/
set_option maxHeartbeats 950000 in
set_option rv_sym.heap true in
/-- **The weights' outer loop with no abort**, from its head: the variable's bounds check passes (`v < N ≤ eqN`),
    then its heights (`l4B`) and the next variable (`nx_okB`), or on to instruction 203. -/
theorem l3B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 336 + needM ≤ need) (hmul : MuW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {P N W : Word}
    (hok : ∀ R M, S203B env ret top regs m P N W R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 406, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ v, k = N.toNat - v ∧ L3B env ret top regs m P N W v R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 332, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => ∃ v, k = N.toNat - v ∧ L3B env ret top regs m P N W v R M)
    fun k R M ⟨v, hk, hI, hTX, hNX⟩ ih => ?_
  obtain ⟨hR, h8, h24, h18, hvN, hvE, hB, hF, hWW, h68, hPt, hWt⟩ := hI
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hend := hW.heapEnd_le
  have hvl : v < (m.getMem top).toNat := by
    have := hNX.2
    have e : eqN regs m = (m.getMem top).toNat := by show (m.getMem (regs .x2)).toNat = _; rw [hx2]
    omega
  obtain ⟨hEw, hEa⟩ := hC.eq.resolve_left fun h => by rw [h] at hvl; simp at hvl
  have hlE := hEw.lt
  have hs : (R .x8 <<< 4).toNat = 16 * v := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have hnA := hW.nextAddr_ge
  have hxw : 0x10000000 ≤ (M.getMem (top + 18446744073709551392#64) + R .x8 <<< 4).toNat ∧
        (M.getMem (top + 18446744073709551392#64) + R .x8 <<< 4).toNat + 8 ≤ 0x78000000 ∨
      0xa0000000 ≤ (M.getMem (top + 18446744073709551392#64) + R .x8 <<< 4).toNat ∧
        (M.getMem (top + 18446744073709551392#64) + R .x8 <<< 4).toNat + 8 ≤ 0xc0000000 := by
    rw [hF.1, BitVec.toNat_add, hs]; unfold InWin at hEw; omega
  have hxw8 : 0x10000000 ≤ (M.getMem (top + 18446744073709551392#64) + R .x8 <<< 4 + 8#64).toNat ∧
        (M.getMem (top + 18446744073709551392#64) + R .x8 <<< 4 + 8#64).toNat + 8 ≤ 0x78000000 ∨
      0xa0000000 ≤ (M.getMem (top + 18446744073709551392#64) + R .x8 <<< 4 + 8#64).toNat ∧
        (M.getMem (top + 18446744073709551392#64) + R .x8 <<< 4 + 8#64).toNat + 8 ≤ 0xc0000000 := by
    rw [hF.1, BitVec.toNat_add, BitVec.toNat_add, hs, BitVec.toNat_ofNat]; unfold InWin at hEw; omega
  have hxa : (M.getMem (top + 18446744073709551392#64) + R .x8 <<< 4).toNat % 8 = 0 := by
    rw [hF.1, BitVec.toNat_add, hs]; unfold InWin at hEw; omega
  have hxa8 : (M.getMem (top + 18446744073709551392#64) + R .x8 <<< 4 + 8#64).toNat % 8 = 0 := by
    rw [hF.1, BitVec.toNat_add, BitVec.toNat_add, hs, BitVec.toNat_ofNat]; unfold InWin at hEw; omega
  obtain ⟨hPw, hPa, hP1, hP2⟩ := hPt.resolve_left (by omega)
  have hlP := hPw.lt
  have hng := hW.next_ge
  have hnM := hB.1.1.2.1
  have hyw : 0x10000000 ≤ (R .x24).toNat ∧ (R .x24).toNat + 8 ≤ 0x78000000 := by omega
  have hyw8 : 0x10000000 ≤ (R .x24 + 8#64).toNat ∧ (R .x24 + 8#64).toNat + 8 ≤ 0x78000000 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hya : (R .x24).toNat % 8 = 0 := by omega
  have hya8 : (R .x24 + 8#64).toNat % 8 = 0 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  clear hEw hEa hlE hs hnA hPw hPa hlP hP1 hP2 hng hnM
  have hCBx := PLift.up hCB
  clear hCB
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnx := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hWW (And.intro h68 (And.intro hPt (And.intro hWt
    (And.intro hTX hNX)))))))
  clear hB hF hWW h68 hPt hWt hTX hNX
  rv_introT hR
  rv_symT hp stop [326, 394, 1004] with [hL, hlim]
  all_goals clear hxw hxw8 hxa hxa8 hyw hyw8 hya hya8
  · exfalso
    obtain ⟨hB, -, -, -, -, -, -, -⟩ := hX.down
    obtain ⟨a0, -, -, -⟩ := keep_args4 hC (by omega) hx2 hB
    have e := congrArg BitVec.toNat hc
    rw [a0] at e
    omega
  all_goals
    obtain ⟨hB, hF, hWW, h68, hPt, hWt, hTX, hNX⟩ := hX.down
    have h163 := nx_okB env p i L hp (by omega) (by omega) h16 (v := v)
      (fun R M h => ih (k - 1) R M (by have := h.1.2.2.2.2.1; omega) ⟨v + 1, by have := h.1.2.2.2.2.1; omega, h⟩)
      hok
  · refine h163 _ _ ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, h18, hvN, hvE, hB, hF, hWW, h68, hPt, hWt⟩, hTX, hNX⟩, hvl⟩
    all_goals simp only [Tactic.rf]
    · exact h8
    · exact h24
  · have hn : (regs .x14).toNat ≠ 0 := fun h => hc (by rw [hF.2.2.2.2.1]; exact BitVec.eq_of_toNat_eq h)
    have h25 : (regs .x12).toNat = 0 ∨
        (M.getMem (top + 18446744073709551384#64)).toNat = W.toNat + 8 + 16 * 0 := by
      rcases hWt with h0 | ⟨h, -⟩
      · exact .inl h0
      · have := h.lt; unfold InWin at h
        right; rw [h68, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine l4B env p i L hp hL hnM hmul hstk h16 hW hC hCBx.down hx2 h163 _ _ _ ⟨0, rfl,
      ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, h18, hvN, hvE, hB, hF, hWW, h68, hPt, hWt⟩, hvl, ?_, ?_, ?_, by omega⟩, hTX, hNX⟩⟩
    all_goals simp only [Tactic.rf]
    · exact h8
    · exact h24
    · have := (hC.log.resolve_left fun h => hn (by rw [h]; rfl)).1.lt
      rw [hF.2.2.1, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
    · exact h25
    · rw [hF.2.2.2.1]; omega

/-- **The weights with no abort** (instructions 142 to 202): `S142B` to `S203B`. -/
theorem w_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF needM : Nat} (hnF : 336 + needF ≤ need) (hnM : 336 + needM ≤ need)
    (hfe : FeW env p L.e_AsSpecFromElem_FromElemGlobal.idx needF) (hmul : MuW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {P N : Word}
    (hok : ∀ W R M, S203B env ret top regs m P N W R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 406, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S142B env ret top regs m P N R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 284, ret, top⟩ :: rest, R, M⟩ :=
  w0_okB env p i L hp hL hnF hfe hstk h16 hW hC hCB hx2
    (fun W R M h => l3B env p i L hp hL hnM hmul hstk h16 hW hC hCB hx2 (hok W) _ R M ⟨0, rfl, h⟩) hok

end Rv64mc.Proof.Bus.TableSumcheckB

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.w_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.w_okB
