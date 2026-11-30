/-
  Rv64mc.Proof.Bus.TableSumcheckB.Ent

  The first parts of `table_sumcheck`'s proof with no abort (`TableSumcheckT.Ent`'s, instructions 29 to 73):
  `n_rounds = max(table_log_heights)` (`max_okB`, the loop `l1B`), carrying the running maximum as at least every
  height seen and at most the equality point's length (`MaxX`, the heights read from the entry's memory by
  `ht_read`); then `vec![None; n_rounds]` and `sumcheck` (`sc_okB`), within `c1` and `c2` of the entry's `NEXT`, to
  `Err` (`err_okB`, instruction 73: the error into `sret`, the epilogue) or on (instruction 65, `S65B`, the
  challenges' length the maximum).

  ## Main definitions

  * `MaxX`, `L1B`, `S44B`, `ScPreB`, `ScPostB`

  ## Main results

  * `ht_read`, `l1B`, `max_okB`, `sc_sealB`, `sc_okB`, `ent_okB`, `err_okB`
-/

import Rv64mc.Proof.Bus.TableSumcheckB.Defs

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

/-- **The running maximum** `x` of the first `j` heights: at least each of them, at most the equality point's
    length. -/
def MaxX (regs : Reg → Word) (m : MachineState) (j : Nat) (x : Word) : Prop :=
  (∀ k, k < j → hN regs m k ≤ x.toNat) ∧ x.toNat ≤ eqN regs m

/-- The maximum's loop head with no abort: `L1`, nothing allocated, the running maximum (`x12`) `MaxX`. -/
def L1B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (j : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  L1 env ret top regs m j R M ∧ TX env top m 0 M ∧ MaxX regs m j (R .x12)

/-- After the maximum with no abort: `S44`, nothing allocated, `n_rounds` (`x12`) the heights' maximum. -/
def S44B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  S44 env ret top regs m R M ∧ TX env top m 0 M ∧ MaxX regs m (nH regs) (R .x12)

/-- **A height read at the current memory** is the entry's (`Shape.hLow`: the heights lie below the entry's
    `NEXT`). -/
theorem ht_read {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} (hC : Ctx env top regs m)
    (hCB : CtxB env top regs m) (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hx2 : regs .x2 = top) {a : Word} {j : Nat} (hj : j < nH regs) (ha : a.toNat = (regs .x13).toNat + 8 * j) :
    (M.getMem a).toNat = hN regs m j := by
  have hlow := hCB.shape.hLow
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := by have := hCB.fit; omega
  have hn := (env.next m).isLt
  have hlt : (regs .x13).toNat + 8 * j < (env.next m).toNat := by rcases hlow with h | h <;> omega
  have e : a = regs .x13 + BitVec.ofNat 64 (8 * j) :=
    BitVec.eq_of_toNat_eq (by rw [ha, toNat_add_ofNat (by omega)])
  rw [keep_low hC hx2 hB hnx hlim (a := a) (by omega), e]

/-- The maximum kept: the height `j` below it. -/
theorem max_keep {regs : Reg → Word} {m : MachineState} {j : Nat} {x v : Word} (h : MaxX regs m j x)
    (hv : v.toNat = hN regs m j) (hlt : v.toNat < x.toNat) : MaxX regs m (j + 1) x :=
  ⟨fun k hk => by rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl <;> [exact h.1 k hk; omega], h.2⟩

/-- The maximum replaced: the height `j` at least it. -/
theorem max_new {regs : Reg → Word} {m : MachineState} {j : Nat} {x v : Word} (h : MaxX regs m j x)
    (hv : v.toNat = hN regs m j) (hle : x.toNat ≤ v.toNat) (hE : hN regs m j ≤ eqN regs m) :
    MaxX regs m (j + 1) v :=
  ⟨fun k hk => by rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl <;> [exact (h.1 k hk).trans hle; omega],
    by omega⟩

set_option rv_sym.heap true in
/-- **The maximum's loop with no abort**, from its head: the height `j`, then back to the head or on to
    instruction 44. -/
theorem l1B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (hCB : CtxB env top regs m)
    (hx2 : regs .x2 = top)
    (hlw : InWin env (regs .x13) (8 * (regs .x14).toNat)) (hla : (regs .x13).toNat % 8 = 0)
    (hok : ∀ R M, S44B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 88, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ j, k = (regs .x14).toNat - j ∧ L1B env ret top regs m j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => ∃ j, k = (regs .x14).toNat - j ∧ L1B env ret top regs m j R M)
    fun k R M ⟨j, hk, ⟨hI, hTX, hMx⟩⟩ ih => ?_
  obtain ⟨hR, h8, h18, h20, h13, h14, h10, h11, hj1, hjl, hB, hF⟩ := hI
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hlt := hlw.lt
  have hv := ht_read hC hCB hB (by omega) hx2 hjl h10
  have hE := hCB.shape.hEq j hjl
  have hX := PLift.up (And.intro hTX (And.intro hMx (And.intro hv hE)))
  clear hTX hMx hv hE
  rv_introT hR
  rv_introT h8
  rv_introT h18
  rv_introT h20
  rv_introT h13
  rv_introT h14
  rv_symT hp stop [78, 88] through [74] with [hlim]
  all_goals
    have e8 : (R .x10 + 8#64).toNat = (regs .x13).toNat + 8 * (j + 1) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  all_goals obtain ⟨hTX, hMx, hv, hE⟩ := hX.down
  · have hj : j + 1 = nH regs := by show _ = (regs .x14).toNat; have := congrArg BitVec.toNat hc; omega
    have hM' : MaxX regs m (nH regs) (R .x12) := by rw [← hj]; exact max_keep hMx hv (BitVec.lt_def.1 hc_1)
    refine hok _ _ ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hB, hF⟩, hTX, ?_⟩ <;>
      simp only [Tactic.rf] <;> assumption
  · have hj2 : j + 1 < (regs .x14).toNat := by
      refine Nat.lt_of_le_of_ne (by omega) fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [e8, h11, h]
    have hM' : MaxX regs m (j + 1) (R .x12) := max_keep hMx hv (BitVec.lt_def.1 hc_1)
    refine ih (k - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, by omega, hj2, hB, hF⟩, hTX, ?_⟩ <;> simp only [Tactic.rf] <;> assumption
  · have hj : j + 1 = nH regs := by show _ = (regs .x14).toNat; have := congrArg BitVec.toNat hc; omega
    have hM' : MaxX regs m (nH regs) (M.getMem (R .x10)) := by
      rw [← hj]; exact max_new hMx hv (BitVec.le_def.1 hc_1) hE
    refine hok _ _ ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hB, hF⟩, hTX, ?_⟩ <;>
      simp only [Tactic.rf] <;> assumption
  · have hj2 : j + 1 < (regs .x14).toNat := by
      refine Nat.lt_of_le_of_ne (by omega) fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [e8, h11, h]
    have hM' : MaxX regs m (j + 1) (M.getMem (R .x10)) := max_new hMx hv (BitVec.le_def.1 hc_1) hE
    refine ih (k - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, by omega, hj2, hB, hF⟩, hTX, ?_⟩ <;> simp only [Tactic.rf] <;> assumption

/-- The maximum of no heights. -/
theorem max_zero {regs : Reg → Word} {m : MachineState} (h : nH regs = 0) : MaxX regs m (nH regs) 0#64 :=
  ⟨fun k hk => absurd hk (by omega), Nat.zero_le _⟩

/-- The maximum of the first height. -/
theorem max_first {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} (hC : Ctx env top regs m)
    (hCB : CtxB env top regs m) (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hx2 : regs .x2 = top) (hj : 0 < nH regs) {a : Word} (ha : a.toNat = (regs .x13).toNat) :
    MaxX regs m 1 (M.getMem a) :=
  max_new (x := 0#64) ⟨fun k hk => absurd hk (Nat.not_lt_zero k), Nat.zero_le _⟩
    (ht_read hC hCB hB hlim hx2 hj (by omega)) (Nat.zero_le _) (hCB.shape.hEq 0 hj)

set_option rv_sym.heap true in
/-- **The maximum with no abort** (instruction 29): no heights, one height, or the loop from the second. -/
theorem max_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (hCB : CtxB env top regs m)
    (hx2 : regs .x2 = top)
    (hok : ∀ R M, S44B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 88, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, E29B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 58, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, h8, h18, h20, h13, h14, h10, hB, hF⟩, hTX⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hF80 := hF.2.2
  have hR' := And.intro hR (And.intro h8 (And.intro h18 (And.intro h20 (And.intro h13 (And.intro h14 h10)))))
  clear hR h8 h18 h20 h13 h14 h10
  rv_introT hR'
  have hX := PLift.up hTX
  clear hTX
  rcases hC.log with h0 | ⟨hlw, hla⟩
  · rv_symT hp stop [78, 88] with [hlim, h0]
    all_goals first
      | exact absurd h0 ‹_›
      | (have hz : nH regs = 0 := by show (regs .x14).toNat = 0; rw [h0]; rfl
         have hM' := max_zero (m := m) hz
         refine hok _ _ ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hB, hF⟩, hX.down, ?_⟩ <;>
           simp only [Tactic.rf]
         exact hM')
  · have hlt := hlw.lt
    have hwin : regs .x14 ≠ 0#64 → inWindow (regs .x13) 8 = true := fun hc => by
      have : (regs .x14).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
      have := hW.heapEnd_le
      have := hW.nextAddr_ge
      have := env.layout
      rw [inWindow_iff]; unfold InWin at hlw; omega
    rv_symT hp stop [78, 88] with [hlim]
    · have hz : nH regs = 0 := by show (regs .x14).toNat = 0; rw [hc]; rfl
      have hM' := max_zero (m := m) hz
      refine hok _ _ ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hB, hF⟩, hX.down, ?_⟩ <;>
        simp only [Tactic.rf]
      exact hM'
    · exact hwin ‹_›
    · have h1 : nH regs = 1 := by show (regs .x14).toNat = 1; rw [hc]; rfl
      have hM' : MaxX regs m (nH regs) (M.getMem (regs .x13)) := by
        rw [h1]; exact max_first hC hCB hB (by omega) hx2 (by rw [h1]; decide) rfl
      refine hok _ _ ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hB, hF⟩, hX.down, ?_⟩ <;>
        simp only [Tactic.rf]
      exact hM'
    · have h0 : (regs .x14).toNat ≠ 0 := fun h => hc_1 (BitVec.eq_of_toNat_eq h)
      have h1 : (regs .x14).toNat ≠ 1 := fun h => hc (BitVec.eq_of_toNat_eq h)
      have hM' : MaxX regs m 1 (M.getMem (regs .x13)) :=
        max_first hC hCB hB (by omega) hx2 (by show 0 < (regs .x14).toNat; omega) rfl
      refine l1B env p i L hp hstk hn h16 hW hC hCB hx2 hlw hla hok _ _ _ ⟨1, rfl, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hB, hF⟩, hX.down, ?_⟩
      all_goals try simp only [Tactic.rf]
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · rw [hF80, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        rw [Nat.mod_eq_of_lt (a := (regs .x14).toNat * 2 ^ 3) (by omega)]; omega
      · omega
      · omega
      · exact hM'

/-! ### The budget of `vec![None; n_rounds]` and `sumcheck` -/

/-- One round polynomial of count `4`. -/
theorem srp4 : Transcript.SumcheckB.srpS 4 = 2602 := by decide

/-- The budget holds `c2`. -/
theorem c2_le_ts (e t f : Nat) : c2 e ≤ ts e t f := by
  obtain ⟨-, h2, -, -, -, h6, -, -⟩ := ts_vals e t f
  have : c6 e t ≤ ts e t f := by unfold ts cR; omega
  omega

/-- The room for `c2` from the entry's fit. -/
theorem fit_c2E {env : Env} {top : Word} {regs : Reg → Word} {m : MachineState} (hCB : CtxB env top regs m)
    (hx2 : regs .x2 = top) : (env.next m).toNat + c2 (eqN regs m) ≤ env.heapEnd.toNat := by
  have h := hCB.fit
  have := c2_le_ts (m.getMem top).toNat (nT regs) (nF regs)
  show (env.next m).toNat + c2 (m.getMem (regs .x2)).toNat ≤ _
  rw [hx2]; omega

/-- `from_elem`'s `Fits`. -/
theorem fit_fo {N0 N x e hE : Nat} (hN : N ≤ N0) (hx : x ≤ e) (h : N0 + c2 e ≤ hE) : N + (96 * x + 224) ≤ hE := by
  have := (ts_vals e 0 0).2.1
  omega

/-- `sumcheck`'s `Fits`. -/
theorem fit_sc {N0 N x e hE : Nat} (hN : N ≤ N0 + (96 * x + 224)) (hx : x ≤ e) (h : N0 + c2 e ≤ hE) :
    N + (16 * x + 7 + x * Transcript.SumcheckB.srpS 4) ≤ hE := by
  have := (ts_vals e 0 0).2.1
  have : x * 2602 ≤ e * 2602 := Nat.mul_le_mul_right _ hx
  rw [srp4]; omega

/-- `NEXT` within `c2` after `sumcheck`. -/
theorem fit_c2 {N0 N1 N2 x e : Nat} (h1 : N1 ≤ N0 + (96 * x + 224))
    (h2 : N2 ≤ N1 + (16 * x + 7 + x * Transcript.SumcheckB.srpS 4)) (hx : x ≤ e) : N2 ≤ N0 + c2 e := by
  have := (ts_vals e 0 0).2.1
  have : x * 2602 ≤ e * 2602 := Nat.mul_le_mul_right _ hx
  rw [srp4] at h2; omega

/-- `sumcheck`'s precondition with no abort, sealed so that the executor leaves it whole. -/
@[irreducible] def ScPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Transcript.SumcheckB.PreB env regs m

/-- `sumcheck`'s postcondition with no abort and its heap use, sealed. -/
@[irreducible] def ScPostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Transcript.SumcheckB.PostB env regs m r' m' ∧
    (env.next m').toNat ≤ (env.next m).toNat + Transcript.SumcheckB.scBudget regs m

/-- `sumcheck`'s second contract with its pre- and postcondition sealed. -/
theorem sc_sealB {env : Env} {p : Lprog (Op Reg) Reg} {j n : Nat} (h : ScW env p j n) :
    HoldsT env p j n (ScPreB env) (ScPostB env) Transcript.SumcheckT.Out := by
  unfold ScPreB ScPostB; exact h

set_option rv_sym.heap true in
/-- **`vec![None; n_rounds]` and `sumcheck` with no abort** (instructions 44 to 64): to `Err` (instruction 73) or on
    (65). -/
theorem sc_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF needS : Nat} (hnF : 336 + needF ≤ need) (hnS : 336 + needS ≤ need)
    (hfe : FoW env p L.optionE_AsSpecFromElem_FromElemGlobal.idx needF)
    (hsc : ScW env p L.sumcheck.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top)
    (herr : ∀ R M, KRegs top regs R ∧ R .x10 = 18446744073709551615#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 146, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, S65B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S44B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 88, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, h8, h18, h20, h13, h14, hB, hF⟩, hTX, hMx⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hR' := And.intro hR (And.intro h8 (And.intro h18 (And.intro h20 (And.intro h13 h14))))
  clear hR h8 h18 h20 h13 h14
  rv_introT hR'
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hTX hMx)))
  clear hB hF hTX hMx
  have hsc' := sc_sealB hsc
  rv_symT hp stop [146, 130] with [hL, hlim] using [hfe, hsc']
  all_goals
    obtain ⟨hB, hF, hTX, hMx⟩ := hX.down
    have hl := env.layout
    have hfit := fit_c2E hCB hx2
    have hxe := hMx.2
    obtain ⟨b1, n1⟩ := base_slot (a := top + 18446744073709551416#64) (v := regs .x14) hC hB hlim (by tn) (by tn)
    obtain ⟨b2, n2⟩ := base_slot (a := top + 18446744073709551400#64) (v := regs .x13) hC b1 hlim (by tn) (by tn)
    obtain ⟨b3, n3⟩ := base_slot (a := top + 18446744073709551488#64) (v := 0#64) hC b2 hlim (by tn) (by tn)
  · unfold Fits Runtime.FromElemOptB.feoBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [n3, n2, n1]
    exact fit_fo (by have := hTX.2; omega) hxe hfit
  all_goals
    have e464 : (top + 18446744073709551464#64).toNat = top.toNat - 336 + 0xb8 := by tn
    have hout1 : ∀ a, SretVecOut (updReg (Tactic.rf (R .x0) L.s0.hi (top + 18446744073709551280#64) (R .x3) (R .x4)
        (R .x5) (R .x6) (R .x7) (tr m top) (regs .x10) (top + 18446744073709551464#64) (top + 18446744073709551488#64)
        (R .x12) (regs .x13) (regs .x14) (R .x15) (R .x16) (R .x17) (m.getMem (top + 16#64)) (regs .x28)
        (m.getMem (top + 8#64)) (R .x21) (regs .x30) (regs .x29) (regs .x17) (regs .x15) (regs .x11) (regs .x12)
        (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 204#64))
        (((M.setMem (top + 18446744073709551416#64) (regs .x14)).setMem (top + 18446744073709551400#64)
          (regs .x13)).setMem (top + 18446744073709551488#64) 0#64) a →
        (top.toNat - 336 ≤ a.toNat ∧ a.toNat + 112 ≤ top.toNat) ∨
          ((env.next m).toNat ≤ a.toNat ∧ a.toNat < (env.next m1).toNat) := fun a ha => by
      simp only [SretVecOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.Vec.byteSize] at ha
      exact .inl ⟨by omega, by omega⟩
    obtain ⟨hB1, rd1⟩ := base_callF hC b3 hlim hret1_14 hret1_25 hret1_15 hout1 keep1_1 hx2
    have hN1 := hret1_24
    unfold Runtime.FromElemOptB.feoBudget at hN1
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hN1
    have hl16 : m1.getMem (top + 18446744073709551480#64) = R .x12 := by
      have h := hret1_22
      rw [Runtime.VecHdrT.vecLen_eq] at h
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  · unfold ScPreB Transcript.SumcheckB.PreB
    have hnX : (env.next m1).toNat ≤ env.heapEnd.toNat := by
      have := fit_fo (N := (env.next M).toNat) (by have := hTX.2; omega) hxe hfit; omega
    have hG : Ground m1 (tr m top) false := by
      have ht := hC.hT
      have hg := hTX.1
      unfold Ground at hg ⊢
      rw [tag_keep hC hlim hnX hout1 rd1]
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
      exact hg
    refine ⟨scpre_of hC hB1 hlim hW h16 rfl rfl rfl ?_, hG, sp_at hCB hC hB1 hlim hx2,
      by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; decide, ?_⟩
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      have hV : VecT env m1 (top + 18446744073709551464#64) 24 :=
        ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
      have := eqf_ok hV hnX hW.heapEnd_le
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at this
      exact this
    · unfold Fits Transcript.SumcheckB.scBudget
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      rw [hl16]
      exact fit_sc (N0 := (env.next m).toNat) (by have := hTX.2; omega) hxe hfit
  all_goals
    unfold ScPostB Transcript.SumcheckB.PostB Transcript.SumcheckT.PostT at hret2_16
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hret2_16
    obtain ⟨⟨⟨hT2, -, hP2, hV2⟩, hG2⟩, hN2⟩ := hret2_16
    have hT := hC.hT
    have hlt := hC.lts (by omega)
    obtain ⟨hB2, rd2⟩ := base_call hC hB1 hlim hret2_14 hret2_17 hret2_15 (fun a ha => by
      simp only [Transcript.SumcheckT.Out, NextScalar.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
        ↓reduceIte] at ha
      rcases ha with h | h | h
      · rw [show (top + 18446744073709551424#64).toNat = top.toNat - 192 by tn] at h
        exact .inl ⟨by omega, by omega⟩
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))) keep2_1 hT2 hP2 hx2
  · exact herr _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hB2⟩
  · obtain ⟨f70, f58, f80⟩ := hF
    have nso : ∀ a : Word, top.toNat - 336 ≤ a.toNat → a.toNat + 8 ≤ top.toNat →
        (a.toNat + 8 ≤ top.toNat - 192 ∨ top.toNat - 152 ≤ a.toNat) →
        ¬ Transcript.SumcheckT.Out (updReg (Tactic.rf (r1 .x0) L.s1.hi (top + 18446744073709551280#64) (r1 .x3)
          (r1 .x4) (r1 .x5) (r1 .x6) (r1 .x7) (tr m top) (regs .x10) (top + 18446744073709551424#64) (tr m top)
          (m.getMem (top + 8#64)) (m.getMem (top + 16#64)) (4#64)
          (MachineState.getMem m1 (top + 18446744073709551472#64))
          (MachineState.getMem m1 (top + 18446744073709551480#64)) (r1 .x17) (m.getMem (top + 16#64)) (regs .x28)
          (m.getMem (top + 8#64)) (R .x21) (regs .x30) (regs .x29) (regs .x17) (regs .x15) (regs .x11)
          (regs .x12) (r1 .x28) (r1 .x29) (r1 .x30) (r1 .x31)) .x1 (L.base + 240#64)) m1 a := by
      intro a h1 h2 h3 ha
      simp only [Transcript.SumcheckT.Out, NextScalar.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
        ↓reduceIte, Layouts.Sponge.byteSize] at ha
      rcases ha with h | h | h
      · rw [show (top + 18446744073709551424#64).toNat = top.toNat - 192 by tn] at h; omega
      · omega
      · have e := congrArg BitVec.toNat h
        rw [toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)] at e
        simp only [Layouts.Transcript.stream_offset] at e; omega
    have nfo : ∀ a : Word, top.toNat - 336 ≤ a.toNat → a.toNat + 8 ≤ top.toNat →
        (a.toNat + 8 ≤ top.toNat - 152 ∨ top.toNat - 128 ≤ a.toNat) →
        ¬ SretVecOut (updReg (Tactic.rf (R .x0) L.s0.hi (top + 18446744073709551280#64) (R .x3) (R .x4) (R .x5)
          (R .x6) (R .x7) (tr m top) (regs .x10) (top + 18446744073709551464#64) (top + 18446744073709551488#64)
          (R .x12) (regs .x13) (regs .x14) (R .x15) (R .x16) (R .x17) (m.getMem (top + 16#64))
          (regs .x28) (m.getMem (top + 8#64)) (R .x21) (regs .x30) (regs .x29) (regs .x17) (regs .x15)
          (regs .x11) (regs .x12) (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 204#64))
          (((M.setMem (top + 18446744073709551416#64) (regs .x14)).setMem (top + 18446744073709551400#64)
            (regs .x13)).setMem (top + 18446744073709551488#64) 0#64) a := by
      intro a h1 h2 h3 ha
      simp only [SretVecOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.Vec.byteSize] at ha
      omega
    have rdw : ∀ c : Word, top.toNat - 336 ≤ (top + c).toNat → (top + c).toNat + 8 ≤ top.toNat →
        ((top + c).toNat + 8 ≤ top.toNat - 192 ∨ top.toNat - 128 ≤ (top + c).toNat) →
        m2.getMem (top + c) = (((M.setMem (top + 18446744073709551416#64) (regs .x14)).setMem
          (top + 18446744073709551400#64) (regs .x13)).setMem (top + 18446744073709551488#64) 0#64).getMem (top + c) :=
      fun c h1 h2 h3 => (rd2 _ h1 (nso _ h1 h2 (by omega))).trans (rd1 _ h1 (nfo _ h1 h2 (by omega)))
    have hlen : m2.getMem (top + 18446744073709551440#64) = R .x12 := by
      have h := (hV2 hc).2
      rw [Runtime.VecHdrT.vecLen_eq, hl16] at h
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
    have hN : (env.next m2).toNat ≤ (env.next m).toNat + c2 (eqN regs m) := by
      unfold Transcript.SumcheckB.scBudget at hN2
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hN2
      rw [hl16] at hN2
      have := fit_c2 (N0 := (env.next M).toNat) hN1 hN2 hxe
      have := hTX.2
      omega
    refine hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, (hV2 hc).1, ?_, ?_, hB2, ?_, ?_, ?_⟩,
      ⟨hG2 hc, hN⟩, ?_⟩
    · rw [rdw _ (by tn) (by tn) (by left; tn)]
      simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    · rw [rdw _ (by tn) (by tn) (by left; tn)]
      simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    · rw [rdw _ (by tn) (by tn) (by left; tn)]
      simp (disch := decide) only [Transcript.getMem_setMem_off]; exact f70
    · rw [rdw _ (by tn) (by tn) (by left; tn)]
      simp (disch := decide) only [Transcript.getMem_setMem_off]; exact f58
    · rw [rdw _ (by tn) (by tn) (by left; tn)]
      simp (disch := decide) only [Transcript.getMem_setMem_off]; exact f80
    · show NX regs m (m2.getMem (top + 18446744073709551440#64)).toNat
      rw [hlen]; exact hMx

/-- **The maximum, `vec![None; n_rounds]` and `sumcheck` with no abort** (instructions 29 to 64): to `Err`
    (instruction 73) or on (65). -/
theorem ent_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF needS : Nat} (hnF : 336 + needF ≤ need) (hnS : 336 + needS ≤ need)
    (hfe : FoW env p L.optionE_AsSpecFromElem_FromElemGlobal.idx needF)
    (hsc : ScW env p L.sumcheck.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top)
    (herr : ∀ R M, KRegs top regs R ∧ R .x10 = 18446744073709551615#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 146, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, S65B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, E29B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 58, ret, top⟩ :: rest, R, M⟩ :=
  max_okB env p i L hp hstk (by omega) h16 hW hC hCB hx2
    (sc_okB env p i L hp hL hnF hnS hfe hsc hstk h16 hW hC hCB hx2 herr hok)

set_option rv_sym.heap true in
/-- **`Err` into `sret` with no abort** (instruction 73), then the epilogue: `Err` written, so `PostX` is vacuous. -/
theorem err_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m) (_hCB : CtxB env top regs m) (hx2 : regs .x2 = top) :
    ∀ R M, KRegs top regs R ∧ R .x10 = 18446744073709551615#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 146, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, h10, hB⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hR' := And.intro hR h10
  clear hR h10
  rv_introT hR'
  have hwS := hC.wS
  have haS := hC.aS
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hX := PLift.up hB
  clear hB
  rv_symT hp stop [152] with [hlim]
  obtain ⟨b, h0⟩ := base_out3 (v0 := 18446744073709551615#64) (v1 := R .x8) (v2 := R .x21) hC hX.down hlim
  refine ret_okB env p i L hp hk hstk hn h16 hW hx2 _ _ ⟨?_, b, fun h => absurd h0 h, fun h => absurd h0 h⟩
  rfl

end Rv64mc.Proof.Bus.TableSumcheckB

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.ent_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.ent_okB

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.err_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.err_okB
