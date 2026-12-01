/-
  Rv64mc.Proof.Bus.TableSumcheckT.Ent

  The first parts of `table_sumcheck`'s total proof: `n_rounds = max(table_log_heights)` (instructions 29 to 43,
  `max_ok`, the loop `l1` by `Total.loop` with the heights left), then `vec![None; n_rounds]` and `sumcheck`
  (instructions 44 to 64, `sc_ok`), to `Err` (`err_ok`, instruction 73: the error into `sret`, the epilogue) or on
  (instruction 65, `S65`).

  ## Main definitions

  * `KRegs`, `F1`, `E29`, `L1`, `S44`, `S65`

  ## Main results

  * `l1`, `max_ok`, `sc_ok`, `err_ok`
-/

import Rv64mc.Proof.Bus.TableSumcheckT.Ret
import Rv64mc.Proof.Transcript.SumcheckT
import Rv64mc.Proof.Runtime.FromElemOptT

namespace Rv64mc.Proof.Bus.TableSumcheckT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

/-- The registers kept from the prologue on: the stack pointer, `sret`, the slices' pointers and lengths. -/
def KRegs (top : Word) (regs : Reg → Word) (R : Reg → Word) : Prop :=
  R .x2 = top + 18446744073709551280#64 ∧ R .x9 = regs .x10 ∧ R .x19 = regs .x28 ∧ R .x22 = regs .x30 ∧
    R .x23 = regs .x29 ∧ R .x24 = regs .x17 ∧ R .x25 = regs .x15 ∧ R .x26 = regs .x11 ∧ R .x27 = regs .x12

/-- The frame's words the prologue writes: the equality point's pointer (`sp + 0x70`), `bus_forms`' length
    (`sp + 0x58`), the heights' bytes (`sp + 0x80`). -/
def F1 (top : Word) (regs : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551392#64) = regs .x31 ∧ M.getMem (top + 18446744073709551368#64) = regs .x16 ∧
    M.getMem (top + 18446744073709551408#64) = regs .x14 <<< 3

/-- After the prologue (instruction 29): `KRegs`, the transcript and the target in `x8`, `x18`, `x20`, the heights in
    `(x13, x14)`, their bytes in `x10`; `BaseM`, `F1`. -/
def E29 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  KRegs top regs R ∧ R .x8 = tr m top ∧ R .x18 = m.getMem (top + 16#64) ∧ R .x20 = m.getMem (top + 8#64) ∧
    R .x13 = regs .x13 ∧ R .x14 = regs .x14 ∧ R .x10 = regs .x14 <<< 3 ∧ BaseM env ret top regs m M ∧
    F1 top regs M

/-- The maximum's loop head (instruction 39), at the height `j` (`1 ≤ j < len`): `E29`'s registers but `x10`, the
    cursor `x10` at height `j`, the end `x11`. -/
def L1 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (j : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  KRegs top regs R ∧ R .x8 = tr m top ∧ R .x18 = m.getMem (top + 16#64) ∧ R .x20 = m.getMem (top + 8#64) ∧
    R .x13 = regs .x13 ∧ R .x14 = regs .x14 ∧ (R .x10).toNat = (regs .x13).toNat + 8 * j ∧
    (R .x11).toNat = (regs .x13).toNat + 8 * (regs .x14).toNat ∧ 1 ≤ j ∧ j < (regs .x14).toNat ∧
    BaseM env ret top regs m M ∧ F1 top regs M

/-- After the maximum (instruction 44): `E29`'s registers but `x10`, `n_rounds` in `x12`; `BaseM`, `F1`. -/
def S44 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  KRegs top regs R ∧ R .x8 = tr m top ∧ R .x18 = m.getMem (top + 16#64) ∧ R .x20 = m.getMem (top + 8#64) ∧
    R .x13 = regs .x13 ∧ R .x14 = regs .x14 ∧ BaseM env ret top regs m M ∧ F1 top regs M

/-- After `sumcheck`'s `Ok` (instruction 65): `KRegs`, the challenges' pointer `x8` and length `x21`, their header at
    `sp + 0x90` a vector (`VecT`) of that length; the heights' pointer and length at `sp + 0x78`, `sp + 0x88`;
    `BaseM`, `F1`. -/
def S65 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  KRegs top regs R ∧ R .x8 = M.getMem (top + 18446744073709551432#64) ∧
    R .x21 = M.getMem (top + 18446744073709551440#64) ∧ VecT env M (top + 18446744073709551424#64) 16 ∧
    M.getMem (top + 18446744073709551400#64) = regs .x13 ∧ M.getMem (top + 18446744073709551416#64) = regs .x14 ∧
    BaseM env ret top regs m M ∧ F1 top regs M

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **The maximum's loop**, from its head: the height `j`, then back to the head or on to instruction 44. -/
theorem l1 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hlw : InWin env (regs .x13) (8 * (regs .x14).toNat)) (hla : (regs .x13).toNat % 8 = 0)
    (hok : ∀ R M, S44 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 88, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ j, k = (regs .x14).toNat - j ∧ L1 env ret top regs m j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => ∃ j, k = (regs .x14).toNat - j ∧ L1 env ret top regs m j R M)
    fun k R M ⟨j, hk, hI⟩ ih => ?_
  obtain ⟨hR, h8, h18, h20, h13, h14, h10, h11, hj1, hjl, hB, hF⟩ := hI
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hlt := hlw.lt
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
  · refine hok _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hB, hF⟩ <;>
      simp only [Tactic.rf] <;> assumption
  · have hj2 : j + 1 < (regs .x14).toNat := by
      refine Nat.lt_of_le_of_ne (by omega) fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [e8, h11, h]
    refine ih (k - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, by omega, hj2, hB, hF⟩ <;> simp only [Tactic.rf] <;> assumption
  · refine hok _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hB, hF⟩ <;>
      simp only [Tactic.rf] <;> assumption
  · have hj2 : j + 1 < (regs .x14).toNat := by
      refine Nat.lt_of_le_of_ne (by omega) fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [e8, h11, h]
    refine ih (k - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, by omega, hj2, hB, hF⟩ <;> simp only [Tactic.rf] <;> assumption

set_option rv_sym.heap true in
/-- **The maximum** (instruction 29): no heights, one height, or the loop from the second. -/
theorem max_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hok : ∀ R M, S44 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 88, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, E29 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 58, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, h8, h18, h20, h13, h14, h10, hB, hF⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hF80 := hF.2.2
  have hR' := And.intro hR (And.intro h8 (And.intro h18 (And.intro h20 (And.intro h13 (And.intro h14 h10)))))
  clear hR h8 h18 h20 h13 h14 h10
  rv_introT hR'
  rcases hC.log with h0 | ⟨hlw, hla⟩
  · rv_symT hp stop [78, 88] with [hlim, h0]
    all_goals first
      | (refine hok _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hB, hF⟩ <;>
          simp only [Tactic.rf])
      | exact absurd h0 ‹_›
  · have hlt := hlw.lt
    have hwin : regs .x14 ≠ 0#64 → inWindow (regs .x13) 8 = true := fun hc => by
      have : (regs .x14).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
      have := hW.heapEnd_le
      have := hW.nextAddr_ge
      have := env.layout
      rw [inWindow_iff]; unfold InWin at hlw; omega
    rv_symT hp stop [78, 88] with [hlim]
    any_goals first
      | (refine hok _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hB, hF⟩ <;>
          simp only [Tactic.rf])
      | exact hwin ‹_›
    have h0 : (regs .x14).toNat ≠ 0 := fun h => hc_1 (BitVec.eq_of_toNat_eq h)
    have h1 : (regs .x14).toNat ≠ 1 := fun h => hc (BitVec.eq_of_toNat_eq h)
    refine l1 env p i L hp hstk hn h16 hW hlw hla hok _ _ _ ⟨1, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, hB, hF⟩
    all_goals try simp only [Tactic.rf]
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [hF80, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (a := (regs .x14).toNat * 2 ^ 3) (by omega)]; omega
    · omega
    · omega


/-- A vector of `Option<E>`s' elements, unless none, in the statement's windows and 8-byte aligned: `sumcheck`'s
    `eq_factors`. -/
theorem eqf_ok {env : Env} {M : MachineState} {a : Word} (h : VecT env M a 24)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hend : env.heapEnd.toNat ≤ 0x78000000) :
    M.getMem (a + 16#64) = 0#64 ∨ inWindow (M.getMem (a + 8#64)) (24 * (M.getMem (a + 16#64)).toNat) = true ∧
      (M.getMem (a + 8#64)).toNat % 8 = 0 := by
  obtain ⟨hb, -, -⟩ := Layout.FormReprT.vecT_buf h
  rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq] at hb
  rcases hb with h0 | ⟨h1, h2, h3⟩
  · exact .inl (BitVec.eq_of_toNat_eq h0)
  · unfold Env.Live at h2
    exact .inr ⟨by rw [inWindow_iff]; omega, h3⟩

/-- **`sumcheck`'s precondition** at the call (`sp + 0x90` the result, the transcript `tr m top`), from `BaseM`. -/
theorem scpre_of {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} (hC : Ctx env top regs m)
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) (hW : Windows env top m)
    (h16 : top.toNat % 16 = 0) {r : Reg → Word}
    (h2 : r .x2 = top + 18446744073709551280#64) (h10 : r .x10 = top + 18446744073709551424#64)
    (h11 : r .x11 = tr m top)
    (heq : r .x16 = 0#64 ∨ inWindow (r .x15) (24 * (r .x16).toNat) = true ∧ (r .x15).toNat % 8 = 0) :
    Transcript.SumcheckT.PreT env r M := by
  have e : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by tn
  have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  have htop := hW.top_le
  obtain ⟨a1, a2⟩ := slot_apart (a := top + 18446744073709551424#64) (n := 40) hC hB hlim (by omega) (by omega)
  unfold Transcript.SumcheckT.PreT
  rw [h2, h10, h11]
  exact ⟨hB.2.1, owned_sp hC hB hlim, Or.inr ⟨by omega, by omega⟩, by omega,
    ⟨Or.inr (by omega), by omega⟩, a1, a2, heq⟩

/-- `sumcheck`'s precondition, sealed so that the executor leaves it whole. -/
@[irreducible] def ScPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Transcript.SumcheckT.PreT env regs m

/-- `sumcheck`'s postcondition, sealed. -/
@[irreducible] def ScPost (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  Transcript.SumcheckT.PostT env regs m r' m'

/-- `sumcheck`'s contract with its pre- and postcondition sealed. -/
theorem sc_seal {env : Env} {p : Lprog (Op Reg) Reg} {j n : Nat} (h : Transcript.SumcheckT.specT env p j n) :
    HoldsT env p j n (ScPre env) (ScPost env) Transcript.SumcheckT.Out (Stop := AbortStop) := by
  unfold ScPre ScPost; exact h

set_option rv_sym.heap true in
/-- **`vec![None; n_rounds]` and `sumcheck`** (instructions 44 to 64): to `Err` (instruction 73) or on (65). -/
theorem sc_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF needS : Nat} (hnF : 336 + needF ≤ need) (hnS : 336 + needS ≤ need)
    (hfe : Runtime.FromElemOptT.FromElemOptSpecT env p L.optionE_AsSpecFromElem_FromElemGlobal.idx needF)
    (hsc : Transcript.SumcheckT.specT env p L.sumcheck.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hx2 : regs .x2 = top)
    (herr : ∀ R M, KRegs top regs R ∧ R .x10 = 18446744073709551615#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 146, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, S65 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S44 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 88, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, h8, h18, h20, h13, h14, hB, hF⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hR' := And.intro hR (And.intro h8 (And.intro h18 (And.intro h20 (And.intro h13 h14))))
  clear hR h8 h18 h20 h13 h14
  rv_introT hR'
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB hF)
  clear hB hF
  have hsc' := sc_seal hsc
  rv_symT hp stop [146, 130] with [hL, hlim] using [hfe, hsc']
  all_goals
    obtain ⟨hB, hF⟩ := hX.down
    have hl := env.layout
    obtain ⟨b1, -⟩ := base_slot (a := top + 18446744073709551416#64) (v := regs .x14) hC hB hlim (by tn) (by tn)
    obtain ⟨b2, -⟩ := base_slot (a := top + 18446744073709551400#64) (v := regs .x13) hC b1 hlim (by tn) (by tn)
    obtain ⟨b3, -⟩ := base_slot (a := top + 18446744073709551488#64) (v := 0#64) hC b2 hlim (by tn) (by tn)
    have e464 : (top + 18446744073709551464#64).toNat = top.toNat - 336 + 0xb8 := by tn
    obtain ⟨hB1, rd1⟩ := base_callF hC b3 hlim hret1_14 hret1_24 hret1_15 (fun a ha => by
      simp only [SretVecOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.Vec.byteSize] at ha
      exact .inl ⟨by omega, by omega⟩) keep1_1 hx2
  · unfold ScPre
    refine scpre_of hC hB1 hlim hW h16 rfl rfl rfl ?_
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    have hV : VecT env m1 (top + 18446744073709551464#64) 24 :=
      ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
    have := eqf_ok hV hret1_14.2.1 hW.heapEnd_le
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at this
    exact this
  all_goals
    unfold ScPost Transcript.SumcheckT.PostT at hret2_16
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hret2_16
    obtain ⟨hT2, -, hP2, hV2⟩ := hret2_16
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
    refine hok _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, (hV2 hc).1, ?_, ?_, hB2, ?_, ?_, ?_⟩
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

/-- **`BaseM` across three stores into `sret`**, its first word `v0`. -/
theorem base_out3 {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {v0 v1 v2 : Word}
    (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) :
    BaseM env ret top regs m (((M.setMem (regs .x10) v0).setMem (regs .x10 + 8#64) v1).setMem
      (regs .x10 + 16#64) v2) ∧
    (((M.setMem (regs .x10) v0).setMem (regs .x10 + 8#64) v1).setMem (regs .x10 + 16#64) v2).getMem (regs .x10) =
      v0 := by
  obtain ⟨hl1, -, -⟩ := hC.lts (by omega)
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := by tn
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := by tn
  obtain ⟨b1, -⟩ := base_out (a := regs .x10) (v := v0) hC hB hlim ⟨Nat.le_refl _, by omega⟩
  obtain ⟨b2, -⟩ := base_out (a := regs .x10 + 8#64) (v := v1) hC b1 hlim ⟨by omega, by omega⟩
  obtain ⟨b3, -⟩ := base_out (a := regs .x10 + 16#64) (v := v2) hC b2 hlim ⟨by omega, by omega⟩
  refine ⟨b3, ?_⟩
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]

set_option rv_sym.heap true in
/-- **`Err` into `sret`** (instruction 73), then the epilogue. -/
theorem err_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostK env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top) :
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
  refine ret_ok env p i L hp hk hstk hn h16 hW hx2 _ _ ⟨?_, b, fun h => absurd h0 h⟩
  rfl

end Rv64mc.Proof.Bus.TableSumcheckT
