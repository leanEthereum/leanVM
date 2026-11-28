/-
  Rv64mc.Proof.Field.ESumBlockB

  `Bytecode::evaluate`'s block value (24) never aborts where every position of every member is below the weights'
  length (`SumSafeB`): `ESumBlockT.SumSafeT` with no stopping set, under `SumPreB`, `ESumBlockT.SumPreT`, that bound
  (`BytecodeOkB.PositionsOk`) and every member's positions the caller's (`PosOwned`, so the frame's stores keep
  them). The proof is `ESumBlockT`'s, the inner sum taken with its contract with no abort (`ESumU16B.SumSafeB`),
  whose bound `PosBelow` is read back through the frame's stores (`pos_keep`). It does not allocate.

  ## Main definitions

  * `PosOwned`, `SumPreB`, `SumSafeB`

  ## Main results

  * `kept_lt`, `pos_keep`, `pos_at`, `loop_ok`, `total`
-/

import Rv64mc.Proof.Field.ESumU16B
import Rv64mc.Proof.Bytecode.BytecodeOkB

namespace Rv64mc.Proof.Field.ESumBlockB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Field.ESumWinT (TabW)
open Rv64mc.Proof.Field.KInvT (dropPost)
open Rv64mc.Proof.Field.ESumFormT (kept)
open Rv64mc.Proof.Field.ESumBlockT (U16sW SumPreT Mem LInv call_back iter_ok rd3 rd3_ref elem_ok and_mask32)
open Rv64mc.Proof.Field.ESumU16B (PosBelow)
open Rv64mc.Proof.Bytecode.BytecodeOkB (PositionsOk)
open Rv64mc.Gen.Verifier.Field.E.SumMapIterTKVecU16EEvaluH09540813 (Link tmpl)

/-- The `n` members (`32` bytes from `q`): each one's `u16`s the caller's (at `top`). -/
def PosOwned (env : Env) (m : MachineState) (top q : Word) (n : Nat) : Prop :=
  ∀ e, e < n → env.Owned m top (m.getMem (q + BitVec.ofNat 64 (32 * e) + 16#64))
    (2 * (m.getMem (q + BitVec.ofNat 64 (32 * e) + 24#64)).toNat)

/-- The precondition with no abort: `SumPreT`, every member's positions below the weights' length and the
    caller's. -/
def SumPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  SumPreT env regs m ∧
    PositionsOk m (m.getMem (regs .x10))
      (((m.getMem (regs .x10 + 8#64)).toNat - (m.getMem (regs .x10)).toNat) / 32)
      (m.getMem (m.getMem (regs .x10 + 16#64) + 16#64)).toNat ∧
    PosOwned env m (regs .x2) (m.getMem (regs .x10))
      (((m.getMem (regs .x10 + 8#64)).toNat - (m.getMem (regs .x10)).toNat) / 32)

/-- **The contract with no abort**: it returns, writing nothing of its caller's. -/
def SumSafeB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (SumPreB env) (fun _ _ _ _ => True)

/-- `kept` for a word starting below `NEXT`. -/
theorem kept_lt {env : Env} {top : Word} {cs vs : List Word} {m M : MachineState}
    (h : Runtime.SavedT.MemOk env top (fun _ => False) cs vs m M) (hlim : env.stackLimit.toNat ≤ top.toNat)
    {a : Word} (ho : a.toNat < (env.next m).toNat ∨ top.toNat ≤ a.toNat) : M.getMem a = m.getMem a := by
  have hl := env.layout
  have hn := h.1.2.1
  have hn' := h.1.1
  refine h.1.2.2 a fun hw => ?_
  unfold Env.MayWrite at hw
  rcases hw with hw | hw | hw | hw
  · omega
  · omega
  · subst hw; omega
  · exact hw

/-- **`PosBelow` of a member read through the frame's stores**: its `u16`s the caller's, so their doublewords are
    kept by `Mem` and by the inner sum's iterator's stores. -/
theorem pos_keep {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {q lw x y z : Word} {k : Nat}
    (hM : Mem env ret top regs m M) (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (ho : env.Owned m top q (2 * k))
    (hb : ∀ t, t < k → (m.getHalfword (q + BitVec.ofNat 64 (2 * t))).toNat < lw.toNat) :
    PosBelow (((M.setMem (top + 18446744073709551520#64) x).setMem (top + 18446744073709551528#64) y).setMem
      (top + 18446744073709551536#64) z) q k lw := by
  intro t ht
  have hlay := env.layout
  have hnx := hM.1.2.1
  have hnm := hM.1.1
  have ea : (q + BitVec.ofNat 64 (2 * t)).toNat = q.toNat + 2 * t := toNat_add_ofNat (by have := ho.2; omega)
  have hal8 := toNat_alignToDword (q + BitVec.ofNat 64 (2 * t))
  rw [ea] at hal8
  have hk : ∀ a : Word, a.toNat = q.toNat + 2 * t - (q.toNat + 2 * t) % 8 →
      (((M.setMem (top + 18446744073709551520#64) x).setMem (top + 18446744073709551528#64) y).setMem
        (top + 18446744073709551536#64) z).getMem a = m.getMem a := fun a ha => by
    rw [rd3 (by omega) (by rcases ho.1 with h | h <;> omega),
      kept_lt hM (by omega) (by rcases ho.1 with h | h <;> omega)]
  have := hb t ht
  rwa [MachineState.getHalfword, hk _ hal8, ← MachineState.getHalfword]

/-- The inner sum's bound, at its call: member `e`'s `u16`s (pointer and length read through `Mem` at `X - 8`, `X`),
    below the length word of the weights' header `h`. -/
theorem pos_at {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {h X a l : Word}
    (hM : Mem env ret top regs m M) (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hwh : InWin env h 24) (hoh : env.Owned m top h 24) (h16 : M.getMem (h + 16#64) = m.getMem (h + 16#64))
    (k16 : M.getMem (X + 18446744073709551608#64) = a) (k24 : M.getMem X = l)
    (hE : (a + l <<< 1).toNat = a.toNat + 2 * l.toNat) (ho : env.Owned m top a (2 * l.toNat))
    (hb : ∀ t, t < l.toNat → (m.getHalfword (a + BitVec.ofNat 64 (2 * t))).toNat < (m.getMem (h + 16#64)).toNat) :
    PosBelow (((M.setMem (top + 18446744073709551520#64) (M.getMem (X + 18446744073709551608#64))).setMem
      (top + 18446744073709551528#64) (M.getMem (X + 18446744073709551608#64) + M.getMem X <<< 1)).setMem
      (top + 18446744073709551536#64) h) (M.getMem (X + 18446744073709551608#64))
      (((M.getMem (X + 18446744073709551608#64) + M.getMem X <<< 1).toNat -
        (M.getMem (X + 18446744073709551608#64)).toNat) / 2)
      ((((M.setMem (top + 18446744073709551520#64) (M.getMem (X + 18446744073709551608#64))).setMem
        (top + 18446744073709551528#64) (M.getMem (X + 18446744073709551608#64) + M.getMem X <<< 1)).setMem
        (top + 18446744073709551536#64) h).getMem
        ((((M.setMem (top + 18446744073709551520#64) (M.getMem (X + 18446744073709551608#64))).setMem
          (top + 18446744073709551528#64) (M.getMem (X + 18446744073709551608#64) + M.getMem X <<< 1)).setMem
          (top + 18446744073709551536#64) h).getMem (top + 18446744073709551520#64 + 16#64) + 16#64)) := by
  have hlay := env.layout
  have hph : h.toNat + 24 ≤ top.toNat - 96 ∨ top.toNat - 72 ≤ h.toNat := by
    have := hM.1.1; have := hM.1.2.1
    rcases hoh.1 with hh | hh <;> omega
  have := hwh.lt
  rw [rd3_ref, rd3 (a := h + 16#64) (by omega) (by rw [toNat_add_ofNat (by omega)]; omega), h16, k16, k24, hE,
    Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide)]
  exact pos_keep hM hlim hal ho hb

set_option rv_sym.heap true in
/-- **The loop**, as `ESumBlockT.loop_ok`, the inner sum's bound from the members' positions. -/
theorem loop_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needM : Nat} (hnS : 96 + needS ≤ need) (hnM : 96 + needM ≤ need)
    (hsum : ESumU16B.SumSafeB env p L.sumMapIterU16EvaluateCloH33077ef9.idx needS)
    (hbm : BaseMulT.specT env p L.baseMul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {q h : Word} {n : Nat} (hwq : InWin env q (32 * n)) (haq : q.toNat % 8 = 0) (hoq : env.Owned m top q (32 * n))
    (hus : U16sW env m q n) (hah : h.toNat % 8 = 0) (hwh : InWin env h 24) (hoh : env.Owned m top h 24)
    (htab : TabW env (m.getMem (h + 8#64)) (m.getMem (h + 16#64)))
    (hpos : PositionsOk m q n (m.getMem (h + 16#64)).toNat) (hpo : PosOwned env m top q n) :
    ∀ d R M, LInv env ret top regs m q h n d R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 40, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInv env ret top regs m q h n) fun d R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨-, -, -, -, -, h21, h22, h23, hd1, hdn, hM⟩ := id hI
  have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
  have hwl := hwq.lt
  obtain ⟨k16, k24, hE, hp2, hlen⟩ := elem_ok hM hlim hwq hoq hus hd1 hdn h22
  have h8 := kept hM (by omega) (a := h + 8#64)
    (by have := hwh.lt; rw [toNat_add_ofNat (by omega)]; rcases hoh.1 with h | h <;> omega)
  have h16 := kept hM (by omega) (a := h + 16#64)
    (by have := hwh.lt; rw [toNat_add_ofNat (by omega)]; rcases hoh.1 with h | h <;> omega)
  have hpre := fun (_ : True) => And.intro (And.intro k16 k24) (And.intro hE (And.intro hp2 hlen))
  have hpk := fun (_ : True) => And.intro h8 h16
  have hpb := fun (_ : True) =>
    pos_at hM hlim hal hwh hoh h16 k16 k24 hE (hpo (n - d) (by omega)) (hpos (n - d) (by omega))
  clear k16 k24 hE hp2 hlen h8 h16 hpos hpo
  rv_introT hI
  rv_symT hp stop [40] with [hL, hlim] using [hsum, dropPost hbm, dropPost hbm]
  -- the inner sum's precondition
  all_goals obtain ⟨⟨k16, k24⟩, hE, hp2, hlen⟩ := hpre trivial
  · rw [k16, k24, hE]; omega
  · rw [k16, k24, hE]; omega
  · rw [k16]; exact hp2
  · rw [k16, k24]
    rcases hlen with h0 | hw
    · exact .inl (by rw [BitVec.eq_of_toNat_eq (h0.trans (by rfl) : _ = (0#64).toNat)]; simp)
    · exact .inr (by rw [hE]; simpa using hw)
  · have hph : h.toNat + 24 ≤ top.toNat - 96 ∨ top.toNat - 72 ≤ h.toNat := by
      have := hM.1.1; have := hM.1.2.1
      rcases hoh.1 with hh | hh <;> omega
    have := hwh.lt
    rw [rd3_ref, rd3 (by omega) (by rw [toNat_add_ofNat (by omega)]; omega),
      rd3 (by omega) (by rw [toNat_add_ofNat (by omega)]; omega), (hpk trivial).1, (hpk trivial).2]
    exact htab
  · exact hpb trivial
  all_goals
    clear k16 k24 hE hp2 hlen hpre hpk hpb
    have hM1 := call_back hret1_14 keep1_1 hret1_16 hret1_15 hlim (iter_ok hlim hM _ _ _)
    have hM2 := call_back hret2_14 keep2_1 hret2_16 hret2_15 hlim hM1
    have hM3 := call_back hret3_14 keep3_1 hret3_16 hret3_15 hlim hM2
  -- back to the head, one element fewer
  · have hd2 : 2 ≤ d := Nat.le_of_not_lt fun h' => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, h22, h23]; simp only [BitVec.toNat_ofNat]; omega))
    refine ih (d - 1) _ _ (by omega) ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, h23, by omega, by omega, hM3⟩
    simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)]; omega
  -- the return
  · obtain ⟨-, -, -, s1, s2, s3, s4, s5, s6, s7, s8, s9, -⟩ := hM
    refine ⟨?_, hM3.1, hM3.2.2.1, trivial⟩
    simp only [AbiRegs, Tactic.rf]
    exact ⟨trivial, s2, s3, s4, s5, s6, s7, s8, s9, trivial, trivial, trivial, trivial⟩

set_option rv_sym.heap true in
/-- **`Bytecode::evaluate`'s block value never aborts**: none for an empty block, else the loop from its first
    element. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needM : Nat} (hnS : 96 + needS ≤ need) (hnM : 96 + needM ≤ need)
    (hsum : ESumU16B.SumSafeB env p L.sumMapIterU16EvaluateCloH33077ef9.idx needS)
    (hbm : BaseMulT.specT env p L.baseMul.idx needM) :
    SumSafeB env p i need := by
  rv_autoT hp stop [40] with [hL]
  have hne : (m.getMem (regs .x10)).toNat ≠ (m.getMem (regs .x10 + 8#64)).toNat :=
    fun h => hc (BitVec.eq_of_toNat_eq h)
  have hsub : (m.getMem (regs .x10 + 8#64) - m.getMem (regs .x10)).toNat =
      (m.getMem (regs .x10 + 8#64)).toNat - (m.getMem (regs .x10)).toNat := by
    rw [BitVec.toNat_sub]; omega
  have hmask := and_mask32 (m.getMem (regs .x10 + 8#64) - m.getMem (regs .x10)) (by rw [hsub]; exact hpre_11)
  obtain ⟨hwq, haq, hoq⟩ := hpre_12.resolve_left (Ne.symm hc)
  have e32 : (m.getMem (regs .x10 + 8#64)).toNat - (m.getMem (regs .x10)).toNat =
      32 * (((m.getMem (regs .x10 + 8#64)).toNat - (m.getMem (regs .x10)).toNat) / 32) := by omega
  have hwl := hwq.lt
  rw [e32] at hwq hoq
  rw [hpre_2] at hoq hpre_16 hpre_20
  refine loop_ok env p i L hp hL hnS hnM hsum hbm hk hpre_3 hpre_21 hpre_22 hwq haq hoq hpre_13 hpre_14 hpre_15
    ⟨hpre_16, hpre_17⟩ hpre_18 hpre_19 hpre_20
    (((m.getMem (regs .x10 + 8#64)).toNat - (m.getMem (regs .x10)).toNat) / 32) _ _
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, by omega, le_rfl, ?_⟩
  · simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)]; omega
  · have := hwq; unfold InWin at this
    have := hpre_22.heapEnd_le
    simp only [Tactic.rf]; rw [hmask, BitVec.toNat_add, toNat_add_ofNat (by omega), hsub]; omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT

end Rv64mc.Proof.Field.ESumBlockB

/-- info: 'Rv64mc.Proof.Field.ESumBlockB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Field.ESumBlockB.total
