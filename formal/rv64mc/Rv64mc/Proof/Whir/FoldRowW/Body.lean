/-
  Rv64mc.Proof.Whir.FoldRowW.Body

  A round of `fold_row` with the row's values (`body`): `FoldRowT.body` with the buffer holding the values after the
  rounds before (`BInvW`); the round's `alpha` and `beta` read from the rounds (kept by every frame since the entry,
  `hkeep`), the combiner `alpha + beta * x` by two `base_mul`s (through their total contract, whose postcondition is
  the product), whose frames keep the buffer; then the inner loop, or no pair and an empty row.

  ## Main definitions

  * `BInvW`

  ## Main results

  * `body`
-/

import Rv64mc.Proof.Whir.FoldRowW.Inner
import Rv64mc.Spec.Whir.FoldRowR

namespace Rv64mc.Proof.Whir.FoldRowW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Whir.FoldRowT (BufR Ctx LInv OInv BInv ushr1)
open Rv64mc.Spec.Whir.FoldRow (RoundsAt)
open Rv64mc.Gen.Verifier.Whir.FoldRow (Link tmpl)

/-- A round's head, round `rn - (k + 1)`, with the values after the rounds before it in the buffer, as many as `x19`
    says. -/
def BInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (values : List E)
    (rs : List FoldRound) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  BInv env ret top regs m k R M ∧
    EListAt M (m.getMem (regs .x10 + 8#64))
      ((cur values (BF64.ofBitVec (regs .x11)) rs ((regs .x13).toNat - (k + 1))).map Model.limbs) ∧
    (cur values (BF64.ofBitVec (regs .x11)) rs ((regs .x13).toNat - (k + 1))).length = (R .x19).toNat

/-- Round `j`'s four limbs, from the cursor `x9` at it. -/
theorem round_reads {M : MachineState} {a x9 : Word} {rs : List FoldRound} {j : Nat} (h : RoundsAt M a rs)
    (hj : j < rs.length) (h9 : x9 = a + BitVec.ofNat 64 (32 * j)) :
    M.getMem x9 = (Model.limbs rs[j].alpha).1 ∧ M.getMem (x9 + 8#64) = (Model.limbs rs[j].alpha).2 ∧
      M.getMem (x9 + 16#64) = (Model.limbs rs[j].beta).1 ∧ M.getMem (x9 + 24#64) = (Model.limbs rs[j].beta).2 := by
  obtain ⟨ha, hb⟩ := h.2 j hj
  have hl := h.1
  simp only [EAt, Layouts.FoldRound.byteSize, Layouts.FoldRound.alpha, Layouts.FoldRound.beta, Layouts.E.c0,
    Layouts.E.c1, Nat.add_zero, BitVec.add_zero] at ha hb hl
  subst h9
  refine ⟨ha.1, ha.2, ?_, ?_⟩
  · rw [← hb.1, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [← hb.2, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]

set_option rv_sym.heap true in
/-- **A round**, from its head: `beta * x` by two `base_mul`s, the count halved; to the outer loop's head if no pair
    is left, else into the inner loop. -/
theorem body (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needB needK : Nat} (hnM : 144 + needM ≤ need) (hnB : 144 + needB ≤ need)
    (hnK : 144 + needK ≤ need) (hmu : Field.EMulT.specT env p L.mul.idx needM)
    (hpb : Aborts env p L.panicBoundsCheck.idx needB) (hbm : Field.BaseMulT.specT env p L.baseMul.idx needK)
    {values : List E} {rs : List FoldRound}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hC : Ctx env top regs m) {k : Nat}
    (hrs : rs.length = (regs .x13).toNat)
    (hkeep : ∀ M, env.Frame top (Spec.Whir.FoldRow.Out regs m) m M → RoundsAt M (regs .x12) rs)
    (hout : ∀ R M, OInvW env ret top regs m values rs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 56, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BInvW env ret top regs m values rs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 64, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hI, hE, hlen⟩
  have hC' := hC
  obtain ⟨hstk', hal, hW, htop, hw, ha, hb, hrn, hrw, hra⟩ := hC'
  have hlay := env.layout
  have := hW.top_le
  have hge := hW.next_ge
  have hhe := hW.heapEnd_le
  have hrl := hrw.lt
  unfold InWin at hrw
  obtain ⟨-, h9, -, hcl, hkr, hF, -⟩ := id hI
  have hnm := hF.1
  have hnx := hF.2.1
  have hj : (regs .x12 + BitVec.ofNat 64 (32 * ((regs .x13).toNat - (k + 1)))).toNat =
      (regs .x12).toNat + 32 * ((regs .x13).toNat - (k + 1)) := toNat_add_ofNat (by omega)
  have hsp : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hjr : (regs .x13).toNat - (k + 1) < rs.length := by omega
  obtain ⟨ra0, ra1, rb0, rb1⟩ := round_reads (hkeep M hF) hjr rfl
  have hV : True → _ := fun _ => And.intro hE (And.intro ra0 (And.intro ra1 (And.intro rb0 rb1)))
  clear hE ra0 ra1 rb0 rb1
  rv_introT hI
  rv_symT hp stop [56, 104] with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)] using [hbm, hmu, hpb]
  all_goals have hF2 := Tactic.frame_callF (Tactic.frame_callF hF hret1_14 (by omega)) hret2_14 (by omega)
  all_goals have hh := ushr1 (R .x19)
  all_goals obtain ⟨hE, ra0, ra1, rb0, rb1⟩ := hV trivial
  · -- no pair: to the outer loop's head
    refine hout _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩, ?_, ?_⟩
    case refine_26 =>
      have h0 : (cur values (BF64.ofBitVec (regs .x11)) rs ((regs .x13).toNat - (k + 1))).length / 2 = 0 := by
        rw [hlen, ← hh, hc]; rfl
      rw [show (regs .x13).toNat - k = (regs .x13).toNat - (k + 1) + 1 by omega, cur_succ hjr, round_eq, h0,
        List.take_zero, List.map_nil]
      exact Runtime.EBufW.nil (BitVec.isLt _)
    case refine_27 =>
      simp only [Tactic.rf]
      rw [show (regs .x13).toNat - k = (regs .x13).toNat - (k + 1) + 1 by omega, cur_succ hjr, round_length, hlen,
        ← hh]
    all_goals clear hE ra0 ra1 rb0 rb1 hV hkeep hout
    all_goals try simp only [Tactic.rf]
    case refine_4 => omega
    case refine_6 => exact hF2
    all_goals try omega
    all_goals rv_closeT
  · -- into the inner loop
    have hh0 : 1 ≤ (R .x19).toNat / 2 := by
      rcases Nat.eq_zero_or_pos ((R .x19).toNat / 2) with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [hh, h0]; rfl)) hc
      · exact h0
    obtain ⟨hp0, hpl, hpa⟩ := hb.resolve_left (by omega)
    clear hc
    have hcur := hlen
    rw [← hcur] at hcl
    refine inner env p i L hp hL hnM hnB hmu hpb hstop hstk hC (c := (R .x19).toNat) (h := (R .x19).toNat / 2)
      (vs := cur values (BF64.ofBitVec (regs .x11)) rs ((regs .x13).toNat - (k + 1)))
      (aff := rs[(regs .x13).toNat - (k + 1)].alpha + Model.mulKE rs[(regs .x13).toNat - (k + 1)].beta
        (BF64.ofBitVec (regs .x11)))
      hlen (by rw [show (regs .x13).toNat - k = (regs .x13).toNat - (k + 1) + 1 by omega, cur_succ hjr, round_eq, hlen])
      hp0 hpl hpa hout ((R .x19).toNat / 2 - 1) _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    case refine_34 => simp only [Tactic.rf]; rw [limbs_aff, ra0, rb0]
    case refine_35 => simp only [Tactic.rf]; rw [limbs_aff, ra1, rb1]
    case refine_36 =>
      rw [show (R .x19).toNat / 2 - ((R .x19).toNat / 2 - 1 + 1) = 0 by omega, part_zero]
      have hn1 := hret1_14.1
      have hx1 := hret1_14.2.1
      exact Runtime.EBufW.frame (Runtime.EBufW.frame hE hret1_14 hnx (by omega)
        ⟨.inl (by simp only [List.length_map, Layouts.E.byteSize]; omega),
          by simp only [List.length_map, Layouts.E.byteSize]; have := env.heapEnd.isLt; omega⟩ fun _ _ h => h)
        hret2_14 hx1 (by omega)
        ⟨.inl (by simp only [List.length_map, Layouts.E.byteSize]; omega),
          by simp only [List.length_map, Layouts.E.byteSize]; have := env.heapEnd.isLt; omega⟩ fun _ _ h => h
    all_goals clear hE ra0 ra1 rb0 rb1 hV hkeep hout hcur
    all_goals try simp only [Tactic.rf]
    case refine_6 =>
      apply BitVec.eq_of_toNat_eq
      rw [hh, Nat.sub_add_cancel hh0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    case refine_7 => rw [show (1#64 : Word).toNat = 1 from rfl]; omega
    case refine_8 => rw [hI_10, toNat_add_ofNat (by have := env.heapEnd.isLt; omega)]; omega
    case refine_9 => rw [hI_11, toNat_add_ofNat (by have := env.heapEnd.isLt; omega)]; omega
    case refine_14 => exact hF2
    all_goals try omega
    all_goals rv_closeT

end Rv64mc.Proof.Whir.FoldRowW
