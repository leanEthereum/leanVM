/-
  Rv64mc.Proof.Layout.PlacementNextF

  `GenericShunt::next` over `build_layout`'s `kappas.iter().enumerate().map(placement)` (function 183), functionally:
  `PlacementNextT`'s total contract with the step's value (`PostF`, `PlacementNextF.Basic`). At the end of the slice
  it returns tag `2` and keeps the count; otherwise it advances the cursor and the count, and stores
  `Model.placementRust offsets (kappa, count)`: its error as tag `2` at the result and `28` at the residual, a
  placement or `None` as the `Option<Placement>` at the result (`OptPlacementAt`), which is what `build_layout`'s
  loop copies into the placements' vector. The binary agrees with `placementRust` wherever it does not abort: reading
  `offsets[4]` or `offsets[count]` past the vector's length is `panic_bounds_check` (`AbortStop`), where
  `placementRust`'s `getD` gives `None`.

  ## Main definitions

  * `SpecF`, `specW`

  ## Main results

  * `totalF`, `ofF`
-/

import Rv64mc.Proof.Layout.PlacementNextF.Basic
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Layout.PlacementNextF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Keccak.TryFromFnT (SliceT elem_ok)
open Rv64mc.Proof.Layout.PlacementNextT (OutT cur_ok elem4_ok)
open Rv64mc.Gen.Core.Iter.Adapters.GenericShuntMapEnumerateHad7e794e.AsIterator.Next (Link tmpl)

/-- **The functional total contract of `next`**, for the offsets `offs`, or the guest's abort. -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ offs, HoldsT env p i need (PreF offs env) (PostF offs env) OutT AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ offs, HoldsW env p i need (PreF offs env) (PostF offs env) OutT

theorem ofF {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  fun offs => (h offs).holds_abort_code

-- One executor run over every exit, with the functional closers, passes the default limit.
set_option maxHeartbeats 610000 in
set_option rv_sym.heap true in
/-- **`GenericShunt::next` over `build_layout`'s placements computes `Model.placementRust`**, with 48 bytes of stack
    beyond its callees'. -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needQ needO needP : Nat} (hnQ : 48 + needQ ≤ need) (hnO : 48 + needO ≤ need)
    (hnP : 48 + needP ≤ need)
    (hqs : QkeccakSlotT.specT env p L.qkeccakSlot.idx needQ)
    (hio : IsOutputLaneT.specT env p L.isOutputLane.idx needO)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP) : SpecF env p i need := by
  intro offs
  rv_autoT hp with [hL] using [hqs, hio, hpb]
  all_goals
    have hsl : SliceT env (m.getMem (m.getMem (m.getMem (regs .x11 + 24#64)) + 8#64))
        (m.getMem (m.getMem (m.getMem (regs .x11 + 24#64)) + 16#64)).toNat := by
      have hb := hpre_24
      have hl := hpre_26
      simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero] at hb
      rw [Runtime.ReserveT.vecLen_eq, Runtime.ReserveT.vecCap_eq] at hl
      exact SliceT.of_buf hb hpre_5 hl
  all_goals try first
    | exact Or.inl rfl
    | exact Or.inr ⟨Nat.lt_of_le_of_ne hpre_13 fun h =>
        ‹¬ m.getMem (regs .x11) = m.getMem (regs .x11 + 8#64)› (BitVec.eq_of_toNat_eq h), rfl⟩
  all_goals try
    have hl := env.layout
    have hE := hpre_31
    unfold ExtraF at hE
    obtain ⟨hd, hr1, hr2, hend, q, cap, hv⟩ := hE
    have hlim : env.stackLimit.toNat + 48 ≤ top.toNat := by omega
    have hit : top.toNat ≤ (regs .x11).toNat := hpre_2 ▸ hpre_9
    have hlen := vec_len hv
    have hrt : top.toNat ≤ (m.getMem (regs .x11 + 32#64)).toNat := hpre_2 ▸ hpre_27
    have hrit : (m.getMem (regs .x11 + 32#64)).toNat ≠ (regs .x11).toNat := by omega
    first
      | exact fin_end hc (stk_get (by omega) (.inr (by rw [toNat_add_ofNat (by omega)]; omega)))
          (stk_get (by omega) (.inr hrt)) hpre_10 hd hr2
      | have hcur : (m.getMem (regs .x11)).toNat + 48 < top.toNat := by
          have := Nat.lt_of_le_of_ne hpre_13 fun h => hc_1 (BitVec.eq_of_toNat_eq h)
          omega
        have hM1 := heap1 hpre_5 hlim hit keep1_2
        have hR1 := stack1 (by omega) keep1_2 _ hrt hrit
        first
          | obtain ⟨v, hv1, hv2⟩ := qk_some hret1_16 hc_2
            have h4 : 4 < offs.length := by
              have := BitVec.lt_def.1 hc_3
              rw [hlen] at this
              exact this
            have hel := elem_get (M := m1) (a := m.getMem (m.getMem (m.getMem (regs .x11 + 24#64)) + 8#64) + 64#64)
              (b := m.getMem (m.getMem (m.getMem (regs .x11 + 24#64)) + 8#64) + 72#64) hv.elems h4
              (buf_bound hv hpre_24 h4) hM1 (by rw [vec_ptr hv]) (by rw [BitVec.add_assoc]; rfl)
            first
              | exact fin_err hc_1 (pl_qk_err hv1 (hel.1 hc)) hpre_10 hd hr1 hr2
              | exact fin_ok hc_1 (pl_qk hv1 (hel.2 hc)) (by rw [stk_get (by omega) (.inl hcur)]; simp)
                  (by rw [hv2, stk_get (by omega) (.inl hcur), and63]) hR1 hpre_10 hd hpre_7 hr1 hr2
          | have hq0 := qk_none hret1_16 hc_2
            have hR2 := (stack2 (by omega) keep2_2 _ hrt).trans hR1
            first
              | exact fin_none hc_1 (pl_lane hq0 (ofBool_true hc)) hR2 hpre_10 hd hpre_7 hr1 hr2
              | have hM := heap2 hM1 (by have := hret1_14.1; rwa [next_stk hlim hit] at this) keep2_2
                have hn : (m.getMem (regs .x11 + 16#64)).toNat < offs.length := by
                  have := BitVec.lt_def.1 hc_4
                  rw [hlen] at this
                  exact this
                have hel := elem_get (M := m2)
                  (a := m.getMem (m.getMem (m.getMem (regs .x11 + 24#64)) + 8#64) +
                    m.getMem (regs .x11 + 16#64) <<< 4)
                  (b := m.getMem (m.getMem (m.getMem (regs .x11 + 24#64)) + 8#64) +
                    m.getMem (regs .x11 + 16#64) <<< 4 + 8#64) hv.elems hn
                  (buf_bound hv hpre_24 hn) hM (by rw [vec_ptr hv, shl4]) rfl
                first
                  | exact fin_err hc_1 (pl_off_err hq0 (ofBool_false hc_3) (hel.1 hc)) hpre_10 hd hr1 hr2
                  | exact fin_ok hc_1 (pl_off hq0 (ofBool_false hc_3) (hel.2 hc))
                      (by rw [stk_get (by omega) (.inl hcur)]; simp) rfl hR2 hpre_10 hd hpre_7 hr1 hr2
  · exact (cur_ok hpre_33 hpre_13 hpre_14 hpre_15 hc).1
  · exact (cur_ok hpre_33 hpre_13 hpre_14 hpre_15 hc).2
  all_goals try
    have hj : m.getMem (regs .x11 + 16#64) <
        m.getMem (m.getMem (m.getMem (regs .x11 + 24#64)) + 16#64) := ‹_›
  · exact (elem_ok hpre_33 hsl (BitVec.lt_def.1 hj)).1.1
  · exact (elem_ok hpre_33 hsl (BitVec.lt_def.1 hj)).1.2
  · exact (elem_ok hpre_33 hsl (BitVec.lt_def.1 hj)).2.1
  · exact (elem_ok hpre_33 hsl (BitVec.lt_def.1 hj)).2.2
  all_goals
    have h4 : 4 < (m.getMem (m.getMem (m.getMem (regs .x11 + 24#64)) + 16#64)).toNat := by
      simpa using BitVec.lt_def.1 ‹(4#64 : Word) < m.getMem (m.getMem (m.getMem (regs .x11 + 24#64)) + 16#64)›
  · exact (elem4_ok hpre_33 hsl h4).1.1
  · exact (elem4_ok hpre_33 hsl h4).1.2
  · exact (elem4_ok hpre_33 hsl h4).2.1
  · exact (elem4_ok hpre_33 hsl h4).2.2

end Rv64mc.Proof.Layout.PlacementNextF

/-- info: 'Rv64mc.Proof.Layout.PlacementNextF.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.PlacementNextF.totalF
