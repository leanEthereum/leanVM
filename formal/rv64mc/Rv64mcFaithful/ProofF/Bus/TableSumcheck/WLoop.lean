/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.WLoop

  **`table_sumcheck`'s weights loop** (labels 296 to 325 and 1053 to 1062, with the product of `Prod`): the
  coordinate head (`wo_step`, label 303 to the table head), the table head and its product (`wi_step`), the
  coordinate's end (`wo_tail`, label 296), and both loops by induction (`wi_loop`, `wo_loop`).

  ## Main results

  * `wo_step`, `wi_cont`, `wi_step`, `wo_tail`, `wi_loop`, `wo_loop`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.WCut
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Prod
import Rv64mcFaithful.ProofF.Bytecode.Evaluate.Cuts

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At Rd shl4_ofNat getMem_setMem_off getMem_setMem_rd ptr_succ)
open LeanVM.Parameters
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {M1 M0 : MachineState} {c : Cw} {heights : List Nat} {eqp pt : List E} {T : Nat}

set_option maxHeartbeats 400000 in -- one executor stretch, nine slot stores
set_option rv_sym.heap true in
/-- **The coordinate head** (label 303 to 1053): `v < |eqp|`, some height; the coordinate's words stored. -/
theorem wo_step (hp : p[i]? = some (tmpl L)) (hW : WindowsH env top M1)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hD : Dw env top M1 c heights eqp pt T) (hC : CstW top c pt.length heights.length T M0) {v : Nat}
    {r : Reg → Word} {M : MachineState} (hO : WO env top M1 M0 c heights eqp pt T v r M)
    (hk : ∀ r' M', WI env top M1 M0 c heights eqp pt T v 0 r' M' → At p i Q ret top rest 2106 r' M') :
    At p i Q ret top rest 606 r M := by
  obtain ⟨h2, h13, h22, hv, hcur, hwt, hfr, hK⟩ := hO
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, -⟩ := hC.keep hK
  have hWM : WindowsH env top M := hW.after hfr.2.2
  have hst := hfr.2.1
  have hvs : v < 2 ^ 58 := by have := hD.nsmall; omega
  have hH := hD.hpos (by omega)
  have hT := hD.wsz
  have hHT := hD.hle
  have hel := hD.nle
  have helt := hD.elt
  have hE := hD.eqd v hv
  have hP := hD.ptd v hv
  have htop : M.getMem top = BitVec.ofNat 64 eqp.length := (hfr.rd hD.elen.1).trans hD.elen.2
  have hpv : pt.getD v 0 = pt[v] := by simp [List.getD_eq_getElem?_getD, hv]
  have hR := And.intro h2 (And.intro h13 h22)
  unfold At
  rv_introT hR
  rv_symTH hp stop [2106]
  all_goals try rw [c3, shl4_ofNat hvs]
  all_goals try rw [hcur]
  all_goals try first
    | exact hD.elen.1.1.1
    | exact hE.1.1.1 | exact hE.1.1.2.1 | exact hE.2.1.1.1 | exact hE.2.1.1.2.1
    | exact hP.1.1.1 | exact hP.2.1.1.1
    | exact absurd hc (ofNat_ne (by omega) (by omega) (by omega))
    | exact absurd (hc.trans htop) (ofNat_ne (by omega) (by omega) (by omega))
  refine hk _ _ ⟨rfl, c4.trans (by rw [Nat.sub_zero]), c6.trans (by simp), rfl, c5.trans (by simp), hv, hH, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
  · exact hcur
  · rw [hfr.rd hP.2.1, hP.2.2.2, hpv]
  · rw [getMem_setMem_rd hE.2.1.1 (by omega) (by decide), hfr.rd hE.2.1, hE.2.2.2]
  · rw [hfr.rd hP.1, hP.2.2.1, hpv]
  · rw [hfr.rd hP.1, hP.2.2.1, hpv, hfr.rd hE.1, hE.2.2.1]
  · have hrw : ∀ j, j < (wOut T heights eqp pt v).length → Rd env top (c.wp + BitVec.ofNat 64 (16 * j)) ∧
        Rd env top (c.wp + BitVec.ofNat 64 (16 * j) + 8#64) := fun j hj =>
      hD.wrd j (by rw [wOut_length] at hj; exact hj)
    rw [wIn_zero]
    repeat' (first | exact hwt | refine WtAt.setStk ?_ hrw ?_)
    all_goals rv_closeTH
  · refine hfr.trans (FrW.of_frame ?_ ?_ ?_)
    · rv_frameTH
    · rv_staticTH
    · simp only [MachineState.code_setMem]
  · refine hK.trans fun o ho => ?_
    unfold KeptO at ho
    repeat rw [getMem_set_slot']
    all_goals
      intro e; have := congrArg BitVec.toNat e
      rw [BitVec.toNat_add] at this; simp only [BitVec.toNat_ofNat] at this; omega

set_option maxHeartbeats 50000 in -- the slot reads through the head's two stores
/-- **After the product** (label 1052): the weights after `k + 1` tables; the inner loop's next table, or the
coordinate's end where `k + 1` is the heights' count. -/
theorem wi_cont (hD : Dw env top M1 c heights eqp pt T) (hC : CstW top c pt.length heights.length T M0)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) {v k : Nat} {M : MachineState} {r2 : Word}
    (h2 : r2 = top + 18446744073709551040#64) (hv : v < pt.length) (hkH : k < heights.length)
    (hcur : M.getMem (top + 18446744073709551216#64) = c.pp + BitVec.ofNat 64 (16 * v))
    (d1 : M.getMem (top + 18446744073709551264#64) = (Model.limbs (pt.getD v 0)).2)
    (d2 : M.getMem (top + 18446744073709551256#64) = (Model.limbs (eqp.getD v 0)).2)
    (d3 : M.getMem (top + 18446744073709551224#64) = (Model.limbs (pt.getD v 0)).1)
    (d4 : M.getMem (top + 18446744073709551248#64) =
      (Model.limbs (pt.getD v 0)).1 ^^^ (Model.limbs (eqp.getD v 0)).1 ^^^ 1#64)
    (d5 : M.getMem (top + 18446744073709551272#64) = BitVec.ofNat 64 v)
    (hwt : WtAt M c.wp (wIn eqp pt heights v (wOut T heights eqp pt v) k)) (hfr : FrW env top c.wp T M1 M)
    (hK : KeepW top M0 M) (hkT : k < T) (hwsl : (wIn eqp pt heights v (wOut T heights eqp pt v) k).length = T)
    (hnext : ∀ r' M', WI env top M1 M0 c heights eqp pt T v (k + 1) r' M' → At p i Q ret top rest 2106 r' M')
    (hend : ∀ r' M', k + 1 = heights.length → WE env top M1 M0 c heights eqp pt T v r' M' →
      At p i Q ret top rest 592 r' M') :
    ∀ (r' : Reg → Word) (M' : MachineState), r' .x2 = r2 →
      r' .x11 = ((M.setMem (top + 18446744073709551368#64)
        (BitVec.ofNat 64 (T + 1 - k) + 18446744073709551615#64)).setMem
        (top + 18446744073709551360#64) (c.hp + BitVec.ofNat 64 (8 * k))).getMem (top + 18446744073709551368#64) →
      r' .x12 = ((M.setMem (top + 18446744073709551368#64)
        (BitVec.ofNat 64 (T + 1 - k) + 18446744073709551615#64)).setMem
        (top + 18446744073709551360#64) (c.hp + BitVec.ofNat 64 (8 * k))).getMem (top + 18446744073709551360#64) +
          8#64 →
      r' .x13 = ((M.setMem (top + 18446744073709551368#64)
        (BitVec.ofNat 64 (T + 1 - k) + 18446744073709551615#64)).setMem
        (top + 18446744073709551360#64) (c.hp + BitVec.ofNat 64 (8 * k))).getMem (top + 18446744073709551272#64) →
      r' .x14 = c.wp + BitVec.ofNat 64 (16 * k) + 8#64 + 16#64 →
      M'.getMem (c.wp + BitVec.ofNat 64 (16 * k) + 8#64 + 18446744073709551608#64) =
        (Model.eMul (Model.limbs (wIn eqp pt heights v (wOut T heights eqp pt v) k)[k])
          (Model.limbs (factor eqp pt v heights[k]))).1 →
      M'.getMem (c.wp + BitVec.ofNat 64 (16 * k) + 8#64) =
        (Model.eMul (Model.limbs (wIn eqp pt heights v (wOut T heights eqp pt v) k)[k])
          (Model.limbs (factor eqp pt v heights[k]))).2 →
      (∀ o : Word, (o.toNat < 0xf0 ∨ 0x140 ≤ o.toNat) → o.toNat < 0x1d8 → o.toNat ≠ 0x160 →
        M'.getMem (top + 18446744073709551040#64 + o) =
          ((M.setMem (top + 18446744073709551368#64) (BitVec.ofNat 64 (T + 1 - k) + 18446744073709551615#64)).setMem
            (top + 18446744073709551360#64) (c.hp + BitVec.ofNat 64 (8 * k))).getMem
            (top + 18446744073709551040#64 + o)) →
      FrameW (fun a => (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 104) ∨
        a = c.wp + BitVec.ofNat 64 (16 * k) + 8#64 + 18446744073709551608#64 ∨
        a = c.wp + BitVec.ofNat 64 (16 * k) + 8#64)
        ((M.setMem (top + 18446744073709551368#64) (BitVec.ofNat 64 (T + 1 - k) + 18446744073709551615#64)).setMem
          (top + 18446744073709551360#64) (c.hp + BitVec.ofNat 64 (8 * k))) M' → env.Static M' →
      M'.code = ((M.setMem (top + 18446744073709551368#64)
        (BitVec.ofNat 64 (T + 1 - k) + 18446744073709551615#64)).setMem
          (top + 18446744073709551360#64) (c.hp + BitVec.ofNat 64 (8 * k))).code →
      (r' .x12 = ((M.setMem (top + 18446744073709551368#64)
          (BitVec.ofNat 64 (T + 1 - k) + 18446744073709551615#64)).setMem
          (top + 18446744073709551360#64) (c.hp + BitVec.ofNat 64 (8 * k))).getMem (top + 18446744073709551240#64) →
        At p i Q ret top rest 592 r' M') ∧
      (¬ r' .x12 = ((M.setMem (top + 18446744073709551368#64)
          (BitVec.ofNat 64 (T + 1 - k) + 18446744073709551615#64)).setMem
          (top + 18446744073709551360#64) (c.hp + BitVec.ofNat 64 (8 * k))).getMem (top + 18446744073709551240#64) →
        At p i Q ret top rest 2106 r' M') := by
  intro r' M' e2 e11 e12 e13 e14 ew0 ew1 hsl hfw hst' hcd'
  obtain ⟨-, -, -, -, -, -, c7, -⟩ := hC.keep hK
  have hT := hD.wsz
  have hHT := hD.hle
  rw [wa_m8] at ew0 hfw
  simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq] at e11 e12 e13
  rw [d5] at e13
  rw [ptr_succ] at e12
  have c7' : ((M.setMem (top + 18446744073709551368#64) (BitVec.ofNat 64 (T + 1 - k) + 18446744073709551615#64)).setMem
      (top + 18446744073709551360#64) (c.hp + BitVec.ofNat 64 (8 * k))).getMem (top + 18446744073709551240#64) =
      c.hp + BitVec.ofNat 64 (8 * heights.length) := by
    simp (disch := decide) only [getMem_setMem_off]; exact c7
  rw [c7']
  -- the memory before the head's two stores, read outside the frame
  have hMp : ∀ a, ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 104) →
      ((M.setMem (top + 18446744073709551368#64) (BitVec.ofNat 64 (T + 1 - k) + 18446744073709551615#64)).setMem
        (top + 18446744073709551360#64) (c.hp + BitVec.ofNat 64 (8 * k))).getMem a = M.getMem a := by
    intro a ha
    rw [MachineState.getMem_setMem_ne (by rintro rfl; exact ha (by rv_closeTH)),
      MachineState.getMem_setMem_ne (by rintro rfl; exact ha (by rv_closeTH))]
  have hKeep : KeepW top M M' := by
    intro o ho
    unfold KeptO at ho
    rw [hsl o (by omega) (by omega) (by omega), getMem_set_slot', getMem_set_slot']
    all_goals
      intro e; have := congrArg BitVec.toNat e
      rw [BitVec.toNat_add] at this; simp only [BitVec.toNat_ofNat] at this; omega
  have hlow : ∀ (o d : Word), 18446744073709551040#64 + o = d → o.toNat < 0xf0 →
      M'.getMem (top + d) = M.getMem (top + d) := by
    intro o d hd ho
    have := hsl o (.inl ho) (by omega) (by omega)
    rw [getMem_set_slot', getMem_set_slot'] at this
    · rwa [BitVec.add_assoc, hd] at this
    all_goals
      intro e; have := congrArg BitVec.toNat e
      rw [BitVec.toNat_add] at this; simp only [BitVec.toNat_ofNat] at this; omega
  have hoff : ∀ j, j < T → (c.wp + BitVec.ofNat 64 (16 * j)).toNat = c.wp.toNat + 16 * j :=
    fun j hj => toNat_off (by omega)
  have hoff8 : ∀ j, j < T → (c.wp + BitVec.ofNat 64 (16 * j) + 8#64).toNat = c.wp.toNat + 16 * j + 8 :=
    fun j hj => toNat_off8 (by omega)
  have hwt' : WtAt M' c.wp (wIn eqp pt heights v (wOut T heights eqp pt v) (k + 1)) := by
    rw [wIn_succ hkH]
    refine WtAt.modify hwt (fun j hj hjk => ?_) (by omega) ew0 ew1
    rw [hwsl] at hj
    have r0 := (hD.wrd j hj).1
    have r8 := (hD.wrd j hj).2
    constructor
    · rw [hfw _ (by
        rintro (h | h | h)
        · exact r0.2.2 h
        · have := congrArg BitVec.toNat h; rw [hoff j hj, hoff k hkT] at this; omega
        · have := congrArg BitVec.toNat h; rw [hoff j hj, hoff8 k hkT] at this; omega), hMp _ r0.2.2]
    · rw [hfw _ (by
        rintro (h | h | h)
        · exact r8.2.2 h
        · have := congrArg BitVec.toNat h; rw [hoff8 j hj, hoff k hkT] at this; omega
        · have := congrArg BitVec.toNat h; rw [hoff8 j hj, hoff8 k hkT] at this; omega), hMp _ r8.2.2]
  have hfr' : FrW env top c.wp T M1 M' := by
    refine hfr.trans ⟨fun a ha hb => ?_, hst', ?_⟩
    · rw [hfw a (by
        rintro (h | h | h)
        · exact ha h
        · subst h; unfold OffW at hb; rw [hoff k hkT] at hb; omega
        · subst h; unfold OffW at hb; rw [hoff8 k hkT] at hb; omega), hMp a ha]
    · rw [hcd']; simp only [MachineState.code_setMem]
  have hinj : ∀ a b : Nat, a < 2 ^ 61 → b < 2 ^ 61 →
      c.hp + BitVec.ofNat 64 (8 * a) = c.hp + BitVec.ofNat 64 (8 * b) → a = b := by
    intro a b ha hb h
    have := congrArg BitVec.toNat ((BitVec.add_right_inj c.hp).1 h)
    simp only [BitVec.toNat_ofNat] at this; omega
  constructor
  · intro hce
    have hk1 : k + 1 = heights.length := hinj _ _ (by omega) (by omega) (e12.symm.trans hce)
    refine hend r' M' hk1 ⟨e2.trans h2, e13, hv, (hlow 176#64 _ (by decide) (by decide)).trans hcur, ?_, hfr',
      hK.trans hKeep⟩
    rw [wOut, ← hk1]; exact hwt'
  · intro hce
    have hk1 : k + 1 < heights.length := by
      rcases Nat.lt_or_ge (k + 1) heights.length with h | h
      · exact h
      · exact absurd (e12.trans (by rw [show k + 1 = heights.length by omega])) hce
    refine hnext r' M' ⟨e2.trans h2, ?_, e12, e13, e14.trans (wa_succ _ _), hv, hk1,
      (hlow 176#64 _ (by decide) (by decide)).trans hcur, (hlow 224#64 _ (by decide) (by decide)).trans d1,
      (hlow 216#64 _ (by decide) (by decide)).trans d2, (hlow 184#64 _ (by decide) (by decide)).trans d3,
      (hlow 208#64 _ (by decide) (by decide)).trans d4, (hlow 232#64 _ (by decide) (by decide)).trans d5, hwt', hfr',
      hK.trans hKeep⟩
    rw [e11, show T + 1 - k = (T - k) + 1 by omega, ofNat_succ_m1, show T + 1 - (k + 1) = T - k by omega]

set_option maxHeartbeats 230000 in -- one executor stretch and the product's side goals
set_option rv_sym.heap true in
/-- **The table head and its product** (label 1053 to 1052): `k < T`; the height `h`, the factor; then
`prod_step`. -/
theorem wi_step (hp : p[i]? = some (tmpl L)) (hW : WindowsH env top M1)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hD : Dw env top M1 c heights eqp pt T) (hC : CstW top c pt.length heights.length T M0) {v k : Nat}
    {r : Reg → Word} {M : MachineState} (hO : WI env top M1 M0 c heights eqp pt T v k r M)
    (hnext : ∀ r' M', WI env top M1 M0 c heights eqp pt T v (k + 1) r' M' → At p i Q ret top rest 2106 r' M')
    (hend : ∀ r' M', k + 1 = heights.length → WE env top M1 M0 c heights eqp pt T v r' M' →
      At p i Q ret top rest 592 r' M') :
    At p i Q ret top rest 2106 r M := by
  obtain ⟨h2, h11, h12, h13, h14, hv, hkH, hcur, d1, d2, d3, d4, d5, hwt, hfr, hK⟩ := hO
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, hm⟩ := hC.keep hK
  have hWM : WindowsH env top M := hW.after hfr.2.2
  have hst := hfr.2.1
  have hkT : k < T := by have := hD.hle; omega
  have hT := hD.wsz
  have hns := hD.nsmall
  have hHs := hD.hs k hkH
  have hhk : heights[k] ≤ pt.length := hD.hmax _ (List.getElem_mem _)
  have hwsl : (wIn eqp pt heights v (wOut T heights eqp pt v) k).length = T := by rw [wIn_length, wOut_length]
  have hwk := hwt k (by omega)
  have hW0 := hD.wrd k hkT
  have hhk' : heights[k] < 2 ^ 64 := by omega
  have hv' : v < 2 ^ 64 := by omega
  have hR := And.intro h2 (And.intro h11 (And.intro h12 (And.intro h13 h14)))
  unfold At
  rv_introT hR
  rv_symTH hp stop [652]
  all_goals try first
    | exact hHs.1.1.1
    | exact absurd hc (by
        rw [show T + 1 - k = (T - k) + 1 by omega, ofNat_succ_m1]; exact ofNat_ne (by omega) (by omega) (by omega))
  all_goals rw [hfr.rd hHs.1, hHs.2] at hc
  all_goals rw [hfr.rd hHs.1, hHs.2]
  · have hlt := (ofNat_lt_ofNat hv' hhk').1 hc
    refine prod_step (w := Model.limbs (wIn eqp pt heights v (wOut T heights eqp pt v) k)[k])
      (f := Model.limbs (factor eqp pt v heights[k])) (wa := c.wp + BitVec.ofNat 64 (16 * k) + 8#64)
      hp hW hroom h16 rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [Tactic.rf_get_x15, limbs_factor]; simp only [gt_iff_lt, hlt, ↓reduceIte]; exact d4
    · rw [Tactic.rf_get_x10]; simp (disch := decide) only [getMem_setMem_off]
      rw [limbs_factor, ult_one hc, neg1_and, d2, d1]; simp only [gt_iff_lt, hlt, ↓reduceIte]
    · rw [wa_m8, MachineState.getMem_setMem_ne (Rd.ne_stk hW0.1 (by rv_closeTH)),
        MachineState.getMem_setMem_ne (Rd.ne_stk hW0.1 (by rv_closeTH))]
      exact hwk.1
    · rw [MachineState.getMem_setMem_ne (Rd.ne_stk hW0.2 (by rv_closeTH)),
        MachineState.getMem_setMem_ne (Rd.ne_stk hW0.2 (by rv_closeTH))]
      exact hwk.2
    · rw [wa_m8]; exact hW0.1
    · exact hW0.2
    · rw [wa_m8]; exact hD.wst _ (by rw [toNat_off (by omega)]; omega) (by rw [toNat_off (by omega)]; omega)
    · exact hD.wst _ (by rw [toNat_off8 (by omega)]; omega) (by rw [toNat_off8 (by omega)]; omega)
    · unfold Masks; simp (disch := decide) only [getMem_setMem_off]; exact hm
    · rv_staticTH
    · simp only [MachineState.code_setMem]; exact hfr.2.2
    · exact wi_cont hD hC hroom rfl hv hkH hcur d1 d2 d3 d4 d5 hwt hfr hK hkT hwsl hnext hend
  · have hge := Nat.not_lt.2 ((ofNat_le_ofNat hhk' hv').1 hc)
    refine prod_step (w := Model.limbs (wIn eqp pt heights v (wOut T heights eqp pt v) k)[k])
      (f := Model.limbs (factor eqp pt v heights[k])) (wa := c.wp + BitVec.ofNat 64 (16 * k) + 8#64)
      hp hW hroom h16 rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [Tactic.rf_get_x15, limbs_factor]; simp only [gt_iff_lt, hge, ↓reduceIte]; exact d3
    · rw [Tactic.rf_get_x10]; simp (disch := decide) only [getMem_setMem_off]
      rw [limbs_factor, ult_zero hc, neg0_and, BitVec.zero_xor, d1]; simp only [gt_iff_lt, hge, ↓reduceIte]
    · rw [wa_m8, MachineState.getMem_setMem_ne (Rd.ne_stk hW0.1 (by rv_closeTH)),
        MachineState.getMem_setMem_ne (Rd.ne_stk hW0.1 (by rv_closeTH))]
      exact hwk.1
    · rw [MachineState.getMem_setMem_ne (Rd.ne_stk hW0.2 (by rv_closeTH)),
        MachineState.getMem_setMem_ne (Rd.ne_stk hW0.2 (by rv_closeTH))]
      exact hwk.2
    · rw [wa_m8]; exact hW0.1
    · exact hW0.2
    · rw [wa_m8]; exact hD.wst _ (by rw [toNat_off (by omega)]; omega) (by rw [toNat_off (by omega)]; omega)
    · exact hD.wst _ (by rw [toNat_off8 (by omega)]; omega) (by rw [toNat_off8 (by omega)]; omega)
    · unfold Masks; simp (disch := decide) only [getMem_setMem_off]; exact hm
    · rv_staticTH
    · simp only [MachineState.code_setMem]; exact hfr.2.2
    · exact wi_cont hD hC hroom rfl hv hkH hcur d1 d2 d3 d4 d5 hwt hfr hK hkT hwsl hnext hend

set_option maxHeartbeats 50000 in -- one short executor stretch
set_option rv_sym.heap true in
/-- **The coordinate's end** (label 296 to 303 or 1063): the point's cursor advanced; the next coordinate, or the
loop's exit after the last. -/
theorem wo_tail (hp : p[i]? = some (tmpl L)) (hW : WindowsH env top M1)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hD : Dw env top M1 c heights eqp pt T) (hC : CstW top c pt.length heights.length T M0) {v : Nat}
    {r : Reg → Word} {M : MachineState} (hE : WE env top M1 M0 c heights eqp pt T v r M)
    (hnext : ∀ r' M', WO env top M1 M0 c heights eqp pt T (v + 1) r' M' → At p i Q ret top rest 606 r' M')
    (hX : ∀ r' M', WX env top M1 M0 c heights eqp pt T r' M' → At p i Q ret top rest 2126 r' M') :
    At p i Q ret top rest 592 r M := by
  obtain ⟨h2, h13, hv, hcur, hwt, hfr, hK⟩ := hE
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, -⟩ := hC.keep hK
  have hWM : WindowsH env top M := hW.after hfr.2.2
  have hst := hfr.2.1
  have hR := And.intro h2 h13
  have hns := hD.nsmall
  have hinj : c.pp + BitVec.ofNat 64 (16 * (v + 1)) = c.pp + BitVec.ofNat 64 (16 * pt.length) → v + 1 = pt.length := by
    intro h
    have := congrArg BitVec.toNat ((BitVec.add_right_inj c.pp).1 h)
    simp only [BitVec.toNat_ofNat] at this; omega
  have hrw : ∀ j, j < T → Rd env top (c.wp + BitVec.ofNat 64 (16 * j)) ∧
      Rd env top (c.wp + BitVec.ofNat 64 (16 * j) + 8#64) := hD.wrd
  have hfr' : FrW env top c.wp T M1
      (M.setMem (top + 18446744073709551216#64) (c.pp + BitVec.ofNat 64 (16 * (v + 1)))) :=
    hfr.trans (FrW.of_frame (by rv_frameTH) (by rv_staticTH) (by simp only [MachineState.code_setMem]))
  have hK' : KeepW top M0 (M.setMem (top + 18446744073709551216#64) (c.pp + BitVec.ofNat 64 (16 * (v + 1)))) := by
    refine hK.trans fun o ho => ?_
    unfold KeptO at ho
    rw [getMem_set_slot']
    intro e; have := congrArg BitVec.toNat e
    rw [BitVec.toNat_add] at this; simp only [BitVec.toNat_ofNat] at this; omega
  unfold At
  rv_introT hR
  rv_symTH hp stop [606, 2126]
  all_goals rw [hcur, c1, ptr_succ] at hc
  all_goals rw [c1, c2, hcur, ptr_succ]
  · have hn := hinj hc
    refine hX _ _ ⟨rfl, rfl, ?_, hfr', hK'⟩
    rw [← hn]
    exact WtAt.setStk hwt (fun j hj => hrw j (by rw [wOut_length] at hj; exact hj)) (by rv_closeTH)
  · refine hnext _ _ ⟨rfl, by simp only [Tactic.rf_get_x13]; bv_omega, rfl, ?_, ?_, ?_, hfr', hK'⟩
    · rcases Nat.lt_or_ge (v + 1) pt.length with h | h
      · exact h
      · exact absurd (by rw [show v + 1 = pt.length by omega]) hc
    · simp only [MachineState.getMem_setMem_eq]
    · exact WtAt.setStk hwt (fun j hj => hrw j (by rw [wOut_length] at hj; exact hj)) (by rv_closeTH)

/-- **The inner loop** (label 1053): from table `k`, every remaining table's product, then the coordinate's end. -/
theorem wi_loop (hp : p[i]? = some (tmpl L)) (hW : WindowsH env top M1)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hD : Dw env top M1 c heights eqp pt T) (hC : CstW top c pt.length heights.length T M0) {v : Nat}
    (hend : ∀ r' M', WE env top M1 M0 c heights eqp pt T v r' M' → At p i Q ret top rest 592 r' M') :
    ∀ k r M, WI env top M1 M0 c heights eqp pt T v k r M → At p i Q ret top rest 2106 r M := by
  suffices h : ∀ d k r M, heights.length - k = d → WI env top M1 M0 c heights eqp pt T v k r M →
      At p i Q ret top rest 2106 r M from fun k r M => h _ k r M rfl
  intro d
  induction d with
  | zero => intro k r M hd hI; have := hI.2.2.2.2.2.2.1; omega
  | succ d ih =>
    intro k r M hd hI
    exact wi_step hp hW hroom h16 hD hC hI (fun r' M' hI' => ih (k + 1) r' M' (by omega) hI')
      (fun r' M' _ hE => hend r' M' hE)

/-- **The weights loop** (label 303): from coordinate `v`, every remaining coordinate, then the loop's exit. -/
theorem wo_loop (hp : p[i]? = some (tmpl L)) (hW : WindowsH env top M1)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hD : Dw env top M1 c heights eqp pt T) (hC : CstW top c pt.length heights.length T M0)
    (hX : ∀ r' M', WX env top M1 M0 c heights eqp pt T r' M' → At p i Q ret top rest 2126 r' M') :
    ∀ v r M, WO env top M1 M0 c heights eqp pt T v r M → At p i Q ret top rest 606 r M := by
  suffices h : ∀ d v r M, pt.length - v = d → WO env top M1 M0 c heights eqp pt T v r M →
      At p i Q ret top rest 606 r M from fun v r M => h _ v r M rfl
  intro d
  induction d with
  | zero => intro v r M hd hO; have := hO.2.2.2.1; omega
  | succ d ih =>
    intro v r M hd hO
    exact wo_step hp hW hroom h16 hD hC hO (wi_loop hp hW hroom h16 hD hC (fun r' M' hE =>
      wo_tail hp hW hroom h16 hD hC hE (fun r'' M'' hO' => ih (v + 1) r'' M'' (by omega) hO') hX) 0)

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.wo_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.TableSumcheck.wo_loop

end Rv64mc.ProofF.Bus.TableSumcheck
