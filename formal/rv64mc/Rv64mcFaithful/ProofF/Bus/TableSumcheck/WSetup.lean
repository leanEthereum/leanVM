/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.WSetup

  **`table_sumcheck`'s weights loop's constants** (labels 231 to 295): the point's end, the masks, `T + 1`, the
  weights' and the heights' ends spilled; to the coordinate head with no coordinate done.

  ## Main results

  * `wsetup`, `weights`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.WLoop

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At Rd shl4_ofNat getMem_setMem_off getMem_setMem_rd ptr_succ)
open LeanVM.Parameters
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {M1 : MachineState} {c : Cw} {heights : List Nat} {eqp pt : List E} {T : Nat}

/-- The heights' end less `8`, shifted down and back. -/
theorem hend_eq (q : Word) (H : Nat) :
    (BitVec.ofNat 64 (8 * H) + 18446744073709551608#64) >>> 3 <<< 3 + q + 8#64 = q + BitVec.ofNat 64 (8 * H) := by
  bv_omega

theorem hcnt_le {H T : Nat} (h1 : 0 < H) (h2 : H ≤ T) (h3 : T < 2 ^ 60) :
    ¬ BitVec.ofNat 64 T < (BitVec.ofNat 64 (8 * H) + 18446744073709551608#64) >>> 3 := by
  bv_omega

set_option maxHeartbeats 230000 in -- one executor stretch, eighteen slot stores
set_option rv_sym.heap true in
/-- **The loop's constants** (label 231 to 303): some coordinate, `1 ≤ |heights| ≤ T`; the point's end, the masks,
`T + 1`, the weights' high limbs' start and the heights' end spilled, `0x0b0` the point. -/
theorem wsetup (hp : p[i]? = some (tmpl L)) (hW : WindowsH env top M1)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hdat : (L.d_c8_d07a1b83.hi + L.d_c8_d07a1b83.lo, 0x8888888888888888#64) ∈ env.data)
    (hn : 0 < pt.length) (hns : pt.length < 2 ^ 58) (hH : 0 < heights.length) (hHT : heights.length ≤ T)
    (hT : T < 2 ^ 60) {r : Reg → Word} {M : MachineState}
    (h2 : r .x2 = top + 18446744073709551040#64) (h8 : r .x8 = BitVec.ofNat 64 (8 * heights.length))
    (h22 : r .x22 = BitVec.ofNat 64 heights.length)
    (m48 : M.getMem (top + 18446744073709551112#64) = BitVec.ofNat 64 pt.length)
    (m40 : M.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 T)
    (m20 : M.getMem (top + 18446744073709551072#64) = c.pp)
    (m38 : M.getMem (top + 18446744073709551096#64) = c.wp)
    (m98 : M.getMem (top + 18446744073709551192#64) = c.hp)
    (m90 : M.getMem (top + 18446744073709551184#64) = c.ep)
    (hwt : WtAt M c.wp (wOut T heights eqp pt 0)) (hfr : FrW env top c.wp T M1 M)
    (hrw : ∀ j, j < T → Rd env top (c.wp + BitVec.ofNat 64 (16 * j)) ∧
      Rd env top (c.wp + BitVec.ofNat 64 (16 * j) + 8#64))
    (hk : ∀ r' M', WO env top M1 M' c heights eqp pt T 0 r' M' → CstW top c pt.length heights.length T M' →
      (∀ o : Word, (o.toNat < 0x78 ∨ (0x88 ≤ o.toNat ∧ o.toNat < 0xa0)) →
        M'.getMem (top + 18446744073709551040#64 + o) = M.getMem (top + 18446744073709551040#64 + o)) →
      At p i Q ret top rest 606 r' M') :
    At p i Q ret top rest 462 r M := by
  have hWM : WindowsH env top M := hW.after hfr.2.2
  have hst := hfr.2.1
  have hd1 := hWM.data_ok _ hdat
  have hR := And.intro h2 (And.intro h8 h22)
  unfold At
  rv_introT hR
  rv_symTH hp stop [606]
  all_goals try (guard_target =ₛ inWindow (L.d_c8_d07a1b83.hi + L.d_c8_d07a1b83.lo) 8 = true; exact hd1.1)
  all_goals try (guard_target =ₛ (L.d_c8_d07a1b83.hi + L.d_c8_d07a1b83.lo).toNat % 8 = 0; exact hd1.2)
  · exact absurd (m40 ▸ hc) (hcnt_le hH hHT hT)
  have h88 : ∀ X, (M.setMem (top + 18446744073709551200#64) X).getMem (L.d_c8_d07a1b83.hi + L.d_c8_d07a1b83.lo) =
      0x8888888888888888#64 := fun X => getMem_data hdat (EnvH.static_setMem_stack hst
        (show env.stackLimit.toNat ≤ (top + 18446744073709551200#64).toNat ∧
          (top + 18446744073709551200#64).toNat < top.toNat - 104 by rv_closeTH).1)
  have hwl : ∀ j, j < (wOut T heights eqp pt 0).length → Rd env top (c.wp + BitVec.ofNat 64 (16 * j)) ∧
      Rd env top (c.wp + BitVec.ofNat 64 (16 * j) + 8#64) := fun j hj => hrw j (by rw [wOut_length] at hj; exact hj)
  refine hk _ _ ⟨rfl, rfl, rfl, hn, ?_, ?_, ?_, KeepW.refl _ _⟩ ?_ ?_
  · simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
    rw [m20]; simp
  · repeat' refine WtAt.setStk ?_ hwl ?_
    · exact hwt
    all_goals rv_closeTH
  · refine hfr.trans (FrW.of_frame ?_ ?_ ?_)
    · rv_frameTH
    · rv_staticTH
    · simp only [MachineState.code_setMem]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
    · rw [m20, m48, shl4_ofNat hns]
    · rw [m90]
    · rw [m40, BitVec.ofNat_add]
    · rw [m38]
    · rw [m98]
    · rw [m98, hend_eq _ _]
    · exact h88 _
  · intro o ho
    repeat rw [getMem_set_slot']
    all_goals
      intro e; have := congrArg BitVec.toNat e
      rw [BitVec.toNat_add] at this; simp only [BitVec.toNat_ofNat] at this; omega

/-- **The weights loop with its constants** (label 231 to 1063): the weights after every coordinate; the frame's
slots below `0x078` and from `0x088` to `0x0a0` kept. -/
theorem weights (hp : p[i]? = some (tmpl L)) (hW : WindowsH env top M1)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hdat : (L.d_c8_d07a1b83.hi + L.d_c8_d07a1b83.lo, 0x8888888888888888#64) ∈ env.data)
    (hD : Dw env top M1 c heights eqp pt T) (hn : 0 < pt.length) {r : Reg → Word} {M : MachineState}
    (h2 : r .x2 = top + 18446744073709551040#64) (h8 : r .x8 = BitVec.ofNat 64 (8 * heights.length))
    (h22 : r .x22 = BitVec.ofNat 64 heights.length)
    (m48 : M.getMem (top + 18446744073709551112#64) = BitVec.ofNat 64 pt.length)
    (m40 : M.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 T)
    (m20 : M.getMem (top + 18446744073709551072#64) = c.pp)
    (m38 : M.getMem (top + 18446744073709551096#64) = c.wp)
    (m98 : M.getMem (top + 18446744073709551192#64) = c.hp)
    (m90 : M.getMem (top + 18446744073709551184#64) = c.ep)
    (hwt : WtAt M c.wp (wOut T heights eqp pt 0)) (hfr : FrW env top c.wp T M1 M)
    (hX : ∀ M0 r' M', WX env top M1 M0 c heights eqp pt T r' M' →
      (∀ o : Word, (o.toNat < 0x78 ∨ (0x88 ≤ o.toNat ∧ o.toNat < 0xa0)) →
        M'.getMem (top + 18446744073709551040#64 + o) = M.getMem (top + 18446744073709551040#64 + o)) →
      At p i Q ret top rest 2126 r' M') :
    At p i Q ret top rest 462 r M := by
  have hT := hD.wsz
  refine wsetup hp hW hroom h16 hdat hn (by have := hD.nsmall; omega) (hD.hpos hn) hD.hle (by omega) h2 h8 h22 m48
    m40 m20 m38 m98 m90 hwt hfr hD.wrd (fun r' M' hO hC hS => wo_loop hp hW hroom h16 hD hC
      (fun r'' M'' hX' => hX M' r'' M'' hX' fun o ho => ?_) 0 r' M' hO)
  have hK := hX'.2.2.2.2 o ⟨by omega, by omega⟩
  exact hK.trans (hS o ho)

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.TableSumcheck.weights

end Rv64mc.ProofF.Bus.TableSumcheck
