/-
  Rv64mc.Proof.Layout.BuildLayoutF.TailOk

  `build_layout` (function 45) at the `Layout`'s stores (label 457, pc 914) to the return, with the values: the
  headers' copy (`cpOkF`, `BuildLayoutT.cp_ok`), `memcpy` into `sret` and the last stores (`finOkF`,
  `BuildLayoutT.fin_ok`), and the functional postcondition there (`postF_of`): `BuildLayoutT.PostT` by `lay_fin`
  and the specification's `Post`, `buildLayoutRust` being `some (layOf ..)` (`buildLayoutRust_of`) laid out at
  `sret` (`builtAtF`). The placements are frozen at the stores' memory `Mx`, kept by the frame stores and `memcpy`.

  ## Main definitions

  * `PCF`

  ## Main results

  * `cpOkF`, `postF_of`, `finOkF`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.TailOkBuilt
import Rv64mc.Proof.Layout.BuildLayoutF.TailErr

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Proof.Layout.BuildLayoutT
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Spec.Layout (OptPlacementAt)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- **Before `memcpy`** (label 481) with the values: `PC`, `XF` at the outer loop's exit `M0`, the placements
    frozen at `Mx` (the stores' memory, kept since), `log_bytecode`, `stack_log` and Keccak's `log_steps` in `x18`,
    `x23`, `x20`. -/
def PCF (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (bc : BytecodeRust)
    (rows : List (BitVec 64)) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ Mx M0 MT B hc hp hl, R .x2 = top + 18446744073709551072#64 ∧ R .x22 = regs .x10 ∧ R .x19 = hp ∧ R .x24 = hl ∧
    SF env top ret regs m MT B hc hp hl M0 ∧ Fr env ret top regs m M0 M ∧ BufT env Mx (R .x9) (R .x8) 24 ∧
    (R .x21).toNat ≤ (R .x9).toNat ∧ (R .x9).toNat * 24 < 2 ^ 63 ∧
    (∀ w, w < 12 → M.getMem (top + 18446744073709551288#64 + BitVec.ofNat 64 (8 * w)) =
      M0.getMem (top + 18446744073709551136#64 + BitVec.ofNat 64 (8 * w))) ∧
    XF env top regs bc rows MT B hp hl M0 (busBlocksRust tablesRust (hsOf rows) rows) ∧
    (env.next Mx).toNat ≤ (env.next M).toNat ∧ Kb (env.next Mx).toNat Mx M ∧
    ∃ ps, (ksOf bc.len (regs .x12) rows).zipIdx.mapM (placementRust (stackRust (ksOf bc.len (regs .x12) rows)).1) =
        some ps ∧ (R .x21).toNat = ps.length ∧ ArrayAt 24 OptPlacementAt Mx (R .x8) ps ∧
      R .x18 = BitVec.ofNat 64 (lbOf bc.len) ∧
      R .x23 = BitVec.ofNat 64 (stackRust (ksOf bc.len (regs .x12) rows)).2 ∧
      R .x20 = BitVec.ofNat 64 (keccakShapeOf (hsOf rows)).logSteps

set_option hygiene false in
/-- `Fr` across a chain of stores into the frame above `sp + 0xa0`. -/
local macro "frs" : tactic => `(tactic| repeat (refine Fr.slot hlim (by decide) (by decide) ?_))

set_option rv_sym.heap true in
/-- **The headers' copy** with the values (labels 457 to 480, pc 914 to 962, `BuildLayoutT.cp_ok`). -/
theorem cpOkF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (_hL : L.WF p)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {bc : BytecodeRust} {rows : List (BitVec 64)}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h962 : ∀ R M, PCF env top ret regs m bc rows R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 962, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, OkSF env top ret regs m bc rows R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨M0, MT, B, hc, hp', hl, r2, r22, r19, r24, hSF, hFr, hb, h21, h9, hXF, ps, hps, hpl, hpa, r18, r23,
    r20⟩
  have htl := hW.top_le
  have hM := hFr.mem
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hnx := hM.1.2.1
  have hlay := env.layout
  replace hSF := fun _ : True => hSF
  replace hFr := fun _ : True => hFr
  replace hb := fun _ : True => hb
  replace hXF := fun _ : True => hXF
  replace hpa := fun _ : True => hpa
  rv_introT r2
  rv_symT hp stop [962] with [_hL]
  refine h962 _ _ ⟨M, M0, MT, B, hc, hp', hl, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x22, r22],
    by rw [Tactic.rf_get_x19, r19], by rw [Tactic.rf_get_x24, r24], hSF trivial, by frs; exact hFr trivial,
    by rw [Tactic.rf_get_x9, Tactic.rf_get_x8]; exact hb trivial,
    by rw [Tactic.rf_get_x9, Tactic.rf_get_x21]; exact h21, by rw [Tactic.rf_get_x9]; exact h9, ?_, hXF trivial,
    by nxf; exact Nat.le_refl _, ?_, ps, hps, by rw [Tactic.rf_get_x21]; exact hpl,
    by rw [Tactic.rf_get_x8]; exact hpa trivial, by rw [Tactic.rf_get_x18]; exact r18,
    by rw [Tactic.rf_get_x23]; exact r23, by rw [Tactic.rf_get_x20]; exact r20⟩
  · intro w hw
    interval_cases w <;>
      (simp only [Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd]; rdf
       exact (hFr trivial).lo hlim (by decide) (by decide))
  · repeat (refine Kb.slot ?_ hlim (by omega) (by decide))
    exact Kb.refl _ _

/-- **The functional postcondition at the return**: `lay_fin`'s facts at the end memory `X`, the placements and
    the words stored at `sret + 0xa0` on, the bytecode kept. -/
theorem postF_of {X M0 MT Mx : MachineState} {ret top s B hc hp hl : Word} {regs : Reg → Word} {m : MachineState}
    {bc : BytecodeRust} {rows : List Word} {ps : List (Option PlacementRust)} {r' : Reg → Word} {cap q n : Word}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (hs : StackObj top s 192) (hsa : s.toNat % 8 = 0)
    (hs10 : s = regs .x10)
    (hSF : SF env top ret regs m MT B hc hp hl M0)
    (hXF : XF env top regs bc rows MT B hp hl M0 (busBlocksRust tablesRust (hsOf rows) rows)) (hrows : rows ≠ [])
    (hn : (env.next M0).toNat ≤ (env.next X).toNat) (hnx : (env.next X).toNat ≤ env.heapEnd.toNat)
    (hk : Kb (env.next M0).toNat M0 X)
    (hX : ∀ w, w < 12 → X.getMem (s + BitVec.ofNat 64 (8 * w)) =
      M0.getMem (top + 18446744073709551136#64 + BitVec.ofNat 64 (8 * w)))
    (hhc : X.getMem (s + 120#64) = hc) (hhp : X.getMem (s + 128#64) = hp) (hhl : X.getMem (s + 136#64) = hl)
    (h144 : X.getMem (s + 144#64) = M0.getMem (top + 18446744073709551080#64))
    (h152 : X.getMem (s + 152#64) = M0.getMem (top + 18446744073709551120#64))
    (h160 : X.getMem (s + 160#64) = BitVec.ofNat 64 (lbOf bc.len))
    (h168 : X.getMem (s + 168#64) = BitVec.ofNat 64 (stackRust (ksOf bc.len (regs .x12) rows)).2)
    (h176 : X.getMem (s + 176#64) = BitVec.ofNat 64 (keccakShapeOf (hsOf rows)).logSteps)
    (h184 : X.getMem (s + 184#64) = 12#64)
    (hps : (ksOf bc.len (regs .x12) rows).zipIdx.mapM (placementRust (stackRust (ksOf bc.len (regs .x12) rows)).1) =
      some ps)
    (hpa : ArrayAt 24 OptPlacementAt Mx q ps) (hpl : n.toNat = ps.length) (hle : n.toNat ≤ cap.toNat)
    (hc63 : cap.toNat * 24 < 2 ^ 63) (hb : BufT env Mx cap q 24) (hnM : (env.next Mx).toNat ≤ (env.next X).toNat)
    (hkM : Kb (env.next Mx).toNat Mx X) (h96 : X.getMem (s + 96#64) = cap) (h104 : X.getMem (s + 104#64) = q)
    (h112 : X.getMem (s + 112#64) = n) (hbc : Spec.Walk.BytecodeAt env X (regs .x11) bc) :
    PostF env bc rows regs m r' X := by
  subst hs10
  have hFV := hSF.2.1
  have hpos : 0 < ps.length := by
    rw [mapM_length hps, List.length_zipIdx]; exact ksOf_pos _ _ _
  have hvt : VecT env X (regs .x10 + 96#64) 24 := by
    obtain ⟨s1, s2⟩ := hs
    have hw : InWin env (regs .x10 + 96#64) 24 := .inr ⟨by rw [toNat_add_ofNat (by omega)]; omega,
      by rw [toNat_add_ofNat (by omega)]; omega⟩
    rcases hb with h0 | ⟨g1, g2, g3⟩
    · omega
    · refine vecT_of hw (by rw [toNat_add_ofNat (by omega)]; omega) h96 (by rw [add_ofNat]; exact h104)
        (by rw [add_ofNat]; exact h112) (.inr ⟨g1, by unfold Env.Live at g2 ⊢; omega, g3⟩) hle hc63
  refine ⟨fun _ => lay_fin hlim hs hsa hSF hn hnx hk hX hvt hhc hhp hhl h144 h152, ?_⟩
  unfold Spec.Layout.BuildLayout.Post
  rw [buildLayoutRust_of hXF.1, hps, Option.map_some]
  exact builtAtF hSF hXF hrows hn hk hX hhc hhp hhl (h144.trans hFV.1) (h152.trans hFV.2.2) h160 h168 h176 h184
    (placementsAtF hpa hpl hpos hle hc63 hb hnM hkM h96 (by rw [add_ofNat]; exact h104)
      (by rw [add_ofNat]; exact h112)) hbc

end Rv64mc.Proof.Layout.BuildLayoutF
