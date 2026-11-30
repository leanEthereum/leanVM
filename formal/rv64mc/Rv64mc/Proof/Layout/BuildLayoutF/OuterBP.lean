/-
  Rv64mc.Proof.Layout.BuildLayoutF.OuterBP

  `build_layout`'s outer loop's step with the values (label 208, pc 416): `count`'s length written gives `V3F` from
  `count`'s blocks past its length word (`setlen_vals`), then the next table's head with `OIF (k + 1)` or the loop's
  exit with `MSF` (`peF`, `BuildLayoutT.pe_ok`'s run), the blocks there `busBlocksRust`'s by `bpOf_full`.

  ## Main results

  * `setlen_vals`, `peF`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.OuterBV
import Rv64mc.Proof.Layout.BuildLayoutT.OuterE

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Proof.Layout.BuildLayoutT (SFc Kb hP hQ hC ms next_slot)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)
open LeanVM.Protocol.Verifier (BusBlock)

variable {env : Env}

/-- **The values after `count`'s length is written** (label 209): `count`'s `nC` blocks past its length word give
    `V3F`. -/
theorem setlen_vals {M MT : MachineState} {top ret : Word} {regs : Reg → Word} {m : MachineState}
    {B hc hp hl : Word} {nC : Nat} {bp : List BusBlock × List BusBlock × List BusBlock}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (hS : SFc env top ret regs m MT B hc hp hl nC M)
    (hn : nC ≤ (vecCap M (hC top)).toNat)
    (vP : VF env (env.next MT).toNat M (hP top) (hQ top) (hC top) (hP top) bp.1)
    (vQ : VF env (env.next MT).toNat M (hP top) (hQ top) (hC top) (hQ top) bp.2.1)
    (vC : VB env (env.next MT).toNat M (hP top) (hQ top) (hC top) (hC top) bp.2.2) (hnc : nC = bp.2.2.length) :
    V3F env (env.next MT).toNat (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)) (hP top) (hQ top)
      (hC top) bp := by
  obtain ⟨hM, -, -, -, -, iP, iQ, iC, -⟩ := hS
  have hnx := hM.1.2.1
  have hN : env.next (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)) = env.next M :=
    next_slot hlim (by decide)
  have hK : Kb (env.next M).toNat M (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)) :=
    (Kb.refl _ _).slot hlim hnx (by decide)
  have rd : ∀ c : Word, c ≠ 18446744073709551224#64 →
      (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)).getMem (top + c) = M.getMem (top + c) :=
    fun c h => Transcript.getMem_setMem_off h
  have a8 : ∀ c d : Word, top + c + d = top + (c + d) := fun c d => BitVec.add_assoc _ _ _
  have cP : vecCap (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)) (hP top) = vecCap M (hP top) := by
    rw [vecCap_eq, vecCap_eq, rd _ (by decide)]
  have pP : vecPtr (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)) (hP top) = vecPtr M (hP top) := by
    rw [vecPtr_eq, vecPtr_eq, a8, rd _ (by decide)]
  have lP : vecLen (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)) (hP top) = vecLen M (hP top) := by
    rw [vecLen_eq, vecLen_eq, a8, rd _ (by decide)]
  have cQ : vecCap (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)) (hQ top) = vecCap M (hQ top) := by
    rw [vecCap_eq, vecCap_eq, rd _ (by decide)]
  have pQ : vecPtr (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)) (hQ top) = vecPtr M (hQ top) := by
    rw [vecPtr_eq, vecPtr_eq, a8, rd _ (by decide)]
  have lQ : vecLen (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)) (hQ top) = vecLen M (hQ top) := by
    rw [vecLen_eq, vecLen_eq, a8, rd _ (by decide)]
  have cC : vecCap (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)) (hC top) = vecCap M (hC top) := by
    rw [vecCap_eq, vecCap_eq, rd _ (by decide)]
  have pC : vecPtr (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)) (hC top) = vecPtr M (hC top) := by
    rw [vecPtr_eq, vecPtr_eq, a8, rd _ (by decide)]
  have lC : (vecLen (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)) (hC top)).toNat = nC := by
    rw [vecLen_eq, a8]
    simp only [BitVec.reduceAdd, MachineState.getMem_setMem_eq, BitVec.toNat_ofNat]
    have := iC.1.2.1.2.2.2; simp only [Runtime.GrowOne.rvCapAt_eq] at this; rw [vecCap_eq] at hn; omega
  refine ⟨vP.keepK iP hK (by rw [hN]) cP pP cQ pQ cC pC pP lP, vQ.keepK iQ hK (by rw [hN]) cP pP cQ pQ cC pC pQ lQ,
    by rw [lC]; exact hnc, VB.keepK vC iC (by omega) hK (by rw [hN]) cP pP cQ pQ cC pC pC⟩

set_option rv_sym.heap true in
/-- **From label 208** (pc 416) with the values: `count`'s length written, the next table's head (pc 424) with
    `OIF (k + 1)` or the loop's exit (pc 630) with `MSF`. -/
theorem peF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (_hL : L.WF p)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {bc : BytecodeRust} {rows : List (BitVec 64)}
    (hneed : env.stackLimit.toNat + 544 ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0) {k : Nat}
    (h424 : ∀ R M, OIF env top ret regs m bc rows (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 424, ret, top⟩ :: rest, R, M⟩)
    (h630 : ∀ R M, MSF env top ret regs m bc rows R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, P208F env top ret regs m bc rows k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 416, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨MT, B, hcx, hq, hl, nC, r2, r27, r21, r9, r20, hk, hnm, r18, hle, hcap, hS, hXS, hlb, vP, vQ, vC, hnc⟩
  have hSF := BuildLayoutT.SFc.setlen hneed hS hcap
  have hV := setlen_vals hneed hS hcap vP vQ vC hnc
  have hlb' : (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)).getMem
      (top + 18446744073709551104#64) = BitVec.ofNat 64 (lbOf bc.len) := by
    rw [Transcript.getMem_setMem_off (by decide)]; exact hlb
  have hX : XF env top regs bc rows MT B hq hl (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC))
      (bpOf rows (k + 1)) := xf_iff.2 ⟨hXS, hlb', hV⟩
  have hkl : k + 1 ≤ (hsOf rows).length := by rw [← hXS.2.1]; omega
  have hX' : k + 1 = (hsOf rows).length →
      XF env top regs bc rows MT B hq hl (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC))
        (busBlocksRust tablesRust (hsOf rows) rows) := fun h => by rw [← bpOf_full, ← h]; exact hX
  have hM := hS.1
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hl6 : hl.toNat ≤ 6 := by have := hS.2.2.2.1.2.1; omega
  have hlh : hl.toNat = (hsOf rows).length := hXS.2.1
  have ha98 : (top + 18446744073709551224#64).toNat % 8 = 0 := by
    obtain ⟨s, hs⟩ : ∃ s, top.toNat = s + 392 := ⟨top.toNat - 392, by omega⟩
    rw [top_sub (k := 392) rfl (by omega), hs, Nat.add_sub_cancel]; omega
  replace hSF := fun _ : True => hSF
  replace hX := fun _ : True => hX
  replace hX' := fun _ : True => hX'
  clear hS vP vQ vC hV hXS hlb hlb'
  rv_introT r2
  rv_symT hp stop [424, 630] with [_hL]
  all_goals first
    | (refine h630 _ _ ⟨MT, B, hcx, hq, hl, ?_, ?_, ?_, ?_⟩
       · rw [Tactic.rf_get_x2]
       · rw [Tactic.rf_get_x19, r9]
       · rw [r18]; exact hSF trivial
       · rw [r18]
         refine hX' trivial ?_
         have h := ‹R .x27 + 1#64 = R .x21›
         rw [r27, r21, BitVec.ofNat_add_ofNat] at h
         have h' := congrArg BitVec.toNat h
         rw [BitVec.toNat_ofNat] at h'
         omega)
    | (refine h424 _ _ ⟨MT, B, hcx, hq, hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hnm, ?_⟩
       · rw [Tactic.rf_get_x2]
       · rw [Tactic.rf_get_x27, r27, BitVec.ofNat_add_ofNat]
       · rw [Tactic.rf_get_x21, r21]
       · rw [Tactic.rf_get_x19, r9]
       · rw [Tactic.rf_get_x20, r20]
       · have h := ‹¬R .x27 + 1#64 = R .x21›
         rw [r27, r21, BitVec.ofNat_add_ofNat] at h
         by_contra hc
         exact h (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega))
       · rw [r18]; exact hSF trivial
       · rw [r18]; exact hX trivial)

end Rv64mc.Proof.Layout.BuildLayoutF
