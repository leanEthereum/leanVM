/-
  Rv64mc.Proof.Layout.BuildLayoutF.TailErr

  `build_layout` (function 45) at the placements' error (label 432, pc 864), with the values: `Err` at `sret`, the
  drops, the return (`BuildLayoutT.err_ok`), where the Model refuses (`ErrSF`), so that the result is
  `ResultLayoutAt none`.

  ## Main results

  * `post_err`, `errOkF`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.Entry

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Proof.Layout.BuildLayoutT
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- **The functional postcondition with `Err` at `sret`**, the Model refusing. -/
theorem post_err {regs : Reg → Word} {m M : MachineState} {bc : BytecodeRust} {rows : List Word} {r' : Reg → Word}
    (hn : buildLayoutRust bc.len (regs .x12) rows = none) (h : M.getMem (regs .x10) = 18446744073709551615#64) :
    PostF env bc rows regs m r' M := by
  refine ⟨fun h' => absurd h h', ?_⟩
  unfold Spec.Layout.BuildLayout.Post
  rw [hn]
  show MachineState.getMem _ (regs .x10 + BitVec.ofNat 64 0) = _
  rw [BitVec.add_zero, h]
  rfl

set_option rv_sym.heap true in
/-- **The residual's error** (label 432, pc 864) with the values: `Err` at `sret`, the four drops, the return, the
    Model refusing (`BuildLayoutT.err_ok`). -/
theorem errOkF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needT : Nat} (hnB : 544 + needB ≤ need) (hnT : 544 + needT ≤ need)
    (hdb : Runtime.DropSliceT.DropSliceSpecT env 48 p L.dropGlueVecBusBlock.idx needB)
    (hdt : Runtime.DropTablesT.SpecT env p L.dropGlueVecTable.idx needT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {bc : BytecodeRust} {rows : List Word}
    (hk : ∀ r' m', HoldsT.post env (PostF env bc rows) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hpre : PreT env regs m) (h2 : regs .x2 = top)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0) :
    ∀ R M, ErrSF env top ret regs m bc rows R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 864, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨⟨M0, MT, B, hc, hp', hl, r2, r22, hSF, hFr⟩, hnone⟩
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hM := hFr.mem
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  obtain ⟨bP, bQ, bC⟩ := bufs3 hlim hSF hFr
  obtain ⟨hMem, hFV, hFW, -, ⟨hT, hTw, hTa, hTn, hTm, hTk⟩, -⟩ := hSF
  obtain ⟨hn0, hn1, hk1, -⟩ := Fr.get hFr
  have hTs : TabsT env M B := hT.keep hTw hTa hTn (by omega) (hTk.trans hk1 (by omega))
  have hTd := tabs_drop hTs (by have := env.heapEnd.isLt; have := env.layout; omega)
  have hB6 : BufT env M 6#64 B 80 := by
    rcases hTw with h | h
    · exact .inr ⟨h.1, by unfold Env.Live; simp; omega, hTa⟩
    · have := env.layout; omega
  have hs := hpre.1
  rw [h2] at hs
  replace hMem := fun _ : True => hMem
  replace hFV := fun _ : True => hFV
  replace hFW := fun _ : True => hFW
  replace hTd := fun _ : True => hTd
  replace hT := fun _ : True => hT
  replace hTk := fun _ : True => hTk
  replace hk1 := fun _ : True => hk1
  replace hFr := fun _ : True => hFr
  replace hnone := fun _ : True => hnone
  rv_introT r2
  rv_symT hp stop [174] with [hL, hnB, hnT] using [hdb, hdt]
  rv_symT hp stop [174] with [hL, hnB, hnT] using [hdb, hdt]
  all_goals
    have hs1 := hs.1
    have hs2 := hs.2
    have hlay := env.layout
    obtain ⟨hM1, nS1⟩ := mem_out (k := 0) (a := R .x22) (v := 18446744073709551615#64) h2 hlim hpre
      (by rw [r22]; omega) (by omega) hM
    obtain ⟨hM2, nS2⟩ := mem_out (k := 8) (a := R .x22 + 8#64) (v := R .x8) h2 hlim hpre
      (by rw [r22, toNat_add_ofNat (by omega)]) (by omega) hM1
    obtain ⟨hM3, nS3⟩ := mem_out (k := 16) (a := R .x22 + 16#64) (v := M.getMem (top + 18446744073709551392#64)) h2
      hlim hpre (by rw [r22, toNat_add_ofNat (by omega)]) (by omega) hM2
    have hn1 := hret1_14.1
    rw [nS3, nS2, nS1] at hn1
    have hn2 := hret2_14.1
    have hn3 : (env.next M).toNat ≤ (env.next m3).toNat := by have := hret3_14.1; omega
    have hx22 : (R .x22).toNat = (regs .x10).toNat := by rw [r22]
    have hM48 : M.getMem (top + 18446744073709551144#64) = B := by
      rw [(hFr trivial).lo hlim (by decide) (by decide)]; exact (hFW trivial).2.2.2.2.2.1
    have hM50 : M.getMem (top + 18446744073709551152#64) = 6#64 := by
      rw [(hFr trivial).lo hlim (by decide) (by decide)]; exact (hFW trivial).2.2.2.2.2.2
  · rw [hM50, hM48]; exact hB6.mono hn3
  · rw [hM50, hM48]
    have e8 : (R .x22 + 8#64).toNat = (R .x22).toNat + 8 := toNat_add_ofNat (by rw [r22]; omega)
    have e16 : (R .x22 + 16#64).toNat = (R .x22).toNat + 16 := toNat_add_ofNat (by rw [r22]; omega)
    refine tablesT_keep (hTd trivial) (by omega) hn3 fun a ha => ?_
    rw [keep3_2 a (.inl (by omega)), keep2_2 a (.inl (by omega)), keep1_2 a (.inl (by rw [nS3, nS2, nS1]; exact ha)),
      get_ne (by omega), get_ne (by omega), get_ne (by omega)]
  · obtain ⟨G1, g1⟩ := Mem.callF hlim hM3 hret1_14 hret1_16 hret1_15
    obtain ⟨G2, g2⟩ := Mem.callF hlim G1 hret2_14 hret2_16 hret2_15
    obtain ⟨G3, g3⟩ := Mem.callF hlim G2 hret3_14 hret3_16 hret3_15
    obtain ⟨G4, g4⟩ := Mem.callF hlim G3 hret4_14 hret4_16 hret4_15
    have e8 : (R .x22 + 8#64).toNat = (R .x22).toNat + 8 := toNat_add_ofNat (by rw [r22]; omega)
    have e16 : (R .x22 + 16#64).toNat = (R .x22).toNat + 16 := toNat_add_ofNat (by rw [r22]; omega)
    refine retOkG hp hL hk hW hlim h16 _ _ (by rw [Tactic.rf_get_x2]) G4 fun r' => post_err (hnone trivial) ?_
    rw [g4 _ (by omega), g3 _ (by omega), g2 _ (by omega), g1 _ (by omega), get_ne (by omega),
      get_ne (by omega), ← r22, MachineState.getMem_setMem_eq]

end Rv64mc.Proof.Layout.BuildLayoutF
