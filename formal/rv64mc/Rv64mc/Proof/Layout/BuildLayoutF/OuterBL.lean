/-
  Rv64mc.Proof.Layout.BuildLayoutF.OuterBL

  `build_layout`'s inner loop with the values (label 272, pc 544): one iteration (`inF`, `BuildLayoutT.in_ok`'s run
  over `OuterBW`'s sealed calls) stores table `k`'s count block over column `j` (`cbOf`): its coordinates `col`'s
  `Model.colRust l 0` cloned, its words the frame's height and row and the table's tag (`inner_vals`). The loop by
  induction on the columns left (`in_loopF`), to label 208 (`P208F`), `count` then holding `bpOf rows (k + 1)`'s.

  ## Main results

  * `inF`, `in_loopF`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.OuterBW
import Rv64mc.Proof.Layout.BuildLayoutF.OuterBSt

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Proof.Layout.BuildLayoutT (SFc Fr Kb InB Off3 VI hP hQ hC hD dec1 dec1_ne AlPre AlPost CoPre CoPost
  ClPre ClPost DgPre DgPost up1)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FromElemVecFormT (VecFormT)
open Rv64mc.Proof.Layout.ExtendTrustedT (InFoot bufHi)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)
open LeanVM.Protocol.Verifier (BusBlock)

variable {env : Env}

set_option rv_sym.heap true in
/-- **One iteration of the inner loop with the values** (pc 544): `alloc(24)`, `col` into it, its clone into
    `sp + 0xd8`, the drop, the six stores into `count`'s next slot; back to the head (pc 544) or to label 208
    (pc 416). -/
theorem inF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needC needL needD needP : Nat} (hnA : 544 + needA ≤ need) (hnC : 544 + needC ≤ need)
    (hnL : 544 + needL ≤ need) (hnD : 544 + needD ≤ need) (hnP : 544 + needP ≤ need)
    (halloc : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hcol : ColAlT.colSpecT env p L.col.idx needC) (hcl : CloneFormsF.SpecF env p L.clone.idx needL)
    (hdr : Runtime.DropT.DropSpecT env p L.dropGlueVecForm.idx needD)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {bc : BytecodeRust} {rows : List (BitVec 64)}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {k n j : Nat}
    (hnext : ∀ R M, IIF env top ret regs m bc rows k n (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 544, ret, top⟩ :: rest, R, M⟩)
    (h416 : ∀ R M, P208F env top ret regs m bc rows k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 416, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, IIF env top ret regs m bc rows k n j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 544, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨MT, B, hcx, hq, hl, cols, L0, r2, r27, r21, r9, r20, r22, hk, hnm, hS, hL0, hroom, hj, r18, r8, r24,
    r23, hcols, hXS, hlb, vP, vQ, vC, hL0m, hn, hWs, hsw⟩
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hM := hS.1
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hk6 : k < 6 := by have := hS.2.2.2.1.2.1; omega
  have hTw := hS.2.2.2.2.1.2.1
  have hTa := hS.2.2.2.2.1.2.2.1
  have hBlt : B.toNat + 480 < 2 ^ 64 := hTw.lt
  have hng : 0x10000000 ≤ (env.next M).toNat := hWM.next_ge
  have w72 : inWindow (R .x22 + 72#64) 8 = true ∧ (R .x22 + 72#64).toNat % 8 = 0 := by
    rw [r22]
    exact hTw.dword_add (k := 72) hWM hTa (toNat_add_ofNat (by omega)) (by omega) (by omega)
  have wc : inWindow (R .x23) 8 = true ∧ (R .x23).toNat % 8 = 0 := by rw [r23]; exact hcols j hj
  have hFr := Fr.init hM
  have hjl : j < (tablesRust.getD k default).countColumns.length := by omega
  have hlm : ((tablesRust.getD k default).countColumns.getD j 0) < 2 ^ 64 :=
    cols_lt k hk6 _ (by rw [List.getD_eq_getElem _ _ hjl]; exact List.getElem_mem hjl)
  have hcolw : M.getMem (R .x23) = BitVec.ofNat 64 ((tablesRust.getD k default).countColumns.getD j 0) := by
    have h := (hWs M hS0).2 j (by simp only [List.length_map]; exact hjl)
    rw [r23, h, List.getElem_map, List.getD_eq_getElem _ _ hjl]
  have vCi := hS.2.2.2.2.2.2.2.1
  obtain ⟨g1, g2, g3⟩ := vCi.buf.resolve_left (by omega)
  unfold ExtendTrustedT.bufHi at g2
  have hcap63 : (vecCap M (hC top)).toNat * 48 < 2 ^ 63 := vCi.1.2.1.2.2.2
  have hbig := env.heapEnd.isLt
  have hx8 : (R .x8).toNat = (vecPtr M (hC top)).toNat + 48 * (L0 + j) := by
    rw [r8]; exact toNat_add_ofNat (by omega)
  have hBw : InWin env (vecPtr M (hC top)) (48 * (vecCap M (hC top)).toNat) := .inl ⟨g1, by omega⟩
  have ws : ∀ c, c % 8 = 0 → c + 8 ≤ 48 → inWindow (R .x8 + BitVec.ofNat 64 c) 8 = true ∧
      (R .x8 + BitVec.ofNat 64 c).toNat % 8 = 0 := fun c h1 h2 =>
    hBw.dword_add hWM g3 hx8 (by omega) (by omega)
  have w0 : inWindow (R .x8) 8 = true ∧ (R .x8).toNat % 8 = 0 := hBw.dword hWM g3 hx8 (by omega) (by omega)
  have w8 := ws 8 (by decide) (by decide)
  have w16 := ws 16 (by decide) (by decide)
  have w24 := ws 24 (by decide) (by decide)
  have w32 := ws 32 (by decide) (by decide)
  have w40 := ws 40 (by decide) (by decide)
  clear ws
  replace hS := fun _ : True => hS
  replace hFr := fun _ : True => hFr
  replace hcols := fun _ : True => hcols
  replace hx8 := fun _ : True => hx8
  replace hcolw := fun _ : True => hcolw
  replace hXS := fun _ : True => hXS
  replace hlb := fun _ : True => hlb
  replace vP := fun _ : True => vP
  replace vQ := fun _ : True => vQ
  replace vC := fun _ : True => vC
  replace hWs := fun _ : True => hWs
  replace hsw := fun _ : True => hsw
  clear vCi hBw
  rv_introT r2
  rv_symT hp stop [544, 416] with [hL, hnA, hnC, hnL, hnD, hnP] using [al_sealedF (ret := ret) (regs := regs)
    (m := m) (Mj := M) halloc hlim, co_sealedF (ret := ret) (regs := regs) (m := m) (Mj := M) hcol hlim hng hlm,
    cl_sealedF (ret := ret) (regs := regs) (m := m) (Mj := M)
      (f := colRust ((tablesRust.getD k default).countColumns.getD j 0) 0) hcl hlim htl h16 hng,
    dg_sealedF (ret := ret) (regs := regs) (m := m) (Mj := M)
      (f := colRust ((tablesRust.getD k default).countColumns.getD j 0) 0) hdr hlim htl, hpanic]
  · exact wc.1
  · unfold AlPreF AlPre
    exact ⟨⟨by rw [up1, Tactic.rf_get_x2], by rw [up1, Tactic.rf_get_x10], hFr trivial⟩, rfl, rfl⟩
  · unfold AlPostF AlPost at hret1_16
    obtain ⟨⟨f1, f2, f3, f4⟩, fs⟩ := hret1_16
    unfold CoPreF CoPre
    simp (disch := decide) only [up1, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12]
    exact ⟨⟨trivial, f1, f2, f3, f4⟩, fs, hcolw trivial, trivial⟩
  · unfold CoPostF CoPost at hret3_16
    rw [up1, Tactic.rf_get_x10] at hret3_16
    obtain ⟨⟨f1, f2, f3, f4, f5⟩, fs, ff⟩ := hret3_16
    have hlt := (env.next m3).isLt
    unfold ClPreF ClPre
    simp (disch := decide) only [up1, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12]
    refine ⟨⟨trivial, trivial, trivial, f1, f2, f3, f4, f5⟩,
      CloneFormsF.srcEx_intro (lo := env.next m1) (hi := env.next m3)
      ⟨rfl, ⟨?_, fun k hk => ?_⟩,
      Nat.le_refl _⟩, fs⟩
    · simp (disch := decide) only [List.length_singleton, up1, Tactic.rf_get_x11]; omega
    obtain rfl : k = 0 := by simp at hk; omega
    simp (disch := decide) only [up1, Tactic.rf_get_x11]
    simpa using ff
  · exact w72.1
  · unfold ClPostF ClPost at hret4_16
    obtain ⟨⟨f1, f2, f3⟩, fc, fs⟩ := hret4_16
    exact drpre_ofF hlim htl (by rw [up1, Tactic.rf_get_x2]) f1 f2 f3 fc fs
  · exact w32.1
  · exact w40.1
  · exact w0.1
  · exact w8.1
  · exact w16.1
  · exact w24.1
  all_goals
    unfold DgPostF DgPost at hret5_16
    obtain ⟨⟨d1, d2, d3⟩, ⟨lo, hi, hlo, hhi, hco⟩, sl5⟩ := hret5_16
    unfold CoPostF at hret3_16
    have sl3 := hret3_16.2.1
    unfold ClPostF ClPost at hret4_16
    have hK4 := (hret4_16.1.1).get.2.2.1
    have hS5 := SFc.fr hlim (hS trivial) d1
    obtain ⟨hSf, k0, k8, k16⟩ := hS5
    have qD : (hD top).toNat = top.toNat - 328 := top_sub rfl (by omega)
    have hsp : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
    have kd : ∀ c : Word, 18446744073709551072 ≤ c.toNat → m5.getMem (top + c) = _ := fun c hc =>
      keep5_1 (top + c) (Tactic.le_of_toNat (by have := c.isLt; rw [hsp, BitVec.toNat_add]; omega))
    have e0 : m5.getMem (hD top) = m4.getMem (top + 18446744073709551288#64) := by
      rw [kd _ (by decide)]; rdf
    have e8 : m5.getMem (hD top + 8#64) = m4.getMem (top + 18446744073709551296#64) := by
      rw [show hD top + 8#64 = top + 18446744073709551296#64 by rw [BitVec.add_assoc]; rfl, kd _ (by decide)]
      rdf
    have e16 : m5.getMem (hD top + 16#64) = m4.getMem (top + 18446744073709551304#64) := by
      rw [show hD top + 16#64 = top + 18446744073709551304#64 by rw [BitVec.add_assoc]; rfl, kd _ (by decide)]
      rdf
    rw [← e0, ← e8, ← e16]
    have cC : vecCap m5 (hC top) = vecCap M (hC top) := by rw [vecCap_eq, vecCap_eq, k0]
    have pC : vecPtr m5 (hC top) = vecPtr M (hC top) := by rw [vecPtr_eq, vecPtr_eq, k8]
    have lC : vecLen m5 (hC top) = vecLen M (hC top) := by rw [vecLen_eq, vecLen_eq, k16]
    have hb2 : ∀ {o : Word} {c : Word}, o = top + c → 18446744073709551072 ≤ c.toNat → c.toNat < 18446744073709551216 →
        ((vecCap M o).toNat = 0 ∨ bufHi M o ≤ (env.next M).toNat) →
        ((vecCap m5 o).toNat = 0 ∨ bufHi m5 o ≤ (env.next M).toNat) := fun {o c} ho h1 h2 hb => by
      have e1 : vecCap m5 o = vecCap M o := by rw [vecCap_eq, vecCap_eq, ho]; exact d1.lo hlim h1 (by omega)
      have e2 : vecPtr m5 o = vecPtr M o := by
        rw [vecPtr_eq, vecPtr_eq, ho, BitVec.add_assoc]; exact d1.lo hlim (by simp; omega) (by simp; omega)
      unfold bufHi at *; rw [e1, e2]; exact hb
    have vPi := (hS trivial).2.2.2.2.2.1
    have vQi := (hS trivial).2.2.2.2.2.2.1
    have bP := hb2 (c := 18446744073709551160#64) rfl (by decide) (by decide)
      (by rcases vPi.buf with h | ⟨-, h, -⟩ <;> [exact .inl h; exact .inr h])
    have bQ := hb2 (c := 18446744073709551184#64) rfl (by decide) (by decide)
      (by rcases vQi.buf with h | ⟨-, h, -⟩ <;> [exact .inl h; exact .inr h])
    obtain ⟨hS6, c0, c8, rd5, eS⟩ := BuildLayoutT.inner_st (nC := L0 + j) (Nf := (env.next M).toNat)
      (S := R .x8) (v1 := MachineState.getMem m3 (top + 18446744073709551400#64))
      (v2 := MachineState.getMem m4 (R .x22 + 72#64)) (v3 := MachineState.getMem m3 (top + 18446744073709551488#64))
      hlim htl hSf hnm (by rw [cC]; omega) (by rw [pC, r8]) d2 d3 bP bQ
      (by unfold bufHi; rw [cC, pC]; omega)
    have hx8' := hx8 trivial
    have hS48 : (R .x8).toNat + 48 < 2 ^ 64 := by omega
    obtain ⟨cr0, cr8, cr16, cr24, cr32, cr40⟩ := chain_reads (M := m5) (S := R .x8)
      (MachineState.getMem m3 (top + 18446744073709551400#64)) (MachineState.getMem m4 (R .x22 + 72#64))
      (m5.getMem (hD top)) (m5.getMem (hD top + 8#64)) (m5.getMem (hD top + 16#64))
      (MachineState.getMem m3 (top + 18446744073709551488#64)) hS48 rfl
    have hcsl : ((midOf rows k).2.2 ++ ((tablesRust.getD k default).countColumns.take j).map (cbOf rows k)).length =
        L0 + j := by
      simp only [List.length_append, List.length_map, List.length_take]; omega
    obtain ⟨vP5, vQ5, vC5, hlb5⟩ := vals_fr hlim (hS trivial) d1 (vP trivial) (vQ trivial) (vC trivial)
      (by omega) (hlb trivial)
    have hnx5 := d1.get.2.1
    have ecap := congrArg BitVec.toNat cC
    have eptr := congrArg BitVec.toNat pC
    have hn6 := rd5 env.nextAddr (.inr (by have := env.layout; have := (Fr.mem d1).1.2.1; omega))
    obtain ⟨vP6, vQ6, vC6, hfr6⟩ := inner_vals (cs := (midOf rows k).2.2 ++
        ((tablesRust.getD k default).countColumns.take j).map (cbOf rows k))
      (b := cbOf rows k ((tablesRust.getD k default).countColumns.getD j 0)) (lo := lo) (hi := hi)
      hlim (by rw [hcsl]; exact hSf) vP5 vQ5 vC5 (by rw [hcsl, cC]; omega) (by rw [hcsl, pC, r8])
      (by rw [hcsl]; exact eS) rd5 hn6 hco (by have := (hS trivial).2.2.2.2.1.2.2.2.2.1; omega) hhi
      (bP.imp_right fun h => h.trans hlo) (bQ.imp_right fun h => h.trans hlo)
      (by unfold bufHi; rw [cC, pC]; omega) cr0 cr8 cr16
      (by rw [cr24, sl3.1]; exact (hsw trivial).1)
      (by rw [cr32, sl3.2, (hsw trivial).2]; simp [cbOf, blkOf])
      (by rw [cr40, r22, owner_word (hS trivial) hk6 hK4]; rfl)
    have hlb6 : _ = BitVec.ofNat 64 (lbOf bc.len) := (hfr6 _ (by decide)).trans hlb5
    have hsw6 : SW top rows k _ := ⟨(hfr6 _ (by decide)).trans (sl5.1.trans (hsw trivial).1),
      (hfr6 _ (by decide)).trans (sl5.2.trans (hsw trivial).2)⟩
    have qC : (hC top).toNat = top.toNat - 408 := top_sub rfl (by omega)
    have hsl : (env.stackLimit).toNat ≤ top.toNat - 544 := by omega
    have hlay := env.layout
    generalize hM6 : ((((((m5.setMem (R .x8 + 32#64) (MachineState.getMem m3 (top + 18446744073709551400#64))).setMem
        (R .x8 + 40#64) (MachineState.getMem m4 (R .x22 + 72#64))).setMem (R .x8) (m5.getMem (hD top))).setMem
        (R .x8 + 8#64) (m5.getMem (hD top + 8#64))).setMem (R .x8 + 16#64) (m5.getMem (hD top + 16#64))).setMem
        (R .x8 + 24#64) (MachineState.getMem m3 (top + 18446744073709551488#64))) = M6
      at hS6 c0 c8 rd5 vP6 vQ6 vC6 hfr6 hlb6 hsw6 ⊢
    have l5 : (vecLen M6 (hC top)).toNat = L0 := by
      rw [vecLen_eq, rd5 _ (.inr (by rw [toNat_add_ofNat (by omega), qC]; omega)), ← vecLen_eq, lC, hL0]
    have c5 : vecCap M6 (hC top) = vecCap M (hC top) := by rw [vecCap_eq, c0, ← vecCap_eq, cC]
    have p5 : vecPtr M6 (hC top) = vecPtr M (hC top) := by rw [vecPtr_eq, c8, ← vecPtr_eq, pC]
    have hn60 : n < 2 ^ 60 := by omega
  · have hj1 : j + 1 < n := by
      have h := ‹¬R .x24 + 18446744073709551615#64 = 0#64›
      rw [r24] at h
      exact dec1_ne hj h
    refine hnext _ _ ⟨MT, B, hcx, hq, hl, cols, L0, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x27, r27],
      by rw [Tactic.rf_get_x21, r21], by rw [Tactic.rf_get_x9, r9], by rw [Tactic.rf_get_x20, r20],
      by rw [Tactic.rf_get_x22, r22], hk, hnm, by rw [← Nat.add_assoc]; exact hS6, l5, by rw [c5]; exact hroom,
      hj1, ?_, ?_, ?_, ?_, hcols trivial, hXS trivial, hlb6, vP6, vQ6, ?_, hL0m, hn, hWs trivial, hsw6⟩
    · rw [Tactic.rf_get_x18, r18, BitVec.ofNat_add_ofNat, Nat.add_assoc]
    · rw [Tactic.rf_get_x8, p5, r8, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
    · rw [Tactic.rf_get_x24, r24, dec1 hj]
    · rw [Tactic.rf_get_x23, r23, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
    · rw [take_succ_map (cbOf rows k) 0 hjl, ← List.append_assoc]; exact vC6
  · have hkh : k < (hsOf rows).length := by rw [← (hXS trivial).2.1]; exact hk
    have hjn : n ≤ j + 1 := by
      have h := hc
      rw [r24, dec1 hj] at h
      have h' := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h'
      simp only [BitVec.toNat_ofNat] at h'
      omega
    have eB := midOf_succ rows hkh
    have hv := vC6
    rw [List.append_assoc, ← take_succ_map (cbOf rows k) 0 hjl, List.take_of_length_le (by omega)] at hv
    refine h416 _ _ ⟨MT, B, hcx, hq, hl, L0 + j + 1, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x27, r27],
      by rw [Tactic.rf_get_x21, r21], by rw [Tactic.rf_get_x9, r9], by rw [Tactic.rf_get_x20, r20], hk, hnm,
      by rw [Tactic.rf_get_x18, r18, BitVec.ofNat_add_ofNat], by rw [l5]; omega, by rw [c5]; omega, hS6,
      hXS trivial, hlb6, ?_, ?_, ?_, ?_⟩
    · rw [eB]; exact vP6
    · rw [eB]; exact vQ6
    · rw [eB]; exact hv
    · rw [eB]; simp only [List.length_append, List.length_map]; omega

/-- **The inner loop with the values** (pc 544) by induction on the columns left, to label 208 (pc 416). -/
theorem in_loopF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needC needL needD needP : Nat} (hnA : 544 + needA ≤ need) (hnC : 544 + needC ≤ need)
    (hnL : 544 + needL ≤ need) (hnD : 544 + needD ≤ need) (hnP : 544 + needP ≤ need)
    (halloc : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hcol : ColAlT.colSpecT env p L.col.idx needC) (hcl : CloneFormsF.SpecF env p L.clone.idx needL)
    (hdr : Runtime.DropT.DropSpecT env p L.dropGlueVecForm.idx needD)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {bc : BytecodeRust} {rows : List (BitVec 64)}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {k n : Nat}
    (h416 : ∀ R M, P208F env top ret regs m bc rows k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 416, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, IIF env top ret regs m bc rows k n j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 544, ret, top⟩ :: rest, R, M⟩ := by
  intro j
  induction h : n - j generalizing j with
  | zero =>
    intro R M hI
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hj, -⟩ := hI
    omega
  | succ d ih =>
    intro R M hI
    have hj : j < n := by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hj, -⟩ := hI; exact hj
    exact inF hp hL hnA hnC hnL hnD hnP halloc hcol hcl hdr hpanic hstop hneed hW h16
      (fun R M h' => ih (j + 1) (by omega) R M h') h416 R M hI

end Rv64mc.Proof.Layout.BuildLayoutF
