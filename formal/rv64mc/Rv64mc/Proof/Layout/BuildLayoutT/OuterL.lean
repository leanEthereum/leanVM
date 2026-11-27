/-
  Rv64mc.Proof.Layout.BuildLayoutT.OuterL

  `build_layout`'s inner loop (label 272, pc 544), per count column of table `k`: `alloc(24)`, `col` into that block,
  its clone into `sp + 0xd8`, the block's drop, through the sealed contracts of `OuterW` with `Fr` since the
  iteration's start, then the six stores of a `BusBlock` into `count`'s next slot (`inner_st`): `in_ok`. The loop by
  induction on the columns left (`in_loop`), to label 208 (`P208`).

  ## Main results

  * `drpre_of`, `dec1`, `dec1_ne`, `in_ok`, `in_loop`
-/

import Rv64mc.Proof.Layout.BuildLayoutT.OuterSt

namespace Rv64mc.Proof.Layout.BuildLayoutT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FromElemVecFormT (VecFormT)
open Rv64mc.Proof.Layout.ExtendTrustedT (InFoot)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- The columns left, decremented. -/
theorem dec1 {n j : Nat} (hj : j < n) :
    BitVec.ofNat 64 (n - j) + 18446744073709551615#64 = BitVec.ofNat 64 (n - (j + 1)) := by
  have e : BitVec.ofNat 64 (n - j) = BitVec.ofNat 64 (n - (j + 1)) + 1#64 := by
    rw [BitVec.ofNat_add_ofNat]; congr 1; omega
  rw [e, BitVec.add_assoc]
  have : (1#64 : BitVec 64) + 18446744073709551615#64 = 0#64 := by decide
  rw [this, BitVec.add_zero]

/-- Columns left after the decrement. -/
theorem dec1_ne {n j : Nat} (hj : j < n) (h : ¬ BitVec.ofNat 64 (n - j) + 18446744073709551615#64 = 0#64) :
    j + 1 < n := by
  rw [dec1 hj] at h
  by_contra hc
  exact h (by rw [show n - (j + 1) = 0 by omega])

set_option hygiene false in
/-- `Fr` across a chain of stores into the frame above `sp + 0xa0`. -/
local macro "frs" : tactic => `(tactic| repeat (refine Fr.slot hlim (by decide) (by decide) ?_))

/-- `DgPre` after the three stores of labels 290 to 292. -/
theorem drpre_of {ret top : Word} {regs r : Reg → Word} {m Mj X : MachineState} {v1 v2 v3 : Word}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (r2 : r .x2 = top + 18446744073709551072#64) (hF : Fr env ret top regs m Mj X) (hV : VecFormT env X (hD top))
    (hfo : ∀ x, InFoot X (hD top) x → (env.next Mj).toNat ≤ x.toNat) :
    DgPre env top ret regs m Mj r (((X.setMem (top + 18446744073709551312#64) v1).setMem
      (top + 18446744073709551320#64) v2).setMem (top + 18446744073709551328#64) v3) := by
  unfold DgPre
  have qD : (hD top).toNat = top.toNat - 328 := top_sub rfl (by omega)
  have q1 : (top + 18446744073709551312#64).toNat = top.toNat - 304 := top_sub rfl (by omega)
  have q2 : (top + 18446744073709551320#64).toNat = top.toNat - 296 := top_sub rfl (by omega)
  have q3 : (top + 18446744073709551328#64).toNat = top.toNat - 288 := top_sub rfl (by omega)
  have hlt := FormReprT.vecT_lt hV.1
  have hlay := env.layout
  have hnx := hF.mem.1.2.1
  obtain ⟨hv', hsub⟩ := ExtendTrustedT.VecFormT.keep' (M := ((X.setMem (top + 18446744073709551312#64) v1).setMem
      (top + 18446744073709551320#64) v2).setMem (top + 18446744073709551328#64) v3) hV (by nxf; exact Nat.le_refl _)
    (fun b h1 h2 => by
      rw [get_ne (by omega), get_ne (by omega), get_ne (by omega)])
    fun x hx => by
      have := ExtendTrustedT.VecFormT.foot_lt hV hx
      rw [get_ne (by omega), get_ne (by omega), get_ne (by omega)]
  exact ⟨r2, by frs; exact hF, hv', fun x hx => hfo x (hsub x hx)⟩

set_option rv_sym.heap true in
/-- **One iteration of the inner loop** (pc 544): `alloc(24)`, `col` into it, its clone into `sp + 0xd8`, the drop,
    the six stores into `count`'s next slot; back to the head (pc 544) or to label 208 (pc 416). -/
theorem in_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needC needL needD needP : Nat} (hnA : 544 + needA ≤ need) (hnC : 544 + needC ≤ need)
    (hnL : 544 + needL ≤ need) (hnD : 544 + needD ≤ need) (hnP : 544 + needP ≤ need)
    (halloc : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hcol : ColAlT.colSpecT env p L.col.idx needC) (hcl : CloneFormsFreshT.SpecT env p L.clone.idx needL)
    (hdr : Runtime.DropT.DropSpecT env p L.dropGlueVecForm.idx needD)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {k n j : Nat}
    (hnext : ∀ R M, II env top ret regs m k n (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 544, ret, top⟩ :: rest, R, M⟩)
    (h416 : ∀ R M, P208 env top ret regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 416, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, II env top ret regs m k n j R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 544, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨MT, B, hcx, hq, hl, cols, L0, r2, r27, r21, r9, r20, r22, hk, hnm, hS, hL0, hroom, hj, r18, r8, r24,
    r23, hcols⟩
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
  have vC := hS.2.2.2.2.2.2.2.1
  obtain ⟨g1, g2, g3⟩ := vC.buf.resolve_left (by omega)
  unfold ExtendTrustedT.bufHi at g2
  have hcap63 : (vecCap M (hC top)).toNat * 48 < 2 ^ 63 := vC.1.2.1.2.2.2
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
  clear vC hBw
  rv_introT r2
  rv_symT hp stop [544, 416] with [hL, hnA, hnC, hnL, hnD, hnP] using [al_sealed (ret := ret) (regs := regs) (m := m)
    (Mj := M) halloc hlim, co_sealed (ret := ret) (regs := regs) (m := m) (Mj := M) hcol hlim hng,
    cl_sealed (ret := ret) (regs := regs) (m := m) (Mj := M) hcl hlim htl h16 hng,
    dg_sealed (ret := ret) (regs := regs) (m := m) (Mj := M) hdr hlim htl, hpanic]

  · exact wc.1
  · unfold AlPre; exact ⟨by rw [up1, Tactic.rf_get_x2], by rw [up1, Tactic.rf_get_x10], hFr trivial⟩
  · unfold AlPost at hret1_16
    obtain ⟨f1, f2, f3, f4⟩ := hret1_16
    unfold CoPre
    rw [up1, Tactic.rf_get_x2, up1, Tactic.rf_get_x10]
    exact ⟨rfl, f1, f2, f3, f4⟩
  · unfold CoPost at hret3_16
    rw [up1, Tactic.rf_get_x10] at hret3_16
    obtain ⟨f1, f2, f3, f4, f5⟩ := hret3_16
    unfold ClPre
    refine ⟨by rw [up1, Tactic.rf_get_x2], by rw [up1, Tactic.rf_get_x10], by rw [up1, Tactic.rf_get_x12], f1, ?_, ?_,
      ?_, ?_⟩ <;> rw [up1, Tactic.rf_get_x11] <;> assumption
  · exact w72.1
  · unfold ClPost at hret4_16
    obtain ⟨f1, f2, f3⟩ := hret4_16
    exact drpre_of hlim htl (by rw [up1, Tactic.rf_get_x2]) f1 f2 f3
  · exact w32.1
  · exact w40.1
  · exact w0.1
  · exact w8.1
  · exact w16.1
  · exact w24.1
  all_goals
    unfold DgPost at hret5_16
    obtain ⟨d1, d2, d3⟩ := hret5_16
    have hS5 := SFc.fr hlim (hS trivial) d1
    obtain ⟨hSf, k0, k8, k16⟩ := hS5
    have qD : (hD top).toNat = top.toNat - 328 := top_sub rfl (by omega)
    have hsp : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
    have kd : ∀ c : Word, 18446744073709551072 ≤ c.toNat → m5.getMem (top + c) = _ := fun c hc =>
      keep5_1 (top + c) (Tactic.le_of_toNat (by have := c.isLt; rw [hsp, BitVec.toNat_add]; omega))
    have e0 : m5.getMem (hD top) = m4.getMem (top + 18446744073709551288#64) := by
      rw [kd _ (by decide)]; rdf
    have e8 : m5.getMem (hD top + 8#64) = m4.getMem (top + 18446744073709551296#64) := by
      rw [show hD top + 8#64 = top + 18446744073709551296#64 by rw [BitVec.add_assoc]; rfl, kd _ (by decide)]; rdf
    have e16 : m5.getMem (hD top + 16#64) = m4.getMem (top + 18446744073709551304#64) := by
      rw [show hD top + 16#64 = top + 18446744073709551304#64 by rw [BitVec.add_assoc]; rfl, kd _ (by decide)]; rdf
    rw [← e0, ← e8, ← e16]
    have cC : vecCap m5 (hC top) = vecCap M (hC top) := by rw [vecCap_eq, vecCap_eq, k0]
    have pC : vecPtr m5 (hC top) = vecPtr M (hC top) := by rw [vecPtr_eq, vecPtr_eq, k8]
    have lC : vecLen m5 (hC top) = vecLen M (hC top) := by rw [vecLen_eq, vecLen_eq, k16]
    have hb2 : ∀ {o : Word} {c : Word}, o = top + c → 18446744073709551072 ≤ c.toNat → c.toNat < 18446744073709551216 →
        ((vecCap M o).toNat = 0 ∨ ExtendTrustedT.bufHi M o ≤ (env.next M).toNat) →
        ((vecCap m5 o).toNat = 0 ∨ ExtendTrustedT.bufHi m5 o ≤ (env.next M).toNat) := fun {o c} ho h1 h2 hb => by
      have e1 : vecCap m5 o = vecCap M o := by rw [vecCap_eq, vecCap_eq, ho]; exact d1.lo hlim h1 (by omega)
      have e2 : vecPtr m5 o = vecPtr M o := by
        rw [vecPtr_eq, vecPtr_eq, ho, BitVec.add_assoc]; exact d1.lo hlim (by simp; omega) (by simp; omega)
      unfold ExtendTrustedT.bufHi at *; rw [e1, e2]; exact hb
    have vP := (hS trivial).2.2.2.2.2.1
    have vQ := (hS trivial).2.2.2.2.2.2.1
    have bP := hb2 (c := 18446744073709551160#64) rfl (by decide) (by decide)
      (by rcases vP.buf with h | ⟨-, h, -⟩ <;> [exact .inl h; exact .inr h])
    have bQ := hb2 (c := 18446744073709551184#64) rfl (by decide) (by decide)
      (by rcases vQ.buf with h | ⟨-, h, -⟩ <;> [exact .inl h; exact .inr h])
    obtain ⟨hS6, c0, c8, rd5, eS⟩ := inner_st (nC := L0 + j) (Nf := (env.next M).toNat)
      (S := R .x8) (v1 := MachineState.getMem m3 (top + 18446744073709551400#64))
      (v2 := MachineState.getMem m4 (R .x22 + 72#64)) (v3 := MachineState.getMem m3 (top + 18446744073709551488#64))
      hlim htl hSf hnm (by rw [cC]; omega) (by rw [pC, r8]) d2 d3 bP bQ
      (by unfold ExtendTrustedT.bufHi; rw [cC, pC]; omega)
    have qC : (hC top).toNat = top.toNat - 408 := top_sub rfl (by omega)
    have hsl : (env.stackLimit).toNat ≤ top.toNat - 544 := by omega
    have hlay := env.layout
    have hx8' := hx8 trivial
    have l5 : (vecLen (((((((m5.setMem (R .x8 + 32#64) (MachineState.getMem m3 (top + 18446744073709551400#64))).setMem
        (R .x8 + 40#64) (MachineState.getMem m4 (R .x22 + 72#64))).setMem (R .x8) (m5.getMem (hD top))).setMem
        (R .x8 + 8#64) (m5.getMem (hD top + 8#64))).setMem (R .x8 + 16#64) (m5.getMem (hD top + 16#64))).setMem
        (R .x8 + 24#64) (MachineState.getMem m3 (top + 18446744073709551488#64)))) (hC top)).toNat = L0 := by
      rw [vecLen_eq, rd5 _ (.inr (by rw [toNat_add_ofNat (by omega), qC]; omega)), ← vecLen_eq, lC, hL0]
    have c5 : vecCap (((((((m5.setMem (R .x8 + 32#64) (MachineState.getMem m3 (top + 18446744073709551400#64))).setMem
        (R .x8 + 40#64) (MachineState.getMem m4 (R .x22 + 72#64))).setMem (R .x8) (m5.getMem (hD top))).setMem
        (R .x8 + 8#64) (m5.getMem (hD top + 8#64))).setMem (R .x8 + 16#64) (m5.getMem (hD top + 16#64))).setMem
        (R .x8 + 24#64) (MachineState.getMem m3 (top + 18446744073709551488#64)))) (hC top) = vecCap M (hC top) := by
      rw [vecCap_eq, c0, ← vecCap_eq, cC]
    have p5 : vecPtr (((((((m5.setMem (R .x8 + 32#64) (MachineState.getMem m3 (top + 18446744073709551400#64))).setMem
        (R .x8 + 40#64) (MachineState.getMem m4 (R .x22 + 72#64))).setMem (R .x8) (m5.getMem (hD top))).setMem
        (R .x8 + 8#64) (m5.getMem (hD top + 8#64))).setMem (R .x8 + 16#64) (m5.getMem (hD top + 16#64))).setMem
        (R .x8 + 24#64) (MachineState.getMem m3 (top + 18446744073709551488#64)))) (hC top) = vecPtr M (hC top) := by
      rw [vecPtr_eq, c8, ← vecPtr_eq, pC]
    have hn60 : n < 2 ^ 60 := by omega
  · have hj1 : j + 1 < n := by
      have h := ‹¬R .x24 + 18446744073709551615#64 = 0#64›
      rw [r24] at h
      exact dec1_ne hj h
    refine hnext _ _ ⟨MT, B, hcx, hq, hl, cols, L0, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x27, r27],
      by rw [Tactic.rf_get_x21, r21], by rw [Tactic.rf_get_x9, r9], by rw [Tactic.rf_get_x20, r20],
      by rw [Tactic.rf_get_x22, r22], hk, hnm, by rw [← Nat.add_assoc]; exact hS6, l5, by rw [c5]; exact hroom,
      hj1, ?_, ?_, ?_, ?_, hcols trivial⟩
    · rw [Tactic.rf_get_x18, r18, BitVec.ofNat_add_ofNat, Nat.add_assoc]
    · rw [Tactic.rf_get_x8, p5, r8, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
    · rw [Tactic.rf_get_x24, r24, dec1 hj]
    · rw [Tactic.rf_get_x23, r23, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
  · refine h416 _ _ ⟨MT, B, hcx, hq, hl, L0 + j + 1, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x27, r27],
      by rw [Tactic.rf_get_x21, r21], by rw [Tactic.rf_get_x9, r9], by rw [Tactic.rf_get_x20, r20], hk, hnm,
      by rw [Tactic.rf_get_x18, r18, BitVec.ofNat_add_ofNat], by rw [l5]; omega, by rw [c5]; omega, hS6⟩

/-- **The inner loop** (pc 544) by `Total.loop` on the columns left, to label 208 (pc 416). -/
theorem in_loop {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needC needL needD needP : Nat} (hnA : 544 + needA ≤ need) (hnC : 544 + needC ≤ need)
    (hnL : 544 + needL ≤ need) (hnD : 544 + needD ≤ need) (hnP : 544 + needP ≤ need)
    (halloc : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hcol : ColAlT.colSpecT env p L.col.idx needC) (hcl : CloneFormsFreshT.SpecT env p L.clone.idx needL)
    (hdr : Runtime.DropT.DropSpecT env p L.dropGlueVecForm.idx needD)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {k n : Nat}
    (h416 : ∀ R M, P208 env top ret regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 416, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, II env top ret regs m k n j R M →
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
    exact in_ok hp hL hnA hnC hnL hnD hnP halloc hcol hcl hdr hpanic hstop hneed hW h16
      (fun R M h' => ih (j + 1) (by omega) R M h') h416 R M hI

end Rv64mc.Proof.Layout.BuildLayoutT
