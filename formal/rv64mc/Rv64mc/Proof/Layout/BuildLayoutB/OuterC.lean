/-
  Rv64mc.Proof.Layout.BuildLayoutB.OuterC

  `build_layout`'s outer loop with no abort from `pull`'s `extend_trusted`'s return (label 257), beside
  `BuildLayoutT.OuterC`: `count_columns` of the table's opcode `k` (`TableB`'s contract: `countN[k]` columns, `NEXT`
  kept) and `reserve(count, countN[k])` (`ReserveB`'s: its `Fits` from the heap's state `XS` and the room for
  `outerB 6`, `count`'s capacity after it at most `capB (k + 1)` by `capB_step`), sealed at these calls
  (`cc_sealedB`, `rs_sealedB`), to the inner loop's head (`IIB`) or, with no count columns, label 208 (`P208B`).

  ## Main definitions

  * `CPreB`, `CcPostB`, `RsPostB`

  ## Main results

  * `xs_keepPQ`, `rs_keep`, `cc_sealedB`, `rs_sealedB`, `pc_okB`
-/

import Rv64mc.Proof.Layout.BuildLayoutT.OuterC
import Rv64mc.Proof.Layout.BuildLayoutInvB
import Rv64mc.Proof.Layout.TableB

namespace Rv64mc.Proof.Layout.BuildLayoutB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Layout.StateDerivedT (top_sub)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)
open Rv64mc.Proof.Layout.BuildLayoutT Rv64mc.Proof.Layout.BuildLayoutInvB Rv64mc.Proof.Layout.BuildLayoutBudB

variable {env : Env}

/-- **`XS` with `push`'s and `pull`'s headers kept** (the frame below `count`'s header), `NEXT` and `count`'s
    capacity and length bounded anew. -/
theorem xs_keepPQ {top : Word} {N N' cP cQ cC cC' lP lQ lC lC' : Nat} {M X : MachineState}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (h : XS env top N cP cQ cC lP lQ lC M)
    (rd : ∀ a : Word, top.toNat - 544 ≤ a.toNat → a.toNat < top.toNat - 408 → X.getMem a = M.getMem a)
    (hn : (env.next X).toNat ≤ N') (hc : (vecCap X (hC top)).toNat ≤ cC')
    (hl : (vecLen X (hC top)).toNat ≤ lC') : XS env top N' cP cQ cC' lP lQ lC' X := by
  have hlay := env.layout
  have qP : (hP top).toNat = top.toNat - 456 := top_sub rfl (by omega)
  have qQ : (hQ top).toNat = top.toNat - 432 := top_sub rfl (by omega)
  have qP' : (hP top + 16#64).toNat = top.toNat - 440 := by rw [toNat_add_ofNat (by omega), qP]; omega
  have qQ' : (hQ top + 16#64).toNat = top.toNat - 416 := by rw [toNat_add_ofNat (by omega), qQ]; omega
  obtain ⟨-, g2, g3, -, g5, g6, -⟩ := h
  refine ⟨hn, ?_, ?_, hc, ?_, ?_, hl⟩
  · rw [vecCap_eq, rd _ (by omega) (by omega), ← vecCap_eq]; exact g2
  · rw [vecCap_eq, rd _ (by omega) (by omega), ← vecCap_eq]; exact g3
  · rw [vecLen_eq, rd _ (by omega) (by omega), ← vecLen_eq]; exact g5
  · rw [vecLen_eq, rd _ (by omega) (by omega), ← vecLen_eq]; exact g6

/-- **`reserve` on `count` keeps the frame below `count`'s header.** -/
theorem rs_keep {M X MT : MachineState} {top ret : Word} {regs r : Reg → Word} {m : MachineState}
    {B hc hp hl : Word} (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hS : SF env top ret regs m MT B hc hp hl M) (hnm : (env.next m).toNat ≤ (env.next MT).toNat)
    (r10 : r .x10 = hC top) (hF : env.Frame (top + 18446744073709551072#64) (GrowOut r M) M X)
    (hcd : X.code = M.code) (hst : env.Static X) :
    ∀ a : Word, top.toNat - 544 ≤ a.toNat → a.toNat < top.toNat - 408 → X.getMem a = M.getMem a := by
  have hlay := env.layout
  have qC : (hC top).toNat = top.toNat - 408 := top_sub rfl (by omega)
  have q8 : (hC top + 8#64).toNat = top.toNat - 400 := by rw [toNat_add_ofNat (by omega), qC]; omega
  have hO : ∀ a, GrowOut r M a → (hC top).toNat ≤ a.toNat ∧ a.toNat < (hC top).toNat + 24 := fun a ho => by
    unfold GrowOut at ho; rw [r10, rvCapAt_eq, rvPtrAt_eq] at ho
    rcases ho with rfl | rfl <;> omega
  obtain ⟨-, rd⟩ := sfb_call hlim htop ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1⟩ hnm hF hcd hst
    fun a ho => by have := hO a ho; exact .inl ⟨by omega, by omega⟩
  exact fun a h1 h2 => rd a h1 fun ho => by have := hO a ho; omega

/-- At `count_columns`' and `reserve`'s calls with no abort, sealed: `CPre`'s facts, the opcode `k` for
    `count_columns`, for `reserve` `count`'s header and `a1 = countN[k]`, the heap after `pull`'s `extend_trusted`. -/
@[irreducible] def CPreB (env : Env) (top ret : Word) (regs : Reg → Word) (m MT : MachineState) (B hc hp hl : Word)
    (N1 k : Nat) (res : Bool) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551072#64 ∧ (res = false → r .x10 = BitVec.ofNat 64 k) ∧
    (res = true → r .x10 = hC top ∧ (r .x11).toNat = countN.getD k 0) ∧ SF env top ret regs m MT B hc hp hl M ∧
    (env.next m).toNat ≤ (env.next MT).toNat ∧
    XS env top (N1 + pB k) (capB (k + 1)) (capB (k + 1)) (capB k) (pre pushL (k + 1)) (pre pullL (k + 1))
      (pre countN k) M

/-- After `count_columns` with no abort, sealed: `CcPost`'s facts, `countN[k]` columns, the heap kept. -/
@[irreducible] def CcPostB (env : Env) (top ret : Word) (regs : Reg → Word) (m MT : MachineState)
    (B hc hp hl : Word) (N1 k : Nat) (_r : Reg → Word) (_M : MachineState) (r' : Reg → Word) (X : MachineState) :
    Prop :=
  SF env top ret regs m MT B hc hp hl X ∧ CountColumnsWinT.SliceIn _r _M r' X ∧ (r' .x11).toNat = countN.getD k 0 ∧
    XS env top (N1 + pB k) (capB (k + 1)) (capB (k + 1)) (capB k) (pre pushL (k + 1)) (pre pullL (k + 1))
      (pre countN k) X

/-- After `reserve(count, n)` with no abort, sealed: `RsPost`'s facts, the heap at `pC k`, `count`'s capacity at
    most `capB (k + 1)`. -/
@[irreducible] def RsPostB (env : Env) (top ret : Word) (regs : Reg → Word) (m MT : MachineState)
    (B hc hp hl : Word) (N1 k : Nat) (r : Reg → Word) (M : MachineState) (_r' : Reg → Word) (X : MachineState) :
    Prop :=
  SF env top ret regs m MT B hc hp hl X ∧ vecLen X (hC top) = vecLen M (hC top) ∧
    (vecLen M (hC top)).toNat + (r .x11).toNat ≤ (vecCap X (hC top)).toNat ∧
    XS env top (N1 + pC k) (capB (k + 1)) (capB (k + 1)) (capB (k + 1)) (pre pushL (k + 1)) (pre pullL (k + 1))
      (pre countN k) X

/-- `countN[k]` is at most `45`. -/
theorem countN_le {k : Nat} (hk : k < 6) : countN.getD k 0 ≤ 45 := by
  have h := (pre_le k hk).2.2
  rw [pre_succ] at h
  omega

/-- **`count_columns`' no-abort contract at `build_layout`'s call.** -/
theorem cc_sealedB {p : Lprog (Op Reg) Reg} {j needC : Nat} {ret top : Word} {regs : Reg → Word}
    {m MT : MachineState} {B hc hp hl : Word} {N1 k : Nat}
    (hcc : HoldsT env p j needC TableB.OpPre
      (fun r m r' m' => (Spec.Layout.Table.CountColumnsPost env r m r' m' ∧ CountColumnsWinT.SliceIn r m r' m') ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hk : k < 6) :
    HoldsT env p j needC (CPreB env top ret regs m MT B hc hp hl N1 k false)
      (CcPostB env top ret regs m MT B hc hp hl N1 k) := by
  refine Isa.TContract.mono hcc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP'⟩, hc'⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold CPreB at hcp
    have r10 := hcp.2.1 rfl
    unfold TableB.OpPre
    rw [r10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hk
  have hcp := hpre.1.2.2.2.2.1
  unfold CPreB at hcp
  obtain ⟨r2, r10, -, hS, hnm, hX⟩ := hcp
  have r10 := r10 rfl
  refine ⟨⟨ha, hf, hst, ?_⟩, hc'⟩
  unfold CcPostB
  rw [← hpre.1.1.2, r2] at hf
  have hlay := env.layout
  obtain ⟨hS', rd⟩ := sf_call hlim htop hS hnm hf hc' hst fun _ h => h.elim
  have hl11 := (hP'.1.1 _ hst).1
  rw [List.length_map, r10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), cc_len] at hl11
  have qC : (hC top).toNat = top.toNat - 408 := top_sub rfl (by omega)
  have q16 : (hC top + 16#64).toNat = top.toNat - 392 := by rw [toNat_add_ofNat (by omega), qC]; omega
  have hcX := hX.2.2.2.1
  have hlX := hX.2.2.2.2.2.2
  refine ⟨hS', hP'.1.2, ?_, xs_keepPQ hlim hX (fun a h1 _ => rd a h1 id) (hP'.2.trans (by have := hX.1; omega))
    (by rw [vecCap_eq, rd _ (by omega) id]; rw [vecCap_eq] at hcX; exact hcX)
    (by rw [vecLen_eq, rd _ (by omega) id]; rw [vecLen_eq] at hlX; exact hlX)⟩
  rw [hl11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := countN_le hk; omega)]

/-- **`Vec<BusBlock>::reserve`'s no-abort contract at `build_layout`'s call** on `count`. -/
theorem rs_sealedB {p : Lprog (Op Reg) Reg} {j needR : Nat} {ret top : Word} {regs : Reg → Word}
    {m MT : MachineState} {B hc hp hl : Word} {N1 k : Nat}
    (hres : Runtime.ReserveB.ReserveSpecBW env 8 48 p j needR)
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hk : k < 6)
    (hroom : N1 + outerB 6 ≤ env.heapEnd.toNat) :
    HoldsT env p j needR (CPreB env top ret regs m MT B hc hp hl N1 k true)
      (RsPostB env top ret regs m MT B hc hp hl N1 k) GrowOut := by
  have qC : (hC top).toNat = top.toNat - 408 := top_sub rfl (by omega)
  have hsp : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  have hln : ∀ {M : MachineState} {n : Nat}, (vecLen M (hC top)).toNat ≤ pre countN k → n = countN.getD k 0 →
      (vecLen M (hC top)).toNat + n ≤ 56 := fun h1 h2 => by
    have := (pre_le k hk).2.2
    rw [pre_succ] at this
    omega
  refine Isa.TContract.mono hres (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP'⟩, hc'⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold CPreB at hcp
    obtain ⟨r2, -, r10, hS, -, hX⟩ := hcp
    obtain ⟨r10, r11⟩ := r10 rfl
    have vC := hS.2.2.2.2.2.2.2.1
    have hbud : Runtime.ReserveB.reserveBudget 48 r M' ≤ rsvK k := by
      apply rs_le
      · rw [r10]; exact hX.2.2.2.1
      · rw [r10]; exact hln hX.2.2.2.2.2.2 r11
    have hfit : Fits env (Runtime.ReserveB.reserveBudget 48) r M' :=
      fitsX hX.1 ((Nat.add_le_add_left hbud _).trans ((pC_le k).trans (outerB_mono (by omega)))) hroom
    have hT : ReservePre env 8 48 r M' ∧ VecT env M' (r .x10) 48 := by
      obtain ⟨hw, ⟨-, hal, hb, hcap⟩, hl⟩ := vC.1
      unfold ReservePre GrowPre Env.Owned
      rw [r10, r2, hsp, qC]
      refine ⟨⟨⟨.inr (by omega), by simp only [Layouts.Vec.byteSize]; omega⟩,
        ⟨⟨.inr (by omega), by simp only [Layouts.RawVecInner.byteSize]; omega⟩, by decide, by decide,
        by decide, ?_, hcap⟩, hl⟩, vC.1⟩
      rcases hb with h | ⟨-, h2, -⟩
      · exact .inl h
      · exact .inr h2
    have hlay := env.layout
    refine ⟨hT.1, hT.2, ?_, hfit⟩
    unfold Fits Runtime.ReserveB.reserveBudget at hfit
    omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold CPreB at hcp
    obtain ⟨r2, -, r10, hS, hnm, hX⟩ := hcp
    obtain ⟨r10, r11⟩ := r10 rfl
    refine ⟨⟨ha, hf, hst, ?_⟩, hc'⟩
    unfold RsPostB
    rw [← hpre.1.1.2, r2] at hf
    obtain ⟨⟨hR, hV2, hcb⟩, hnx⟩ := hP'
    rw [r10] at hV2 hcb
    obtain ⟨hS2, hl2, hc2⟩ := rs_post hlim htop hS hnm r10 hf hc' hst hR hV2
    have hbud : Runtime.ReserveB.reserveBudget 48 r M' ≤ rsvK k := by
      apply rs_le
      · rw [r10]; exact hX.2.2.2.1
      · rw [r10]; exact hln hX.2.2.2.2.2.2 r11
    refine ⟨hS2, hl2, hc2, xs_keepPQ hlim hX (rs_keep hlim htop hS hnm r10 hf hc' hst) (nextX hnx hbud hX.1)
      (capB_step hcb hX.2.2.2.1 (hln hX.2.2.2.2.2.2 r11)) (by rw [hl2]; exact hX.2.2.2.2.2.2)⟩

set_option rv_sym.heap true in
/-- **From `pull`'s `extend_trusted`'s return with no abort** (pc 514): `count_columns`, `reserve(count, n)`, then
    the inner loop's head (pc 544) or, with no count columns, label 208 (pc 416). -/
theorem pc_okB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needR : Nat} (hnC : 544 + needC ≤ need) (hnR : 544 + needR ≤ need)
    (hcc : HoldsT env p L.countColumns.idx needC TableB.OpPre
      (fun r m r' m' => (Spec.Layout.Table.CountColumnsPost env r m r' m' ∧ CountColumnsWinT.SliceIn r m r' m') ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hres : Runtime.ReserveB.ReserveSpecBW env 8 48 p L.vecBusBlock_Reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {N1 k : Nat} (hroom : N1 + outerB 6 ≤ env.heapEnd.toNat)
    (h544 : ∀ n R M, IIB env top ret regs m N1 k n 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 544, ret, top⟩ :: rest, R, M⟩)
    (h416 : ∀ R M, P208B env top ret regs m N1 k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 416, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, TBB env top ret regs m N1 k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 514, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨MT, B, hcx, hq, hl, r2, r27, r21, r9, r20, r22, hk, hSF, hnm, hTM, hX⟩
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hM := hSF.1
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hk6 : k < 6 := by have := hSF.2.2.2.1.2.1; omega
  have hTw := hSF.2.2.2.2.1.2.1
  have hTa := hSF.2.2.2.2.1.2.2.1
  have hBlt : B.toNat + 480 < 2 ^ 64 := hTw.lt
  have w72 : inWindow (R .x22 + 72#64) 8 = true ∧ (R .x22 + 72#64).toNat % 8 = 0 := by
    rw [r22]
    exact hTw.dword_add (k := 72) hWM hTa (toNat_add_ofNat (by omega)) (by omega) (by omega)
  have hop : M.getMem (R .x22 + 72#64) = BitVec.ofNat 64 k := by
    obtain ⟨hT, -, -, hBn, -, hK⟩ := hSF.2.2.2.2.1
    have e : B + BitVec.ofNat 64 (80 * k) + 72#64 = B + BitVec.ofNat 64 (80 * k + 72) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    rw [r22, e, hK _ (by rw [toNat_add_ofNat (by omega)]; omega)]
    exact (hT k hk6).2.2
  have hpre : SF env top ret regs m MT B hcx hq hl M ∧ (env.next m).toNat ≤ (env.next MT).toNat ∧
      XS env top (N1 + pB k) (capB (k + 1)) (capB (k + 1)) (capB k) (pre pushL (k + 1)) (pre pullL (k + 1))
        (pre countN k) M := ⟨hSF, hnm, hX⟩
  replace hpre := fun _ : True => hpre
  replace hTM := fun _ : True => hTM
  rv_introT r2
  rv_symT hp stop [544, 416] with [hL, hnC, hnR] using [cc_sealedB (ret := ret) (regs := regs) (m := m) (MT := MT)
    (B := B) (hc := hcx) (hp := hq) (hl := hl) (N1 := N1) hcc hlim htl hk6, rs_sealedB (ret := ret) (regs := regs)
    (m := m) (MT := MT) (B := B) (hc := hcx) (hp := hq) (hl := hl) hres hlim htl hk6 hroom]
  · exact w72.1
  · have h := hpre trivial
    unfold CPreB
    exact ⟨by rw [up1, Tactic.rf_get_x2], fun _ => by rw [up1, Tactic.rf_get_x10]; exact hop,
      fun h => absurd h (by decide), h.1, h.2.1, h.2.2⟩
  · unfold CcPostB at hret1_16
    unfold CPreB
    exact ⟨by rw [up1, Tactic.rf_get_x2], fun h => absurd h (by decide),
      fun _ => ⟨by rw [up1, Tactic.rf_get_x10], by rw [up1, Tactic.rf_get_x11]; exact hret1_16.2.2.1⟩, hret1_16.1,
      hnm, hret1_16.2.2.2⟩
  all_goals
    have hn11 := hret1_16
    unfold CcPostB at hn11
    replace hn11 := hn11.2.2.1
    have hsl := hret1_16
    unfold CcPostB at hsl
    replace hsl := hsl.2.1
    unfold RsPostB at hret2_16
    obtain ⟨hS2, hl2, hc2, hX2⟩ := hret2_16
    rw [up1, Tactic.rf_get_x11] at hc2
    have el : MachineState.getMem m2 (top + 18446744073709551224#64) = vecLen m2 (hC top) := by
      rw [vecLen_eq, BitVec.add_assoc]; rfl
    have ep : MachineState.getMem m2 (top + 18446744073709551216#64) = vecPtr m2 (hC top) := by
      rw [vecPtr_eq, BitVec.add_assoc]; rfl
    have hlC := hX2.2.2.2.2.2.2
    have hpk : pre countN k ≤ pre countN (k + 1) := by rw [pre_succ]; exact Nat.le_add_right _ _
    have hpC : pC k ≤ outerB (k + 1) := by rw [← pC_add k]; exact Nat.le_add_right _ _
  · refine h416 _ _ ⟨MT, B, hcx, hq, hl, (vecLen m2 (hC top)).toNat, by rw [Tactic.rf_get_x2],
      by rw [Tactic.rf_get_x27, r27], by rw [Tactic.rf_get_x21, r21], by rw [Tactic.rf_get_x9, r9],
      by rw [Tactic.rf_get_x20, r20], hk, hnm, by rw [Tactic.rf_get_x18, el]; simp, Nat.le_refl _,
      hS2.2.2.2.2.2.2.2.1.1.2.2, hS2, hTM trivial, hlC.trans hpk,
      hX2.mono (Nat.add_le_add_left hpC _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        (Nat.le_refl _) hpk⟩
  · have hn0 : (r1 .x11).toNat ≠ 0 := fun h => ‹¬r1 .x11 = 0#64› (BitVec.eq_of_toNat_eq h)
    refine h544 (r1 .x11).toNat _ _ ⟨MT, B, hcx, hq, hl, r1 .x10, (vecLen m2 (hC top)).toNat, by rw [Tactic.rf_get_x2],
      by rw [Tactic.rf_get_x27, r27], by rw [Tactic.rf_get_x21, r21], by rw [Tactic.rf_get_x9, r9],
      by rw [Tactic.rf_get_x20, r20], by rw [Tactic.rf_get_x22, r22], hk, hnm, hS2, rfl, by rw [hl2]; exact hc2,
      by omega, by rw [Tactic.rf_get_x18, el]; simp, ?_, by rw [Tactic.rf_get_x24]; simp,
      by rw [Tactic.rf_get_x23]; simp, fun i hi => hsl i hi, hTM trivial, hn11,
      hX2.mono (Nat.le_of_eq (by rw [Nat.zero_mul, Nat.add_zero])) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)⟩
    rw [Tactic.rf_get_x8, ep, el, shl48, Nat.add_zero]

end Rv64mc.Proof.Layout.BuildLayoutB

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutB.pc_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BuildLayoutB.pc_okB
