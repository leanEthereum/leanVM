/-
  Rv64mc.Proof.Layout.BuildLayoutT.Loop

  `build_layout` (function 45)'s placements loop (labels 411 to 427): `next` over the shunt at `sp + 0xd8`, each
  placement stored into the placements' buffer (grown by `do_reserve_and_handle` when full, `dr_sealed`), until
  `None`; then the residual's error (label 432) or the `Layout`'s stores (label 457). `Total.loop` on the kappas'
  bytes left, which each `Some` lowers by a word.

  ## Main definitions

  * `DrPre`, `DrPost`, `DrOut`

  ## Main results

  * `dr_sealed`, `pl_loop`
-/

import Rv64mc.Proof.Layout.BuildLayoutT.LoopStore
import Rv64mc.Proof.Runtime.DoReserveT

namespace Rv64mc.Proof.Layout.BuildLayoutT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.PlacementNextT (IterT)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- `do_reserve_and_handle`'s arguments at label 425, sealed: the placements' header `sp + 0x170` a vector of
    24-byte elements, its length and one more, alignment `8`. -/
@[irreducible] def DrPre (env : Env) (top : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551072#64 ∧ r .x10 = hPl top ∧ r .x11 = vecLen M (hPl top) ∧ r .x12 = 1#64 ∧
    r .x13 = 8#64 ∧ r .x14 = 24#64 ∧ VecT env M (hPl top) 24

/-- After `do_reserve_and_handle`, sealed: room for one more, the new buffer fresh, the header `RawVecT`. -/
@[irreducible] def DrPost (env : Env) (top : Word) (_r : Reg → Word) (M : MachineState) (_r' : Reg → Word)
    (M' : MachineState) : Prop :=
  (vecLen M (hPl top)).toNat + 1 ≤ (vecCap M' (hPl top)).toNat ∧
    env.Fresh M M' (vecPtr M' (hPl top)) ((vecCap M' (hPl top)).toNat * 24) ∧ RawVecT env M' (hPl top) 24

/-- What `do_reserve_and_handle` writes here: the header's capacity and pointer. -/
def DrOut (top : Word) (_r : Reg → Word) (_M : MachineState) (b : Word) : Prop := b = hPl top ∨ b = hPl top + 8#64

/-- **`do_reserve_and_handle`'s contract at label 425**, from `DrPre` to `DrPost`, writing at most `DrOut`. -/
theorem dr_sealed {p : Lprog (Op Reg) Reg} {j needD : Nat} {top : Word}
    (hdr : Runtime.DoReserveT.DoReserveSpecT env p j needD) (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) :
    HoldsT env p j needD (DrPre env top) (DrPost env top) (DrOut top) (Stop := AbortStop) := by
  have hH : (hPl top).toNat = top.toNat - 176 := top_sub rfl (by omega)
  have hS : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  refine Isa.TContract.mono hdr (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold DrPre at hcp
    obtain ⟨r2, r10, -, -, r13, r14, hV⟩ := hcp
    have hR := hV.2.1
    have ⟨_, _, hb, hcap⟩ := hR
    have h16 : Layouts.RawVecInner.byteSize = 16 := rfl
    unfold Runtime.GrowAmortizedT.GrowPreT GrowPre
    rw [r2, r10, r13, r14]
    refine ⟨⟨⟨.inr (by omega), by omega⟩, by decide, by decide, by decide, ?_, hcap⟩, hR⟩
    exact hb.imp id fun h => h.2.1
  · have hcp := hpre.1.2.2.2.2.1
    unfold DrPre at hcp
    obtain ⟨-, r10, r11, r12, -, r14, -⟩ := hcp
    obtain ⟨⟨g1, g2, -⟩, hR⟩ := hP
    simp only [r10, r11, r12, r14] at g1 g2 hR
    refine ⟨⟨ha, ⟨hf.1, hf.2.1, fun a hna => hf.2.2 a fun hw => hna ?_⟩, hst, ?_⟩, hc⟩
    · rcases hw with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · refine .inr (.inr (.inr ?_))
        unfold GrowOut at h
        rw [r10, Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq] at h
        exact h
    · unfold DrPost
      simp only [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq] at g1 g2
      exact ⟨by simpa [vecCap_eq] using g1, by simpa [vecCap_eq, vecPtr_eq] using g2, by simpa using hR⟩

/-- **Past `next`** (label 415) in the loop over `n` bytes of kappas: as `PR`, but for the iterator, which, unless
    `next` gave the end, is advanced by a word. -/
def PN (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (n : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ M0 MT B hc hp hl, R .x2 = top + 18446744073709551072#64 ∧ R .x19 = hp ∧ R .x24 = hl ∧ R .x9 = 2#64 ∧
    SF env top ret regs m MT B hc hp hl M0 ∧ Fr env ret top regs m M0 M ∧ VecT env M (hPl top) 24 ∧
    ((vecCap M (hPl top)).toNat = 0 ∨ (env.next M0).toNat ≤ (vecPtr M (hPl top)).toNat) ∧
    R .x22 = vecPtr M (hPl top) ∧ R .x21 = vecLen M (hPl top) ∧ R .x8 = BitVec.ofNat 64 (24 * (R .x21).toNat) ∧
    M.getMem (top + 18446744073709551320#64) = top + 18446744073709551384#64 ∧
    (M.getMem (top + 18446744073709551488#64) ≠ 2#64 →
      IterT env M (top + 18446744073709551072#64) (top + 18446744073709551488#64) (top + 18446744073709551288#64) ∧
      (M.getMem (top + 18446744073709551296#64)).toNat - (M.getMem (top + 18446744073709551288#64)).toNat = n - 8 ∧
      n - 8 < n)

set_option rv_sym.heap true in
/-- **`next`** (pc 822 to 830): from the loop's head to past the call. -/
theorem nx_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN : Nat} (hnN : 544 + needN ≤ need) (hnx : PlacementNextT.SpecT env p L.next.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (n : Nat)
    (h830 : ∀ R M, PN env top ret regs m n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 830, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PR env top ret regs m n R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 822, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨⟨M0, MT, B, hc, hp', hl, r2, r19, r24, r9, hSF, hFr, hV, hVf, r22, r21, r8, hIt, hn⟩, hw⟩
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hM := hFr.mem
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hnxS := nx_sealed (top := top) hnx hlim htl h16
  replace hSF := fun _ : True => hSF
  replace hFr := fun _ : True => hFr
  replace hV := fun _ : True => hV
  replace hVf := fun _ : True => hVf
  replace hIt := fun _ : True => hIt
  replace hw := fun _ : True => hw
  replace hn := fun _ : True => hn
  rv_introT r2
  rv_symT hp stop [830] with [hL, hnN] using [hnxS]
  · unfold NxPre
    exact ⟨by rw [up1, Tactic.rf_get_x2], by rw [up1, Tactic.rf_get_x10], by rw [up1, Tactic.rf_get_x11], hw trivial,
      hIt trivial⟩
  have q488 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := top_sub rfl (by omega)
  have q288 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := top_sub rfl (by omega)
  have q304 : (top + 18446744073709551304#64).toNat = top.toNat - 312 := top_sub rfl (by omega)
  have q384 : (top + 18446744073709551384#64).toNat = top.toNat - 232 := top_sub rfl (by omega)
  have hno : ∀ a : Word, NxOut top (fun _ => 0#64) M a → (top.toNat - 128 ≤ a.toNat ∧ a.toNat < top.toNat - 104) ∨
      (top.toNat - 328 ≤ a.toNat ∧ a.toNat < top.toNat - 320) ∨
      (top.toNat - 312 ≤ a.toNat ∧ a.toNat < top.toNat - 304) ∨
      (top.toNat - 232 ≤ a.toNat ∧ a.toNat < top.toNat - 224) := fun a => by
    unfold NxOut InRange; rw [q488, q288, q304, q384]; omega
  obtain ⟨F1, rd1⟩ := Fr.call hlim (hFr trivial) hret1_14 (fun a ha => by have := hno a ha; omega)
    (fun a ha ho => keep1_1 a ha ho) hret1_17 hret1_15
  have rd1' : ∀ a : Word, top.toNat - 544 ≤ a.toNat → a.toNat % 8 = 0 → a.toNat < top.toNat - 128 →
      a.toNat ≠ top.toNat - 328 → a.toNat ≠ top.toNat - 312 → a.toNat ≠ top.toNat - 232 →
      MachineState.getMem m1 a = M.getMem a := fun a h1 h2 h3 h4 h5 h6 =>
    rd1 a h1 fun ho => by have := hno a ho; omega
  have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := hret1_14.1
  have hH : (hPl top).toNat = top.toNat - 176 := top_sub rfl (by omega)
  have hH8 : (hPl top + 8#64).toNat = top.toNat - 168 := by rw [toNat_add_ofNat (by omega), hH]; omega
  have hH16 : (hPl top + 16#64).toNat = top.toNat - 160 := by rw [toNat_add_ofNat (by omega), hH]; omega
  have k0 := rd1' (hPl top) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have k8 := rd1' (hPl top + 8#64) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have k16 := rd1' (hPl top + 16#64) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have ec : vecCap m1 (hPl top) = vecCap M (hPl top) := by rw [vecCap_eq, vecCap_eq, k0]
  have ep : vecPtr m1 (hPl top) = vecPtr M (hPl top) := by rw [vecPtr_eq, vecPtr_eq, k8]
  have el : vecLen m1 (hPl top) = vecLen M (hPl top) := by rw [vecLen_eq, vecLen_eq, k16]
  have hV1 : VecT env m1 (hPl top) 24 := CloneFormsT.vecT_copy (hV trivial) (hV trivial).1 (by omega) hn1 k0 k8 k16
  have q320 : (top + 18446744073709551320#64).toNat = top.toNat - 296 := top_sub rfl (by omega)
  have hw1 := rd1' (top + 18446744073709551320#64) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  refine h830 _ _ ⟨M0, MT, B, hc, hp', hl, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x19, r19],
    by rw [Tactic.rf_get_x24, r24], by rw [Tactic.rf_get_x9, r9], hSF trivial, F1, hV1, ?dj, ?g22, ?g21, ?g8, ?gw,
    ?adv⟩
  case dj => rw [ec, ep]; exact hVf trivial
  case g22 => rw [Tactic.rf_get_x22, ep, r22]
  case g21 => rw [Tactic.rf_get_x21, el, r21]
  case g8 => rw [Tactic.rf_get_x8, Tactic.rf_get_x21, r8]
  case gw => rw [hw1]; exact hw trivial
  case adv =>
    intro h2
    unfold NxPost at hret1_16
    obtain ⟨hlt, hcur⟩ := hret1_16.resolve_left h2
    have e8 : (top + 18446744073709551288#64 + 8#64) = top + 18446744073709551296#64 := by
      rw [BitVec.add_assoc]; rfl
    have hm := (hIt trivial).2.2.2.2.1
    rw [e8] at hm
    have q296 : (top + 18446744073709551296#64).toNat = top.toNat - 320 := top_sub rfl (by omega)
    have k296 := rd1' (top + 18446744073709551296#64) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have := (M.getMem (top + 18446744073709551296#64)).isLt
    have ec8 : (M.getMem (top + 18446744073709551288#64) + 8#64).toNat =
        (M.getMem (top + 18446744073709551288#64)).toNat + 8 := toNat_add_ofNat (by omega)
    have hn' := hn trivial
    refine ⟨iterT_upd (hIt trivial) (fun a h1 h3 h4 h5 h6 => rd1' a ?_ h4 ?_ ?_ ?_ ?_) (.inr ⟨?_, hcur⟩) hn1, ?_,
      by omega⟩
    · rw [top_sub (k := 544) rfl (by omega)] at h1; exact h1
    · rw [q288] at h3; omega
    · rw [q288] at h5; exact h5
    · rw [q288] at h6; omega
    · rw [q288] at h3; omega
    · rw [e8]; exact hlt
    · rw [k296, hcur, ec8]; omega

set_option rv_sym.heap true in
/-- **The loop's exits** (pc 830 to 802, 864 or 914): the end, to the residual's error or the `Layout`'s stores; or
    a placement, to its store, through `do_reserve_and_handle` when the buffer is full. -/
theorem ex_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD : Nat} (hnD : 544 + needD ≤ need)
    (hdr : Runtime.DoReserveT.DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needD)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (n : Nat)
    (h802 : ∀ R M, n - 8 < n → PS env top ret regs m (n - 8) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 802, ret, top⟩ :: rest, R, M⟩)
    (h914 : ∀ R M, OkS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩)
    (h864 : ∀ R M, ErrS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 864, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PN env top ret regs m n R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 830, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨M0, MT, B, hcw, hp', hl, r2, r19, r24, r9, hSF, hFr, hV, hVf, r22, r21, r8, hw, hadv⟩
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hM := hFr.mem
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hdrS := dr_sealed (top := top) hdr hlim
  obtain ⟨-, hle, hcap⟩ := FormReprT.vecT_buf hV
  have hb := PairFormT.vecT_bufCap hV
  replace hSF := fun _ : True => hSF
  replace hFr := fun _ : True => hFr
  replace hV := fun _ : True => hV
  replace hVf := fun _ : True => hVf
  replace hw := fun _ : True => hw
  replace hadv := fun _ : True => hadv
  replace hb := fun _ : True => hb
  rv_introT r2
  rv_symT hp stop [802, 864, 866, 914] with [hL, hnD] using [hdrS]
  · -- `cap = -1`: no vector has it
    exfalso
    rw [vecCap_eq, ‹M.getMem (top + 18446744073709551440#64) = 18446744073709551615#64›] at hcap
    simp at hcap
  · have hb' := hb trivial
    rw [vecCap_eq, vecPtr_eq, show hPl top + 8#64 = top + 18446744073709551448#64 by rw [BitVec.add_assoc]; rfl]
      at hb'
    refine h914 _ _ ⟨M0, MT, B, hcw, hp', hl, by rw [Tactic.rf_get_x2], ?_, by rw [Tactic.rf_get_x19, r19],
      by rw [Tactic.rf_get_x24, r24], hSF trivial, hFr trivial, by rw [Tactic.rf_get_x9, Tactic.rf_get_x8]; exact hb',
      by rw [Tactic.rf_get_x9, Tactic.rf_get_x21, r21, ← vecCap_eq]; exact hle,
      by rw [Tactic.rf_get_x9, ← vecCap_eq]; exact hcap⟩
    rw [Tactic.rf_get_x22, (hFr trivial).lo hlim (by decide) (by decide)]
    exact (hSF trivial).2.1.2.1
  · refine h864 _ _ ⟨M0, MT, B, hcw, hp', hl, by rw [Tactic.rf_get_x2], ?_, hSF trivial, hFr trivial⟩
    rw [Tactic.rf_get_x22, (hFr trivial).lo hlim (by decide) (by decide)]
    exact (hSF trivial).2.1.2.1
  all_goals
    have hne : M.getMem (top + 18446744073709551488#64) ≠ 2#64 := by rwa [← r9]
    obtain ⟨hIt, hn8, hlt8⟩ := hadv trivial hne
  · -- room: the store
    have hlt : (vecLen M (hPl top)).toNat < (vecCap M (hPl top)).toNat := by
      rw [← r21]
      have : R .x21 ≠ vecCap M (hPl top) := by rwa [vecCap_eq]
      have : (R .x21).toNat ≠ (vecCap M (hPl top)).toNat := fun h => this (BitVec.eq_of_toNat_eq h)
      rw [r21] at this ⊢; omega
    refine h802 _ _ hlt8 ⟨M0, MT, B, hcw, hp', hl, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x19, r19],
      by rw [Tactic.rf_get_x24, r24], by rw [Tactic.rf_get_x9, r9], hSF trivial, hFr trivial, hV trivial,
      (hVf trivial).resolve_left (by omega), by rw [Tactic.rf_get_x22, r22], by rw [Tactic.rf_get_x21, r21],
      by rw [Tactic.rf_get_x21, r21]; exact hlt, by rw [Tactic.rf_get_x8, Tactic.rf_get_x21, r8], hw trivial, hIt,
      hn8⟩
  · unfold DrPre
    exact ⟨by rw [up1, Tactic.rf_get_x2], by rw [up1, Tactic.rf_get_x10], by rw [up1, Tactic.rf_get_x11, r21],
      by rw [up1, Tactic.rf_get_x12], by rw [up1, Tactic.rf_get_x13], by rw [up1, Tactic.rf_get_x14],
      hV trivial⟩
  · -- full: `do_reserve_and_handle`, then the store
    have hH : (hPl top).toNat = top.toNat - 176 := top_sub rfl (by omega)
    have hH8 : (hPl top + 8#64).toNat = top.toNat - 168 := by rw [toNat_add_ofNat (by omega), hH]; omega
    have hH16 : (hPl top + 16#64).toNat = top.toNat - 160 := by rw [toNat_add_ofNat (by omega), hH]; omega
    have hdo : ∀ a : Word, DrOut top (fun _ => 0#64) M a → a.toNat = top.toNat - 176 ∨ a.toNat = top.toNat - 168 :=
      fun a ha => by rcases ha with rfl | rfl <;> omega
    obtain ⟨F1, rd1⟩ := Fr.call hlim (hFr trivial) hret1_14 (fun a ha => by have := hdo a ha; omega)
      (fun a ha ho => keep1_1 a ha ho) hret1_17 hret1_15
    have rd1' : ∀ a : Word, top.toNat - 544 ≤ a.toNat → a.toNat ≠ top.toNat - 176 → a.toNat ≠ top.toNat - 168 →
        MachineState.getMem m1 a = M.getMem a := fun a h1 h2 h3 =>
      rd1 a h1 fun ho => by have := hdo a ho; omega
    unfold DrPost at hret1_16
    obtain ⟨g1, ⟨g2, g3⟩, g4⟩ := hret1_16
    have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := hret1_14.1
    have k16 := rd1' (hPl top + 16#64) (by omega) (by omega) (by omega)
    have el : vecLen m1 (hPl top) = vecLen M (hPl top) := by rw [vecLen_eq, vecLen_eq, k16]
    have hV1 : VecT env m1 (hPl top) 24 := ⟨(hV trivial).1, g4, by rw [el]; omega⟩
    have hP0 := (Fr.get (hFr trivial)).2.1
    have q320 : (top + 18446744073709551320#64).toNat = top.toNat - 296 := top_sub rfl (by omega)
    have hq1 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := top_sub rfl (by omega)
    have q296 : (top + 18446744073709551296#64).toNat = top.toNat - 320 := top_sub rfl (by omega)
    refine h802 _ _ hlt8 ⟨M0, MT, B, hcw, hp', hl, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x19, r19],
      by rw [Tactic.rf_get_x24, r24], by rw [Tactic.rf_get_x9, r9], hSF trivial, F1, hV1, by omega, ?_,
      by rw [Tactic.rf_get_x21, r21, el], by rw [Tactic.rf_get_x21, r21]; omega,
      by rw [Tactic.rf_get_x8, Tactic.rf_get_x21, r8], ?_, ?_, ?_⟩
    · rw [Tactic.rf_get_x22, vecPtr_eq, show hPl top + 8#64 = top + 18446744073709551448#64 by
        rw [BitVec.add_assoc]; rfl]
    · rw [rd1' _ (by omega) (by omega) (by omega)]; exact hw trivial
    · refine iterT_upd hIt (fun a h1 _ _ _ _ => rd1' a ?_ ?_ ?_) (.inl ?_) hn1
      · rw [top_sub (k := 544) rfl (by omega)] at h1; exact h1
      all_goals first | (rw [hq1] at *; omega) | exact rd1' _ (by omega) (by omega) (by omega)
    · rw [rd1' _ (by omega) (by omega) (by omega), rd1' _ (by omega) (by omega) (by omega)]; exact hn8

set_option rv_sym.heap true in
/-- **The placements loop**, from its head (pc 822) to the residual's error (pc 864) or the `Layout`'s stores
    (pc 914). -/
theorem pl_loop {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needD : Nat} (hnN : 544 + needN ≤ need) (hnD : 544 + needD ≤ need)
    (hnx : PlacementNextT.SpecT env p L.next.idx needN)
    (hdr : Runtime.DoReserveT.DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needD)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h914 : ∀ R M, OkS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩)
    (h864 : ∀ R M, ErrS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 864, ret, top⟩ :: rest, R, M⟩) :
    ∀ n R M, PR env top ret regs m n R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 822, ret, top⟩ :: rest, R, M⟩ :=
  Total.loop (I := rvIsa) (PR env top ret regs m) fun n R M hI ih =>
    nx_ok hp hL hnN hnx hstop hneed hW h16 n (ex_ok hp hL hnD hdr hstop hneed hW h16 n
      (fun R' M' hlt hS => st_ok hp hL (by omega) hW h16 (n - 8) (fun R M => ih (n - 8) R M hlt) R' M' hS) h914
      h864) R M hI

end Rv64mc.Proof.Layout.BuildLayoutT
