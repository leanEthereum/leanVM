/-
  Rv64mc.Proof.Layout.BuildLayoutB.Heights

  `build_layout` (function 45) with no abort from the rows loop's head (label 42) to the call of `tables` (label
  179): `BuildLayoutT`'s `rows_loop`, `hd_ok`, `al_ok`, `rs_ok`, `hl_loop` over `alloc`'s and `reserve`'s no-abort
  contracts, with the heap's `NEXT` carried from the function's entry memory `m`. With `N0 = NEXT m`: `NEXT` stays
  `N0` through the rows loop and the minimum heights (`rows_loopB`, `hd_okB`, and the error's return `ret_okB`), is at
  most `N0 + (8 * 6 + 7)` after `alloc(8 c)` (`al_okB`, `c = min(rows, 6) ≤ 6`; its null result is refuted against
  `NEXT`'s lower bound, so `handle_error` is never reached), at most `N0 + hB 6` after the heights' `reserve(c)` at
  capacity `c`, length `0` (`rs_okB`, through `ru_sealedB`), kept by the heights loop's stores (`hl_loopB`). Each
  callee's `Fits` follows from the room `N0 + blBud 6` within the heap (`fits_hB`). The return's continuation takes
  `PostT` with `NEXT` at most `N0` plus any budget `X` (the caller's `blBudget`).

  ## Main definitions

  * `RuPreB`, `RuPostB`

  ## Main results

  * `err_next`, `ret_okB`, `rows_loopB`, `hd_okB`, `fits_hB`, `hB_eq`, `al_okB`, `RuPreB.upd`, `ru_vals`,
    `ru_sealedB`, `next_rs`, `rs_okB`, `hl_loopB`
-/

import Rv64mc.Proof.Layout.BuildLayoutInvB
import Rv64mc.Proof.Layout.BuildLayoutT.Tables
import Rv64mc.Proof.Layout.StateDerivedB

namespace Rv64mc.Proof.Layout.BuildLayoutB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Layout.BuildLayoutT Rv64mc.Proof.Layout.BuildLayoutInvB Rv64mc.Proof.Layout.BuildLayoutBudB
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- **`Err`'s two stores at `sret` keep `NEXT`**: `sret` is a caller's frame object. -/
theorem err_next {top : Word} {regs : Reg → Word} {m M : MachineState} {w v : Word} (h2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (hpre : PreT env regs m) :
    env.next ((M.setMem (regs .x10) w).setMem (regs .x10 + 8#64) v) = env.next M := by
  obtain ⟨⟨hs1, hs2⟩, -⟩ := hpre
  rw [h2] at hs1
  have hlay := env.layout
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  rw [Tactic.next_setMem (Tactic.ne_of_toNat (by omega)), Tactic.next_setMem (Tactic.ne_of_toNat (by omega))]

set_option rv_sym.heap true in
/-- **The return** with no abort, from label 87 (pc 174): `BuildLayoutT.ret_ok`, `NEXT` at most `N0`, so at most
    `N0 + X` for the continuation's budget `X`. -/
theorem ret_okB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (_hL : L.WF p)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {X : (Reg → Word) → MachineState → Nat}
    (hk : ∀ r' m', HoldsT.post env (fun regs m r' m' => PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + X regs m) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (h16 : top.toNat % 16 = 0) :
    ∀ R M, R .x2 = top + 18446744073709551072#64 → Mem env ret top regs m M →
      (∀ r', PostT env regs m r' M) → (env.next M).toNat ≤ (env.next m).toNat + 0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 174, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 hM hP hN
  have hS := fun _ : True => hM.sv
  rv_introT r2
  rv_symT hp with [_hL]
  all_goals first
    | exact hM.1
    | exact hM.2.2.1
    | exact hM.2.1
    | exact hP R
    | (obtain ⟨-, -, -, -, -, -, s21, s22, s23, s24, s25, s26, s27⟩ := hS trivial
       simp only [s21, s22, s23, s24, s25, s26, s27])

set_option rv_sym.heap true in
/-- **The rows loop** with no abort, from its head (pc 84) to label 48 (pc 96), or a row past `2^30` and the return
    with `Err`: `BuildLayoutT.rows_loop`, `NEXT` at most `N0`. -/
theorem rows_loopB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {X : (Reg → Word) → MachineState → Nat}
    (hk : ∀ r' m', HoldsT.post env (fun regs m r' m' => PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + X regs m) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hpre : PreT env regs m)
    (h48 : ∀ R M, R .x2 = top + 18446744073709551072#64 → ER regs R → Mem env ret top regs m M →
      (env.next M).toNat ≤ (env.next m).toNat + 0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LR env top ret regs m k R M → (env.next M).toNat ≤ (env.next m).toNat + 0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 84, ret, top⟩ :: rest, R, M⟩ := by
  intro k R M hI hN
  refine Total.loop (I := rvIsa) (fun k R M => LR env top ret regs m k R M ∧
    (env.next M).toNat ≤ (env.next m).toNat + 0) (fun k R M hI ih => ?_) k R M ⟨hI, hN⟩
  obtain ⟨⟨r2, hE, hM, hkn, r16, r5, r17⟩, hN⟩ := hI
  have hlay := env.layout
  have htl := hW.top_le
  have hrows := hpre.2.2.2.2
  have hs := hpre.1
  have hal := hpre.2.1
  rw [h2] at hs
  unfold PlacementNextT.StackObj at hs
  have r10 := hE.1
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hsw : InWin env (regs .x10) 192 := .inr ⟨by omega, hs.2⟩
  replace hM : True → Mem env ret top regs m M := fun _ => hM
  replace hE : True → ER regs R := fun _ => hE
  rv_introT r2
  rv_symT hp stop [84, 96, 174] with [hL]
  · exact h48 _ _ (by rw [Tactic.rf_get_x2]) (hE trivial) (hM trivial) hN
  all_goals
    have hk0 : k ≠ 0 := fun h0 => absurd (show R .x16 = 0#64 by rw [r16, h0]) (by assumption)
    have hn0 : (regs .x14).toNat ≠ 0 := by omega
    obtain ⟨hwr, har⟩ := hrows.resolve_left hn0
    have hlt := hwr.lt
    have e5 : (R .x5).toNat = (regs .x13).toNat + 8 * ((regs .x14).toNat - k) := by
      rw [r5, toNat_add_ofNat (by omega)]
    obtain ⟨w5, a5⟩ := hwr.dword hWM har e5 (by omega) (by omega)
  · exact w5
  · exact a5
  · refine ih (k - 1) _ _ (by omega) ⟨⟨by rw [Tactic.rf_get_x2], ?_, hM trivial, by omega, ?_, ?_, ?_⟩, hN⟩
    · obtain ⟨e10, e11, e12, e14, e20, e8, e9, e18, e19, e21, e22, e23, e24, e25, e26, e27⟩ := hE trivial
      exact ⟨e10, e11, e12, e14, e20, e8, e9, e18, e19, e21, e22, e23, e24, e25, e26, e27⟩
    · rw [Tactic.rf_get_x16, r16, show 8 * k = 8 * (k - 1) + 8 by omega, ← BitVec.ofNat_add_ofNat, BitVec.add_assoc,
        show (8#64 + 18446744073709551608#64 : Word) = 0#64 from rfl, BitVec.add_zero]
    · rw [Tactic.rf_get_x5, r5, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega
    · rw [Tactic.rf_get_x17]; exact r17
  · obtain ⟨hM', hP⟩ := err_mem (v := 15#64) h2 hlim hpre (hM trivial)
    have hn' := err_next (M := M) (w := 18446744073709551615#64) (v := 15#64) h2 hlim hpre
    rw [← r10] at hM' hP hn'
    exact ret_okB hp hL hk hW hlim h16 _ _ (by rw [Tactic.rf_get_x2]) hM' hP (by rw [hn']; exact hN)

set_option rv_sym.heap true in
/-- **From label 48** (pc 96) to label 71 (pc 142) with no abort: `BuildLayoutT.hd_ok`, `NEXT` at most `N0`. -/
theorem hd_okB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {X : (Reg → Word) → MachineState → Nat}
    (hk : ∀ r' m', HoldsT.post env (fun regs m r' m' => PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + X regs m) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hpre : PreT env regs m)
    (h142 : ∀ R M, PB env top ret regs m R M → (env.next M).toNat ≤ (env.next m).toNat + 0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 142, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, R .x2 = top + 18446744073709551072#64 → ER regs R → Mem env ret top regs m M →
      (env.next M).toNat ≤ (env.next m).toNat + 0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 hE hM hN
  have htl := hW.top_le
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  replace hM : True → Mem env ret top regs m M := fun _ => hM
  obtain ⟨e10, e11, e12, e14, e20, hE⟩ := hE
  replace hE := fun _ : True => hE
  rv_introT r2
  rv_symT hp stop [142, 174] with [hL]
  all_goals
    obtain ⟨e8, e9, e18, e19, e21, e22, e23, e24, e25, e26, e27⟩ := hE trivial
    have hH : HiT regs R := ⟨e23, e24, e25, e26, e27⟩
  · obtain ⟨hM', hP⟩ := err_mem (v := 15#64) h2 hlim hpre (hM trivial)
    have hn' := err_next (M := M) (w := 18446744073709551615#64) (v := 15#64) h2 hlim hpre
    rw [← e10] at hM' hP hn'
    exact ret_okB hp hL hk hW hlim h16 _ _ (by rw [Tactic.rf_get_x2]) hM' hP (by rw [hn']; exact hN)
  all_goals
    refine h142 _ _ ⟨by rw [Tactic.rf_get_x2], ?_, by rw [Tactic.rf_get_x14, e14], by rw [Tactic.rf_get_x20, e20],
      hH.of (by rw [Tactic.rf_get_x23]) (by rw [Tactic.rf_get_x24]) (by rw [Tactic.rf_get_x25])
        (by rw [Tactic.rf_get_x26]) (by rw [Tactic.rf_get_x27]),
      by bmf; exact hM trivial, ⟨by rdf; exact e11, by rdf; exact e10, by rdf; exact e12⟩⟩ (by nxf; exact hN)
    rw [Tactic.rf_get_x21, ← e14]
  · have := BitVec.lt_def.1 ‹R .x14 < 6#64›
    rw [show (6#64 : Word).toNat = 6 from rfl] at this
    rw [Nat.min_eq_left (by omega)]; simp
  · have := BitVec.le_def.1 ‹6#64 ≤ R .x14›
    rw [show (6#64 : Word).toNat = 6 from rfl] at this
    rw [Nat.min_eq_right (by omega)]

/-- **A callee's `Fits` within the heights' budget**: `NEXT ≤ N0 + a`, the charge `b` with `a + b ≤ hB 6`. -/
theorem fits_hB {n N0 a b H : Nat} (hn : n ≤ N0 + a) (hab : a + b ≤ hB 6) (hroom : N0 + blBud 6 ≤ H) :
    n + b ≤ H := by
  unfold blBud at hroom
  generalize hB 6 = c at *; generalize TablesBudB.tB = d at *; generalize outerB 6 = e at *
  generalize ckB = f at *; generalize stB = g at *; generalize plB = h at *
  omega

theorem hB_eq : hB 6 = (8 * 6 + 7) + ((2 * 6 + 0 + 6 + 8) * 8 + 7) := rfl

set_option rv_sym.heap true in
/-- **From label 71** (pc 142) to `reserve`'s call (pc 218) with no abort: `BuildLayoutT.al_ok` over `alloc`'s
    no-abort contract, `NEXT` at most `N0 + (8 * 6 + 7)`; `alloc`'s null result is refuted. -/
theorem al_okB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needH : Nat} (hnA : 544 + needA ≤ need) (hnH : 544 + needH ≤ need)
    (halloc : StateDerivedB.AllocW env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hroom : (env.next m).toNat + blBud 6 ≤ env.heapEnd.toNat)
    (h218 : ∀ R M, PA env top ret regs m R M → (env.next M).toNat ≤ (env.next m).toNat + (8 * 6 + 7) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 218, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PB env top ret regs m R M → (env.next M).toNat ≤ (env.next m).toNat + 0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 142, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨r2, r21, r14, r20, hH, hM, hF⟩ hN
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hge := hWM.next_ge
  have hS0 := hM.2.2.1
  have hn0 := hM.1.2.1
  have hc6 : min (regs .x14).toNat 6 ≤ 6 := Nat.min_le_right _ _
  replace hM : True → Mem env ret top regs m M := fun _ => hM
  replace hF : True → FV top regs M := fun _ => hF
  replace hH : True → HiT regs R := fun _ => hH
  replace hroom : True → (env.next m).toNat + blBud 6 ≤ env.heapEnd.toNat := fun _ => hroom
  rv_introT r2
  rv_symT hp stop [218] with [hL, hnA, hnH] using [halloc, hhe]
  all_goals
    have hcn : (BitVec.ofNat 64 (min (regs .x14).toNat 6)).toNat = min (regs .x14).toNat 6 := by
      rw [BitVec.toNat_ofNat]; omega
    have es : (R .x21 <<< 3).toNat = 8 * min (regs .x14).toNat 6 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, r21, hcn]; omega
  · have h0 : R .x14 = 0#64 := ‹_›
    have hc0 : min (regs .x14).toNat 6 = 0 := by rw [← r14, h0]; rfl
    obtain ⟨f1, f2, f3⟩ := hF trivial
    refine h218 _ _ ⟨0, 8, rfl, rfl, by rw [Tactic.rf_get_x11, r21, hc0], by rw [Tactic.rf_get_x21, r21, hc0], by
      rw [Tactic.rf_get_x22]; apply BitVec.eq_of_toNat_eq; rw [es, hc0]; rfl, by rw [Tactic.rf_get_x20, r20],
      by rw [Tactic.rf_get_x8, r14], (hH trivial).of (by rw [Tactic.rf_get_x23]) (by rw [Tactic.rf_get_x24])
        (by rw [Tactic.rf_get_x25]) (by rw [Tactic.rf_get_x26]) (by rw [Tactic.rf_get_x27]),
      by bmf; exact hM trivial, ⟨by rdf; exact f1, by rdf; exact f2, by rdf; exact f3⟩, by rdf, by rdf,
      by rdf, hc0.symm, by decide, .inl rfl⟩ (by nxf; omega)
  · rw [es]; omega
  · simp only [Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]
    rw [es]
    exact fits_hB hN (by rw [hB_eq]; omega) (hroom trivial)
  · have hm1 := Mem.callF hlim (hM trivial) hret1_14 hret1_20 hret1_15
    have hnm := (hM trivial).next_le
    have hn1 : (env.next m1).toNat ≤ (env.next m).toNat + (8 * 6 + 7) := by
      have h := hret1_19
      simp only [Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at h
      rw [es] at h
      omega
    obtain ⟨f1, f2, f3⟩ := hF trivial
    refine h218 _ _ ⟨min (regs .x14).toNat 6, (r1 .x10).toNat, rfl, rfl, by rw [Tactic.rf_get_x11, r21],
      by rw [Tactic.rf_get_x21, r21], by
      rw [Tactic.rf_get_x22]; apply BitVec.eq_of_toNat_eq; rw [es, BitVec.toNat_ofNat]; omega,
      by rw [Tactic.rf_get_x20, r20], by rw [Tactic.rf_get_x8, r14],
      (hH trivial).of (by rw [Tactic.rf_get_x23]) (by rw [Tactic.rf_get_x24])
        (by rw [Tactic.rf_get_x25]) (by rw [Tactic.rf_get_x26]) (by rw [Tactic.rf_get_x27]),
      by bmf; exact hm1.1, ⟨?_, ?_, ?_⟩, by rdf; rw [r21], by rdf; simp, by rdf, rfl, (r1 .x10).isLt,
      .inr ⟨by omega, by nxf; omega, hret1_17⟩⟩ (by nxf; exact hn1)
    · rdf; rw [fk' (by omega) hm1.2 (by decide)]; exact f1
    · rdf; rw [fk' (by omega) hm1.2 (by decide)]; exact f2
    · rdf; rw [fk' (by omega) hm1.2 (by decide)]; exact f3
  · intro _ _ _ _ _ _
    exfalso
    have h1 := hret1_16
    rw [hc] at h1
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h1
    omega

/-- `reserve`'s arguments at label 110 with no abort, sealed: `RuPre`, and the heap holding `reserve`'s charge at
    capacity and `additional` at most `6`, length `0`. -/
@[irreducible] def RuPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  RuPre env ret top regs m r M' ∧ (env.next M').toNat + ((2 * 6 + 0 + 6 + 8) * 8 + 7) ≤ env.heapEnd.toNat

/-- After `reserve` with no abort, sealed: `RuPost`, `NEXT` grown by at most that charge. -/
@[irreducible] def RuPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  RuPost env ret top regs m r M' r' m' ∧ (env.next m').toNat ≤ (env.next M').toNat + ((2 * 6 + 0 + 6 + 8) * 8 + 7)

theorem RuPreB.upd {ret top : Word} {regs R R' : Reg → Word} {m M : MachineState}
    (h : RuPreB env ret top regs m R M) (e2 : R' .x2 = R .x2) (e10 : R' .x10 = R .x10) (e11 : R' .x11 = R .x11) :
    RuPreB env ret top regs m R' M := by
  unfold RuPreB at h ⊢
  exact ⟨h.1.upd e2 e10 e11, h.2⟩

/-- **The heights' header at `reserve`'s call**: capacity `c = a1 ≤ 6`, length `0`. -/
theorem ru_vals {ret top : Word} {regs r : Reg → Word} {m M' : MachineState} (h : RuPre env ret top regs m r M') :
    (vecCap M' (r .x10)).toNat = (r .x11).toNat ∧ (vecLen M' (r .x10)).toNat = 0 ∧ (r .x11).toNat ≤ 6 := by
  unfold RuPre at h
  obtain ⟨-, e10, h0, h16, -, hk, -⟩ := h
  have el : top + 18446744073709551400#64 + 16#64 = top + 18446744073709551416#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [e10, Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecLen_eq, el, h0, h16]
  exact ⟨rfl, rfl, hk⟩

/-- **`Vec<usize>::reserve`'s no-abort contract at label 110**, from `RuPreB` to `RuPostB`. -/
theorem ru_sealedB {p : Lprog (Op Reg) Reg} {j needR : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState}
    (hrs : Runtime.ReserveB.ReserveSpecBW env 8 8 p j needR) (hlim : env.stackLimit.toNat + 544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needR (RuPreB env ret top regs m) (RuPostB env ret top regs m) GrowOut := by
  have hsl : (top + 18446744073709551400#64).toNat = top.toNat - 216 := top_sub rfl (by omega)
  have hsp : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  have ec : rvCapAt (top + 18446744073709551400#64) = top + 18446744073709551400#64 := by
    simp only [rvCapAt, Layouts.RawVecInner.cap]; exact BitVec.add_zero _
  have ep : rvPtrAt (top + 18446744073709551400#64) = top + 18446744073709551408#64 := by
    simp only [rvPtrAt, Layouts.RawVecInner.ptr, BitVec.add_assoc]; rfl
  have el : top + 18446744073709551400#64 + 16#64 = top + 18446744073709551416#64 := by
    rw [BitVec.add_assoc]; rfl
  have ep8 : top + 18446744073709551400#64 + 8#64 = top + 18446744073709551408#64 := by
    rw [BitVec.add_assoc]; rfl
  refine Isa.TContract.mono hrs (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold RuPreB at hcp
    obtain ⟨hcp, hfit⟩ := hcp
    obtain ⟨vc, vl, vk⟩ := ru_vals hcp
    have hT : ReservePre env 8 8 r M' ∧ VecT env M' (r .x10) 8 := by
      unfold RuPre at hcp
      obtain ⟨e2, e10, h0, h16, hb, hk, -⟩ := hcp
      unfold ReservePre GrowPre
      rw [e2, e10, ec, ep, Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, el, h0, h16]
      have h24 : Layouts.Vec.byteSize = 24 := rfl
      have h16' : Layouts.RawVecInner.byteSize = 16 := rfl
      have hw : InWin env (top + 18446744073709551400#64) 24 := .inr ⟨by omega, by omega⟩
      have hvt : VecT env M' (top + 18446744073709551400#64) 8 :=
        vecT_of hw (by omega) h0 (by rw [ep8]) (by rw [el, h16]) hb (by simp) (by omega)
      rw [h24, h16']
      refine ⟨⟨⟨.inr (by omega), by omega⟩, ⟨⟨.inr (by omega), by omega⟩, by decide, by decide, by decide, ?_,
        by omega⟩, by simp⟩, hvt⟩
      exact hb.imp id fun hb => hb.2.1
    refine ⟨hT.1, hT.2, by rw [vc, vl]; omega, ?_⟩
    unfold Fits Runtime.ReserveB.reserveBudget
    rw [vc, vl]; omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold RuPreB at hcp
    obtain ⟨hcp, -⟩ := hcp
    obtain ⟨vc, vl, vk⟩ := ru_vals hcp
    unfold RuPre at hcp
    obtain ⟨e2, e10, h0, h16, -, hk, hB⟩ := hcp
    have e2' : top' = top + 18446744073709551072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    obtain ⟨⟨⟨-, hkp, -⟩, -, -⟩, hnb⟩ := hP
    unfold Runtime.ReserveB.reserveBudget at hnb
    rw [vc, vl] at hnb
    unfold RuPostB RuPost
    refine ⟨?_, by omega⟩
    rw [e10, Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, el, h0, h16] at hkp
    obtain ⟨k1, k2⟩ := hkp (by simp)
    simp only [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecPtr_eq, ep8] at k1 k2
    have hk' : ∀ a : Word, top + 18446744073709551072#64 ≤ a → m'.getMem a = M'.getMem a := fun a ha' => by
      by_cases ho : GrowOut r M' a
      · unfold GrowOut at ho
        rw [e10, ec, ep] at ho
        rcases ho with h | h <;> rw [h]
        · rw [k1, h0]
        · exact k2
      · exact hf.getMem_above (by omega) (by have := BitVec.le_def.1 ha'; omega) ho
    have hsp' : (top + 18446744073709551072#64).toNat = top.toNat - 544 := hsp
    obtain ⟨hM1, -⟩ := hB.call_at (K := 104) (F := 544) Runtime.SavedT.slots_le (by omega) hlim hsp' hf
      (fun a ho => by
        unfold GrowOut at ho
        rw [e10, ec, ep] at ho
        rcases ho with rfl | rfl
        · rw [hsl]; omega
        · rw [top_sub (c := 18446744073709551408#64) (k := 208) rfl (by omega)]; omega)
      (fun a ha' _ => hk' a ha') hc hst
    exact ⟨hM1, fun a h1 h2 => hk' a (Tactic.le_of_toNat (by omega))⟩

theorem next_rs {n' n N0 : Nat} (h' : n' ≤ n + ((2 * 6 + 0 + 6 + 8) * 8 + 7)) (hn : n ≤ N0 + (8 * 6 + 7)) :
    n' ≤ N0 + hB 6 := by
  rw [hB_eq]; omega

set_option rv_sym.heap true in
/-- **From `reserve`'s call** (pc 218) with no abort: `BuildLayoutT.rs_ok` over `reserve`'s no-abort contract, then
    the heights loop's head (pc 288) or, with no rows, `tables`' call (pc 358), `NEXT` at most `N0 + hB 6`. -/
theorem rs_okB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 544 + needR ≤ need)
    (hres : Runtime.ReserveB.ReserveSpecBW env 8 8 p L.vecUsize_Reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hroom : (env.next m).toNat + blBud 6 ≤ env.heapEnd.toNat)
    (h288 : ∀ R M, LH env top ret regs m 0 R M → (env.next M).toNat ≤ (env.next m).toNat + hB 6 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 288, ret, top⟩ :: rest, R, M⟩)
    (h358 : ∀ R M, TS env top ret regs m R M → (env.next M).toNat ≤ (env.next m).toNat + hB 6 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 358, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PA env top ret regs m R M → (env.next M).toNat ≤ (env.next m).toNat + (8 * 6 + 7) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 218, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨c, P, r2, r10, r11, r21, r22, r20, r8, hH, hM, hF, g0, g8, g16, hcm, hP, hb⟩ hN
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hru := ru_sealedB (ret := ret) (regs := regs) (m := m) hres hlim (by omega) h16
  have hc6 : c ≤ 6 := by omega
  have hpre : RuPreB env ret top regs m R M := by
    unfold RuPreB RuPre
    refine ⟨⟨r2, r10, by rw [g0, r11], g16, ?_, by rw [r11, BitVec.toNat_ofNat]; omega, hM⟩,
      fits_hB hN hB_eq.symm.le hroom⟩
    rw [r11, g8]
    rcases hb with h0 | ⟨h1, h2, h3⟩
    · exact .inl (by rw [h0]; rfl)
    · have e : (BitVec.ofNat 64 P).toNat = P := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hP]
      have e' : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
      refine .inr ⟨?_, ?_, ?_⟩
      · rw [e]; have := hW.next_ge; omega
      · unfold Env.Live; rw [e, e']; omega
      · rw [e]; exact h3
  have hS := hM.2.2.1
  have hn := hM.1.2.1
  have hnm := hM.next_le
  replace hM : True → Mem env ret top regs m M := fun _ => hM
  replace hF : True → FV top regs M := fun _ => hF
  replace hpre : True → RuPreB env ret top regs m R M := fun _ => hpre
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + (8 * 6 + 7) := fun _ => hN
  clear hroom
  have r2' := r2
  rv_introT r2
  rv_symT hp stop [288, 358] with [hL, hnR] using [hru]
  · exact (hpre trivial).upd (by rw [up1, Tactic.rf_get_x2, r2']) (by rw [up1, Tactic.rf_get_x10])
      (by rw [up1, Tactic.rf_get_x11])
  all_goals
    unfold RuPostB RuPost at hret1_16
    obtain ⟨⟨hM1, hfk⟩, hnb⟩ := hret1_16
    have hN1 : (env.next m1).toNat ≤ (env.next m).toNat + hB 6 := next_rs hnb (hN trivial)
    obtain ⟨f1, f2, f3⟩ := hF trivial
    have hF1 : FV top regs m1 := ⟨by rw [fk (by omega) hfk (by decide)]; exact f1,
      by rw [fk (by omega) hfk (by decide)]; exact f2, by rw [fk (by omega) hfk (by decide)]; exact f3⟩
    have k0 : m1.getMem (top + 18446744073709551400#64) = BitVec.ofNat 64 c := by
      rw [fk (by omega) hfk (by decide)]; exact g0
    have k8 : m1.getMem (top + 18446744073709551408#64) = BitVec.ofNat 64 P := by
      rw [fk (by omega) hfk (by decide)]; exact g8
    have k16 : m1.getMem (top + 18446744073709551416#64) = 0#64 := by
      rw [fk (by omega) hfk (by decide)]; exact g16
    have hn1 := hM1.next_le
    have hn1' := hret1_14.1
  · have hc0 : c = 0 := by
      have : (regs .x14).toNat = 0 := by rw [← r8, ‹R .x8 = 0#64›]; rfl
      omega
    subst hc0
    refine h358 _ _ ⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x20, r20], by rw [Tactic.rf_get_x8, r8],
      hH.of (by rw [Tactic.rf_get_x23]) (by rw [Tactic.rf_get_x24]) (by rw [Tactic.rf_get_x25])
        (by rw [Tactic.rf_get_x26]) (by rw [Tactic.rf_get_x27]), hM1, hF1, by rw [k0]; exact .inl rfl, ?_, ?_, ?_⟩
      hN1
    · rw [Tactic.rf_get_x18, k16]; simp; omega
    · rw [Tactic.rf_get_x18, k16]; simp
    · rw [k0]; decide
  · have hc0 : c ≠ 0 := by
      intro h0
      have : (regs .x14).toNat ≠ 0 := fun h => ‹¬R .x8 = 0#64› (by
        apply BitVec.eq_of_toNat_eq; rw [r8, h]; rfl)
      omega
    obtain ⟨b1, b2, b3⟩ := hb.resolve_left hc0
    refine h288 _ _ ⟨c, P, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x20, r20], by rw [Tactic.rf_get_x8, r8],
      hH.of (by rw [Tactic.rf_get_x23]) (by rw [Tactic.rf_get_x24]) (by rw [Tactic.rf_get_x25])
        (by rw [Tactic.rf_get_x26]) (by rw [Tactic.rf_get_x27]), hM1, hF1, k0, hcm, by omega, by omega,
      by rw [Tactic.rf_get_x19, k8], ?_, b1, by omega, b3, ?_, ?_, by rw [Tactic.rf_get_x10]; rfl, ?_⟩ hN1
    · rw [Tactic.rf_get_x18, k16, r21]; simp
    · rw [Tactic.rf_get_x11, k8, k16]; simp
    · rw [Tactic.rf_get_x12, k8, k16, r22]
      apply BitVec.eq_of_toNat_eq; simp
    · rw [Tactic.rf_get_x5, r20]; simp

set_option hygiene false in
/-- The heights loop's exit to `tables`' call. -/
local macro "c358B" : tactic => `(tactic| (
  have hj1 : j + 1 = c := by
    have := congrArg BitVec.toNat ‹R .x11 + 8#64 = R .x12›
    rw [toNat_add_ofNat (by omega), e11, r12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt8] at this
    omega
  refine h358 _ _ ⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x20, r20], by rw [Tactic.rf_get_x8, r8],
    (hH trivial).of (by rw [Tactic.rf_get_x23]) (by rw [Tactic.rf_get_x24]) (by rw [Tactic.rf_get_x25])
      (by rw [Tactic.rf_get_x26]) (by rw [Tactic.rf_get_x27]), (hs _).1, (hs _).2.1, ?_, ?_, ?_, ?_⟩
    (by rw [(hs _).2.2.1]; exact hN trivial)
  · rw [g0', Tactic.rf_get_x19, r19]
    refine .inr ⟨by rw [eP]; omega, ?_, by rw [eP]; exact hP8⟩
    unfold Env.Live; rw [(hs _).2.2.1, eP, ec]; omega
  · rw [Tactic.rf_get_x18, r18, ec]; exact hcm
  · rw [Tactic.rf_get_x18, r18, g0']
  · rw [g0', ec]; omega))

set_option hygiene false in
/-- The heights loop's back edge. -/
local macro "c288B" : tactic => `(tactic| (
  have hj1 : j + 1 ≠ c := by
    intro h1
    apply ‹¬R .x11 + 8#64 = R .x12›
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat (by omega), e11, r12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt8]; omega
  refine ih (j + 1) (by omega) _ _ ⟨c, P, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x20, r20],
    by rw [Tactic.rf_get_x8, r8], (hH trivial).of (by rw [Tactic.rf_get_x23]) (by rw [Tactic.rf_get_x24])
      (by rw [Tactic.rf_get_x25]) (by rw [Tactic.rf_get_x26]) (by rw [Tactic.rf_get_x27]), (hs _).1, (hs _).2.1,
    g0' _, hcm, hc0, by omega, by rw [Tactic.rf_get_x19, r19], by rw [Tactic.rf_get_x18, r18], hPm,
    by rw [(hs _).2.2.1]; exact hPM, hP8, ?_, by rw [Tactic.rf_get_x12, r12], ?_, ?_⟩
    (by rw [(hs _).2.2.1]; exact hN trivial)
  · rw [Tactic.rf_get_x11, r11, BitVec.ofNat_add_ofNat]; congr 1
  · rw [Tactic.rf_get_x10, r10, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
  · rw [Tactic.rf_get_x5, r5, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2))

set_option rv_sym.heap true in
/-- **The heights loop** with no abort, from its head (pc 288) to `tables`' call (pc 358): `BuildLayoutT.hl_loop`,
    its stores into the heights' block keeping `NEXT`. -/
theorem hl_loopB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (_hL : L.WF p)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m)
    (h358 : ∀ R M, TS env top ret regs m R M → (env.next M).toNat ≤ (env.next m).toNat + hB 6 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 358, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, LH env top ret regs m j R M → (env.next M).toNat ≤ (env.next m).toNat + hB 6 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 288, ret, top⟩ :: rest, R, M⟩ := by
  intro j
  induction h : 6 - j generalizing j with
  | zero => intro R M hI; obtain ⟨c, P, -, -, -, -, -, -, -, hcm, -, hj, -⟩ := hI; omega
  | succ n ih =>
  intro R M ⟨c, P, r2, r20, r8, hH, hM, hF, g0, hcm, hc0, hj, r19, r18, hPm, hPM, hP8, r11, r12, r10, r5⟩ hN
  have htl := hW.top_le
  have hlay := env.layout
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hnm := hM.next_le
  have hnx := hM.1.2.1
  have hge := hW.next_ge
  have hrows := hpre.2.2.2.2
  have hn0 : (regs .x14).toNat ≠ 0 := by omega
  obtain ⟨hwr, har⟩ := hrows.resolve_left hn0
  have hlt := hwr.lt
  have e5 : (R .x5).toNat = (regs .x13).toNat + 8 * j := by rw [r5, toNat_add_ofNat (by omega)]
  have w5 := hwr.dword hWM har e5 (by omega) (by omega)
  have e10 : (R .x10).toNat = top.toNat - 296 + 8 * j := by
    rw [r10, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e11 : (R .x11).toNat = P + 8 * j := by rw [r11, BitVec.toNat_ofNat]; omega
  replace hM : True → Mem env ret top regs m M := fun _ => hM
  replace hF : True → FV top regs M := fun _ => hF
  replace hH : True → HiT regs R := fun _ => hH
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + hB 6 := fun _ => hN
  have r2' := r2
  rv_introT r2
  rv_symT hp stop [288, 358] with [_hL]
  all_goals rv_symT hp stop [288, 358] with [_hL]
  all_goals
    have hs := fun v => hst (v := v) hlim (hM trivial) (hF trivial) (a := R .x11) (by omega) (by omega)
    have g0' : ∀ v, (M.setMem (R .x11) v).getMem (top + 18446744073709551400#64) = BitVec.ofNat 64 c := fun v => by
      rw [(hs v).2.2.2 _ (by decide)]; exact g0
    have hlt8 : P + 8 * c < 2 ^ 64 := by omega
    have eP : (BitVec.ofNat 64 P).toNat = P := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have ec : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · c358B
  · c288B
  · c358B
  · c288B
  · c358B
  · c288B
  · c358B
  · c288B

end Rv64mc.Proof.Layout.BuildLayoutB

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutB.rows_loopB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BuildLayoutB.rows_loopB

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutB.hd_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BuildLayoutB.hd_okB

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutB.al_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BuildLayoutB.al_okB

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutB.rs_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BuildLayoutB.rs_okB

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutB.hl_loopB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BuildLayoutB.hl_loopB
