/-
  Rv64mc.Proof.Layout.TablesRoundsF

  The five rounds of `tables` (function 175) with values (`TablesT.Rounds` again): `p55F` (`alloc(480)`, the
  `KECCAK` `Table` at its value, `flushes_arith(0, false)`), `p82F` (`flushes_arith(1, true)`), `p105F`
  (`flushes_set`), `p125F` (`flushes_deref`), `p145F` (`flushes_jump`). Each builder is taken by its robust
  functional contract (`BPostR`: `BPost` and `FlushesRobust.PostR` at its Model value), `from_elem` by its functional
  one (`EPostV`); each round closes with `TablesMidF.round_okF` (`round4_okF`).

  ## Main definitions

  * `BPostR`, `EPostV`, `flA`, `flC`

  ## Main results

  * `p55F`, `p82F`, `p105F`, `p125F`, `p145F`
-/

import Rv64mc.Proof.Layout.TablesMidF
import Rv64mc.Proof.Layout.TablesT.Rounds

namespace Rv64mc.Proof.Layout.TablesT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Layout.FlushesRobust (FR Above PostR)
open Rv64mc.Proof.Layout.TablesVals (widthW flW)
open Rv64mc.Proof.Layout.TablesBaseT
open Rv64mc.Gen.Verifier.Layout.Tables (Link tmpl)
open LeanVM.Protocol.Verifier (Flushes)

variable {env : Env}

/-- A builder's robust postcondition at the value `fl regs`, sealed. -/
@[irreducible] def BPostR (env : Env) (fl : (Reg → Word) → Flushes) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  BPost env regs m r' m' ∧ PostR env fl regs m r' m'

/-- `from_elem`'s total and functional postconditions, sealed. -/
@[irreducible] def EPostV (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  EPost env regs m r' m' ∧ EVal regs m r' m'

/-- `flushes_arith`'s value at its arguments. -/
def flA (regs : Reg → Word) : Flushes := Model.flushesArithRust (regs .x11).toNat (regs .x12 != 0#64)

/-- A constant value. -/
def flC (fl : Flushes) (_regs : Reg → Word) : Flushes := fl

theorem bpostR {fl : (Reg → Word) → Flushes} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState} (h : BPostR env fl regs m r' m') :
    BPost env regs m r' m' ∧ FR env (Above env m) (env.next m').toNat m' (regs .x10) (fl regs) := by
  unfold BPostR PostR at h; exact h

theorem epostV {regs : Reg → Word} {m : MachineState} {r' : Reg → Word} {m' : MachineState}
    (h : EPostV env regs m r' m') : EPost env regs m r' m' ∧ EVal regs m r' m' := by
  unfold EPostV at h; exact h

/-- Two words `top + c + k` and `top + d` with `c + k = d`. -/
local macro "aeq" : tactic => `(tactic| (rw [BitVec.add_assoc]; rfl))

set_option rv_sym.heap true in
/-- **From label 55 with values** (pc 111): `alloc(480)` into `B`, `flushes_arith(0, false)` into `top - 648`,
    `from_elem` into the `Table` `0`, the copy. -/
theorem p55F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needB needF needP : Nat} (hnA : 928 + needA ≤ need) (hnB : 928 + needB ≤ need)
    (hnF : 928 + needF ≤ need) (hnP : 928 + needP ≤ need)
    (halloc : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hfa : HoldsT env p L.flushesArith.idx needB (FlushesArithPartsT.PreT env) (BPostR env flA)
      FlushesArithPartsT.OutT AbortStop)
    (hfe : HoldsT env p L.fromElemGlobal.idx needF (Runtime.FromElemT.FromElemPreT env) (EPostV env) SretVecOut
      AbortStop)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {N0 : Nat}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hk : ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      GF env top ret regs m B 1 M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 165, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → Hi regs R →
      H29 env top ret regs m N M → KV env top N0 25 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 111, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N r2 r8 hH hI hKV
  have hlim : env.stackLimit.toNat + 928 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hI.1.2.1 hI.1.1.1
  obtain ⟨k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hI : True → H29 env top ret regs m N M := fun _ => hI
  replace hKV : True → KV env top N0 25 M := fun _ => hKV
  rv_introT r2
  rv_symT hp stop [165] with [hL, hnA, hnB, hnF, hnP] using [halloc, hfa, hfe, hpanic]
  · exact (hI trivial).1.2.2.1
  · exact (hI trivial).1.1.2.1
  have G1 := al_okF hW hlim h16 (hI trivial) (hKV trivial) hret1_14 hret1_15 hret1_19 hret1_16 hret1_17 hret1_18
  obtain ⟨p3, p3R⟩ := bpostR hret3_16
  obtain ⟨p4, v4⟩ := epostV hret4_16
  refine hk _ _ (r1 .x10) ?_ ?_ ?_ ?_ ?_
  · rw [Tactic.rf_get_x2]
  · rw [Tactic.rf_get_x8, r8]
  · rw [Tactic.rf_get_x9]
  · exact ⟨by rw [Tactic.rf_get_x20]; exact k20, by rw [Tactic.rf_get_x21]; exact k21,
      by rw [Tactic.rf_get_x22]; exact k22, by rw [Tactic.rf_get_x23]; exact k23,
      by rw [Tactic.rf_get_x24]; exact k24, by rw [Tactic.rf_get_x25]; exact k25,
      by rw [Tactic.rf_get_x26]; exact k26, by rw [Tactic.rf_get_x27]; exact k27⟩
  · exact round_okF (k := 0) hW hlim h16 (by omega) G1 hret3_14 rfl hret3_17 hret3_15 p3 p3R hret4_14 rfl hret4_17
      hret4_15 p4 v4 rfl rfl (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq)
      (by aeq) (by aeq)

set_option rv_sym.heap true in
/-- **From label 82 with values** (pc 165): `x18 = 1`, `flushes_arith(1, true)` into `top - 648`, `from_elem` into
    the `Table` `1`, the copy. -/
theorem p82F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needF : Nat} (hnB : 928 + needB ≤ need) (hnF : 928 + needF ≤ need)
    (hfb : HoldsT env p L.flushesArith.idx needB (FlushesArithPartsT.PreT env) (BPostR env flA)
      FlushesArithPartsT.OutT AbortStop)
    (hfe : HoldsT env p L.fromElemGlobal.idx needF (Runtime.FromElemT.FromElemPreT env) (EPostV env) SretVecOut
      AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hk : ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      R .x18 = 1#64 → GF env top ret regs m B 2 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 211, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      GF env top ret regs m B 1 M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 165, ret, top⟩ :: rest, R, M⟩ := by
  intro R M B r2 r8 r9 hH hG
  have hlim : env.stackLimit.toNat + 928 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hG.1.1.2.1 hG.1.1.1.1
  obtain ⟨k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hG : True → GF env top ret regs m B 1 M := fun _ => hG
  rv_introT r2
  rv_symT hp stop [211] with [hL, hnB, hnF] using [hfb, hfe]
  · exact (hG trivial).1.1.2.2.1
  · exact (hG trivial).1.1.1.2.1
  obtain ⟨p3, p3R⟩ := bpostR hret1_16
  obtain ⟨p4, v4⟩ := epostV hret2_16
  refine hk _ _ B ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Tactic.rf_get_x2]
  · rw [Tactic.rf_get_x8, r8]
  · rw [Tactic.rf_get_x9, r9]
  · exact ⟨by rw [Tactic.rf_get_x20]; exact k20, by rw [Tactic.rf_get_x21]; exact k21,
      by rw [Tactic.rf_get_x22]; exact k22, by rw [Tactic.rf_get_x23]; exact k23,
      by rw [Tactic.rf_get_x24]; exact k24, by rw [Tactic.rf_get_x25]; exact k25,
      by rw [Tactic.rf_get_x26]; exact k26, by rw [Tactic.rf_get_x27]; exact k27⟩
  · rw [Tactic.rf_get_x18]
  · exact round_okF (k := 1) hW hlim h16 (by omega) (hG trivial) hret1_14 rfl hret1_17 hret1_15 p3 p3R hret2_14
      rfl hret2_17 hret2_15 p4 v4 rfl rfl (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq)
      (by aeq) (by aeq) (by aeq)

set_option rv_sym.heap true in
/-- **From label 105 with values** (pc 211): `flushes_set` into `top - 648`, `from_elem` into the `Table` `2`, the
    copy. -/
theorem p105F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needF : Nat} (hnB : 928 + needB ≤ need) (hnF : 928 + needF ≤ need)
    (hfb : HoldsT env p L.flushesSet.idx needB (FlushesSetT.PreT env) (BPostR env (flC Model.flushesSetRust))
      FlushesSetT.OutT AbortStop)
    (hfe : HoldsT env p L.fromElemGlobal.idx needF (Runtime.FromElemT.FromElemPreT env) (EPostV env) SretVecOut
      AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hk : ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      R .x18 = 1#64 → GF env top ret regs m B 3 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 251, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      R .x18 = 1#64 →
      GF env top ret regs m B 2 M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 211, ret, top⟩ :: rest, R, M⟩ := by
  intro R M B r2 r8 r9 hH r18 hG
  have hlim : env.stackLimit.toNat + 928 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hG.1.1.2.1 hG.1.1.1.1
  obtain ⟨k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hG : True → GF env top ret regs m B 2 M := fun _ => hG
  rv_introT r2
  rv_symT hp stop [251] with [hL, hnB, hnF] using [hfb, hfe]
  · exact (hG trivial).1.1.2.2.1
  · exact (hG trivial).1.1.1.2.1
  obtain ⟨p3, p3R⟩ := bpostR hret1_16
  obtain ⟨p4, v4⟩ := epostV hret2_16
  refine hk _ _ B ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Tactic.rf_get_x2]
  · rw [Tactic.rf_get_x8, r8]
  · rw [Tactic.rf_get_x9, r9]
  · exact ⟨by rw [Tactic.rf_get_x20]; exact k20, by rw [Tactic.rf_get_x21]; exact k21,
      by rw [Tactic.rf_get_x22]; exact k22, by rw [Tactic.rf_get_x23]; exact k23,
      by rw [Tactic.rf_get_x24]; exact k24, by rw [Tactic.rf_get_x25]; exact k25,
      by rw [Tactic.rf_get_x26]; exact k26, by rw [Tactic.rf_get_x27]; exact k27⟩
  · rw [Tactic.rf_get_x18, r18]
  · exact round_okF (k := 2) hW hlim h16 (by omega) (hG trivial) hret1_14 rfl hret1_17 hret1_15 p3 p3R hret2_14
      rfl hret2_17 hret2_15 p4 v4 rfl rfl (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq)
      (by aeq) (by aeq) (by aeq)

set_option rv_sym.heap true in
/-- **From label 125 with values** (pc 251): `flushes_deref` into `top - 648`, `from_elem` into the `Table` `3`, the
    copy. -/
theorem p125F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needF : Nat} (hnB : 928 + needB ≤ need) (hnF : 928 + needF ≤ need)
    (hfb : HoldsT env p L.flushesDeref.idx needB (FlushesDerefBaseT.PreT env) (BPostR env (flC Model.flushesDerefRust))
      FlushesDerefBaseT.OutT AbortStop)
    (hfe : HoldsT env p L.fromElemGlobal.idx needF (Runtime.FromElemT.FromElemPreT env) (EPostV env) SretVecOut
      AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hk : ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      R .x18 = 1#64 → GF env top ret regs m B 4 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 291, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      R .x18 = 1#64 →
      GF env top ret regs m B 3 M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 251, ret, top⟩ :: rest, R, M⟩ := by
  intro R M B r2 r8 r9 hH r18 hG
  have hlim : env.stackLimit.toNat + 928 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hG.1.1.2.1 hG.1.1.1.1
  obtain ⟨k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hG : True → GF env top ret regs m B 3 M := fun _ => hG
  rv_introT r2
  rv_symT hp stop [291] with [hL, hnB, hnF] using [hfb, hfe]
  · exact (hG trivial).1.1.2.2.1
  · exact (hG trivial).1.1.1.2.1
  obtain ⟨p3, p3R⟩ := bpostR hret1_16
  obtain ⟨p4, v4⟩ := epostV hret2_16
  refine hk _ _ B ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Tactic.rf_get_x2]
  · rw [Tactic.rf_get_x8, r8]
  · rw [Tactic.rf_get_x9, r9]
  · exact ⟨by rw [Tactic.rf_get_x20]; exact k20, by rw [Tactic.rf_get_x21]; exact k21,
      by rw [Tactic.rf_get_x22]; exact k22, by rw [Tactic.rf_get_x23]; exact k23,
      by rw [Tactic.rf_get_x24]; exact k24, by rw [Tactic.rf_get_x25]; exact k25,
      by rw [Tactic.rf_get_x26]; exact k26, by rw [Tactic.rf_get_x27]; exact k27⟩
  · rw [Tactic.rf_get_x18, r18]
  · exact round_okF (k := 3) hW hlim h16 (by omega) (hG trivial) hret1_14 rfl hret1_17 hret1_15 p3 p3R hret2_14
      rfl hret2_17 hret2_15 p4 v4 rfl rfl (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq)
      (by aeq) (by aeq) (by aeq)

set_option rv_sym.heap true in
/-- **From label 145 with values** (pc 291): `flushes_jump` into `top - 112`, `from_elem` into the `Table` at `top -
    648`, the copy. -/
theorem p145F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needF : Nat} (hnB : 928 + needB ≤ need) (hnF : 928 + needF ≤ need)
    (hfb : HoldsT env p L.flushesJump.idx needB (FlushesSetT.PreT env) (BPostR env (flC Model.flushesJumpRust))
      FlushesSetT.OutT AbortStop)
    (hfe : HoldsT env p L.fromElemGlobal.idx needF (Runtime.FromElemT.FromElemPreT env) (EPostV env) SretVecOut
      AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hk : ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      R .x18 = 1#64 → GF env top ret regs m B 4 M ∧ TB env B M (top + 18446744073709550968#64) ∧
        TV env B M (top + 18446744073709550968#64) (padOf 4) (flOf 4) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 331, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      R .x18 = 1#64 →
      GF env top ret regs m B 4 M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 291, ret, top⟩ :: rest, R, M⟩ := by
  intro R M B r2 r8 r9 hH r18 hG
  have hlim : env.stackLimit.toNat + 928 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hG.1.1.2.1 hG.1.1.1.1
  obtain ⟨k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hG : True → GF env top ret regs m B 4 M := fun _ => hG
  rv_introT r2
  rv_symT hp stop [331] with [hL, hnB, hnF] using [hfb, hfe]
  · exact (hG trivial).1.1.2.2.1
  · exact (hG trivial).1.1.1.2.1
  obtain ⟨p3, p3R⟩ := bpostR hret1_16
  obtain ⟨p4, v4⟩ := epostV hret2_16
  refine hk _ _ B ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Tactic.rf_get_x2]
  · rw [Tactic.rf_get_x8, r8]
  · rw [Tactic.rf_get_x9, r9]
  · exact ⟨by rw [Tactic.rf_get_x20]; exact k20, by rw [Tactic.rf_get_x21]; exact k21,
      by rw [Tactic.rf_get_x22]; exact k22, by rw [Tactic.rf_get_x23]; exact k23,
      by rw [Tactic.rf_get_x24]; exact k24, by rw [Tactic.rf_get_x25]; exact k25,
      by rw [Tactic.rf_get_x26]; exact k26, by rw [Tactic.rf_get_x27]; exact k27⟩
  · rw [Tactic.rf_get_x18, r18]
  · refine ⟨(round4_okF hW hlim h16 (hG trivial) hret1_14 rfl hret1_17 hret1_15 p3 p3R hret2_14 rfl hret2_17
      hret2_15 p4 v4 rfl rfl (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq)
      (by aeq)).1, (round4_ok hW hlim h16 (hG trivial).1 hret1_14 rfl hret1_17 hret1_15 p3 hret2_14 rfl hret2_17
      hret2_15 p4 (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq)
      (by aeq)).2, (round4_okF hW hlim h16 (hG trivial) hret1_14 rfl hret1_17 hret1_15 p3 p3R hret2_14 rfl hret2_17
      hret2_15 p4 v4 rfl rfl (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq)
      (by aeq)).2⟩

end Rv64mc.Proof.Layout.TablesT
