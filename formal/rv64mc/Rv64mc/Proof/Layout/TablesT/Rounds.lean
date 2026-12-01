/-
  Rv64mc.Proof.Layout.TablesT.Rounds

  The five rounds of `tables` (function 175) that build the frame `Table`s after the first, each a part from its label
  to the next round's: `p55` (`alloc(480)` into `B`, `flushes_arith`, `from_elem`, the copy), `p82` (`flushes_arith`
  again, with `x18 = 1`), `p105` (`flushes_set`), `p125` (`flushes_deref`), and `p145` (`flushes_jump` into
  `top - 112`, the `Table` at `top - 648`). Each closes with `TablesT.Mid.round_ok` (`round4_ok`).

  ## Main results

  * `p55`, `p82`, `p105`, `p125`, `p145`
-/

import Rv64mc.Proof.Layout.TablesT.Mid
import Rv64mc.Proof.Layout.FlushesArithPartsT
import Rv64mc.Proof.Layout.FlushesDerefBaseT

namespace Rv64mc.Proof.Layout.TablesT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Layout.TablesBaseT
open Rv64mc.Gen.Verifier.Layout.Tables (Link tmpl)

variable {env : Env}

/-- Two words `top + c + k` and `top + d` with `c + k = d`. -/
local macro "aeq" : tactic => `(tactic| (rw [BitVec.add_assoc]; rfl))

set_option rv_sym.heap true in
/-- **From label 55** (pc 111): `alloc(480)` into `B`, `flushes_arith` into `top - 648`, `from_elem` into the
    `Table` `0`, the copy. -/
theorem p55 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needB needF needP : Nat} (hnA : 928 + needA ≤ need) (hnB : 928 + needB ≤ need)
    (hnF : 928 + needF ≤ need) (hnP : 928 + needP ≤ need)
    (halloc : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hfa : HoldsT env p L.flushesArith.idx needB (FlushesArithPartsT.PreT env) (BPost env) FlushesArithPartsT.OutT
      AbortStop)
    (hfe : HoldsT env p L.fromElemGlobal.idx needF (Runtime.FromElemT.FromElemPreT env) (EPost env) SretVecOut
      AbortStop)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hk : ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      G env top ret regs m B 1 M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 165, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → Hi regs R →
      H29 env top ret regs m N M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 111, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N r2 r8 hH hI
  have hlim : env.stackLimit.toNat + 928 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hI.1.2.1 hI.1.1.1
  obtain ⟨k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hI : True → H29 env top ret regs m N M := fun _ => hI
  rv_introT r2
  rv_symT hp stop [165] with [hL, hnA, hnB, hnF, hnP] using [halloc, hfa, hfe, hpanic]
  · exact (hI trivial).1.2.2.1
  · exact (hI trivial).1.1.2.1
  have G1 := al_ok hW hlim h16 (hI trivial) hret1_14 hret1_15 hret1_19 hret1_16 hret1_17 hret1_18
  refine hk _ _ (r1 .x10) ?_ ?_ ?_ ?_ ?_
  · rw [Tactic.rf_get_x2]
  · rw [Tactic.rf_get_x8, r8]
  · rw [Tactic.rf_get_x9]
  · exact ⟨by rw [Tactic.rf_get_x20]; exact k20, by rw [Tactic.rf_get_x21]; exact k21,
      by rw [Tactic.rf_get_x22]; exact k22, by rw [Tactic.rf_get_x23]; exact k23,
      by rw [Tactic.rf_get_x24]; exact k24, by rw [Tactic.rf_get_x25]; exact k25,
      by rw [Tactic.rf_get_x26]; exact k26, by rw [Tactic.rf_get_x27]; exact k27⟩
  · exact round_ok (k := 0) hW hlim h16 (by omega) G1 hret3_14 rfl hret3_17 hret3_15 hret3_16 hret4_14 rfl hret4_17
      hret4_15 hret4_16 (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq)
      (by aeq)

set_option rv_sym.heap true in
/-- **From label 82** (pc 165): `x18 = 1`, `flushes_arith` into `top - 648`, `from_elem` into the `Table` `1`, the
    copy. -/
theorem p82 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needF : Nat} (hnB : 928 + needB ≤ need) (hnF : 928 + needF ≤ need)
    (hfb : HoldsT env p L.flushesArith.idx needB (FlushesArithPartsT.PreT env) (BPost env) FlushesArithPartsT.OutT
      AbortStop)
    (hfe : HoldsT env p L.fromElemGlobal.idx needF (Runtime.FromElemT.FromElemPreT env) (EPost env) SretVecOut
      AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hk : ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      R .x18 = 1#64 → G env top ret regs m B 2 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 211, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      G env top ret regs m B 1 M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 165, ret, top⟩ :: rest, R, M⟩ := by
  intro R M B r2 r8 r9 hH hG
  have hlim : env.stackLimit.toNat + 928 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hG.1.2.1 hG.1.1.1
  obtain ⟨k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hG : True → G env top ret regs m B 1 M := fun _ => hG
  rv_introT r2
  rv_symT hp stop [211] with [hL, hnB, hnF] using [hfb, hfe]
  · exact (hG trivial).1.2.2.1
  · exact (hG trivial).1.1.2.1
  refine hk _ _ B ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Tactic.rf_get_x2]
  · rw [Tactic.rf_get_x8, r8]
  · rw [Tactic.rf_get_x9, r9]
  · exact ⟨by rw [Tactic.rf_get_x20]; exact k20, by rw [Tactic.rf_get_x21]; exact k21,
      by rw [Tactic.rf_get_x22]; exact k22, by rw [Tactic.rf_get_x23]; exact k23,
      by rw [Tactic.rf_get_x24]; exact k24, by rw [Tactic.rf_get_x25]; exact k25,
      by rw [Tactic.rf_get_x26]; exact k26, by rw [Tactic.rf_get_x27]; exact k27⟩
  · rw [Tactic.rf_get_x18]
  · exact round_ok (k := 1) hW hlim h16 (by omega) (hG trivial) hret1_14 rfl hret1_17 hret1_15 hret1_16 hret2_14 rfl
      hret2_17 hret2_15 hret2_16 (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq)
      (by aeq) (by aeq)

set_option rv_sym.heap true in
/-- **From label 105** (pc 211): `flushes_set` into `top - 648`, `from_elem` into the `Table` `2`, the copy. -/
theorem p105 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needF : Nat} (hnB : 928 + needB ≤ need) (hnF : 928 + needF ≤ need)
    (hfb : HoldsT env p L.flushesSet.idx needB (FlushesSetT.PreT env) (BPost env) FlushesSetT.OutT AbortStop)
    (hfe : HoldsT env p L.fromElemGlobal.idx needF (Runtime.FromElemT.FromElemPreT env) (EPost env) SretVecOut
      AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hk : ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      R .x18 = 1#64 → G env top ret regs m B 3 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 251, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      R .x18 = 1#64 → G env top ret regs m B 2 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 211, ret, top⟩ :: rest, R, M⟩ := by
  intro R M B r2 r8 r9 hH r18 hG
  have hlim : env.stackLimit.toNat + 928 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hG.1.2.1 hG.1.1.1
  obtain ⟨k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hG : True → G env top ret regs m B 2 M := fun _ => hG
  rv_introT r2
  rv_symT hp stop [251] with [hL, hnB, hnF] using [hfb, hfe]
  · exact (hG trivial).1.2.2.1
  · exact (hG trivial).1.1.2.1
  refine hk _ _ B ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Tactic.rf_get_x2]
  · rw [Tactic.rf_get_x8, r8]
  · rw [Tactic.rf_get_x9, r9]
  · exact ⟨by rw [Tactic.rf_get_x20]; exact k20, by rw [Tactic.rf_get_x21]; exact k21,
      by rw [Tactic.rf_get_x22]; exact k22, by rw [Tactic.rf_get_x23]; exact k23,
      by rw [Tactic.rf_get_x24]; exact k24, by rw [Tactic.rf_get_x25]; exact k25,
      by rw [Tactic.rf_get_x26]; exact k26, by rw [Tactic.rf_get_x27]; exact k27⟩
  · rw [Tactic.rf_get_x18, r18]
  · exact round_ok (k := 2) hW hlim h16 (by omega) (hG trivial) hret1_14 rfl hret1_17 hret1_15 hret1_16 hret2_14 rfl
      hret2_17 hret2_15 hret2_16 (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq)
      (by aeq) (by aeq)

set_option rv_sym.heap true in
/-- **From label 125** (pc 251): `flushes_deref` into `top - 648`, `from_elem` into the `Table` `3`, the copy. -/
theorem p125 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needF : Nat} (hnB : 928 + needB ≤ need) (hnF : 928 + needF ≤ need)
    (hfb : HoldsT env p L.flushesDeref.idx needB (FlushesDerefBaseT.PreT env) (BPost env) FlushesDerefBaseT.OutT
      AbortStop)
    (hfe : HoldsT env p L.fromElemGlobal.idx needF (Runtime.FromElemT.FromElemPreT env) (EPost env) SretVecOut
      AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hk : ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      R .x18 = 1#64 → G env top ret regs m B 4 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 291, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      R .x18 = 1#64 → G env top ret regs m B 3 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 251, ret, top⟩ :: rest, R, M⟩ := by
  intro R M B r2 r8 r9 hH r18 hG
  have hlim : env.stackLimit.toNat + 928 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hG.1.2.1 hG.1.1.1
  obtain ⟨k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hG : True → G env top ret regs m B 3 M := fun _ => hG
  rv_introT r2
  rv_symT hp stop [291] with [hL, hnB, hnF] using [hfb, hfe]
  · exact (hG trivial).1.2.2.1
  · exact (hG trivial).1.1.2.1
  refine hk _ _ B ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Tactic.rf_get_x2]
  · rw [Tactic.rf_get_x8, r8]
  · rw [Tactic.rf_get_x9, r9]
  · exact ⟨by rw [Tactic.rf_get_x20]; exact k20, by rw [Tactic.rf_get_x21]; exact k21,
      by rw [Tactic.rf_get_x22]; exact k22, by rw [Tactic.rf_get_x23]; exact k23,
      by rw [Tactic.rf_get_x24]; exact k24, by rw [Tactic.rf_get_x25]; exact k25,
      by rw [Tactic.rf_get_x26]; exact k26, by rw [Tactic.rf_get_x27]; exact k27⟩
  · rw [Tactic.rf_get_x18, r18]
  · exact round_ok (k := 3) hW hlim h16 (by omega) (hG trivial) hret1_14 rfl hret1_17 hret1_15 hret1_16 hret2_14 rfl
      hret2_17 hret2_15 hret2_16 (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq)
      (by aeq) (by aeq)

set_option rv_sym.heap true in
/-- **From label 145** (pc 291): `flushes_jump` into `top - 112`, `from_elem` into the `Table` at `top - 648`, the
    copy. -/
theorem p145 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needF : Nat} (hnB : 928 + needB ≤ need) (hnF : 928 + needF ≤ need)
    (hfb : HoldsT env p L.flushesJump.idx needB (FlushesSetT.PreT env) (BPost env) FlushesSetT.OutT AbortStop)
    (hfe : HoldsT env p L.fromElemGlobal.idx needF (Runtime.FromElemT.FromElemPreT env) (EPost env) SretVecOut
      AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hk : ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      R .x18 = 1#64 → G env top ret regs m B 4 M ∧ TB env B M (top + 18446744073709550968#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 331, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M B, R .x2 = top + 18446744073709550688#64 → R .x8 = regs .x10 → R .x9 = B → Hi regs R →
      R .x18 = 1#64 → G env top ret regs m B 4 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 291, ret, top⟩ :: rest, R, M⟩ := by
  intro R M B r2 r8 r9 hH r18 hG
  have hlim : env.stackLimit.toNat + 928 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hG.1.2.1 hG.1.1.1
  obtain ⟨k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hG : True → G env top ret regs m B 4 M := fun _ => hG
  rv_introT r2
  rv_symT hp stop [331] with [hL, hnB, hnF] using [hfb, hfe]
  · exact (hG trivial).1.2.2.1
  · exact (hG trivial).1.1.2.1
  refine hk _ _ B ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Tactic.rf_get_x2]
  · rw [Tactic.rf_get_x8, r8]
  · rw [Tactic.rf_get_x9, r9]
  · exact ⟨by rw [Tactic.rf_get_x20]; exact k20, by rw [Tactic.rf_get_x21]; exact k21,
      by rw [Tactic.rf_get_x22]; exact k22, by rw [Tactic.rf_get_x23]; exact k23,
      by rw [Tactic.rf_get_x24]; exact k24, by rw [Tactic.rf_get_x25]; exact k25,
      by rw [Tactic.rf_get_x26]; exact k26, by rw [Tactic.rf_get_x27]; exact k27⟩
  · rw [Tactic.rf_get_x18, r18]
  · exact round4_ok hW hlim h16 (hG trivial) hret1_14 rfl hret1_17 hret1_15 hret1_16 hret2_14 rfl hret2_17 hret2_15
      hret2_16 (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq) (by aeq)

end Rv64mc.Proof.Layout.TablesT
