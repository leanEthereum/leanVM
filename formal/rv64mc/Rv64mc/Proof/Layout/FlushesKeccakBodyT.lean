/-
  Rv64mc.Proof.Layout.FlushesKeccakBodyT

  The inner loop's body of `flushes_keccak` (function 187), up to its calls of `memory_if` and `memory`. At the head
  (label 258, pc 517) of cell `k`: the registers `IRegs` (the two lane cursors into the frame's `keccak_cell_lanes`
  tables, the static table's cursor `D + 8k`), and `IMem`, `OMem` with the outer pass's flag at `top - 1216`.
  `pB1` runs the first `layout_limb` into `top - 176`; `pB2` the second into `top - 152` and the copy of both into
  the `values` array at `top - 224`; `pB3` the seven paths of the branch on the pass and the cell, to the `prod`
  feeding `memory_if` (pc 479) or the one feeding `memory` (pc 625).

  ## Main definitions

  * `IMem`, `IRegs`, `B1Cont`, `B2Cont`, `MCont`

  ## Main results

  * `IMem.call`, `pB1`, `pB2`, `pB3`
-/

import Rv64mc.Proof.Layout.FlushesKeccakBcT
import Rv64mc.Proof.Layout.LayoutLimbT

namespace Rv64mc.Proof.Layout.FlushesKeccakBodyT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.SavedT (MemOk Saved)
open Rv64mc.Proof.Layout.FormReprT (FormT FormsT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.FlushesKeccakBaseT
open Rv64mc.Proof.Layout.FlushesKeccakPushT (pnat)
open Rv64mc.Proof.Layout.FlushesKeccakBcT
open Rv64mc.Gen.Verifier.Layout.FlushesKeccak (Link tmpl)

variable {env : Env}

/-- **At the inner loop's head**: `OMem` and the outer pass's flag `J` at `top - 1216`. -/
def IMem (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (D J : Word) (M : MachineState) :
    Prop :=
  OMem env top ret regs m D M ∧ M.getMem (top + 18446744073709550400#64) = J

/-- The inner loop's registers at cell `k`: the stack pointer, `x9 = k`, the lane cursors `x8`, `x25`, the static
    cursor `x23 = D + 8k`, `x22 = 13`, `x27 = top - 200`. -/
def IRegs (top D : Word) (k : Nat) (R : Reg → Word) : Prop :=
  R .x2 = top + 18446744073709550368#64 ∧ R .x9 = BitVec.ofNat 64 k ∧ R .x23 = D + BitVec.ofNat 64 (8 * k) ∧
    R .x27 = top + 18446744073709551416#64 ∧ (R .x8).toNat = top.toNat - 720 + 32 * k ∧
    (R .x25).toNat = top.toNat - 1136 + 32 * k

/-- **A call writing only the frame from `top - 1152` up to the saved words** (and fresh memory) keeps `IMem`. -/
theorem IMem.call {m M M' : MachineState} {top ret D J : Word} {regs : Reg → Word} {out : Word → Prop}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (h : IMem env top ret regs m D J M) (hf : env.Frame (top + 18446744073709550368#64) out M M')
    (ho : ∀ x, out x → top.toNat - 1152 ≤ x.toNat ∧ x.toNat < top.toNat - 104) (hst : env.Static M')
    (hc : M'.code = M.code) :
    IMem env top ret regs m D J M' ∧ (∀ x : Word, top.toNat - 1248 ≤ x.toNat → x.toNat < top.toNat - 1152 →
      M'.getMem x = M.getMem x) ∧
      (∀ x : Word, top.toNat - 1248 ≤ x.toNat → ¬ out x → M'.getMem x = M.getMem x) := by
  have htl := hW.top_le
  obtain ⟨⟨hF, hs, hd⟩, hj⟩ := h
  obtain ⟨F', k⟩ := FK.call hW hlim h16 hF hf ho hst hc
  have q := fun c k (hc : (c : Word).toNat + k = 2 ^ 64) (hk : k ≤ 1248) => top_sub (top := top) hc (by omega)
  have hlay := env.layout
  have hx := hF.1.1.2.1
  have n1 := hf.2.1
  refine ⟨⟨⟨F', ?_, ?_⟩, ?_⟩, k, fun x l1 l2 => fkeep hf (.inr (by rw [q _ 1248 rfl (by omega)]; omega))
    (.inr (by omega)) (fun e => by rw [e] at l1; omega) l2⟩
  · rw [k _ (by rw [q _ 1232 rfl (by omega)]; omega) (by rw [q _ 1232 rfl (by omega)]; omega)]; exact hs
  · rw [k _ (by rw [q _ 1224 rfl (by omega)]; omega) (by rw [q _ 1224 rfl (by omega)]; omega)]; exact hd
  · rw [k _ (by rw [q _ 1216 rfl (by omega)]; omega) (by rw [q _ 1216 rfl (by omega)]; omega)]; exact hj

/-- `layout_limb`'s postcondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def LPost (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  SumArr3T.PostT env regs m r' m'

/-- `layout_limb`'s writes, for `sret` at `a`. -/
theorem ll_out {R : Reg → Word} {M : MachineState} {a x : Word} (hr : R .x10 = a) (hx : SumArr3T.OutT R M x) :
    a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 24 := by
  unfold SumArr3T.OutT InRange at hx; rw [hr] at hx; exact hx

/-- What follows the first `layout_limb` (label 270, pc 541): `IRegs`, `IMem`, a `Form` at `top - 176`. -/
def B1Cont (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (D J : Word) (k : Nat) : Prop :=
  ∀ R M, IRegs top D k R → R .x22 = 13#64 → IMem env top ret regs m D J M →
    FormT env M (top + 18446744073709551440#64) →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 541, ret, top⟩ :: rest, R, M⟩

set_option rv_sym.heap true in
/-- **The first `layout_limb`** (labels 258 to 269), into `top - 176`. -/
theorem pB1 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needL : Nat} (hnL : 1248 + needL ≤ need)
    (hll : HoldsT env p L.layoutLimb.idx needL (LayoutLimbT.PreT env) (LPost env) SumArr3T.OutT AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {D J : Word} {k : Nat} (hk13 : k < 13) (hk : B1Cont env p i Q ret top rest regs m D J k) :
    ∀ R M, IRegs top D k R → R .x22 = 13#64 → IMem env top ret regs m D J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 517, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR r22 hI
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hI.1.1.1.2.1 hI.1.1.1.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨r2, r9, r23, r27, r8, r25⟩ := hR
  have w1 : (R .x8 + 18446744073709551608#64).toNat = top.toNat - 728 + 32 * k := by
    rw [BitVec.toNat_add, r8]; simp only [BitVec.toNat_ofNat]; omega
  have w2 : (R .x25 + 18446744073709551608#64).toNat = top.toNat - 1144 + 32 * k := by
    rw [BitVec.toNat_add, r25]; simp only [BitVec.toNat_ofNat]; omega
  have w3 : (R .x25 + 18446744073709551600#64).toNat = top.toNat - 1152 + 32 * k := by
    rw [BitVec.toNat_add, r25]; simp only [BitVec.toNat_ofNat]; omega
  have w4 : (R .x8 + 18446744073709551600#64).toNat = top.toNat - 736 + 32 * k := by
    rw [BitVec.toNat_add, r8]; simp only [BitVec.toNat_ofNat]; omega
  replace hI : True → IMem env top ret regs m D J M := fun _ => hI
  have hR' := And.intro r2 (And.intro r9 (And.intro r23 r27))
  rv_introT hR'
  rv_symT hp stop [541] with [hL, hnL] using [hll]
  · exact (hI trivial).1.1.1.2.2.1
  · exact (hI trivial).1.1.1.1.2.1
  have e176 := top_sub (top := top) (c := 18446744073709551440#64) (k := 176) rfl (by omega)
  obtain ⟨I1, -, -⟩ := IMem.call hW hlim h16 (hI trivial) hret1_14
    (fun x hx => by have := ll_out (a := top + 18446744073709551440#64) rfl hx; omega) hret1_15 hret1_17
  exact hk _ _ ⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x9], by rw [Tactic.rf_get_x23],
    by rw [Tactic.rf_get_x27], by rw [Tactic.rf_get_x8]; exact r8, by rw [Tactic.rf_get_x25]; exact r25⟩
    (by rw [Tactic.rf_get_x22]; exact r22) I1
    (by unfold LPost SumArr3T.PostT at hret1_16; exact hret1_16.1)

/-- **A store into the frame from `top - 1152` up to the saved words** keeps `IMem`. -/
theorem IMem.store {m M : MachineState} {top ret D J a v : Word} {regs : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (h : IMem env top ret regs m D J M)
    (h1 : top.toNat - 1152 ≤ a.toNat) (h2 : a.toNat + 104 + 8 ≤ top.toNat) :
    IMem env top ret regs m D J (M.setMem a v) := by
  have h0 : top.toNat - 1248 ≤ a.toNat := Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h1
  have htl := hW.top_le
  obtain ⟨⟨hF, hs, hd⟩, hj⟩ := h
  have q := fun c k (hc : (c : Word).toNat + k = 2 ^ 64) (hk : k ≤ 1248) => top_sub (top := top) hc (by omega)
  refine ⟨⟨FK.store (a := a) (v := v) hW hlim h16 hF h0 h2 (.inr h1), ?_, ?_⟩, ?_⟩
  · rw [get_ne (by rw [q _ 1232 rfl (by omega)]; omega)]; exact hs
  · rw [get_ne (by rw [q _ 1224 rfl (by omega)]; omega)]; exact hd
  · rw [get_ne (by rw [q _ 1216 rfl (by omega)]; omega)]; exact hj

/-- The copy of the two `layout_limb` results into `values` (instructions 282 to 293): `M` before the second
    `layout_limb`, `M1` after it. -/
def cpv (M1 M : MachineState) (top : Word) : MachineState :=
  (((((M1.setMem (top + 18446744073709551400#64) (M.getMem (top + 18446744073709551448#64))).setMem
    (top + 18446744073709551408#64) (M.getMem (top + 18446744073709551456#64))).setMem
    (top + 18446744073709551416#64) (M1.getMem (top + 18446744073709551464#64))).setMem
    (top + 18446744073709551424#64) (M1.getMem (top + 18446744073709551472#64))).setMem
    (top + 18446744073709551432#64) (M1.getMem (top + 18446744073709551480#64))).setMem
    (top + 18446744073709551392#64) (M.getMem (top + 18446744073709551440#64))

/-- The two `Form`s of `values`, at `top - 224` and `top - 200`. -/
def VMem (env : Env) (top : Word) (M : MachineState) : Prop :=
  FormT env M (top + 18446744073709551392#64) ∧ FormT env M (top + 18446744073709551416#64)

/-- What follows the copy into `values` (label 294, pc 589): `IRegs`, `IMem`, `VMem`. -/
def B2Cont (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (D J : Word) (k : Nat) : Prop :=
  ∀ R M, IRegs top D k R → R .x22 = 13#64 → IMem env top ret regs m D J M → VMem env top M →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 589, ret, top⟩ :: rest, R, M⟩

/-- **The copy into `values`**, after the second `layout_limb`: `IMem` and `VMem`. -/
theorem cpv_ok {m M M1 : MachineState} {top ret D J : Word} {regs R' r1 : Reg → Word}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hI : IMem env top ret regs m D J M) (hF1 : FormT env M (top + 18446744073709551440#64))
    (hf : env.Frame (top + 18446744073709550368#64) (SumArr3T.OutT R' M) M M1)
    (hpost : LPost env R' M r1 M1) (hst : env.Static M1) (hc : M1.code = M.code)
    (r10 : R' .x10 = top + 18446744073709551464#64 := by rfl) :
    IMem env top ret regs m D J (cpv M1 M top) ∧ VMem env top (cpv M1 M top) := by
  have hlay := env.layout
  have htl := hW.top_le
  have q := fun c k (hc : (c : Word).toNat + k = 2 ^ 64) (hk : k ≤ 1248) => top_sub (top := top) hc (by omega)
  have a224 := q 18446744073709551392#64 224 rfl (by omega)
  have a216 := q 18446744073709551400#64 216 rfl (by omega)
  have a208 := q 18446744073709551408#64 208 rfl (by omega)
  have a200 := q 18446744073709551416#64 200 rfl (by omega)
  have a192 := q 18446744073709551424#64 192 rfl (by omega)
  have a184 := q 18446744073709551432#64 184 rfl (by omega)
  have a176 := q 18446744073709551440#64 176 rfl (by omega)
  have a152 := q 18446744073709551464#64 152 rfl (by omega)
  obtain ⟨I1, -, k1⟩ := IMem.call hW hlim h16 hI hf
    (fun x hx => by have := ll_out (a := top + 18446744073709551464#64) r10 hx; omega) hst hc
  unfold LPost SumArr3T.PostT at hpost
  rw [r10] at hpost
  have hF2 := hpost.1
  have hx := I1.1.1.1.1.2.1
  have hnM := hf.1
  have hn1 := hf.2.1
  have kc : ∀ x : Word, (x.toNat < top.toNat - 224 ∨ top.toNat - 176 ≤ x.toNat) →
      (cpv M1 M top).getMem x = M1.getMem x := fun x hx => by unfold cpv; repeat rw [get_ne (by omega)]
  have hn : env.next (cpv M1 M top) = env.next M1 := kc _ (.inl (by omega))
  have ko : ∀ x : Word, x.toNat < (env.next M).toNat → M1.getMem x = M.getMem x := fun x hx' =>
    fkeep hf (.inl (by omega)) (.inl hx') (fun e => by rw [e] at hx'; omega) fun h => by
      have := ll_out (a := top + 18446744073709551464#64) r10 h; omega
  have e1 : top + 18446744073709551392#64 + 8#64 = top + 18446744073709551400#64 := by rw [BitVec.add_assoc]; rfl
  have e2 : top + 18446744073709551440#64 + 8#64 = top + 18446744073709551448#64 := by rw [BitVec.add_assoc]; rfl
  have e3 : top + 18446744073709551392#64 + 16#64 = top + 18446744073709551408#64 := by rw [BitVec.add_assoc]; rfl
  have e4 : top + 18446744073709551440#64 + 16#64 = top + 18446744073709551456#64 := by rw [BitVec.add_assoc]; rfl
  have e5 : top + 18446744073709551416#64 + 8#64 = top + 18446744073709551424#64 := by rw [BitVec.add_assoc]; rfl
  have e6 : top + 18446744073709551464#64 + 8#64 = top + 18446744073709551472#64 := by rw [BitVec.add_assoc]; rfl
  have e7 : top + 18446744073709551416#64 + 16#64 = top + 18446744073709551432#64 := by rw [BitVec.add_assoc]; rfl
  have e8 : top + 18446744073709551464#64 + 16#64 = top + 18446744073709551480#64 := by rw [BitVec.add_assoc]; rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold cpv
    repeat refine IMem.store hW hlim h16 ?_ (by omega) (by omega)
    exact I1
  · have hb := hF1.foot
    refine (StateDerivedT.FormT.move hF1 (by rw [hn]; omega) (.inr ⟨by omega, by omega⟩) (by omega) ?_ ?_ ?_
      fun x l1 l2 => ?_).1
    · unfold cpv; rw [MachineState.getMem_setMem_eq]
    · rw [e1, e2]; unfold cpv; (repeat rw [get_ne (by omega)]); rw [MachineState.getMem_setMem_eq]
    · rw [e3, e4]; unfold cpv; (repeat rw [get_ne (by omega)]); rw [MachineState.getMem_setMem_eq]
    · rw [kc x (.inl (by rcases hb with h | ⟨-, h, -⟩ <;> omega)),
        ko x (by rcases hb with h | ⟨-, h, -⟩ <;> omega)]
  · have hb := hF2.foot
    refine (StateDerivedT.FormT.move hF2 (by rw [hn]) (.inr ⟨by omega, by omega⟩) (by omega) ?_ ?_ ?_
      fun x l1 l2 => ?_).1
    · unfold cpv; (repeat rw [get_ne (by omega)]); rw [MachineState.getMem_setMem_eq]
    · rw [e5, e6]; unfold cpv; (repeat rw [get_ne (by omega)]); rw [MachineState.getMem_setMem_eq]
    · rw [e7, e8]; unfold cpv; (repeat rw [get_ne (by omega)]); rw [MachineState.getMem_setMem_eq]
    · rw [kc x (.inl (by rcases hb with h | ⟨-, h, -⟩ <;> omega))]

set_option rv_sym.heap true in
/-- **The second `layout_limb`** (labels 270 to 293), into `top - 152`, and both results copied into `values`. -/
theorem pB2 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needL : Nat} (hnL : 1248 + needL ≤ need)
    (hll : HoldsT env p L.layoutLimb.idx needL (LayoutLimbT.PreT env) (LPost env) SumArr3T.OutT AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {D J : Word} {k : Nat} (hk13 : k < 13) (hk : B2Cont env p i Q ret top rest regs m D J k) :
    B1Cont env p i Q ret top rest regs m D J k := by
  intro R M hR r22 hI hF1
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hI.1.1.1.2.1 hI.1.1.1.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨r2, r9, r23, r27, r8, r25⟩ := hR
  have w1 : (R .x8 + 8#64).toNat = top.toNat - 712 + 32 * k := by
    rw [BitVec.toNat_add, r8]; simp only [BitVec.toNat_ofNat]; omega
  have w2 : (R .x25 + 8#64).toNat = top.toNat - 1128 + 32 * k := by
    rw [BitVec.toNat_add, r25]; simp only [BitVec.toNat_ofNat]; omega
  replace hI : True → IMem env top ret regs m D J M := fun _ => hI
  replace hF1 : True → FormT env M (top + 18446744073709551440#64) := fun _ => hF1
  have hR' := And.intro r2 (And.intro r9 (And.intro r23 r27))
  rv_introT hR'
  rv_symT hp stop [589] with [hL, hnL] using [hll]
  · exact (hI trivial).1.1.1.2.2.1
  · exact (hI trivial).1.1.1.1.2.1
  exact hk _ _ ⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x9], by rw [Tactic.rf_get_x23],
    by rw [Tactic.rf_get_x27], by rw [Tactic.rf_get_x8]; exact r8, by rw [Tactic.rf_get_x25]; exact r25⟩
    (by rw [Tactic.rf_get_x22]; exact r22)
    (cpv_ok hW hlim h16 (hI trivial) (hF1 trivial) hret1_14 hret1_16 hret1_15 hret1_17).1
    (cpv_ok hW hlim h16 (hI trivial) (hF1 trivial) hret1_14 hret1_16 hret1_15 hret1_17).2

/-- What follows the branch (pc 479, `prod` and `memory_if`; pc 625, `prod` and `memory`, with `E`: `x22 = 13`,
    `x10 = top - 152`):
    `IRegs`, `IMem`, `VMem`. -/
def MCont (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (D J : Word) (k pc : Nat)
    (E : (Reg → Word) → Prop) :
    Prop :=
  ∀ R M, IRegs top D k R → E R → IMem env top ret regs m D J M → VMem env top M →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩

set_option rv_sym.heap true in
/-- **The branch** on the pass and the cell (labels 294 to 337), to `memory_if`'s `prod` (pc 479) or `memory`'s
    (pc 625); the first pass's first four cells read the static table at `D + 8k`. -/
theorem pB3 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hD : DataRef.InData env [(L.d_c32_b0e6f25f, Gen.Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words)])
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + 1248 ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {J : Word} {k : Nat} (hk13 : k < 13)
    (hMI : MCont env p i Q ret top rest regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) J k 479 fun _ => True)
    (hM : MCont env p i Q ret top rest regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) J k 625
      fun R => R .x22 = 13#64 ∧ R .x10 = top + 18446744073709551464#64) :
    B2Cont env p i Q ret top rest regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) J k := by
  intro R M hR r22 hI hV
  have hWM : Windows env top M := hW.after hI.1.1.1.2.1 hI.1.1.1.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨r2, r9, r23, r27, r8, r25⟩ := id hR
  replace hI : True → IMem env top ret regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) J M := fun _ => hI
  replace hV : True → VMem env top M := fun _ => hV
  have hR' := And.intro r2 (And.intro r9 r23)
  rv_introT hR'
  rv_symT hp stop [479, 625] through *
  all_goals first
    | exact hM _ _ ⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x9], by rw [Tactic.rf_get_x23],
        by rw [Tactic.rf_get_x27]; exact r27, by rw [Tactic.rf_get_x8]; exact r8,
        by rw [Tactic.rf_get_x25]; exact r25⟩
        ⟨by rw [Tactic.rf_get_x22]; exact r22, by rw [Tactic.rf_get_x10]⟩ (hI trivial) (hV trivial)
    | exact hMI _ _ ⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x9], by rw [Tactic.rf_get_x23],
        by rw [Tactic.rf_get_x27]; exact r27, by rw [Tactic.rf_get_x8]; exact r8,
        by rw [Tactic.rf_get_x25]; exact r25⟩
        trivial (hI trivial) (hV trivial)
    | have hk4 : k < 4 := by
        have := BitVec.lt_def.1 hc; simp only [BitVec.toNat_ofNat] at this; omega
      have := hWM.data_ok _ (hD _ (List.mem_singleton_self _) k (by
        simp only [Gen.Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words, List.length_cons, List.length_nil]
        omega))
      first | exact this.1 | exact this.2

end Rv64mc.Proof.Layout.FlushesKeccakBodyT
