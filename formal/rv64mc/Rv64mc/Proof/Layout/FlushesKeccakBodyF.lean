/-
  Rv64mc.Proof.Layout.FlushesKeccakBodyF

  The inner loop's body of `flushes_keccak` (function 187) with values, up to the branch: `FlushesKeccakBodyT`'s
  `pB1` and `pB2` re-run with `layout_limb`'s functional contract (`LLPre`, `LLPost`). At the head of cell `k` of pass
  `j` (`IMemF`, `IRegsF`): `self` holds `flC j k`, the frame holds the tables and the passes' words (`FD`), the side
  word at `top - 1208` is `j`, and the registers hold pass `j`'s lanes' base, flag column and `missing`. The two
  `layout_limb`s read their lanes from the tables (`limb_valA`, `limb_valB`) and compute `limbA j k`, `limbB j k`, which
  the copy into `values` moves to `top - 224` and `top - 200` (`VMemF`).

  ## Main definitions

  * `IMemF`, `IRegsF`, `LLPre`, `LLPost`, `VMemF`, `B1ContF`, `B2ContF`

  ## Main results

  * `tag_of`, `limb_valA`, `limb_valB`, `ll_pre`, `IMemF.call`, `pB1F`, `pB2F`
-/

import Rv64mc.Proof.Layout.FlushesKeccakBcF

namespace Rv64mc.Proof.Layout.FlushesKeccakBodyF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.SavedT (MemOk Saved)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.FormInKeep (KeepsIn formIn_move)
open Rv64mc.Proof.Layout.LayoutLimbF (formIn_lo optW limbV)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.FlushesInBuild (FlIn keep_call formIn_call formIn_keep')
open Rv64mc.Proof.Layout.FlushesKeccakBaseT
open Rv64mc.Proof.Layout.FlushesKeccakBcT
open Rv64mc.Proof.Layout.FlushesKeccakBodyT
open Rv64mc.Proof.Layout.FlushesKeccakVals
open Rv64mc.Proof.Layout.KeccakCellLanesW (OptUsizeAt LanesAt)
open Rv64mc.Gen.Verifier.Layout.FlushesKeccak (Link tmpl)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-- **At the inner loop's head, with values**: `IMem`, the side word `j` at `top - 1208`, `self` holding `flC j k`,
    the frame's data. -/
def IMemF (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (D : Word) (j k : Nat)
    (M : MachineState) : Prop :=
  IMem env top ret regs m D (BitVec.ofNat 64 j) M ∧ M.getMem (top + 18446744073709550408#64) = BitVec.ofNat 64 j ∧
    SelfIn env top M (flC j k) ∧ FD M top

/-- The inner loop's registers at cell `k` of pass `j`: `IRegs`, the lanes' base `x24`, the flag column `x18`, the
    `missing` `(x19, x20)`, the counter's base `x26`. -/
def IRegsF (top D : Word) (j k : Nat) (R : Reg → Word) : Prop :=
  IRegs top D k R ∧ R .x24 = BitVec.ofNat 64 (lanesOf j) ∧ R .x18 = BitVec.ofNat 64 (flagOf j) ∧
    optW (R .x19) (R .x20) = missOf j ∧ (R .x19 = 0#64 ∨ R .x19 = 1#64) ∧ R .x26 = BitVec.ofNat 64 (13 * j + 65)

/-- An `Option<usize>`'s tag is `0` or `1`. -/
theorem tag_of {M : MachineState} {a : Word} {o : Option Nat} (h : OptUsizeAt M a o) :
    M.getMem a = 0#64 ∨ M.getMem a = 1#64 := by
  cases o with
  | none => exact .inl h
  | some v => exact .inr h.1

/-- A word read through an address equal as a number. -/
theorem get_eq {M : MachineState} {a b : Word} (h : a.toNat = b.toNat) : M.getMem a = M.getMem b := by
  rw [BitVec.eq_of_toNat_eq h]

/-- **The first `layout_limb`'s value**, from the tables' first lanes of cell `k`. -/
theorem limb_valA {M : MachineState} {top : Word} {j k : Nat} {r : Reg → Word} (hD : FD M top) (hk : k < 13)
    (r11 : r .x11 = M.getMem (top + 18446744073709550464#64 + BitVec.ofNat 64 (32 * k)))
    (r12 : r .x12 = M.getMem (top + 18446744073709550464#64 + BitVec.ofNat 64 (32 * k) + 8#64) +
      BitVec.ofNat 64 (lanesOf j))
    (r13 : r .x13 = M.getMem (top + 18446744073709550880#64 + BitVec.ofNat 64 (32 * k)))
    (r14 : r .x14 = M.getMem (top + 18446744073709550880#64 + BitVec.ofNat 64 (32 * k) + 8#64) +
      BitVec.ofNat 64 (lanesOf j))
    (r15 : r .x15 = BitVec.ofNat 64 (flagOf j)) (r16 : optW (r .x16) (r .x17) = missOf j) :
    limbV r = limbA j k := by
  have hl : lanesOf j ≤ 40 := by unfold lanesOf; split <;> omega
  have hf : flagOf j < 2 ^ 64 := by unfold flagOf; split <;> omega
  unfold limbV limbA laneOf
  rw [r11, r12, r13, r14, r15, r16, optW_lane (hD.1 k hk).1 fun v hv => by have := (lanes_lt false k).1 v hv; omega,
    optW_lane (hD.2.1 k hk).1 fun v hv => by have := (lanes_lt true k).1 v hv; omega, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hf]

/-- **The second `layout_limb`'s value**, from the tables' second lanes of cell `k`. -/
theorem limb_valB {M : MachineState} {top : Word} {j k : Nat} {r : Reg → Word} (hD : FD M top) (hk : k < 13)
    (r11 : r .x11 = M.getMem (top + 18446744073709550464#64 + BitVec.ofNat 64 (32 * k + 16)))
    (r12 : r .x12 = M.getMem (top + 18446744073709550464#64 + BitVec.ofNat 64 (32 * k + 16) + 8#64) +
      BitVec.ofNat 64 (lanesOf j))
    (r13 : r .x13 = M.getMem (top + 18446744073709550880#64 + BitVec.ofNat 64 (32 * k + 16)))
    (r14 : r .x14 = M.getMem (top + 18446744073709550880#64 + BitVec.ofNat 64 (32 * k + 16) + 8#64) +
      BitVec.ofNat 64 (lanesOf j))
    (r15 : r .x15 = BitVec.ofNat 64 (flagOf j)) (r16 : optW (r .x16) (r .x17) = missOf j) :
    limbV r = limbB j k := by
  have hl : lanesOf j ≤ 40 := by unfold lanesOf; split <;> omega
  have hf : flagOf j < 2 ^ 64 := by unfold flagOf; split <;> omega
  unfold limbV limbB laneOf
  rw [r11, r12, r13, r14, r15, r16, optW_lane (hD.1 k hk).2 fun v hv => by have := (lanes_lt false k).2 v hv; omega,
    optW_lane (hD.2.1 k hk).2 fun v hv => by have := (lanes_lt true k).2 v hv; omega, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hf]

/-- `layout_limb`'s functional precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def LLPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := LayoutLimbF.PreF env regs m

/-- `layout_limb`'s functional postcondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def LLPost (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  LayoutLimbF.PostF env regs m r' m'

theorem ll_specF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : LayoutLimbF.SpecF env p i need) :
    HoldsT env p i need (LLPre env) (LLPost env) SumArr3T.OutT AbortStop := by
  unfold LLPre LLPost; exact h

/-- **`layout_limb`'s precondition** for `sret` at `top - k` in the frame, its three tags `0` or `1`. -/
theorem ll_pre {M : MachineState} {top c : Word} {R : Reg → Word} {k : Nat}
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000) (h16 : top.toNat % 16 = 0)
    (hc : c.toNat + k = 2 ^ 64) (hk : 24 ≤ k ∧ k ≤ 1248 ∧ k % 8 = 0) (r2 : R .x2 = top + 18446744073709550368#64)
    (r10 : R .x10 = top + c) (t11 : R .x11 = 0#64 ∨ R .x11 = 1#64) (t13 : R .x13 = 0#64 ∨ R .x13 = 1#64)
    (t16 : R .x16 = 0#64 ∨ R .x16 = 1#64) : LLPre env R M := by
  have e := top_sub (top := top) hc (by omega)
  have e2 := top_sub (top := top) (c := 18446744073709550368#64) (k := 1248) rfl (by omega)
  unfold LLPre LayoutLimbF.PreF LayoutLimbT.PreT
  exact ⟨⟨⟨by rw [r2, r10, e, e2]; omega, by rw [r10, e]; omega⟩, by rw [r10, e]; omega⟩, t11, t13, t16⟩

/-- **The value `layout_limb` returned at `a`**, as a `FormIn` from `0`, and its `FormT`. -/
theorem ll_post {R r1 : Reg → Word} {M M1 : MachineState} {a : Word} {f : Form} (h : LLPost env R M r1 M1)
    (r10 : R .x10 = a) (hv : limbV R = f) :
    FormT env M1 a ∧ FormIn 0#64 (env.next M1) M1 a f := by
  unfold LLPost LayoutLimbF.PostF at h
  obtain ⟨⟨hF, -⟩, hS, -⟩ := h
  rw [r10] at hF hS
  rw [hv] at hS
  exact ⟨hF, formIn_lo hS (by simp)⟩

/-- **A call writing only the frame from `top - 224` up to the saved words** (and fresh memory) keeps `IMemF`. -/
theorem IMemF.call {m M M' : MachineState} {top ret D : Word} {regs : Reg → Word} {out : Word → Prop} {j k : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (h : IMemF env top ret regs m D j k M) (hf : env.Frame (top + 18446744073709550368#64) out M M')
    (ho : ∀ x, out x → top.toNat - 224 ≤ x.toNat ∧ x.toNat < top.toNat - 104) (hst : env.Static M')
    (hc : M'.code = M.code) : IMemF env top ret regs m D j k M' := by
  have htl := hW.top_le
  have e := top_sub (top := top) (c := 18446744073709550368#64) (k := 1248) rfl (by omega)
  have e1 := top_sub (top := top) (c := 18446744073709550408#64) (k := 1208) rfl (by omega)
  have o1 : ∀ x, out x → top.toNat - 1152 ≤ x.toNat ∧ x.toNat < top.toNat - 104 := fun x hx => by
    have := ho x hx; omega
  have o2 : ∀ x, out x → (top + 18446744073709550368#64).toNat ≤ x.toNat ∧
      (x.toNat < top.toNat - 1200 ∨ top.toNat - 1152 ≤ x.toNat) := fun x hx => by
    have := ho x hx; rw [e]; omega
  have o3 : ∀ x : Word, top.toNat - 1152 ≤ x.toNat → x.toNat < top.toNat - 232 →
      top.toNat - 1248 ≤ x.toNat ∧ ¬ out x := fun x l1 l2 =>
    ⟨Nat.le_trans (Nat.sub_le_sub_left (by decide) _) l1, fun hx => by have := ho x hx; omega⟩
  have t1 : env.stackLimit.toNat ≤ (top + 18446744073709550368#64).toNat := by rw [e]; omega
  have t2 : (top + 18446744073709550368#64).toNat ≤ top.toNat - 1200 := by rw [e]; omega
  have t3 : top.toNat - 1248 ≤ (top + 18446744073709550408#64).toNat ∧
      (top + 18446744073709550408#64).toNat < top.toNat - 1152 := by omega
  obtain ⟨hI, hs, hS, hD⟩ := h
  obtain ⟨I1, k1, k2⟩ := IMem.call hW hlim h16 hI hf o1 hst hc
  refine ⟨I1, by rw [k1 _ t3.1 t3.2]; exact hs, hS.call (by omega) hf t1 t2 o2,
    FD.congr (by omega) htl (fun x l1 l2 => k2 x (o3 x l1 l2).1 (o3 x l1 l2).2) hD⟩

/-- **A store into the frame from `top - 224` up to the saved words** keeps `IMemF`. -/
theorem IMemF.store {m M : MachineState} {top ret D a v : Word} {regs : Reg → Word} {j k : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (h : IMemF env top ret regs m D j k M) (h1 : top.toNat - 224 ≤ a.toNat) (h2 : a.toNat + 104 + 8 ≤ top.toNat) :
    IMemF env top ret regs m D j k (M.setMem a v) := by
  have htl := hW.top_le
  have hlay := env.layout
  obtain ⟨hI, hs, hS, hD⟩ := h
  have hx := hI.1.1.1.1.2.1
  have e1 := top_sub (top := top) (c := 18446744073709550408#64) (k := 1208) rfl (by omega)
  refine ⟨IMem.store hW hlim h16 hI (by omega) h2, by rw [get_ne (by omega)]; exact hs,
    hS.store (by omega) (by omega) (by omega) (.inr (by omega)),
    FD.congr (by omega) htl (fun x l1 l2 => get_ne (by omega)) hD⟩

/-- What follows the first `layout_limb` (label 270, pc 541), with values: its `Form` at `top - 176`, holding
    `limbA j k`. -/
def B1ContF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (D : Word) (j k : Nat) : Prop :=
  ∀ R M, IRegsF top D j k R → R .x22 = 13#64 → IMemF env top ret regs m D j k M →
    FormT env M (top + 18446744073709551440#64) →
    FormIn 0#64 (env.next M) M (top + 18446744073709551440#64) (limbA j k) →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 541, ret, top⟩ :: rest, R, M⟩

/-- The four table words a `layout_limb` of cell `k` reads, through the cursors. -/
theorem cur_eq {M : MachineState} {top X8 X25 : Word} {k : Nat} {o : Nat} (ho : o ≤ 24) (hk : k < 13)
    (h1248 : 1248 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000)
    (r8 : X8.toNat = top.toNat - 720 + 32 * k) (r25 : X25.toNat = top.toNat - 1136 + 32 * k) {c : Word}
    (hc : c.toNat + (16 - o) = 2 ^ 64 ∨ (o ≥ 16 ∧ c.toNat = o - 16)) :
    M.getMem (X25 + c) = M.getMem (top + 18446744073709550464#64 + BitVec.ofNat 64 (32 * k + o)) ∧
      M.getMem (X8 + c) = M.getMem (top + 18446744073709550880#64 + BitVec.ofNat 64 (32 * k + o)) := by
  have a1 := top_sub (top := top) (c := 18446744073709550464#64) (k := 1152) rfl (by omega)
  have a2 := top_sub (top := top) (c := 18446744073709550880#64) (k := 736) rfl (by omega)
  constructor <;> refine get_eq ?_ <;> rw [BitVec.toNat_add, toNat_add_ofNat (by omega)] <;>
    (try rw [r8]) <;> (try rw [r25]) <;> (try rw [a1]) <;> (try rw [a2]) <;> omega

set_option rv_sym.heap true in
/-- **The first `layout_limb`** (labels 258 to 269), with values. -/
theorem pB1F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needL : Nat} (hnL : 1248 + needL ≤ need)
    (hll : HoldsT env p L.layoutLimb.idx needL (LLPre env) (LLPost env) SumArr3T.OutT AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {D : Word} {j k : Nat} (hk13 : k < 13) (hk : B1ContF env p i Q ret top rest regs m D j k) :
    ∀ R M, IRegsF top D j k R → R .x22 = 13#64 → IMemF env top ret regs m D j k M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 517, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR r22 hI
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hI.1.1.1.1.2.1 hI.1.1.1.1.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨⟨r2, r9, r23, r27, r8, r25⟩, r24, r18, r1920, t19, r26⟩ := hR
  obtain ⟨g11, g13⟩ := cur_eq (M := M) (o := 0) (by omega) hk13 (by omega) htl r8 r25
    (c := 18446744073709551600#64) (.inl rfl)
  obtain ⟨g12, g14⟩ := cur_eq (M := M) (o := 8) (by omega) hk13 (by omega) htl r8 r25
    (c := 18446744073709551608#64) (.inl rfl)
  have hD := hI.2.2.2
  have e8 : ∀ a : Word, a + BitVec.ofNat 64 (32 * k + 8) = a + BitVec.ofNat 64 (32 * k + 0) + 8#64 := fun a => by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e8] at g12 g14
  simp only [Nat.add_zero] at g11 g12 g13 g14
  have w1 : (R .x8 + 18446744073709551608#64).toNat = top.toNat - 728 + 32 * k := by
    rw [BitVec.toNat_add, r8]; simp only [BitVec.toNat_ofNat]; omega
  have w2 : (R .x25 + 18446744073709551608#64).toNat = top.toNat - 1144 + 32 * k := by
    rw [BitVec.toNat_add, r25]; simp only [BitVec.toNat_ofNat]; omega
  have w3 : (R .x25 + 18446744073709551600#64).toNat = top.toNat - 1152 + 32 * k := by
    rw [BitVec.toNat_add, r25]; simp only [BitVec.toNat_ofNat]; omega
  have w4 : (R .x8 + 18446744073709551600#64).toNat = top.toNat - 736 + 32 * k := by
    rw [BitVec.toNat_add, r8]; simp only [BitVec.toNat_ofNat]; omega
  have t11 := tag_of (hD.1 k hk13).1
  have t13 := tag_of (hD.2.1 k hk13).1
  rw [← g11] at t11
  rw [← g13] at t13
  replace hI : True → IMemF env top ret regs m D j k M := fun _ => hI
  replace hD : True → FD M top := fun _ => hD
  have hR' := And.intro r2 (And.intro r9 (And.intro r23 r27))
  rv_introT hR'
  rv_symT hp stop [541] with [hL, hnL] using [hll]
  · exact (hI trivial).1.1.1.1.2.2.1
  · exact (hI trivial).1.1.1.1.1.2.1
  · exact ll_pre hlim htl h16 (c := 18446744073709551440#64) (k := 176) rfl (by decide) rfl rfl
      t11 t13 t19
  have e176 := top_sub (top := top) (c := 18446744073709551440#64) (k := 176) rfl (by omega)
  have I1 := IMemF.call hW hlim h16 (hI trivial) hret1_14
    (fun x hx => by have := ll_out (a := top + 18446744073709551440#64) rfl hx; omega) hret1_15 hret1_17
  obtain ⟨F1, V1⟩ := ll_post hret1_16 rfl (limb_valA (hD trivial) hk13 g11 (by rw [← g12, ← r24]; rfl) g13
    (by rw [← g14, ← r24]; rfl) r18 r1920)
  exact hk _ _ ⟨⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x9], by rw [Tactic.rf_get_x23],
    by rw [Tactic.rf_get_x27], by rw [Tactic.rf_get_x8]; exact r8, by rw [Tactic.rf_get_x25]; exact r25⟩,
    by rw [Tactic.rf_get_x24]; exact r24, by rw [Tactic.rf_get_x18]; exact r18,
    by rw [Tactic.rf_get_x19, Tactic.rf_get_x20]; exact r1920, by rw [Tactic.rf_get_x19]; exact t19,
    by rw [Tactic.rf_get_x26]; exact r26⟩ (by rw [Tactic.rf_get_x22]; exact r22) I1 F1 V1

/-- **`values` with values**: `VMem` and the two `Form`s holding cell `k`'s values. -/
def VMemF (env : Env) (top : Word) (j k : Nat) (M : MachineState) : Prop :=
  VMem env top M ∧ FormIn 0#64 (env.next M) M (top + 18446744073709551392#64) (limbA j k) ∧
    FormIn 0#64 (env.next M) M (top + 18446744073709551416#64) (limbB j k)

/-- **The copy into `values`, with values.** -/
theorem cpv_okF {m M M1 : MachineState} {top ret D : Word} {regs R' r1 : Reg → Word} {j k : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hI : IMemF env top ret regs m D j k M) (hF1 : FormT env M (top + 18446744073709551440#64))
    (hV1 : FormIn 0#64 (env.next M) M (top + 18446744073709551440#64) (limbA j k))
    (hf : env.Frame (top + 18446744073709550368#64) (SumArr3T.OutT R' M) M M1)
    (hpost : LLPost env R' M r1 M1) (hv : limbV R' = limbB j k) (hst : env.Static M1) (hc : M1.code = M.code)
    (r10 : R' .x10 = top + 18446744073709551464#64 := by rfl) :
    IMemF env top ret regs m D j k (cpv M1 M top) ∧ VMemF env top j k (cpv M1 M top) := by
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
  have hx := hI.1.1.1.1.1.2.1
  have hnM := hf.1
  have hn1 := hf.2.1
  have ho : ∀ x, SumArr3T.OutT R' M x → top.toNat - 224 ≤ x.toNat ∧ x.toNat < top.toNat - 104 := fun x hx' => by
    have := ll_out (a := top + 18446744073709551464#64) r10 hx'; omega
  have I1 := IMemF.call hW hlim h16 hI hf ho hst hc
  have VT := (cpv_ok hW hlim h16 hI.1 hF1 hf (by unfold LPost; unfold LLPost at hpost; exact hpost.1) hst hc r10).2
  obtain ⟨-, V2⟩ := ll_post hpost r10 hv
  have kc : ∀ x : Word, (x.toNat < top.toNat - 224 ∨ top.toNat - 176 ≤ x.toNat) →
      (cpv M1 M top).getMem x = M1.getMem x := fun x hx => by unfold cpv; repeat rw [get_ne (by omega)]
  have hn : env.next (cpv M1 M top) = env.next M1 := kc _ (.inl (by omega))
  have ko : ∀ x : Word, x.toNat < (env.next M).toNat → M1.getMem x = M.getMem x := fun x hx' =>
    fkeep hf (.inl (by omega)) (.inl hx') (fun e => by rw [e] at hx'; omega) fun h => by
      have := ho x h; omega
  have e1 : top + 18446744073709551392#64 + 8#64 = top + 18446744073709551400#64 := by rw [BitVec.add_assoc]; rfl
  have e2 : top + 18446744073709551440#64 + 8#64 = top + 18446744073709551448#64 := by rw [BitVec.add_assoc]; rfl
  have e3 : top + 18446744073709551392#64 + 16#64 = top + 18446744073709551408#64 := by rw [BitVec.add_assoc]; rfl
  have e4 : top + 18446744073709551440#64 + 16#64 = top + 18446744073709551456#64 := by rw [BitVec.add_assoc]; rfl
  have e5 : top + 18446744073709551416#64 + 8#64 = top + 18446744073709551424#64 := by rw [BitVec.add_assoc]; rfl
  have e6 : top + 18446744073709551464#64 + 8#64 = top + 18446744073709551472#64 := by rw [BitVec.add_assoc]; rfl
  have e7 : top + 18446744073709551416#64 + 16#64 = top + 18446744073709551432#64 := by rw [BitVec.add_assoc]; rfl
  have e8 : top + 18446744073709551464#64 + 16#64 = top + 18446744073709551480#64 := by rw [BitVec.add_assoc]; rfl
  refine ⟨?_, VT, ?_, ?_⟩
  · unfold cpv
    repeat refine IMemF.store hW hlim h16 ?_ (by omega) (by omega)
    exact I1
  · rw [hn]
    refine AddScaledVals.formIn_mono (formIn_move hV1 (fun i hi => ?_) fun x l1 l2 => ?_) hnM
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · simp only [Nat.mul_zero, BitVec.add_zero]; unfold cpv; rw [MachineState.getMem_setMem_eq]
      · show (cpv M1 M top).getMem (top + 18446744073709551392#64 + 8#64) =
          M.getMem (top + 18446744073709551440#64 + 8#64)
        rw [e1, e2]; unfold cpv; (repeat rw [get_ne (by omega)]); rw [MachineState.getMem_setMem_eq]
      · show (cpv M1 M top).getMem (top + 18446744073709551392#64 + 16#64) =
          M.getMem (top + 18446744073709551440#64 + 16#64)
        rw [e3, e4]; unfold cpv; (repeat rw [get_ne (by omega)]); rw [MachineState.getMem_setMem_eq]
    · rw [kc x (.inl (by omega)), ko x l2]
  · rw [hn]
    refine formIn_move V2 (fun i hi => ?_) fun x l1 l2 => kc x (.inl (by omega))
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp only [Nat.mul_zero, BitVec.add_zero]; unfold cpv; (repeat rw [get_ne (by omega)])
      rw [MachineState.getMem_setMem_eq]
    · show (cpv M1 M top).getMem (top + 18446744073709551416#64 + 8#64) =
        M1.getMem (top + 18446744073709551464#64 + 8#64)
      rw [e5, e6]; unfold cpv; (repeat rw [get_ne (by omega)]); rw [MachineState.getMem_setMem_eq]
    · show (cpv M1 M top).getMem (top + 18446744073709551416#64 + 16#64) =
        M1.getMem (top + 18446744073709551464#64 + 16#64)
      rw [e7, e8]; unfold cpv; (repeat rw [get_ne (by omega)]); rw [MachineState.getMem_setMem_eq]

/-- What follows the copy into `values` (label 294, pc 589), with values. -/
def B2ContF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (D : Word) (j k : Nat) : Prop :=
  ∀ R M, IRegsF top D j k R → R .x22 = 13#64 → IMemF env top ret regs m D j k M → VMemF env top j k M →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 589, ret, top⟩ :: rest, R, M⟩

set_option rv_sym.heap true in
/-- **The second `layout_limb`** (labels 270 to 293), with values, and the copy into `values`. -/
theorem pB2F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needL : Nat} (hnL : 1248 + needL ≤ need)
    (hll : HoldsT env p L.layoutLimb.idx needL (LLPre env) (LLPost env) SumArr3T.OutT AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {D : Word} {j k : Nat} (hk13 : k < 13) (hk : B2ContF env p i Q ret top rest regs m D j k) :
    B1ContF env p i Q ret top rest regs m D j k := by
  intro R M hR r22 hI hF1 hV1
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hI.1.1.1.1.2.1 hI.1.1.1.1.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨⟨r2, r9, r23, r27, r8, r25⟩, r24, r18, r1920, t19, r26⟩ := hR
  obtain ⟨g11, g13⟩ := cur_eq (M := M) (o := 16) (by omega) hk13 (by omega) htl r8 r25
    (c := 0#64) (.inr ⟨by omega, rfl⟩)
  rw [BitVec.add_zero] at g11 g13
  obtain ⟨g12, g14⟩ := cur_eq (M := M) (o := 24) (by omega) hk13 (by omega) htl r8 r25
    (c := 8#64) (.inr ⟨by omega, rfl⟩)
  have hD := hI.2.2.2
  have e8 : ∀ a : Word, a + BitVec.ofNat 64 (32 * k + 24) = a + BitVec.ofNat 64 (32 * k + 16) + 8#64 :=
    fun a => by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e8] at g12 g14
  have w1 : (R .x8 + 8#64).toNat = top.toNat - 712 + 32 * k := by
    rw [BitVec.toNat_add, r8]; simp only [BitVec.toNat_ofNat]; omega
  have w2 : (R .x25 + 8#64).toNat = top.toNat - 1128 + 32 * k := by
    rw [BitVec.toNat_add, r25]; simp only [BitVec.toNat_ofNat]; omega
  have t11 := tag_of (hD.1 k hk13).2
  have t13 := tag_of (hD.2.1 k hk13).2
  rw [← g11] at t11
  rw [← g13] at t13
  replace hI : True → IMemF env top ret regs m D j k M := fun _ => hI
  replace hD : True → FD M top := fun _ => hD
  replace hF1 : True → FormT env M (top + 18446744073709551440#64) := fun _ => hF1
  replace hV1 : True → FormIn 0#64 (env.next M) M (top + 18446744073709551440#64) (limbA j k) := fun _ => hV1
  have hR' := And.intro r2 (And.intro r9 (And.intro r23 r27))
  rv_introT hR'
  rv_symT hp stop [589] with [hL, hnL] using [hll]
  · exact (hI trivial).1.1.1.1.2.2.1
  · exact (hI trivial).1.1.1.1.1.2.1
  · exact ll_pre hlim htl h16 (c := 18446744073709551464#64) (k := 152) rfl (by decide) rfl rfl t11 t13 t19
  obtain ⟨I2, V2⟩ := cpv_okF hW hlim h16 (hI trivial) (hF1 trivial) (hV1 trivial) hret1_14 hret1_16
    (limb_valB (hD trivial) hk13 g11 (by rw [← g12, ← r24]; rfl) g13 (by rw [← g14, ← r24]; rfl) r18 r1920)
    hret1_15 hret1_17
  exact hk _ _ ⟨⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x9], by rw [Tactic.rf_get_x23],
    by rw [Tactic.rf_get_x27], by rw [Tactic.rf_get_x8]; exact r8, by rw [Tactic.rf_get_x25]; exact r25⟩,
    by rw [Tactic.rf_get_x24]; exact r24, by rw [Tactic.rf_get_x18]; exact r18,
    by rw [Tactic.rf_get_x19, Tactic.rf_get_x20]; exact r1920, by rw [Tactic.rf_get_x19]; exact t19,
    by rw [Tactic.rf_get_x26]; exact r26⟩ (by rw [Tactic.rf_get_x22]; exact r22) I2 V2

/-! ## The branch's facts -/

theorem kfA {k : Nat} (hk : k < 13) (hc : BitVec.ofNat 64 k < 4#64) : k < 4 := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc; omega

theorem kfB {k : Nat} (hk : k < 13) (h2 : 4#64 ≤ BitVec.ofNat 64 k) (hc : BitVec.ofNat 64 k < 8#64) :
    4 ≤ k ∧ k < 8 := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h2; omega

theorem kfC {k : Nat} (hk : k < 13) (hc : BitVec.ofNat 64 k = 8#64) : k = 8 := by
  have := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega

theorem kfD {k : Nat} (hk : k < 13) (h3 : 8#64 ≤ BitVec.ofNat 64 k) (hc : ¬BitVec.ofNat 64 k = 8#64) : 9 ≤ k := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h3
  have : k ≠ 8 := fun e => hc (by rw [e])
  omega

theorem kfE {k : Nat} (hk : k < 13) (hc : BitVec.ofNat 64 k = 0#64) : k = 0 := by
  have := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega

theorem kfF {k : Nat} (h0 : ¬BitVec.ofNat 64 k = 0#64) : k ≠ 0 := fun e => h0 (by rw [e])

theorem kfG {k : Nat} (hk : k < 13) (hc : BitVec.ofNat 64 k = 1#64) : k = 1 := by
  have := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega

/-- The counter `x26 + x9`. -/
theorem cnt_val {j k : Nat} (hj : j ≤ 1) (hk : k < 13) :
    (BitVec.ofNat 64 (13 * j + 65) + BitVec.ofNat 64 k).toNat = 65 + 13 * j + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem addrA {k : Nat} {w : Word} (hk : k < 4)
    (hw : w = Gen.Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words[k]'(by
      simp only [Gen.Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words, List.length_cons, List.length_nil]; omega)) :
    Model.prodRust 1 w.toNat (0#64 : Word).toNat = addrF 0 k := by
  subst hw; interval_cases k <;> rfl

theorem addrB {k : Nat} (hk : 4 ≤ k ∧ k < 8) :
    Model.prodRust 1 (6#64 : Word).toNat (BitVec.ofNat 64 k + 18446744073709551612#64).toNat = addrF 0 k := by
  obtain ⟨h1, h2⟩ := hk
  interval_cases k <;> rfl

theorem addrC {k : Nat} (hk : k = 8) : Model.prodRust 1 (7#64 : Word).toNat (0#64 : Word).toNat = addrF 0 k := by
  subst hk; rfl

theorem addrD {k : Nat} (hk : 9 ≤ k ∧ k < 13) :
    Model.prodRust 1 (8#64 : Word).toNat (BitVec.ofNat 64 k + 18446744073709551607#64).toNat = addrF 0 k := by
  obtain ⟨h1, h2⟩ := hk
  interval_cases k <;> rfl

theorem addrE {k : Nat} (hk : k = 0) : Model.prodRust 1 (9#64 : Word).toNat (0#64 : Word).toNat = addrF 1 k := by
  subst hk; rfl

/-- What follows the branch, with values (pc 479: `memory_if`'s `prod`; pc 625: `memory`'s `prod`). -/
def MContF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (D : Word) (j k pc : Nat)
    (E : (Reg → Word) → Prop) : Prop :=
  ∀ R M, IRegsF top D j k R → E R → (R .x21).toNat = 65 + 13 * j + k → IMemF env top ret regs m D j k M →
    VMemF env top j k M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩

set_option rv_sym.heap true in
/-- **The branch** on the pass and the cell (labels 294 to 337), with values. -/
theorem pB3F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hD : DataRef.InData env [(L.d_c32_b0e6f25f, Gen.Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words)])
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + 1248 ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {j k : Nat} (hj : j ≤ 1) (hk13 : k < 13)
    (hMI : MContF env p i Q ret top rest regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) j k 479 fun R =>
      j = 1 ∧ k ≠ 0 ∧ R .x22 = if k = 1 then 12#64 else 13#64)
    (hM : MContF env p i Q ret top rest regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) j k 625 fun R =>
      R .x22 = 13#64 ∧ R .x10 = top + 18446744073709551464#64 ∧ R .x11 = 1#64 ∧
        Model.prodRust 1 (R .x12).toNat (R .x13).toNat = addrF j k ∧ (j = 0 ∨ (j = 1 ∧ k = 0))) :
    B2ContF env p i Q ret top rest regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) j k := by
  intro R M hR r22 hI hV
  have hWM : Windows env top M := hW.after hI.1.1.1.1.2.1 hI.1.1.1.1.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨⟨r2, r9, r23, r27, r8, r25⟩, r24, r18, r1920, t19, r26⟩ := id hR
  have hs := hI.2.1
  replace hI : True → IMemF env top ret regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) j k M := fun _ => hI
  replace hV : True → VMemF env top j k M := fun _ => hV
  have hR' := And.intro r2 (And.intro r9 (And.intro r23 r26))
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  all_goals
    rv_introT hR'
    rv_symT hp stop [479, 625] through *
  all_goals try first
    | exact absurd (hs.symm.trans hc_1) (by decide)
    | exact absurd hs hc_1
    | have hk4 := kfA hk13 hc
      have := hWM.data_ok _ (hD _ (List.mem_singleton_self _) k (by
        simp only [Gen.Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words, List.length_cons, List.length_nil]
        omega))
      first | exact this.1 | exact this.2
  all_goals try (
    exact hMI _ _
      ⟨⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x9], by rw [Tactic.rf_get_x23],
          by rw [Tactic.rf_get_x27]; exact r27, by rw [Tactic.rf_get_x8]; exact r8,
          by rw [Tactic.rf_get_x25]; exact r25⟩,
          by rw [Tactic.rf_get_x24]; exact r24, by rw [Tactic.rf_get_x18]; exact r18,
          by rw [Tactic.rf_get_x19, Tactic.rf_get_x20]; exact r1920, by rw [Tactic.rf_get_x19]; exact t19,
          (by rw [Tactic.rf_get_x26])⟩
        ⟨rfl, kfF hc_2, by
          rw [Tactic.rf_get_x22]
          first
            | simp [kfG hk13 hc]
            | simp [show k ≠ 1 from fun e => hc (by rw [e])]⟩
        (by rw [Tactic.rf_get_x21]; exact cnt_val (by omega) hk13) (hI trivial) (hV trivial))
  all_goals (
    exact hM _ _
      ⟨⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x9], by rw [Tactic.rf_get_x23],
          by rw [Tactic.rf_get_x27]; exact r27, by rw [Tactic.rf_get_x8]; exact r8,
          by rw [Tactic.rf_get_x25]; exact r25⟩,
          by rw [Tactic.rf_get_x24]; exact r24, by rw [Tactic.rf_get_x18]; exact r18,
          by rw [Tactic.rf_get_x19, Tactic.rf_get_x20]; exact r1920, by rw [Tactic.rf_get_x19]; exact t19,
          (by rw [Tactic.rf_get_x26])⟩
        ⟨by rw [Tactic.rf_get_x22]; exact r22, by rw [Tactic.rf_get_x10], by rw [Tactic.rf_get_x11],
          by rw [Tactic.rf_get_x12, Tactic.rf_get_x13]
             first
              | exact addrB (kfB hk13 hc_2 hc)
              | exact addrC (kfC hk13 hc)
              | exact addrD ⟨kfD hk13 hc_3 hc, hk13⟩
              | exact addrE (kfE hk13 hc)
              | exact addrA (kfA hk13 hc) ((hD.words (List.mem_singleton_self _)).get
                  (hI trivial).1.1.1.1.2.2.1 k (by
                    simp only [Gen.Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words, List.length_cons,
                      List.length_nil]
                    have := kfA hk13 hc; omega)),
          by first | exact Or.inl rfl | exact Or.inr ⟨rfl, kfE hk13 hc⟩⟩
        (by rw [Tactic.rf_get_x21]; exact cnt_val (by omega) hk13) (hI trivial) (hV trivial))

end Rv64mc.Proof.Layout.FlushesKeccakBodyF
