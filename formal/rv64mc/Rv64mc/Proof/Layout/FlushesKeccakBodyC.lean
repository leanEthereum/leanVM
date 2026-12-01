/-
  Rv64mc.Proof.Layout.FlushesKeccakBodyC

  The inner loop's body of `flushes_keccak` (187) with no abort up to the branch, and the outer prefix, carrying the
  capacity invariant `CapOk` (`FlushesKeccakBudC`): `FlushesKeccakBodyB`'s `pOB`, `pB1B`, `pB2B`, `pB3B` re-run with
  `CapOk top C` of the memory beside `OMemF`/`IMemF`, and `NEXT` at most `passC C U j k` above the entry's at the head
  of cell `k` of pass `j`. Every call and store of these parts keeps `self`'s 48 bytes (`capOk_call`, `capOk_cpv`,
  `capOk_o2`).

  ## Main definitions

  * `B1ContC`, `B2ContC`, `MContC`

  ## Main results

  * `capOk_call`, `capOk_cpv`, `capOk_o2`, `pOC`, `pB1C`, `pB2C`, `pB3C`
-/

import Rv64mc.Proof.Layout.FlushesKeccakBodyB
import Rv64mc.Proof.Layout.FlushesKeccakBudC

namespace Rv64mc.Proof.Layout.FlushesKeccakBodyC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Layout.FlushesKeccakBaseT
open Rv64mc.Proof.Layout.FlushesKeccakBcT
open Rv64mc.Proof.Layout.FlushesKeccakBodyT
open Rv64mc.Proof.Layout.FlushesKeccakVals
open Rv64mc.Proof.Layout.FlushesKeccakBcF (OMemF)
open Rv64mc.Proof.Layout.FlushesKeccakBodyF
open Rv64mc.Proof.Layout.FlushesKeccakBudB
open Rv64mc.Proof.Layout.FlushesKeccakBodyB
open Rv64mc.Proof.Layout.FlushesKeccakBudC
open Rv64mc.Gen.Verifier.Layout.FlushesKeccak (Link tmpl)

variable {env : Env}

/-! ## `CapOk` kept -/

/-- **A call writing only the frame from `top - 224` up to the saved words** (and fresh memory) keeps `CapOk`. -/
theorem capOk_call {m M M' : MachineState} {top ret D : Word} {regs : Reg → Word} {out : Word → Prop} {j k C : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (h : IMemF env top ret regs m D j k M) (hf : env.Frame (top + 18446744073709550368#64) out M M')
    (ho : ∀ x, out x → top.toNat - 224 ≤ x.toNat ∧ x.toNat < top.toNat - 104) (hst : env.Static M')
    (hc : M'.code = M.code) (hC : CapOk top C M) : CapOk top C M' := by
  have k1 := (IMem.call hW hlim h16 h.1 hf (fun x hx => by have := ho x hx; omega) hst hc).2.1
  exact CapOk.congr (by omega) (fun b l1 l2 => k1 b (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) l1) l2) hC

/-- **The copy into `values` keeps `CapOk`.** -/
theorem capOk_cpv {M M1 : MachineState} {top : Word} {C : Nat} (ht : env.stackLimit.toNat + 1248 ≤ top.toNat)
    (htl : top.toNat ≤ 0xc0000000) (hC : CapOk top C M1) : CapOk top C (cpv M1 M top) := by
  have hlay := env.layout
  have q := fun c k (hc : (c : Word).toNat + k = 2 ^ 64) (hk : k ≤ 1248) => top_sub (top := top) hc (by omega)
  have a224 := q 18446744073709551392#64 224 rfl (by omega)
  have a216 := q 18446744073709551400#64 216 rfl (by omega)
  have a208 := q 18446744073709551408#64 208 rfl (by omega)
  have a200 := q 18446744073709551416#64 200 rfl (by omega)
  have a192 := q 18446744073709551424#64 192 rfl (by omega)
  have a184 := q 18446744073709551432#64 184 rfl (by omega)
  refine CapOk.congr (by omega) (fun b l1 l2 => ?_) hC
  unfold cpv
  repeat rw [get_ne (by omega)]

/-- **The side word's and the flag's stores keep `CapOk`.** -/
theorem capOk_o2 {M : MachineState} {top v w : Word} {C : Nat} (ht : env.stackLimit.toNat + 1248 ≤ top.toNat)
    (htl : top.toNat ≤ 0xc0000000) (hC : CapOk top C M) :
    CapOk top C ((M.setMem (top + 18446744073709550400#64) v).setMem (top + 18446744073709550408#64) w) := by
  have hlay := env.layout
  have a1 := top_sub (top := top) (c := 18446744073709550400#64) (k := 1216) rfl (by omega)
  have a2 := top_sub (top := top) (c := 18446744073709550408#64) (k := 1208) rfl (by omega)
  exact CapOk.congr (by omega) (fun b l1 l2 => by rw [get_ne (by omega), get_ne (by omega)]) hC

set_option rv_sym.heap true in
/-- **The outer prefix** (labels 219 to 237, pc 439) with no abort: `FlushesKeccakF.pOF`, its stores keeping
    `NEXT`. -/
theorem pOC {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    {D : Word} {j U C : Nat} (hj : j ≤ 1)
    (hin : ∀ R M, IRegsF top D j 0 R → R .x22 = 13#64 → IMemF env top ret regs m D j 0 M →
      CapOk top C M → (env.next M).toNat ≤ (env.next m).toNat + passC C U j 0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 517, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, R .x2 = top + 18446744073709550368#64 → R .x10 = BitVec.ofNat 64 j → R .x13 = BitVec.ofNat 64 j →
      R .x22 = 13#64 → R .x27 = top + 18446744073709551416#64 → OMemF env top ret regs m D j M →
      CapOk top C M → (env.next M).toNat ≤ (env.next m).toNat + passC C U j 0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 439, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r10 r13 r22 r27 hO hC hN
  have hWM : Windows env top M := hW.after hO.1.1.1.2.1 hO.1.1.1.1.1
  have htl := hW.top_le
  replace hO : True → OMemF env top ret regs m D j M := fun _ => hO
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + passC C U j 0 := fun _ => hN
  replace hC : True → CapOk top C M := fun _ => hC
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  all_goals
    have hR := And.intro r2 (And.intro r10 (And.intro r13 (And.intro r22 r27)))
    rv_introT hR
    rv_symT hp stop [517]
  all_goals
    obtain ⟨⟨hF, hs, hd⟩, hS, hD⟩ := hO trivial
    have hlay := env.layout
    have hx := hF.1.1.2.1
    have q := fun c k (hc : (c : Word).toNat + k = 2 ^ 64) (hk : k ≤ 1248) => top_sub (top := top) hc (by omega)
    have a1216 := q 18446744073709550400#64 1216 rfl (by omega)
    have a1208 := q 18446744073709550408#64 1208 rfl (by omega)
    have a1224 := q 18446744073709550392#64 1224 rfl (by omega)
    have a1232 := q 18446744073709550384#64 1232 rfl (by omega)
    have hD' := hD
    obtain ⟨-, -, p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := hD'
    refine hin _ _ ⟨⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x9],
      by rw [Tactic.rf_get_x23, hd]; simp, by rw [Tactic.rf_get_x27],
      by rw [Tactic.rf_get_x8, q _ 720 rfl (by omega)]; omega,
      by rw [Tactic.rf_get_x25, q _ 1136 rfl (by omega)]; omega⟩, ?_, ?_, ?_, ?_, ?_⟩ (by rw [Tactic.rf_get_x22])
      ⟨⟨⟨FK.store hW hlim h16 (FK.store hW hlim h16 hF (by omega) (by omega) (.inl (by omega))) (by omega)
        (by omega) (.inl (by omega)), ?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩ (capOk_o2 hlim htl (hC trivial))
      (Nat.le_trans (Nat.le_of_eq (onext2 hlim htl)) (hN trivial))
  all_goals try first
    | (rw [get_ne (by omega), get_ne (by omega)]; first | rw [hs] | rw [hd])
    | (rw [get_ne (by omega), MachineState.getMem_setMem_eq])
    | (rw [MachineState.getMem_setMem_eq]; first | rw [p0] | rw [p5])
    | ((rw [Tactic.rf_get_x24]; first | rw [p1] | rw [p6]); rfl)
    | ((rw [Tactic.rf_get_x18]; first | rw [p2] | rw [p7]); rfl)
    | ((rw [Tactic.rf_get_x19, Tactic.rf_get_x20]; first | rw [p3, p4] | rw [p8]); rfl)
    | (rw [Tactic.rf_get_x19]; first | (rw [p3]; exact .inr rfl) | (rw [p8]; exact .inl rfl))
    | ((rw [Tactic.rf_get_x26]; first | rw [p0] | rw [p5]); rfl)
    | exact FD.congr (by omega) htl (fun x l1 l2 => by rw [get_ne (by omega), get_ne (by omega)]) hD
  all_goals
    exact (hS.store (a := top + 18446744073709550400#64) (by omega) (by omega) (by omega)
      (.inl (by omega))).store (a := top + 18446744073709550408#64) (by omega) (by omega)
      (by
        rw [show env.next (M.setMem (top + 18446744073709550400#64) _) = env.next M from get_ne (by omega)]
        omega) (.inl (by omega))

/-! ## The body up to the branch -/

/-- What follows the first `layout_limb` (label 270, pc 541), with values and its heap use. -/
def B1ContC (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (D : Word) (j k U C : Nat) : Prop :=
  ∀ R M, IRegsF top D j k R → R .x22 = 13#64 → IMemF env top ret regs m D j k M → CapOk top C M →
    FormT env M (top + 18446744073709551440#64) →
    FormIn 0#64 (env.next M) M (top + 18446744073709551440#64) (limbA j k) →
    (env.next M).toNat ≤ (env.next m).toNat + (passC C U j k + llA j k) →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 541, ret, top⟩ :: rest, R, M⟩

/-- What follows the copy into `values` (label 294, pc 589), with values and its heap use. -/
def B2ContC (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (D : Word) (j k U C : Nat) : Prop :=
  ∀ R M, IRegsF top D j k R → R .x22 = 13#64 → IMemF env top ret regs m D j k M → CapOk top C M →
    VMemF env top j k M → (env.next M).toNat ≤ (env.next m).toNat + (passC C U j k + llA j k + llB j k) →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 589, ret, top⟩ :: rest, R, M⟩

/-- What follows the branch, with values and its heap use (pc 479: `memory_if`'s `prod`; pc 625: `memory`'s). -/
def MContC (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (D : Word) (j k U C pc : Nat)
    (E : (Reg → Word) → Prop) : Prop :=
  ∀ R M, IRegsF top D j k R → E R → (R .x21).toNat = 65 + 13 * j + k → IMemF env top ret regs m D j k M →
    CapOk top C M → VMemF env top j k M →
    (env.next M).toNat ≤ (env.next m).toNat + (passC C U j k + llA j k + llB j k) →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩

set_option rv_sym.heap true in
/-- **The first `layout_limb`** (labels 258 to 269) with no abort: `FlushesKeccakBodyF.pB1F`, charging `llA j k`. -/
theorem pB1C {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needL : Nat} (hnL : 1248 + needL ≤ need)
    (hll : HoldsT env p L.layoutLimb.idx needL (LLPreB env) (LLPostB env) SumArr3T.OutT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {D : Word} {j k C : Nat} (hk13 : k < 13)
    (hj : j ≤ 1) {U : Nat} (hfit : (env.next m).toNat + passC C U 1 13 ≤ env.heapEnd.toNat)
    (hk : B1ContC env p i Q ret top rest regs m D j k U C) :
    ∀ R M, IRegsF top D j k R → R .x22 = 13#64 → IMemF env top ret regs m D j k M → CapOk top C M →
      (env.next M).toNat ≤ (env.next m).toNat + passC C U j k →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 517, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR r22 hI hC hN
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
  have hc : cellC' (passC C U j k) (llA j k) (llB j k) (mR j k) (pc C j k) ≤ passC C U 1 13 :=
    passC_le hj (show k + 1 ≤ 13 by omega)
  replace hc : True → cellC' (passC C U j k) (llA j k) (llB j k) (mR j k) (pc C j k) ≤ passC C U 1 13 :=
    fun _ => hc
  replace hfit : True → (env.next m).toNat + passC C U 1 13 ≤ env.heapEnd.toNat := fun _ => hfit
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + passC C U j k := fun _ => hN
  replace hC : True → CapOk top C M := fun _ => hC
  replace hI : True → IMemF env top ret regs m D j k M := fun _ => hI
  replace hD : True → FD M top := fun _ => hD
  have hR' := And.intro r2 (And.intro r9 (And.intro r23 r27))
  rv_introT hR'
  rv_symT hp stop [541] with [hL, hnL] using [hll]
  · exact (hI trivial).1.1.1.1.2.2.1
  · exact (hI trivial).1.1.1.1.1.2.1
  · exact ll_preB_of (ll_pre hlim htl h16 (c := 18446744073709551440#64) (k := 176) rfl (by decide) rfl rfl
      t11 t13 t19) (limbL_valA (hD trivial) hk13 g11 (by rw [← g12, ← r24]; rfl) g13 (by rw [← g14, ← r24]; rfl) r18
      r1920) (fA' (hN trivial) (hc trivial) (hfit trivial))
  obtain ⟨hpost, N1⟩ := ll_postB hret1_16 (limbL_valA (hD trivial) hk13 g11 (by rw [← g12, ← r24]; rfl) g13
    (by rw [← g14, ← r24]; rfl) r18 r1920)
  have e176 := top_sub (top := top) (c := 18446744073709551440#64) (k := 176) rfl (by omega)
  have I1 := IMemF.call hW hlim h16 (hI trivial) hret1_14
    (fun x hx => by have := ll_out (a := top + 18446744073709551440#64) rfl hx; omega) hret1_15 hret1_17
  have C1 := capOk_call hW hlim h16 (hI trivial) hret1_14
    (fun x hx => by have := ll_out (a := top + 18446744073709551440#64) rfl hx; omega) hret1_15 hret1_17 (hC trivial)
  obtain ⟨F1, V1⟩ := ll_post hpost rfl (limb_valA (hD trivial) hk13 g11 (by rw [← g12, ← r24]; rfl) g13
    (by rw [← g14, ← r24]; rfl) r18 r1920)
  exact hk _ _ ⟨⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x9], by rw [Tactic.rf_get_x23],
    by rw [Tactic.rf_get_x27], by rw [Tactic.rf_get_x8]; exact r8, by rw [Tactic.rf_get_x25]; exact r25⟩,
    by rw [Tactic.rf_get_x24]; exact r24, by rw [Tactic.rf_get_x18]; exact r18,
    by rw [Tactic.rf_get_x19, Tactic.rf_get_x20]; exact r1920, by rw [Tactic.rf_get_x19]; exact t19,
    by rw [Tactic.rf_get_x26]; exact r26⟩ (by rw [Tactic.rf_get_x22]; exact r22) I1 C1 F1 V1
    (bA (hN trivial) N1)

set_option rv_sym.heap true in
/-- **The second `layout_limb`** (labels 270 to 293) with no abort, and the copy into `values`:
    `FlushesKeccakBodyF.pB2F`, charging `llB j k`. -/
theorem pB2C {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needL : Nat} (hnL : 1248 + needL ≤ need)
    (hll : HoldsT env p L.layoutLimb.idx needL (LLPreB env) (LLPostB env) SumArr3T.OutT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {D : Word} {j k C : Nat} (hk13 : k < 13)
    (hj : j ≤ 1) {U : Nat} (hfit : (env.next m).toNat + passC C U 1 13 ≤ env.heapEnd.toNat)
    (hk : B2ContC env p i Q ret top rest regs m D j k U C) :
    B1ContC env p i Q ret top rest regs m D j k U C := by
  intro R M hR r22 hI hC hF1 hV1 hN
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
  have hc : cellC' (passC C U j k) (llA j k) (llB j k) (mR j k) (pc C j k) ≤ passC C U 1 13 :=
    passC_le hj (show k + 1 ≤ 13 by omega)
  replace hc : True → cellC' (passC C U j k) (llA j k) (llB j k) (mR j k) (pc C j k) ≤ passC C U 1 13 :=
    fun _ => hc
  replace hfit : True → (env.next m).toNat + passC C U 1 13 ≤ env.heapEnd.toNat := fun _ => hfit
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + (passC C U j k + llA j k) := fun _ => hN
  replace hC : True → CapOk top C M := fun _ => hC
  replace hI : True → IMemF env top ret regs m D j k M := fun _ => hI
  replace hD : True → FD M top := fun _ => hD
  replace hF1 : True → FormT env M (top + 18446744073709551440#64) := fun _ => hF1
  replace hV1 : True → FormIn 0#64 (env.next M) M (top + 18446744073709551440#64) (limbA j k) := fun _ => hV1
  have hR' := And.intro r2 (And.intro r9 (And.intro r23 r27))
  rv_introT hR'
  rv_symT hp stop [589] with [hL, hnL] using [hll]
  · exact (hI trivial).1.1.1.1.2.2.1
  · exact (hI trivial).1.1.1.1.1.2.1
  · exact ll_preB_of (ll_pre hlim htl h16 (c := 18446744073709551464#64) (k := 152) rfl (by decide) rfl rfl t11 t13
      t19) (limbL_valB (hD trivial) hk13 g11 (by rw [← g12, ← r24]; rfl) g13 (by rw [← g14, ← r24]; rfl) r18 r1920)
      (fB' (hN trivial) (hc trivial) (hfit trivial))
  obtain ⟨hpost, N2⟩ := ll_postB hret1_16 (limbL_valB (hD trivial) hk13 g11 (by rw [← g12, ← r24]; rfl) g13
    (by rw [← g14, ← r24]; rfl) r18 r1920)
  obtain ⟨I2, V2⟩ := cpv_okF hW hlim h16 (hI trivial) (hF1 trivial) (hV1 trivial) hret1_14 hpost
    (limb_valB (hD trivial) hk13 g11 (by rw [← g12, ← r24]; rfl) g13 (by rw [← g14, ← r24]; rfl) r18 r1920)
    hret1_15 hret1_17
  have e152 := top_sub (top := top) (c := 18446744073709551464#64) (k := 152) rfl (by omega)
  have C2 := capOk_cpv (M := M) hlim htl (capOk_call hW hlim h16 (hI trivial) hret1_14
    (fun x hx => by have := ll_out (a := top + 18446744073709551464#64) rfl hx; omega) hret1_15 hret1_17 (hC trivial))
  exact hk _ _ ⟨⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x9], by rw [Tactic.rf_get_x23],
    by rw [Tactic.rf_get_x27], by rw [Tactic.rf_get_x8]; exact r8, by rw [Tactic.rf_get_x25]; exact r25⟩,
    by rw [Tactic.rf_get_x24]; exact r24, by rw [Tactic.rf_get_x18]; exact r18,
    by rw [Tactic.rf_get_x19, Tactic.rf_get_x20]; exact r1920, by rw [Tactic.rf_get_x19]; exact t19,
    by rw [Tactic.rf_get_x26]; exact r26⟩ (by rw [Tactic.rf_get_x22]; exact r22) I2 C2 V2
    (Nat.le_trans (Nat.le_of_eq (cpv_next hlim htl)) (bB (hN trivial) N2))

set_option rv_sym.heap true in
/-- **The branch** on the pass and the cell (labels 294 to 337) with no abort: `FlushesKeccakBodyF.pB3F`, which
    calls nothing and stores nothing. -/
theorem pB3C {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hD : DataRef.InData env [(L.d_c32_b0e6f25f, Gen.Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words)])
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + 1248 ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {j k U C : Nat} (hj : j ≤ 1) (hk13 : k < 13)
    (hMI : MContC env p i Q ret top rest regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) j k U C 479 fun R =>
      j = 1 ∧ k ≠ 0 ∧ R .x22 = if k = 1 then 12#64 else 13#64)
    (hM : MContC env p i Q ret top rest regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) j k U C 625 fun R =>
      R .x22 = 13#64 ∧ R .x10 = top + 18446744073709551464#64 ∧ R .x11 = 1#64 ∧
        Model.prodRust 1 (R .x12).toNat (R .x13).toNat = addrF j k ∧ (j = 0 ∨ (j = 1 ∧ k = 0))) :
    B2ContC env p i Q ret top rest regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) j k U C := by
  intro R M hR r22 hI hC hV hN
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + (passC C U j k + llA j k + llB j k) := fun _ => hN
  have hWM : Windows env top M := hW.after hI.1.1.1.1.2.1 hI.1.1.1.1.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨⟨r2, r9, r23, r27, r8, r25⟩, r24, r18, r1920, t19, r26⟩ := id hR
  have hs := hI.2.1
  replace hI : True → IMemF env top ret regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo) j k M := fun _ => hI
  replace hV : True → VMemF env top j k M := fun _ => hV
  replace hC : True → CapOk top C M := fun _ => hC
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
        (by rw [Tactic.rf_get_x21]; exact cnt_val (by omega) hk13) (hI trivial) (hC trivial) (hV trivial)
        (hN trivial))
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
        (by rw [Tactic.rf_get_x21]; exact cnt_val (by omega) hk13) (hI trivial) (hC trivial) (hV trivial)
        (hN trivial))

end Rv64mc.Proof.Layout.FlushesKeccakBodyC
