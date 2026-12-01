/-
  Rv64mc.Proof.Layout.FlushesKeccakStepT

  The end of `flushes_keccak`'s (function 187) inner loop body: from pc 479, `prod` into `top - 152` and
  `memory_if(self, flag, top - 152, count, values)` (`pMI`); from pc 625, `prod` and `memory(self, top - 152, count,
  values)` (`pM`); then the cursors' increments and the test, back to the head (pc 517) at cell `k + 1` or out to the
  outer test (pc 429). `prod_ok` keeps `IMem` and `VMem` across the `prod` and gives its `Form`; `mi_pre`, `m_pre`
  are the two calls' preconditions; `IMem.flush` carries `IMem` across a `Flushes` step (`KInv.step`, its spare-slot
  writes fresh by `KInv.slot`).

  ## Main definitions

  * `FPost`, `NCont`

  ## Main results

  * `prod_ok`, `mi_pre`, `m_pre`, `IMem.flush`, `next_regs`, `pMI`, `pM`
-/

import Rv64mc.Proof.Layout.FlushesKeccakBodyT
import Rv64mc.Proof.Layout.MemoryIfT

namespace Rv64mc.Proof.Layout.FlushesKeccakStepT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.SavedT (MemOk Saved)
open Rv64mc.Proof.Layout.FormReprT (FormT FormsT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.FlushesKeccakBaseT
open Rv64mc.Proof.Layout.FlushesKeccakBcT
open Rv64mc.Proof.Layout.FlushesKeccakBodyT
open Rv64mc.Gen.Verifier.Layout.FlushesKeccak (Link tmpl)

variable {env : Env}

/-- A `Flushes` step's postcondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def FPost (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  StateDerivedT.PostT env regs m r' m'

/-- `prod`'s writes, for `sret` at `a`. -/
theorem prod_out {R : Reg → Word} {M : MachineState} {a x : Word} (hr : R .x10 = a) (hx : Term.Out R M x) :
    a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 24 := by
  unfold Term.Out InRange at hx; rw [hr] at hx; simp only [Layouts.Form.byteSize] at hx; exact hx

/-- **After the `prod` into `top - 152`**: `IMem`, `VMem` and its `Form`. -/
theorem prod_ok {m M M1 : MachineState} {top ret D J : Word} {regs R' : Reg → Word}
    {f : LeanVM.Protocol.Verifier.Form} (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) (hI : IMem env top ret regs m D J M) (hV : VMem env top M)
    (hf : env.Frame (top + 18446744073709550368#64) (Term.Out R' M) M M1)
    (e : FormIn (env.next M) (env.next M1) M1 (top + 18446744073709551464#64) f)
    (a : TermAlT.FormAl M1 (top + 18446744073709551464#64)) (hst : env.Static M1) (hc : M1.code = M.code)
    (r10 : R' .x10 = top + 18446744073709551464#64 := by rfl) :
    IMem env top ret regs m D J M1 ∧ VMem env top M1 ∧ FormT env M1 (top + 18446744073709551464#64) := by
  have hlay := env.layout
  have htl := hW.top_le
  have hE := hW.heapEnd_le
  have hWM : Windows env top M := hW.after hI.1.1.1.2.1 hI.1.1.1.1.1
  have hge := hWM.next_ge
  have q := fun c k (hc : (c : Word).toNat + k = 2 ^ 64) (hk : k ≤ 1248) => top_sub (top := top) hc (by omega)
  have a224 := q 18446744073709551392#64 224 rfl (by omega)
  have a200 := q 18446744073709551416#64 200 rfl (by omega)
  have a152 := q 18446744073709551464#64 152 rfl (by omega)
  obtain ⟨I1, -, k1⟩ := IMem.call hW hlim h16 hI hf
    (fun x hx => by have := prod_out (a := top + 18446744073709551464#64) r10 hx; omega) hst hc
  have hnM := hf.1
  have hn1 := hf.2.1
  have ko : ∀ x : Word, x.toNat < (env.next M).toNat → M1.getMem x = M.getMem x := fun x hx' =>
    fkeep hf (.inl (by omega)) (.inl hx') (fun e => by rw [e] at hx'; omega) fun h => by
      have := prod_out (a := top + 18446744073709551464#64) r10 h; omega
  have kf : ∀ b : Word, top.toNat - 224 ≤ b.toNat → b.toNat + 24 ≤ top.toNat - 152 → FormT env M b →
      FormT env M1 b := fun b l1 l2 hb => by
    have ft := hb.foot
    exact FormT.keep hb hnM (fun x m1 m2 => k1 x (by omega) fun h => by
      have := prod_out (a := top + 18446744073709551464#64) r10 h; omega)
      fun x m1 m2 => ko x (by rcases ft with h | ⟨-, h, -⟩ <;> omega)
  exact ⟨I1, ⟨kf _ (by omega) (by omega) hV.1, kf _ (by omega) (by omega) hV.2⟩,
    TermAlT.formT_of e a hge (Nat.le_refl _) hn1 hE (.inr ⟨by omega, by omega⟩) (by omega)⟩

/-- `values`, the slice of the two `Form`s at `top - 224`. -/
theorem values_ok {m M : MachineState} {top : Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (hV : VMem env top M) :
    ConcatFormT.SliceFT env M (top + 18446744073709550368#64) (top + 18446744073709551392#64) 2#64 := by
  have htl := hW.top_le
  have q := fun c k (hc : (c : Word).toNat + k = 2 ^ 64) (hk : k ≤ 1248) => top_sub (top := top) hc (by omega)
  have a224 := q 18446744073709551392#64 224 rfl (by omega)
  have a1248 := q 18446744073709550368#64 1248 rfl (by omega)
  have h2 : (2#64 : Word).toNat = 2 := rfl
  refine .inr ⟨.inr ⟨by omega, by rw [h2]; omega⟩, .inr (by omega), fun j hj => ?_⟩
  rw [h2] at hj
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · simpa using hV.1
  · have e : top + 18446744073709551392#64 + BitVec.ofNat 64 (24 * 1) = top + 18446744073709551416#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [e]; exact hV.2

/-- **`memory_if`'s precondition**: `self`, the address `top - 152`, `values`. -/
theorem mi_pre {m M : MachineState} {top ret D J : Word} {regs R : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hI : IMem env top ret regs m D J M)
    (hV : VMem env top M) (hF : FormT env M (top + 18446744073709551464#64))
    (r2 : R .x2 = top + 18446744073709550368#64) (r10 : R .x10 = top + 18446744073709550416#64)
    (r12 : R .x12 = top + 18446744073709551464#64) (r14 : R .x14 = top + 18446744073709551392#64) :
    MemoryIfT.PreS env R M := by
  have htl := hW.top_le
  obtain ⟨-, -, -, -, -, -, -, t1200, t1248⟩ := FlushesKeccakPushT.pnat (top := top) (by omega)
  have a152 := top_sub (top := top) (c := 18446744073709551464#64) (k := 152) rfl (by omega)
  obtain ⟨N, hK⟩ := hI.1.1.2
  rw [MemoryIfT.preS_eq]
  unfold MemoryIfT.PreT
  rw [r2, r10, r12, r14]
  exact ⟨hK.flushesT ⟨by omega, by omega⟩, by omega, hK.1, ⟨by omega, by omega⟩, hF, values_ok hW hlim hV⟩

/-- **`memory`'s precondition**: `self`, the address `top - 152`, `values`. -/
theorem m_pre {m M : MachineState} {top ret D J : Word} {regs R : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hI : IMem env top ret regs m D J M)
    (hV : VMem env top M) (hF : FormT env M (top + 18446744073709551464#64))
    (r2 : R .x2 = top + 18446744073709550368#64) (r10 : R .x10 = top + 18446744073709550416#64)
    (r11 : R .x11 = top + 18446744073709551464#64) (r13 : R .x13 = top + 18446744073709551392#64) :
    MemoryT.PreS env R M := by
  have htl := hW.top_le
  obtain ⟨-, -, -, -, -, -, -, t1200, t1248⟩ := FlushesKeccakPushT.pnat (top := top) (by omega)
  have a152 := top_sub (top := top) (c := 18446744073709551464#64) (k := 152) rfl (by omega)
  obtain ⟨N, hK⟩ := hI.1.1.2
  rw [MemoryT.preS_eq]
  unfold MemoryT.PreT
  rw [r2, r10, r11, r13]
  exact ⟨hK.flushesT ⟨by omega, by omega⟩, by omega, hK.1, ⟨by omega, by omega⟩, hF, values_ok hW hlim hV⟩

/-- **A `Flushes` step on `self`** (`memory_if`, `memory`) keeps `IMem`: `KInv.step`, the spare-slot writes fresh. -/
theorem IMem.flush {m M M1 : MachineState} {top ret D J : Word} {regs R' r1 : Reg → Word}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hI : IMem env top ret regs m D J M) (r10 : R' .x10 = top + 18446744073709550416#64)
    (hf : env.Frame (top + 18446744073709550368#64) (PairT.OutT R' M) M M1) (hst : env.Static M1)
    (hpost : FPost env R' M r1 M1) (hc : M1.code = M.code) : IMem env top ret regs m D J M1 := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨-, -, -, -, -, -, t1232, t1200, t1248⟩ := FlushesKeccakPushT.pnat (top := top) (by omega)
  obtain ⟨⟨⟨hM, N, hK⟩, hs, hd⟩, hj⟩ := hI
  have hx := hM.1.2.1
  have hmM := hM.1.1
  have n1 := hf.1
  have x1 := hf.2.1
  have ho : ∀ x : Word, PairT.OutT R' M x → (top.toNat - 1200 ≤ x.toNat ∧ x.toNat < top.toNat - 1152) ∨
      ((env.next m).toNat ≤ x.toNat ∧ x.toNat < (env.next M).toNat) := fun x hx' => by
    unfold PairT.OutT at hx'
    rw [r10] at hx'
    rcases hx' with hx' | hx'
    · unfold InRange at hx'; omega
    · exact .inr (hK.slot hx')
  have kp : ∀ x : Word, top.toNat - 1248 ≤ x.toNat →
      (x.toNat < top.toNat - 1200 ∨ top.toNat - 1152 ≤ x.toNat) → M1.getMem x = M.getMem x := fun x l1 l2 =>
    fkeep hf (.inr (by omega)) (.inr (by omega)) (fun h => by rw [h] at l1; omega) fun h => by
      rcases ho x h with h' | h' <;> omega
  unfold FPost StateDerivedT.PostT at hpost
  rw [r10] at hpost
  obtain ⟨hF1, -, -, k1, k2⟩ := hpost
  have q := fun c k (hc : (c : Word).toNat + k = 2 ^ 64) (hk : k ≤ 1248) => top_sub (top := top) hc (by omega)
  refine ⟨⟨⟨hM.call (K := 104) (Runtime.SavedT.slots_le) (by omega) (by omega) hf hc hst (fun x hx' => ?_)
    (fun x l1 l2 => kp x (by omega) (.inr (by omega))), _, hK.step hmM hF1 k1 k2⟩, ?_, ?_⟩, ?_⟩
  · rcases ho x hx' with h | h
    · exact Tactic.mw_stack ⟨by omega, by omega⟩
    · exact Tactic.mw_fresh ⟨h.1, by omega⟩
  · rw [kp _ (by omega) (.inl (by omega))]; exact hs
  · rw [kp _ (by rw [q _ 1224 rfl (by omega)]; omega) (.inl (by rw [q _ 1224 rfl (by omega)]; omega))]; exact hd
  · rw [kp _ (by rw [q _ 1216 rfl (by omega)]; omega) (.inl (by rw [q _ 1216 rfl (by omega)]; omega))]; exact hj

/-- The cursors' increments (labels 253 to 256). -/
theorem next_regs {top D X8 X25 : Word} {k : Nat} (hk : k < 13) (htl : top.toNat ≤ 0xc0000000)
    (h1248 : 1248 ≤ top.toNat) (r8 : X8.toNat = top.toNat - 720 + 32 * k)
    (r25 : X25.toNat = top.toNat - 1136 + 32 * k) :
    BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) ∧
      D + BitVec.ofNat 64 (8 * k) + 8#64 = D + BitVec.ofNat 64 (8 * (k + 1)) ∧
      (X8 + 32#64).toNat = top.toNat - 720 + 32 * (k + 1) ∧
      (X25 + 32#64).toNat = top.toNat - 1136 + 32 * (k + 1) := by
  refine ⟨BitVec.eq_of_toNat_eq ?_, ?_, ?_, ?_⟩
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [toNat_add_ofNat (by omega), r8]; omega
  · rw [toNat_add_ofNat (by omega), r25]; omega

/-- **What follows the body of cell `k`**: the head at cell `k + 1` (pc 517) unless it was the last, and the outer
    test (pc 429). -/
def NCont (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (D J : Word) (k : Nat) : Prop :=
  (k + 1 < 13 → ∀ R M, IRegs top D (k + 1) R → R .x22 = 13#64 → IMem env top ret regs m D J M →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 517, ret, top⟩ :: rest, R, M⟩) ∧
  (∀ R M, R .x2 = top + 18446744073709550368#64 → R .x22 = 13#64 → R .x27 = top + 18446744073709551416#64 →
    IMem env top ret regs m D J M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 429, ret, top⟩ :: rest, R, M⟩)

set_option rv_sym.heap true in
/-- **`prod` and `memory_if`** (labels 239 to 257), then the increments and the test. -/
theorem pMI {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needP needI : Nat} (hnP : 1248 + needP ≤ need) (hnI : 1248 + needI ≤ need)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hmi : HoldsT env p L.memoryIf.idx needI (MemoryIfT.PreS env) (FPost env) PairT.OutT AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {D J : Word} {k : Nat} (hk13 : k < 13) (hk : NCont env p i Q ret top rest regs m D J k) :
    MCont env p i Q ret top rest regs m D J k 479 fun _ => True := by
  intro R M hR _ hI hV
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hI.1.1.1.2.1 hI.1.1.1.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨r2, r9, r23, r27, r8, r25⟩ := hR
  replace hI : True → IMem env top ret regs m D J M := fun _ => hI
  replace hV : True → VMem env top M := fun _ => hV
  have hR' := And.intro r2 (And.intro r9 (And.intro r23 r27))
  rv_introT hR'
  rv_symT hp stop [517, 429] through * with [hL, hnP, hnI] using [hprod, hmi]
  · exact (hI trivial).1.1.1.2.2.1
  · exact (hI trivial).1.1.1.1.2.1
  all_goals
    obtain ⟨I1, V1, F1⟩ := prod_ok hW hlim h16 (hI trivial) (hV trivial) hret1_14 hret1_16 ⟨hret1_17, hret1_18⟩
      hret1_15 hret1_19
  · exact mi_pre hW hlim h16 I1 V1 F1 rfl rfl rfl rfl
  all_goals
    have I2 := IMem.flush hW hlim h16 I1 rfl hret2_14 hret2_15 hret2_16 hret2_17
    obtain ⟨n9, n23, n8, n25⟩ := next_regs (D := D) hk13 htl (by omega) r8 r25
  · exact hk.2 _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x22]) (by rw [Tactic.rf_get_x27]) I2
  · refine hk.1 ?_ _ _ ⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x9]; exact n9,
      by rw [Tactic.rf_get_x23]; exact n23, by rw [Tactic.rf_get_x27], by rw [Tactic.rf_get_x8]; exact n8,
      by rw [Tactic.rf_get_x25]; exact n25⟩
      (by rw [Tactic.rf_get_x22]) I2
    rw [n9] at hc
    by_contra h
    exact hc (by congr 1; omega)

set_option rv_sym.heap true in
/-- **`prod` and `memory`** (labels 312 to 320, then 253 to 257), then the increments and the test. -/
theorem pM {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needP needM : Nat} (hnP : 1248 + needP ≤ need) (hnM : 1248 + needM ≤ need)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hm : HoldsT env p L.memory.idx needM (MemoryT.PreS env) (FPost env) PairT.OutT AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {D J : Word} {k : Nat} (hk13 : k < 13) (hk : NCont env p i Q ret top rest regs m D J k) :
    MCont env p i Q ret top rest regs m D J k 625
      fun R => R .x22 = 13#64 ∧ R .x10 = top + 18446744073709551464#64 := by
  intro R M hR hE hI hV
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hI.1.1.1.2.1 hI.1.1.1.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨r2, r9, r23, r27, r8, r25⟩ := hR
  obtain ⟨r22, r10⟩ := hE
  replace hI : True → IMem env top ret regs m D J M := fun _ => hI
  replace hV : True → VMem env top M := fun _ => hV
  have hR' := And.intro r2 (And.intro r9 (And.intro r23 (And.intro r27 (And.intro r22 r10))))
  rv_introT hR'
  rv_symT hp stop [517, 429] through * with [hL, hnP, hnM] using [hprod, hm]
  · exact (hI trivial).1.1.1.2.2.1
  · exact (hI trivial).1.1.1.1.2.1
  all_goals
    obtain ⟨I1, V1, F1⟩ := prod_ok hW hlim h16 (hI trivial) (hV trivial) hret1_14 hret1_16 ⟨hret1_17, hret1_18⟩
      hret1_15 hret1_19
  · exact m_pre hW hlim h16 I1 V1 F1 rfl rfl rfl rfl
  all_goals
    have I2 := IMem.flush hW hlim h16 I1 rfl hret2_14 hret2_15 hret2_16 hret2_17
    obtain ⟨n9, n23, n8, n25⟩ := next_regs (D := D) hk13 htl (by omega) r8 r25
  · exact hk.2 _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x22]) (by rw [Tactic.rf_get_x27]) I2
  · refine hk.1 ?_ _ _ ⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x9]; exact n9,
      by rw [Tactic.rf_get_x23]; exact n23, by rw [Tactic.rf_get_x27], by rw [Tactic.rf_get_x8]; exact n8,
      by rw [Tactic.rf_get_x25]; exact n25⟩
      (by rw [Tactic.rf_get_x22]) I2
    rw [n9] at hc
    by_contra h
    exact hc (by congr 1; omega)

end Rv64mc.Proof.Layout.FlushesKeccakStepT
