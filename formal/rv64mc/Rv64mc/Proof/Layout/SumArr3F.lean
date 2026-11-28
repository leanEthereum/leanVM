/-
  Rv64mc.Proof.Layout.SumArr3F

  `<Form>::sum::<[Form; 3]>` computes `Model.formSumRust`: `SumArr3T`'s run over `add`'s functional contract with
  its ghosts chosen by the state (`FormAddG`), the running sum at `top - 72` a `self` value
  (`AddScaledVals.SelfV`) in `[NEXT at entry, NEXT)`. The array's three `Form`s lie in a region `[lo2, hi2)` below
  `NEXT` at entry (`ArrV`), so each is `other` for `add` (`ex_at`): the running sum's buffer is fresh or empty and its
  header on this frame. The sum is moved with its header (`step_v`, `fin_v`).

  ## Main definitions

  * `ArrV`, `PreF`, `PostF`, `SpecF`, `specW`

  ## Main results

  * `zero_v`, `ex_at`, `step_v`, `fin_v`, `totalF`
-/

import Rv64mc.Proof.Layout.SumArr3T
import Rv64mc.Proof.Layout.FormAddG

namespace Rv64mc.Proof.Layout.SumArr3F

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormReprT (FormT FormsT)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.MemoryIfT (APre APost Fresh40)
open Rv64mc.Proof.Layout.SumArr3T (PreT PostT OutT saved cp cp_get cp_self Slots Inv zero_ok k0 pre_at after step fin
  fin_eq fin_ok arr_ok saved_top)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.AddScaledF (OthV Hide hide_iff)
open Rv64mc.Proof.Layout.FormAddG (Extra)
open Rv64mc.Gen.Verifier.Layout.Form.SumArrFormN3 (Link tmpl)
open LeanVM.Protocol.Verifier (Form)

variable {env : Env}

/-- **The array's values**: the three `Form`s at `a1`, `a1 + 24`, `a1 + 48` in `[lo2, hi2)`, below `NEXT`, their
    indices below `2^64`. -/
def ArrV (env : Env) (f0 f1 f2 : Form) (lo2 hi2 : Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  FormIn lo2 hi2 m (regs .x11) f0 ∧ FormIn lo2 hi2 m (regs .x11 + 24#64) f1 ∧
    FormIn lo2 hi2 m (regs .x11 + 48#64) f2 ∧ hi2.toNat ≤ (env.next m).toNat ∧
    ∀ f ∈ [f0, f1, f2], ∀ t ∈ f.terms, ∀ i ∈ t.1, i < 2 ^ 64

/-- **The functional precondition**: `SumArr3T.PreT` and the array's values. -/
def PreF (env : Env) (f0 f1 f2 : Form) (lo2 hi2 : Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ ArrV env f0 f1 f2 lo2 hi2 regs m

/-- **The functional postcondition**: `SumArr3T.PostT`, `sret` holding `formSumRust [f0, f1, f2]` as a `self`
    value whose buffers were allocated by the call. -/
def PostF (env : Env) (f0 f1 f2 : Form) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ SelfV env (env.next m) (regs .x10) m' (Model.formSumRust [f0, f1, f2]).terms

/-- **The functional total contract of `<Form>::sum::<[Form; 3]>`.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ f0 f1 f2 lo2 hi2, HoldsT env p i need (PreF env f0 f1 f2 lo2 hi2) (PostF env f0 f1 f2) OutT AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ f0 f1 f2 lo2 hi2, HoldsW env p i need (PreF env f0 f1 f2 lo2 hi2) (PostF env f0 f1 f2) OutT

theorem ofF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  fun f0 f1 f2 lo2 hi2 => (h f0 f1 f2 lo2 hi2).holds_abort_code

@[irreducible] def PreFS (env : Env) (f0 f1 f2 : Form) (lo2 hi2 : Word) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  PreF env f0 f1 f2 lo2 hi2 regs m

@[irreducible] def PostFS (env : Env) (f0 f1 f2 : Form) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostF env f0 f1 f2 regs m r' m'

/-! ## The running sum -/

/-- **`Form::zero()` is a `self` value.** -/
theorem zero_v {M : MachineState} {lo a : Word} (hc : M.getMem a = 0#64) (hp : M.getMem (a + 8#64) = 8#64)
    (hl : M.getMem (a + 16#64) = 0#64) : SelfV env lo a M ({} : Form).terms := by
  refine ⟨⟨8#64, 0, ⟨hp, by rw [vecCap_eq, hc], by rw [vecLen_eq, hl]; rfl, Nat.le_refl _, by decide,
    by simp, fun k hk => by simp at hk⟩, .inl rfl⟩, fun t ht => by simp at ht⟩

/-- **The array's element at `o` is `other` for `add`**, the running sum at `top - 72` holding `A`. -/
theorem ex_at {m M N S : MachineState} {top o o8 o16 lo2 hi2 : Word} {R : Reg → Word} {A fk : Form}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 96 ≤ top.toNat)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hI : Inv env m S M top)
    (hS : SelfV env (env.next m) (top + 18446744073709551544#64) M A.terms)
    (ho : top.toNat ≤ o.toNat) (ho2 : o.toNat + 24 ≤ 0xc0000000) (hf : FormIn lo2 hi2 m o fk)
    (hh : hi2.toNat ≤ (env.next m).toNat) (hidx : ∀ t ∈ fk.terms, ∀ i ∈ t.1, i < 2 ^ 64)
    (hN : ∀ x : Word, top.toNat ≤ x.toNat → N.getMem x = m.getMem x) (e8 : o8 = o + 8#64) (e16 : o16 = o + 16#64)
    (r11 : R .x11 = top + 18446744073709551544#64) (r12 : R .x12 = N.getMem o8) (r13 : R .x13 = N.getMem o16) :
    Extra env A fk.terms (env.next m) lo2 hi2 R M := by
  have hlay := env.layout
  have htl := hW.top_le
  have t72 := top_sub (top := top) (c := 18446744073709551544#64) (k := 72) rfl (by omega)
  obtain ⟨hF, -, -, hb⟩ := hI
  have kM := k0 hF (by omega)
  have x8 : (o + 8#64).toNat = o.toNat + 8 := toNat_add_ofNat (by omega)
  have x16 : (o + 16#64).toNat = o.toNat + 16 := toNat_add_ofNat (by omega)
  have hfM : FormIn lo2 hi2 M o fk := FormInKeep.formIn_keep hf
    (fun j hj => kM _ (.inr (by rw [toNat_add_ofNat (by omega)]; omega)))
    fun b _ h2 => kM b (.inl (by omega))
  obtain ⟨q, cap, hv, -⟩ := hfM
  have q12 : R .x12 = q := by
    rw [r12, e8, hN _ (by omega), ← kM _ (.inr (by omega)), ← vecPtr_eq]; exact hv.ptr_eq
  have q13 : R .x13 = BitVec.ofNat 64 fk.terms.length := by
    rw [r13, e16, hN _ (by omega), ← kM _ (.inr (by omega)), ← vecLen_eq]; exact hv.len_eq
  have hn := hF.1
  refine ⟨by rw [r11]; exact hS, by omega, ⟨by rw [q12]; exact hv.elems, by omega, hidx, ?_, ?_⟩, ?_⟩
  · rw [r11]; exact .inl (by omega)
  · rw [r11]
    unfold Fresh40 at hb
    rcases hb with h0 | ⟨h1, -⟩
    · exact .inl h0
    · exact .inr (.inl (by omega))
  · rw [q13]; have := hv.len_le; have := hv.cap_lt
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

/-- **The sum moved to `top - 72`** by the copies before the next `add`. -/
theorem step_v {m' : MachineState} {top v0 v8 v16 lo : Word} {acc : List (List Nat × E)}
    (htl : top.toNat ≤ 0xc0000000) (hlim : env.stackLimit.toNat + 96 ≤ top.toNat)
    (hnx : (env.next m').toNat ≤ env.heapEnd.toNat)
    (G : SelfV env lo (top + 18446744073709551520#64) m' acc) :
    SelfV env lo (top + 18446744073709551544#64)
      (cp m' top (m'.getMem (top + 18446744073709551520#64)) (m'.getMem (top + 18446744073709551528#64))
        (m'.getMem (top + 18446744073709551536#64)) v0 v8 v16) acc := by
  have hlay := env.layout
  have t96 := top_sub (top := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have t72 := top_sub (top := top) (c := 18446744073709551544#64) (k := 72) rfl (by omega)
  obtain ⟨c0, c8, c16⟩ := cp_self (M := m') (top := top) (u0 := m'.getMem (top + 18446744073709551520#64))
    (u8 := m'.getMem (top + 18446744073709551528#64)) (u16 := m'.getMem (top + 18446744073709551536#64)) (v0 := v0)
    (v8 := v8) (v16 := v16) (by omega)
  have nC : env.next (cp m' top (m'.getMem (top + 18446744073709551520#64)) (m'.getMem (top + 18446744073709551528#64))
      (m'.getMem (top + 18446744073709551536#64)) v0 v8 v16) = env.next m' := cp_get (by omega) (.inl (by omega))
  refine FormAddF.selfV_move G (fun j hj => ?_) (fun b hb => cp_get (by omega) (.inl (by omega))) (by rw [nC])
    (by omega)
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · simpa using c0
  · simpa [BitVec.add_assoc] using c8
  · simpa [BitVec.add_assoc] using c16

/-- **The sum moved to `sret`** by the return's stores. -/
theorem fin_v {m3 : MachineState} {top a lo : Word} {acc : List (List Nat × E)}
    (htl : top.toNat ≤ 0xc0000000) (hlim : env.stackLimit.toNat + 96 ≤ top.toNat)
    (hnx : (env.next m3).toNat ≤ env.heapEnd.toNat) (ha : top.toNat ≤ a.toNat) (ha2 : a.toNat + 24 ≤ 0xc0000000)
    (G : SelfV env lo (top + 18446744073709551520#64) m3 acc) : SelfV env lo a (fin m3 top a) acc := by
  have hlay := env.layout
  have t96 := top_sub (top := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have a8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
  have a16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
  have gM : ∀ x : Word, x.toNat < a.toNat → (fin m3 top a).getMem x = m3.getMem x := fun x hx => by
    rw [fin_eq, get_ne (by omega), get_ne (by omega), get_ne (by omega)]
  have nM : env.next (fin m3 top a) = env.next m3 := gM _ (by omega)
  refine FormAddF.selfV_move G (fun j hj => ?_) (fun b hb => gM b (by omega)) (by rw [nM]) (by omega)
  rw [fin_eq]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · simp only [Nat.mul_zero, BitVec.add_zero]
    rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
  · simp only [Nat.mul_one, BitVec.add_assoc]
    rw [get_ne (by omega), MachineState.getMem_setMem_eq]; rfl
  · simp only [BitVec.add_assoc]
    rw [MachineState.getMem_setMem_eq]; rfl

set_option rv_sym.heap true in
/-- The run, its pre- and postcondition sealed. -/
theorem totalS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA : Nat} (hnA : 96 + needA ≤ need) (hadd : FormAddG.SpecG env p L.add.idx needA)
    (f0 f1 f2 : Form) (lo2 hi2 : Word) :
    HoldsT env p i need (PreFS env f0 f1 f2 lo2 hi2) (PostFS env f0 f1 f2) OutT AbortStop := by
  have hadd' : ∀ lo, HoldsT env p L.add.idx needA
      (fun regs m => APre env regs m ∧ Hide (∃ f os lo2 hi2, Extra env f os lo lo2 hi2 regs m))
      (fun regs m r' m' => APost env regs m r' m' ∧ Hide (∀ f os lo2 hi2, Extra env f os lo lo2 hi2 regs m →
        SelfV env lo (regs .x10) m' (Model.addRust f ⟨os⟩).terms)) FormAddT.OutT AbortStop := hadd
  rv_autoT hp with [hL, hnA] using [hadd' (env.next m)]
  all_goals
    have hPF : PreF env f0 f1 f2 lo2 hi2 regs m := by unfold PreFS at hpre_6; exact hpre_6
    have hP : PreT env regs m := hPF.1
    have hA := hPF.2
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
    have htl := hpre_8.top_le
    have hna := hpre_8.nextAddr_ge
    have ha := hP.2.2.1
    have hs := hP.1
    have hsa := hP.2.1
    rw [hpre_2] at ha hs
    unfold StackObj at ha hs
    have hal := (arr_ok hP.2.2.2).1
  all_goals try (rw [inWindow_iff]; omega)
  all_goals try (rw [inWindow_iff]; simp only [toNat_add_ofNat (show (regs .x11).toNat + 8 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 16 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 24 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 32 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 40 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 48 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 56 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 64 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x10).toNat + 8 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x10).toNat + 16 < 2 ^ 64 by omega)]; omega)
  all_goals try (simp only [toNat_add_ofNat (show (regs .x11).toNat + 8 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 16 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 24 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 32 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 40 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 48 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 56 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x11).toNat + 64 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x10).toNat + 8 < 2 ^ 64 by omega),
    toNat_add_ofNat (show (regs .x10).toNat + 16 < 2 ^ 64 by omega)]; omega)
  all_goals try omega
  all_goals
    obtain ⟨-, E0, E1, E2⟩ := arr_ok hP.2.2.2
    obtain ⟨A0, A1, A2, hh, hidx⟩ := hA
    have I0 := zero_ok (m := m) (top := top) (ret := ret) (regs := regs)
      (v0 := (saved m top ret regs).getMem (regs .x11)) (v8 := (saved m top ret regs).getMem (regs .x11 + 8#64))
      (v16 := (saved m top ret regs).getMem (regs .x11 + 16#64)) hpre_8 hpre_7 hlim hpre_5
    obtain ⟨z0, z8, z16⟩ := cp_self (M := saved m top ret regs) (top := top) (u0 := 0#64) (u8 := 8#64)
      (u16 := 0#64) (v0 := (saved m top ret regs).getMem (regs .x11))
      (v8 := (saved m top ret regs).getMem (regs .x11 + 8#64))
      (v16 := (saved m top ret regs).getMem (regs .x11 + 16#64)) (by omega)
    have V0 := zero_v (env := env) (lo := env.next m) z0 z8 z16
  · unfold APre
    refine pre_at (N := saved m top ret regs) hpre_8 hpre_7 hlim I0 (by omega) (by omega) E0
      (saved_top (by omega)) rfl rfl ?_ ?_ ?_ ?_ ?_
    all_goals rfl
  · refine hide_iff.2 ⟨{}, f0.terms, lo2, hi2, ex_at (N := saved m top ret regs) hpre_8 hlim hpre_5 I0 V0
      (by omega) (by omega) A0 hh (hidx f0 (by simp)) (saved_top (by omega)) rfl rfl ?_ ?_ ?_⟩
    all_goals rfl
  all_goals
    obtain ⟨F1, S1, G1, B1⟩ := after hpre_8 hlim I0 hret1_14 hret1_16 rfl rfl rfl
    have W1 : SelfV env (env.next m) (top + 18446744073709551520#64) m1 (Model.addRust {} f0).terms :=
      (hide_iff.1 hret1_17) _ _ _ _ (ex_at (N := saved m top ret regs) hpre_8 hlim hpre_5 I0 V0
        (by omega) (by omega) A0 hh (hidx f0 (by simp)) (saved_top (by omega)) rfl rfl rfl rfl rfl)
    have I1 := SumArr3T.step (v0 := m1.getMem (regs .x11 + 24#64)) (v8 := m1.getMem (regs .x11 + 32#64))
      (v16 := m1.getMem (regs .x11 + 40#64)) hpre_8 hpre_7 hlim F1 S1 G1 B1
    have V1 := step_v (v0 := m1.getMem (regs .x11 + 24#64)) (v8 := m1.getMem (regs .x11 + 32#64))
      (v16 := m1.getMem (regs .x11 + 40#64)) htl hlim F1.2.1 W1
    have e1 := toNat_add_ofNat (a := regs .x11) (k := 24) (by omega)
  · unfold APre
    refine pre_at (N := m1) (o := regs .x11 + 24#64) hpre_8 hpre_7 hlim I1 (by rw [e1]; omega) (by rw [e1]; omega) E1
      (fun x hx => k0 F1 (by omega) x (.inr hx)) (by rw [BitVec.add_assoc]) (by rw [BitVec.add_assoc])
      ?_ ?_ ?_ ?_ ?_
    all_goals rfl
  · refine hide_iff.2 ⟨_, f1.terms, lo2, hi2, ex_at (N := m1) (o := regs .x11 + 24#64) hpre_8 hlim hpre_5 I1 V1
      (by rw [e1]; omega) (by rw [e1]; omega) A1 hh (hidx f1 (by simp)) (fun x hx => k0 F1 (by omega) x (.inr hx))
      (by rw [BitVec.add_assoc]) (by rw [BitVec.add_assoc]) ?_ ?_ ?_⟩
    all_goals rfl
  all_goals
    obtain ⟨F2, S2, G2, B2⟩ := after hpre_8 hlim I1 hret2_14 hret2_16 rfl rfl rfl
    have W2 : SelfV env (env.next m) (top + 18446744073709551520#64) m2
        (Model.addRust (Model.addRust {} f0) f1).terms :=
      (hide_iff.1 hret2_17) _ _ _ _ (ex_at (N := m1) (o := regs .x11 + 24#64) hpre_8 hlim hpre_5 I1 V1
        (by rw [e1]; omega) (by rw [e1]; omega) A1 hh (hidx f1 (by simp)) (fun x hx => k0 F1 (by omega) x (.inr hx))
        (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) rfl rfl rfl)
    have I2 := SumArr3T.step (v0 := m2.getMem (regs .x11 + 48#64)) (v8 := m2.getMem (regs .x11 + 56#64))
      (v16 := m2.getMem (regs .x11 + 64#64)) hpre_8 hpre_7 hlim F2 S2 G2 B2
    have V2 := step_v (v0 := m2.getMem (regs .x11 + 48#64)) (v8 := m2.getMem (regs .x11 + 56#64))
      (v16 := m2.getMem (regs .x11 + 64#64)) htl hlim F2.2.1 W2
    have e2 := toNat_add_ofNat (a := regs .x11) (k := 48) (by omega)
  · unfold APre
    refine pre_at (N := m2) (o := regs .x11 + 48#64) hpre_8 hpre_7 hlim I2 (by rw [e2]; omega) (by rw [e2]; omega) E2
      (fun x hx => k0 F2 (by omega) x (.inr hx)) (by rw [BitVec.add_assoc]) (by rw [BitVec.add_assoc])
      ?_ ?_ ?_ ?_ ?_
    all_goals rfl
  · refine hide_iff.2 ⟨_, f2.terms, lo2, hi2, ex_at (N := m2) (o := regs .x11 + 48#64) hpre_8 hlim hpre_5 I2 V2
      (by rw [e2]; omega) (by rw [e2]; omega) A2 hh (hidx f2 (by simp)) (fun x hx => k0 F2 (by omega) x (.inr hx))
      (by rw [BitVec.add_assoc]) (by rw [BitVec.add_assoc]) ?_ ?_ ?_⟩
    all_goals rfl
  all_goals
    obtain ⟨F3, S3, G3, B3⟩ := after hpre_8 hlim I2 hret3_14 hret3_16 rfl rfl rfl
    have W3 : SelfV env (env.next m) (top + 18446744073709551520#64) m3
        (Model.formSumRust [f0, f1, f2]).terms :=
      (hide_iff.1 hret3_17) _ _ _ _ (ex_at (N := m2) (o := regs .x11 + 48#64) hpre_8 hlim hpre_5 I2 V2
        (by rw [e2]; omega) (by rw [e2]; omega) A2 hh (hidx f2 (by simp)) (fun x hx => k0 F2 (by omega) x (.inr hx))
        (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) rfl rfl rfl)
    obtain ⟨hPost, hSt, F, s8, s16, s24⟩ := fin_ok hpre_8 hlim hP hpre_2 F3 S3 G3 B3 hret3_15
    have V3 := fin_v (a := regs .x10) htl hlim F3.2.1 (by omega) (by omega) W3
  all_goals rw [← fin_eq (m3 := m3) (top := top) (a := regs .x10)]
  · rw [Tactic.rf_get_x1]; exact s8
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, F, hSt, ?_⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]; exact s16
    · rw [Tactic.rf_get_x9]; exact s24
    · rw [Tactic.rf_get_x18]
    · rw [Tactic.rf_get_x19]
    · rw [Tactic.rf_get_x20]
    · rw [Tactic.rf_get_x21]
    · rw [Tactic.rf_get_x22]
    · rw [Tactic.rf_get_x23]
    · rw [Tactic.rf_get_x24]
    · rw [Tactic.rf_get_x25]
    · rw [Tactic.rf_get_x26]
    · rw [Tactic.rf_get_x27]
    · unfold PostFS PostF; exact ⟨hPost _, V3⟩

/-- **`<Form>::sum::<[Form; 3]>` computes `Model.formSumRust`**, with 96 bytes of stack beyond `add`'s. -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA : Nat} (hnA : 96 + needA ≤ need) (hadd : FormAddF.SpecF env p L.add.idx needA) :
    SpecF env p i need := fun f0 f1 f2 lo2 hi2 =>
  Isa.TContract.mono (totalS env p i L hp hL hnA (FormAddG.specG_of hadd) f0 f1 f2 lo2 hi2)
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, by unfold PreFS; exact hP, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hP⟩, hc⟩ => ⟨⟨ha, hf, hs, by unfold PostFS at hP; exact hP⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Layout.SumArr3F

/-- info: 'Rv64mc.Proof.Layout.SumArr3F.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.SumArr3F.totalF
