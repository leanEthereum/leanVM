/-
  Rv64mc.Proof.Layout.SumChainPartsT

  The parts of `<Form>::sum` over `array::IntoIter<Form, 3>.chain(array::IntoIter<Form, 2>)` (function 203) that
  need no loop (`SumChainT` proves the function). Its frame is 272 bytes: the thirteen saved words from `top - 8` to
  `top - 104` (`Slots`), `other`'s copy at `top - 128`, `self` at `top - 152`, `add`'s result at `top - 176`, and
  the iterator being walked at `top - 264` (alive range, then the elements from `top - 248`, `el`).

  The sum is kept in registers between the `add`s (`FormRegT.FormR`, `FreshR`). `pre_add` gives `add`'s
  precondition (the stores `ch`: the element's header copied to `top - 128`, the sum's to `top - 152`), `post_add`
  the state after it, `store_ok` a store into the frame, `drop_ok` the `partial_drop` call, and `fin` the exit (from
  instruction 128): the sum stored at `sret`, a `Form` whose block the call allocated (`SumArr3T.PostT`).

  ## Main definitions

  * `IterF`, `PreT`, `SpecT`, `PreS`, `Slots`, `Base`, `Kept`, `fst`, `el`, `ElE`, `Elems`, `ch`

  ## Main results

  * `fin_ok`, `fin`, `pre_add`, `Elems.keep`, `post_add`, `store_ok`, `drop_ok`
-/

import Rv64mc.Proof.Layout.SumFlatT
import Rv64mc.Gen.Tmpl.Verifier.Layout.Form.SumChainIntoIterFormN3IntoIterFormN2

namespace Rv64mc.Proof.Layout.SumChainPartsT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.MemoryIfT (APre APost Fresh40)
open Rv64mc.Proof.Layout.FormRegT (FormR FreshR)
open Rv64mc.Proof.Layout.SumArr3T (PostT OutT)
open Rv64mc.Proof.Layout.SumFlatT (elem_keep)
open Rv64mc.Gen.Verifier.Layout.Form.SumChainIntoIterFormN3IntoIterFormN2 (Link tmpl)

variable {env : Env}

/-- **The `array::IntoIter<Form, n>` at `a`**: its alive range `[start, end)` (at `a`, `a + 8`) within `n`, each of
    its `n` elements (from `a + 16`) a `Form`. -/
def IterF (env : Env) (m : MachineState) (a : Word) (n : Nat) : Prop :=
  (m.getMem a).toNat ≤ (m.getMem (a + 8#64)).toNat ∧ (m.getMem (a + 8#64)).toNat ≤ n ∧
    ∀ i, i < n → FormT env m (a + BitVec.ofNat 64 (24 * i + 16))

/-- The total precondition: `sret` (`a0`) and the chain (`a1`, 168 bytes) caller's frame objects, 8-byte aligned;
    the first iterator (at `a1 + 8`) `IterF` when its tag (`a1`) is `1`, the second (at `a1 + 104`) when its tag (at
    `a1 + 96`) is `1`. -/
def PreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  StackObj (regs .x2) (regs .x10) 24 ∧ (regs .x10).toNat % 8 = 0 ∧ StackObj (regs .x2) (regs .x11) 168 ∧
    (regs .x11).toNat % 8 = 0 ∧ (m.getMem (regs .x11) = 1#64 → IterF env m (regs .x11 + 8#64) 3) ∧
    (m.getMem (regs .x11 + 96#64) = 1#64 → IterF env m (regs .x11 + 104#64) 2)

/-- **The total contract of the sum over the chained iterators**, or the guest's abort. -/
def SpecT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) OutT AbortStop

/-- The precondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PreS (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := PreT env regs m

theorem preS_eq : PreS env = PreT env := by unfold PreS; rfl

/-- The thirteen saved words, from `top - 8` down to `top - 104`. -/
def Slots (M : MachineState) (top ret : Word) (regs : Reg → Word) : Prop :=
  M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    M.getMem (top + 18446744073709551576#64) = regs .x19 ∧ M.getMem (top + 18446744073709551568#64) = regs .x20 ∧
    M.getMem (top + 18446744073709551560#64) = regs .x21 ∧ M.getMem (top + 18446744073709551552#64) = regs .x22 ∧
    M.getMem (top + 18446744073709551544#64) = regs .x23 ∧ M.getMem (top + 18446744073709551536#64) = regs .x24 ∧
    M.getMem (top + 18446744073709551528#64) = regs .x25 ∧ M.getMem (top + 18446744073709551520#64) = regs .x26 ∧
    M.getMem (top + 18446744073709551512#64) = regs .x27

/-- The frame, the saved words, the static data and the code. -/
def Base (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (M : MachineState) : Prop :=
  env.Frame top Tactic.F m M ∧ Slots M top ret regs ∧ env.Static M ∧ M.code = m.code

/-- The registers at the exit: the stack pointer, `sret` in `s0`, the sum `(c, q, l)` in `s6`, `s7`, `s5`. -/
def Kept (top : Word) (regs R : Reg → Word) (c q l : Word) : Prop :=
  R .x2 = top + 18446744073709551344#64 ∧ R .x8 = regs .x10 ∧ R .x22 = c ∧ R .x23 = q ∧ R .x21 = l

/-- The sum's words stored at `sret`, sealed. -/
@[irreducible] def fst (M : MachineState) (a c q l : Word) : MachineState :=
  ((M.setMem a c).setMem (a + 8#64) q).setMem (a + 16#64) l

theorem fst_eq {M : MachineState} {a c q l : Word} :
    fst M a c q l = ((M.setMem a c).setMem (a + 8#64) q).setMem (a + 16#64) l := by unfold fst; rfl

/-- `top - k` for the saved words. -/
theorem offS {top : Word} (h : 272 ≤ top.toNat) :
    (top + 18446744073709551608#64).toNat = top.toNat - 8 ∧ (top + 18446744073709551600#64).toNat = top.toNat - 16 ∧
    (top + 18446744073709551592#64).toNat = top.toNat - 24 ∧ (top + 18446744073709551584#64).toNat = top.toNat - 32 ∧
    (top + 18446744073709551576#64).toNat = top.toNat - 40 ∧ (top + 18446744073709551568#64).toNat = top.toNat - 48 ∧
    (top + 18446744073709551560#64).toNat = top.toNat - 56 ∧ (top + 18446744073709551552#64).toNat = top.toNat - 64 ∧
    (top + 18446744073709551544#64).toNat = top.toNat - 72 ∧ (top + 18446744073709551536#64).toNat = top.toNat - 80 ∧
    (top + 18446744073709551528#64).toNat = top.toNat - 88 ∧ (top + 18446744073709551520#64).toNat = top.toNat - 96 ∧
    (top + 18446744073709551512#64).toNat = top.toNat - 104 :=
  ⟨top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega)⟩

/-- `top - k` for the frame's objects. -/
theorem offL {top : Word} (h : 272 ≤ top.toNat) :
    (top + 18446744073709551504#64).toNat = top.toNat - 112 ∧ (top + 18446744073709551496#64).toNat = top.toNat - 120 ∧
    (top + 18446744073709551488#64).toNat = top.toNat - 128 ∧ (top + 18446744073709551480#64).toNat = top.toNat - 136 ∧
    (top + 18446744073709551472#64).toNat = top.toNat - 144 ∧ (top + 18446744073709551464#64).toNat = top.toNat - 152 ∧
    (top + 18446744073709551456#64).toNat = top.toNat - 160 ∧ (top + 18446744073709551448#64).toNat = top.toNat - 168 ∧
    (top + 18446744073709551440#64).toNat = top.toNat - 176 ∧ (top + 18446744073709551368#64).toNat = top.toNat - 248 ∧
    (top + 18446744073709551360#64).toNat = top.toNat - 256 ∧ (top + 18446744073709551352#64).toNat = top.toNat - 264 ∧
    (top + 18446744073709551344#64).toNat = top.toNat - 272 :=
  ⟨top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega)⟩

/-- **The saved words are kept** by a memory agreeing on `[top - 104, top)`. -/
theorem Slots.keep {M M' : MachineState} {top ret : Word} {regs : Reg → Word} (h272 : 272 ≤ top.toNat)
    (h : Slots M top ret regs) (hk : ∀ x : Word, top.toNat - 104 ≤ x.toNat → x.toNat < top.toNat →
      M'.getMem x = M.getMem x) : Slots M' top ret regs := by
  have g : ∀ cc : Word, ∀ k, cc.toNat + k = 2 ^ 64 → 0 < k → k ≤ 104 → M'.getMem (top + cc) = M.getMem (top + cc) :=
    fun cc k hc h0 hk' => by
      have := top_sub (top := top) hc (by omega)
      exact hk _ (by omega) (by omega)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := h
  exact ⟨by rw [g _ 8 rfl (by omega) (by omega), s1], by rw [g _ 16 rfl (by omega) (by omega), s2],
    by rw [g _ 24 rfl (by omega) (by omega), s3], by rw [g _ 32 rfl (by omega) (by omega), s4],
    by rw [g _ 40 rfl (by omega) (by omega), s5], by rw [g _ 48 rfl (by omega) (by omega), s6],
    by rw [g _ 56 rfl (by omega) (by omega), s7], by rw [g _ 64 rfl (by omega) (by omega), s8],
    by rw [g _ 72 rfl (by omega) (by omega), s9], by rw [g _ 80 rfl (by omega) (by omega), s10],
    by rw [g _ 88 rfl (by omega) (by omega), s11], by rw [g _ 96 rfl (by omega) (by omega), s12],
    by rw [g _ 104 rfl (by omega) (by omega), s13]⟩

/-- **The return**: the sum `(c, q, l)` stored at `sret`; the postcondition, the frame, the static data. -/
theorem fin_ok {m M : MachineState} {top ret c q l : Word} {regs : Reg → Word}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 272 ≤ top.toNat) (hpre : PreT env regs m)
    (h2 : regs .x2 = top) (hB : Base env m top ret regs M) (hR : FormR env M c q l)
    (hf : FreshR c q (env.next m).toNat (env.next M).toNat) :
    (∀ r', PostT env regs m r' (fst M (regs .x10) c q l)) ∧ env.Static (fst M (regs .x10) c q l) ∧
    env.Frame top (OutT regs m) m (fst M (regs .x10) c q l) := by
  rw [fst_eq]
  obtain ⟨⟨ha1, ha2⟩, hal, -⟩ := hpre
  obtain ⟨hF, -, hst, -⟩ := hB
  rw [h2] at ha1
  have hlay := env.layout
  have htl := hW.top_le
  have a8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have a16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have hx := hF.2.1
  have gM : ∀ x : Word, (x.toNat < (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ x.toNat) →
      (((M.setMem (regs .x10) c).setMem (regs .x10 + 8#64) q).setMem (regs .x10 + 16#64) l).getMem x =
        M.getMem x := fun x hx' => by rw [get_ne (by omega), get_ne (by omega), get_ne (by omega)]
  have nM := gM env.nextAddr (.inl (by omega))
  have hn : env.next (((M.setMem (regs .x10) c).setMem (regs .x10 + 8#64) q).setMem (regs .x10 + 16#64) l) =
      env.next M := nM
  have hfoot := hR.foot
  have hR' := hR.keep (m' := ((M.setMem (regs .x10) c).setMem (regs .x10 + 8#64) q).setMem (regs .x10 + 16#64) l)
    (by rw [hn]) fun b l1 l2 => gM b (.inl (by rcases hfoot with h | ⟨-, h, -⟩ <;> omega))
  have G := hR'.to_formT (a := regs .x10) (.inr ⟨by omega, by omega⟩) hal
    (by rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq])
    (by rw [get_ne (by omega), MachineState.getMem_setMem_eq]) (by rw [MachineState.getMem_setMem_eq])
  have n1 := hF.1
  have hs0 : env.stackLimit.toNat ≤ (regs .x10).toNat := by omega
  refine ⟨fun _ => ⟨G, FormRegT.FreshR.to_fresh40 (by rw [hn]; exact hf)
    (by rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq])
    (by rw [get_ne (by omega), MachineState.getMem_setMem_eq])⟩,
    Env.static_setMem_stack (Env.static_setMem_stack (Env.static_setMem_stack hst hs0) (by omega)) (by omega),
    ⟨by rw [hn]; exact n1, by rw [hn]; exact hx, fun x hx' => ?_⟩⟩
  by_cases hin : (regs .x10).toNat ≤ x.toNat ∧ x.toNat < (regs .x10).toNat + 24
  · exact absurd (.inr (.inr (.inr hin))) hx'
  · rw [gM x (by omega)]
    exact hF.2.2 x fun hw => hx' (by
      rcases hw with hw | hw | hw | hw
      · exact .inl hw
      · exact .inr (.inl (by rw [hn]; exact hw))
      · exact .inr (.inr (.inl hw))
      · exact hw.elim)

set_option rv_sym.heap true in
/-- **From the exit** (instruction 128): the sum stored at `sret`, the saved registers restored, the return. -/
theorem fin {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (_hL : L.WF p)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 272 ≤ top.toNat)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M c q l, Kept top regs R c q l → Base env m top ret regs M → FormR env M c q l →
      FreshR c q (env.next m).toNat (env.next M).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 256, ret, top⟩ :: rest, R, M⟩ := by
  intro R M c q l hR hB hFR hf
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  have hs := hpre.1
  rw [h2] at hs
  unfold StackObj at hs
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨o8, o16, o24, o32, o40, o48, o56, o64, o72, o80, o88, o96, o104⟩ := offS (top := top) (by omega)
  obtain ⟨hPost, hSt, F⟩ := fin_ok hW hlim hpre h2 hB hFR hf
  have hc : (fst M (regs .x10) c q l).code = m.code := by
    rw [fst_eq]; simp only [MachineState.code_setMem]; exact hB.2.2.2
  rw [fst_eq] at hPost hSt F hc
  obtain ⟨-, ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13⟩, -⟩ := hB
  rv_introT hR
  rv_symT hp with [_hL]
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, F, hSt, hPost _⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]; exact t2
    · rw [Tactic.rf_get_x9]; exact t3
    · rw [Tactic.rf_get_x18]; exact t4
    · rw [Tactic.rf_get_x19]; exact t5
    · rw [Tactic.rf_get_x20]; exact t6
    · rw [Tactic.rf_get_x21]; exact t7
    · rw [Tactic.rf_get_x22]; exact t8
    · rw [Tactic.rf_get_x23]; exact t9
    · rw [Tactic.rf_get_x24]; exact t10
    · rw [Tactic.rf_get_x25]; exact t11
    · rw [Tactic.rf_get_x26]; exact t12
    · rw [Tactic.rf_get_x27]; exact t13
  · exact hc

/-! ## The `add`s -/

/-- The `i`-th element of the iterator in the frame, at `top - 248 + 24 i`. -/
def el (top : Word) (i : Nat) : Word := top + 18446744073709551368#64 + BitVec.ofNat 64 (24 * i)

/-- **A `Form` at `e`** whose terms lie before `NEXT` at the entry `m`. -/
def ElE (env : Env) (m M : MachineState) (e : Word) : Prop :=
  FormT env M e ∧ ((vecLen M e).toNat = 0 ∨ (vecPtr M e).toNat + 40 * (vecLen M e).toNat ≤ (env.next m).toNat)

/-- The `n` elements in the frame. -/
def Elems (env : Env) (m M : MachineState) (top : Word) (n : Nat) : Prop := ∀ i, i < n → ElE env m M (el top i)

/-- The stores before `add`: the element's header at `top - 128` as `other`, the sum's `(c, q, l)` at `top - 152`
    as `self`. -/
def ch (M : MachineState) (top P c q l : Word) : MachineState :=
  (((((M.setMem (top + 18446744073709551496#64) (M.getMem (P + 8#64))).setMem (top + 18446744073709551504#64)
    (M.getMem (P + 16#64))).setMem (top + 18446744073709551488#64) (M.getMem P)).setMem
    (top + 18446744073709551464#64) c).setMem (top + 18446744073709551472#64) q).setMem
    (top + 18446744073709551480#64) l

theorem ch_get {M : MachineState} {top P c q l x : Word} (h : 272 ≤ top.toNat)
    (hx : x.toNat < top.toNat - 152 ∨ top.toNat - 104 ≤ x.toNat) : (ch M top P c q l).getMem x = M.getMem x := by
  obtain ⟨o112, o120, o128, o136, o144, o152, -⟩ := offL (top := top) h
  unfold ch
  repeat rw [get_ne (by omega)]

theorem ch_self {M : MachineState} {top P c q l : Word} (h : 272 ≤ top.toNat) :
    (ch M top P c q l).getMem (top + 18446744073709551464#64) = c ∧
      (ch M top P c q l).getMem (top + 18446744073709551464#64 + 8#64) = q ∧
      (ch M top P c q l).getMem (top + 18446744073709551464#64 + 16#64) = l := by
  obtain ⟨o112, o120, o128, o136, o144, o152, -⟩ := offL (top := top) h
  rw [StateDerivedT.add_add (d := 18446744073709551472#64) rfl,
    StateDerivedT.add_add (d := 18446744073709551480#64) rfl]
  unfold ch
  refine ⟨?_, ?_, ?_⟩ <;> (repeat rw [get_ne (by omega)]) <;> rw [MachineState.getMem_setMem_eq]

/-- **`add`'s precondition** in a loop: `self` the sum's header stored at `top - 152`, `other` the element's terms. -/
theorem pre_add {m M : MachineState} {top ret P c q l : Word} {regs : Reg → Word} {j n : Nat}
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 272 ≤ top.toNat)
    (hB : Base env m top ret regs M) (hFR : FormR env M c q l) (hf : FreshR c q (env.next m).toNat (env.next M).toNat)
    (hj : j < n) (hn3 : n ≤ 3) (hEl : ElE env m M (el top j)) (he : P = el top j) :
    ∀ R : Reg → Word, R .x2 = top + 18446744073709551344#64 → R .x10 = top + 18446744073709551440#64 →
      R .x11 = top + 18446744073709551464#64 → R .x12 = M.getMem (P + 8#64) → R .x13 = M.getMem (P + 16#64) →
      FormAddT.PreT env R (ch M top P c q l) := by
  intro R s2 s10 s11 s12 s13
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨o112, o120, o128, o136, o144, o152, o160, o168, o176, o248, -, -, o272⟩ := offL (top := top) (by omega)
  have eE : (el top j).toNat = top.toNat - 248 + 24 * j := by
    unfold el; rw [toNat_add_ofNat (by omega), o248]
  obtain ⟨hF, hb⟩ := hEl
  have hlt := FormReprT.vecT_lt hF.1
  have hn1 := hB.1.1
  have hn2 := hB.1.2.1
  have nC : env.next (ch M top P c q l) = env.next M := ch_get (by omega) (.inl (by have := hW.nextAddr_ge; omega))
  have kC : ∀ x : Word, x.toNat < top.toNat - 152 → (ch M top P c q l).getMem x = M.getMem x :=
    fun x hx => ch_get (by omega) (.inl hx)
  obtain ⟨G, ep, el'⟩ := elem_keep (M' := ch M top P c q l) hF hb (by rw [nC])
    (fun x l1 l2 => kC x (by omega)) fun x hx => kC x (by have := hB.1.1; omega)
  have hfoot := hFR.foot
  have hR := hFR.keep (m' := ch M top P c q l) (by rw [nC]) fun b l1 l2 =>
    kC b (by rcases hfoot with h | ⟨-, h, -⟩ <;> omega)
  obtain ⟨z0, z8, z16⟩ := ch_self (M := M) (top := top) (P := P) (c := c) (q := q) (l := l) (by omega)
  have S := hR.to_formT (.inr ⟨by omega, by omega⟩) (by omega) z0 z8 z16
  have q12 : R .x12 = vecPtr (ch M top P c q l) (el top j) := by rw [s12, ep, vecPtr_eq, he]
  have q13 : R .x13 = vecLen (ch M top P c q l) (el top j) := by rw [s13, el', vecLen_eq, he]
  have ec : vecCap (ch M top P c q l) (top + 18446744073709551464#64) = c := by rw [vecCap_eq, z0]
  have eq' : vecPtr (ch M top P c q l) (top + 18446744073709551464#64) = q := by rw [vecPtr_eq, z8]
  unfold FormAddT.PreT
  rw [s2, s10, s11, q12, q13, ec, eq']
  refine ⟨⟨by omega, by omega⟩, by omega, ⟨by omega, by omega⟩, .inl (by omega), S, (FormReprT.vecT_buf G.1).1,
    G.2, ?_⟩
  rw [el', ep]
  rcases hb with h | h
  · exact .inl h
  · unfold FreshR at hf
    rcases hf with h' | ⟨h1, -⟩
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl (by omega)))

/-- **The elements are kept** by a memory agreeing on their headers and below `NEXT` at entry. -/
theorem Elems.keep {m M M' : MachineState} {top : Word} {n : Nat} (h : Elems env m M top n) (hn3 : n ≤ 3)
    (h272 : 272 ≤ top.toNat) (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hh : ∀ x : Word, top.toNat - 248 ≤ x.toNat → x.toNat < top.toNat - 176 → M'.getMem x = M.getMem x)
    (hk : ∀ x : Word, x.toNat < (env.next m).toNat → M'.getMem x = M.getMem x) : Elems env m M' top n := by
  intro i hi
  have o248 := top_sub (top := top) (c := 18446744073709551368#64) (k := 248) rfl (by omega)
  have eE : (el top i).toNat = top.toNat - 248 + 24 * i := by
    unfold el; rw [toNat_add_ofNat (by omega), o248]
  obtain ⟨hF, hb⟩ := h i hi
  obtain ⟨G, ep, el'⟩ := elem_keep hF hb hn (fun x l1 l2 => hh x (by omega) (by omega)) hk
  exact ⟨G, by rw [ep, el']; exact hb⟩

/-- **After `add`**: the frame, the saved words, the elements, the sum's words at `top - 176` a `Form` whose block is
    fresh since the entry. -/
theorem post_add {m M M2 : MachineState} {top ret P c q l : Word} {regs R2 r2 : Reg → Word} {n : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 272 ≤ top.toNat) (hn3 : n ≤ 3)
    (hB : Base env m top ret regs M) (hEl : Elems env m M top n)
    (hf : FreshR c q (env.next m).toNat (env.next M).toNat)
    (d2 : env.Frame (top + 18446744073709551344#64) (FormAddT.OutT R2 (ch M top P c q l)) (ch M top P c q l) M2)
    (p2 : APost env R2 (ch M top P c q l) r2 M2) (q2 : R2 .x2 = top + 18446744073709551344#64)
    (q10 : R2 .x10 = top + 18446744073709551440#64) (q11 : R2 .x11 = top + 18446744073709551464#64)
    (hS2 : env.Static M2) (hc2 : M2.code = m.code) :
    Base env m top ret regs M2 ∧ Elems env m M2 top n ∧
      FormR env M2 (M2.getMem (top + 18446744073709551440#64)) (M2.getMem (top + 18446744073709551448#64))
        (M2.getMem (top + 18446744073709551456#64)) ∧
      FreshR (M2.getMem (top + 18446744073709551440#64)) (M2.getMem (top + 18446744073709551448#64))
        (env.next m).toNat (env.next M2).toNat := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨o112, o120, o128, o136, o144, o152, o160, o168, o176, o248, o256, o264, o272⟩ :=
    offL (top := top) (by omega)
  obtain ⟨hF, hsl, -, -⟩ := hB
  have nM := hF.1
  have xM := hF.2.1
  have n2 := d2.1
  have x2 := d2.2.1
  have nC : env.next (ch M top P c q l) = env.next M := ch_get (by omega) (.inl (by have := hW.nextAddr_ge; omega))
  have nC' : (env.next (ch M top P c q l)).toNat = (env.next M).toNat := by rw [nC]
  obtain ⟨z0, z8, z16⟩ := ch_self (M := M) (top := top) (P := P) (c := c) (q := q) (l := l) (by omega)
  have hb : Fresh40 (ch M top P c q l) (top + 18446744073709551464#64) (env.next m).toNat
      (env.next (ch M top P c q l)).toNat := FormRegT.FreshR.to_fresh40 (by rw [nC]; exact hf) z0 z8
  have o2 : ∀ x : Word, FormAddT.OutT R2 (ch M top P c q l) x →
      (top.toNat - 176 ≤ x.toNat ∧ x.toNat < top.toNat - 128) ∨
      ((env.next m).toNat ≤ x.toNat ∧ x.toNat < (env.next M2).toNat) := fun x hx => by
    unfold FormAddT.OutT InRange at hx
    rw [q10, q11] at hx
    rcases hx with hx | hx | hx
    · exact .inl (by omega)
    · exact .inl (by omega)
    · unfold Fresh40 at hb
      rcases hb with h0 | ⟨h1, h2⟩
      · rw [h0] at hx; omega
      · exact .inr (by omega)
  have FC : env.Frame top Tactic.F m (ch M top P c q l) := by
    unfold ch
    repeat refine Tactic.frame_store ?_ (by omega) (by omega)
    exact hF
  have F2 : env.Frame top Tactic.F m M2 := FC.trans d2 (by omega) fun x hx => by
    rcases o2 x hx with h | h
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inl ⟨h.1, h.2⟩)
  have k2 : ∀ x : Word, (x.toNat < (env.next m).toNat ∨ (top.toNat - 272 ≤ x.toNat ∧
      (x.toNat < top.toNat - 176 ∨ top.toNat - 128 ≤ x.toNat))) →
      M2.getMem x = (ch M top P c q l).getMem x := fun x hx => by
    have hna : x ≠ env.nextAddr := fun e => by rw [e] at hx; omega
    exact fkeep d2 (by omega) (by omega) hna fun h => by rcases o2 x h with h | h <;> omega
  have hh : ∀ x : Word, top.toNat - 248 ≤ x.toNat → x.toNat < top.toNat - 176 → M2.getMem x = M.getMem x :=
    fun x l1 l2 => by
      have l0 : top.toNat - 272 ≤ x.toNat := Nat.le_trans (Nat.sub_le_sub_left (by decide) _) l1
      have e1 := k2 x (.inr ⟨l0, .inl l2⟩)
      have e2 : (ch M top P c q l).getMem x = M.getMem x := ch_get (by omega) (.inl (by omega))
      rw [e1, e2]
  have hk : ∀ x : Word, x.toNat < (env.next m).toNat → M2.getMem x = M.getMem x := fun x hx => by
    have e1 := k2 x (.inl hx)
    have e2 : (ch M top P c q l).getMem x = M.getMem x := ch_get (by omega) (.inl (by omega))
    rw [e1, e2]
  obtain ⟨G2, B2⟩ := MemoryIfT.add_res (lo := (env.next m).toNat) p2 (by rw [q2]; exact d2) (by rw [q11]; exact hb)
    (by rw [nC]; omega) q10
  have hR := FormRegT.FormR.of_formT G2
  have B2' := FormRegT.FreshR.of_fresh40 B2
  rw [vecCap_eq, vecPtr_eq, vecLen_eq, StateDerivedT.add_add (d := 18446744073709551448#64) rfl,
    StateDerivedT.add_add (d := 18446744073709551456#64) rfl] at hR
  rw [vecCap_eq, vecPtr_eq, StateDerivedT.add_add (d := 18446744073709551448#64) rfl] at B2'
  refine ⟨⟨F2, hsl.keep (by omega) fun x l1 l2 => by
      exact (k2 x (.inr ⟨by omega, .inr (by omega)⟩)).trans (ch_get (by omega) (.inr (by omega))), hS2, hc2⟩, ?_, hR,
          B2'⟩
  exact hEl.keep hn3 (by omega) (by omega) hh hk

/-! ## Stores into the frame and `partial_drop` -/

/-- **A store into the frame below the saved words** keeps `Base` and the sum. -/
theorem store_ok {m M : MachineState} {top ret c q l x v : Word} {regs : Reg → Word}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 272 ≤ top.toNat)
    (hx1 : top.toNat - 272 ≤ x.toNat) (hx2 : x.toNat + 8 ≤ top.toNat - 104)
    (hB : Base env m top ret regs M) (hR : FormR env M c q l)
    (hf : FreshR c q (env.next m).toNat (env.next M).toNat) :
    Base env m top ret regs (M.setMem x v) ∧ FormR env (M.setMem x v) c q l ∧
      FreshR c q (env.next m).toNat (env.next (M.setMem x v)).toNat := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨hF, hsl, hS, hc⟩ := hB
  have nM := hF.1
  have xM := hF.2.1
  have hxn : x ≠ env.nextAddr := fun e => by rw [e] at hx1; have := hW.nextAddr_ge; omega
  have hn : env.next (M.setMem x v) = env.next M := get_ne (by rw [Ne, ← BitVec.toNat_inj] at hxn; omega)
  have hfoot := hR.foot
  refine ⟨⟨Tactic.frame_store hF (by omega) (by omega), hsl.keep (by omega) fun y l1 l2 => get_ne (by omega),
    Env.static_setMem_stack hS (by omega), by simp only [MachineState.code_setMem]; exact hc⟩,
    hR.keep (by rw [hn]) fun b l1 l2 => get_ne (by have := hF.1; rcases hfoot with h | ⟨-, h, -⟩ <;> omega),
    by rw [hn]; exact hf⟩

/-- **After `partial_drop`** (which writes only its own stack and fresh memory): `Base` and the sum kept. -/
theorem drop_ok {m M M2 : MachineState} {top ret c q l : Word} {regs : Reg → Word} {out : Word → Prop}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 272 ≤ top.toNat) (hout : ∀ x, ¬ out x)
    (hB : Base env m top ret regs M) (hR : FormR env M c q l)
    (hf : FreshR c q (env.next m).toNat (env.next M).toNat)
    (d : env.Frame (top + 18446744073709551344#64) out M M2) (hS2 : env.Static M2) (hc2 : M2.code = m.code) :
    Base env m top ret regs M2 ∧ FormR env M2 c q l ∧ FreshR c q (env.next m).toNat (env.next M2).toNat := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, o272⟩ := offL (top := top) (by omega)
  obtain ⟨hF, hsl, -, -⟩ := hB
  have nM := hF.1
  have xM := hF.2.1
  have n2 := d.1
  have x2 := d.2.1
  have k : ∀ x : Word, (x.toNat < (env.next M).toNat ∨ top.toNat - 272 ≤ x.toNat) → M2.getMem x = M.getMem x :=
    fun x hx => fkeep d (by omega) (by omega) (fun e => by rw [e] at hx; have := hF.1; omega) (hout x)
  have hfoot := hR.foot
  refine ⟨⟨hF.trans d (by omega) fun x hx => absurd hx (hout x), hsl.keep (by omega) fun x l1 l2 => k x (.inr (by
    omega)), hS2, hc2⟩, hR.keep (by omega) fun b l1 l2 => k b (.inl (by rcases hfoot with h | ⟨-, h, -⟩ <;> omega)),
    hf.mono (by omega)⟩

end Rv64mc.Proof.Layout.SumChainPartsT
