/-
  Rv64mc.Proof.Layout.SumFlatT

  `<Form>::sum` over `Option<[Option<Form>; 3]>::into_iter().flatten()` (function 211) is total: if the option's tag
  (`a1`) is `Some`, the `array::IntoIter` (alive range and three `Option<Form>`s, 88 bytes) is copied into the frame
  (`memcpy`), and from `Form::zero()` each element of the alive range that is not `None` (capacity `-1`) is added to
  the sum (`<Form as Add>::add`, `FormAddT`); the sum is kept in registers between the `add`s (`FormRegT.FormR`,
  `FreshR`), stored at `sp + 0x78` as `self` before each, and moved to `sret` at the end: a `Form` whose whole block
  was allocated by the call (`SumArr3T.PostT`). A safety-only contract (class D).

  The precondition: `sret` (`a0`) and the option (`a1`, 96 bytes) caller's frame objects, 8-byte aligned; when the
  tag is `1`, the alive range within the three elements and each element `None` or a `Form` (`OptF`). The loop is
  `Total.loop` over the elements left (`loop`, from instruction 50, `LInv`), each pass one executor run;
  `add`'s precondition by `pre_add` (the sum's block fresh since the entry, the element's before it) and its result
  by `post_add`; the entry's copy gives the elements (`after_cp`, the copied words by `cp_word`); the exit is its own
  part (`fin`, from instruction 24).

  ## Main definitions

  * `OptF`, `PreT`, `SpecT`, `Slots`, `Base`, `Kept`, `el`, `OptE`, `Elems`, `Regs`, `LInv`, `ch`, `pro`

  ## Main results

  * `fin`, `pre_add`, `post_add`, `loop`, `after_cp`, `total`
-/

import Rv64mc.Proof.Layout.SumArr3T
import Rv64mc.Proof.Layout.FormRegT
import Rv64mc.Proof.Runtime.MemcpyT
import Rv64mc.Gen.Tmpl.Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3

namespace Rv64mc.Proof.Layout.SumFlatT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Runtime.CloneT (toNat_add_neg)
open Rv64mc.Proof.Layout.MemoryIfT (APre APost Fresh40)
open Rv64mc.Proof.Layout.FormRegT (FormR FreshR)
open Rv64mc.Proof.Layout.SumArr3T (PostT OutT)
open Rv64mc.Gen.Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3 (Link tmpl)

variable {env : Env}

/-- The `i`-th `Option<Form>` of the array at `a + 24`: `None` (capacity `-1`) or a `Form`. -/
def OptF (env : Env) (m : MachineState) (e : Word) : Prop :=
  m.getMem e = 18446744073709551615#64 ∨ FormT env m e

/-- The total precondition: `sret` (`a0`) and the option (`a1`) caller's frame objects, 8-byte aligned; when the tag is
    `1`, the alive range `[start, end)` within `3`, each element `None` or a `Form`. -/
def PreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  StackObj (regs .x2) (regs .x10) 24 ∧ (regs .x10).toNat % 8 = 0 ∧ StackObj (regs .x2) (regs .x11) 96 ∧
    (regs .x11).toNat % 8 = 0 ∧ (m.getMem (regs .x11) = 1#64 →
      (m.getMem (regs .x11 + 8#64)).toNat ≤ (m.getMem (regs .x11 + 16#64)).toNat ∧
      (m.getMem (regs .x11 + 16#64)).toNat ≤ 3 ∧ ∀ i, i < 3 → OptF env m (regs .x11 + BitVec.ofNat 64 (24 * i + 24)))

/-- **The total contract of the sum over the flattened option**, or the guest's abort. -/
def SpecT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) OutT AbortStop

/-- The precondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PreS (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := PreT env regs m

theorem preS_eq : PreS env = PreT env := by unfold PreS; rfl

/-- The seven saved words, from `top - 8` down to `top - 56`. -/
def Slots (M : MachineState) (top ret : Word) (regs : Reg → Word) : Prop :=
  M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    M.getMem (top + 18446744073709551576#64) = regs .x19 ∧ M.getMem (top + 18446744073709551568#64) = regs .x20 ∧
    M.getMem (top + 18446744073709551560#64) = regs .x21

/-- The frame, the saved words, the static data and the code. -/
def Base (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (M : MachineState) : Prop :=
  env.Frame top Tactic.F m M ∧ Slots M top ret regs ∧ env.Static M ∧ M.code = m.code

/-- The registers kept: the stack pointer, `sret` in `s0`, the entry's `s6` to `s11`; the sum `(c, q, l)` in `a1`,
    `a4`, `a0`. -/
def Kept (top : Word) (regs R : Reg → Word) (c q l : Word) : Prop :=
  R .x2 = top + 18446744073709551392#64 ∧ R .x8 = regs .x10 ∧ R .x10 = l ∧ R .x11 = c ∧ R .x14 = q ∧
    R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧
    R .x27 = regs .x27

/-- The sum's words stored at `sret`, sealed. -/
@[irreducible] def fst (M : MachineState) (a c q l : Word) : MachineState :=
  ((M.setMem a c).setMem (a + 8#64) q).setMem (a + 16#64) l

theorem fst_eq {M : MachineState} {a c q l : Word} :
    fst M a c q l = ((M.setMem a c).setMem (a + 8#64) q).setMem (a + 16#64) l := by unfold fst; rfl

/-- **The return**: the sum `(c, q, l)` stored at `sret`; the postcondition, the frame, the static data. -/
theorem fin_ok {m M : MachineState} {top ret c q l : Word} {regs : Reg → Word}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 224 ≤ top.toNat) (hpre : PreT env regs m)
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

/-- `top - k` for the offsets of the frame. -/
theorem offs {top : Word} (h : 224 ≤ top.toNat) :
    (top + 18446744073709551608#64).toNat = top.toNat - 8 ∧ (top + 18446744073709551600#64).toNat = top.toNat - 16 ∧
    (top + 18446744073709551592#64).toNat = top.toNat - 24 ∧ (top + 18446744073709551584#64).toNat = top.toNat - 32 ∧
    (top + 18446744073709551576#64).toNat = top.toNat - 40 ∧ (top + 18446744073709551568#64).toNat = top.toNat - 48 ∧
    (top + 18446744073709551560#64).toNat = top.toNat - 56 ∧ (top + 18446744073709551552#64).toNat = top.toNat - 64 ∧
    (top + 18446744073709551544#64).toNat = top.toNat - 72 ∧ (top + 18446744073709551536#64).toNat = top.toNat - 80 ∧
    (top + 18446744073709551512#64).toNat = top.toNat - 104 ∧ (top + 18446744073709551520#64).toNat = top.toNat - 96 ∧
    (top + 18446744073709551528#64).toNat = top.toNat - 88 ∧ (top + 18446744073709551488#64).toNat = top.toNat - 128 ∧
    (top + 18446744073709551496#64).toNat = top.toNat - 120 ∧ (top + 18446744073709551504#64).toNat = top.toNat - 112 ∧
    (top + 18446744073709551416#64).toNat = top.toNat - 200 ∧ (top + 18446744073709551408#64).toNat = top.toNat - 208 ∧
    (top + 18446744073709551400#64).toNat = top.toNat - 216 ∧ (top + 18446744073709551392#64).toNat = top.toNat - 224 :=
  ⟨top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega)⟩

set_option rv_sym.heap true in
/-- **From the exit** (instruction 24): the sum stored at `sret`, the saved registers restored, the return. -/
theorem fin {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (_hL : L.WF p)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 224 ≤ top.toNat)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M c q l, Kept top regs R c q l → Base env m top ret regs M → FormR env M c q l →
      FreshR c q (env.next m).toNat (env.next M).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 48, ret, top⟩ :: rest, R, M⟩ := by
  intro R M c q l hR hB hFR hf
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  have hs := hpre.1
  rw [h2] at hs
  unfold StackObj at hs
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨o8, o16, o24, o32, o40, o48, o56, -⟩ := offs (top := top) (by omega)
  obtain ⟨hPost, hSt, F⟩ := fin_ok hW hlim hpre h2 hB hFR hf
  have hc : (fst M (regs .x10) c q l).code = m.code := by
    rw [fst_eq]; simp only [MachineState.code_setMem]; exact hB.2.2.2
  rw [fst_eq] at hPost hSt F hc
  obtain ⟨-, ⟨t1, t2, t3, t4, t5, t6, t7⟩, -⟩ := hB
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
    · rw [Tactic.rf_get_x22]
    · rw [Tactic.rf_get_x23]
    · rw [Tactic.rf_get_x24]
    · rw [Tactic.rf_get_x25]
    · rw [Tactic.rf_get_x26]
    · rw [Tactic.rf_get_x27]
  · exact hc

/-! ## The loop -/

/-- The `i`-th element of the copied array, at `top - 200 + 24 i`. -/
def el (top : Word) (i : Nat) : Word := top + 18446744073709551416#64 + BitVec.ofNat 64 (24 * i)

/-- **An `Option<Form>` at `e`**: `None` (capacity `-1`), or a `Form` whose terms lie before `NEXT` at the entry `m`. -/
def OptE (env : Env) (m M : MachineState) (e : Word) : Prop :=
  M.getMem e = 18446744073709551615#64 ∨ (FormT env M e ∧
    ((vecLen M e).toNat = 0 ∨ (vecPtr M e).toNat + 40 * (vecLen M e).toNat ≤ (env.next m).toNat))

/-- The three copied elements. -/
def Elems (env : Env) (m M : MachineState) (top : Word) : Prop := ∀ i, i < 3 → OptE env m M (el top i)

/-- The registers at the loop's head (instruction 50). -/
def Regs (top : Word) (regs R : Reg → Word) (J E P c q l : Word) : Prop :=
  R .x2 = top + 18446744073709551392#64 ∧ R .x8 = regs .x10 ∧ R .x9 = J ∧ R .x10 = l ∧ R .x11 = c ∧ R .x14 = q ∧
    R .x18 = E ∧ R .x19 = top + 18446744073709551544#64 ∧ R .x20 = P ∧ R .x21 = 18446744073709551615#64 ∧
    R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧
    R .x27 = regs .x27

/-- **The loop's invariant** with `k + 1` elements left. -/
def LInv (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ J E P c q l, Regs top regs R J E P c q l ∧ E.toNat ≤ 3 ∧ k + 1 + J.toNat = E.toNat ∧
    P.toNat = top.toNat - 200 + 24 * J.toNat + 8 ∧ FormR env M c q l ∧
    FreshR c q (env.next m).toNat (env.next M).toNat ∧ Base env m top ret regs M ∧ Elems env m M top

/-- The stores before `add`: the element's pointer and length at `top - 72`, the sum's header `(c, q, l)` at
    `top - 104` as `self`, the element's capacity at `top - 80`. -/
def ch (M : MachineState) (top P c q l : Word) : MachineState :=
  (((((M.setMem (top + 18446744073709551544#64) (M.getMem P)).setMem (top + 18446744073709551552#64)
    (M.getMem (P + 8#64))).setMem (top + 18446744073709551512#64) c).setMem (top + 18446744073709551520#64) q).setMem
    (top + 18446744073709551528#64) l).setMem (top + 18446744073709551536#64) (M.getMem (P + 18446744073709551608#64))

theorem ch_get {M : MachineState} {top P c q l x : Word} (h : 224 ≤ top.toNat)
    (hx : x.toNat < top.toNat - 104 ∨ top.toNat - 56 ≤ x.toNat) : (ch M top P c q l).getMem x = M.getMem x := by
  obtain ⟨-, -, -, -, -, -, -, o64, o72, o80, o104, o96, o88, -⟩ := offs (top := top) h
  unfold ch
  repeat rw [get_ne (by omega)]

theorem ch_self {M : MachineState} {top P c q l : Word} (h : 224 ≤ top.toNat) :
    (ch M top P c q l).getMem (top + 18446744073709551512#64) = c ∧
      (ch M top P c q l).getMem (top + 18446744073709551512#64 + 8#64) = q ∧
      (ch M top P c q l).getMem (top + 18446744073709551512#64 + 16#64) = l := by
  obtain ⟨-, -, -, -, -, -, -, o64, o72, o80, o104, o96, o88, -⟩ := offs (top := top) h
  rw [StateDerivedT.add_add (d := 18446744073709551520#64) rfl,
    StateDerivedT.add_add (d := 18446744073709551528#64) rfl]
  unfold ch
  refine ⟨?_, ?_, ?_⟩ <;> (repeat rw [get_ne (by omega)]) <;> rw [MachineState.getMem_setMem_eq]

/-- The element at `e` a `Form` before `NEXT` at entry, kept by a memory agreeing on its header and below `NEXT`. -/
theorem elem_keep {m M M' : MachineState} {e : Word} (hf : FormT env M e)
    (hb : (vecLen M e).toNat = 0 ∨ (vecPtr M e).toNat + 40 * (vecLen M e).toNat ≤ (env.next m).toNat)
    (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hh : ∀ x : Word, e.toNat ≤ x.toNat → x.toNat < e.toNat + 24 → M'.getMem x = M.getMem x)
    (hk : ∀ x : Word, x.toNat < (env.next m).toNat → M'.getMem x = M.getMem x) :
    FormT env M' e ∧ vecPtr M' e = vecPtr M e ∧ vecLen M' e = vecLen M e := by
  have hlt := FormReprT.vecT_lt hf.1
  have ep : vecPtr M' e = vecPtr M e := by
    rw [vecPtr_eq, vecPtr_eq]; exact hh _ (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)]; omega)
  have el : vecLen M' e = vecLen M e := by
    rw [vecLen_eq, vecLen_eq]; exact hh _ (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)]; omega)
  exact ⟨FormReprT.FormT.keep hf hn hh fun x l1 l2 => hk x (by rcases hb with h | h <;> omega), ep, el⟩

/-- **`add`'s precondition** in the loop: `self` the sum's header stored at `top - 104`, `other` the element's terms. -/
theorem pre_add {m M : MachineState} {top ret P c q l : Word} {regs : Reg → Word} {j : Nat}
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 224 ≤ top.toNat)
    (hB : Base env m top ret regs M) (hFR : FormR env M c q l) (hf : FreshR c q (env.next m).toNat (env.next M).toNat)
    (hj : j < 3) (hEl : OptE env m M (el top j)) (he : P + 18446744073709551608#64 = el top j)
    (hc : ¬ M.getMem (P + 18446744073709551608#64) = 18446744073709551615#64) :
    ∀ R : Reg → Word, R .x2 = top + 18446744073709551392#64 → R .x10 = top + 18446744073709551488#64 →
      R .x11 = top + 18446744073709551512#64 → R .x12 = M.getMem P → R .x13 = M.getMem (P + 8#64) →
      FormAddT.PreT env R (ch M top P c q l) := by
  intro R s2 s10 s11 s12 s13
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨o8, o16, o24, o32, o40, o48, o56, o64, o72, o80, o104, o96, o88, o128, o120, o112, o200, -, -, o224⟩ :=
    offs (top := top) (by omega)
  have eE : (el top j).toNat = top.toNat - 200 + 24 * j := by
    unfold el; rw [toNat_add_ofNat (by omega), o200]
  rw [he] at hc
  rcases hEl with h1 | ⟨hF, hb⟩
  · exact absurd h1 hc
  have hlt := FormReprT.vecT_lt hF.1
  have eP : P = el top j + 8#64 := by
    rw [← he, BitVec.add_assoc, show (18446744073709551608#64 : Word) + 8#64 = 0#64 from rfl, BitVec.add_zero]
  have hn1 := hB.1.1
  have hn2 := hB.1.2.1
  have nC : env.next (ch M top P c q l) = env.next M := ch_get (by omega) (.inl (by have := hW.nextAddr_ge; omega))
  have kC : ∀ x : Word, x.toNat < top.toNat - 104 → (ch M top P c q l).getMem x = M.getMem x :=
    fun x hx => ch_get (by omega) (.inl hx)
  obtain ⟨G, ep, el'⟩ := elem_keep (M' := ch M top P c q l) hF hb (by rw [nC])
    (fun x l1 l2 => kC x (by omega)) fun x hx => kC x (by have := hB.1.1; omega)
  have hfoot := hFR.foot
  have hR := hFR.keep (m' := ch M top P c q l) (by rw [nC]) fun b l1 l2 =>
    kC b (by rcases hfoot with h | ⟨-, h, -⟩ <;> omega)
  obtain ⟨z0, z8, z16⟩ := ch_self (M := M) (top := top) (P := P) (c := c) (q := q) (l := l) (by omega)
  have S := hR.to_formT (.inr ⟨by omega, by omega⟩) (by omega) z0 z8 z16
  have q12 : R .x12 = vecPtr (ch M top P c q l) (el top j) := by rw [s12, ep, vecPtr_eq, eP]
  have q13 : R .x13 = vecLen (ch M top P c q l) (el top j) := by
    rw [s13, el', vecLen_eq, eP, BitVec.add_assoc]; rfl
  have ec : vecCap (ch M top P c q l) (top + 18446744073709551512#64) = c := by rw [vecCap_eq, z0]
  have eq' : vecPtr (ch M top P c q l) (top + 18446744073709551512#64) = q := by rw [vecPtr_eq, z8]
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
theorem Elems.keep {m M M' : MachineState} {top : Word} (h : Elems env m M top) (h224 : 224 ≤ top.toNat)
    (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hh : ∀ x : Word, top.toNat - 200 ≤ x.toNat → x.toNat < top.toNat - 128 → M'.getMem x = M.getMem x)
    (hk : ∀ x : Word, x.toNat < (env.next m).toNat → M'.getMem x = M.getMem x) : Elems env m M' top := by
  intro i hi
  have o200 := top_sub (top := top) (c := 18446744073709551416#64) (k := 200) rfl (by omega)
  have eE : (el top i).toNat = top.toNat - 200 + 24 * i := by
    unfold el; rw [toNat_add_ofNat (by omega), o200]
  rcases h i hi with h1 | ⟨hF, hb⟩
  · exact .inl (by rw [hh _ (by omega) (by omega)]; exact h1)
  · obtain ⟨G, ep, el'⟩ := elem_keep hF hb hn (fun x l1 l2 => hh x (by omega) (by omega)) hk
    exact .inr ⟨G, by rw [ep, el']; exact hb⟩

/-- **After `add`**: the frame, the saved words, the elements, the sum's words at `top - 128` a `Form` whose block is
    fresh since the entry. -/
theorem post_add {m M M2 : MachineState} {top ret P c q l : Word} {regs R2 r2 : Reg → Word}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 224 ≤ top.toNat)
    (hB : Base env m top ret regs M) (hEl : Elems env m M top)
    (hf : FreshR c q (env.next m).toNat (env.next M).toNat)
    (d2 : env.Frame (top + 18446744073709551392#64) (FormAddT.OutT R2 (ch M top P c q l)) (ch M top P c q l) M2)
    (p2 : APost env R2 (ch M top P c q l) r2 M2) (q2 : R2 .x2 = top + 18446744073709551392#64)
    (q10 : R2 .x10 = top + 18446744073709551488#64) (q11 : R2 .x11 = top + 18446744073709551512#64)
    (hS2 : env.Static M2) (hc2 : M2.code = m.code) :
    Base env m top ret regs M2 ∧ Elems env m M2 top ∧
      FormR env M2 (M2.getMem (top + 18446744073709551488#64)) (M2.getMem (top + 18446744073709551496#64))
        (M2.getMem (top + 18446744073709551504#64)) ∧
      FreshR (M2.getMem (top + 18446744073709551488#64)) (M2.getMem (top + 18446744073709551496#64))
        (env.next m).toNat (env.next M2).toNat := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨o8, o16, o24, o32, o40, o48, o56, o64, o72, o80, o104, o96, o88, o128, o120, o112, o200, -, -, o224⟩ :=
    offs (top := top) (by omega)
  obtain ⟨hF, hsl, -, -⟩ := hB
  have nM := hF.1
  have xM := hF.2.1
  have n2 := d2.1
  have x2 := d2.2.1
  have nC : env.next (ch M top P c q l) = env.next M := ch_get (by omega) (.inl (by have := hW.nextAddr_ge; omega))
  have nC' : (env.next (ch M top P c q l)).toNat = (env.next M).toNat := by rw [nC]
  obtain ⟨z0, z8, z16⟩ := ch_self (M := M) (top := top) (P := P) (c := c) (q := q) (l := l) (by omega)
  have hb : Fresh40 (ch M top P c q l) (top + 18446744073709551512#64) (env.next m).toNat
      (env.next (ch M top P c q l)).toNat := FormRegT.FreshR.to_fresh40 (by rw [nC]; exact hf) z0 z8
  have o2 : ∀ x : Word, FormAddT.OutT R2 (ch M top P c q l) x →
      (top.toNat - 128 ≤ x.toNat ∧ x.toNat < top.toNat - 80) ∨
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
  have k2 : ∀ x : Word, (x.toNat < (env.next m).toNat ∨ (top.toNat - 224 ≤ x.toNat ∧
      (x.toNat < top.toNat - 128 ∨ top.toNat - 80 ≤ x.toNat))) →
      M2.getMem x = (ch M top P c q l).getMem x := fun x hx => by
    have hna : x ≠ env.nextAddr := fun e => by rw [e] at hx; omega
    exact fkeep d2 (by omega) (by omega) hna fun h => by rcases o2 x h with h | h <;> omega
  obtain ⟨G2, B2⟩ := MemoryIfT.add_res (lo := (env.next m).toNat) p2 (by rw [q2]; exact d2) (by rw [q11]; exact hb)
    (by rw [nC]; omega) q10
  have hR := FormRegT.FormR.of_formT G2
  have B2' := FormRegT.FreshR.of_fresh40 B2
  rw [vecCap_eq, vecPtr_eq, vecLen_eq, StateDerivedT.add_add (d := 18446744073709551496#64) rfl,
    StateDerivedT.add_add (d := 18446744073709551504#64) rfl] at hR
  rw [vecCap_eq, vecPtr_eq, StateDerivedT.add_add (d := 18446744073709551496#64) rfl] at B2'
  have es : ∀ cc : Word, ∀ k, cc.toNat + k = 2 ^ 64 → 0 < k → k ≤ 56 → M2.getMem (top + cc) = M.getMem (top + cc) :=
    fun cc k hc h0 hk => by
      have := top_sub (top := top) hc (by omega)
      rw [k2 _ (.inr ⟨by omega, .inr (by omega)⟩), ch_get (by omega) (.inr (by omega))]
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hsl
  refine ⟨⟨F2, ⟨by rw [es _ 8 rfl (by omega) (by omega), s1], by rw [es _ 16 rfl (by omega) (by omega), s2],
    by rw [es _ 24 rfl (by omega) (by omega), s3], by rw [es _ 32 rfl (by omega) (by omega), s4],
    by rw [es _ 40 rfl (by omega) (by omega), s5], by rw [es _ 48 rfl (by omega) (by omega), s6],
    by rw [es _ 56 rfl (by omega) (by omega), s7]⟩, hS2, hc2⟩, ?_, hR, B2'⟩
  exact hEl.keep (by omega) (by omega) (fun x l1 l2 => by
      rw [k2 x (.inr ⟨by omega, .inl l2⟩), ch_get (by omega) (.inl (by omega))])
    fun x hx => by rw [k2 x (.inl hx), ch_get (by omega) (.inl (by omega))]

/-- A word `8` past `P` in the stack window. -/
theorem win8 {P top : Word} (h1 : P.toNat + 16 ≤ top.toNat) (h2 : 0xa0000000 ≤ P.toNat)
    (h3 : top.toNat ≤ 0xc0000000) : inWindow (P + 8#64) 8 = true := by
  rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega

set_option rv_sym.heap true in
/-- **The loop**, an element a pass, from its head (instruction 50) to the exit. -/
theorem loop {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA : Nat} (hnA : 224 + needA ≤ need)
    (hadd : HoldsT env p L.add.idx needA (APre env) (APost env) FormAddT.OutT AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ k R M, LInv env m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 100, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 224 ≤ top.toNat := by omega
  have hfin := fin hp hL hk hW h16 hlim hpre h2
  refine Total.loop (I := rvIsa) (LInv env m top ret regs) fun k R M hI ih => ?_
  obtain ⟨J, E, P, c, q, l, hR, hE, hkJ, hP, hFR, hf, hB, hEl⟩ := hI
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  have hlay := env.layout
  have htl := hW.top_le
  have hJ3 : J.toNat < 3 := by omega
  have o200 := top_sub (top := top) (c := 18446744073709551416#64) (k := 200) rfl (by omega)
  have eE : (el top J.toNat).toNat = top.toNat - 200 + 24 * J.toNat := by
    unfold el; rw [toNat_add_ofNat (by omega), o200]
  have he : P + 18446744073709551608#64 = el top J.toNat := BitVec.eq_of_toNat_eq (by
    rw [top_sub (c := 18446744073709551608#64) (k := 8) rfl (by omega), eE]; omega)
  have hOE := hEl J.toNat hJ3
  have hPw : inWindow (P + 8#64) 8 = true :=
    win8 (by omega) (by have := hW.nextAddr_ge; omega) htl
  replace hB : True → Base env m top ret regs M := fun _ => hB
  replace hEl : True → Elems env m M top := fun _ => hEl
  replace hFR : True → FormR env M c q l := fun _ => hFR
  replace hOE : True → OptE env m M (el top J.toNat) := fun _ => hOE
  rv_introT hR
  rv_symT hp stop [48] through [94] with [hL, hnA] using [hadd]
  · exact hfin _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (hB trivial) (hFR trivial) hf
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨J + 1#64, E, P + 24#64, c, q, l,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hE, ?_, ?_, hFR trivial, hf,
      hB trivial, hEl trivial⟩
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega), hP]; omega
  · exact hPw
  · have := (hB trivial).2.2.1
    obtain ⟨-, -, -, -, -, -, -, o64, o72, o80, o104, o96, o88, -⟩ := offs (top := top) (by omega)
    repeat (first | exact this | refine Env.static_setMem_stack ?_ (by omega))
  · exact (hB trivial).1.2.1
  · unfold APre
    refine pre_add hW h16 hlim (hB trivial) (hFR trivial) hf hJ3 (hOE trivial) he hc _ ?_ ?_ ?_ ?_ ?_
    all_goals rfl
  all_goals
    have hc2 : m1.code = m.code := by
      rw [hret1_17]; simp only [MachineState.code_setMem]; exact (hB trivial).2.2.2
    obtain ⟨B2, E2, R2, F2⟩ := post_add (P := P) hW hlim (hB trivial) (hEl trivial) hf hret1_14 hret1_16
      rfl rfl rfl hret1_15 hc2
  · exact hfin _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ B2 R2 F2
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨J + 1#64, E, P + 24#64, _, _, _,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hE, ?_, ?_, R2, F2, B2, E2⟩
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega), hP]; omega

/-! ## The entry: the prologue, the option's tag, the copy -/

/-- The prologue's seven stores. -/
def pro (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  ((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (regs .x8)).setMem
    (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64) (regs .x18)).setMem
    (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64) (regs .x20)).setMem
    (top + 18446744073709551560#64) (regs .x21)

theorem pro_get {m : MachineState} {top ret x : Word} {regs : Reg → Word} (h : 224 ≤ top.toNat)
    (hx : top.toNat ≤ x.toNat ∨ x.toNat < top.toNat - 56) : (pro m top ret regs).getMem x = m.getMem x := by
  obtain ⟨o8, o16, o24, o32, o40, o48, o56, -⟩ := offs (top := top) h
  unfold pro
  repeat rw [get_ne (by omega)]

/-- **The prologue**: the frame, the saved words, the static data, the code. -/
theorem pro_ok {m : MachineState} {top ret : Word} {regs : Reg → Word} (hW : Windows env top m)
    (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 224 ≤ top.toNat)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hS : env.Static m) :
    Base env m top ret regs (pro m top ret regs) := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨o8, o16, o24, o32, o40, o48, o56, -⟩ := offs (top := top) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold pro
    repeat refine Tactic.frame_store ?_ (by omega) (by omega)
    exact Tactic.frame_refl hnx
  · unfold pro Slots
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (repeat rw [get_ne (by omega)]) <;> rw [MachineState.getMem_setMem_eq]
  · unfold pro
    repeat (first | exact hS | refine Env.static_setMem_stack ?_ (by omega))
  · unfold pro; simp only [MachineState.code_setMem]

/-- **A word of a copy**: the bytes from `s` at `d`, both aligned. -/
theorem cp_word {m m' : MachineState} {d s : Word} {n w : Nat} (hd : d.toNat % 8 = 0) (hs : s.toNat % 8 = 0)
    (hdn : d.toNat + n < 2 ^ 64) (hsn : s.toNat + n < 2 ^ 64) (hw : 8 * w + 8 ≤ n)
    (h : ∀ k, k < n → m'.getByte (d + BitVec.ofNat 64 k) = m.getByte (s + BitVec.ofNat 64 k)) :
    m'.getMem (d + BitVec.ofNat 64 (8 * w)) = m.getMem (s + BitVec.ofNat 64 (8 * w)) :=
  Proof.Transcript.getMem_of_bytes (by rw [toNat_add_ofNat (by omega)]; omega)
    (by rw [toNat_add_ofNat (by omega)]; omega) fun k hk => by
      rw [← PairFormT.add_split, ← PairFormT.add_split]; exact h _ (by omega)

/-- The cursor's first value. -/
theorem p0 {J b : Word} (hJ : J.toNat ≤ 3) (hb : b.toNat + 128 < 2 ^ 64) :
    (J <<< 4 + J <<< 3 + b + 24#64).toNat = b.toNat + 24 * J.toNat + 24 := by
  have h4 : (J <<< 4).toNat = 16 * J.toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have h3 : (J <<< 3).toNat = 8 * J.toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  simp only [BitVec.toNat_add, h4, h3, BitVec.toNat_ofNat]
  omega

/-- **After the copy**: the frame and the rest of `Base`, the three elements, the alive range's bounds. -/
theorem after_cp {m m1 : MachineState} {top ret : Word} {regs R : Reg → Word}
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 224 ≤ top.toNat)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) (htag : m.getMem (regs .x11) = 1#64)
    (hB : Base env m top ret regs (pro m top ret regs))
    (d : env.Frame (top + 18446744073709551392#64) (CopyOut R (pro m top ret regs)) (pro m top ret regs) m1)
    (r10 : R .x10 = top + 18446744073709551400#64) (r12 : R .x12 = 88#64)
    (hcp : ∀ k, k < 88 → m1.getByte (top + 18446744073709551400#64 + BitVec.ofNat 64 k) =
      (pro m top ret regs).getByte (regs .x11 + 8#64 + BitVec.ofNat 64 k))
    (hS1 : env.Static m1) (hc1 : m1.code = m.code) :
    Base env m top ret regs m1 ∧ Elems env m m1 top ∧
      m1.getMem (top + 18446744073709551400#64) = m.getMem (regs .x11 + 8#64) ∧
      m1.getMem (top + 18446744073709551408#64) = m.getMem (regs .x11 + 16#64) ∧
      (m.getMem (regs .x11 + 8#64)).toNat ≤ (m.getMem (regs .x11 + 16#64)).toNat ∧
      (m.getMem (regs .x11 + 16#64)).toNat ≤ 3 := by
  obtain ⟨-, -, ⟨ha1, ha2⟩, hal, hP⟩ := hpre
  rw [h2] at ha1
  obtain ⟨hJE, hE3, hO⟩ := hP htag
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨o8, o16, o24, o32, o40, o48, o56, o64, o72, o80, o104, o96, o88, o128, o120, o112, o200, o208, o216,
    o224⟩ := offs (top := top) (by omega)
  obtain ⟨hF0, hsl, -, -⟩ := hB
  have oc : ∀ x : Word, CopyOut R (pro m top ret regs) x → top.toNat - 216 ≤ x.toNat ∧ x.toNat < top.toNat - 128 :=
    fun x hx => by
      unfold CopyOut DwordsOf InRange at hx
      rw [r10, r12, toNat_alignToDword] at hx
      simp only [BitVec.toNat_ofNat] at hx
      omega
  have F1 : env.Frame top Tactic.F m m1 := hF0.trans d (by omega) fun x hx => .inl (by have := oc x hx; omega)
  have k1 : ∀ x : Word, (x.toNat < (env.next m).toNat ∨ top.toNat ≤ x.toNat) → m1.getMem x = m.getMem x :=
    fun x hx => F1.2.2 x fun hw => by
      have := F1.1; have := F1.2.1
      rcases hw with hw | hw | hw | hw
      · omega
      · omega
      · rw [hw] at hx; omega
      · exact hw
  have hcp' : ∀ k, k < 88 → m1.getByte (top + 18446744073709551400#64 + BitVec.ofNat 64 k) =
      m.getByte (regs .x11 + 8#64 + BitVec.ofNat 64 k) := fun k hk => by
    have ha : top.toNat ≤ (alignToDword (regs .x11 + 8#64 + BitVec.ofNat 64 k)).toNat := by
      have e1 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
      have e2 : (regs .x11 + 8#64 + BitVec.ofNat 64 k).toNat = (regs .x11).toNat + 8 + k := by
        rw [toNat_add_ofNat (by omega), e1]
      rw [toNat_alignToDword, e2]; omega
    rw [hcp k hk]
    unfold MachineState.getByte
    rw [pro_get (by omega) (.inl ha)]
  have cw : ∀ w, w < 11 → m1.getMem (top + 18446744073709551400#64 + BitVec.ofNat 64 (8 * w)) =
      m.getMem (regs .x11 + 8#64 + BitVec.ofNat 64 (8 * w)) := fun w hw =>
    cp_word (by omega) (by rw [toNat_add_ofNat (by omega)]; omega) (by omega)
      (by rw [toNat_add_ofNat (by omega)]; omega) (by omega) hcp'
  have w0 := cw 0 (by omega)
  have w1 := cw 1 (by omega)
  simp only [Nat.mul_zero, BitVec.add_zero] at w0
  refine ⟨⟨F1, ?_, hS1, hc1⟩, fun i hi => ?_, by simpa using w0, ?_, hJE, hE3⟩
  · have es' : ∀ cc : Word, ∀ k, cc.toNat + k = 2 ^ 64 → 0 < k → k ≤ 56 →
        m1.getMem (top + cc) = (pro m top ret regs).getMem (top + cc) := fun cc k hc h0 hk => by
      have := top_sub (top := top) hc (by omega)
      exact fkeep d (.inr (by omega)) (.inr (by have := d.2.1; omega)) (fun e => by rw [e] at this; omega)
        fun h => by have := oc _ h; omega
    obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hsl
    exact ⟨by rw [es' _ 8 rfl (by omega) (by omega), s1], by rw [es' _ 16 rfl (by omega) (by omega), s2],
      by rw [es' _ 24 rfl (by omega) (by omega), s3], by rw [es' _ 32 rfl (by omega) (by omega), s4],
      by rw [es' _ 40 rfl (by omega) (by omega), s5], by rw [es' _ 48 rfl (by omega) (by omega), s6],
      by rw [es' _ 56 rfl (by omega) (by omega), s7]⟩
  · have eS : el top i = top + 18446744073709551400#64 + BitVec.ofNat 64 (8 * (2 + 3 * i)) := by
      unfold el; apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat (a := top + 18446744073709551416#64) (by omega),
        toNat_add_ofNat (a := top + 18446744073709551400#64) (by omega), o200, o216]; omega
    have eT : regs .x11 + BitVec.ofNat 64 (24 * i + 24) = regs .x11 + 8#64 + BitVec.ofNat 64 (8 * (2 + 3 * i)) := by
      have e1 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat (a := regs .x11) (by omega), toNat_add_ofNat (a := regs .x11 + 8#64) (by omega), e1]
      omega
    have g : ∀ c, c < 3 → m1.getMem (el top i + BitVec.ofNat 64 (8 * c)) =
        m.getMem (regs .x11 + BitVec.ofNat 64 (24 * i + 24) + BitVec.ofNat 64 (8 * c)) := fun c hc => by
      rw [eS, eT, ← PairFormT.add_split (top + 18446744073709551400#64), ← PairFormT.add_split (regs .x11 + 8#64),
        show 8 * (2 + 3 * i) + 8 * c = 8 * (2 + 3 * i + c) by omega]
      exact cw (2 + 3 * i + c) (by omega)
    have eE : (el top i).toNat = top.toNat - 200 + 24 * i := by
      unfold el; rw [toNat_add_ofNat (by omega), o200]
    have g0 : m1.getMem (el top i) = m.getMem (regs .x11 + BitVec.ofNat 64 (24 * i + 24)) := by
      rw [eS, eT]; exact cw (2 + 3 * i) (by omega)
    rcases hO i hi with h1 | hF
    · exact .inl (g0.trans h1)
    · have hfoot := hF.foot
      obtain ⟨G, ep, el'⟩ := StateDerivedT.FormT.move (d := el top i) hF F1.1 (.inr ⟨by omega, by omega⟩)
        (by rw [eE]; omega) g0 (g 1 (by omega)) (g 2 (by omega))
        fun x l1 l2 => k1 x (.inl (by rcases hfoot with h | ⟨-, h, -⟩ <;> omega))
      refine .inr ⟨G, ?_⟩
      rw [ep, el']
      rcases hfoot with h | ⟨-, h, -⟩
      · exact .inl h
      · exact .inr h

  · rw [show top + 18446744073709551400#64 + BitVec.ofNat 64 (8 * 1) = top + 18446744073709551408#64 from by
      rw [BitVec.add_assoc]; rfl, show regs .x11 + 8#64 + BitVec.ofNat 64 (8 * 1) = regs .x11 + 16#64 from by
      rw [BitVec.add_assoc]; rfl] at w1
    exact w1
/-- `FormR` of `Form::zero()`'s words. -/
theorem zeroR {m : MachineState} : FormR env m 0#64 8#64 0#64 :=
  ⟨.inl rfl, by decide, Nat.le_refl _, fun t ht => by simp at ht⟩

set_option rv_sym.heap true in
/-- **The sum over the flattened `Option<[Form; 3]>` is total**, with 224 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needM : Nat} (hnA : 224 + needA ≤ need) (hnM : 224 + needM ≤ need)
    (hcp : MemcpySpecT env p L.memcpy.idx needM) (hadd : FormAddT.SpecT env p L.add.idx needA) :
    SpecT env p i need := by
  have hadd' : HoldsT env p L.add.idx needA (APre env) (APost env) FormAddT.OutT AbortStop := by
    unfold APre APost; exact hadd
  suffices h : HoldsT env p i need (PreS env) (PostT env) OutT AbortStop by rwa [preS_eq] at h
  rv_autoT hp stop [48, 100] with [hL, hnA, hnM] using [hcp]
  all_goals
    have hP : PreT env regs m := by rw [← preS_eq]; exact hpre_6
    have hlim : env.stackLimit.toNat + 224 ≤ top.toNat := by omega
    have hlay := env.layout
    have htl := hpre_8.top_le
    have hna := hpre_8.nextAddr_ge
    have ha := hP.2.2.1
    have hal := hP.2.2.2.1
    rw [hpre_2] at ha
    unfold StackObj at ha
    have hB0 := pro_ok (ret := ret) (regs := regs) hpre_8 hpre_7 hlim hpre_5 hpre_4
    have hfin := fin hp hL hk hpre_8 hpre_7 hlim hP hpre_2
  all_goals try (rw [inWindow_iff]; omega)
  all_goals try omega
  all_goals
    obtain ⟨o8, o16, o24, o32, o40, o48, o56, o64, o72, o80, o104, o96, o88, o128, o120, o112, o200, o208, o216,
      o224⟩ := offs (top := top) (by omega)
    have e8 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
    have n88 : (88#64 : Word).toNat = 88 := rfl
  · exact hfin _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hB0 zeroR (.inl rfl)
  · rw [e8, n88]; omega
  · intro _ b h1 h2
    unfold InRange at h1 h2
    rw [n88, o216] at h1
    rw [n88, e8] at h2
    omega
  · right
    rw [n88, o216]
    refine ⟨.inr ⟨by omega, by omega⟩, ?_, ?_, ?_⟩
    · unfold OffStack; rw [o224, o216]; omega
    · rw [inWindow_iff, e8]; omega
    · unfold OffStack; rw [o224, e8]; omega
  all_goals
    have htag : m.getMem (regs .x11) = 1#64 := by rw [← pro_get (by omega) (.inl ha.1)]; exact hc_1
    obtain ⟨B1, E1, j1, e1, hJE, hE3⟩ := after_cp hpre_8 hpre_7 hlim hP hpre_2 htag hB0 hret1_14 rfl rfl
      (fun k hk => hret1_17 k hk) hret1_15 (by rw [hret1_19]; exact hB0.2.2.2)
  · have hne : (m1.getMem (top + 18446744073709551400#64)).toNat ≠ (m1.getMem (top + 18446744073709551408#64)).toNat :=
      fun h => hc (BitVec.eq_of_toNat_eq h)
    rw [j1, e1] at hne
    refine loop hp hL hnA hadd' hk hstop hpre_3 hpre_8 hpre_7 hP hpre_2
      ((m.getMem (regs .x11 + 16#64)).toNat - (m.getMem (regs .x11 + 8#64)).toNat - 1) _ _
      ⟨m1.getMem (top + 18446744073709551400#64), m1.getMem (top + 18446744073709551408#64),
        m1.getMem (top + 18446744073709551400#64) <<< 4 + m1.getMem (top + 18446744073709551400#64) <<< 3 +
          (top + 18446744073709551400#64) + 24#64, 0#64, 8#64, 0#64,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_,
        zeroR, .inl rfl, B1, E1⟩
    · rw [e1]; exact hE3
    · rw [j1, e1]; omega
    · rw [p0 (by rw [j1]; omega) (by omega), o216, j1]; omega
  · exact hfin _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ B1 zeroR (.inl rfl)

end Rv64mc.Proof.Layout.SumFlatT

/-- info: 'Rv64mc.Proof.Layout.SumFlatT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.SumFlatT.total
