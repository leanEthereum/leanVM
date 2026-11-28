/-
  Rv64mc.Proof.Layout.LayoutLimbF

  `layout_limb(even, odd, flag, missing)` (function 209) computes `Model.layoutLimbRust`: `LayoutLimbT`'s run with
  the values. Each `Option<usize>` is a tag register (`0` or `1`, the precondition) and a value register (`optW`).
  `col` and `prod` are taken with both their aligned contract and their `self` value (`and_post`, `ColAF`,
  `ProdAF`). On the col path (`p23F`) `col`'s `self` value at `sret` is the result; on the constant path (`p97F`)
  `constant(0)`'s, moved to `sret`. On the sum path the three optional products in the frame hold their values
  (`OptVal`: `None` the capacity `-1`, a `Form` in `[NEXT at entry, NEXT)` with indices below `2^64`), kept across
  each `col` or `prod` (`slot_v`), and the option they are copied into holds them for the sum (`SumFlatF.ValF`,
  `finF`), whose result is the present ones' sum. Each path takes the Model's value in its head's registers as a
  hypothesis (`hv`), which the entry discharges from the branch conditions (`limbV_col`, `limbV_const`,
  `limbV_39`, `limbV_57`).

  ## Main definitions

  * `optW`, `limbV`, `PreF`, `PostF`, `SpecF`, `specW`, `ColAF`, `ProdAF`, `OptVal`

  ## Main results

  * `and_post`, `formIn_lo`, `selfV_lo`, `slot_v`, `finF`, `p57F`, `p39F`, `p97F`, `p23F`, `totalF`
-/

import Rv64mc.Proof.Layout.LayoutLimbT
import Rv64mc.Proof.Layout.SumFlatF
import Rv64mc.Proof.Layout.ColF
import Rv64mc.Proof.Layout.ProdF

namespace Rv64mc.Proof.Layout.LayoutLimbF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.MemoryIfT (Fresh40)
open Rv64mc.Proof.Layout.SumArr3T (PostT OutT)
open Rv64mc.Proof.Layout.FormRegT (FormR FreshR)
open Rv64mc.Proof.Layout.ConstantT (SretWin)
open Rv64mc.Proof.Layout.TermAlT (FormAl)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.LayoutLimbT (PreT Opt ob offs ob_keep ob_rd ob_static ob_opt opt_keep slot_step Hi ob_frame
  ob_next fin_ok col_ok st_ok)
open Rv64mc.Gen.Verifier.Layout.LayoutLimb (Link tmpl)
open LeanVM.Protocol.Verifier (Form)

variable {env : Env}

/-! ## Contracts with two postconditions -/

/-- **Two total contracts of the same function under the same precondition** give one with both postconditions. -/
theorem and_post {p : Lprog (Op Reg) Reg} {f need : Nat} {Pre : (Reg → Word) → MachineState → Prop}
    {Post Post' : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Out Out' : (Reg → Word) → MachineState → Word → Prop}
    {Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    (h : HoldsT env p f need Pre Post Out Stop) (h' : HoldsT env p f need Pre Post' Out' AbortStop) :
    HoldsT env p f need Pre (fun regs m r' m' => Post regs m r' m' ∧ Post' regs m r' m') Out Stop :=
  (h.of_holds h'.holds_abort).mono
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, ⟨hP, hP, he.2 ▸ hw⟩, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

/-- `col`'s aligned contract and its `self` value. -/
def ColAF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun regs m => Constant.ColPre env regs m ∧ SretWin env regs m)
    (fun regs m r' m' => (Constant.Post env (Model.colRust (regs .x11).toNat (regs .x12).toNat) regs m r' m' ∧
      FormAl m' (regs .x10)) ∧
      SelfV env (env.next m) (regs .x10) m' (Model.colRust (regs .x11).toNat (regs .x12).toNat).terms)
    Term.Out AbortStop

/-- `prod`'s aligned contract and its `self` value. -/
def ProdAF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun regs m => Constant.ColPre env regs m ∧ SretWin env regs m)
    (fun regs m r' m' =>
      (Constant.Post env (Model.prodRust (regs .x11).toNat (regs .x12).toNat (regs .x13).toNat) regs m r' m' ∧
        FormAl m' (regs .x10)) ∧
      SelfV env (env.next m) (regs .x10) m'
        (Model.prodRust (regs .x11).toNat (regs .x12).toNat (regs .x13).toNat).terms)
    Term.Out AbortStop

theorem colAF_of {p : Lprog (Op Reg) Reg} {i need : Nat} (h : ColAlT.colSpecT env p i need)
    (h' : ColF.colSpecF env p i need) : ColAF env p i need := and_post h h'

theorem prodAF_of {p : Lprog (Op Reg) Reg} {i need : Nat} (h : ProdAlT.prodSpecT env p i need)
    (h' : ProdF.prodSpecF env p i need) : ProdAF env p i need := and_post h h'

/-! ## The values -/

/-- **The `Option<usize>` of a tag and a value register.** -/
def optW (t v : Word) : Option Nat := if t = 1#64 then some v.toNat else none

/-- **The Model's value** of `layout_limb` at the entry's registers. -/
def limbV (regs : Reg → Word) : Form :=
  Model.layoutLimbRust (optW (regs .x11) (regs .x12)) (optW (regs .x13) (regs .x14)) (regs .x15).toNat
    (optW (regs .x16) (regs .x17))

/-- **The functional precondition**: `LayoutLimbT.PreT`, each option's tag `0` or `1`. -/
def PreF (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ (regs .x11 = 0#64 ∨ regs .x11 = 1#64) ∧ (regs .x13 = 0#64 ∨ regs .x13 = 1#64) ∧
    (regs .x16 = 0#64 ∨ regs .x16 = 1#64)

/-- **The functional postcondition**: `SumArr3T.PostT`, `sret` holding `limbV` as a `self` value whose buffers were
    allocated by the call. -/
def PostF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ SelfV env (env.next m) (regs .x10) m' (limbV regs).terms

/-- **The functional total contract of `layout_limb`.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreF env) (PostF env) OutT AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsW env p i need (PreF env) (PostF env) OutT

theorem ofF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  h.holds_abort_code

@[irreducible] def PreFS (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := PreF env regs m

@[irreducible] def PostFS (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  PostF env regs m r' m'

/-- **An optional product's value**: `None` is the capacity `-1`; a `Form` in the slot `s` (capacity `c`) in
    `[NEXT at entry, NEXT)`, its indices below `2^64`. -/
def OptVal (env : Env) (m M : MachineState) (c s : Word) : Option Form → Prop
  | none => c = 18446744073709551615#64
  | some f => M.getMem s = c ∧ FormIn (env.next m) (env.next M) M s f ∧ ∀ t ∈ f.terms, ∀ i ∈ t.1, i < 2 ^ 64

/-- **A `Form` in a region with a lower start.** -/
theorem formIn_lo {lo lo' hi a : Word} {M : MachineState} {f : Form} (h : FormIn lo hi M a f)
    (hl : lo'.toNat ≤ lo.toNat) : FormIn lo' hi M a f := by
  obtain ⟨q, cap, hv, hb⟩ := h
  refine ⟨q, cap, ⟨hv.ptr_eq, hv.cap_eq, hv.len_eq, hv.len_le, hv.cap_lt, hv.elems.1, fun k hk => ?_⟩, ?_⟩
  · obtain ⟨q2, cap2, hv2, hb2, he2⟩ := hv.elems.2 k hk
    refine ⟨q2, cap2, hv2, ?_, he2⟩
    rcases hb2 with h | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr ⟨by omega, h2⟩
  · rcases hb with h | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr ⟨by omega, h2⟩

/-- **A `self` value with a lower start.** -/
theorem selfV_lo {lo lo' a : Word} {M : MachineState} {acc : List (List Nat × E)} (h : SelfV env lo a M acc)
    (hl : lo'.toNat ≤ lo.toNat) : SelfV env lo' a M acc :=
  ⟨formIn_lo h.1 hl, h.2⟩

theorem ofLimbsW_zero : Model.ofLimbsW (0#64, 0#64) = 0 := by
  rw [show ((0#64, 0#64) : Model.Limbs) = Model.limbs 0 from Model.limbs_zero.symm, Model.ofLimbsW_limbs]

/-- **A `col` or `prod` into the frame slot `d`**: the slot holds its value, every other slot's value is kept. -/
theorem slot_v {m M M2 : MachineState} {top ret d : Word} {regs R' : Reg → Word} {f : Form}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 272 ≤ top.toNat)
    (hB : SumFlatT.Base env m top ret regs M) (hd1 : top.toNat - 272 ≤ d.toNat) (hd2 : d.toNat + 24 ≤ top.toNat - 56)
    (hF : env.Frame (top + 18446744073709551344#64) (Term.Out R' M) M M2) (r10 : R' .x10 = d)
    (hS : SelfV env (env.next M) d M2 f.terms) :
    OptVal env m M2 (M2.getMem d) d (some f) ∧
      ∀ c s o, OptVal env m M c s o → top.toNat - 272 ≤ s.toNat → (s.toNat + 24 ≤ d.toNat ∨ d.toNat + 24 ≤ s.toNat) →
        s.toNat + 24 ≤ top.toNat → OptVal env m M2 c s o := by
  have hlay := env.layout
  have htl := hW.top_le
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  have q272 := top_sub (top := top) (c := 18446744073709551344#64) (k := 272) rfl (by omega)
  have ho : ∀ x : Word, Term.Out R' M x → d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + 24 := fun x hx => by
    unfold Term.Out InRange at hx; rw [r10] at hx; simp only [Layouts.Form.byteSize] at hx; omega
  have hM := hB.1.2.1
  have n1 := hB.1.1
  have n2 := hF.1
  have hM2 := hF.2.1
  have kp : ∀ x : Word, top.toNat - 272 ≤ x.toNat → (x.toNat < d.toNat ∨ d.toNat + 24 ≤ x.toNat) →
      M2.getMem x = M.getMem x := fun x l1 l2 =>
    fkeep hF (.inr (by omega)) (.inr (by omega)) (fun h => by rw [h] at l1; have := hW.nextAddr_ge; omega)
      fun h => by have := ho x h; omega
  have kn : ∀ x : Word, x.toNat < (env.next M).toNat → M2.getMem x = M.getMem x := fun x l1 =>
    fkeep hF (.inl (by omega)) (.inl l1) (fun h => by rw [h] at l1; omega) fun h => by have := ho x h; omega
  refine ⟨⟨rfl, formIn_lo hS.1 n1, FormAddG.selfV_idx hS⟩, fun c s o h l1 l2 l3 => ?_⟩
  cases o with
  | none => exact h
  | some g =>
    obtain ⟨e, hg, hi⟩ := h
    refine ⟨by rw [kp s (by omega) (by omega)]; exact e, AddScaledVals.formIn_mono (FormInKeep.formIn_keep hg
      (fun j hj => kp _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega))
      fun b _ h2 => kn b h2) n2, hi⟩

/-! ## The sum path's end -/

theorem OptVal.idx {m M : MachineState} {c s : Word} {o : Option Form} (h : OptVal env m M c s o) :
    ∀ f ∈ o, ∀ t ∈ f.terms, ∀ i ∈ t.1, i < 2 ^ 64 := by
  intro f hf
  cases o with
  | none => simp at hf
  | some g => simp only [Option.mem_def, Option.some.injEq] at hf; subst hf; exact h.2.2

/-- **An optional product's value copied** into the option: its three words, the region kept. -/
theorem optV_of {m M M' : MachineState} {c s d : Word} {o : Option Form} (h : OptVal env m M c s o)
    (h0 : M'.getMem d = c) (h8 : M'.getMem (d + 8#64) = M.getMem (s + 8#64))
    (h16 : M'.getMem (d + 16#64) = M.getMem (s + 16#64))
    (hk : ∀ x : Word, x.toNat < (env.next M).toNat → M'.getMem x = M.getMem x) :
    FormRegF.OptV (env.next m) (env.next M) M' d o := by
  cases o with
  | none => exact h0.trans h
  | some f =>
    obtain ⟨e, hf, -⟩ := h
    exact FormInKeep.formIn_move hf (FormRegF.words3 (h0.trans e.symm) h8 h16) fun b _ h2 => hk b h2

/-- **The option's values**: its tag `Some`, its three elements the products'. -/
theorem valF_ob {m M : MachineState} {top ret c0 c1 c2 : Word} {regs : Reg → Word} {o0 o1 o2 : Option Form}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 272 ≤ top.toNat)
    (hB : SumFlatT.Base env m top ret regs M) (v0 : OptVal env m M c0 (top + 18446744073709551536#64) o0)
    (v1 : OptVal env m M c1 (top + 18446744073709551512#64) o1)
    (v2 : OptVal env m M c2 (top + 18446744073709551488#64) o2) :
    (∀ i, i < 3 → FormRegF.OptV (env.next m) (env.next M) (ob M top c0 c1 c2)
      (top + 18446744073709551344#64 + BitVec.ofNat 64 (24 * i + 24)) ([o0, o1, o2].getD i none)) ∧
      (env.next M).toNat ≤ (env.next M).toNat ∧ ∀ o ∈ [o0, o1, o2], ∀ f ∈ o, ∀ t ∈ f.terms, ∀ i ∈ t.1, i < 2 ^ 64 := by
  have hlay := env.layout
  have htl := hW.top_le
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  have hx1 := hB.1.2.1
  have hk : ∀ x : Word, x.toNat < (env.next M).toNat → (ob M top c0 c1 c2).getMem x = M.getMem x :=
    fun x hx => ob_keep (by omega) (.inl (by omega))
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8⟩ := ob_rd (M := M) (top := top) (c0 := c0) (c1 := c1) (c2 := c2)
  have a8 : ∀ a b : Word, a + b + 8#64 = a + (b + 8#64) := fun a b => BitVec.add_assoc a b 8#64
  have a16 : ∀ a b : Word, a + b + 16#64 = a + (b + 16#64) := fun a b => BitVec.add_assoc a b 16#64
  refine ⟨fun j hj => ?_, Nat.le_refl _, ?_⟩
  · rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rw [show top + 18446744073709551344#64 + BitVec.ofNat 64 (24 * 0 + 24) = top + 18446744073709551368#64 by
        rw [BitVec.add_assoc]; rfl]
      refine optV_of v0 r0 ?_ ?_ hk
      · rw [a8, a8]; exact r1
      · rw [a16, a16]; exact r2
    · rw [show top + 18446744073709551344#64 + BitVec.ofNat 64 (24 * 1 + 24) = top + 18446744073709551392#64 by
        rw [BitVec.add_assoc]; rfl]
      refine optV_of v1 r3 ?_ ?_ hk
      · rw [a8, a8]; exact r4
      · rw [a16, a16]; exact r5
    · rw [show top + 18446744073709551344#64 + BitVec.ofNat 64 (24 * 2 + 24) = top + 18446744073709551416#64 by
        rw [BitVec.add_assoc]; rfl]
      refine optV_of v2 r6 ?_ ?_ hk
      · rw [a8, a8]; exact r7
      · rw [a16, a16]; exact r8
  · intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact v0.idx
    · exact v1.idx
    · exact v2.idx

/-- The option's alive range `0..3`, its tag `Some`: the present products. -/
theorem flatV_ob {M : MachineState} {top c0 c1 c2 : Word} {o0 o1 o2 : Option Form} :
    SumFlatF.flatV [o0, o1, o2] (ob M top c0 c1 c2) (top + 18446744073709551344#64) = [o0, o1, o2].filterMap id := by
  have t0 : (ob M top c0 c1 c2).getMem (top + 18446744073709551344#64) = 1#64 := by ob_rd
  have t8 : (ob M top c0 c1 c2).getMem (top + 18446744073709551344#64 + 8#64) = 0#64 := by
    rw [show top + 18446744073709551344#64 + 8#64 = top + 18446744073709551352#64 by rw [BitVec.add_assoc]; rfl]
    ob_rd
  have t16 : (ob M top c0 c1 c2).getMem (top + 18446744073709551344#64 + 16#64) = 3#64 := by
    rw [show top + 18446744073709551344#64 + 16#64 = top + 18446744073709551360#64 by rw [BitVec.add_assoc]; rfl]
    ob_rd
  unfold SumFlatF.flatV SumFlatF.present
  rw [t0, t8, t16]
  rfl

/-- `sum`'s functional postcondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def SPostF (env : Env) (os : List (Option Form)) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  SumFlatF.PostF env os regs m r' m'

set_option rv_sym.heap true in
/-- **From the option's stores** (instruction 66): `LayoutLimbT.fin` with the products' values. -/
theorem finF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS : Nat} (hnS : 272 + needS ≤ need)
    (hsum : SumFlatF.SpecF env p L.sumFlattenIntoIterOptionFormN3.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostFS env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M o0 o1 o2, R .x2 = top + 18446744073709551344#64 → R .x8 = regs .x10 → Hi regs R →
      SumFlatT.Base env m top ret regs M →
      Opt env M (R .x19) (top + 18446744073709551536#64) → Opt env M (R .x18) (top + 18446744073709551512#64) →
      Opt env M (R .x10) (top + 18446744073709551488#64) →
      OptVal env m M (R .x19) (top + 18446744073709551536#64) o0 →
      OptVal env m M (R .x18) (top + 18446744073709551512#64) o1 →
      OptVal env m M (R .x10) (top + 18446744073709551488#64) o2 →
      limbV regs = Model.formSumRust ([o0, o1, o2].filterMap id) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩ := by
  intro R M o0 o1 o2 r2 r8 hH hB p0 p1 p2 v0 v1 v2 hv
  have hsum' : HoldsT env p L.sumFlattenIntoIterOptionFormN3.idx needS
      (fun rs n => SumFlatT.PreT env rs n ∧ SumFlatF.ValF env [o0, o1, o2] (env.next m) (env.next M) rs n)
      (SPostF env [o0, o1, o2]) SumArr3T.OutT AbortStop := by
    unfold SPostF; exact hsum [o0, o1, o2] (env.next m) (env.next M)
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  have hlay := env.layout
  have htl := hW.top_le
  have n1 := hB.1.1
  obtain ⟨k22, k23, k24, k25, k26, k27⟩ := hH
  obtain ⟨-, ⟨t1, t2, t3, t4, t5, t6, t7⟩, -, hcode⟩ := id hB
  replace hB : True → SumFlatT.Base env m top ret regs M := fun _ => hB
  replace v0 : True → OptVal env m M (R .x19) (top + 18446744073709551536#64) o0 := fun _ => v0
  replace v1 : True → OptVal env m M (R .x18) (top + 18446744073709551512#64) o1 := fun _ => v1
  replace v2 : True → OptVal env m M (R .x10) (top + 18446744073709551488#64) o2 := fun _ => v2
  replace hv : True → limbV regs = Model.formSumRust ([o0, o1, o2].filterMap id) := fun _ => hv
  rv_introT r2
  rv_symT hp with [hL, hnS] using [hsum']
  · exact ob_static (hW.top_le) (by omega) (hB trivial).2.2.1
  · exact (hB trivial).1.2.1
  · intro _; exact ⟨by decide, by decide, ob_opt hW h16 (by omega) (hB trivial) p0 p1 p2⟩
  · intro _; exact valF_ob hW (by omega) (hB trivial) (v0 trivial) (v1 trivial) (v2 trivial)
  · have hS := hret1_16
    unfold SPostF SumFlatF.PostF at hS
    obtain ⟨hPT, hSV⟩ := hS
    have nO := ob_next (c0 := R .x19) (c1 := R .x18) (c2 := R .x10) hWM (by omega)
    obtain ⟨hP, hF⟩ := fin_ok hW (by omega) (hB trivial)
      (c0 := R .x19) (c1 := R .x18) (c2 := R .x10) (by rw [← r8]; rfl) hret1_14
      (by unfold LayoutLimbT.SPost; exact hPT)
    have V : SelfV env (env.next m) (regs .x10) m1 (limbV regs).terms := by
      have h1 : SelfV env (env.next m) (R .x8) m1 (Model.formSumRust (SumFlatF.flatV [o0, o1, o2]
          (ob M top (R .x19) (R .x18) (R .x10)) (top + 18446744073709551344#64))).terms :=
        selfV_lo hSV (by unfold ob at nO; rw [nO]; exact n1)
      rw [r8, flatV_ob] at h1
      rw [hv trivial]; exact h1
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hF, hret1_15, ?_⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]; exact t2
    · rw [Tactic.rf_get_x9]; exact t3
    · rw [Tactic.rf_get_x18]; exact t4
    · rw [Tactic.rf_get_x19]; exact t5
    · rw [Tactic.rf_get_x20]; exact t6
    · rw [Tactic.rf_get_x21]; exact t7
    · rw [Tactic.rf_get_x22]; exact k22
    · rw [Tactic.rf_get_x23]; exact k23
    · rw [Tactic.rf_get_x24]; exact k24
    · rw [Tactic.rf_get_x25]; exact k25
    · rw [Tactic.rf_get_x26]; exact k26
    · rw [Tactic.rf_get_x27]; exact k27
    · unfold PostFS PostF; exact ⟨hP _, V⟩

/-! ## The Model's value on each path -/

/-- `sltu`'s test of two words' `xor` against `1`: their equality. -/
theorem ult_xor {a b : BitVec 64} : BinOp.ult.eval (a ^^^ b) 1#64 = if a = b then 1#64 else 0#64 := by
  show (if BitVec.ult (a ^^^ b) 1#64 then 1#64 else 0#64) = _
  by_cases h : a = b
  · subst h; simp
  · have hne : (a ^^^ b) ≠ 0#64 := fun e => h (by simpa using e)
    have : ¬ BitVec.ult (a ^^^ b) 1#64 := by
      intro hl
      simp only [BitVec.ult, decide_eq_true_eq] at hl
      have e1 : (1#64 : BitVec 64).toNat = 1 := rfl
      rw [e1] at hl
      exact hne (BitVec.eq_of_toNat_eq (show (a ^^^ b).toNat = 0 by omega))
    simp [this, h]

/-- **The col path's value**: `a` present and equal to `b`. -/
theorem limbV_col {r : Reg → Word} {av bv : Word} (t1 : r .x11 = 0#64 ∨ r .x11 = 1#64)
    (t2 : r .x13 = 0#64 ∨ r .x13 = 1#64) (t3 : r .x16 = 0#64 ∨ r .x16 = 1#64)
    (hav : av = if r .x11 &&& 1#64 = 0#64 then r .x17 else r .x12)
    (hbv : bv = if r .x13 &&& 1#64 = 0#64 then r .x17 else r .x14)
    (h1 : ¬ r .x16 ||| r .x11 = 0#64) (h2 : ¬ (r .x16 ||| r .x13) &&& BinOp.ult.eval (av ^^^ bv) 1#64 = 0#64) :
    limbV r = Model.colRust av.toNat 0 := by
  rw [ult_xor] at h2
  unfold limbV
  rcases t1 with e1 | e1 <;> rcases t2 with e2 | e2 <;> rcases t3 with e3 | e3
  all_goals simp only [e1, e2, e3] at hav hbv h1 h2 ⊢
  all_goals subst hav hbv
  all_goals split_ifs at h2 with hab
  all_goals simp_all [optW, Model.layoutLimbRust]

/-- **The constant path's value**: `a` and `b` absent. -/
theorem limbV_const {r : Reg → Word} (t1 : r .x11 = 0#64 ∨ r .x11 = 1#64) (t2 : r .x13 = 0#64 ∨ r .x13 = 1#64)
    (t3 : r .x16 = 0#64 ∨ r .x16 = 1#64) (h1 : r .x16 ||| r .x11 = 0#64) (h2 : r .x16 ||| r .x13 = 0#64) :
    limbV r = Model.constantRust 0 := by
  unfold limbV
  rcases t1 with e1 | e1 <;> rcases t2 with e2 | e2 <;> rcases t3 with e3 | e3
  all_goals simp only [e1, e2, e3] at h1 h2 ⊢
  all_goals simp_all [optW, Model.layoutLimbRust]

/-- **Label 35's value**: `a` absent, `b` present. -/
theorem limbV_57 {r : Reg → Word} {bv : Word} (t1 : r .x11 = 0#64 ∨ r .x11 = 1#64)
    (t2 : r .x13 = 0#64 ∨ r .x13 = 1#64) (t3 : r .x16 = 0#64 ∨ r .x16 = 1#64)
    (hbv : bv = if r .x13 &&& 1#64 = 0#64 then r .x17 else r .x14)
    (h1 : r .x16 ||| r .x11 = 0#64) (h2 : ¬ r .x16 ||| r .x13 = 0#64) :
    limbV r = Model.formSumRust ([none, none, some (Model.prodRust (r .x15).toNat bv.toNat 0)].filterMap id) := by
  unfold limbV
  rcases t1 with e1 | e1 <;> rcases t2 with e2 | e2 <;> rcases t3 with e3 | e3
  all_goals simp only [e1, e2, e3] at hbv h1 h2 ⊢
  all_goals subst hbv
  all_goals simp_all [optW, Model.layoutLimbRust]

/-- **Label 39's value**: `a` present, `b` absent or different. -/
theorem limbV_39 {r : Reg → Word} {av bv : Word} (t1 : r .x11 = 0#64 ∨ r .x11 = 1#64)
    (t2 : r .x13 = 0#64 ∨ r .x13 = 1#64) (t3 : r .x16 = 0#64 ∨ r .x16 = 1#64)
    (hav : av = if r .x11 &&& 1#64 = 0#64 then r .x17 else r .x12)
    (hbv : bv = if r .x13 &&& 1#64 = 0#64 then r .x17 else r .x14)
    (h1 : ¬ r .x16 ||| r .x11 = 0#64) (h2 : (r .x16 ||| r .x13) &&& BinOp.ult.eval (av ^^^ bv) 1#64 = 0#64) :
    limbV r = Model.formSumRust ([some (Model.colRust av.toNat 0),
      some (Model.prodRust (r .x15).toNat av.toNat 0),
      if (r .x16 ||| r .x13) &&& 1#64 = 0#64 then none
      else some (Model.prodRust (r .x15).toNat bv.toNat 0)].filterMap id) := by
  rw [ult_xor] at h2
  unfold limbV
  rcases t1 with e1 | e1 <;> rcases t2 with e2 | e2 <;> rcases t3 with e3 | e3
  all_goals simp only [e1, e2, e3] at hav hbv h1 h2 ⊢
  all_goals subst hav hbv
  all_goals split_ifs at h2 with hab
  all_goals simp_all [optW, Model.layoutLimbRust, BitVec.toNat_inj]

/-! ## The paths -/

set_option rv_sym.heap true in
/-- **From label 57** (pc 114): `LayoutLimbT.p57` with the products' values. -/
theorem p57F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needP needS : Nat} (hnP : 272 + needP ≤ need) (hnS : 272 + needS ≤ need)
    (hprod : ProdAF env p L.prod.idx needP)
    (hsum : SumFlatF.SpecF env p L.sumFlattenIntoIterOptionFormN3.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostFS env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M o0 o1, R .x2 = top + 18446744073709551344#64 → R .x8 = regs .x10 → Hi regs R →
      SumFlatT.Base env m top ret regs M →
      Opt env M (R .x19) (top + 18446744073709551536#64) → Opt env M (R .x18) (top + 18446744073709551512#64) →
      OptVal env m M (R .x19) (top + 18446744073709551536#64) o0 →
      OptVal env m M (R .x18) (top + 18446744073709551512#64) o1 →
      limbV regs = Model.formSumRust ([o0, o1, some (Model.prodRust (R .x9).toNat (R .x14).toNat 0)].filterMap id) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩ := by
  intro R M o0 o1 r2 r8 hH hB p0 p1 v0 v1 hv
  have hfin := finF hp hL hnS hsum hk hstop hneed hW h16 hpre h2
  have hlim : env.stackLimit.toNat + 272 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  have hlay := env.layout
  have htl := hW.top_le
  replace hB : True → SumFlatT.Base env m top ret regs M := fun _ => hB
  replace p0 : True → Opt env M (R .x19) (top + 18446744073709551536#64) := fun _ => p0
  replace p1 : True → Opt env M (R .x18) (top + 18446744073709551512#64) := fun _ => p1
  replace v0 : True → OptVal env m M (R .x19) (top + 18446744073709551536#64) o0 := fun _ => v0
  replace v1 : True → OptVal env m M (R .x18) (top + 18446744073709551512#64) o1 := fun _ => v1
  replace hv : True → limbV regs =
      Model.formSumRust ([o0, o1, some (Model.prodRust (R .x9).toNat (R .x14).toNat 0)].filterMap id) := fun _ => hv
  rv_introT r2
  rv_symT hp stop [132] with [hL, hnP] using [hprod]
  · exact (hB trivial).2.2.1
  · exact (hB trivial).1.2.1
  · have q128 := top_sub (top := top) (c := 18446744073709551488#64) (k := 128) rfl (by omega)
    have q104 := top_sub (top := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
    have q80 := top_sub (top := top) (c := 18446744073709551536#64) (k := 80) rfl (by omega)
    obtain ⟨B2, O2, K⟩ := slot_step hW hlim (hB trivial) (d := top + 18446744073709551488#64) (by omega)
      (by omega) (by omega) hret1_14 rfl hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_21
    obtain ⟨V2, KV⟩ := slot_v hW hlim (hB trivial) (d := top + 18446744073709551488#64)
      (f := Model.prodRust (R .x9).toNat (R .x14).toNat 0) (by omega) (by omega) hret1_14 rfl ⟨hret1_19, hret1_20⟩
    obtain ⟨k22, k23, k24, k25, k26, k27⟩ := hH
    exact hfin _ _ o0 o1 _ rfl r8 ⟨k22, k23, k24, k25, k26, k27⟩ B2
      (K _ _ (p0 trivial) (by omega) (by omega) (by omega)) (K _ _ (p1 trivial) (by omega) (by omega) (by omega)) O2
      (KV _ _ _ (v0 trivial) (by omega) (by omega) (by omega)) (KV _ _ _ (v1 trivial) (by omega) (by omega) (by omega))
      V2 (hv trivial)

set_option rv_sym.heap true in
/-- **From label 39** (pc 78): `LayoutLimbT.p39` with the products' values. -/
theorem p39F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needP needS : Nat} (hnC : 272 + needC ≤ need) (hnP : 272 + needP ≤ need) (hnS : 272 + needS ≤ need)
    (hcol : ColAF env p L.col.idx needC) (hprod : ProdAF env p L.prod.idx needP)
    (hsum : SumFlatF.SpecF env p L.sumFlattenIntoIterOptionFormN3.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostFS env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M, R .x2 = top + 18446744073709551344#64 → R .x8 = regs .x10 → Hi regs R → SumFlatT.Base env m top ret regs M →
      limbV regs = Model.formSumRust ([some (Model.colRust (R .x12).toNat 0),
        some (Model.prodRust (R .x9).toNat (R .x12).toNat 0),
        if R .x10 &&& 1#64 = 0#64 then none else some (Model.prodRust (R .x9).toNat (R .x14).toNat 0)].filterMap id) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r8 hH hB hv
  have hfin := finF hp hL hnS hsum hk hstop hneed hW h16 hpre h2
  have h57 := p57F hp hL hnP hnS hprod hsum hk hstop hneed hW h16 hpre h2
  have hlim : env.stackLimit.toNat + 272 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  have hlay := env.layout
  have htl := hW.top_le
  have q128 := top_sub (top := top) (c := 18446744073709551488#64) (k := 128) rfl (by omega)
  have q104 := top_sub (top := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
  have q80 := top_sub (top := top) (c := 18446744073709551536#64) (k := 80) rfl (by omega)
  obtain ⟨k22, k23, k24, k25, k26, k27⟩ := hH
  replace hB : True → SumFlatT.Base env m top ret regs M := fun _ => hB
  replace hv : True → limbV regs = Model.formSumRust ([some (Model.colRust (R .x12).toNat 0),
      some (Model.prodRust (R .x9).toNat (R .x12).toNat 0),
      if R .x10 &&& 1#64 = 0#64 then none else some (Model.prodRust (R .x9).toNat (R .x14).toNat 0)].filterMap id) :=
    fun _ => hv
  rv_introT r2
  rv_symT hp stop [114, 132] with [hL, hnC, hnP] using [hcol, hprod]
  · exact (hB trivial).2.2.1
  · exact (hB trivial).1.2.1
  all_goals
    obtain ⟨B1, O1, -⟩ := slot_step hW hlim (hB trivial) (d := top + 18446744073709551536#64) (by omega)
      (by omega) (by omega) hret1_14 rfl hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_21
    obtain ⟨V1, -⟩ := slot_v hW hlim (hB trivial) (d := top + 18446744073709551536#64)
      (f := Model.colRust (R .x12).toNat 0) (by omega) (by omega) hret1_14 rfl ⟨hret1_19, hret1_20⟩
    obtain ⟨B2, O2, K2⟩ := slot_step hW hlim B1 (d := top + 18446744073709551512#64) (by omega)
      (by omega) (by omega) hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_21
    obtain ⟨V2, KV2⟩ := slot_v hW hlim B1 (d := top + 18446744073709551512#64)
      (f := Model.prodRust (R .x9).toNat (R .x12).toNat 0) (by omega) (by omega) hret2_14 rfl ⟨hret2_19, hret2_20⟩
    have O1' := K2 _ _ O1 (by omega) (by omega) (by omega)
    have V1' := KV2 _ _ _ V1 (by omega) (by omega) (by omega)
  · have hv' := hv trivial
    simp only [hc, ↓reduceIte] at hv'
    exact hfin _ _ _ _ none rfl r8 ⟨k22, k23, k24, k25, k26, k27⟩ B2 O1' O2 (.inl rfl) V1' V2 rfl hv'
  · have hv' := hv trivial
    simp only [hc, ↓reduceIte] at hv'
    exact h57 _ _ _ _ rfl r8 ⟨k22, k23, k24, k25, k26, k27⟩ B2 O1' O2 V1' V2 hv'

set_option rv_sym.heap true in
/-- **From label 97** (pc 194): `LayoutLimbT.p97` with `constant(0)`'s value moved to `sret`. -/
theorem p97F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need : Nat} (hnK : 272 + Constant.need ≤ need) (hconst : ConstantAlT.specT env p L.constant.idx)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostFS env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M, R .x2 = top + 18446744073709551344#64 → R .x8 = regs .x10 → Hi regs R → SumFlatT.Base env m top ret regs M →
      limbV regs = Model.constantRust 0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 194, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r8 hH hB hv
  have hlim : env.stackLimit.toNat + 272 ≤ top.toNat := by simp only [Constant.need, Term.need] at hnK; omega
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨k22, k23, k24, k25, k26, k27⟩ := hH
  replace hB : True → SumFlatT.Base env m top ret regs M := fun _ => hB
  replace hv : True → limbV regs = Model.constantRust 0 := fun _ => hv
  rv_introT r2
  rv_symT hp with [hL, hnK] using [hconst (Model.ofLimbsW (0#64, 0#64))]
  · exact (hB trivial).2.2.1
  · exact (hB trivial).1.2.1
  · exact (hB trivial).2.1.1
  all_goals
    have hE := hW.heapEnd_le
    have hge := hWM.next_ge
    have q272 := top_sub (top := top) (c := 18446744073709551344#64) (k := 272) rfl (by omega)
    obtain ⟨B1, -, -⟩ := slot_step hW hlim (hB trivial) (d := top + 18446744073709551344#64) (by omega)
      (by omega) (by omega) hret1_14 rfl hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19
    have FT := TermAlT.formT_of hret1_16 ⟨hret1_17, hret1_18⟩ hge (Nat.le_refl _) hret1_14.2.1 hE
      (.inr ⟨by omega, by omega⟩) (by omega)
    have n1 := (hB trivial).1.1
    have fr : FreshR (vecCap m1 (top + 18446744073709551344#64)) (vecPtr m1 (top + 18446744073709551344#64))
        (env.next m).toNat (env.next m1).toNat := by
      rcases MemoryIfT.blk_of hret1_16 with h | ⟨h1, h2⟩
      · exact .inl h
      · exact .inr ⟨by omega, h2⟩
    have S1 : SelfV env (env.next M) (top + 18446744073709551344#64) m1 (Model.constantRust 0).terms := by
      rw [← ofLimbsW_zero]
      exact ColF.selfV_of_nil hret1_16 (by simp [Model.constantRust])
    have hsr := hpre
    obtain ⟨⟨ha1, ha2⟩, hal⟩ := hsr
    rw [h2] at ha1
    have hx := (hB trivial).1.2.1
    have hxm1 := hret1_14.2.1
    have a8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have a16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have gM : ∀ x : Word, x.toNat < (regs .x10).toNat →
        (SumFlatT.fst m1 (regs .x10) (m1.getMem (top + 18446744073709551344#64))
          (m1.getMem (top + 18446744073709551344#64 + 8#64))
          (m1.getMem (top + 18446744073709551344#64 + 16#64))).getMem x = m1.getMem x := fun x hx' => by
      rw [SumFlatT.fst_eq, get_ne (by omega), get_ne (by omega), get_ne (by omega)]
    have V : SelfV env (env.next m) (regs .x10)
        (SumFlatT.fst m1 (regs .x10) (m1.getMem (top + 18446744073709551344#64))
          (m1.getMem (top + 18446744073709551344#64 + 8#64)) (m1.getMem (top + 18446744073709551344#64 + 16#64)))
        (limbV regs).terms := by
      rw [hv trivial]
      refine selfV_lo (FormAddF.selfV_move S1 (FormRegF.words3 ?_ ?_ ?_) (fun b hb => gM b (by omega))
        (by rw [show env.next _ = env.next m1 from gM _ (by omega)]) (by omega)) n1
      · rw [SumFlatT.fst_eq, get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
      · rw [SumFlatT.fst_eq, get_ne (by omega), MachineState.getMem_setMem_eq]
      · rw [SumFlatT.fst_eq, MachineState.getMem_setMem_eq]
    obtain ⟨P, St, Fr⟩ := st_ok hW hlim hpre h2 B1 (FormR.of_formT FT) fr
    have e8 : top + 18446744073709551344#64 + 8#64 = top + 18446744073709551352#64 := by rw [BitVec.add_assoc]; rfl
    have e16 : top + 18446744073709551344#64 + 16#64 = top + 18446744073709551360#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [SumFlatT.fst_eq, vecCap_eq, vecPtr_eq, vecLen_eq, e8, e16] at P St Fr
    rw [SumFlatT.fst_eq, e8, e16] at V
    obtain ⟨-, ⟨t1, t2, t3, t4, t5, t6, t7⟩, -, hc0⟩ := hB trivial
    rw [r8]
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, Fr, St, ?_⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]; exact t2
    · rw [Tactic.rf_get_x9]; exact t3
    · rw [Tactic.rf_get_x18]; exact t4
    · rw [Tactic.rf_get_x19]; exact t5
    · rw [Tactic.rf_get_x20]; exact t6
    · rw [Tactic.rf_get_x21]; exact t7
    · rw [Tactic.rf_get_x22]; exact k22
    · rw [Tactic.rf_get_x23]; exact k23
    · rw [Tactic.rf_get_x24]; exact k24
    · rw [Tactic.rf_get_x25]; exact k25
    · rw [Tactic.rf_get_x26]; exact k26
    · rw [Tactic.rf_get_x27]; exact k27
    · unfold PostFS PostF; exact ⟨P _, V⟩
  · simp only [MachineState.code_setMem]; rw [hret1_19, hc0]

set_option rv_sym.heap true in
/-- **From label 23** (pc 46): `LayoutLimbT.p23` with `col`'s value at `sret`. -/
theorem p23F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnK : 272 + Constant.need ≤ need) (hnC : 272 + needC ≤ need)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hcol : ColAF env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostFS env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M, R .x2 = top + 18446744073709551344#64 → R .x8 = regs .x10 → Hi regs R → SumFlatT.Base env m top ret regs M →
      limbV regs = Model.colRust (R .x12).toNat 0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 46, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r8 hH hB hv
  have hlim : env.stackLimit.toNat + 272 ≤ top.toNat := by simp only [Constant.need, Term.need] at hnK; omega
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  have hlay := env.layout
  have htl := hW.top_le
  have hsr := hpre
  obtain ⟨⟨ha1, ha2⟩, hal⟩ := hsr
  rw [h2] at ha1
  obtain ⟨k22, k23, k24, k25, k26, k27⟩ := hH
  replace hB : True → SumFlatT.Base env m top ret regs M := fun _ => hB
  replace hv : True → limbV regs = Model.colRust (R .x12).toNat 0 := fun _ => hv
  rv_introT r2
  rv_symT hp with [hL, hnK, hnC] using [hconst (Model.ofLimbsW (0#64, 0#64)), hcol]
  · exact (hB trivial).2.2.1
  · exact (hB trivial).1.2.1
  · exact (hB trivial).2.1.1
  all_goals
    have q272 := top_sub (top := top) (c := 18446744073709551344#64) (k := 272) rfl (by omega)
    obtain ⟨B1, -, -⟩ := slot_step hW hlim (hB trivial) (d := top + 18446744073709551344#64) (by omega)
      (by omega) (by omega) hret1_14 rfl hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19
    have n0 := (hB trivial).1.1
    have n1 := hret1_14.1
    have V : SelfV env (env.next m) (regs .x10) m2 (limbV regs).terms := by
      rw [hv trivial]
      have h1 : SelfV env (env.next m1) (R .x8) m2 (Model.colRust (R .x12).toNat 0).terms := ⟨hret2_19, hret2_20⟩
      rw [r8] at h1
      exact selfV_lo h1 (by omega)
    rw [r8] at hret2_16 hret2_17 hret2_18
    obtain ⟨P, Fr⟩ := col_ok hW hpre h2 B1 hlim hret2_14 (by rw [← r8]; rfl) hret2_16 ⟨hret2_17, hret2_18⟩
    obtain ⟨-, ⟨t1, t2, t3, t4, t5, t6, t7⟩, -, hc0⟩ := hB trivial
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, Fr, hret2_15, ?_⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]; exact t2
    · rw [Tactic.rf_get_x9]; exact t3
    · rw [Tactic.rf_get_x18]; exact t4
    · rw [Tactic.rf_get_x19]; exact t5
    · rw [Tactic.rf_get_x20]; exact t6
    · rw [Tactic.rf_get_x21]; exact t7
    · rw [Tactic.rf_get_x22]; exact k22
    · rw [Tactic.rf_get_x23]; exact k23
    · rw [Tactic.rf_get_x24]; exact k24
    · rw [Tactic.rf_get_x25]; exact k25
    · rw [Tactic.rf_get_x26]; exact k26
    · rw [Tactic.rf_get_x27]; exact k27
    · unfold PostFS PostF; exact ⟨P _, V⟩
  · rw [hret2_21, hret1_19, hc0]

set_option rv_sym.heap true in
/-- The run, its pre- and postcondition sealed. -/
theorem totalS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needP needS : Nat} (hnK : 272 + Constant.need ≤ need) (hnC : 272 + needC ≤ need)
    (hnP : 272 + needP ≤ need) (hnS : 272 + needS ≤ need)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hcol : ColAF env p L.col.idx needC)
    (hprod : ProdAF env p L.prod.idx needP)
    (hsum : SumFlatF.SpecF env p L.sumFlattenIntoIterOptionFormN3.idx needS) :
    HoldsT env p i need (PreFS env) (PostFS env) OutT AbortStop := by
  rv_autoT hp stop [46, 78, 114, 194] with [hL, hnK, hnC, hnP, hnS]
  all_goals
    have hPF : PreF env regs m := by unfold PreFS at hpre_6; exact hpre_6
    have hP : PreT env regs m := hPF.1
    obtain ⟨-, t1, t2, t3⟩ := hPF
    have hB0 := SumFlatT.pro_ok (ret := ret) (regs := regs) hpre_8 hpre_7 (by omega) hpre_5 hpre_4
    first
      | refine p23F hp hL hnK hnC hconst hcol hk hstop hpre_3 hpre_8 hpre_7 hP hpre_2 _ _ ?_ ?_ ?_ hB0 ?_
      | refine p39F hp hL hnC hnP hnS hcol hprod hsum hk hstop hpre_3 hpre_8 hpre_7 hP hpre_2 _ _ ?_ ?_ ?_ hB0 ?_
      | refine p57F hp hL hnP hnS hprod hsum hk hstop hpre_3 hpre_8 hpre_7 hP hpre_2 _ _ none none ?_ ?_ ?_ hB0 ?_ ?_
          ?_ ?_ ?_
      | refine p97F hp hL hnK hconst hk hstop hpre_3 hpre_8 hpre_7 hP hpre_2 _ _ ?_ ?_ ?_ hB0 ?_
  all_goals first
    | rw [Tactic.rf_get_x2]
    | rw [Tactic.rf_get_x8]
    | exact ⟨Tactic.rf_get_x22 .., Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 ..,
        Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
    | exact .inl (by rw [Tactic.rf_get_x19])
    | exact .inl (by rw [Tactic.rf_get_x18])
    | (show _ = _; rw [Tactic.rf_get_x19])
    | (show _ = _; rw [Tactic.rf_get_x18])
    | (try simp only [Tactic.rf_get_x9, Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x14]
       first
        | exact limbV_col t1 t2 t3 (by simp [hc_1]) (by simp [hc_2]) hc_3 hc
        | exact limbV_39 t1 t2 t3 (by simp [hc_1]) (by simp [hc_2]) hc_3 hc
        | exact limbV_57 t1 t2 t3 (by simp [hc_2]) hc_3 hc
        | exact limbV_const t1 t2 t3 hc_3 hc)

/-- **`layout_limb` computes `Model.layoutLimbRust`**, with 272 bytes of stack beyond its callees'. -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needP needS : Nat} (hnK : 272 + Constant.need ≤ need) (hnC : 272 + needC ≤ need)
    (hnP : 272 + needP ≤ need) (hnS : 272 + needS ≤ need)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hcolA : ColAlT.colSpecT env p L.col.idx needC)
    (hcolF : ColF.colSpecF env p L.col.idx needC) (hprodA : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hprodF : ProdF.prodSpecF env p L.prod.idx needP)
    (hsum : SumFlatF.SpecF env p L.sumFlattenIntoIterOptionFormN3.idx needS) : SpecF env p i need :=
  Isa.TContract.mono (totalS env p i L hp hL hnK hnC hnP hnS hconst (colAF_of hcolA hcolF) (prodAF_of hprodA hprodF)
      hsum)
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, by unfold PreFS; exact hP, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hP⟩, hc⟩ => ⟨⟨ha, hf, hs, by unfold PostFS at hP; exact hP⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Layout.LayoutLimbF

/-- info: 'Rv64mc.Proof.Layout.LayoutLimbF.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.LayoutLimbF.totalF
