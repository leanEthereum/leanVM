/-
  Rv64mc.Proof.Layout.LayoutLimbB

  `layout_limb` (209) never aborts where the heap at entry holds `limbBudget`: `202` bytes for its `col`, `prod` and
  `constant` calls (`62 + 70 + 70` on the longest path), and `listBudget` of the `Form`s the sum path adds
  (`limbL`, the Model's list). Its functional contract (`LayoutLimbF.SpecF`) with no stopping set, under `PreB`. The
  paths are `LayoutLimbF`'s, each with `NEXT` bounded by what the calls before it charge (`0` at the entry, `132`
  before label 57, `202` before the sum), and the Model's list carried beside its value (`hl`, `list_39`,
  `list_57`). `col`, `prod` and `constant` are taken through their no-abort contracts with their heap use and their
  functional ones (`ColBF`, `ProdSBF`, `ConstBF`, built at a lower heap end by `colBF_lower`, `prodSBF_lower`,
  `constBF_lower`), the sum through `SumFlatB`.

  ## Main definitions

  * `ColBF`, `ProdSBF`, `ConstBF`, `limbL`, `limbBudget`, `PreB`, `PreBS`, `SpecB`

  ## Main results

  * `colBF_lower`, `prodSBF_lower`, `constBF_lower`, `list_39`, `list_57`, `finB`, `p57B`, `p39B`, `p97B`, `p23B`,
    `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.LayoutLimbF
import Rv64mc.Proof.Layout.SumFlatB
import Rv64mc.Proof.Layout.ColB
import Rv64mc.Proof.Layout.ProdB
import Rv64mc.Proof.Layout.ConstantB
import Rv64mc.Proof.Runtime.RaiseB

namespace Rv64mc.Proof.Layout.LayoutLimbB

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
open Rv64mc.Proof.Layout.LayoutLimbF (ColAF ProdAF optW limbV PreF PostF PostFS OptVal selfV_lo ofLimbsW_zero slot_v
  valF_ob flatV_ob SPostF ult_xor limbV_col limbV_const limbV_57 limbV_39)
open Rv64mc.Proof.Layout.SumFlatB (listBudget flatBudget)
open Rv64mc.Gen.Verifier.Layout.LayoutLimb (Link tmpl)
open LeanVM.Protocol.Verifier (Form)

variable {env : Env}

/-! ## The callees -/

/-- `col` with no abort, its aligned contract's and its `self` value's postconditions, and its heap use. -/
def ColBF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (ColB.ColPreB env)
    (fun regs m r' m' => ((Constant.Post env (Model.colRust (regs .x11).toNat (regs .x12).toNat) regs m r' m' ∧
      FormAl m' (regs .x10)) ∧
      SelfV env (env.next m) (regs .x10) m' (Model.colRust (regs .x11).toNat (regs .x12).toNat).terms) ∧
      (env.next m').toNat ≤ (env.next m).toNat + 62) Term.Out

/-- `prod` with no abort, its aligned contract's and its `self` value's postconditions, and its heap use. -/
def ProdSBF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (ProdB.ProdPreB env)
    (fun regs m r' m' =>
      ((Constant.Post env (Model.prodRust (regs .x11).toNat (regs .x12).toNat (regs .x13).toNat) regs m r' m' ∧
        FormAl m' (regs .x10)) ∧
      SelfV env (env.next m) (regs .x10) m'
        (Model.prodRust (regs .x11).toNat (regs .x12).toNat (regs .x13).toNat).terms) ∧
      (env.next m').toNat ≤ (env.next m).toNat + 70) Term.Out

/-- `constant` with no abort, its aligned contract's postcondition, and its heap use. -/
def ConstBF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) : Prop :=
  ∀ value, HoldsT env p i Constant.need (ConstantB.PreB env value)
    (fun regs m r' m' => (Constant.Post env (Model.constantRust value) regs m r' m' ∧ FormAl m' (regs .x10)) ∧
      (env.next m').toNat ≤ (env.next m).toNat + 47) Term.Out

/-- **`ColBF` at a lower heap end**, from the no-abort contract with its heap use there and the functional total
    ones at `e₀` (`HoldsT.of_holds_lower`); `SelfV` reads only `NEXT`. -/
theorem colBF_lower {e₀ : Env} {h : Word} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (he : e₀.heapEnd.toNat ≤ 0x78000000)
    (hw : HoldsT (e₀.lowerHeap h) p i need (ColB.ColPreB (e₀.lowerHeap h))
      (fun regs m r' m' => Constant.Post (e₀.lowerHeap h) (Model.colRust (regs .x11).toNat (regs .x12).toNat)
        regs m r' m' ∧ ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + ColB.colBudget regs m)
      Term.Out)
    (hf : ColAF e₀ p i need) : ColBF (e₀.lowerHeap h) p i need :=
  (HoldsT.of_holds_lower hw hf.holds_abort
    fun _ _ ⟨⟨hc, ⟨hwin, hal⟩⟩, _⟩ hW => ⟨⟨hc, ⟨hwin.raise, hal⟩⟩, hW.raise he⟩).mono
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf', hs, ⟨hc, hb⟩, ⟨⟨_, hal⟩, hS⟩⟩, hco⟩ => ⟨⟨ha, hf', hs, ⟨⟨hc, hal⟩, hS⟩, hb⟩, hco⟩)
    fun _ _ _ _ _ _ _ h => h

/-- **`ProdSBF` at a lower heap end**, as `colBF_lower`. -/
theorem prodSBF_lower {e₀ : Env} {h : Word} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (he : e₀.heapEnd.toNat ≤ 0x78000000)
    (hw : HoldsT (e₀.lowerHeap h) p i need (ProdB.ProdPreB (e₀.lowerHeap h))
      (fun regs m r' m' => Constant.Post (e₀.lowerHeap h)
        (Model.prodRust (regs .x11).toNat (regs .x12).toNat (regs .x13).toNat) regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + ProdB.prodBudget regs m) Term.Out)
    (hf : ProdAF e₀ p i need) : ProdSBF (e₀.lowerHeap h) p i need :=
  (HoldsT.of_holds_lower hw hf.holds_abort
    fun _ _ ⟨⟨hc, ⟨hwin, hal⟩⟩, _⟩ hW => ⟨⟨hc, ⟨hwin.raise, hal⟩⟩, hW.raise he⟩).mono
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf', hs, ⟨hc, hb⟩, ⟨⟨_, hal⟩, hS⟩⟩, hco⟩ => ⟨⟨ha, hf', hs, ⟨⟨hc, hal⟩, hS⟩, hb⟩, hco⟩)
    fun _ _ _ _ _ _ _ h => h

/-- **`ConstBF` at a lower heap end**, as `colBF_lower`. -/
theorem constBF_lower {e₀ : Env} {h : Word} {p : Lprog (Op Reg) Reg} {i : Nat}
    (he : e₀.heapEnd.toNat ≤ 0x78000000)
    (hw : ∀ value, HoldsT (e₀.lowerHeap h) p i Constant.need (ConstantB.PreB (e₀.lowerHeap h) value)
      (fun regs m r' m' => Constant.Post (e₀.lowerHeap h) (Model.constantRust value) regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + TermB.termBudget regs m) Term.Out)
    (hf : ConstantAlT.specT e₀ p i) : ConstBF (e₀.lowerHeap h) p i := fun value =>
  (HoldsT.of_holds_lower (hw value) (hf value).holds_abort
    fun _ _ ⟨⟨hc, ⟨hwin, hal⟩⟩, _⟩ hW => ⟨⟨hc, ⟨hwin.raise, hal⟩⟩, hW.raise he⟩).mono
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf', hs, ⟨hc, hb⟩, ⟨_, hal⟩⟩, hco⟩ => ⟨⟨ha, hf', hs, ⟨⟨hc, hal⟩, hb⟩⟩, hco⟩)
    fun _ _ _ _ _ _ _ h => h

/-! ## The budget -/

/-- **The `Form`s the sum path adds**, the Model's list of `layout_limb` at the entry's registers. -/
def limbL (regs : Reg → Word) : List Form :=
  [((optW (regs .x11) (regs .x12)).or (optW (regs .x16) (regs .x17))).map (Model.colRust · 0),
    ((optW (regs .x11) (regs .x12)).or (optW (regs .x16) (regs .x17))).map (Model.prodRust (regs .x15).toNat · 0),
    ((optW (regs .x13) (regs .x14)).or (optW (regs .x16) (regs .x17))).map (Model.prodRust (regs .x15).toNat · 0)
  ].filterMap id

/-- **`layout_limb`'s heap**: `202` for the calls on the longest path, and the sum's budget of `limbL`. -/
def limbBudget (regs : Reg → Word) (_m : MachineState) : Nat := 202 + listBudget (limbL regs)

/-- **Label 35's list**: `a` absent, `b` present. -/
theorem list_57 {r : Reg → Word} {bv : Word} (t1 : r .x11 = 0#64 ∨ r .x11 = 1#64)
    (t2 : r .x13 = 0#64 ∨ r .x13 = 1#64) (t3 : r .x16 = 0#64 ∨ r .x16 = 1#64)
    (hbv : bv = if r .x13 &&& 1#64 = 0#64 then r .x17 else r .x14)
    (h1 : r .x16 ||| r .x11 = 0#64) (h2 : ¬ r .x16 ||| r .x13 = 0#64) :
    limbL r = [none, none, some (Model.prodRust (r .x15).toNat bv.toNat 0)].filterMap id := by
  unfold limbL
  rcases t1 with e1 | e1 <;> rcases t2 with e2 | e2 <;> rcases t3 with e3 | e3
  all_goals simp only [e1, e2, e3] at hbv h1 h2 ⊢
  all_goals subst hbv
  all_goals simp_all [optW]

/-- **Label 39's list**: `a` present. -/
theorem list_39 {r : Reg → Word} {av bv : Word} (t1 : r .x11 = 0#64 ∨ r .x11 = 1#64)
    (t2 : r .x13 = 0#64 ∨ r .x13 = 1#64) (t3 : r .x16 = 0#64 ∨ r .x16 = 1#64)
    (hav : av = if r .x11 &&& 1#64 = 0#64 then r .x17 else r .x12)
    (hbv : bv = if r .x13 &&& 1#64 = 0#64 then r .x17 else r .x14)
    (h1 : ¬ r .x16 ||| r .x11 = 0#64) :
    limbL r = [some (Model.colRust av.toNat 0), some (Model.prodRust (r .x15).toNat av.toNat 0),
      if (r .x16 ||| r .x13) &&& 1#64 = 0#64 then none
      else some (Model.prodRust (r .x15).toNat bv.toNat 0)].filterMap id := by
  unfold limbL
  rcases t1 with e1 | e1 <;> rcases t2 with e2 | e2 <;> rcases t3 with e3 | e3
  all_goals simp only [e1, e2, e3] at hav hbv h1 ⊢
  all_goals subst hav hbv
  all_goals simp_all [optW]

/-- **The precondition with no abort**: `PreF`, and the heap at entry holding `limbBudget`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := PreF env regs m ∧ Fits env limbBudget regs m

@[irreducible] def PreBS (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := PreB env regs m

/-- **`layout_limb` with no abort**, computing `Model.layoutLimbRust`. -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostF env) OutT

/-! ## The sum path's end -/

set_option rv_sym.heap true in
/-- **From the option's stores with no abort** (instruction 66): `LayoutLimbF.finF` with `NEXT` at most `202` past
    the entry's and the products the Model's list. -/
theorem finB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS : Nat} (hnS : 272 + needS ≤ need)
    (hsum : SumFlatB.SpecB env p L.sumFlattenIntoIterOptionFormN3.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostFS env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top)
    (hfit : (env.next m).toNat + limbBudget regs m ≤ env.heapEnd.toNat) :
    ∀ R M o0 o1 o2, R .x2 = top + 18446744073709551344#64 → R .x8 = regs .x10 → Hi regs R →
      SumFlatT.Base env m top ret regs M →
      Opt env M (R .x19) (top + 18446744073709551536#64) → Opt env M (R .x18) (top + 18446744073709551512#64) →
      Opt env M (R .x10) (top + 18446744073709551488#64) →
      OptVal env m M (R .x19) (top + 18446744073709551536#64) o0 →
      OptVal env m M (R .x18) (top + 18446744073709551512#64) o1 →
      OptVal env m M (R .x10) (top + 18446744073709551488#64) o2 →
      limbV regs = Model.formSumRust ([o0, o1, o2].filterMap id) →
      limbL regs = [o0, o1, o2].filterMap id → (env.next M).toNat ≤ (env.next m).toNat + 202 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩ := by
  intro R M o0 o1 o2 r2 r8 hH hB p0 p1 p2 v0 v1 v2 hv hl hNB
  have hsum' : HoldsT env p L.sumFlattenIntoIterOptionFormN3.idx needS
      (fun rs n => (SumFlatT.PreT env rs n ∧ SumFlatF.ValF env [o0, o1, o2] (env.next m) (env.next M) rs n) ∧
        Fits env (flatBudget [o0, o1, o2]) rs n)
      (SPostF env [o0, o1, o2]) SumArr3T.OutT := by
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
  · unfold Fits flatBudget
    have nO := ob_next (c0 := R .x19) (c1 := R .x18) (c2 := R .x10) hWM (by omega)
    show (env.next (ob M top (R .x19) (R .x18) (R .x10))).toNat + listBudget (SumFlatF.flatV [o0, o1, o2]
      (ob M top (R .x19) (R .x18) (R .x10)) (top + 18446744073709551344#64)) ≤ _
    rw [nO, flatV_ob, ← hl]
    unfold limbBudget at hfit
    omega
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


/-! ## The paths -/

set_option rv_sym.heap true in
/-- **From label 57 with no abort** (pc 114): `LayoutLimbF.p57F` with `NEXT` at most `132` past the entry's. -/
theorem p57B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needP needS : Nat} (hnP : 272 + needP ≤ need) (hnS : 272 + needS ≤ need)
    (hprod : ProdSBF env p L.prod.idx needP)
    (hsum : SumFlatB.SpecB env p L.sumFlattenIntoIterOptionFormN3.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostFS env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top)
    (hfit : (env.next m).toNat + limbBudget regs m ≤ env.heapEnd.toNat) :
    ∀ R M o0 o1, R .x2 = top + 18446744073709551344#64 → R .x8 = regs .x10 → Hi regs R →
      SumFlatT.Base env m top ret regs M →
      Opt env M (R .x19) (top + 18446744073709551536#64) → Opt env M (R .x18) (top + 18446744073709551512#64) →
      OptVal env m M (R .x19) (top + 18446744073709551536#64) o0 →
      OptVal env m M (R .x18) (top + 18446744073709551512#64) o1 →
      limbV regs = Model.formSumRust ([o0, o1, some (Model.prodRust (R .x9).toNat (R .x14).toNat 0)].filterMap id) →
      limbL regs = [o0, o1, some (Model.prodRust (R .x9).toNat (R .x14).toNat 0)].filterMap id →
      (env.next M).toNat ≤ (env.next m).toNat + 132 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩ := by
  intro R M o0 o1 r2 r8 hH hB p0 p1 v0 v1 hv hl hNB
  have hfin := finB hp hL hnS hsum hk hneed hW h16 hpre h2 hfit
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
  replace hl : True → limbL regs = [o0, o1, some (Model.prodRust (R .x9).toNat (R .x14).toNat 0)].filterMap id :=
    fun _ => hl
  replace hNB : True → (env.next M).toNat ≤ (env.next m).toNat + 132 := fun _ => hNB
  rv_introT r2
  rv_symT hp stop [132] with [hL, hnP] using [hprod]
  · exact (hB trivial).2.2.1
  · exact (hB trivial).1.2.1
  · unfold ProdB.prodBudget
    have := hNB trivial
    unfold limbBudget at hfit
    omega
  · have q128 := top_sub (top := top) (c := 18446744073709551488#64) (k := 128) rfl (by omega)
    have q104 := top_sub (top := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
    have q80 := top_sub (top := top) (c := 18446744073709551536#64) (k := 80) rfl (by omega)
    obtain ⟨B2, O2, K⟩ := slot_step hW hlim (hB trivial) (d := top + 18446744073709551488#64) (by omega)
      (by omega) (by omega) hret1_14 rfl hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_22
    obtain ⟨V2, KV⟩ := slot_v hW hlim (hB trivial) (d := top + 18446744073709551488#64)
      (f := Model.prodRust (R .x9).toNat (R .x14).toNat 0) (by omega) (by omega) hret1_14 rfl ⟨hret1_19, hret1_20⟩
    obtain ⟨k22, k23, k24, k25, k26, k27⟩ := hH
    exact hfin _ _ o0 o1 _ rfl r8 ⟨k22, k23, k24, k25, k26, k27⟩ B2
      (K _ _ (p0 trivial) (by omega) (by omega) (by omega)) (K _ _ (p1 trivial) (by omega) (by omega) (by omega)) O2
      (KV _ _ _ (v0 trivial) (by omega) (by omega) (by omega)) (KV _ _ _ (v1 trivial) (by omega) (by omega) (by omega))
      V2 (hv trivial) (hl trivial) (by have := hNB trivial; omega)


set_option rv_sym.heap true in
/-- **From label 39 with no abort** (pc 78): `LayoutLimbF.p39F` with `NEXT` the entry's. -/
theorem p39B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needP needS : Nat} (hnC : 272 + needC ≤ need) (hnP : 272 + needP ≤ need) (hnS : 272 + needS ≤ need)
    (hcol : ColBF env p L.col.idx needC) (hprod : ProdSBF env p L.prod.idx needP)
    (hsum : SumFlatB.SpecB env p L.sumFlattenIntoIterOptionFormN3.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostFS env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top)
    (hfit : (env.next m).toNat + limbBudget regs m ≤ env.heapEnd.toNat) :
    ∀ R M, R .x2 = top + 18446744073709551344#64 → R .x8 = regs .x10 → Hi regs R → SumFlatT.Base env m top ret regs M →
      limbV regs = Model.formSumRust ([some (Model.colRust (R .x12).toNat 0),
        some (Model.prodRust (R .x9).toNat (R .x12).toNat 0),
        if R .x10 &&& 1#64 = 0#64 then none else some (Model.prodRust (R .x9).toNat (R .x14).toNat 0)].filterMap id) →
      limbL regs = [some (Model.colRust (R .x12).toNat 0), some (Model.prodRust (R .x9).toNat (R .x12).toNat 0),
        if R .x10 &&& 1#64 = 0#64 then none else some (Model.prodRust (R .x9).toNat (R .x14).toNat 0)].filterMap id →
      (env.next M).toNat ≤ (env.next m).toNat + 0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r8 hH hB hv hl hNB
  have hfin := finB hp hL hnS hsum hk hneed hW h16 hpre h2 hfit
  have h57 := p57B hp hL hnP hnS hprod hsum hk hneed hW h16 hpre h2 hfit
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
  replace hl : True → limbL regs = [some (Model.colRust (R .x12).toNat 0),
      some (Model.prodRust (R .x9).toNat (R .x12).toNat 0),
      if R .x10 &&& 1#64 = 0#64 then none else some (Model.prodRust (R .x9).toNat (R .x14).toNat 0)].filterMap id :=
    fun _ => hl
  replace hNB : True → (env.next M).toNat ≤ (env.next m).toNat + 0 := fun _ => hNB
  rv_introT r2
  rv_symT hp stop [114, 132] with [hL, hnC, hnP] using [hcol, hprod]
  · exact (hB trivial).2.2.1
  · exact (hB trivial).1.2.1
  · unfold ColB.colBudget
    have := hNB trivial
    unfold limbBudget at hfit
    omega
  · unfold ProdB.prodBudget
    have := hNB trivial
    unfold limbBudget at hfit
    omega
  all_goals
    obtain ⟨B1, O1, -⟩ := slot_step hW hlim (hB trivial) (d := top + 18446744073709551536#64) (by omega)
      (by omega) (by omega) hret1_14 rfl hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_22
    obtain ⟨V1, -⟩ := slot_v hW hlim (hB trivial) (d := top + 18446744073709551536#64)
      (f := Model.colRust (R .x12).toNat 0) (by omega) (by omega) hret1_14 rfl ⟨hret1_19, hret1_20⟩
    obtain ⟨B2, O2, K2⟩ := slot_step hW hlim B1 (d := top + 18446744073709551512#64) (by omega)
      (by omega) (by omega) hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_22
    obtain ⟨V2, KV2⟩ := slot_v hW hlim B1 (d := top + 18446744073709551512#64)
      (f := Model.prodRust (R .x9).toNat (R .x12).toNat 0) (by omega) (by omega) hret2_14 rfl ⟨hret2_19, hret2_20⟩
    have O1' := K2 _ _ O1 (by omega) (by omega) (by omega)
    have V1' := KV2 _ _ _ V1 (by omega) (by omega) (by omega)
  · have hv' := hv trivial
    simp only [hc, ↓reduceIte] at hv'
    have hl' := hl trivial
    simp only [hc, ↓reduceIte] at hl'
    exact hfin _ _ _ _ none rfl r8 ⟨k22, k23, k24, k25, k26, k27⟩ B2 O1' O2 (.inl rfl) V1' V2 rfl hv' hl'
      (by have := hNB trivial; omega)
  · have hv' := hv trivial
    simp only [hc, ↓reduceIte] at hv'
    have hl' := hl trivial
    simp only [hc, ↓reduceIte] at hl'
    exact h57 _ _ _ _ rfl r8 ⟨k22, k23, k24, k25, k26, k27⟩ B2 O1' O2 V1' V2 hv' hl' (by have := hNB trivial; omega)


set_option rv_sym.heap true in
/-- **From label 97 with no abort** (pc 194): `LayoutLimbF.p97F` with `NEXT` the entry's. -/
theorem p97B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need : Nat} (hnK : 272 + Constant.need ≤ need) (hconst : ConstBF env p L.constant.idx)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostFS env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top)
    (hfit : (env.next m).toNat + limbBudget regs m ≤ env.heapEnd.toNat) :
    ∀ R M, R .x2 = top + 18446744073709551344#64 → R .x8 = regs .x10 → Hi regs R → SumFlatT.Base env m top ret regs M →
      limbV regs = Model.constantRust 0 → (env.next M).toNat ≤ (env.next m).toNat + 0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 194, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r8 hH hB hv hNB
  have hlim : env.stackLimit.toNat + 272 ≤ top.toNat := by simp only [Constant.need, Term.need] at hnK; omega
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨k22, k23, k24, k25, k26, k27⟩ := hH
  replace hB : True → SumFlatT.Base env m top ret regs M := fun _ => hB
  replace hv : True → limbV regs = Model.constantRust 0 := fun _ => hv
  replace hNB : True → (env.next M).toNat ≤ (env.next m).toNat + 0 := fun _ => hNB
  rv_introT r2
  rv_symT hp with [hL, hnK] using [hconst (Model.ofLimbsW (0#64, 0#64))]
  · exact (hB trivial).2.2.1
  · exact (hB trivial).1.2.1
  · unfold TermB.termBudget
    have := hNB trivial
    unfold limbBudget at hfit
    omega
  · exact (hB trivial).2.1.1
  all_goals
    have hE := hW.heapEnd_le
    have hge := hWM.next_ge
    have q272 := top_sub (top := top) (c := 18446744073709551344#64) (k := 272) rfl (by omega)
    obtain ⟨B1, -, -⟩ := slot_step hW hlim (hB trivial) (d := top + 18446744073709551344#64) (by omega)
      (by omega) (by omega) hret1_14 rfl hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20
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
  · simp only [MachineState.code_setMem]; rw [hret1_20, hc0]


set_option rv_sym.heap true in
/-- **From label 23 with no abort** (pc 46): `LayoutLimbF.p23F` with `NEXT` the entry's. -/
theorem p23B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnK : 272 + Constant.need ≤ need) (hnC : 272 + needC ≤ need)
    (hconst : ConstBF env p L.constant.idx) (hcol : ColBF env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostFS env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top)
    (hfit : (env.next m).toNat + limbBudget regs m ≤ env.heapEnd.toNat) :
    ∀ R M, R .x2 = top + 18446744073709551344#64 → R .x8 = regs .x10 → Hi regs R → SumFlatT.Base env m top ret regs M →
      limbV regs = Model.colRust (R .x12).toNat 0 → (env.next M).toNat ≤ (env.next m).toNat + 0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 46, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r8 hH hB hv hNB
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
  replace hNB : True → (env.next M).toNat ≤ (env.next m).toNat + 0 := fun _ => hNB
  rv_introT r2
  rv_symT hp with [hL, hnK, hnC] using [hconst (Model.ofLimbsW (0#64, 0#64)), hcol]
  · exact (hB trivial).2.2.1
  · exact (hB trivial).1.2.1
  · unfold TermB.termBudget
    have := hNB trivial
    unfold limbBudget at hfit
    omega
  · unfold ColB.colBudget
    have := hNB trivial
    unfold limbBudget at hfit
    omega
  · exact (hB trivial).2.1.1
  all_goals
    have q272 := top_sub (top := top) (c := 18446744073709551344#64) (k := 272) rfl (by omega)
    obtain ⟨B1, -, -⟩ := slot_step hW hlim (hB trivial) (d := top + 18446744073709551344#64) (by omega)
      (by omega) (by omega) hret1_14 rfl hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20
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
  · rw [hret2_22, hret1_20, hc0]


/-! ## The entry -/

set_option rv_sym.heap true in
/-- The run, its precondition sealed. -/
theorem totalS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needP needS : Nat} (hnK : 272 + Constant.need ≤ need) (hnC : 272 + needC ≤ need)
    (hnP : 272 + needP ≤ need) (hnS : 272 + needS ≤ need)
    (hconst : ConstBF env p L.constant.idx) (hcol : ColBF env p L.col.idx needC)
    (hprod : ProdSBF env p L.prod.idx needP)
    (hsum : SumFlatB.SpecB env p L.sumFlattenIntoIterOptionFormN3.idx needS) :
    HoldsT env p i need (PreBS env) (PostFS env) OutT := by
  rv_autoT hp stop [46, 78, 114, 194] with [hL, hnK, hnC, hnP, hnS]
  all_goals
    have hPB : PreB env regs m := by unfold PreBS at hpre_6; exact hpre_6
    have hfit : (env.next m).toNat + limbBudget regs m ≤ env.heapEnd.toNat := hPB.2
    have hP : PreT env regs m := hPB.1.1
    obtain ⟨⟨-, t1, t2, t3⟩, -⟩ := hPB
    have hB0 := SumFlatT.pro_ok (ret := ret) (regs := regs) hpre_8 hpre_7 (by omega) hpre_5 hpre_4
    have hlay := env.layout
    have htl := hpre_8.top_le
    have hna := hpre_8.nextAddr_ge
    have hpn : env.next (SumFlatT.pro m top ret regs) = env.next m := SumFlatT.pro_get (by omega) (.inr (by omega))
    first
      | refine p23B hp hL hnK hnC hconst hcol hk hpre_3 hpre_8 hpre_7 hP hpre_2 hfit _ _ ?_ ?_ ?_ hB0 ?_ ?_
      | refine p39B hp hL hnC hnP hnS hcol hprod hsum hk hpre_3 hpre_8 hpre_7 hP hpre_2 hfit _ _ ?_ ?_ ?_ hB0 ?_ ?_ ?_
      | refine p57B hp hL hnP hnS hprod hsum hk hpre_3 hpre_8 hpre_7 hP hpre_2 hfit _ _ none none ?_ ?_ ?_ hB0 ?_ ?_
          ?_ ?_ ?_ ?_ ?_
      | refine p97B hp hL hnK hconst hk hpre_3 hpre_8 hpre_7 hP hpre_2 hfit _ _ ?_ ?_ ?_ hB0 ?_ ?_
  all_goals first
    | rw [Tactic.rf_get_x2]
    | rw [Tactic.rf_get_x8]
    | exact ⟨Tactic.rf_get_x22 .., Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 ..,
        Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
    | exact .inl (by rw [Tactic.rf_get_x19])
    | exact .inl (by rw [Tactic.rf_get_x18])
    | (show _ = _; rw [Tactic.rf_get_x19])
    | (show _ = _; rw [Tactic.rf_get_x18])
    | (have hpn' := hpn; unfold SumFlatT.pro at hpn'; rw [hpn']; omega)
    | (try simp only [Tactic.rf_get_x9, Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x14]
       first
        | exact limbV_col t1 t2 t3 (by simp [hc_1]) (by simp [hc_2]) hc_3 hc
        | exact limbV_39 t1 t2 t3 (by simp [hc_1]) (by simp [hc_2]) hc_3 hc
        | exact limbV_57 t1 t2 t3 (by simp [hc_2]) hc_3 hc
        | exact limbV_const t1 t2 t3 hc_3 hc
        | exact list_39 t1 t2 t3 (by simp [hc_1]) (by simp [hc_2]) hc_3
        | exact list_57 t1 t2 t3 (by simp [hc_2]) hc_3 hc)

/-- **`layout_limb` with no abort**, with 272 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needP needS : Nat} (hnK : 272 + Constant.need ≤ need) (hnC : 272 + needC ≤ need)
    (hnP : 272 + needP ≤ need) (hnS : 272 + needS ≤ need)
    (hconst : ConstBF env p L.constant.idx) (hcol : ColBF env p L.col.idx needC)
    (hprod : ProdSBF env p L.prod.idx needP)
    (hsum : SumFlatB.SpecB env p L.sumFlattenIntoIterOptionFormN3.idx needS) : SpecB env p i need :=
  Isa.TContract.mono (totalS env p i L hp hL hnK hnC hnP hnS hconst hcol hprod hsum)
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, by unfold PreBS; exact hP, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hP⟩, hc⟩ => ⟨⟨ha, hf, hs, by unfold PostFS at hP; exact hP⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- `PreB` at the heap end `hE = NEXT + limbBudget`: `PreF` reads no heap end. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m) (hle : (env.next m).toNat + limbBudget regs m = hE.toNat) :
    PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨-, -, -, -, ⟨hpre, hf⟩, -⟩, -⟩ := h
  have hf' : (env.next m).toNat + limbBudget regs m ≤ env.heapEnd.toNat := hf
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by omega
  refine ⟨hpre, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`layout_limb`'s heap use**: `NEXT` at most `limbBudget` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostF env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + limbBudget regs m)
      OutT :=
  HoldsT.within (Pre := fun e => PreB e) (Post' := fun hE => PostF (env.lowerHeap hE)) (B := limbBudget) h hl
    fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.LayoutLimbB

/-- info: 'Rv64mc.Proof.Layout.LayoutLimbB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.LayoutLimbB.total
