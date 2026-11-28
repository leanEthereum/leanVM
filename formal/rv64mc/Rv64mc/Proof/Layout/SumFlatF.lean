/-
  Rv64mc.Proof.Layout.SumFlatF

  `<Form>::sum` over `Option<[Option<Form>; 3]>::into_iter().flatten()` (function 211) computes `Model.formSumRust`
  of the present `Form`s of the alive range (`present`): `SumFlatT`'s run over `add`'s functional contract with its
  ghosts chosen by the state (`FormAddG`). The option's three elements hold `os` (`FormRegF.OptV`: `None` the
  capacity `-1`, a `Form` in a region `[lo2, hi2)` below `NEXT`) when its tag is `Some` (`ValF`); the copy moves them
  into the frame (`after_cpV`). In the loop the running sum is held in registers (`FormRegF.SelfR`) and is the sum
  of the present elements before the cursor (`LInvF`); each present element is `other` for `add` (`ex_at`), and the
  copied elements are kept across it (`elemsV_add`). The sum is stored into `sret` at the exit (`fin_v`, `finF`).

  ## Main definitions

  * `present`, `ValF`, `flatV`, `PreF`, `PostF`, `SpecF`, `specW`, `ElemsV`, `LInvF`

  ## Main results

  * `present_self`, `present_succ`, `fin_v`, `finF`, `ex_at`, `elemsV_add`, `loopF`, `after_cpV`, `totalF`
-/

import Rv64mc.Proof.Layout.SumFlatT
import Rv64mc.Proof.Layout.FormAddG
import Rv64mc.Proof.Layout.FormRegF

namespace Rv64mc.Proof.Layout.SumFlatF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.MemoryIfT (APre APost Fresh40)
open Rv64mc.Proof.Layout.FormRegT (FormR FreshR zeroR)
open Rv64mc.Proof.Layout.FormRegF (SelfR OptV selfR_zero)
open Rv64mc.Proof.Layout.SumArr3T (PostT OutT)
open Rv64mc.Proof.Layout.SumFlatT (PreT Slots Base Kept fst fst_eq fin_ok offs el OptE Elems Regs ch ch_get ch_self
  pre_add post_add win8 pro pro_get pro_ok cp_word p0 after_cp)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.AddScaledF (Hide hide_iff)
open Rv64mc.Proof.Layout.FormAddG (Extra)
open Rv64mc.Gen.Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3 (Link tmpl)
open LeanVM.Protocol.Verifier (Form)

variable {env : Env}

/-! ## The values -/

/-- **The present `Form`s of the alive range `[s, e)`** of the elements `os`. -/
def present (os : List (Option Form)) (s e : Nat) : List Form := ((os.take e).drop s).filterMap id

/-- **The option's values**: when its tag is `Some` (`1`), its three elements hold `os` (`OptV`) in `[lo2, hi2)`,
    below `NEXT`, every index below `2^64`. -/
def ValF (env : Env) (os : List (Option Form)) (lo2 hi2 : Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  m.getMem (regs .x11) = 1#64 →
    (∀ i, i < 3 → OptV lo2 hi2 m (regs .x11 + BitVec.ofNat 64 (24 * i + 24)) (os.getD i none)) ∧
      hi2.toNat ≤ (env.next m).toNat ∧ ∀ o ∈ os, ∀ f ∈ o, ∀ t ∈ f.terms, ∀ i ∈ t.1, i < 2 ^ 64

/-- **The `Form`s summed**: the present ones of the alive range when the tag is `Some`, none otherwise. -/
def flatV (os : List (Option Form)) (m : MachineState) (a : Word) : List Form :=
  if m.getMem a = 1#64 then present os (m.getMem (a + 8#64)).toNat (m.getMem (a + 16#64)).toNat else []

/-- **The functional precondition**: `SumFlatT.PreT` and the option's values. -/
def PreF (env : Env) (os : List (Option Form)) (lo2 hi2 : Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ ValF env os lo2 hi2 regs m

/-- **The functional postcondition**: `SumArr3T.PostT`, `sret` holding the sum of the `Form`s summed as a `self`
    value whose buffers were allocated by the call. -/
def PostF (env : Env) (os : List (Option Form)) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ SelfV env (env.next m) (regs .x10) m' (Model.formSumRust (flatV os m (regs .x11))).terms

/-- **The functional total contract of the sum over the flattened option.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ os lo2 hi2, HoldsT env p i need (PreF env os lo2 hi2) (PostF env os) OutT AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ os lo2 hi2, HoldsW env p i need (PreF env os lo2 hi2) (PostF env os) OutT

theorem ofF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  fun os lo2 hi2 => (h os lo2 hi2).holds_abort_code

@[irreducible] def PreFS (env : Env) (os : List (Option Form)) (lo2 hi2 : Word) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreF env os lo2 hi2 regs m

@[irreducible] def PostFS (env : Env) (os : List (Option Form)) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostF env os regs m r' m'

theorem present_self {os : List (Option Form)} {s e : Nat} (h : e ≤ s) : present os s e = [] := by
  unfold present
  rw [List.drop_eq_nil_of_le (by simp; omega), List.filterMap_nil]

/-- **One more element** of the alive range. -/
theorem present_succ {os : List (Option Form)} {s j : Nat} (h : s ≤ j) :
    present os s (j + 1) = present os s j ++ (os.getD j none).toList := by
  unfold present
  rw [List.take_add_one]
  rcases Nat.lt_or_ge j os.length with hj | hj
  · rw [List.drop_append_of_le_length (by simp; omega), List.filterMap_append]
    rw [List.getD_eq_getElem _ _ hj, List.getElem?_eq_getElem hj]
    cases os[j] <;> rfl
  · rw [List.getElem?_eq_none hj, List.getD_eq_default _ _ hj]
    simp

theorem mem_of_getD {os : List (Option Form)} {j : Nat} {f : Form} (h : os.getD j none = some f) : some f ∈ os := by
  rcases Nat.lt_or_ge j os.length with hj | hj
  · rw [List.getD_eq_getElem _ _ hj] at h; rw [← h]; exact List.getElem_mem _
  · rw [List.getD_eq_default _ _ hj] at h; exact absurd h (by simp)

theorem sum_snoc {l : List Form} {f : Form} :
    Model.formSumRust (l ++ [f]) = Model.addRust (Model.formSumRust l) ⟨f.terms⟩ := by
  unfold Model.formSumRust; rw [List.foldl_append]; rfl

/-- An absent element adds nothing. -/
theorem skip_v {os : List (Option Form)} {s j : Nat} (h : s ≤ j) (hn : os.getD j none = none) :
    present os s (j + 1) = present os s j := by
  rw [present_succ h, hn]; simp

/-- A present element is added. -/
theorem add_v {os : List (Option Form)} {s j : Nat} {f : Form} (h : s ≤ j) (hs : os.getD j none = some f) :
    Model.formSumRust (present os s (j + 1)) = Model.addRust (Model.formSumRust (present os s j)) ⟨f.terms⟩ := by
  rw [present_succ h, hs]; exact sum_snoc

/-! ## The return -/

/-- **The sum stored at `sret`**. -/
theorem fin_v {m M : MachineState} {top ret c q l lo : Word} {regs : Reg → Word} {acc : List (List Nat × E)}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 224 ≤ top.toNat) (hpre : PreT env regs m)
    (h2 : regs .x2 = top) (hB : Base env m top ret regs M) (hS : SelfR env lo M c q l acc) :
    SelfV env lo (regs .x10) (fst M (regs .x10) c q l) acc := by
  rw [fst_eq]
  obtain ⟨⟨ha1, ha2⟩, -, -⟩ := hpre
  obtain ⟨hF, -, -, -⟩ := hB
  rw [h2] at ha1
  have hlay := env.layout
  have htl := hW.top_le
  have a8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have a16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have hx := hF.2.1
  have gM : ∀ x : Word, x.toNat < (regs .x10).toNat →
      (((M.setMem (regs .x10) c).setMem (regs .x10 + 8#64) q).setMem (regs .x10 + 16#64) l).getMem x =
        M.getMem x := fun x hx' => by rw [get_ne (by omega), get_ne (by omega), get_ne (by omega)]
  have nM := gM env.nextAddr (by omega)
  have hn : env.next (((M.setMem (regs .x10) c).setMem (regs .x10 + 8#64) q).setMem (regs .x10 + 16#64) l) =
      env.next M := nM
  exact hS _ _ (by rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq])
    (by rw [get_ne (by omega), MachineState.getMem_setMem_eq]) (by rw [MachineState.getMem_setMem_eq])
    (fun b hb => gM b (by omega)) (by rw [hn]) (by omega)

set_option rv_sym.heap true in
/-- **From the exit** (instruction 24): `SumFlatT.fin` with the sum's value. -/
theorem finF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (_hL : L.WF p)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {os : List (Option Form)}
    (hk : ∀ r' m', HoldsT.post env (PostFS env os) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 224 ≤ top.toNat)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M c q l, Kept top regs R c q l → Base env m top ret regs M → FormR env M c q l →
      FreshR c q (env.next m).toNat (env.next M).toNat →
      SelfR env (env.next m) M c q l (Model.formSumRust (flatV os m (regs .x11))).terms →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 48, ret, top⟩ :: rest, R, M⟩ := by
  intro R M c q l hR hB hFR hf hS
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  have hs := hpre.1
  rw [h2] at hs
  unfold StackObj at hs
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨o8, o16, o24, o32, o40, o48, o56, -⟩ := offs (top := top) (by omega)
  obtain ⟨hPost, hSt, F⟩ := fin_ok hW hlim hpre h2 hB hFR hf
  have V := fin_v hW hlim hpre h2 hB hS
  have hc : (fst M (regs .x10) c q l).code = m.code := by
    rw [fst_eq]; simp only [MachineState.code_setMem]; exact hB.2.2.2
  rw [fst_eq] at hPost hSt F hc V
  obtain ⟨-, ⟨t1, t2, t3, t4, t5, t6, t7⟩, -⟩ := hB
  rv_introT hR
  rv_symT hp with [_hL]
  all_goals first | exact hc | (unfold PostFS PostF; exact ⟨hPost _, V⟩)

/-! ## The loop -/

/-- **The copied elements hold `os`.** -/
def ElemsV (os : List (Option Form)) (lo2 hi2 : Word) (M : MachineState) (top : Word) : Prop :=
  ∀ i, i < 3 → OptV lo2 hi2 M (el top i) (os.getD i none)

/-- **The loop's invariant**: `SumFlatT.LInv`, the alive range's end `E` the option's, its start at most the cursor
    `J`, the copied elements holding `os`, the sum in registers the sum of the present elements before `J`. -/
def LInvF (env : Env) (m : MachineState) (os : List (Option Form)) (lo2 hi2 top ret : Word) (regs : Reg → Word)
    (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ J E P c q l, Regs top regs R J E P c q l ∧ E.toNat ≤ 3 ∧ k + 1 + J.toNat = E.toNat ∧
    P.toNat = top.toNat - 200 + 24 * J.toNat + 8 ∧ FormR env M c q l ∧
    FreshR c q (env.next m).toNat (env.next M).toNat ∧ Base env m top ret regs M ∧ Elems env m M top ∧
    E = m.getMem (regs .x11 + 16#64) ∧ (m.getMem (regs .x11 + 8#64)).toNat ≤ J.toNat ∧ ElemsV os lo2 hi2 M top ∧
    SelfR env (env.next m) M c q l (Model.formSumRust (present os (m.getMem (regs .x11 + 8#64)).toNat J.toNat)).terms

/-- **`add`'s values** in the loop: `self` the running sum `A` stored at `top - 104`, `other` the present element. -/
theorem ex_at {m M : MachineState} {top ret P c q l lo2 hi2 : Word} {regs : Reg → Word} {j : Nat} {A f : Form}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 224 ≤ top.toNat)
    (hB : Base env m top ret regs M) (hf : FreshR c q (env.next m).toNat (env.next M).toNat)
    (hS : SelfR env (env.next m) M c q l A.terms) (hj : j < 3) (hV : FormIn lo2 hi2 M (el top j) f)
    (he : P + 18446744073709551608#64 = el top j) (hh : hi2.toNat ≤ (env.next m).toNat)
    (hidx : ∀ t ∈ f.terms, ∀ i ∈ t.1, i < 2 ^ 64) :
    ∀ R : Reg → Word, R .x11 = top + 18446744073709551512#64 → R .x12 = M.getMem P →
      R .x13 = M.getMem (P + 8#64) → Extra env A f.terms (env.next m) lo2 hi2 R (ch M top P c q l) := by
  intro R s11 s12 s13
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨o8, o16, o24, o32, o40, o48, o56, o64, o72, o80, o104, o96, o88, o128, o120, o112, o200, -, -, o224⟩ :=
    offs (top := top) (by omega)
  have eE : (el top j).toNat = top.toNat - 200 + 24 * j := by
    unfold el; rw [toNat_add_ofNat (by omega), o200]
  have eP : P = el top j + 8#64 := by
    rw [← he, BitVec.add_assoc, show (18446744073709551608#64 : Word) + 8#64 = 0#64 from rfl, BitVec.add_zero]
  have eP8 : P + 8#64 = el top j + 16#64 := by rw [eP, BitVec.add_assoc]; rfl
  have hn1 := hB.1.1
  have hn2 := hB.1.2.1
  have nC : env.next (ch M top P c q l) = env.next M := ch_get (by omega) (.inl (by have := hW.nextAddr_ge; omega))
  have kC : ∀ x : Word, x.toNat < top.toNat - 104 → (ch M top P c q l).getMem x = M.getMem x :=
    fun x hx => ch_get (by omega) (.inl hx)
  obtain ⟨z0, z8, z16⟩ := ch_self (M := M) (top := top) (P := P) (c := c) (q := q) (l := l) (by omega)
  have hS' : SelfV env (env.next m) (top + 18446744073709551512#64) (ch M top P c q l) A.terms :=
    hS _ _ z0 z8 z16 (fun b hb => kC b (by omega)) (by rw [nC]) (by omega)
  have hfC : FormIn lo2 hi2 (ch M top P c q l) (el top j) f := FormInKeep.formIn_keep hV
    (fun i hi => kC _ (by rw [toNat_add_ofNat (by omega)]; omega)) fun b _ h2 => kC b (by omega)
  obtain ⟨q', cap, hv, -⟩ := hfC
  have q12 : R .x12 = q' := by
    rw [s12, eP, ← kC _ (by rw [toNat_add_ofNat (by omega)]; omega), ← vecPtr_eq]; exact hv.ptr_eq
  have q13 : R .x13 = BitVec.ofNat 64 f.terms.length := by
    rw [s13, eP8, ← kC _ (by rw [toNat_add_ofNat (by omega)]; omega), ← vecLen_eq]; exact hv.len_eq
  have hvc : vecCap (ch M top P c q l) (top + 18446744073709551512#64) = c := by rw [vecCap_eq, z0]
  have hvp : vecPtr (ch M top P c q l) (top + 18446744073709551512#64) = q := by rw [vecPtr_eq, z8]
  refine ⟨by rw [s11]; exact hS', by rw [nC]; omega, ⟨by rw [q12]; exact hv.elems, by rw [nC]; omega, hidx, ?_, ?_⟩,
    ?_⟩
  · rw [s11]; exact .inl (by omega)
  · rw [s11, hvc, hvp]
    unfold FreshR at hf
    rcases hf with h0 | ⟨h1, -⟩
    · exact .inl h0
    · exact .inr (.inl (by omega))
  · rw [q13]; have := hv.len_le; have := hv.cap_lt
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

/-- **The copied elements kept** across `add`. -/
theorem elemsV_add {m M M2 : MachineState} {top ret P c q l lo2 hi2 : Word} {regs R2 : Reg → Word}
    {os : List (Option Form)} (hW : Windows env top m) (hlim : env.stackLimit.toNat + 224 ≤ top.toNat)
    (hB : Base env m top ret regs M) (hf : FreshR c q (env.next m).toNat (env.next M).toNat)
    (hh : hi2.toNat ≤ (env.next m).toNat) (hEV : ElemsV os lo2 hi2 M top)
    (d2 : env.Frame (top + 18446744073709551392#64) (FormAddT.OutT R2 (ch M top P c q l)) (ch M top P c q l) M2)
    (q10 : R2 .x10 = top + 18446744073709551488#64) (q11 : R2 .x11 = top + 18446744073709551512#64) :
    ElemsV os lo2 hi2 M2 top := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨o8, o16, o24, o32, o40, o48, o56, o64, o72, o80, o104, o96, o88, o128, o120, o112, o200, -, -, o224⟩ :=
    offs (top := top) (by omega)
  obtain ⟨hF, -, -, -⟩ := hB
  have nM := hF.1
  have xM := hF.2.1
  have nC : env.next (ch M top P c q l) = env.next M := ch_get (by omega) (.inl (by have := hW.nextAddr_ge; omega))
  obtain ⟨z0, z8, z16⟩ := ch_self (M := M) (top := top) (P := P) (c := c) (q := q) (l := l) (by omega)
  have hb : Fresh40 (ch M top P c q l) (top + 18446744073709551512#64) (env.next m).toNat
      (env.next (ch M top P c q l)).toNat := FormRegT.FreshR.to_fresh40 (by rw [nC]; exact hf) z0 z8
  have x2 := d2.2.1
  have n2 := d2.1
  have nC' : (env.next (ch M top P c q l)).toNat = (env.next M).toNat := by rw [nC]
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
  have k2 : ∀ x : Word, (x.toNat < (env.next m).toNat ∨ (top.toNat - 224 ≤ x.toNat ∧ x.toNat < top.toNat - 128)) →
      M2.getMem x = M.getMem x := fun x hx => by
    have hna : x ≠ env.nextAddr := fun e => by rw [e] at hx; have := hW.nextAddr_ge; omega
    rw [fkeep d2 (by omega) (by omega) hna fun h => by rcases o2 x h with h | h <;> omega]
    exact ch_get (by omega) (.inl (by omega))
  intro i hi
  have eE : (el top i).toNat = top.toNat - 200 + 24 * i := by
    unfold el; rw [toNat_add_ofNat (by omega), o200]
  exact FormRegF.OptV.move (hEV i hi) (fun j hj => k2 _ (.inr (by rw [toNat_add_ofNat (by omega)]; omega)))
    fun b _ h2 => k2 b (.inl (by omega))

set_option rv_sym.heap true in
/-- **The loop**, an element a pass, from its head (instruction 50) to the exit. -/
theorem loopF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA : Nat} (hnA : 224 + needA ≤ need)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {os : List (Option Form)} {lo2 hi2 : Word}
    (hadd : ∀ lo, HoldsT env p L.add.idx needA
      (fun rs n => APre env rs n ∧ Hide (∃ f os lo2 hi2, Extra env f os lo lo2 hi2 rs n))
      (fun rs n r' n' => APost env rs n r' n' ∧ Hide (∀ f os lo2 hi2, Extra env f os lo lo2 hi2 rs n →
        SelfV env lo (rs .x10) n' (Model.addRust f ⟨os⟩).terms)) FormAddT.OutT AbortStop)
    (hk : ∀ r' m', HoldsT.post env (PostFS env os) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) (htag : m.getMem (regs .x11) = 1#64)
    (hh : hi2.toNat ≤ (env.next m).toNat) (hidx : ∀ o ∈ os, ∀ f ∈ o, ∀ t ∈ f.terms, ∀ i ∈ t.1, i < 2 ^ 64) :
    ∀ k R M, LInvF env m os lo2 hi2 top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 100, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 224 ≤ top.toNat := by omega
  have hfin := finF (os := os) hp hL hk hW h16 hlim hpre h2
  refine Total.loop (I := rvIsa) (LInvF env m os lo2 hi2 top ret regs) fun k R M hI ih => ?_
  obtain ⟨J, E, P, c, q, l, hR, hE, hkJ, hP, hFR, hf, hB, hEl, hEe, hsJ, hEV, hS⟩ := hI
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
  have hfv : flatV os m (regs .x11) = present os (m.getMem (regs .x11 + 8#64)).toNat E.toNat := by
    unfold flatV; simp only [htag, ↓reduceIte]; rw [hEe]
  replace hB : True → Base env m top ret regs M := fun _ => hB
  replace hEl : True → Elems env m M top := fun _ => hEl
  replace hFR : True → FormR env M c q l := fun _ => hFR
  replace hOE : True → OptE env m M (el top J.toNat) := fun _ => hOE
  replace hEV : True → ElemsV os lo2 hi2 M top := fun _ => hEV
  replace hS : True → SelfR env (env.next m) M c q l
      (Model.formSumRust (present os (m.getMem (regs .x11 + 8#64)).toNat J.toNat)).terms := fun _ => hS
  rv_introT hR
  rv_symT hp stop [48] through [94] with [hL, hnA] using [hadd (env.next m)]
  all_goals have hJ1 : (J + 1#64).toNat = J.toNat + 1 := toNat_add_ofNat (by omega)
  all_goals have hidx' : ∀ f, os.getD J.toNat none = some f → ∀ t ∈ f.terms, ∀ i ∈ t.1, i < 2 ^ 64 :=
    fun f hos => hidx _ (mem_of_getD hos) f rfl
  · have hnone : os.getD J.toNat none = none := by
      rcases hos : os.getD J.toNat none with _ | f
      · rfl
      · have hv := hEV trivial J.toNat hJ3
        rw [hos] at hv
        exact absurd (by rwa [← he]) (FormRegF.OptV.some_ne hv)
    refine hfin _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (hB trivial) (hFR trivial) hf ?_
    rw [hfv, hc, hJ1, skip_v hsJ hnone]; exact hS trivial
  · have hnone : os.getD J.toNat none = none := by
      rcases hos : os.getD J.toNat none with _ | f
      · rfl
      · have hv := hEV trivial J.toNat hJ3
        rw [hos] at hv
        exact absurd (by rwa [← he]) (FormRegF.OptV.some_ne hv)
    have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨J + 1#64, E, P + 24#64, c, q, l,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hE, ?_, ?_, hFR trivial, hf,
      hB trivial, hEl trivial, hEe, by rw [hJ1]; omega, hEV trivial, ?_⟩
    · rw [hJ1]; omega
    · rw [toNat_add_ofNat (by omega), hP]; omega
    · rw [hJ1, skip_v hsJ hnone]; exact hS trivial
  · exact hPw
  · have := (hB trivial).2.2.1
    obtain ⟨-, -, -, -, -, -, -, o64, o72, o80, o104, o96, o88, -⟩ := offs (top := top) (by omega)
    repeat (first | exact this | refine Env.static_setMem_stack ?_ (by omega))
  · exact (hB trivial).1.2.1
  · unfold APre
    refine pre_add hW h16 hlim (hB trivial) (hFR trivial) hf hJ3 (hOE trivial) he hc _ ?_ ?_ ?_ ?_ ?_
    all_goals rfl
  · obtain ⟨f, hos, hfv'⟩ := FormRegF.OptV.eq_some (hEV trivial J.toNat hJ3) (by rw [← he]; exact hc)
    refine hide_iff.2 ⟨_, f.terms, lo2, hi2,
      ex_at hW hlim (hB trivial) hf (hS trivial) hJ3 hfv' he hh (hidx' f hos) _ ?_ ?_ ?_⟩
    all_goals rfl
  all_goals
    have hc2 : m1.code = m.code := by
      rw [hret1_18]; simp only [MachineState.code_setMem]; exact (hB trivial).2.2.2
    obtain ⟨B2, E2, R2, F2⟩ := post_add (P := P) hW hlim (hB trivial) (hEl trivial) hf hret1_14 hret1_16
      rfl rfl rfl hret1_15 hc2
    obtain ⟨f, hos, hfv'⟩ := FormRegF.OptV.eq_some (hEV trivial J.toNat hJ3)
      (by rw [← he]; exact ‹¬ M.getMem (P + 18446744073709551608#64) = 18446744073709551615#64›)
    have W : SelfV env (env.next m) (top + 18446744073709551488#64) m1
        (Model.addRust (Model.formSumRust (present os (m.getMem (regs .x11 + 8#64)).toNat J.toNat)) ⟨f.terms⟩).terms :=
      (hide_iff.1 hret1_17) _ _ _ _
        (ex_at hW hlim (hB trivial) hf (hS trivial) hJ3 hfv' he hh (hidx' f hos) _ rfl rfl rfl)
    have S2 := FormRegF.SelfR.of_selfV W
    rw [StateDerivedT.add_add (d := 18446744073709551496#64) rfl,
      StateDerivedT.add_add (d := 18446744073709551504#64) rfl, ← add_v hsJ hos, ← hJ1] at S2
    have EV2 := elemsV_add hW hlim (hB trivial) hf hh (hEV trivial) hret1_14 rfl rfl
  · exact hfin _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ B2 R2 F2 (by rw [hfv, hc]; exact S2)
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨J + 1#64, E, P + 24#64, _, _, _,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hE, ?_, ?_, R2, F2, B2, E2,
      hEe, by rw [hJ1]; omega, EV2, S2⟩
    · rw [hJ1]; omega
    · rw [toNat_add_ofNat (by omega), hP]; omega

/-! ## The entry -/

/-- **After the copy**: the copied elements hold `os`. -/
theorem after_cpV {m m1 : MachineState} {top ret lo2 hi2 : Word} {regs R : Reg → Word} {os : List (Option Form)}
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 224 ≤ top.toNat)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) (htag : m.getMem (regs .x11) = 1#64)
    (hV : ValF env os lo2 hi2 regs m) (hB : Base env m top ret regs (pro m top ret regs))
    (d : env.Frame (top + 18446744073709551392#64) (CopyOut R (pro m top ret regs)) (pro m top ret regs) m1)
    (r10 : R .x10 = top + 18446744073709551400#64) (r12 : R .x12 = 88#64)
    (hcp : ∀ k, k < 88 → m1.getByte (top + 18446744073709551400#64 + BitVec.ofNat 64 k) =
      (pro m top ret regs).getByte (regs .x11 + 8#64 + BitVec.ofNat 64 k)) :
    ElemsV os lo2 hi2 m1 top := by
  obtain ⟨-, -, ⟨ha1, ha2⟩, hal, -⟩ := hpre
  rw [h2] at ha1
  obtain ⟨hO, hh, -⟩ := hV htag
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨o8, o16, o24, o32, o40, o48, o56, o64, o72, o80, o104, o96, o88, o128, o120, o112, o200, o208, o216,
    o224⟩ := offs (top := top) (by omega)
  obtain ⟨hF0, -, -, -⟩ := hB
  have oc : ∀ x : Word, CopyOut R (pro m top ret regs) x → top.toNat - 216 ≤ x.toNat ∧ x.toNat < top.toNat - 128 :=
    fun x hx => by
      unfold CopyOut DwordsOf InRange at hx
      rw [r10, r12, toNat_alignToDword] at hx
      simp only [BitVec.toNat_ofNat] at hx
      omega
  have F1 : env.Frame top Tactic.F m m1 := hF0.trans d (by omega) fun x hx => .inl (by have := oc x hx; omega)
  have k1 : ∀ x : Word, x.toNat < (env.next m).toNat → m1.getMem x = m.getMem x :=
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
  intro i hi
  have eS : el top i = top + 18446744073709551400#64 + BitVec.ofNat 64 (8 * (2 + 3 * i)) := by
    unfold el; apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat (a := top + 18446744073709551416#64) (by omega),
      toNat_add_ofNat (a := top + 18446744073709551400#64) (by omega), o200, o216]; omega
  have eT : regs .x11 + BitVec.ofNat 64 (24 * i + 24) = regs .x11 + 8#64 + BitVec.ofNat 64 (8 * (2 + 3 * i)) := by
    have e1 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat (a := regs .x11) (by omega), toNat_add_ofNat (a := regs .x11 + 8#64) (by omega), e1]
    omega
  refine FormRegF.OptV.move (hO i hi) (fun c hc => ?_) fun b _ h2 => k1 b (by omega)
  rw [eS, eT, ← PairFormT.add_split (top + 18446744073709551400#64), ← PairFormT.add_split (regs .x11 + 8#64),
    show 8 * (2 + 3 * i) + 8 * c = 8 * (2 + 3 * i + c) by omega]
  exact cw (2 + 3 * i + c) (by omega)

set_option rv_sym.heap true in
/-- The run, its pre- and postcondition sealed. -/
theorem totalS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needM : Nat} (hnA : 224 + needA ≤ need) (hnM : 224 + needM ≤ need)
    (hcp : MemcpySpecT env p L.memcpy.idx needM) (hadd : FormAddG.SpecG env p L.add.idx needA)
    (os : List (Option Form)) (lo2 hi2 : Word) :
    HoldsT env p i need (PreFS env os lo2 hi2) (PostFS env os) OutT AbortStop := by
  have hadd' : ∀ lo, HoldsT env p L.add.idx needA
      (fun rs n => APre env rs n ∧ Hide (∃ f os lo2 hi2, Extra env f os lo lo2 hi2 rs n))
      (fun rs n r' n' => APost env rs n r' n' ∧ Hide (∀ f os lo2 hi2, Extra env f os lo lo2 hi2 rs n →
        SelfV env lo (rs .x10) n' (Model.addRust f ⟨os⟩).terms)) FormAddT.OutT AbortStop := hadd
  rv_autoT hp stop [48, 100] with [hL, hnA, hnM] using [hcp]
  all_goals
    have hPF : PreF env os lo2 hi2 regs m := by unfold PreFS at hpre_6; exact hpre_6
    have hP : PreT env regs m := hPF.1
    have hV := hPF.2
    have hlim : env.stackLimit.toNat + 224 ≤ top.toNat := by omega
    have hlay := env.layout
    have htl := hpre_8.top_le
    have hna := hpre_8.nextAddr_ge
    have ha := hP.2.2.1
    have hal := hP.2.2.2.1
    rw [hpre_2] at ha
    unfold StackObj at ha
    have hB0 := pro_ok (ret := ret) (regs := regs) hpre_8 hpre_7 hlim hpre_5 hpre_4
    have hfin := finF (os := os) hp hL hk hpre_8 hpre_7 hlim hP hpre_2
  all_goals try (rw [inWindow_iff]; omega)
  all_goals try omega
  all_goals
    obtain ⟨o8, o16, o24, o32, o40, o48, o56, o64, o72, o80, o104, o96, o88, o128, o120, o112, o200, o208, o216,
      o224⟩ := offs (top := top) (by omega)
    have e8 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
    have n88 : (88#64 : Word).toNat = 88 := rfl
  · have hnt : ¬ m.getMem (regs .x11) = 1#64 := by rw [← pro_get (by omega) (.inl ha.1)]; exact hc
    refine hfin _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hB0 zeroR (.inl rfl) ?_
    unfold flatV; simp only [hnt, ↓reduceIte]; exact selfR_zero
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
    have V1 := after_cpV hpre_8 hpre_7 hlim hP hpre_2 htag hV hB0 hret1_14 rfl rfl (fun k hk => hret1_17 k hk)
    have hfv : flatV os m (regs .x11) = present os (m.getMem (regs .x11 + 8#64)).toNat
        (m.getMem (regs .x11 + 16#64)).toNat := by
      unfold flatV; simp only [htag, ↓reduceIte]
    obtain ⟨-, hh, hidx⟩ := hV htag
  · have hne : (m1.getMem (top + 18446744073709551400#64)).toNat ≠ (m1.getMem (top + 18446744073709551408#64)).toNat :=
      fun h => hc (BitVec.eq_of_toNat_eq h)
    rw [j1, e1] at hne
    refine loopF hp hL hnA hadd' hk hstop hpre_3 hpre_8 hpre_7 hP hpre_2 htag hh hidx
      ((m.getMem (regs .x11 + 16#64)).toNat - (m.getMem (regs .x11 + 8#64)).toNat - 1) _ _
      ⟨m1.getMem (top + 18446744073709551400#64), m1.getMem (top + 18446744073709551408#64),
        m1.getMem (top + 18446744073709551400#64) <<< 4 + m1.getMem (top + 18446744073709551400#64) <<< 3 +
          (top + 18446744073709551400#64) + 24#64, 0#64, 8#64, 0#64,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_,
        zeroR, .inl rfl, B1, E1, e1, by rw [j1], V1, ?_⟩
    · rw [e1]; exact hE3
    · rw [j1, e1]; omega
    · rw [p0 (by rw [j1]; omega) (by omega), o216, j1]; omega
    · rw [j1, present_self (Nat.le_refl _)]; exact selfR_zero
  · have hse : m.getMem (regs .x11 + 8#64) = m.getMem (regs .x11 + 16#64) := by rw [← j1, ← e1]; exact hc
    refine hfin _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ B1 zeroR (.inl rfl) ?_
    rw [hfv, hse, present_self (Nat.le_refl _)]; exact selfR_zero

/-- **The sum over the flattened `Option<[Option<Form>; 3]>` computes `Model.formSumRust`** of the present `Form`s of
    the alive range, with 224 bytes of stack beyond its callees'. -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needM : Nat} (hnA : 224 + needA ≤ need) (hnM : 224 + needM ≤ need)
    (hcp : MemcpySpecT env p L.memcpy.idx needM) (hadd : FormAddF.SpecF env p L.add.idx needA) :
    SpecF env p i need := fun os lo2 hi2 =>
  Isa.TContract.mono (totalS env p i L hp hL hnA hnM hcp (FormAddG.specG_of hadd) os lo2 hi2)
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, by unfold PreFS; exact hP, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hP⟩, hc⟩ => ⟨⟨ha, hf, hs, by unfold PostFS at hP; exact hP⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Layout.SumFlatF

/-- info: 'Rv64mc.Proof.Layout.SumFlatF.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.SumFlatF.totalF
