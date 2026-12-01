/-
  Rv64mc.Proof.Layout.SumChainF

  `<Form>::sum` over `array::IntoIter<Form, 3>.chain(array::IntoIter<Form, 2>)` (function 203) computes
  `Model.formSumRust` of the two alive ranges, in order (`chainV`): `SumChainT`'s run over `add`'s functional
  contract with its ghosts chosen by the state (`FormAddG`). When an iterator's tag is `Some`, its elements hold
  `fs1` (three) or `fs2` (two) in a region `[lo2, hi2)` below `NEXT` (`ValC`); the copies move them into the frame
  (`after_cpV`, `after_cp2V`). In each loop the running sum is held in registers (`FormRegF.SelfR`): the first
  iterator's elements before the cursor (`LInv1F`), then the first iterator's part and the second's elements before
  the cursor (`LInv2F`); each element is `other` for `add` (`ex_at`), the copied elements are kept across it
  (`elemsV_add`), and the sum across the stores, the copy and `partial_drop` (`store_v`, `drop_v`). The sum is
  stored into `sret` at the exit (`fin_v`, `finF`).

  ## Main definitions

  * `slice`, `FormsV`, `ValC`, `part1`, `part2`, `chainV`, `PreF`, `PostF`, `SpecF`, `specW`, `ElemsV`, `LInv2F`,
    `LInv1F`

  ## Main results

  * `slice_self`, `slice_succ`, `fin_v`, `finF`, `store_v`, `drop_v`, `ex_at`, `elemsV_add`, `loop2F`, `after_cp2V`,
    `seg2F`, `loop1F`, `after_cpV`, `totalF`
-/

import Rv64mc.Proof.Layout.SumChainT
import Rv64mc.Proof.Layout.SumFlatF

namespace Rv64mc.Proof.Layout.SumChainF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Runtime.DropT (DropSpecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.MemoryIfT (APre APost Fresh40)
open Rv64mc.Proof.Layout.FormRegT (FormR FreshR zeroR)
open Rv64mc.Proof.Layout.FormRegF (SelfR selfR_zero)
open Rv64mc.Proof.Layout.SumArr3T (PostT OutT)
open Rv64mc.Proof.Layout.SumChainPartsT
open Rv64mc.Proof.Layout.SumChainT (p0 cur win8 win16 Regs2 LInv2 Kept2 cp2 offC base_keep after_cp2 Regs1 LInv1 pro
  pro_get pro_ok after_cp)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.AddScaledF (Hide hide_iff)
open Rv64mc.Proof.Layout.FormAddG (Extra)
open Rv64mc.Gen.Verifier.Layout.Form.SumChainIntoIterFormN3IntoIterFormN2 (Link tmpl)
open LeanVM.Protocol.Verifier (Form)

variable {env : Env}

/-! ## The values -/

/-- **The alive range `[s, e)`** of the elements `fs`. -/
def slice (fs : List Form) (s e : Nat) : List Form := (fs.take e).drop s

/-- **The `n` elements of an `array::IntoIter<Form, n>` at `a` hold `fs`**, in `[lo2, hi2)`. -/
def FormsV (lo2 hi2 : Word) (m : MachineState) (a : Word) (fs : List Form) (n : Nat) : Prop :=
  fs.length = n ∧ ∀ i, i < n → FormIn lo2 hi2 m (a + BitVec.ofNat 64 (24 * i + 16)) (fs.getD i {})

/-- **The chain's values**: when the first iterator's tag is `Some`, its elements (at `a1 + 8`) hold `fs1`; when the
    second's is, its elements (at `a1 + 104`) hold `fs2`; both in `[lo2, hi2)` below `NEXT`, every index below
    `2^64`. -/
def ValC (env : Env) (fs1 fs2 : List Form) (lo2 hi2 : Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  (m.getMem (regs .x11) = 1#64 → FormsV lo2 hi2 m (regs .x11 + 8#64) fs1 3) ∧
    (m.getMem (regs .x11 + 96#64) = 1#64 → FormsV lo2 hi2 m (regs .x11 + 104#64) fs2 2) ∧
    hi2.toNat ≤ (env.next m).toNat ∧ ∀ f ∈ fs1 ++ fs2, ∀ t ∈ f.terms, ∀ i ∈ t.1, i < 2 ^ 64

/-- The first iterator's `Form`s summed: its alive range when present. -/
def part1 (fs1 : List Form) (m : MachineState) (a : Word) : List Form :=
  if m.getMem a = 1#64 then slice fs1 (m.getMem (a + 8#64)).toNat (m.getMem (a + 16#64)).toNat else []

/-- The second iterator's `Form`s summed: its alive range when present. -/
def part2 (fs2 : List Form) (m : MachineState) (a : Word) : List Form :=
  if m.getMem (a + 96#64) = 1#64 then slice fs2 (m.getMem (a + 104#64)).toNat (m.getMem (a + 112#64)).toNat
  else []

/-- **The `Form`s summed**: the first iterator's, then the second's. -/
def chainV (fs1 fs2 : List Form) (m : MachineState) (a : Word) : List Form := part1 fs1 m a ++ part2 fs2 m a

/-- **The functional precondition**: `SumChainPartsT.PreT` and the chain's values. -/
def PreF (env : Env) (fs1 fs2 : List Form) (lo2 hi2 : Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ ValC env fs1 fs2 lo2 hi2 regs m

/-- **The functional postcondition**: `SumArr3T.PostT`, `sret` holding the sum of the `Form`s summed as a `self`
    value whose buffers were allocated by the call. -/
def PostF (env : Env) (fs1 fs2 : List Form) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧
    SelfV env (env.next m) (regs .x10) m' (Model.formSumRust (chainV fs1 fs2 m (regs .x11))).terms

/-- **The functional total contract of the sum over the chained iterators.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fs1 fs2 lo2 hi2, HoldsT env p i need (PreF env fs1 fs2 lo2 hi2) (PostF env fs1 fs2) OutT AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fs1 fs2 lo2 hi2, HoldsW env p i need (PreF env fs1 fs2 lo2 hi2) (PostF env fs1 fs2) OutT

theorem ofF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  fun fs1 fs2 lo2 hi2 => (h fs1 fs2 lo2 hi2).holds_abort_code

@[irreducible] def PreFS (env : Env) (fs1 fs2 : List Form) (lo2 hi2 : Word) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreF env fs1 fs2 lo2 hi2 regs m

@[irreducible] def PostFS (env : Env) (fs1 fs2 : List Form) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostF env fs1 fs2 regs m r' m'

theorem slice_self {fs : List Form} {s e : Nat} (h : e ≤ s) : slice fs s e = [] := by
  unfold slice; rw [List.drop_eq_nil_of_le (by simp; omega)]

/-- **One more element** of the alive range. -/
theorem slice_succ {fs : List Form} {s j : Nat} (h : s ≤ j) (hj : j < fs.length) :
    slice fs s (j + 1) = slice fs s j ++ [fs.getD j {}] := by
  unfold slice
  rw [List.take_add_one, List.drop_append_of_le_length (by simp; omega), List.getElem?_eq_getElem hj,
    List.getD_eq_getElem _ _ hj]
  rfl

/-- The sum of one more element. -/
theorem sum_succ {pre fs : List Form} {s j : Nat} (h : s ≤ j) (hj : j < fs.length) :
    Model.formSumRust (pre ++ slice fs s (j + 1)) =
      Model.addRust (Model.formSumRust (pre ++ slice fs s j)) ⟨(fs.getD j {}).terms⟩ := by
  rw [slice_succ h hj, ← List.append_assoc]; exact SumFlatF.sum_snoc

theorem idx_of {fs1 fs2 : List Form} (h : ∀ f ∈ fs1 ++ fs2, ∀ t ∈ f.terms, ∀ i ∈ t.1, i < 2 ^ 64) :
    (∀ j, j < fs1.length → ∀ t ∈ (fs1.getD j {}).terms, ∀ i ∈ t.1, i < 2 ^ 64) ∧
      ∀ j, j < fs2.length → ∀ t ∈ (fs2.getD j {}).terms, ∀ i ∈ t.1, i < 2 ^ 64 :=
  ⟨fun j hj => h _ (List.mem_append_left _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _)),
    fun j hj => h _ (List.mem_append_right _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _))⟩

/-! ## The return, the stores, `partial_drop` -/

/-- **The sum stored at `sret`**. -/
theorem fin_v {m M : MachineState} {top ret c q l lo : Word} {regs : Reg → Word} {acc : List (List Nat × E)}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 272 ≤ top.toNat) (hpre : PreT env regs m)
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
/-- **From the exit** (instruction 128): `SumChainPartsT.fin` with the sum's value. -/
theorem finF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (_hL : L.WF p)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {fs1 fs2 : List Form}
    (hk : ∀ r' m', HoldsT.post env (PostFS env fs1 fs2) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 272 ≤ top.toNat)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M c q l, Kept top regs R c q l → Base env m top ret regs M → FormR env M c q l →
      FreshR c q (env.next m).toNat (env.next M).toNat →
      SelfR env (env.next m) M c q l (Model.formSumRust (chainV fs1 fs2 m (regs .x11))).terms →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 256, ret, top⟩ :: rest, R, M⟩ := by
  intro R M c q l hR hB hFR hf hS
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  have hs := hpre.1
  rw [h2] at hs
  unfold StackObj at hs
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨o8, o16, o24, o32, o40, o48, o56, o64, o72, o80, o88, o96, o104⟩ := offS (top := top) (by omega)
  obtain ⟨hPost, hSt, F⟩ := fin_ok hW hlim hpre h2 hB hFR hf
  have V := fin_v hW hlim hpre h2 hB hS
  have hc : (fst M (regs .x10) c q l).code = m.code := by
    rw [fst_eq]; simp only [MachineState.code_setMem]; exact hB.2.2.2
  rw [fst_eq] at hPost hSt F hc V
  obtain ⟨-, ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13⟩, -⟩ := hB
  rv_introT hR
  rv_symT hp with [_hL]
  all_goals first | exact hc | (unfold PostFS PostF; exact ⟨hPost _, V⟩)

/-- **A store into the frame** keeps the sum. -/
theorem store_v {m M : MachineState} {top ret c q l x v lo : Word} {regs : Reg → Word} {acc : List (List Nat × E)}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 272 ≤ top.toNat) (hx1 : top.toNat - 272 ≤ x.toNat)
    (hB : Base env m top ret regs M) (hS : SelfR env lo M c q l acc) : SelfR env lo (M.setMem x v) c q l acc := by
  have hlay := env.layout
  have htl := hW.top_le
  have xM := hB.1.2.1
  have hxn : x ≠ env.nextAddr := fun e => by rw [e] at hx1; have := hW.nextAddr_ge; omega
  have hn : env.next (M.setMem x v) = env.next M := get_ne (by rw [Ne, ← BitVec.toNat_inj] at hxn; omega)
  exact hS.keep (fun b hb => get_ne (by omega)) (by rw [hn])

/-- **After `partial_drop`** the sum is kept. -/
theorem drop_v {m M M2 : MachineState} {top ret c q l lo : Word} {regs : Reg → Word} {out : Word → Prop}
    {acc : List (List Nat × E)} (hW : Windows env top m) (hlim : env.stackLimit.toNat + 272 ≤ top.toNat)
    (hout : ∀ x, ¬ out x) (hB : Base env m top ret regs M) (hS : SelfR env lo M c q l acc)
    (d : env.Frame (top + 18446744073709551344#64) out M M2) : SelfR env lo M2 c q l acc := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, o272⟩ := offL (top := top) (by omega)
  have xM := hB.1.2.1
  have n2 := d.1
  have x2 := d.2.1
  exact hS.keep (fun b hb => fkeep d (by omega) (by omega) (fun e => by rw [e] at hb; omega) (hout b)) (by omega)

/-! ## The `add`s -/

/-- **The copied elements hold `fs`.** -/
def ElemsV (fs : List Form) (lo2 hi2 : Word) (M : MachineState) (top : Word) (n : Nat) : Prop :=
  ∀ i, i < n → FormIn lo2 hi2 M (el top i) (fs.getD i {})

/-- **`add`'s values** in a loop: `self` the running sum `A` stored at `top - 152`, `other` the element. -/
theorem ex_at {m M : MachineState} {top ret P c q l lo2 hi2 : Word} {regs : Reg → Word} {j : Nat} {A f : Form}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 272 ≤ top.toNat)
    (hB : Base env m top ret regs M) (hf : FreshR c q (env.next m).toNat (env.next M).toNat)
    (hS : SelfR env (env.next m) M c q l A.terms) (hj : j < 3) (hV : FormIn lo2 hi2 M (el top j) f)
    (he : P = el top j) (hh : hi2.toNat ≤ (env.next m).toNat) (hidx : ∀ t ∈ f.terms, ∀ i ∈ t.1, i < 2 ^ 64) :
    ∀ R : Reg → Word, R .x11 = top + 18446744073709551464#64 → R .x12 = M.getMem (P + 8#64) →
      R .x13 = M.getMem (P + 16#64) → Extra env A f.terms (env.next m) lo2 hi2 R (ch M top P c q l) := by
  intro R s11 s12 s13
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨o112, o120, o128, o136, o144, o152, o160, o168, o176, o248, -, -, o272⟩ := offL (top := top) (by omega)
  have eE : (el top j).toNat = top.toNat - 248 + 24 * j := by
    unfold el; rw [toNat_add_ofNat (by omega), o248]
  have hn1 := hB.1.1
  have hn2 := hB.1.2.1
  have nC : env.next (ch M top P c q l) = env.next M := ch_get (by omega) (.inl (by have := hW.nextAddr_ge; omega))
  have kC : ∀ x : Word, x.toNat < top.toNat - 152 → (ch M top P c q l).getMem x = M.getMem x :=
    fun x hx => ch_get (by omega) (.inl hx)
  obtain ⟨z0, z8, z16⟩ := ch_self (M := M) (top := top) (P := P) (c := c) (q := q) (l := l) (by omega)
  have hS' : SelfV env (env.next m) (top + 18446744073709551464#64) (ch M top P c q l) A.terms :=
    hS _ _ z0 z8 z16 (fun b hb => kC b (by omega)) (by rw [nC]) (by omega)
  have hfC : FormIn lo2 hi2 (ch M top P c q l) (el top j) f := FormInKeep.formIn_keep hV
    (fun i hi => kC _ (by rw [toNat_add_ofNat (by omega)]; omega)) fun b _ h2 => kC b (by omega)
  obtain ⟨q', cap, hv, -⟩ := hfC
  have q12 : R .x12 = q' := by
    rw [s12, he, ← kC _ (by rw [toNat_add_ofNat (by omega)]; omega), ← vecPtr_eq]; exact hv.ptr_eq
  have q13 : R .x13 = BitVec.ofNat 64 f.terms.length := by
    rw [s13, he, ← kC _ (by rw [toNat_add_ofNat (by omega)]; omega), ← vecLen_eq]; exact hv.len_eq
  have hvc : vecCap (ch M top P c q l) (top + 18446744073709551464#64) = c := by rw [vecCap_eq, z0]
  have hvp : vecPtr (ch M top P c q l) (top + 18446744073709551464#64) = q := by rw [vecPtr_eq, z8]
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
    {fs : List Form} {n : Nat} (hn3 : n ≤ 3) (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 272 ≤ top.toNat)
    (hB : Base env m top ret regs M) (hf : FreshR c q (env.next m).toNat (env.next M).toNat)
    (hh : hi2.toNat ≤ (env.next m).toNat) (hEV : ElemsV fs lo2 hi2 M top n)
    (d2 : env.Frame (top + 18446744073709551344#64) (FormAddT.OutT R2 (ch M top P c q l)) (ch M top P c q l) M2)
    (q10 : R2 .x10 = top + 18446744073709551440#64) (q11 : R2 .x11 = top + 18446744073709551464#64) :
    ElemsV fs lo2 hi2 M2 top n := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨o112, o120, o128, o136, o144, o152, o160, o168, o176, o248, o256, o264, o272⟩ :=
    offL (top := top) (by omega)
  obtain ⟨hF, -, -, -⟩ := hB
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
  have k2 : ∀ x : Word, (x.toNat < (env.next m).toNat ∨ (top.toNat - 272 ≤ x.toNat ∧ x.toNat < top.toNat - 176)) →
      M2.getMem x = M.getMem x := fun x hx => by
    have hna : x ≠ env.nextAddr := fun e => by rw [e] at hx; have := hW.nextAddr_ge; omega
    rw [fkeep d2 (by omega) (by omega) hna fun h => by rcases o2 x h with h | h <;> omega]
    exact ch_get (by omega) (.inl (by omega))
  intro i hi
  have eE : (el top i).toNat = top.toNat - 248 + 24 * i := by
    unfold el; rw [toNat_add_ofNat (by omega), o248]
  exact FormInKeep.formIn_keep (hEV i hi) (fun j hj => k2 _ (.inr (by rw [toNat_add_ofNat (by omega)]; omega)))
    fun b _ h2 => k2 b (.inl (by omega))

/-! ## The second loop -/

/-- **The second loop's invariant**: `SumChainT.LInv2`, the alive range's end `E` the second iterator's, its start at
    most the cursor `J`, the copied elements holding `fs2`, the sum in registers the first iterator's part and the
    elements before `J`. -/
def LInv2F (env : Env) (m : MachineState) (fs1 fs2 : List Form) (lo2 hi2 top ret : Word) (regs : Reg → Word)
    (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ J E P c q l, Regs2 top regs R J E P c q l ∧ E.toNat ≤ 2 ∧ k + 1 + J.toNat = E.toNat ∧
    P.toNat = top.toNat - 248 + 24 * J.toNat ∧ FormR env M c q l ∧
    FreshR c q (env.next m).toNat (env.next M).toNat ∧ Base env m top ret regs M ∧ Elems env m M top 2 ∧
    E = m.getMem (regs .x11 + 112#64) ∧ (m.getMem (regs .x11 + 104#64)).toNat ≤ J.toNat ∧
    ElemsV fs2 lo2 hi2 M top 2 ∧ SelfR env (env.next m) M c q l
      (Model.formSumRust (part1 fs1 m (regs .x11) ++ slice fs2 (m.getMem (regs .x11 + 104#64)).toNat J.toNat)).terms

set_option rv_sym.heap true in
/-- **The second loop**, an element a pass, from its head (instruction 100) to the exit. -/
theorem loop2F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA : Nat} (hnA : 272 + needA ≤ need)
    (hadd : ∀ lo, HoldsT env p L.add.idx needA
      (fun rs n => APre env rs n ∧ Hide (∃ f os lo2 hi2, Extra env f os lo lo2 hi2 rs n))
      (fun rs n r' n' => APost env rs n r' n' ∧ Hide (∀ f os lo2 hi2, Extra env f os lo lo2 hi2 rs n →
        SelfV env lo (rs .x10) n' (Model.addRust f ⟨os⟩).terms)) FormAddT.OutT AbortStop)
    (hdrop : DropSpecT env p L.partialDrop.idx 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {fs1 fs2 : List Form} {lo2 hi2 : Word}
    (hk : ∀ r' m', HoldsT.post env (PostFS env fs1 fs2) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) (htag : m.getMem (regs .x11 + 96#64) = 1#64)
    (hlen : fs2.length = 2) (hh : hi2.toNat ≤ (env.next m).toNat)
    (hidx : ∀ j, j < fs2.length → ∀ t ∈ (fs2.getD j {}).terms, ∀ i ∈ t.1, i < 2 ^ 64) :
    ∀ k R M, LInv2F env m fs1 fs2 lo2 hi2 top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 272 ≤ top.toNat := by omega
  have hfin := finF (fs1 := fs1) (fs2 := fs2) hp hL hk hW h16 hlim hpre h2
  refine Total.loop (I := rvIsa) (LInv2F env m fs1 fs2 lo2 hi2 top ret regs) fun k R M hI ih => ?_
  obtain ⟨J, E, P, c, q, l, hR, hE, hkJ, hP, hFR, hf, hB, hEl, hEe, hsJ, hEV, hS⟩ := hI
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  have hlay := env.layout
  have htl := hW.top_le
  have hJ : J.toNat < 2 := by omega
  have he : P = el top J.toNat := cur (by omega) hP
  have hOE := hEl J.toNat hJ
  have hP8 : inWindow (P + 8#64) 8 = true := win8 (by omega) (by have := hW.nextAddr_ge; omega) htl
  have hP16 : inWindow (P + 16#64) 8 = true := win16 (by omega) (by have := hW.nextAddr_ge; omega) htl
  have hcv : ∀ e : Word, e = m.getMem (regs .x11 + 112#64) → chainV fs1 fs2 m (regs .x11) =
      part1 fs1 m (regs .x11) ++ slice fs2 (m.getMem (regs .x11 + 104#64)).toNat e.toNat := fun e he' => by
    unfold chainV part2; simp only [htag, ↓reduceIte]; rw [he']
  replace hB : True → Base env m top ret regs M := fun _ => hB
  replace hEl : True → Elems env m M top 2 := fun _ => hEl
  replace hFR : True → FormR env M c q l := fun _ => hFR
  replace hOE : True → ElE env m M (el top J.toNat) := fun _ => hOE
  replace hEV : True → ElemsV fs2 lo2 hi2 M top 2 := fun _ => hEV
  replace hS : True → SelfR env (env.next m) M c q l (Model.formSumRust (part1 fs1 m (regs .x11) ++
      slice fs2 (m.getMem (regs .x11 + 104#64)).toNat J.toNat)).terms := fun _ => hS
  rv_introT hR
  rv_symT hp stop [256] with [hL, hnA] using [hadd (env.next m), hdrop]
  all_goals have hJ1 : (J + 1#64).toNat = J.toNat + 1 := toNat_add_ofNat (by omega)
  · exact hP8
  · exact hP16
  · have := (hB trivial).2.2.1
    obtain ⟨o112, o120, o128, o136, o144, o152, -⟩ := offL (top := top) (by omega)
    repeat (first | exact this | refine Env.static_setMem_stack ?_ (by omega))
  · exact (hB trivial).1.2.1
  · unfold APre
    exact pre_add hW h16 hlim (hB trivial) (hFR trivial) hf hJ (by omega) (hOE trivial) he _ rfl rfl rfl rfl rfl
  · refine hide_iff.2 ⟨_, (fs2.getD J.toNat {}).terms, lo2, hi2, ex_at hW hlim (hB trivial) hf (hS trivial)
      (by omega) (hEV trivial J.toNat hJ) he hh (hidx _ (by omega)) _ ?_ ?_ ?_⟩
    all_goals rfl
  all_goals
    have hc2 : m1.code = m.code := by
      rw [hret1_18]; simp only [MachineState.code_setMem]; exact (hB trivial).2.2.2
    obtain ⟨B2, E2, R2, F2⟩ := post_add (P := P) hW hlim (by omega) (hB trivial) (hEl trivial) hf hret1_14 hret1_16
      rfl rfl rfl hret1_15 hc2
    have W : SelfV env (env.next m) (top + 18446744073709551440#64) m1
        (Model.addRust (Model.formSumRust (part1 fs1 m (regs .x11) ++
          slice fs2 (m.getMem (regs .x11 + 104#64)).toNat J.toNat)) ⟨(fs2.getD J.toNat {}).terms⟩).terms :=
      (hide_iff.1 hret1_17) _ _ _ _ (ex_at hW hlim (hB trivial) hf (hS trivial) (by omega) (hEV trivial J.toNat hJ)
        he hh (hidx _ (by omega)) _ rfl rfl rfl)
    have S2 := FormRegF.SelfR.of_selfV W
    rw [StateDerivedT.add_add (d := 18446744073709551448#64) rfl,
      StateDerivedT.add_add (d := 18446744073709551456#64) rfl, ← sum_succ hsJ (by omega), ← hJ1] at S2
    have EV2 := elemsV_add (by omega) hW hlim (hB trivial) hf hh (hEV trivial) hret1_14 rfl rfl
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨J + 1#64, E, P + 24#64, _, _, _,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hE, ?_, ?_, R2, F2, B2, E2, hEe, by rw [hJ1]; omega, EV2, S2⟩
    · rw [hJ1]; omega
    · rw [toNat_add_ofNat (by omega), hP]; omega
  · have c264 := (offL (top := top) (by omega)).2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨B3, R3, F3⟩ := store_ok (x := top + 18446744073709551352#64) (v := E) hW hlim
      (by rw [c264]; omega) (by rw [c264]; omega) B2 R2 F2
    have S3 := store_v (x := top + 18446744073709551352#64) (v := E) hW hlim (by rw [c264]; omega) B2 S2
    obtain ⟨B4, R4, F4⟩ := drop_ok hW hlim (fun _ h => h) B3 R3 F3 hret2_14 hret2_15
      (by rw [hret2_16]; simp only [MachineState.code_setMem]; exact hc2)
    have S4 := drop_v hW hlim (fun _ h => h) B3 S3 hret2_14
    refine hfin _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩ B4 R4 F4 ?_
    rw [hcv E hEe, hc]; exact S4

/-! ## Between the loops -/

/-- **After the second iterator's copy**: its two copied elements hold `fs2`. -/
theorem after_cp2V {m M : MachineState} {top ret lo2 hi2 : Word} {regs : Reg → Word} {fs1 fs2 : List Form}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 272 ≤ top.toNat)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) (htag : m.getMem (regs .x11 + 96#64) = 1#64)
    (hV : ValC env fs1 fs2 lo2 hi2 regs m) (hB : Base env m top ret regs M) :
    ElemsV fs2 lo2 hi2 (cp2 M top (regs .x11)) top 2 := by
  obtain ⟨-, -, ⟨ha1, ha2⟩, hal, -, -⟩ := hpre
  rw [h2] at ha1
  obtain ⟨-, hO, hh, -⟩ := hV
  obtain ⟨-, hO⟩ := hO htag
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨c232, c224, c216, c208, c264, c256, c248, c240⟩ := offC (top := top) (by omega)
  have kB := base_keep hW hlim hB
  have eA : ∀ k, k < 168 → (regs .x11 + BitVec.ofNat 64 k).toNat = (regs .x11).toNat + k := fun k hk =>
    toNat_add_ofNat (by omega)
  have kA : ∀ k, k < 168 → M.getMem (regs .x11 + BitVec.ofNat 64 k) = m.getMem (regs .x11 + BitVec.ofNat 64 k) :=
    fun k hk => kB _ (.inr (by rw [eA k hk]; omega))
  have kC : ∀ x : Word, (x.toNat < top.toNat - 264 ∨ top.toNat - 200 ≤ x.toNat) →
      (cp2 M top (regs .x11)).getMem x = M.getMem x := fun x hx => by
    unfold cp2; repeat rw [get_ne (by omega)]
  have nM := hB.1.1
  have xM := hB.1.2.1
  have w : ∀ j, j < 6 → (cp2 M top (regs .x11)).getMem (top + 18446744073709551368#64 + BitVec.ofNat 64 (8 * j)) =
      m.getMem (regs .x11 + BitVec.ofNat 64 (120 + 8 * j)) := fun j hj => by
    rw [← kA _ (by omega)]
    have e : ∀ x : Word, x.toNat = top.toNat - 248 + 8 * j →
        x = top + 18446744073709551368#64 + BitVec.ofNat 64 (8 * j) := fun x hx =>
      BitVec.eq_of_toNat_eq (by rw [hx, toNat_add_ofNat (by omega), c248])
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← e (top + 18446744073709551368#64) (by rw [c248]; omega)]; unfold cp2
      repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])
    · rw [← e (top + 18446744073709551376#64) (by rw [c240]; omega)]; unfold cp2
      rw [MachineState.getMem_setMem_eq]
    · rw [← e (top + 18446744073709551384#64) (by rw [c232]; omega)]; unfold cp2
      repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])
    · rw [← e (top + 18446744073709551392#64) (by rw [c224]; omega)]; unfold cp2
      repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])
    · rw [← e (top + 18446744073709551400#64) (by rw [c216]; omega)]; unfold cp2
      repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])
    · rw [← e (top + 18446744073709551408#64) (by rw [c208]; omega)]; unfold cp2
      repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])
  intro i hi
  have hF := hO i hi
  have eS : regs .x11 + 104#64 + BitVec.ofNat 64 (24 * i + 16) = regs .x11 + BitVec.ofNat 64 (120 + 8 * (3 * i)) :=
    BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by rw [eA 104 (by omega)]; omega), eA 104 (by omega), eA _ (by omega)]; omega)
  rw [eS] at hF
  have eE : (el top i).toNat = top.toNat - 248 + 24 * i := by unfold el; rw [toNat_add_ofNat (by omega), c248]
  have ew : ∀ c, c < 3 → el top i + BitVec.ofNat 64 (8 * c) =
      top + 18446744073709551368#64 + BitVec.ofNat 64 (8 * (3 * i + c)) := fun c hc =>
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), eE, toNat_add_ofNat (by omega), c248]; omega)
  have es : ∀ c, c < 3 → regs .x11 + BitVec.ofNat 64 (120 + 8 * (3 * i)) + BitVec.ofNat 64 (8 * c) =
      regs .x11 + BitVec.ofNat 64 (120 + 8 * (3 * i + c)) := fun c hc =>
    BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by rw [eA _ (by omega)]; omega), eA _ (by omega), eA _ (by omega)]; omega)
  refine FormInKeep.formIn_move hF (fun c hc => ?_) fun b _ h2 => ?_
  · rw [ew c hc, es c hc]; exact w _ (by omega)
  · rw [kC b (.inl (by omega))]; exact kB b (.inl (by omega))

set_option rv_sym.heap true in
/-- **Between the loops** (instruction 75): `SumChainT.seg2` with the sum's value and the copied elements'. -/
theorem seg2F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hdrop : DropSpecT env p L.partialDrop.idx 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {fs1 fs2 : List Form} {lo2 hi2 : Word}
    (hk : ∀ r' m', HoldsT.post env (PostFS env fs1 fs2) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 272 ≤ top.toNat)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) (hV : ValC env fs1 fs2 lo2 hi2 regs m)
    (hloop : m.getMem (regs .x11 + 96#64) = 1#64 → ∀ k R M, LInv2F env m fs1 fs2 lo2 hi2 top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M c q l, Kept2 top regs R c q l → Base env m top ret regs M → FormR env M c q l →
      FreshR c q (env.next m).toNat (env.next M).toNat →
      SelfR env (env.next m) M c q l (Model.formSumRust (part1 fs1 m (regs .x11))).terms →
      m.getMem (regs .x11 + 96#64) = 1#64 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 150, ret, top⟩ :: rest, R, M⟩ := by
  intro R M c q l hK hB hFR hf hS htag
  have hfin := finF (fs1 := fs1) (fs2 := fs2) hp hL hk hW h16 hlim hpre h2
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  have hlay := env.layout
  have htl := hW.top_le
  have ha := hpre.2.2.1
  rw [h2] at ha
  unfold StackObj at ha
  obtain ⟨B1, R1, F1, E1, hJE, hE2⟩ := after_cp2 hW h16 hlim hpre h2 htag hB hFR hf
  have V1 := after_cp2V hW hlim hpre h2 htag hV hB
  have kB := base_keep hW hlim hB
  have k104 : M.getMem (regs .x11 + 104#64) = m.getMem (regs .x11 + 104#64) :=
    kB _ (.inr (by rw [toNat_add_ofNat (by omega)]; omega))
  have k112 : M.getMem (regs .x11 + 112#64) = m.getMem (regs .x11 + 112#64) :=
    kB _ (.inr (by rw [toNat_add_ofNat (by omega)]; omega))
  clear kB
  have S1 : SelfR env (env.next m) (cp2 M top (regs .x11)) c q l
      (Model.formSumRust (part1 fs1 m (regs .x11))).terms := by
    obtain ⟨c232, c224, c216, c208, c264, c256, c248, c240⟩ := offC (top := top) (by omega)
    have xM := hB.1.2.1
    have kC : ∀ x : Word, x.toNat < top.toNat - 264 → (cp2 M top (regs .x11)).getMem x = M.getMem x :=
      fun x hx => by unfold cp2; repeat rw [get_ne (by omega)]
    have nC : env.next (cp2 M top (regs .x11)) = env.next M := kC _ (by have := hW.nextAddr_ge; omega)
    exact hS.keep (fun b hb => kC b (by omega)) (by rw [nC])
  have hc1 : (cp2 M top (regs .x11)).code = m.code := by
    unfold cp2; simp only [MachineState.code_setMem]; exact hB.2.2.2
  have hcv : chainV fs1 fs2 m (regs .x11) = part1 fs1 m (regs .x11) ++
      slice fs2 (m.getMem (regs .x11 + 104#64)).toNat (m.getMem (regs .x11 + 112#64)).toNat := by
    unfold chainV part2; simp only [htag, ↓reduceIte]
  replace hB : True → Base env m top ret regs M := fun _ => hB
  replace hFR : True → FormR env M c q l := fun _ => hFR
  replace B1 : True → Base env m top ret regs (cp2 M top (regs .x11)) := fun _ => B1
  replace R1 : True → FormR env (cp2 M top (regs .x11)) c q l := fun _ => R1
  replace E1 : True → Elems env m (cp2 M top (regs .x11)) top 2 := fun _ => E1
  replace V1 : True → ElemsV fs2 lo2 hi2 (cp2 M top (regs .x11)) top 2 := fun _ => V1
  replace k104 : True → M.getMem (regs .x11 + 104#64) = m.getMem (regs .x11 + 104#64) := fun _ => k104
  replace k112 : True → M.getMem (regs .x11 + 112#64) = m.getMem (regs .x11 + 112#64) := fun _ => k112
  replace hcv : True → chainV fs1 fs2 m (regs .x11) = part1 fs1 m (regs .x11) ++
      slice fs2 (m.getMem (regs .x11 + 104#64)).toNat (m.getMem (regs .x11 + 112#64)).toNat := fun _ => hcv
  replace S1 : True → SelfR env (env.next m) (cp2 M top (regs .x11)) c q l
      (Model.formSumRust (part1 fs1 m (regs .x11))).terms := fun _ => S1
  rv_introT hK
  rv_symT hp stop [200, 256] with [hL] using [hdrop]
  · exact (B1 trivial).2.2.1
  · exact (hB trivial).1.2.1
  · obtain ⟨B4, R4, F4⟩ := drop_ok hW hlim (fun _ h => h) (B1 trivial) (R1 trivial) F1 hret1_14 hret1_15
      (by rw [hret1_16]; exact hc1)
    have S4 := drop_v hW hlim (fun _ h => h) (B1 trivial) (S1 trivial) hret1_14
    refine hfin _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩ B4 R4 F4 ?_
    rw [hcv trivial, ← k104 trivial, ← k112 trivial, hc, slice_self (Nat.le_refl _), List.append_nil]; exact S4
  · have hne : (M.getMem (regs .x11 + 104#64)).toNat ≠ (M.getMem (regs .x11 + 112#64)).toNat :=
      fun h => hc (BitVec.eq_of_toNat_eq h)
    have c264 := (offC (top := top) (by omega)).2.2.2.2.1
    refine hloop htag ((M.getMem (regs .x11 + 112#64)).toNat - (M.getMem (regs .x11 + 104#64)).toNat - 1) _ _
      ⟨M.getMem (regs .x11 + 104#64), M.getMem (regs .x11 + 112#64), M.getMem (regs .x11 + 104#64) <<< 4 +
        M.getMem (regs .x11 + 104#64) <<< 3 + (top + 18446744073709551352#64) + 16#64, c, q, l,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hE2, by omega, ?_, R1 trivial, F1, B1 trivial, E1 trivial,
        k112 trivial, by rw [k104 trivial], V1 trivial, ?_⟩
    · rw [p0 (by omega) (by omega), c264]; omega
    · rw [← k104 trivial, slice_self (Nat.le_refl _), List.append_nil]; exact S1 trivial

/-! ## The first loop -/

/-- **The first loop's invariant**: `SumChainT.LInv1` with the second iterator's tag `T` read at entry, the alive
    range's end `E` the first iterator's, its start at most the cursor `J`, the copied elements holding `fs1`, the
    sum in registers the elements before `J`. -/
def LInv1F (env : Env) (m : MachineState) (fs1 : List Form) (lo2 hi2 top ret : Word) (regs : Reg → Word)
    (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ J E P c q l T, Regs1 top regs R J E P c q l T ∧ E.toNat ≤ 3 ∧ k + 1 + J.toNat = E.toNat ∧
    P.toNat = top.toNat - 248 + 24 * J.toNat ∧ FormR env M c q l ∧
    FreshR c q (env.next m).toNat (env.next M).toNat ∧ Base env m top ret regs M ∧ Elems env m M top 3 ∧
    T = m.getMem (regs .x11 + 96#64) ∧ E = m.getMem (regs .x11 + 16#64) ∧
    (m.getMem (regs .x11 + 8#64)).toNat ≤ J.toNat ∧ ElemsV fs1 lo2 hi2 M top 3 ∧
    SelfR env (env.next m) M c q l (Model.formSumRust (slice fs1 (m.getMem (regs .x11 + 8#64)).toNat J.toNat)).terms

set_option rv_sym.heap true in
/-- **The first loop**, an element a pass, from its head (instruction 46) to the drop and the second iterator or the
    exit. -/
theorem loop1F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA : Nat} (hnA : 272 + needA ≤ need)
    (hadd : ∀ lo, HoldsT env p L.add.idx needA
      (fun rs n => APre env rs n ∧ Hide (∃ f os lo2 hi2, Extra env f os lo lo2 hi2 rs n))
      (fun rs n r' n' => APost env rs n r' n' ∧ Hide (∀ f os lo2 hi2, Extra env f os lo lo2 hi2 rs n →
        SelfV env lo (rs .x10) n' (Model.addRust f ⟨os⟩).terms)) FormAddT.OutT AbortStop)
    (hdrop : DropSpecT env p L.partialDrop.idx 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {fs1 fs2 : List Form} {lo2 hi2 : Word}
    (hk : ∀ r' m', HoldsT.post env (PostFS env fs1 fs2) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) (htag : m.getMem (regs .x11) = 1#64)
    (hlen : fs1.length = 3) (hh : hi2.toNat ≤ (env.next m).toNat)
    (hidx : ∀ j, j < fs1.length → ∀ t ∈ (fs1.getD j {}).terms, ∀ i ∈ t.1, i < 2 ^ 64)
    (hseg : ∀ R M c q l, Kept2 top regs R c q l → Base env m top ret regs M → FormR env M c q l →
      FreshR c q (env.next m).toNat (env.next M).toNat →
      SelfR env (env.next m) M c q l (Model.formSumRust (part1 fs1 m (regs .x11))).terms →
      m.getMem (regs .x11 + 96#64) = 1#64 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 150, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInv1F env m fs1 lo2 hi2 top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 92, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 272 ≤ top.toNat := by omega
  have hfin := finF (fs1 := fs1) (fs2 := fs2) hp hL hk hW h16 hlim hpre h2
  refine Total.loop (I := rvIsa) (LInv1F env m fs1 lo2 hi2 top ret regs) fun k R M hI ih => ?_
  obtain ⟨J, E, P, c, q, l, T, hR, hE, hkJ, hP, hFR, hf, hB, hEl, hT, hEe, hsJ, hEV, hS⟩ := hI
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  have hlay := env.layout
  have htl := hW.top_le
  have hJ : J.toNat < 3 := by omega
  have he : P = el top J.toNat := cur (by omega) hP
  have hOE := hEl J.toNat hJ
  have hP8 : inWindow (P + 8#64) 8 = true := win8 (by omega) (by have := hW.nextAddr_ge; omega) htl
  have hP16 : inWindow (P + 16#64) 8 = true := win16 (by omega) (by have := hW.nextAddr_ge; omega) htl
  have hp1 : ∀ e : Word, e = m.getMem (regs .x11 + 16#64) →
      part1 fs1 m (regs .x11) = slice fs1 (m.getMem (regs .x11 + 8#64)).toNat e.toNat := fun e he' => by
    unfold part1; simp only [htag, ↓reduceIte]; rw [he']
  replace hB : True → Base env m top ret regs M := fun _ => hB
  replace hEl : True → Elems env m M top 3 := fun _ => hEl
  replace hFR : True → FormR env M c q l := fun _ => hFR
  replace hOE : True → ElE env m M (el top J.toNat) := fun _ => hOE
  replace hEV : True → ElemsV fs1 lo2 hi2 M top 3 := fun _ => hEV
  replace hS : True → SelfR env (env.next m) M c q l
      (Model.formSumRust (slice fs1 (m.getMem (regs .x11 + 8#64)).toNat J.toNat)).terms := fun _ => hS
  replace hT : True → T = m.getMem (regs .x11 + 96#64) := fun _ => hT
  replace hEe : True → E = m.getMem (regs .x11 + 16#64) := fun _ => hEe
  rv_introT hR
  rv_symT hp stop [150, 256] with [hL, hnA] using [hadd (env.next m), hdrop]
  all_goals have hJ1 : (J + 1#64).toNat = J.toNat + 1 := toNat_add_ofNat (by omega)
  · exact hP8
  · exact hP16
  · have := (hB trivial).2.2.1
    obtain ⟨o112, o120, o128, o136, o144, o152, -⟩ := offL (top := top) (by omega)
    repeat (first | exact this | refine Env.static_setMem_stack ?_ (by omega))
  · exact (hB trivial).1.2.1
  · unfold APre
    exact pre_add hW h16 hlim (hB trivial) (hFR trivial) hf hJ (by omega) (hOE trivial) he _ rfl rfl rfl rfl rfl
  · refine hide_iff.2 ⟨_, (fs1.getD J.toNat {}).terms, lo2, hi2, ex_at hW hlim (hB trivial) hf (hS trivial)
      hJ (hEV trivial J.toNat hJ) he hh (hidx _ (by omega)) _ ?_ ?_ ?_⟩
    all_goals rfl
  all_goals
    have hc2 : m1.code = m.code := by
      rw [hret1_18]; simp only [MachineState.code_setMem]; exact (hB trivial).2.2.2
    obtain ⟨B2, E2, R2, F2⟩ := post_add (P := P) hW hlim (by omega) (hB trivial) (hEl trivial) hf hret1_14 hret1_16
      rfl rfl rfl hret1_15 hc2
    have W : SelfV env (env.next m) (top + 18446744073709551440#64) m1
        (Model.addRust (Model.formSumRust ([] ++ slice fs1 (m.getMem (regs .x11 + 8#64)).toNat J.toNat))
          ⟨(fs1.getD J.toNat {}).terms⟩).terms :=
      (hide_iff.1 hret1_17) _ _ _ _ (ex_at hW hlim (hB trivial) hf (hS trivial) hJ (hEV trivial J.toNat hJ)
        he hh (hidx _ (by omega)) _ rfl rfl rfl)
    have S2 := FormRegF.SelfR.of_selfV W
    rw [StateDerivedT.add_add (d := 18446744073709551448#64) rfl,
      StateDerivedT.add_add (d := 18446744073709551456#64) rfl, ← sum_succ hsJ (by omega), ← hJ1,
      List.nil_append] at S2
    have EV2 := elemsV_add (by omega) hW hlim (hB trivial) hf hh (hEV trivial) hret1_14 rfl rfl
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨J + 1#64, E, P + 24#64, _, _, _, T,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hE, ?_, ?_, R2, F2, B2, E2, hT trivial,
      hEe trivial, by rw [hJ1]; omega, EV2, S2⟩
    · rw [hJ1]; omega
    · rw [toNat_add_ofNat (by omega), hP]; omega
  all_goals
    have c264 := (offL (top := top) (by omega)).2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨B3, R3, F3⟩ := store_ok (x := top + 18446744073709551352#64) (v := E) hW hlim
      (by rw [c264]; omega) (by rw [c264]; omega) B2 R2 F2
    have S3 := store_v (x := top + 18446744073709551352#64) (v := E) hW hlim (by rw [c264]; omega) B2 S2
    obtain ⟨B4, R4, F4⟩ := drop_ok hW hlim (fun _ h => h) B3 R3 F3 hret2_14 hret2_15
      (by rw [hret2_16]; simp only [MachineState.code_setMem]; exact hc2)
    have S4 := drop_v hW hlim (fun _ h => h) B3 S3 hret2_14
    rw [← hc_1, ← hp1 E (hEe trivial)] at S4
  · have hn2 : ¬ m.getMem (regs .x11 + 96#64) = 1#64 := by rw [← hT trivial]; exact hc
    refine hfin _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩ B4 R4 F4 ?_
    unfold chainV part2; simp only [hn2, ↓reduceIte, List.append_nil]; exact S4
  · exact hseg _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ B4 R4 F4 S4 (by rw [← hT trivial]; exact hc)

/-! ## The entry -/

/-- **After the first iterator's copy**: its three copied elements hold `fs1`. -/
theorem after_cpV {m m1 : MachineState} {top ret lo2 hi2 : Word} {regs R : Reg → Word} {fs1 fs2 : List Form}
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 272 ≤ top.toNat)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) (htag : m.getMem (regs .x11) = 1#64)
    (hV : ValC env fs1 fs2 lo2 hi2 regs m) (hB : Base env m top ret regs (pro m top ret regs))
    (d : env.Frame (top + 18446744073709551344#64) (CopyOut R (pro m top ret regs)) (pro m top ret regs) m1)
    (r10 : R .x10 = top + 18446744073709551352#64) (r12 : R .x12 = 88#64)
    (hcp : ∀ k, k < 88 → m1.getByte (top + 18446744073709551352#64 + BitVec.ofNat 64 k) =
      (pro m top ret regs).getByte (regs .x11 + 8#64 + BitVec.ofNat 64 k)) :
    ElemsV fs1 lo2 hi2 m1 top 3 := by
  obtain ⟨-, -, ⟨ha1, ha2⟩, hal, -, -⟩ := hpre
  rw [h2] at ha1
  obtain ⟨hO, -, hh, -⟩ := hV
  obtain ⟨-, hO⟩ := hO htag
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨o112, o120, o128, o136, o144, o152, o160, o168, o176, o248, o256, o264, o272⟩ :=
    offL (top := top) (by omega)
  obtain ⟨hF0, -, -, -⟩ := hB
  have oc : ∀ x : Word, CopyOut R (pro m top ret regs) x → top.toNat - 264 ≤ x.toNat ∧ x.toNat < top.toNat - 176 :=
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
  have hcp' : ∀ k, k < 88 → m1.getByte (top + 18446744073709551352#64 + BitVec.ofNat 64 k) =
      m.getByte (regs .x11 + 8#64 + BitVec.ofNat 64 k) := fun k hk => by
    have ha : top.toNat ≤ (alignToDword (regs .x11 + 8#64 + BitVec.ofNat 64 k)).toNat := by
      have e1 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
      have e2 : (regs .x11 + 8#64 + BitVec.ofNat 64 k).toNat = (regs .x11).toNat + 8 + k := by
        rw [toNat_add_ofNat (by omega), e1]
      rw [toNat_alignToDword, e2]; omega
    rw [hcp k hk]
    unfold MachineState.getByte
    rw [pro_get (by omega) (.inl ha)]
  have cw : ∀ w, w < 11 → m1.getMem (top + 18446744073709551352#64 + BitVec.ofNat 64 (8 * w)) =
      m.getMem (regs .x11 + 8#64 + BitVec.ofNat 64 (8 * w)) := fun w hw =>
    SumFlatT.cp_word (by omega) (by rw [toNat_add_ofNat (by omega)]; omega) (by omega)
      (by rw [toNat_add_ofNat (by omega)]; omega) (by omega) hcp'
  intro i hi
  have eS : el top i = top + 18446744073709551352#64 + BitVec.ofNat 64 (8 * (2 + 3 * i)) := by
    unfold el; apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat (a := top + 18446744073709551368#64) (by omega),
      toNat_add_ofNat (a := top + 18446744073709551352#64) (by omega), o248, o264]; omega
  have eT : regs .x11 + 8#64 + BitVec.ofNat 64 (24 * i + 16) =
      regs .x11 + 8#64 + BitVec.ofNat 64 (8 * (2 + 3 * i)) := by
    rw [show 24 * i + 16 = 8 * (2 + 3 * i) by omega]
  refine FormInKeep.formIn_move (hO i hi) (fun c hc => ?_) fun b _ h2 => k1 b (by omega)
  rw [eS, eT, ← PairFormT.add_split (top + 18446744073709551352#64), ← PairFormT.add_split (regs .x11 + 8#64),
    show 8 * (2 + 3 * i) + 8 * c = 8 * (2 + 3 * i + c) by omega]
  exact cw (2 + 3 * i + c) (by omega)

set_option rv_sym.heap true in
/-- The run, its pre- and postcondition sealed. -/
theorem totalS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needM : Nat} (hnA : 272 + needA ≤ need) (hnM : 272 + needM ≤ need)
    (hcp : MemcpySpecT env p L.memcpy.idx needM) (hadd : FormAddG.SpecG env p L.add.idx needA)
    (hdrop : DropSpecT env p L.partialDrop.idx 0) (fs1 fs2 : List Form) (lo2 hi2 : Word) :
    HoldsT env p i need (PreFS env fs1 fs2 lo2 hi2) (PostFS env fs1 fs2) OutT AbortStop := by
  have hadd' : ∀ lo, HoldsT env p L.add.idx needA
      (fun rs n => APre env rs n ∧ Hide (∃ f os lo2 hi2, Extra env f os lo lo2 hi2 rs n))
      (fun rs n r' n' => APost env rs n r' n' ∧ Hide (∀ f os lo2 hi2, Extra env f os lo lo2 hi2 rs n →
        SelfV env lo (rs .x10) n' (Model.addRust f ⟨os⟩).terms)) FormAddT.OutT AbortStop := hadd
  rv_autoT hp stop [92, 150, 256] with [hL, hnA, hnM] using [hcp, hdrop]
  all_goals
    have hPF : PreF env fs1 fs2 lo2 hi2 regs m := by unfold PreFS at hpre_6; exact hpre_6
    have hP : PreT env regs m := hPF.1
    have hV := hPF.2
    have hlim : env.stackLimit.toNat + 272 ≤ top.toNat := by omega
    have hlay := env.layout
    have htl := hpre_8.top_le
    have hna := hpre_8.nextAddr_ge
    have ha := hP.2.2.1
    have hal := hP.2.2.2.1
    rw [hpre_2] at ha
    unfold StackObj at ha
    have hB0 := pro_ok (ret := ret) (regs := regs) hpre_8 hlim hpre_5 hpre_4
    have hfin := finF (fs1 := fs1) (fs2 := fs2) hp hL hk hpre_8 hpre_7 hlim hP hpre_2
    have hh := hV.2.2.1
    have hidx := hV.2.2.2
    have hl2 := fun htag2 => loop2F (lo2 := lo2) (fs1 := fs1) hp hL hnA hadd' hdrop hk hstop hpre_3 hpre_8 hpre_7
      hP hpre_2 htag2 ((hV.2.1 htag2).1) hh (idx_of hidx).2
    have hseg := seg2F hp hL hdrop hk hpre_8 hpre_7 hlim hP hpre_2 hV hl2
    have hl1 := fun htag1 => loop1F (lo2 := lo2) (fs2 := fs2) hp hL hnA hadd' hdrop hk hstop hpre_3 hpre_8 hpre_7
      hP hpre_2 htag1 ((hV.1 htag1).1) hh (idx_of hidx).1 hseg
  all_goals try (rw [inWindow_iff]; omega)
  all_goals try (rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega)
  all_goals try (rw [toNat_add_ofNat (by omega)]; omega)
  all_goals try omega
  all_goals
    obtain ⟨o112, o120, o128, o136, o144, o152, o160, o168, o176, o248, o256, o264, o272⟩ :=
      offL (top := top) (by omega)
    have e8 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
    have e96 : (regs .x11 + 96#64).toNat = (regs .x11).toNat + 96 := toNat_add_ofNat (by omega)
    have n88 : (88#64 : Word).toNat = 88 := rfl
    have g96 : (pro m top ret regs).getMem (regs .x11 + 96#64) = m.getMem (regs .x11 + 96#64) :=
      pro_get (by omega) (.inl (by rw [e96]; omega))
    have g0 : (pro m top ret regs).getMem (regs .x11) = m.getMem (regs .x11) := pro_get (by omega) (.inl ha.1)
  · have hn1 : ¬ m.getMem (regs .x11) = 1#64 := by
      rw [← g0]; exact ‹¬ (pro m top ret regs).getMem (regs .x11) = 1#64›
    refine hseg _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hB0 zeroR (.inl rfl) ?_ (by rw [← g96]; exact hc)
    unfold part1; simp only [hn1, ↓reduceIte]; exact selfR_zero
  · have hn1 : ¬ m.getMem (regs .x11) = 1#64 := by
      rw [← g0]; exact ‹¬ (pro m top ret regs).getMem (regs .x11) = 1#64›
    have hn2 : ¬ m.getMem (regs .x11 + 96#64) = 1#64 := by rw [← g96]; exact hc
    refine hfin _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩ hB0 zeroR (.inl rfl) ?_
    unfold chainV part1 part2; simp only [hn1, hn2, ↓reduceIte]; exact selfR_zero
  · rw [e8, n88]; omega
  · intro _ b h1 h2
    unfold InRange at h1 h2
    rw [n88, o264] at h1
    rw [n88, e8] at h2
    omega
  · right
    rw [n88, o264]
    refine ⟨.inr ⟨by omega, by omega⟩, ?_, ?_, ?_⟩
    · unfold OffStack; rw [o272, o264]; omega
    · rw [inWindow_iff, e8]; omega
    · unfold OffStack; rw [o272, e8]; omega
  all_goals
    have htag : m.getMem (regs .x11) = 1#64 := by rw [← g0]; exact hc_1
    have hc1 : m1.code = m.code := by rw [hret1_19]; exact hB0.2.2.2
    obtain ⟨B1, E1, j1, e1, hJE, hE3⟩ := after_cp hpre_8 hpre_7 hlim hP hpre_2 htag hB0 hret1_14 rfl rfl
      (fun k hk => hret1_17 k hk) hret1_15 hc1
    have V1 := after_cpV hpre_8 hpre_7 hlim hP hpre_2 htag hV hB0 hret1_14 rfl rfl (fun k hk => hret1_17 k hk)
    have hp1 : part1 fs1 m (regs .x11) = slice fs1 (m.getMem (regs .x11 + 8#64)).toNat
        (m.getMem (regs .x11 + 16#64)).toNat := by
      unfold part1; simp only [htag, ↓reduceIte]
  · have hne : (m1.getMem (top + 18446744073709551352#64)).toNat ≠ (m1.getMem (top + 18446744073709551360#64)).toNat :=
      fun h => hc (BitVec.eq_of_toNat_eq h)
    rw [j1, e1] at hne
    refine hl1 htag ((m.getMem (regs .x11 + 16#64)).toNat - (m.getMem (regs .x11 + 8#64)).toNat - 1) _ _
      ⟨m1.getMem (top + 18446744073709551352#64), m1.getMem (top + 18446744073709551360#64),
        m1.getMem (top + 18446744073709551352#64) <<< 4 + m1.getMem (top + 18446744073709551352#64) <<< 3 +
          (top + 18446744073709551352#64) + 16#64, 0#64, 8#64, 0#64, _,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_,
        zeroR, .inl rfl, B1, E1, g96, e1, by rw [j1], V1, ?_⟩
    · rw [e1]; exact hE3
    · rw [j1, e1]; omega
    · rw [p0 (by rw [j1]; omega) (by omega), o264, j1]; omega
    · rw [j1, slice_self (Nat.le_refl _)]; exact selfR_zero
  all_goals
    obtain ⟨B4, R4, F4⟩ := drop_ok hpre_8 hlim (fun _ h => h) B1 zeroR (.inl rfl) hret2_14 hret2_15
      (by rw [hret2_16]; exact hc1)
    have hse : m.getMem (regs .x11 + 8#64) = m.getMem (regs .x11 + 16#64) := by
      rw [← j1, ← e1]; exact hc_2
    have hz : part1 fs1 m (regs .x11) = [] := by rw [hp1, hse, slice_self (Nat.le_refl _)]
  · have hn2 : ¬ m.getMem (regs .x11 + 96#64) = 1#64 := by rw [← g96]; exact hc
    refine hfin _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩ B4 R4 F4 ?_
    unfold chainV part2; simp only [hz, hn2, ↓reduceIte]; exact selfR_zero
  · refine hseg _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ B4 R4 F4 ?_ (by rw [← g96]; exact hc)
    rw [hz]; exact selfR_zero

/-- **The sum over `array::IntoIter<Form, 3>.chain(array::IntoIter<Form, 2>)` computes `Model.formSumRust`** of the
    two alive ranges, with 272 bytes of stack beyond its callees'. -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needM : Nat} (hnA : 272 + needA ≤ need) (hnM : 272 + needM ≤ need)
    (hcp : MemcpySpecT env p L.memcpy.idx needM) (hadd : FormAddF.SpecF env p L.add.idx needA)
    (hdrop : DropSpecT env p L.partialDrop.idx 0) : SpecF env p i need := fun fs1 fs2 lo2 hi2 =>
  Isa.TContract.mono (totalS env p i L hp hL hnA hnM hcp (FormAddG.specG_of hadd) hdrop fs1 fs2 lo2 hi2)
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, by unfold PreFS; exact hP, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hP⟩, hc⟩ => ⟨⟨ha, hf, hs, by unfold PostFS at hP; exact hP⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Layout.SumChainF

/-- info: 'Rv64mc.Proof.Layout.SumChainF.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.SumChainF.totalF
