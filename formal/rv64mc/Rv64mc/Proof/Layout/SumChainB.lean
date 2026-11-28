/-
  Rv64mc.Proof.Layout.SumChainB

  `<Form>::sum` over `array::IntoIter<Form, 3>.chain(array::IntoIter<Form, 2>)` (203) never aborts where the heap at
  entry holds `chainBudget`, `listBudget` of the `Form`s summed (`chainV`): each `add`'s `asBudget` at the running
  sum. Its functional contract (`SumChainF.SpecF`) with no stopping set, under `PreB`. The two loops and the segment
  between them are `SumChainF`'s, their invariants with `NEXT` at most the budget of the `Form`s summed so far past
  the entry's (`LInv1B`, `LInv2B`); `add` through its no-abort contract with its ghosts chosen by the state
  (`FormAddGB`), `memcpy` and `partial_drop` keeping `NEXT` (`SumFlatB.MemcpyN`, `DropN`).

  ## Main definitions

  * `DropN`, `chainBudget`, `PreB`, `PreBS`, `SpecB`, `LInv2B`, `LInv1B`

  ## Main results

  * `slice_prefix`, `loop2B`, `seg2B`, `loop1B`, `totalS`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.SumChainF
import Rv64mc.Proof.Layout.SumFlatB

namespace Rv64mc.Proof.Layout.SumChainB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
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
open Rv64mc.Proof.Layout.SumChainF (slice ValC part1 part2 chainV PreF PostF PostFS slice_self slice_succ sum_succ
  idx_of finF store_v drop_v ElemsV ex_at elemsV_add after_cp2V after_cpV)
open Rv64mc.Proof.Layout.SumFlatB (listBudget listBudget_snoc listBudget_le_append MemcpyN)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.AddScaledF (Hide hide_iff)
open Rv64mc.Proof.Layout.AddScaledBudgetB (asBudget)
open Rv64mc.Proof.Layout.FormAddG (Extra)
open Rv64mc.Gen.Verifier.Layout.Form.SumChainIntoIterFormN3IntoIterFormN2 (Link tmpl)
open LeanVM.Protocol.Verifier (Form)

variable {env : Env}

/-! ## The budget -/

/-- The elements before `J` of an alive range are a prefix of those before `e`. -/
theorem slice_prefix {fs : List Form} {s J e : Nat} (hs : s ≤ J) (h : J ≤ e) :
    ∃ r, slice fs s e = slice fs s J ++ r := by
  induction e, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ e hJe ih =>
    obtain ⟨r, hr⟩ := ih
    rcases Nat.lt_or_ge e fs.length with he | he
    · exact ⟨r ++ [fs.getD e {}], by rw [slice_succ (by omega) he, hr, List.append_assoc]⟩
    · refine ⟨r, ?_⟩
      unfold SumChainF.slice at hr ⊢
      rw [List.take_of_length_le (by omega)]
      rw [List.take_of_length_le (by omega)] at hr
      exact hr

/-- `partial_drop` keeping `NEXT`. -/
def DropN (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun _ _ => True) (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

/-- **The sum's heap**: the budget of the `Form`s summed. -/
def chainBudget (fs1 fs2 : List Form) (regs : Reg → Word) (m : MachineState) : Nat :=
  listBudget (chainV fs1 fs2 m (regs .x11))

/-- **The precondition with no abort**: `PreF`, and the heap at entry holding `chainBudget fs1 fs2`. -/
def PreB (env : Env) (fs1 fs2 : List Form) (lo2 hi2 : Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreF env fs1 fs2 lo2 hi2 regs m ∧ Fits env (chainBudget fs1 fs2) regs m

@[irreducible] def PreBS (env : Env) (fs1 fs2 : List Form) (lo2 hi2 : Word) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreB env fs1 fs2 lo2 hi2 regs m

/-- **The sum over the chained iterators with no abort**, computing `formSumRust`. -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fs1 fs2 lo2 hi2, HoldsT env p i need (PreB env fs1 fs2 lo2 hi2) (PostF env fs1 fs2) OutT

/-! ## The second loop -/

/-- **The second loop's invariant with no abort**: `LInv2F`'s, `NEXT` at most the budget of the first iterator's part
    and the elements before `J` past the entry's. -/
def LInv2B (env : Env) (m : MachineState) (fs1 fs2 : List Form) (lo2 hi2 top ret : Word) (regs : Reg → Word)
    (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ J E P c q l, Regs2 top regs R J E P c q l ∧ E.toNat ≤ 2 ∧ k + 1 + J.toNat = E.toNat ∧
    P.toNat = top.toNat - 248 + 24 * J.toNat ∧ FormR env M c q l ∧
    FreshR c q (env.next m).toNat (env.next M).toNat ∧ Base env m top ret regs M ∧ Elems env m M top 2 ∧
    E = m.getMem (regs .x11 + 112#64) ∧ (m.getMem (regs .x11 + 104#64)).toNat ≤ J.toNat ∧
    ElemsV fs2 lo2 hi2 M top 2 ∧ SelfR env (env.next m) M c q l
      (Model.formSumRust (part1 fs1 m (regs .x11) ++ slice fs2 (m.getMem (regs .x11 + 104#64)).toNat J.toNat)).terms ∧
    (env.next M).toNat ≤
      (env.next m).toNat +
        listBudget (part1 fs1 m (regs .x11) ++ slice fs2 (m.getMem (regs .x11 + 104#64)).toNat J.toNat)

set_option rv_sym.heap true in
/-- **The second loop with no abort**, an element a pass, from its head (instruction 100) to the exit. -/
theorem loop2B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA : Nat} (hnA : 272 + needA ≤ need)
    (hadd : FormAddGB.SpecGB env p L.add.idx needA) (hdrop : DropN env p L.partialDrop.idx 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {fs1 fs2 : List Form} {lo2 hi2 : Word}
    (hk : ∀ r' m', HoldsT.post env (PostFS env fs1 fs2) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) (htag : m.getMem (regs .x11 + 96#64) = 1#64)
    (hlen : fs2.length = 2) (hh : hi2.toNat ≤ (env.next m).toNat)
    (hidx : ∀ j, j < fs2.length → ∀ t ∈ (fs2.getD j {}).terms, ∀ i ∈ t.1, i < 2 ^ 64)
    (hfit : (env.next m).toNat + listBudget (chainV fs1 fs2 m (regs .x11)) ≤ env.heapEnd.toNat) :
    ∀ k R M, LInv2B env m fs1 fs2 lo2 hi2 top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩ := by
  have hadd' : HoldsT env p L.add.idx needA
      (fun rs n => APre env rs n ∧
        Hide (∃ f os lo2 hi2, Extra env f os (env.next m) lo2 hi2 rs n ∧ Fits env (fun _ _ => asBudget f os) rs n))
      (fun rs n r' n' => APost env rs n r' n' ∧ Hide (∀ f os lo2 hi2, Extra env f os (env.next m) lo2 hi2 rs n →
        SelfV env (env.next m) (rs .x10) n' (Model.addRust f ⟨os⟩).terms ∧
          (env.next n').toNat ≤ (env.next n).toNat + asBudget f os)) FormAddT.OutT :=
    hadd (env.next m)
  have hlim : env.stackLimit.toNat + 272 ≤ top.toNat := by omega
  have hfin := finF (fs1 := fs1) (fs2 := fs2) hp hL hk hW h16 hlim hpre h2
  refine Total.loop (I := rvIsa) (LInv2B env m fs1 fs2 lo2 hi2 top ret regs) fun k R M hI ih => ?_
  obtain ⟨J, E, P, c, q, l, hR, hE, hkJ, hP, hFR, hf, hB, hEl, hEe, hsJ, hEV, hS, hNB⟩ := hI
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
  have hle1 : listBudget (part1 fs1 m (regs .x11) ++ slice fs2 (m.getMem (regs .x11 + 104#64)).toNat (J.toNat + 1)) ≤
      listBudget (chainV fs1 fs2 m (regs .x11)) := by
    obtain ⟨r, hr⟩ := slice_prefix (fs := fs2) (show (m.getMem (regs .x11 + 104#64)).toNat ≤ J.toNat + 1 by omega)
      (show J.toNat + 1 ≤ E.toNat by omega)
    rw [hcv E hEe, hr, ← List.append_assoc]; exact listBudget_le_append _ _
  have hst : listBudget (part1 fs1 m (regs .x11) ++ slice fs2 (m.getMem (regs .x11 + 104#64)).toNat (J.toNat + 1)) =
      listBudget (part1 fs1 m (regs .x11) ++ slice fs2 (m.getMem (regs .x11 + 104#64)).toNat J.toNat) +
        asBudget (Model.formSumRust (part1 fs1 m (regs .x11) ++ slice fs2 (m.getMem (regs .x11 + 104#64)).toNat
          J.toNat)) (fs2.getD J.toNat {}).terms := by
    rw [slice_succ hsJ (by omega), ← List.append_assoc, listBudget_snoc]
  have nC : env.next (ch M top P c q l) = env.next M := ch_get (by omega) (.inl (by have := hW.nextAddr_ge; omega))
  replace hB : True → Base env m top ret regs M := fun _ => hB
  replace hEl : True → Elems env m M top 2 := fun _ => hEl
  replace hFR : True → FormR env M c q l := fun _ => hFR
  replace hOE : True → ElE env m M (el top J.toNat) := fun _ => hOE
  replace hEV : True → ElemsV fs2 lo2 hi2 M top 2 := fun _ => hEV
  replace hS : True → SelfR env (env.next m) M c q l (Model.formSumRust (part1 fs1 m (regs .x11) ++
      slice fs2 (m.getMem (regs .x11 + 104#64)).toNat J.toNat)).terms := fun _ => hS
  rv_introT hR
  rv_symT hp stop [256] with [hL, hnA] using [hadd', hdrop]
  all_goals have hJ1 : (J + 1#64).toNat = J.toNat + 1 := toNat_add_ofNat (by omega)
  · exact hP8
  · exact hP16
  · have := (hB trivial).2.2.1
    obtain ⟨o112, o120, o128, o136, o144, o152, -⟩ := offL (top := top) (by omega)
    repeat (first | exact this | refine Env.static_setMem_stack ?_ (by omega))
  · unfold APre
    exact pre_add hW h16 hlim (hB trivial) (hFR trivial) hf hJ (by omega) (hOE trivial) he _ rfl rfl rfl rfl rfl
  · refine hide_iff.2 ⟨_, (fs2.getD J.toNat {}).terms, lo2, hi2, ex_at hW hlim (hB trivial) hf (hS trivial)
      (by omega) (hEV trivial J.toNat hJ) he hh (hidx _ (by omega)) _ ?_ ?_ ?_, ?_⟩
    any_goals rfl
    unfold Fits
    beta_reduce
    have nC' := nC
    unfold ch at nC'
    rw [nC']
    omega
  all_goals
    have hc2 : m1.code = m.code := by
      rw [hret1_18]; simp only [MachineState.code_setMem]; exact (hB trivial).2.2.2
    obtain ⟨B2, E2, R2, F2⟩ := post_add (P := P) hW hlim (by omega) (hB trivial) (hEl trivial) hf hret1_14 hret1_16
      rfl rfl rfl hret1_15 hc2
    obtain ⟨W, N1⟩ := (hide_iff.1 hret1_17) _ _ _ _ (ex_at hW hlim (hB trivial) hf (hS trivial) (by omega)
        (hEV trivial J.toNat hJ) he hh (hidx _ (by omega)) _ rfl rfl rfl)
    have S2 := FormRegF.SelfR.of_selfV W
    rw [StateDerivedT.add_add (d := 18446744073709551448#64) rfl,
      StateDerivedT.add_add (d := 18446744073709551456#64) rfl, ← sum_succ hsJ (by omega), ← hJ1] at S2
    have EV2 := elemsV_add (by omega) hW hlim (hB trivial) hf hh (hEV trivial) hret1_14 rfl rfl
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨J + 1#64, E, P + 24#64, _, _, _,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hE, ?_, ?_, R2, F2, B2, E2, hEe, by rw [hJ1]; omega, EV2, S2,
      ?_⟩
    · rw [hJ1]; omega
    · rw [toNat_add_ofNat (by omega), hP]; omega
    · rw [hJ1, hst]; omega
  · have c264 := (offL (top := top) (by omega)).2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨B3, R3, F3⟩ := store_ok (x := top + 18446744073709551352#64) (v := E) hW hlim
      (by rw [c264]; omega) (by rw [c264]; omega) B2 R2 F2
    have S3 := store_v (x := top + 18446744073709551352#64) (v := E) hW hlim (by rw [c264]; omega) B2 S2
    obtain ⟨B4, R4, F4⟩ := drop_ok hW hlim (fun _ h => h) B3 R3 F3 hret2_14 hret2_15
      (by rw [hret2_17]; simp only [MachineState.code_setMem]; exact hc2)
    have S4 := drop_v hW hlim (fun _ h => h) B3 S3 hret2_14
    refine hfin _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩ B4 R4 F4 ?_
    rw [hcv E hEe, hc]; exact S4


set_option rv_sym.heap true in
/-- **Between the loops with no abort** (instruction 75): `SumChainF.seg2F` with `NEXT` bounded by the first
    iterator's part's budget. -/
theorem seg2B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hdrop : DropN env p L.partialDrop.idx 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {fs1 fs2 : List Form} {lo2 hi2 : Word}
    (hk : ∀ r' m', HoldsT.post env (PostFS env fs1 fs2) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 272 ≤ top.toNat)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) (hV : ValC env fs1 fs2 lo2 hi2 regs m)
    (hloop : m.getMem (regs .x11 + 96#64) = 1#64 → ∀ k R M, LInv2B env m fs1 fs2 lo2 hi2 top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M c q l, Kept2 top regs R c q l → Base env m top ret regs M → FormR env M c q l →
      FreshR c q (env.next m).toNat (env.next M).toNat →
      SelfR env (env.next m) M c q l (Model.formSumRust (part1 fs1 m (regs .x11))).terms →
      (env.next M).toNat ≤ (env.next m).toNat + listBudget (part1 fs1 m (regs .x11)) →
      m.getMem (regs .x11 + 96#64) = 1#64 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 150, ret, top⟩ :: rest, R, M⟩ := by
  intro R M c q l hK hB hFR hf hS hNB htag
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
  have N1 : (env.next (cp2 M top (regs .x11))).toNat ≤ (env.next m).toNat + listBudget (part1 fs1 m (regs .x11)) := by
    obtain ⟨c232, c224, c216, c208, c264, c256, c248, c240⟩ := offC (top := top) (by omega)
    have kC : ∀ x : Word, x.toNat < top.toNat - 264 → (cp2 M top (regs .x11)).getMem x = M.getMem x :=
      fun x hx => by unfold cp2; repeat rw [get_ne (by omega)]
    have nC : env.next (cp2 M top (regs .x11)) = env.next M := kC _ (by have := hW.nextAddr_ge; omega)
    rw [nC]; exact hNB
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
  replace N1 : True → (env.next (cp2 M top (regs .x11))).toNat ≤ (env.next m).toNat +
      listBudget (part1 fs1 m (regs .x11)) := fun _ => N1
  replace S1 : True → SelfR env (env.next m) (cp2 M top (regs .x11)) c q l
      (Model.formSumRust (part1 fs1 m (regs .x11))).terms := fun _ => S1
  rv_introT hK
  rv_symT hp stop [200, 256] with [hL] using [hdrop]
  · exact (B1 trivial).2.2.1
  · exact (hB trivial).1.2.1
  · obtain ⟨B4, R4, F4⟩ := drop_ok hW hlim (fun _ h => h) (B1 trivial) (R1 trivial) F1 hret1_14 hret1_15
      (by rw [hret1_17]; exact hc1)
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
        k112 trivial, by rw [k104 trivial], V1 trivial, ?_, ?_⟩
    · rw [p0 (by omega) (by omega), c264]; omega
    · rw [← k104 trivial, slice_self (Nat.le_refl _), List.append_nil]; exact S1 trivial
    · rw [← k104 trivial, slice_self (Nat.le_refl _), List.append_nil]; exact N1 trivial



/-! ## The first loop -/

/-- **The first loop's invariant with no abort**: `LInv1F`'s, `NEXT` at most the budget of the elements before `J`
    past the entry's. -/
def LInv1B (env : Env) (m : MachineState) (fs1 : List Form) (lo2 hi2 top ret : Word) (regs : Reg → Word)
    (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ J E P c q l T, Regs1 top regs R J E P c q l T ∧ E.toNat ≤ 3 ∧ k + 1 + J.toNat = E.toNat ∧
    P.toNat = top.toNat - 248 + 24 * J.toNat ∧ FormR env M c q l ∧
    FreshR c q (env.next m).toNat (env.next M).toNat ∧ Base env m top ret regs M ∧ Elems env m M top 3 ∧
    T = m.getMem (regs .x11 + 96#64) ∧ E = m.getMem (regs .x11 + 16#64) ∧
    (m.getMem (regs .x11 + 8#64)).toNat ≤ J.toNat ∧ ElemsV fs1 lo2 hi2 M top 3 ∧
    SelfR env (env.next m) M c q l (Model.formSumRust (slice fs1 (m.getMem (regs .x11 + 8#64)).toNat J.toNat)).terms ∧
    (env.next M).toNat ≤ (env.next m).toNat + listBudget (slice fs1 (m.getMem (regs .x11 + 8#64)).toNat J.toNat)

set_option rv_sym.heap true in
/-- **The first loop with no abort**, an element a pass, from its head (instruction 46) to the drop and the second
    iterator or the exit. -/
theorem loop1B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA : Nat} (hnA : 272 + needA ≤ need)
    (hadd : FormAddGB.SpecGB env p L.add.idx needA) (hdrop : DropN env p L.partialDrop.idx 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {fs1 fs2 : List Form} {lo2 hi2 : Word}
    (hk : ∀ r' m', HoldsT.post env (PostFS env fs1 fs2) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) (htag : m.getMem (regs .x11) = 1#64)
    (hlen : fs1.length = 3) (hh : hi2.toNat ≤ (env.next m).toNat)
    (hidx : ∀ j, j < fs1.length → ∀ t ∈ (fs1.getD j {}).terms, ∀ i ∈ t.1, i < 2 ^ 64)
    (hseg : ∀ R M c q l, Kept2 top regs R c q l → Base env m top ret regs M → FormR env M c q l →
      FreshR c q (env.next m).toNat (env.next M).toNat →
      SelfR env (env.next m) M c q l (Model.formSumRust (part1 fs1 m (regs .x11))).terms →
      (env.next M).toNat ≤ (env.next m).toNat + listBudget (part1 fs1 m (regs .x11)) →
      m.getMem (regs .x11 + 96#64) = 1#64 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 150, ret, top⟩ :: rest, R, M⟩)
    (hfit : (env.next m).toNat + listBudget (chainV fs1 fs2 m (regs .x11)) ≤ env.heapEnd.toNat) :
    ∀ k R M, LInv1B env m fs1 lo2 hi2 top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 92, ret, top⟩ :: rest, R, M⟩ := by
  have hadd' : HoldsT env p L.add.idx needA
      (fun rs n => APre env rs n ∧
        Hide (∃ f os lo2 hi2, Extra env f os (env.next m) lo2 hi2 rs n ∧ Fits env (fun _ _ => asBudget f os) rs n))
      (fun rs n r' n' => APost env rs n r' n' ∧ Hide (∀ f os lo2 hi2, Extra env f os (env.next m) lo2 hi2 rs n →
        SelfV env (env.next m) (rs .x10) n' (Model.addRust f ⟨os⟩).terms ∧
          (env.next n').toNat ≤ (env.next n).toNat + asBudget f os)) FormAddT.OutT :=
    hadd (env.next m)
  have hlim : env.stackLimit.toNat + 272 ≤ top.toNat := by omega
  have hfin := finF (fs1 := fs1) (fs2 := fs2) hp hL hk hW h16 hlim hpre h2
  refine Total.loop (I := rvIsa) (LInv1B env m fs1 lo2 hi2 top ret regs) fun k R M hI ih => ?_
  obtain ⟨J, E, P, c, q, l, T, hR, hE, hkJ, hP, hFR, hf, hB, hEl, hT, hEe, hsJ, hEV, hS, hNB⟩ := hI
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
  have hle1 : listBudget (slice fs1 (m.getMem (regs .x11 + 8#64)).toNat (J.toNat + 1)) ≤
      listBudget (chainV fs1 fs2 m (regs .x11)) := by
    obtain ⟨r, hr⟩ := slice_prefix (fs := fs1) (show (m.getMem (regs .x11 + 8#64)).toNat ≤ J.toNat + 1 by omega)
      (show J.toNat + 1 ≤ E.toNat by omega)
    unfold chainV
    rw [hp1 E hEe, hr, List.append_assoc]; exact listBudget_le_append _ _
  have hst : listBudget (slice fs1 (m.getMem (regs .x11 + 8#64)).toNat (J.toNat + 1)) =
      listBudget (slice fs1 (m.getMem (regs .x11 + 8#64)).toNat J.toNat) +
        asBudget (Model.formSumRust ([] ++ slice fs1 (m.getMem (regs .x11 + 8#64)).toNat J.toNat))
          (fs1.getD J.toNat {}).terms := by
    rw [slice_succ hsJ (by omega), listBudget_snoc, List.nil_append]
  have nC : env.next (ch M top P c q l) = env.next M := ch_get (by omega) (.inl (by have := hW.nextAddr_ge; omega))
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
  rv_symT hp stop [150, 256] with [hL, hnA] using [hadd', hdrop]
  all_goals have hJ1 : (J + 1#64).toNat = J.toNat + 1 := toNat_add_ofNat (by omega)
  · exact hP8
  · exact hP16
  · have := (hB trivial).2.2.1
    obtain ⟨o112, o120, o128, o136, o144, o152, -⟩ := offL (top := top) (by omega)
    repeat (first | exact this | refine Env.static_setMem_stack ?_ (by omega))
  · unfold APre
    exact pre_add hW h16 hlim (hB trivial) (hFR trivial) hf hJ (by omega) (hOE trivial) he _ rfl rfl rfl rfl rfl
  · refine hide_iff.2 ⟨_, (fs1.getD J.toNat {}).terms, lo2, hi2, ex_at hW hlim (hB trivial) hf (hS trivial)
      hJ (hEV trivial J.toNat hJ) he hh (hidx _ (by omega)) _ ?_ ?_ ?_, ?_⟩
    any_goals rfl
    unfold Fits
    beta_reduce
    have nC' := nC
    unfold ch at nC'
    rw [nC']
    rw [List.nil_append] at hst
    omega
  all_goals
    have hc2 : m1.code = m.code := by
      rw [hret1_18]; simp only [MachineState.code_setMem]; exact (hB trivial).2.2.2
    obtain ⟨B2, E2, R2, F2⟩ := post_add (P := P) hW hlim (by omega) (hB trivial) (hEl trivial) hf hret1_14 hret1_16
      rfl rfl rfl hret1_15 hc2
    obtain ⟨W, N1⟩ := (hide_iff.1 hret1_17) _ _ _ _ (ex_at (A := Model.formSumRust
        ([] ++ slice fs1 (m.getMem (regs .x11 + 8#64)).toNat J.toNat)) hW hlim (hB trivial) hf (hS trivial) hJ
        (hEV trivial J.toNat hJ) he hh (hidx _ (by omega)) _ rfl rfl rfl)
    have S2 := FormRegF.SelfR.of_selfV W
    rw [StateDerivedT.add_add (d := 18446744073709551448#64) rfl,
      StateDerivedT.add_add (d := 18446744073709551456#64) rfl, ← sum_succ hsJ (by omega), ← hJ1,
      List.nil_append] at S2
    have EV2 := elemsV_add (by omega) hW hlim (hB trivial) hf hh (hEV trivial) hret1_14 rfl rfl
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨J + 1#64, E, P + 24#64, _, _, _, T,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hE, ?_, ?_, R2, F2, B2, E2, hT trivial,
      hEe trivial, by rw [hJ1]; omega, EV2, S2, ?_⟩
    · rw [hJ1]; omega
    · rw [toNat_add_ofNat (by omega), hP]; omega
    · rw [hJ1, hst]; omega
  all_goals
    have c264 := (offL (top := top) (by omega)).2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨B3, R3, F3⟩ := store_ok (x := top + 18446744073709551352#64) (v := E) hW hlim
      (by rw [c264]; omega) (by rw [c264]; omega) B2 R2 F2
    have S3 := store_v (x := top + 18446744073709551352#64) (v := E) hW hlim (by rw [c264]; omega) B2 S2
    obtain ⟨B4, R4, F4⟩ := drop_ok hW hlim (fun _ h => h) B3 R3 F3 hret2_14 hret2_15
      (by rw [hret2_17]; simp only [MachineState.code_setMem]; exact hc2)
    have S4 := drop_v hW hlim (fun _ h => h) B3 S3 hret2_14
    rw [← hc_1, ← hp1 E (hEe trivial)] at S4
  · have hn2 : ¬ m.getMem (regs .x11 + 96#64) = 1#64 := by rw [← hT trivial]; exact hc
    refine hfin _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩ B4 R4 F4 ?_
    unfold chainV part2; simp only [hn2, ↓reduceIte, List.append_nil]; exact S4
  · have N4 : (env.next m2).toNat ≤ (env.next m).toNat + listBudget (part1 fs1 m (regs .x11)) := by
      have := hret2_16
      have nC2 := congrArg BitVec.toNat nC
      rw [hp1 E (hEe trivial), hc_1, hJ1, hst]
      omega
    exact hseg _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ B4 R4 F4 S4 N4 (by rw [← hT trivial]; exact hc)


/-! ## The entry -/

set_option rv_sym.heap true in
/-- The run, its pre- and postcondition sealed. -/
theorem totalS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needM : Nat} (hnA : 272 + needA ≤ need) (hnM : 272 + needM ≤ need)
    (hcp : MemcpyN env p L.memcpy.idx needM) (hadd : FormAddGB.SpecGB env p L.add.idx needA)
    (hdrop : DropN env p L.partialDrop.idx 0) (fs1 fs2 : List Form) (lo2 hi2 : Word) :
    HoldsT env p i need (PreBS env fs1 fs2 lo2 hi2) (PostFS env fs1 fs2) OutT := by
  rv_autoT hp stop [92, 150, 256] with [hL, hnA, hnM] using [hcp, hdrop]
  all_goals
    have hPB : PreB env fs1 fs2 lo2 hi2 regs m := by unfold PreBS at hpre_6; exact hpre_6
    have hPF : PreF env fs1 fs2 lo2 hi2 regs m := hPB.1
    have hfit : (env.next m).toNat + listBudget (chainV fs1 fs2 m (regs .x11)) ≤ env.heapEnd.toNat := hPB.2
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
    have hl2 := fun htag2 => loop2B (lo2 := lo2) (fs1 := fs1) hp hL hnA hadd hdrop hk hpre_3 hpre_8 hpre_7
      hP hpre_2 htag2 ((hV.2.1 htag2).1) hh (idx_of hidx).2 hfit
    have hseg := seg2B hp hL hdrop hk hpre_8 hpre_7 hlim hP hpre_2 hV hl2
    have hl1 := fun htag1 => loop1B (lo2 := lo2) (fs2 := fs2) hp hL hnA hadd hdrop hk hpre_3 hpre_8 hpre_7
      hP hpre_2 htag1 ((hV.1 htag1).1) hh (idx_of hidx).1 hseg hfit
    have hpn : env.next (pro m top ret regs) = env.next m := pro_get (by omega) (.inr (by omega))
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
    have hz : part1 fs1 m (regs .x11) = [] := by unfold part1; simp only [hn1, ↓reduceIte]
    refine hseg _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hB0 zeroR (.inl rfl) ?_ ?_ (by rw [← g96]; exact hc)
    · rw [hz]; exact selfR_zero
    · have hpn' := hpn
      unfold pro at hpn'
      rw [hz, hpn']; simp [listBudget]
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
    have hc1 : m1.code = m.code := by rw [hret1_20]; exact hB0.2.2.2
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
        zeroR, .inl rfl, B1, E1, g96, e1, by rw [j1], V1, ?_, ?_⟩
    · rw [e1]; exact hE3
    · rw [j1, e1]; omega
    · rw [p0 (by rw [j1]; omega) (by omega), o264, j1]; omega
    · rw [j1, slice_self (Nat.le_refl _)]; exact selfR_zero
    · rw [j1, slice_self (Nat.le_refl _)]
      have := hret1_19
      simp only [listBudget, List.length_nil, List.range_zero, List.map_nil, List.sum_nil, Nat.add_zero]
      omega
  all_goals
    obtain ⟨B4, R4, F4⟩ := drop_ok hpre_8 hlim (fun _ h => h) B1 zeroR (.inl rfl) hret2_14 hret2_15
      (by rw [hret2_17]; exact hc1)
    have hse : m.getMem (regs .x11 + 8#64) = m.getMem (regs .x11 + 16#64) := by
      rw [← j1, ← e1]; exact hc_2
    have hz : part1 fs1 m (regs .x11) = [] := by rw [hp1, hse, slice_self (Nat.le_refl _)]
  · have hn2 : ¬ m.getMem (regs .x11 + 96#64) = 1#64 := by rw [← g96]; exact hc
    refine hfin _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩ B4 R4 F4 ?_
    unfold chainV part2; simp only [hz, hn2, ↓reduceIte]; exact selfR_zero
  · refine hseg _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ B4 R4 F4 ?_ ?_ (by rw [← g96]; exact hc)
    · rw [hz]; exact selfR_zero
    · have := hret1_19
      have := hret2_16
      rw [hz]; simp only [listBudget, List.length_nil, List.range_zero, List.map_nil, List.sum_nil, Nat.add_zero]
      omega

/-- **The sum over the chained iterators with no abort**, with 272 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needM : Nat} (hnA : 272 + needA ≤ need) (hnM : 272 + needM ≤ need)
    (hcp : MemcpyN env p L.memcpy.idx needM) (hadd : FormAddGB.SpecGB env p L.add.idx needA)
    (hdrop : DropN env p L.partialDrop.idx 0) : SpecB env p i need := fun fs1 fs2 lo2 hi2 =>
  Isa.TContract.mono (totalS env p i L hp hL hnA hnM hcp hadd hdrop fs1 fs2 lo2 hi2)
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, by unfold PreBS; exact hP, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hP⟩, hc⟩ => ⟨⟨ha, hf, hs, by unfold PostFS at hP; exact hP⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- `PreB` at the heap end `hE = NEXT + chainBudget`: the chain and `sret` on the stack; the values read `NEXT`. -/
theorem preB_lower {fs1 fs2 : List Form} {lo2 hi2 : Word} {need : Nat} {ret top : Word} {regs : Reg → Word}
    {m : MachineState} {hE : Word} (h : HoldsT.pre env need (PreB env fs1 fs2 lo2 hi2) ret top regs m)
    (hle : (env.next m).toNat + chainBudget fs1 fs2 regs m = hE.toNat) :
    PreB (env.lowerHeap hE) fs1 fs2 lo2 hi2 regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hpre, hV⟩, hf⟩, -⟩, -⟩ := h
  have hf' : (env.next m).toNat + chainBudget fs1 fs2 regs m ≤ env.heapEnd.toNat := hf
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpre
  have h3' := h3
  unfold StackObj at h3'
  rw [ht] at h3'
  have hit : ∀ a : Word, ∀ n, (regs .x11).toNat ≤ a.toNat → a.toNat + 24 * n ≤ (regs .x11).toNat + 168 →
      SumChainPartsT.IterF env m a n → SumChainPartsT.IterF (env.lowerHeap hE) m a n :=
    fun a n ha1 ha2 ⟨g1, g2, g3⟩ => ⟨g1, g2, fun j hj => AddScaledLowerB.formT_lower (g3 j hj) (.inr ?_) hn (by omega)⟩
  · refine ⟨⟨⟨h1, h2, h3, h4, fun t => hit _ 3 ?_ ?_ (h5 t), fun t => hit _ 2 ?_ ?_ (h6 t)⟩, hV⟩, ?_⟩
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · unfold Fits
      rw [Env.lowerHeap_heapEnd hhE]
      exact Nat.le_of_eq hle
  · rw [toNat_add_ofNat (by omega)]
    omega

/-- **The sum's heap use**: `NEXT` at most `chainBudget fs1 fs2` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) (fs1 fs2 : List Form) (lo2 hi2 : Word) :
    HoldsT env p i need (PreB env fs1 fs2 lo2 hi2)
      (fun regs m r' m' => PostF env fs1 fs2 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + chainBudget fs1 fs2 regs m) OutT :=
  HoldsT.within (Pre := fun e => PreB e fs1 fs2 lo2 hi2) (Post' := fun hE => PostF (env.lowerHeap hE) fs1 fs2)
    (B := chainBudget fs1 fs2) (h fs1 fs2 lo2 hi2) (fun hE => hl hE fs1 fs2 lo2 hi2)
    fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.SumChainB

/-- info: 'Rv64mc.Proof.Layout.SumChainB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.SumChainB.total
