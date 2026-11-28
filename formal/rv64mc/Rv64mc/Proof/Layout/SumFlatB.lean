/-
  Rv64mc.Proof.Layout.SumFlatB

  `<Form>::sum` over `Option<[Option<Form>; 3]>::into_iter().flatten()` (211) never aborts where the heap at entry
  holds `listBudget` of the `Form`s summed (`flatV`): each `add`'s `asBudget` at the running sum. Its functional
  contract (`SumFlatF.SpecF`) with no stopping set, under `PreB`. The loop is `SumFlatF.loopF`'s, its invariant `LInvB`
  `LInvF`'s with `NEXT` at most the budget of the present elements before the cursor past the entry's; `add` through
  its no-abort contract with its ghosts chosen by the state (`FormAddGB`), `memcpy` keeping `NEXT`.

  ## Main definitions

  * `listBudget`, `flatBudget`, `MemcpyN`, `PreB`, `PreBS`, `SpecB`, `LInvB`

  ## Main results

  * `listBudget_snoc`, `listBudget_le_append`, `present_prefix`, `loopB`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.SumFlatF
import Rv64mc.Proof.Layout.FormAddGB
import Rv64mc.Proof.Layout.AddScaledLowerB

namespace Rv64mc.Proof.Layout.SumFlatB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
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
open Rv64mc.Proof.Layout.SumFlatF (present ValF flatV PreF PostF PostFS present_self present_succ mem_of_getD skip_v
  add_v finF ElemsV ex_at elemsV_add after_cpV)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.AddScaledF (Hide hide_iff)
open Rv64mc.Proof.Layout.AddScaledBudgetB (asBudget)
open Rv64mc.Proof.Layout.FormAddG (Extra)
open Rv64mc.Gen.Verifier.Layout.Form.SumFlattenIntoIterOptionFormN3 (Link tmpl)
open LeanVM.Protocol.Verifier (Form)

variable {env : Env}

/-! ## The budget -/

/-- **The heap of a sum of `Fs`**: each `add`'s budget at the running sum. -/
def listBudget (Fs : List Form) : Nat :=
  ((List.range Fs.length).map fun n => asBudget (Model.formSumRust (Fs.take n)) (Fs.getD n {}).terms).sum

theorem listBudget_snoc (l : List Form) (f : Form) :
    listBudget (l ++ [f]) = listBudget l + asBudget (Model.formSumRust l) f.terms := by
  unfold listBudget
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append, List.sum_append]
  congr 1
  · congr 1
    refine List.map_congr_left fun n hn => ?_
    rw [List.mem_range] at hn
    rw [List.take_append_of_le_length (by omega), List.getD_append _ _ _ _ hn]
  · simp

theorem listBudget_le_append (l r : List Form) : listBudget l ≤ listBudget (l ++ r) := by
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton r x ih => rw [← List.append_assoc, listBudget_snoc]; omega

/-- The present elements before `J` are a prefix of those before `e`. -/
theorem present_prefix {os : List (Option Form)} {s J e : Nat} (hs : s ≤ J) (h : J ≤ e) :
    ∃ r, present os s e = present os s J ++ r := by
  induction e, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ e hJe ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨r ++ (os.getD e none).toList, by rw [present_succ (by omega), hr, List.append_assoc]⟩

/-- **The sum's heap**: the budget of the `Form`s summed. -/
def flatBudget (os : List (Option Form)) (regs : Reg → Word) (m : MachineState) : Nat :=
  listBudget (flatV os m (regs .x11))

/-- `memcpy` keeping `NEXT`. -/
def MemcpyN (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (CopyPreT false env)
    (fun regs m r' m' => CopyPostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) CopyOut

/-- **The precondition with no abort**: `PreF`, and the heap at entry holding `flatBudget os`. -/
def PreB (env : Env) (os : List (Option Form)) (lo2 hi2 : Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreF env os lo2 hi2 regs m ∧ Fits env (flatBudget os) regs m

@[irreducible] def PreBS (env : Env) (os : List (Option Form)) (lo2 hi2 : Word) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreB env os lo2 hi2 regs m

/-- **The sum over the flattened option with no abort**, computing `formSumRust`. -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ os lo2 hi2, HoldsT env p i need (PreB env os lo2 hi2) (PostF env os) OutT

/-! ## The loop -/

/-- **The loop's invariant with no abort**: `LInvF`'s, `NEXT` at most the budget of the present elements before the
    cursor past the entry's. -/
def LInvB (env : Env) (m : MachineState) (os : List (Option Form)) (lo2 hi2 top ret : Word) (regs : Reg → Word)
    (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ J E P c q l, Regs top regs R J E P c q l ∧ E.toNat ≤ 3 ∧ k + 1 + J.toNat = E.toNat ∧
    P.toNat = top.toNat - 200 + 24 * J.toNat + 8 ∧ FormR env M c q l ∧
    FreshR c q (env.next m).toNat (env.next M).toNat ∧ Base env m top ret regs M ∧ Elems env m M top ∧
    E = m.getMem (regs .x11 + 16#64) ∧ (m.getMem (regs .x11 + 8#64)).toNat ≤ J.toNat ∧ ElemsV os lo2 hi2 M top ∧
    SelfR env (env.next m) M c q l (Model.formSumRust (present os (m.getMem (regs .x11 + 8#64)).toNat J.toNat)).terms ∧
    (env.next M).toNat ≤ (env.next m).toNat + listBudget (present os (m.getMem (regs .x11 + 8#64)).toNat J.toNat)

set_option rv_sym.heap true in
/-- **The loop with no abort**, an element a pass, from its head (instruction 50) to the exit. -/
theorem loopB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA : Nat} (hnA : 224 + needA ≤ need)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {os : List (Option Form)} {lo2 hi2 : Word}
    (hadd : FormAddGB.SpecGB env p L.add.idx needA)
    (hk : ∀ r' m', HoldsT.post env (PostFS env os) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) (htag : m.getMem (regs .x11) = 1#64)
    (hh : hi2.toNat ≤ (env.next m).toNat) (hidx : ∀ o ∈ os, ∀ f ∈ o, ∀ t ∈ f.terms, ∀ i ∈ t.1, i < 2 ^ 64)
    (hfit : (env.next m).toNat + listBudget (flatV os m (regs .x11)) ≤ env.heapEnd.toNat) :
    ∀ k R M, LInvB env m os lo2 hi2 top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 100, ret, top⟩ :: rest, R, M⟩ := by
  have hadd' : HoldsT env p L.add.idx needA
      (fun rs n => APre env rs n ∧
        Hide (∃ f os lo2 hi2, Extra env f os (env.next m) lo2 hi2 rs n ∧ Fits env (fun _ _ => asBudget f os) rs n))
      (fun rs n r' n' => APost env rs n r' n' ∧ Hide (∀ f os lo2 hi2, Extra env f os (env.next m) lo2 hi2 rs n →
        SelfV env (env.next m) (rs .x10) n' (Model.addRust f ⟨os⟩).terms ∧
          (env.next n').toNat ≤ (env.next n).toNat + asBudget f os)) FormAddT.OutT :=
    hadd (env.next m)
  have hlim : env.stackLimit.toNat + 224 ≤ top.toNat := by omega
  have hfin := finF (os := os) hp hL hk hW h16 hlim hpre h2
  refine Total.loop (I := rvIsa) (LInvB env m os lo2 hi2 top ret regs) fun k R M hI ih => ?_
  obtain ⟨J, E, P, c, q, l, hR, hE, hkJ, hP, hFR, hf, hB, hEl, hEe, hsJ, hEV, hS, hNB⟩ := hI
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
  have hle1 : listBudget (present os (m.getMem (regs .x11 + 8#64)).toNat (J.toNat + 1)) ≤
      listBudget (flatV os m (regs .x11)) := by
    obtain ⟨r, hr⟩ := present_prefix (os := os) (show (m.getMem (regs .x11 + 8#64)).toNat ≤ J.toNat + 1 by omega)
      (show J.toNat + 1 ≤ E.toNat by omega)
    rw [hfv, hr]; exact listBudget_le_append _ _
  have nC : env.next (ch M top P c q l) = env.next M := ch_get (by omega) (.inl (by have := hW.nextAddr_ge; omega))
  replace hB : True → Base env m top ret regs M := fun _ => hB
  replace hEl : True → Elems env m M top := fun _ => hEl
  replace hFR : True → FormR env M c q l := fun _ => hFR
  replace hOE : True → OptE env m M (el top J.toNat) := fun _ => hOE
  replace hEV : True → ElemsV os lo2 hi2 M top := fun _ => hEV
  replace hS : True → SelfR env (env.next m) M c q l
      (Model.formSumRust (present os (m.getMem (regs .x11 + 8#64)).toNat J.toNat)).terms := fun _ => hS
  rv_introT hR
  rv_symT hp stop [48] through [94] with [hL, hnA] using [hadd']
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
      hB trivial, hEl trivial, hEe, by rw [hJ1]; omega, hEV trivial, ?_, ?_⟩
    · rw [hJ1]; omega
    · rw [toNat_add_ofNat (by omega), hP]; omega
    · rw [hJ1, skip_v hsJ hnone]; exact hS trivial
    · rw [hJ1, skip_v hsJ hnone]; exact hNB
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
      ex_at hW hlim (hB trivial) hf (hS trivial) hJ3 hfv' he hh (hidx' f hos) _ ?_ ?_ ?_, ?_⟩
    any_goals rfl
    unfold Fits
    beta_reduce
    have nC' := nC
    unfold ch at nC'
    rw [nC']
    rw [present_succ hsJ, hos] at hle1
    have := listBudget_snoc (present os (m.getMem (regs .x11 + 8#64)).toNat J.toNat) f
    simp only [Option.toList_some] at hle1
    omega
  all_goals
    have hc2 : m1.code = m.code := by
      rw [hret1_18]; simp only [MachineState.code_setMem]; exact (hB trivial).2.2.2
    obtain ⟨B2, E2, R2, F2⟩ := post_add (P := P) hW hlim (hB trivial) (hEl trivial) hf hret1_14 hret1_16
      rfl rfl rfl hret1_15 hc2
    obtain ⟨f, hos, hfv'⟩ := FormRegF.OptV.eq_some (hEV trivial J.toNat hJ3)
      (by rw [← he]; exact ‹¬ M.getMem (P + 18446744073709551608#64) = 18446744073709551615#64›)
    obtain ⟨W, N1⟩ := (hide_iff.1 hret1_17) _ _ _ _
        (ex_at hW hlim (hB trivial) hf (hS trivial) hJ3 hfv' he hh (hidx' f hos) _ rfl rfl rfl)
    have S2 := FormRegF.SelfR.of_selfV W
    rw [StateDerivedT.add_add (d := 18446744073709551496#64) rfl,
      StateDerivedT.add_add (d := 18446744073709551504#64) rfl, ← add_v hsJ hos, ← hJ1] at S2
    have EV2 := elemsV_add hW hlim (hB trivial) hf hh (hEV trivial) hret1_14 rfl rfl
  · exact hfin _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ B2 R2 F2 (by rw [hfv, hc]; exact S2)
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨J + 1#64, E, P + 24#64, _, _, _,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hE, ?_, ?_, R2, F2, B2, E2,
      hEe, by rw [hJ1]; omega, EV2, S2, ?_⟩
    · rw [hJ1]; omega
    · rw [toNat_add_ofNat (by omega), hP]; omega
    · rw [hJ1, present_succ hsJ, hos, Option.toList_some, listBudget_snoc]
      omega

/-! ## The entry -/

set_option rv_sym.heap true in
/-- The run, its pre- and postcondition sealed. -/
theorem totalS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needM : Nat} (hnA : 224 + needA ≤ need) (hnM : 224 + needM ≤ need)
    (hcp : MemcpyN env p L.memcpy.idx needM) (hadd : FormAddGB.SpecGB env p L.add.idx needA)
    (os : List (Option Form)) (lo2 hi2 : Word) :
    HoldsT env p i need (PreBS env os lo2 hi2) (PostFS env os) OutT := by
  rv_autoT hp stop [48, 100] with [hL, hnA, hnM] using [hcp]
  all_goals
    have hPB : PreB env os lo2 hi2 regs m := by unfold PreBS at hpre_6; exact hpre_6
    have hPF : PreF env os lo2 hi2 regs m := hPB.1
    have hfit : (env.next m).toNat + listBudget (flatV os m (regs .x11)) ≤ env.heapEnd.toNat := hPB.2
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
      (fun k hk => hret1_17 k hk) hret1_15 (by rw [hret1_20]; exact hB0.2.2.2)
    have V1 := after_cpV hpre_8 hpre_7 hlim hP hpre_2 htag hV hB0 hret1_14 rfl rfl (fun k hk => hret1_17 k hk)
    have hfv : flatV os m (regs .x11) = present os (m.getMem (regs .x11 + 8#64)).toNat
        (m.getMem (regs .x11 + 16#64)).toNat := by
      unfold flatV; simp only [htag, ↓reduceIte]
    obtain ⟨-, hh, hidx⟩ := hV htag
  · have hne : (m1.getMem (top + 18446744073709551400#64)).toNat ≠ (m1.getMem (top + 18446744073709551408#64)).toNat :=
      fun h => hc (BitVec.eq_of_toNat_eq h)
    rw [j1, e1] at hne
    refine loopB hp hL hnA hadd hk hpre_3 hpre_8 hpre_7 hP hpre_2 htag hh hidx hfit
      ((m.getMem (regs .x11 + 16#64)).toNat - (m.getMem (regs .x11 + 8#64)).toNat - 1) _ _
      ⟨m1.getMem (top + 18446744073709551400#64), m1.getMem (top + 18446744073709551408#64),
        m1.getMem (top + 18446744073709551400#64) <<< 4 + m1.getMem (top + 18446744073709551400#64) <<< 3 +
          (top + 18446744073709551400#64) + 24#64, 0#64, 8#64, 0#64,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_,
        zeroR, .inl rfl, B1, E1, e1, by rw [j1], V1, ?_, ?_⟩
    · rw [e1]; exact hE3
    · rw [j1, e1]; omega
    · rw [p0 (by rw [j1]; omega) (by omega), o216, j1]; omega
    · rw [j1, present_self (Nat.le_refl _)]; exact selfR_zero
    · rw [j1, present_self (Nat.le_refl _)]
      simp only [listBudget, List.length_nil, List.range_zero, List.map_nil, List.sum_nil, Nat.add_zero]
      have := hret1_19
      omega
  · have hse : m.getMem (regs .x11 + 8#64) = m.getMem (regs .x11 + 16#64) := by rw [← j1, ← e1]; exact hc
    refine hfin _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ B1 zeroR (.inl rfl) ?_
    rw [hfv, hse, present_self (Nat.le_refl _)]; exact selfR_zero

/-- **The sum over the flattened option with no abort**, with 224 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needM : Nat} (hnA : 224 + needA ≤ need) (hnM : 224 + needM ≤ need)
    (hcp : MemcpyN env p L.memcpy.idx needM) (hadd : FormAddGB.SpecGB env p L.add.idx needA) :
    SpecB env p i need := fun os lo2 hi2 =>
  Isa.TContract.mono (totalS env p i L hp hL hnA hnM hcp hadd os lo2 hi2)
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, by unfold PreBS; exact hP, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hP⟩, hc⟩ => ⟨⟨ha, hf, hs, by unfold PostFS at hP; exact hP⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- `PreB` at the heap end `hE = NEXT + flatBudget`: the option and `sret` on the stack; the values read `NEXT`. -/
theorem preB_lower {os : List (Option Form)} {lo2 hi2 : Word} {need : Nat} {ret top : Word} {regs : Reg → Word}
    {m : MachineState} {hE : Word} (h : HoldsT.pre env need (PreB env os lo2 hi2) ret top regs m)
    (hle : (env.next m).toNat + flatBudget os regs m = hE.toNat) :
    PreB (env.lowerHeap hE) os lo2 hi2 regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hpre, hV⟩, hf⟩, -⟩, -⟩ := h
  have hf' : (env.next m).toNat + flatBudget os regs m ≤ env.heapEnd.toNat := hf
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by omega
  refine ⟨⟨?_, hV⟩, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hpre
    refine ⟨h1, h2, h3, h4, fun ht1 => ?_⟩
    obtain ⟨g1, g2, g3⟩ := h5 ht1
    refine ⟨g1, g2, fun j hj => (g3 j hj).imp id fun hF => AddScaledLowerB.formT_lower hF (.inr ?_) hn (by omega)⟩
    unfold StackObj at h3
    rw [ht] at h3
    rw [toNat_add_ofNat (by omega)]
    omega
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **The sum's heap use**: `NEXT` at most `flatBudget os` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) (os : List (Option Form)) (lo2 hi2 : Word) :
    HoldsT env p i need (PreB env os lo2 hi2)
      (fun regs m r' m' => PostF env os regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + flatBudget os regs m) OutT :=
  HoldsT.within (Pre := fun e => PreB e os lo2 hi2) (Post' := fun hE => PostF (env.lowerHeap hE) os)
    (B := flatBudget os) (h os lo2 hi2) (fun hE => hl hE os lo2 hi2)
    fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.SumFlatB

/-- info: 'Rv64mc.Proof.Layout.SumFlatB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.SumFlatB.total
