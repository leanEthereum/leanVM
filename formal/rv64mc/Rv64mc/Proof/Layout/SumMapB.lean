/-
  Rv64mc.Proof.Layout.SumMapB

  The sum over `iter().map(|&(a, b, k)| prod(T0[a], T1[b], k))` (207) never aborts where every triple's table indices
  are below `2` (the two tables' length, so neither bounds check fails) and the heap at entry holds `mapBudget`: per
  pass `prod`'s `70` and `add`'s `asBudget` at the running sum. Its functional contract (`SumMapF.SpecF`) with no
  stopping set, under `PreB`. The loop is `SumMapF.loopF`'s, its invariant `LInvB` `LInvF`'s with `NEXT` at most the
  first `j` passes' charges past the entry's; `prod` through its no-abort contract with its heap use and its
  functional one (`ProdBF`, `prodBF_lower`), `add` through `FormAddGB`.

  ## Main definitions

  * `ProdBF`, `mapBudget`, `PreB`, `PreBS`, `SpecB`, `LInvB`

  ## Main results

  * `prodBF_lower`, `mapBudget_succ`, `mapBudget_mono`, `lane_lt`, `loopB`, `next_entry`, `total`, `preB_lower`,
    `within`
-/

import Rv64mc.Proof.Layout.SumMapF
import Rv64mc.Proof.Layout.SumArr3B
import Rv64mc.Proof.Layout.ProdB

namespace Rv64mc.Proof.Layout.SumMapB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.MemoryIfT (APre APost Fresh40)
open Rv64mc.Proof.Layout.SumArr3T (PostT OutT)
open Rv64mc.Proof.Layout.SumMapT (PreT Slots Inv Kept fst fst_eq fin_ok count tab_ok entry entry_ok cpS cpS_get
  pre_add post_add Regs)
open Rv64mc.Proof.Layout.SumMapF (SliceV mapF PreF PostF finF ex_at form_eq prod_idx sum_take_succ entry_v)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.AddScaledF (OthV Hide hide_iff)
open Rv64mc.Proof.Layout.AddScaledBudgetB (asBudget)
open Rv64mc.Proof.Layout.FormAddG (Extra)
open Rv64mc.Proof.Layout.ConstantT (SretWin)
open Rv64mc.Proof.Layout.TermAlT (FormAl)
open Rv64mc.Gen.Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64 (Link tmpl d_c16_493630ab_words
  d_c16_1f281a4e_words)
open LeanVM.Protocol.Verifier (Form)

variable {env : Env}

/-- `prod` with no abort, its functional postcondition with the result's buffers aligned, and its heap use. -/
def ProdBF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (ProdB.ProdPreB env)
    (fun regs m r' m' => (Constant.Post env (Model.prodRust (regs .x11).toNat (regs .x12).toNat (regs .x13).toNat)
      regs m r' m' ∧ FormAl m' (regs .x10)) ∧ (env.next m').toNat ≤ (env.next m).toNat + 70) Term.Out

/-- **`ProdBF` at a lower heap end**, from the no-abort contract with its heap use there and the functional total
    one at `e₀` (whose `alloc` holds only at the image's heap end), through `HoldsT.of_holds_lower`. -/
theorem prodBF_lower {e₀ : Env} {h : Word} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (he : e₀.heapEnd.toNat ≤ 0x78000000)
    (hw : HoldsT (e₀.lowerHeap h) p i need (ProdB.ProdPreB (e₀.lowerHeap h))
      (fun regs m r' m' => Constant.Post (e₀.lowerHeap h)
        (Model.prodRust (regs .x11).toNat (regs .x12).toNat (regs .x13).toNat) regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + ProdB.prodBudget regs m) Term.Out)
    (hf : ProdAlT.prodSpecT e₀ p i need) : ProdBF (e₀.lowerHeap h) p i need :=
  (HoldsT.of_holds_lower hw hf.holds_abort
    fun _ _ ⟨⟨hc, ⟨hwin, hal⟩⟩, _⟩ hW => ⟨⟨hc, ⟨hwin.raise, hal⟩⟩, hW.raise he⟩).mono
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf', hs, ⟨hc, hb⟩, ⟨_, hal⟩⟩, hco⟩ => ⟨⟨ha, hf', hs, ⟨⟨hc, hal⟩, hb⟩⟩, hco⟩)
    fun _ _ _ _ _ _ _ h => h

/-- **The first `j` passes' heap**: each `prod`'s `70` and `add`'s budget at the running sum. -/
def mapBudget (Fs : List Form) (j : Nat) : Nat :=
  ((List.range j).map fun n => 70 + asBudget (Model.formSumRust (Fs.take n)) (Fs.getD n {}).terms).sum

theorem mapBudget_succ (Fs : List Form) (j : Nat) :
    mapBudget Fs (j + 1) = mapBudget Fs j + (70 + asBudget (Model.formSumRust (Fs.take j)) (Fs.getD j {}).terms) := by
  simp [mapBudget, List.range_succ]

theorem mapBudget_mono (Fs : List Form) {j n : Nat} (h : j ≤ n) : mapBudget Fs j ≤ mapBudget Fs n := by
  induction n with
  | zero => rw [Nat.le_zero.1 h]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | h'
    · exact le_refl _
    · rw [mapBudget_succ]; have := ih (by omega); omega

/-- **The precondition with no abort**: `PreF`, every triple's table indices below `2`, and the heap at entry
    holding `mapBudget` of all the passes. -/
def PreB (env : Env) (lane : List (Nat × Nat × Nat)) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreF env lane regs m ∧ (∀ t ∈ lane, t.1 < 2 ∧ t.2.1 < 2) ∧
    Fits env (fun _ _ => mapBudget (mapF lane) lane.length) regs m

@[irreducible] def PreBS (env : Env) (lane : List (Nat × Nat × Nat)) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  PreB env lane regs m

/-- **The sum over the mapped triples with no abort**, computing `formSumRust`. -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ lane, HoldsT env p i need (PreB env lane) (PostF env lane) OutT

/-- **The loop's invariant with no abort**: `LInvF`'s, `NEXT` at most the first `j` passes' charges past the
    entry's. -/
def LInvB (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (T0 T1 : Word) (Fs : List Form)
    (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ P N j, Regs top regs R T0 T1 P N ∧ P.toNat = (regs .x11).toNat + 24 * j + 16 ∧ N.toNat = k + 1 ∧
    24 * (j + k + 1) = (regs .x12).toNat - (regs .x11).toNat ∧ Inv env m top ret regs M ∧
    SelfV env (env.next m) (top + 18446744073709551472#64) M (Model.formSumRust (Fs.take j)).terms ∧
    (env.next M).toNat ≤ (env.next m).toNat + mapBudget Fs j

/-- **The triple's table indices below `2`**, read at the cursor `P`, `16` bytes into it. -/
theorem lane_lt {lane : List (Nat × Nat × Nat)} {regs : Reg → Word} {M : MachineState} {P : Word} {j : Nat}
    (hS : env.Static M) (hsl : SliceV env lane regs) (hj : j < lane.length)
    (hP : P.toNat = (regs .x11).toNat + 24 * j + 16) (hab : ∀ t ∈ lane, t.1 < 2 ∧ t.2.1 < 2) :
    M.getMem (P + 18446744073709551600#64) ≤ 1#64 ∧ M.getMem (P + 18446744073709551608#64) < 2#64 := by
  obtain ⟨hlen, hlt, hw⟩ := hsl
  obtain ⟨w0, w1, -⟩ := hw M hS j hj
  have hb := (regs .x12).isLt
  have hb24 : 24 * lane.length ≤ (regs .x12).toNat := by omega
  have e0 : P + 18446744073709551600#64 = regs .x11 + BitVec.ofNat 64 (24 * j) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hP, toNat_add_ofNat (by omega)]; simp; omega
  have e1 : P + 18446744073709551608#64 = regs .x11 + BitVec.ofNat 64 (24 * j + 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hP, toNat_add_ofNat (by omega)]; simp; omega
  obtain ⟨a0, a1⟩ := hab _ (List.getElem_mem hj)
  rw [e0, w0, e1, w1]
  constructor
  · rw [BitVec.le_def]; simp; omega
  · rw [BitVec.lt_def]; simp; omega

set_option rv_sym.heap true in
/-- **The loop with no abort**, a pass for each triple, from its head to the return. -/
theorem loopB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd0 : DataRef.InData env [(L.d_c16_493630ab, d_c16_493630ab_words)])
    (hd1 : DataRef.InData env [(L.d_c16_1f281a4e, d_c16_1f281a4e_words)])
    {need needA needP needB : Nat} (hnA : 144 + needA ≤ need) (hnP : 144 + needP ≤ need)
    (hnB : 144 + needB ≤ need)
    (hprod : ProdBF env p L.prod.idx needP)
    (hadd : FormAddGB.SpecGB env p L.add.idx needA)
    (hpb : Aborts env p L.panicBoundsCheck.idx needB) {lane : List (Nat × Nat × Nat)}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env lane) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (hsl : SliceV env lane regs) (h2 : regs .x2 = top)
    (hab : ∀ t ∈ lane, t.1 < 2 ∧ t.2.1 < 2)
    (hfit : (env.next m).toNat + mapBudget (mapF lane) lane.length ≤ env.heapEnd.toNat) :
    ∀ k R M, LInvB env m top ret regs (L.d_c16_493630ab.hi + L.d_c16_493630ab.lo)
      (L.d_c16_1f281a4e.hi + L.d_c16_1f281a4e.lo) (mapF lane) k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 62, ret, top⟩ :: rest, R, M⟩ := by
  have hadd' : HoldsT env p L.add.idx needA
      (fun regs M => APre env regs M ∧
        Hide (∃ f os lo2 hi2, Extra env f os (env.next m) lo2 hi2 regs M ∧ Fits env (fun _ _ => asBudget f os) regs M))
      (fun regs M r' m' => APost env regs M r' m' ∧ Hide (∀ f os lo2 hi2, Extra env f os (env.next m) lo2 hi2 regs M →
        SelfV env (env.next m) (regs .x10) m' (Model.addRust f ⟨os⟩).terms ∧
          (env.next m').toNat ≤ (env.next M).toNat + asBudget f os)) FormAddT.OutT :=
    hadd (env.next m)
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  have hfin := finF hp hL hk hW h16 hlim hpre h2
  refine Total.loop (I := rvIsa) (LInvB env m top ret regs (L.d_c16_493630ab.hi + L.d_c16_493630ab.lo)
    (L.d_c16_1f281a4e.hi + L.d_c16_1f281a4e.lo) (mapF lane)) fun k R M hI ih => ?_
  obtain ⟨P, N, j, hR, hP, hN, hj, hI, hV, hNB⟩ := hI
  have hjl : j < lane.length := by have := hsl.1; omega
  have hjm : j < (mapF lane).length := by simpa [mapF] using hjl
  have hcj := mapBudget_succ (mapF lane) j
  have hcle := mapBudget_mono (mapF lane) (show j + 1 ≤ lane.length by omega)
  have hWM : Windows env top M := hW.after hI.2.2.2.1 hI.1.1
  have hSM : env.Static M := hI.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hI.1.2.1
  obtain ⟨-, -, hbe, -, hba, hbw⟩ := hpre
  rw [inWindow_iff] at hbw
  have hlay := env.layout
  have htl := hW.top_le
  replace hI : True → Inv env m top ret regs M := fun _ => hI
  replace hV : True → SelfV env (env.next m) (top + 18446744073709551472#64) M
      (Model.formSumRust ((mapF lane).take j)).terms := fun _ => hV
  rv_introT hR
  have hab2 := lane_lt hSM hsl hjl hP hab
  rv_symT hp stop [120] with [hL, hnA, hnP, hnB] using [hprod, hadd', hpb]
  · exact fun _ _ _ _ _ _ => absurd hab2.1 (BitVec.not_le.2 hc)
  · exact fun _ _ _ _ _ _ => absurd hab2.2 (BitVec.not_lt.2 hc)
  · exact (tab_ok rfl hd0 hWM (by have := BitVec.le_def.1 hc_1; simp at this; omega)).1
  · exact (tab_ok rfl hd0 hWM (by have := BitVec.le_def.1 hc_1; simp at this; omega)).2
  · exact (tab_ok rfl hd1 hWM (by have := BitVec.lt_def.1 hc; simp at this; omega)).1
  · exact (tab_ok rfl hd1 hWM (by have := BitVec.lt_def.1 hc; simp at this; omega)).2
  · -- `prod`'s heap
    show (env.next M).toNat + 70 ≤ _
    rw [mapBudget_succ] at hcle; omega
  · unfold APre
    refine pre_add hW h16 hlim (hI trivial) hret3_14 hret3_16 ⟨hret3_17, hret3_18⟩ ?_ _ ?_ ?_ ?_ ?_ ?_
    all_goals rfl
  · have hFe := form_eq hd0 hd1 hSM hsl hjl hP (regs .x12).isLt hc_1 hc
    refine hide_iff.2 ⟨_, _, _, _, ex_at hW hlim (hI trivial) (hV trivial) hret3_14 ?_ hret3_16 prod_idx ?_ ?_ ?_, ?_⟩
    any_goals rfl
    unfold Fits
    beta_reduce
    have nC : env.next (cpS m3 M top) = env.next m3 := cpS_get (by omega) (.inl (by have := env.layout; omega))
    change (env.next (cpS m3 M top)).toNat + _ ≤ _
    rw [nC, hFe, ← List.getD_eq_getElem (d := {})]
    rw [mapBudget_succ] at hcle; omega
  all_goals
    have hFe := form_eq hd0 hd1 hSM hsl hjl hP (regs .x12).isLt hc_1 hc_2
    have hc4 : m4.code = m.code := by
      rw [hret4_18]; simp only [MachineState.code_setMem]; rw [hret3_20]; exact (hI trivial).2.2.2.1
    have I4 : Inv env m top ret regs m4 := by
      refine post_add hW hlim (hI trivial) hret3_14 ?_ hret4_14 hret4_16 ?_ ?_ ?_ hret4_15 hc4
      all_goals rfl
    obtain ⟨W4, N4⟩ := (hide_iff.1 hret4_17) _ _ _ _
      (ex_at hW hlim (hI trivial) (hV trivial) hret3_14 rfl hret3_16 prod_idx rfl rfl rfl)
    rw [hFe] at W4 N4
    rw [← sum_take_succ hjm] at W4
    rw [← List.getD_eq_getElem (d := {})] at N4
    have hN4 : (env.next m4).toNat ≤ (env.next m).toNat + mapBudget (mapF lane) (j + 1) := by
      rw [mapBudget_succ]; omega
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, hN, h0]; simp))
    have hb1 : (regs .x12).toNat < 2 ^ 64 := (regs .x12).isLt
    refine ih (k - 1) _ _ (by omega) ⟨P + 24#64, N + 18446744073709551615#64, j + 1,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, by omega, I4, W4, hN4⟩
    · rw [toNat_add_ofNat (by omega), hP]; omega
    · rw [BitVec.toNat_add, hN]; simp; omega
  · have hk0 : k = 0 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_add, hN] at this; simp at this; omega
    have hl : lane.length = j + 1 := by have := hsl.1; omega
    rw [List.take_of_length_le (by simp [mapF]; omega)] at W4
    exact hfin _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ I4 W4

/-- The prologue's stores keep `NEXT`. -/
theorem next_entry {m : MachineState} {top ret : Word} {regs : Reg → Word}
    (hlim : env.stackLimit.toNat + 144 ≤ top.toNat) : env.next (entry m top ret regs) = env.next m := by
  have es : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → 0 < k → k ≤ 144 → (top + c).toNat = top.toNat - k :=
    fun c k hc h0 hk => top_sub hc (by omega)
  unfold entry
  rw [Env.next_setMem_stack (by rw [es 18446744073709551488#64 128 rfl (by omega) (by omega)]; omega),
    Env.next_setMem_stack (by rw [es 18446744073709551480#64 136 rfl (by omega) (by omega)]; omega),
    Env.next_setMem_stack (by rw [es 18446744073709551472#64 144 rfl (by omega) (by omega)]; omega),
    Env.next_setMem_stack (by rw [es 18446744073709551544#64 72 rfl (by omega) (by omega)]; omega),
    Env.next_setMem_stack (by rw [es 18446744073709551552#64 64 rfl (by omega) (by omega)]; omega),
    Env.next_setMem_stack (by rw [es 18446744073709551560#64 56 rfl (by omega) (by omega)]; omega),
    Env.next_setMem_stack (by rw [es 18446744073709551568#64 48 rfl (by omega) (by omega)]; omega),
    Env.next_setMem_stack (by rw [es 18446744073709551576#64 40 rfl (by omega) (by omega)]; omega),
    Env.next_setMem_stack (by rw [es 18446744073709551584#64 32 rfl (by omega) (by omega)]; omega),
    Env.next_setMem_stack (by rw [es 18446744073709551592#64 24 rfl (by omega) (by omega)]; omega),
    Env.next_setMem_stack (by rw [es 18446744073709551600#64 16 rfl (by omega) (by omega)]; omega),
    Env.next_setMem_stack (by rw [es 18446744073709551608#64 8 rfl (by omega) (by omega)]; omega)]

set_option rv_sym.heap true in
/-- **The sum over the mapped triples with no abort**, with 144 bytes of stack beyond its callees', given the two
    tables in the static data. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hd0 : DataRef.InData env [(L.d_c16_493630ab, d_c16_493630ab_words)])
    (hd1 : DataRef.InData env [(L.d_c16_1f281a4e, d_c16_1f281a4e_words)])
    {need needA needP needB : Nat} (hnA : 144 + needA ≤ need) (hnP : 144 + needP ≤ need)
    (hnB : 144 + needB ≤ need) (hprod : ProdBF env p L.prod.idx needP)
    (hadd : FormAddGB.SpecGB env p L.add.idx needA) (hpb : Aborts env p L.panicBoundsCheck.idx needB) :
    SpecB env p i need := by
  intro lane
  suffices h : HoldsT env p i need (PreBS env lane) (PostF env lane) OutT from
    Isa.TContract.mono h
      (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, by unfold PreBS; exact hP, hal⟩, hw⟩)
      (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h
  rv_autoT hp stop [62, 120] with [hL] using []
  all_goals
    have hPB : PreB env lane regs m := by unfold PreBS at hpre_6; exact hpre_6
    have hPF : PreF env lane regs m := hPB.1
    have hab := hPB.2.1
    have hfit : (env.next m).toNat + mapBudget (mapF lane) lane.length ≤ env.heapEnd.toNat := hPB.2.2
    have hP : PreT env regs m := hPF.1
    have hsl := hPF.2
    have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
    have hI := entry_ok (ret := ret) (regs := regs) hpre_8 hpre_7 hlim hpre_5 hpre_4
    have hV0 := entry_v (m := m) (ret := ret) (regs := regs) (lo := env.next m) hpre_8.top_le hlim
  · have hl : lane = [] := by
      have := hsl.1; rw [hc] at this; exact List.eq_nil_of_length_eq_zero (by omega)
    subst hl
    exact finF hp hL hk hpre_8 hpre_7 hlim hP hpre_2 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hI hV0
  · obtain ⟨-, -, hbe, hdv, -, hbw⟩ := id hP
    rw [inWindow_iff] at hbw
    have hne : (regs .x11).toNat ≠ (regs .x12).toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
    have hcnt := count hbe hdv
    refine loopB hp hL hd0 hd1 hnA hnP hnB hprod hadd hpb hk hpre_3 hpre_8 hpre_7 hP hsl
      hpre_2 hab hfit (((regs .x12).toNat - (regs .x11).toNat) / 24 - 1) _ _
      ⟨regs .x11 + 16#64, BinOp.mulhu.eval (regs .x12 - regs .x11) 12297829382473034411#64 >>> 4, 0,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, by omega, hI, hV0,
        by show (env.next (entry m top ret regs)).toNat ≤ _; rw [next_entry hlim]; simp [mapBudget]⟩
    · rw [toNat_add_ofNat (by omega)]
    · rw [hcnt]; omega

/-- `PreB` at the heap end `hE = NEXT + mapBudget`: `SumMapT.PreT` reads no heap end; the slice reads the static
    data. -/
theorem preB_lower {lane : List (Nat × Nat × Nat)} {need : Nat} {ret top : Word} {regs : Reg → Word}
    {m : MachineState} {hE : Word} (h : HoldsT.pre env need (PreB env lane) ret top regs m)
    (hle : (env.next m).toNat + mapBudget (mapF lane) lane.length = hE.toNat) :
    PreB (env.lowerHeap hE) lane regs m := by
  obtain ⟨⟨-, -, -, -, ⟨⟨hpre, hsl⟩, hab, hf⟩, -⟩, -⟩ := h
  have hf' : (env.next m).toNat + mapBudget (mapF lane) lane.length ≤ env.heapEnd.toNat := hf
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by omega
  refine ⟨⟨hpre, hsl⟩, hab, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **The sum's heap use**: `NEXT` at most `mapBudget` of all the passes higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) (lane : List (Nat × Nat × Nat)) :
    HoldsT env p i need (PreB env lane)
      (fun regs m r' m' => PostF env lane regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + mapBudget (mapF lane) lane.length) OutT :=
  HoldsT.within (Pre := fun e => PreB e lane) (Post' := fun hE => PostF (env.lowerHeap hE) lane)
    (B := fun _ _ => mapBudget (mapF lane) lane.length) (h lane) (fun hE => hl hE lane)
    fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.SumMapB

/-- info: 'Rv64mc.Proof.Layout.SumMapB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.SumMapB.total
