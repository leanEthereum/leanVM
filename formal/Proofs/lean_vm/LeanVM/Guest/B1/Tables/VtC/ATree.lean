/-
  LeanVM.Guest.B1.Tables.VtC.ATree

  `verify_tables`' node's tree within its weights and exact at every node, on its honest valuation.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.AObl
public import LeanVM.Guest.B1.Tables.VtC.ATExact
public import LeanVM.Guest.Budget.Kids
public import LeanVM.Guest.Budget.Static
import LeanVM.Guest.B1.Tables.VtC.SShared
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_tables»

/-!
# The node's tree

`vt_treeOk`: a valid `verify_tables` node at the honest valuation (`VtHonest.vtQ`) whose callees' trees
are exact weighs within `vtWeightB` at every opcode, pops its honest entries (`vtPops_of`) and is exact at every
node (`VtTreeOk`).

Its weight (`vt_weightT`): a node of honest shape (`Budget.NodeHonest.weight_le`), each entered call's tree
within its callee's bound (`vtCallWT`): `shared_selector_tables`' within `Wss` on its run length `g^(μ - τ_t)`
(`vtc_shA`; `vt_shArgs`: argument `5` is `vtShLen t`), the rounds loop's within `32 · Kw10` (`Budget.LoopW` from
its counter `1` to its round count `g^n`, `n < 31`), the others' within `Kvw` (`vt_callIn`: they are
`vtKidS`'). Its exactness: the root by `vtT_root_exact`, the callees by their trees (`everyKids_of_kidsT`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Core.Value LeanVM.Guest.Value
open LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## Calls -/

/-- A call's callees are `verify_tables`' callees. -/
def vtCallInB : Stmt → Bool
  | .call f _ _ => vtKidS.contains f
  | .dispatch _ fs' _ _ => fs'.all vtKidS.contains
  | _ => true

theorem vt_callIn : vtPre.all vtCallInB = true := by decide +kernel

/-- `shared_selector_tables`' argument `5` is a run length `vtShLen t`. -/
def vtShArgB : Stmt → Bool
  | .call f a _ => f != fn_idx% «shared_selector_tables» ||
      (List.range 6).any fun t ↦ decide (a[5]? = some (V.n (vtShLen t)))
  | _ => true

theorem vt_shArgs : vtPre.all vtShArgB = true := by decide +kernel

/-- A statement that sets up a frame is a call. -/
theorem callB_of_callSFT {σ : Val} {s : Stmt} {tup : Option V × FnId × List V × List V}
    (h : Stmt.callSF σ s = some tup) : callB s = true := by
  cases s <;> first | rfl | simp [Stmt.callSF, Main.Stmt.callS] at h

/-- **The entered calls of a flat body weigh at most** the bounds of their statements. -/
theorem callsW_flatCalls_leT {σ : Val} (W : Call → ℕ) (bnd : Stmt → ℕ) : ∀ (pre : List Stmt),
    (∀ s ∈ pre, ∀ tup, Stmt.callSF σ s = some tup → W (Main.mkCall σ tup) ≤ bnd s) →
    Budget.callsW W (flatCalls pre σ) ≤ ((pre.filter callB).map bnd).sum
  | [], _ => by simp [flatCalls, Budget.callsW]
  | s :: ss, h => by
    have ih := callsW_flatCalls_leT W bnd ss fun s' hs' => h s' (List.mem_cons_of_mem _ hs')
    unfold Budget.callsW flatCalls at ih ⊢
    rcases hs : Stmt.callSF σ s with _ | tup
    · simp only [List.filterMap_cons, hs]
      refine ih.trans ?_
      rw [List.filter_cons]
      split <;> simp
    · have hb : callB s = true := callB_of_callSFT hs
      have := h s List.mem_cons_self tup hs
      simp only [List.filterMap_cons, hs, List.map_cons, List.sum_cons, List.filter_cons, hb,
        ↓reduceIte]
      split <;> omega

theorem le_foldr_maxT {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- A call's weight bound by its callee: the shared tables' `Wss`, the rounds loop's `W10`, the others' `Kw`. -/
def vtCallWT (Kw : FnId → ℕ) (Wss W10 : ℕ) (f : FnId) : ℕ :=
  if f = fn_idx% «shared_selector_tables» then Wss else if f = fn_idx% «verify_tables_loop0» then W10 else Kw f

theorem kidsT_trueT : ∀ (cs : List Call) (n : ℕ) (ks : List Tree), KidsT cs (List.replicate n fun _ ↦ True) ks
  | [], _, _ => by simp [KidsT]
  | _ :: _, 0, _ => by simp [KidsT]
  | _ :: _, _ + 1, [] => by simp [KidsT]
  | _ :: cs, n + 1, _ :: ks => ⟨fun _ ↦ trivial, kidsT_trueT cs n ks⟩

/-- **The callees of a valid node are exact** when its entered ones are. -/
theorem everyKids_of_kidsT {rd : Reader} {σ : Val} : ∀ (cs : List Call) (L : List KidDem) (ks : List Tree),
    Tree.KidsValid coreProgram rd σ cs ks → cs.length ≤ L.length → KidsT cs (L.map fun _ => exT rd) ks →
    Tree.EveryKids (ExactAt coreProgram rd) ks
  | [], _, [], _, _, _ => by rw [Tree.EveryKids]; trivial
  | [], _, _ :: _, h, _, _ => h.elim
  | _ :: _, _, [], h, _, _ => h.elim
  | _ :: _, [], _ :: _, _, hl, _ => by simp at hl
  | c :: cs, _ :: L, k :: ks, ⟨_, hv, hr⟩, hl, ⟨hT, hK⟩ => by
    rw [Tree.EveryKids]
    refine ⟨?_, everyKids_of_kidsT cs L ks hr (by simpa using hl) hK⟩
    by_cases ht : c.taken = true
    · exact hT ht
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hv
      obtain ⟨⟨f, σ', rfl⟩, -⟩ := hv
      exact Tree.every_phantom

/-! ## The honest values around the calls -/

section
variable {H : VtHonest} {B : VtBases} {S₀ : KeccakState} {fp : ℕ} {fps : List ℕ} {rd : Reader} {σ : Val}

/-- **The shared tables' run lengths**, on the honest valuation. -/
theorem vtQ_shLen (hs : VtShape H) (hq : H.vtQ B cert fs S₀ fp fps rd σ) {t : ℕ} (ht : t < 6) :
    σ (.n (vtShLen t)) = gen ^ (H.μ - H.τ t) := by
  obtain ⟨hkb, -, -⟩ := vtQ_sort hs hq
  have hkbt : σ (.n ((val% «verify_tables» "kb[2]") + t)) = gen ^ H.τ t := by
    have := hkb (2 + t) (by omega)
    rw [show val% «verify_tables» "kb[0]" + (2 + t) = val% «verify_tables» "kb[2]" + t by omega, Nat.add_comm 2 t,
      vt_tau_getD H.lm H.τ ht] at this
    exact this
  have hq' := hq
  obtain ⟨rfl, hlow, -⟩ := hq'
  exact (vtc_shA (rd := rd) (w := vtWo H B cert fs fp fps) (args := H.args B) rfl (fun i hi ↦ hlow i hi) ht hkbt
    (vt_param rfl (by norm_num)) hs.hμ33 (hs.hτμ t ht)).2.1

/-- **The rounds loop's counter and round count**, on the honest valuation. -/
theorem vtQ_loopVals (hq : H.vtQ B cert fs S₀ fp fps rd σ) :
    σ (.n (val% «verify_tables» "g_zc_n")) = gen ^ H.n ∧ σ (.n (val% «verify_tables» "s66#1")) = 1 + gen ^ H.n ∧ σ (.n (val% «verify_tables» "s66#2")) = 1 := by
  rw [hq.1]
  have hl : (H.args B).length = 17 := rfl
  set w := vtWo H B cert fs fp fps
  have g0 := vt_goodAt (rd := rd) (w := w) hl (pos% «verify_tables» "g_zc_n") (.atom (.hint (.witness "zc_tau_max" (.stack [.n (val% «verify_tables» "g_zc_n")]))))
    (by decide +kernel)
  have g1 := vt_constAt (rd := rd) (w := w) hl (pos% «verify_tables» "s66#0") (d := .n (val% «verify_tables» "s66#0")) (e := word 1 0) (by decide +kernel)
  have g2 := vt_goodAt (rd := rd) (w := w) hl (pos% «verify_tables» "s66#1") (.atom (.add (.n (val% «verify_tables» "s66#1")) (.n (val% «verify_tables» "s66#0")) (.n (val% «verify_tables» "g_zc_n")))) (by decide +kernel)
  have g3 := vt_constAt (rd := rd) (w := w) hl (pos% «verify_tables» "s66#2") (d := .n (val% «verify_tables» "s66#2")) (e := word 1 0) (by decide +kernel)
  simp only [GoodS, fixNe, Good, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at g0 g2
  have e0 : vtσ rd w (H.args B) (.n (val% «verify_tables» "g_zc_n")) = gen ^ H.n := by
    rw [g0]
    show vtWo H B cert fs fp fps (val% «verify_tables» "g_zc_n") = _
    rw [vtWo_ge H B cert fs fp fps (by norm_num)]
    exact (vtWo_misc H cert fs fp).2.1
  exact ⟨e0, by rw [g2, g1, e0, word_one], by rw [g3, word_one]⟩

end

/-! ## The weight -/

set_option maxRecDepth 100000 in
/-- **`verify_tables`' node at its honest valuation weighs at most** its frame's weight and its calls'
bounds. -/
theorem vt_weightT {H : VtHonest} (hs : VtShape H) (hn : H.n < 31) {B : VtBases} {S₀ : KeccakState}
    {fp : ℕ} {fps : List ℕ} {rd : Reader} {σ : Val} (hq : H.vtQ B cert fs S₀ fp fps rd σ) {ks : List Tree}
    {ω : Opcode → FnId → ℕ} (Ww : VtWeights ω) (op : Opcode) :
    Budget.WeighsLe coreProgram (ω op) (vtWeightB Ww op) (.node fn_idx% «verify_tables» σ H.sizes ks) := by
  intro rd' args' rets' hv hb
  have hNH : Budget.NodeHonest coreProgram fn_idx% «verify_tables» (fun σ' ↦ H.vtQ B cert fs S₀ fp fps rd σ')
      (flatCalls vtPre)
      (fun _ ↦ H.sizes) (List.replicate 128 fun _ ↦ True) (.node fn_idx% «verify_tables» σ H.sizes ks) := by
    refine ⟨σ, ks, rfl, hq, calls_of_walk_flat vt_find vt_body vt_flat hq.2.2.2.2.2, ?_, kidsT_trueT _ _ _⟩
    rw [flatCalls_length, vt_ncalls, List.length_replicate]
  obtain ⟨σ', hq', hle⟩ := Budget.NodeHonest.weight_le (ω op)
    (fun _ c ↦ vtCallWT (Ww.Kvw op) (Ww.Wss op) (32 * Ww.Kw10 op) c.f) hNH hv hb
    (by
      intro σ' hq' c T hc ht t' rets'' hn' hv' hb' _
      have hdo := hq'.2.2.2.2.2
      have hsh := fun t (ht : t < 6) ↦ vtQ_shLen (cert := cert) (fs := fs) hs hq' ht
      obtain ⟨l77, l61, l62⟩ := vtQ_loopVals hq'
      have hcm := (List.of_mem_zip hc).1
      obtain ⟨tup, htup, rfl⟩ := List.mem_map.mp hcm
      obtain ⟨s, hsm, hst⟩ := List.mem_filterMap.mp htup
      have hkind := List.all_eq_true.mp vt_callKinds s hsm
      have hin := List.all_eq_true.mp vt_callIn s hsm
      have hsa := List.all_eq_true.mp vt_shArgs s hsm
      cases s with
      | call f a rr =>
        simp only [Stmt.callSF, Main.Stmt.callS, Option.some.injEq] at hst
        subst hst
        simp only [Main.mkCall] at hn' hv' ⊢
        simp only [vtCallKindB, Bool.and_eq_true, bne_iff_ne, ne_eq] at hkind
        simp only [vtCallInB, List.contains_iff_mem] at hin
        simp only [vtCallWT]
        by_cases h1 : f = fn_idx% «shared_selector_tables»
        · subst h1
          simp only [vtShArgB, bne_self_eq_false, Bool.false_or, List.any_eq_true, List.mem_range,
            decide_eq_true_eq] at hsa
          obtain ⟨t, ht6, ha5⟩ := hsa
          simp only [↓reduceIte]
          refine Ww.hssw op rd' t' _ rets'' hn' ⟨H.μ - H.τ t, by have := hs.hμ33; simp only [VtHonest.μ]; omega,
            ?_⟩ hv' hb'
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, ha5, Option.map_some, Option.getD_some, hsh t ht6]
        · simp only [h1, hkind.1.1, ↓reduceIte]
          exact Ww.hKvw op f hin hkind.1.1 hkind.1.2 h1 rd' t' _ rets'' hn' hv' hb'
      | callIf cnd f a =>
        simp only [Stmt.callSF, Main.Stmt.callS, Option.some.injEq] at hst
        subst hst
        simp only [vtCallKindB, Bool.and_eq_true, beq_iff_eq] at hkind
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hkind
        simp only [Main.mkCall, decide_eq_true_eq] at ht hn' hv' ⊢
        simp only [vtCallWT, show fn_idx% «verify_tables_loop0» ≠ fn_idx% «shared_selector_tables» by decide,
          ↓reduceIte]
        have hn0 : H.n ≠ 0 := Budget.ne_zero_of_guard (by rwa [← l61])
        have := Ww.h10w op rd' t' _ rets'' 0 H.n hn' hv' hb'
          (by simp only [List.map_cons, List.getD_cons_zero]; rw [l62, ← gen_pow_eq_ofK, pow_zero])
          (by simp only [List.map_cons, List.getD_cons_succ, List.getD_cons_zero]; rw [l77, gen_pow_eq_ofK])
          (by omega) (by omega)
        refine this.trans ?_
        rw [Nat.sub_zero]
        exact Nat.mul_le_mul_right _ (by omega)
      | dispatch x fs' a rr =>
        simp only [Stmt.callSF, Option.some.injEq] at hst
        subst hst
        obtain ⟨jj, hj, hjb, hxj⟩ := hdo _ hsm
        have hlog : logG (σ' x) = jj := by rw [hxj]; exact logG_spec hjb
        simp only [Main.mkCall] at hn' hv' ⊢
        rw [hlog, List.getD_eq_getElem _ _ hj] at hn' ⊢
        simp only [vtCallKindB, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hkind
        simp only [vtCallInB, List.all_eq_true, List.contains_iff_mem] at hin
        obtain ⟨⟨k1, k2⟩, k3⟩ := hkind _ (List.getElem_mem hj)
        simp only [vtCallWT, k3, k1, ↓reduceIte]
        exact Ww.hKvw op _ (hin _ (List.getElem_mem hj)) k1 k2 k3 rd' t' _ rets'' hn' hv' hb'
      | _ => simp [Stmt.callSF, Main.Stmt.callS] at hst)
  have hdo := hq'.2.2.2.2.2
  refine hle.trans (Nat.add_le_add_left (callsW_flatCalls_leT _ _ vtPre ?_) _)
  intro s hs tup hst
  have hkind := List.all_eq_true.mp vt_callKinds s hs
  cases s with
  | call f a rr =>
    simp only [Stmt.callSF, Main.Stmt.callS, Option.some.injEq] at hst
    subst hst
    simp only [vtCallKindB, Bool.and_eq_true, bne_iff_ne, ne_eq] at hkind
    show vtCallWT (Ww.Kvw op) (Ww.Wss op) (32 * Ww.Kw10 op) f ≤
      vtCallBnd (Ww.Kvw op) (Ww.Wss op) (32 * Ww.Kw10 op) (.call f a rr)
    by_cases h1 : f = fn_idx% «shared_selector_tables» <;> simp [vtCallWT, vtCallBnd, h1, hkind.1.1]
  | callIf cnd f a =>
    simp only [Stmt.callSF, Main.Stmt.callS, Option.some.injEq] at hst
    subst hst
    simp only [vtCallKindB, Bool.and_eq_true, beq_iff_eq] at hkind
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hkind
    simp [Main.mkCall, vtCallWT, vtCallBnd]
  | dispatch x fs' a rr =>
    simp only [Stmt.callSF, Option.some.injEq] at hst
    subst hst
    obtain ⟨jj, hj, hjb, hxj⟩ := hdo _ hs
    simp only [vtCallKindB, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hkind
    have hlog : logG (σ' x) = jj := by rw [hxj]; exact logG_spec hjb
    show vtCallWT (Ww.Kvw op) (Ww.Wss op) (32 * Ww.Kw10 op) (fs'.getD (logG (σ' x)) 0) ≤
      vtCallBnd (Ww.Kvw op) (Ww.Wss op) (32 * Ww.Kw10 op) (.dispatch x fs' a rr)
    rw [hlog, List.getD_eq_getElem _ _ hj]
    obtain ⟨⟨k1, -⟩, k2⟩ := hkind _ (List.getElem_mem hj)
    simp only [vtCallWT, vtCallBnd, k1, k2, ↓reduceIte]
    exact le_foldr_maxT (List.mem_map.mpr ⟨_, List.getElem_mem hj, rfl⟩)
  | _ => simp [Stmt.callSF, Main.Stmt.callS] at hst

set_option maxRecDepth 100000 in
/-- **`verify_tables`' node within its weights, popping its honest entries (`VtPops`) and exact.** -/
theorem vt_treeOk {κ : ℕ} (_hκ : 14 ≤ κ) {H : VtHonest} (_h : H.Ok) (hs : VtShape H) (_hμ : H.μ < 32)
    (hn : H.n < 31) (B : VtBases) (S₀ : KeccakState) {ω : Opcode → FnId → ℕ} (Ww : VtWeights ω) :
    VtTreeOk fs cert κ H B S₀ Ww := by
  rintro rd t rets - - hv ⟨fp, fps, σ, ks, rfl, hq, hkT⟩
  have hg : ReadsAt rd (σ (.n (val% «verify_tables» "group_order"))) (vtGOrdW H.lm H.τ) := by
    have e := vtQ_alloc hq (j := 3) (by norm_num)
    rw [vtAllocVars_head4.2.2.2] at e
    rw [e, show vtGOrdW H.lm H.τ = [vtGKeyW H.lm H.τ, vtGSizeW H.lm H.τ, vtGBaseW H.lm H.τ, vtGOrdW H.lm H.τ].getD 3 []
      from rfl, ← ownW_getD_headT H B (vtTr fs cert fp (fps.getD 126 0)) (by norm_num)]
    exact vtQ_own hq (by norm_num)
  refine ⟨⟨fun op ↦ vt_weightT hs hn hq Ww op, vtPops_of hv hg (vtQ_loopVals hq).1⟩,
    Tree.every_node.mpr ⟨vtT_root_exact hs hq hv, ?_⟩⟩
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := hv
  rw [vt_find] at hf
  obtain rfl := Option.some.inj hf
  rw [calls_of_walk_flat vt_find vt_body vt_flat hq.2.2.2.2.2 _ es vs vt_find hw] at hkv
  refine everyKids_of_kidsT _ _ ks hkv ?_ hkT
  rw [flatCalls_length, vt_ncalls, VtKidsIn.kids, List.length_append, List.length_map, flatCalls_length,
    vtPreA_calls.1]
  simp

end
end LeanVM.Guest.B1.Tables
