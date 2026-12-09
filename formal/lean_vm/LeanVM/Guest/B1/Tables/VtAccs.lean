/-
  LeanVM.Guest.B1.Tables.VtAccs

  `verify_tables`' honest tree, re-chosen, owns its token accesses: the table sumcheck's round records' chain.
-/

module

public import LeanVM.Guest.B1.Tables.VtKSpec
public import LeanVM.Guest.B1.Shift.ShiftAccs
public import LeanVM.Guest.B1.Common.StaticAccsQ
public import LeanVM.Guest.B1.Common.ChainAccs
public import LeanVM.Guest.B1.Tables.Kids.Loop10
import LeanVM.Guest.B1.Common.StAccs
import LeanVM.Guest.B1.Tables.FlatAt
import LeanVM.Guest.B1.Tables.FlatLiftT
import LeanVM.Guest.B1.Common.PopsSeg
import LeanVM.Guest.B1.Common.KSpecNone
import LeanVM.Guest.B1.Tables.VtC.Lift
import LeanVM.Guest.B1.Tables.VtC.Calls
import LeanVM.Guest.B1.Tables.VtC.ARelIn
import LeanVM.Guest.B1.Tables.VtC.AMain
import LeanVM.Guest.B1.Tables.VtC.AWeight
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Whir.Finish
import LeanVM.Parameters.Generator
import LeanVM.Guest.KernelLit
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.Bridge.Pair

/-!
# `verify_tables`' token accesses

`verify_tables` stores its first chain's last token into round record `0` of its `zc_rounds` buffer, the table
sumcheck's loop (`verify_tables_loop0`) reads record `j` and stores record `j + 1` at each iteration, and
`verify_tables` reads record `n`; its other callees (the tail rounds and token-free functions) access no token. Its
accesses are the chain of the records `recCell R (3j)` (`vt_accs`, `chainAccs`), distinct cells of its `zc_rounds`
buffer: the re-chosen honest tree owns them (`vt_tokOwn`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.EndExec
open LeanVM.Guest.B1.Main (Layout MemL)

@[expose] public section

/-! ## The functions' static accesses -/

theorem l10_sFlatQ : l10Pre.all sFlatQ = true := by decide +kernel

theorem l10_sItems : sItems (guestTk fn_idx% «verify_tables_loop0»)
    ((fn% «verify_tables_loop0»).params.filter (guestTk fn_idx% «verify_tables_loop0»)) l10Pre =
      [.ld false (.n 11) (.n 8) 0, .ld true (.n 26) (.n 8) 3, .kid] := by decide +kernel

theorem vt_sFlatQ : vtPre.all sFlatQ = true := by decide +kernel

theorem vt_sItems : sItems (guestTk fn_idx% «verify_tables»)
    ((fn% «verify_tables»).params.filter (guestTk fn_idx% «verify_tables»)) vtPre =
      List.replicate 91 .kid ++ [.ld true (.n 1855) (.n 1939) 0, .kid, .ld false (.n 1951) (.n 1950) 0] ++
        List.replicate 2 .kid := by
  rw [sItems_eq_R _ _ _ _ fun _ => Iff.rfl]
  decide +kernel

theorem vt_sAllocs : sAllocs vtPre = vtAllocVars.map V.n := by decide +kernel

/-- A statement calling no `verify_tables_loop0`. -/
def vtNoL0B : Stmt → Bool
  | .callIf .. => false
  | s => vtCallKindB s

/-- The arguments of `verify_tables`' call of its loop. -/
def vtL0Args : List V :=
  [.n (val% «verify_tables» "s67#2"), .n (val% «verify_tables» "g_zc_n"), .n (val% «verify_tables» "zc_rounds"),
    .n (val% «verify_tables» "tabs"), .n (val% «verify_tables» "zc_rk"), .n (val% «verify_tables» "zc_cprod")]

/-- `verify_tables`' call of its loop, its statement `1943`, between calls of other functions. -/
theorem vt_split :
    vtPre.take 1943 ++ .callIf (.n (val% «verify_tables» "s67#1")) fn_idx% «verify_tables_loop0» vtL0Args ::
      vtPre.drop 1944 = vtPre := by
  have h1 : [.callIf (.n (val% «verify_tables» "s67#1")) fn_idx% «verify_tables_loop0» vtL0Args] =
      (vtPre.drop 1943).take 1 := stmtsEqb_sound (by rw [vtPre_drop]; decide +kernel)
  have h : vtPre.drop 1943 =
      .callIf (.n (val% «verify_tables» "s67#1")) fn_idx% «verify_tables_loop0» vtL0Args :: vtPre.drop 1944 := by
    rw [← List.take_append_drop 1 (vtPre.drop 1943), ← h1, List.drop_drop]
    simp only [List.singleton_append, Nat.reduceAdd]
  rw [← h, List.take_append_drop]

theorem vt_pre_noL0 : (vtPre.take 1943).all vtNoL0B = true := by decide +kernel

theorem vt_post_noL0 : (vtPre.drop 1944).all vtNoL0B = true := by rw [vtPre_drop]; decide +kernel

theorem vt_pre_calls : ((vtPre.take 1943).filter callB).length = 91 := by decide +kernel

theorem flatCalls_append (l1 l2 : List Stmt) (σ : Val) :
    flatCalls (l1 ++ l2) σ = flatCalls l1 σ ++ flatCalls l2 σ := by
  simp only [flatCalls, List.filterMap_append, List.map_append]

/-- A call of a run calling no `verify_tables_loop0` is of another function. -/
theorem flatCalls_noL0 {l : List Stmt} (hl : l.all vtNoL0B = true) {σ : Val} {c : Call} (hc : c ∈ flatCalls l σ) :
    c.f ≠ fn_idx% «verify_tables_loop0» := by
  unfold flatCalls at hc
  obtain ⟨tup, hm, rfl⟩ := List.mem_map.mp hc
  obtain ⟨s, hs, hst⟩ := List.mem_filterMap.mp hm
  have hkind := List.all_eq_true.mp hl s hs
  cases s with
  | call g a r =>
    simp only [Stmt.callSF, Main.Stmt.callS, Option.some.injEq] at hst
    subst hst
    simp only [vtNoL0B, vtCallKindB, Bool.and_eq_true, bne_iff_ne, ne_eq] at hkind
    exact hkind.1.1
  | callIf => simp [vtNoL0B] at hkind
  | dispatch x gs a r =>
    simp only [Stmt.callSF, Option.some.injEq] at hst
    subst hst
    simp only [vtNoL0B, vtCallKindB, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hkind
    simp only [mkCall]
    rw [List.getD_eq_getElem?_getD]
    cases hg : gs[logG (σ x)]? with
    | none => exact by decide
    | some g => exact (hkind g (List.mem_of_getElem? hg)).1.1
  | _ => simp [Stmt.callSF, Main.Stmt.callS] at hst

/-! ## The loop -/

/-- **An iteration of the table sumcheck's loop at round `j`**, its second cell re-chosen: it reads record `j`,
stores record `j + 1` and calls the next iteration, a phantom at the last round. -/
theorem l10_accs_step {U : FnId → List V} {ν : FnId → Val → V → E}
    (hU : U fn_idx% «verify_tables_loop0» = [.n 25]) {rd : Reader} {n : ℕ} (hn : n < 2 ^ 64 - 1) {R tabs Kp P : E}
    {d j : ℕ} {t : Memory.Tree} {rets : List E} (hjd : j + d + 1 = n) (hn' : t.name = fn_idx% «verify_tables_loop0»)
    (hv : t.Valid coreProgram rd [gen ^ j, gen ^ n, R, tabs, Kp, P] rets) :
    ∃ k0 : Memory.Tree, (t.reout U ν).accs coreProgram guestTk =
        (false, recCell R (3 * j)) :: (true, recCell R (3 * (j + 1))) :: (k0.reout U ν).accs coreProgram guestTk ∧
      (d = 0 → ∃ g σ', k0 = .phantom g σ') ∧
      (0 < d → k0.name = fn_idx% «verify_tables_loop0» ∧
        k0.Valid coreProgram rd [gen ^ (j + 1), gen ^ n, R, tabs, Kp, P] []) := by
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs kids => ?_
  simp only [Memory.Tree.name] at hn'
  subst hn'
  obtain ⟨fn, hf, hp, es, vs, hw, -, hes, hkv⟩ := hv
  rw [find_l10, Option.some.injEq] at hf
  subst hf
  rw [l10_fn.1] at hp
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.cons.injEq, and_true] at hp
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hp
  have hdo : ∀ (τ : Val), ∀ s ∈ l10Pre, DispOk τ s := fun τ s hs =>
    dispOk_of_noDisp (List.all_eq_true.mp l10_noDisp s hs)
  have hb : (fn% «verify_tables_loop0»).body = l10Pre ⧺ [.ret []] := by rw [l10_fn.2, l10Body_eq]
  have hcs : calls es = [⟨fn_idx% «verify_tables_loop0», [.n 46, .n 1, .n 2, .n 3, .n 4, .n 5], [],
      decide (σ (.n 44) ≠ 0)⟩] := by
    rw [calls_of_walk_flat find_l10 hb l10_flat (hdo σ) _ es vs find_l10 hw, flatCalls,
      filterMap_callSF l10_noDisp, l10_calls]
    rfl
  obtain ⟨-, -, -, -, -, e44, e46⟩ := l10_facts hw hes
  have m := fun a ha => hes (.atom a) (Bridge.spine_on_path _ hw a (l10_ptr_spine a ha))
  have m6 : σ (.n 6) = σ (.n 0) * σ (.n 0) := m (.mul (.n 6) (.n 0) (.n 0)) (by simp)
  have m7 : σ (.n 7) = σ (.n 6) * σ (.n 0) := m (.mul (.n 7) (.n 6) (.n 0)) (by simp)
  have m8 : σ (.n 8) = σ (.n 2) * σ (.n 7) := m (.mul (.n 8) (.n 2) (.n 7)) (by simp)
  have e8 : σ (.n 8) = R * gen ^ (3 * j) := by rw [m8, m7, m6, p2, p0, pow_mul]; ring
  have k8 : reoutVal U ν fn_idx% «verify_tables_loop0» σ (.n 8) = σ (.n 8) := reoutVal_eq (by rw [hU]; decide)
  have hwf := walk_flat (reoutVal U ν fn_idx% «verify_tables_loop0» σ) [] l10Pre l10_flat (hdo _)
  rw [← hb] at hwf
  have e44' : σ (.n 44) = gen ^ (j + 1) + gen ^ n := by rw [e44, p0, p1, pow_succ]
  rw [hcs] at hkv
  obtain _ | ⟨k0, _ | ⟨k1, ks⟩⟩ := kids
  · exact hkv.elim
  · obtain ⟨hkn0, hkv0, -⟩ := hkv
    refine ⟨k0, ?_, fun hd => ?_, fun hd => ?_⟩
    · rw [reout_node', accs_node find_l10 hwf, evAccs_flatQ _ _ _ l10_sFlatQ, l10_sItems, reoutKids_eq_map,
        List.map_cons, List.map_nil, accsKids_cons]
      simp only [realize, ldAddr, k8, e8, recCell_gen_pow, Nat.add_zero, List.append_nil,
        show 3 * j + 3 = 3 * (j + 1) by ring]
    · have ht : σ (.n 44) = 0 := by rw [e44', show j + 1 = n by omega]; exact e_add_eq_zero_iff.mpr rfl
      simp only [ht, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv0
      exact hkv0.1
    · have ht : σ (.n 44) ≠ 0 := fun ht => by
        rw [e44'] at ht
        have := gen_pow_inj (by omega) (by omega) (e_add_eq_zero_iff.mp ht)
        omega
      simp only [ht, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil, e46, p0,
        p1, p2, p3, p4, p5, ← pow_succ] at hkv0
      exact ⟨hkn0, hkv0⟩
  · exact hkv.2.2.elim

/-- **The table sumcheck's loop from round `j` on**, `d + 1` rounds left, its second cell re-chosen: each iteration
reads its record and stores the next. -/
theorem l10_accs {U : FnId → List V} {ν : FnId → Val → V → E}
    (hU : U fn_idx% «verify_tables_loop0» = [.n 25]) {rd : Reader} {n : ℕ} (hn : n < 2 ^ 64 - 1) {R tabs Kp P : E} :
    ∀ (d j : ℕ) (t : Memory.Tree) {rets : List E}, j + d + 1 = n → t.name = fn_idx% «verify_tables_loop0» →
      t.Valid coreProgram rd [gen ^ j, gen ^ n, R, tabs, Kp, P] rets →
      (t.reout U ν).accs coreProgram guestTk = rndAccs (fun i => recCell R (3 * i)) j (d + 1)
  | 0, j, t, _, hjd, hn', hv => by
    obtain ⟨k0, e, h0, -⟩ := l10_accs_step (ν := ν) (d := 0) (j := j) hU hn hjd hn' hv
    obtain ⟨g, σ', rfl⟩ := h0 rfl
    rw [e, reout_phantom, accs_phantom]
    rfl
  | d + 1, j, t, _, hjd, hn', hv => by
    obtain ⟨k0, e, -, h1⟩ := l10_accs_step (ν := ν) (d := d + 1) (j := j) hU hn hjd hn' hv
    obtain ⟨hk, hkv⟩ := h1 (by omega)
    rw [e, l10_accs hU hn d (j + 1) k0 (by omega) hk hkv, rndAccs_succ _ j (d + 1)]

/-! ## `verify_tables` -/

/-- **A callee of `verify_tables` other than its loop accesses no token**, re-chosen. -/
theorem vt_kids_nil {rd : Reader} (hfree : rd.free = true) {ν : FnId → Val → V → E} {σ : Val} {es : List Memory.Ev}
    {vs : List V} (hw : walk σ (fn% «verify_tables»).body = .ret es vs) :
    ∀ (cs : List Call) (ks : List Memory.Tree), Memory.Tree.KidsValid coreProgram rd σ cs ks →
      (∀ c ∈ cs, c ∈ calls es ∧ c.f ≠ fn_idx% «verify_tables_loop0») →
      ∀ k ∈ ks, (k.reout vtU ν).accs coreProgram guestTk = []
  | [], [], _, _, _, h => absurd h List.not_mem_nil
  | c :: cs, k :: ks, ⟨hn, hc, hks⟩, hC, k', hk' => by
    have hhead : (k.reout vtU ν).accs coreProgram guestTk = [] := by
      by_cases ht : c.taken = true
      · rw [ite_eq_left ht] at hc
        obtain ⟨hcm, hne⟩ := hC c List.mem_cons_self
        have hcal : c.f ∈ Stmt.blockCallees (fn% «verify_tables»).body :=
          walk_callees (σ := σ) _ (by rw [hw]; exact hcm)
        rcases vt_callee_kinds hcal with hl0 | htl | hpl
        · exact absurd hl0 hne
        · cases k with
          | phantom => exact hc.elim
          | node g σk b ks' =>
            simp only [Memory.Tree.name] at hn
            rw [hn, htl, reout_node']
            exact otr_accs _ _ _
        · exact accs_nil _ ((every_of_everyIn (coreProgram_plainIn vt_cover vt_plainSub vt_plainIn rd) _
            (valid_reout vtU_outOnly hfree _ hc) (by rw [name_reout, hn]; exact hpl)).mono fun _ _ h => h.1)
      · rw [ite_eq_right ht] at hc
        obtain ⟨⟨g, σ', rfl⟩, -⟩ := hc
        rw [reout_phantom, accs_phantom]
    rcases List.mem_cons.mp hk' with rfl | hk'
    · exact hhead
    · exact vt_kids_nil hfree hw cs ks hks (fun c' h => hC c' (List.mem_cons_of_mem _ h)) k' hk'
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim

theorem sizes_zc (H : VtHonest) : H.sizes.getD 91 0 = 105 := by
  unfold VtHonest.sizes
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp), List.getD_append_right _ _ _ _ (by simp [shSizes_length]),
    List.getD_append_right _ _ _ _ (by simp [shSizes_length]),
    List.getD_append_right _ _ _ _ (by simp [shSizes_length])]
  simp [shSizes_length]

theorem sizes_length (H : VtHonest) : H.sizes.length = 95 := by simp [VtHonest.sizes, shSizes_length]

variable {H : VtHonest}

section Root

variable {rd : Reader} {o : ℕ} {B : VtBases}

local notation "σh" => vtσ rd (vtW H (B.at o)) (H.args B)

/-- **`verify_tables`' honest tree, re-chosen, accesses its round records' chain.** -/
theorem vt_accs (h : H.Ok) (hs : VtShape H) (hfree : rd.free = true) (hlow : LowDef 14 rd)
    (hB : MemL rd (bufL o H.sizes (H.ownW B))) (hL : MemL rd (H.linL B)) {ν : FnId → Val → V → E}
    {bufs : List ℕ} {ks : List Memory.Tree} {args rets : List E}
    (hv : (Memory.Tree.node fn_idx% «verify_tables» σh bufs ks).Valid coreProgram rd args rets) :
    ((Memory.Tree.node fn_idx% «verify_tables» σh bufs ks).reout vtU ν).accs coreProgram guestTk =
      chainAccs (fun i => recCell (vtW H (B.at o) (val% «verify_tables» "zc_rounds")) (3 * i)) H.n := by
  set R := vtW H (B.at o) (val% «verify_tables» "zc_rounds") with hR
  obtain ⟨-, zR, zL, -, -⟩ := vt_kvals h hs hB hL
  have hn31 : H.n < 31 := by
    obtain ⟨t, ht', e⟩ := vt_n_ex hs.hr
    rw [← e]; exact hs.hτ31 t ht'
  have hroot : reoutVal vtU ν fn_idx% «verify_tables» σh = σh := by
    funext v; exact reoutVal_eq (by simp [vtU, vtL0U])
  have hm : MemLay rd (H.linL (B.at o) ++ H.ownL (B.at o)) := fun q hq ↦ (List.mem_append.mp hq).elim (hL q) (hB q)
  have hvsh := (vt_rel_completeF h hs (B.at o) hlow hm).1.1
  have hdo : ∀ s ∈ vtPre, DispOk σh s := fun s hs' => by
    cases s with
    | dispatch x gs a r =>
      obtain ⟨jj, hj, hxj, -⟩ := hvsh _ hs'
      have hok := List.all_eq_true.mp vtFlat.hcall _ hs'
      simp only [callOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact ⟨jj, hj, by omega, hxj⟩
    | _ => trivial
  have hfn : vtFlat.fn = fn% «verify_tables» := by
    have := vtFlat.hf; rw [show vtFlat.name = fn_idx% «verify_tables» from rfl, find_vtT] at this
    exact (Option.some.inj this).symm
  have hb : (fn% «verify_tables»).body = vtPre ++ [.ret vtRets] := hfn ▸ vtFlat.hb
  have hwf : walk σh (fn% «verify_tables»).body = .ret (vtPre.flatMap (flEvs σh)) vtRets := by
    rw [hb]; exact walk_flat σh vtRets vtPre vtFlat.hflat hdo
  obtain ⟨fn0, hf0, -, es, vs, hw, -, -, hkv⟩ := hv
  rw [find_vtT, Option.some.injEq] at hf0
  subst hf0
  have hcs : calls es = flatCalls vtPre σh :=
    calls_of_walk_flat vtFlat.hf vtFlat.hb vtFlat.hflat hdo _ es vs vtFlat.hf (hfn ▸ hw)
  -- the calls: `91` others, the loop's, `2` others
  set cs1 := flatCalls (vtPre.take 1943) σh with hcs1
  set cs2 := flatCalls (vtPre.drop 1944) σh with hcs2
  set c0 : Call :=
    mkCall σh (some (.n (val% «verify_tables» "s67#1")), fn_idx% «verify_tables_loop0», vtL0Args, []) with hc0
  have hsplit : calls es = cs1 ++ c0 :: cs2 := by
    rw [hcs, ← vt_split, flatCalls_append]
    rfl
  have hl1 : cs1.length = 91 := by rw [hcs1, flatCalls_length, vt_pre_calls]
  clear_value cs1 cs2 c0
  rw [hsplit] at hkv
  obtain ⟨k1, k2, rfl, hk1, hk2⟩ := kidsValid_split hkv
  obtain ⟨k0, ks2, rfl⟩ : ∃ k0 ks2, k2 = k0 :: ks2 := by
    cases k2 with
    | nil => exact hk2.elim
    | cons k0 ks2 => exact ⟨k0, ks2, rfl⟩
  obtain ⟨hkn0, hkv0, hks2⟩ := hk2
  have hmem : ∀ c ∈ cs1 ++ c0 :: cs2, c ∈ calls es := fun c hc => hsplit ▸ hc
  have hnil1 := vt_kids_nil (ν := ν) hfree hw cs1 k1 hk1 fun c hc =>
    ⟨hmem c (List.mem_append_left _ hc), flatCalls_noL0 vt_pre_noL0 (hcs1 ▸ hc)⟩
  have hnil2 := vt_kids_nil (ν := ν) hfree hw cs2 ks2 hks2 fun c hc =>
    ⟨hmem c (List.mem_append_right _ (List.mem_cons_of_mem _ hc)), flatCalls_noL0 vt_post_noL0 (hcs2 ▸ hc)⟩
  have hlen1 : k1.length = 91 := (kidsValid_length hk1).symm.trans hl1
  -- the loop's accesses
  have hloop : (k0.reout vtU ν).accs coreProgram guestTk = rndAccs (fun i => recCell R (3 * i)) 0 H.n := by
    obtain ⟨v17, v20, v21⟩ := vt_loopVals H B (B.at o) rd
    by_cases ht : c0.taken = true
    · rw [ite_eq_left ht] at hkv0
      have hnn : H.n ≠ 0 := fun h0 => by
        simp only [hc0, mkCall, decide_eq_true_eq, v20, h0, pow_zero] at ht
        exact ht (e_add_eq_zero_iff.mpr rfl)
      simp only [hc0, mkCall, vtL0Args, List.map_cons, List.map_nil] at hkv0
      rw [v21, v17, zR, ← pow_zero gen] at hkv0
      have := l10_accs (U := vtU) (ν := ν) (by simp [vtU, vtL0U]) (n := H.n) (by omega) (H.n - 1) 0 k0
        (by omega) (hkn0.trans (by rw [hc0]; rfl)) hkv0
      rwa [show H.n - 1 + 1 = H.n by omega] at this
    · rw [ite_eq_right ht] at hkv0
      obtain ⟨⟨g, σ', rfl⟩, -⟩ := hkv0
      have hn0 : H.n = 0 := by
        simp only [hc0, mkCall, decide_eq_true_eq, v20, not_not] at ht
        have := gen_pow_inj (a := 0) (b := H.n) (by omega) (by omega)
          (by rw [pow_zero]; exact e_add_eq_zero_iff.mp ht)
        omega
      rw [reout_phantom, accs_phantom, hn0]
      rfl
  -- the accesses
  rw [reout_node', hroot, accs_node find_vtT hwf, evAccs_flatQ _ _ _ vt_sFlatQ, vt_sItems, reoutKids_eq_map,
    accsKids_eq_map, List.map_map, List.map_append, List.map_cons, List.append_assoc, realize_replicate,
    List.take_left' (by rw [List.length_map, hlen1]), List.drop_left' (by rw [List.length_map, hlen1])]
  have hz1 : (k1.map (Memory.Tree.accs coreProgram guestTk ∘ Memory.Tree.reout vtU ν)).flatten = [] :=
    List.flatten_eq_nil_iff.mpr fun l hl' => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl'
      exact hnil1 k hk
  have hz2 : ∀ l ∈ ks2.map (Memory.Tree.accs coreProgram guestTk ∘ Memory.Tree.reout vtU ν), l = [] :=
    fun l hl' => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl'
      exact hnil2 k hk
  have hr2 : realize σh (List.replicate 2 .kid)
      (ks2.map (Memory.Tree.accs coreProgram guestTk ∘ Memory.Tree.reout vtU ν)) = [] := by
    have := realize_replicate (σ := σh) [] 2
      (ks2.map (Memory.Tree.accs coreProgram guestTk ∘ Memory.Tree.reout vtU ν))
    rw [List.append_nil] at this
    rw [this, List.flatten_eq_nil_iff.mpr fun l hl' => hz2 l (List.mem_of_mem_take hl')]
    simp [realize]
  rw [hz1, List.nil_append]
  simp only [List.cons_append, List.nil_append, realize, Function.comp_apply, hloop, hr2, ldAddr, zR, zL,
    recCell_gen_pow, Nat.add_zero, chainAccs]
  rfl

/-- **`verify_tables`' honest tree, re-chosen, owns its accesses**: its round records' chain, at distinct cells of
its `zc_rounds` buffer. -/
theorem vt_tokOwn (h : H.Ok) (hs : VtShape H) (hfree : rd.free = true) (hlow : LowDef 14 rd)
    (hB : MemL rd (bufL o H.sizes (H.ownW B))) (hL : MemL rd (H.linL B)) {ν : FnId → Val → V → E}
    {ks : List Memory.Tree} {args rets : List E}
    (hv : (Memory.Tree.node fn_idx% «verify_tables» σh H.sizes ks).Valid coreProgram rd args rets)
    (hR0 : (vtW H (B.at o) (val% «verify_tables» "zc_rounds")).limb 0 ≠ 0) :
    ((Memory.Tree.node fn_idx% «verify_tables» σh H.sizes ks).reout vtU ν).TokOwn coreProgram guestTk := by
  set R := vtW H (B.at o) (val% «verify_tables» "zc_rounds") with hR
  obtain ⟨-, zR, -, -, -⟩ := vt_kvals h hs hB hL
  have hn31 : H.n < 31 := by
    obtain ⟨t, ht', e⟩ := vt_n_ex hs.hr
    rw [← e]; exact hs.hτ31 t ht'
  have hinj : ∀ i ≤ H.n, ∀ i' ≤ H.n, recCell R (3 * i) = recCell R (3 * i') → i = i' := 
      fun i hi i' hi' e => by
    have e' := mul_left_cancel₀ hR0 e
    have := gpow_injOn (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega) e'
    omega
  have hacc := vt_accs (ν := ν) h hs hfree hlow hB hL hv
  have hroot : reoutVal vtU ν fn_idx% «verify_tables» σh = σh := by
    funext v; exact reoutVal_eq (by simp [vtU, vtL0U])
  have hm : MemLay rd (H.linL (B.at o) ++ H.ownL (B.at o)) := fun q hq ↦ (List.mem_append.mp hq).elim (hL q) (hB q)
  have hvsh := (vt_rel_completeF h hs (B.at o) hlow hm).1.1
  have hdo : ∀ s ∈ vtPre, DispOk σh s := fun s hs' => by
    cases s with
    | dispatch x gs a r =>
      obtain ⟨jj, hj, hxj, -⟩ := hvsh _ hs'
      have hok := List.all_eq_true.mp vtFlat.hcall _ hs'
      simp only [callOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact ⟨jj, hj, by omega, hxj⟩
    | _ => trivial
  have hfn : vtFlat.fn = fn% «verify_tables» := by
    have := vtFlat.hf; rw [show vtFlat.name = fn_idx% «verify_tables» from rfl, find_vtT] at this
    exact (Option.some.inj this).symm
  have hb : (fn% «verify_tables»).body = vtPre ++ [.ret vtRets] := hfn ▸ vtFlat.hb
  have hwf : walk σh (fn% «verify_tables»).body = .ret (vtPre.flatMap (flEvs σh)) vtRets := by
    rw [hb]; exact walk_flat σh vtRets vtPre vtFlat.hflat hdo
  have hs91 : H.sizes[91]? = some 105 := by
    have e := sizes_zc H
    rw [List.getD_eq_getElem?_getD] at e
    cases h91 : H.sizes[91]? with
    | none => rw [List.getElem?_eq_none_iff, sizes_length] at h91; omega
    | some x => rw [h91, Option.getD_some] at e; rw [e]
  have ha91 : (vtAllocVars.map V.n)[91]? = some (.n (val% «verify_tables» "zc_rounds")) := by
    obtain ⟨e, -⟩ := vtAllocVars_Z
    rw [List.getD_eq_getElem?_getD] at e
    rw [List.getElem?_map]
    cases h91 : vtAllocVars[91]? with
    | none => rw [List.getElem?_eq_none_iff, vtAllocVars_length] at h91; omega
    | some x => rw [h91, Option.getD_some] at e; rw [e]; rfl
  have hzc : (V.n (val% «verify_tables» "zc_rounds"), 105) ∈ (vtAllocVars.map V.n).zip H.sizes :=
    List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨ha91, hs91⟩)
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · rw [hacc] at hx
    obtain ⟨i, hi, e⟩ := chainAccs_addr hx
    rw [e, reout_node', hroot, bufAddrs_node]
    left
    refine ⟨(.n (val% «verify_tables» "zc_rounds"), 105), ?_, 3 * i, by omega, ?_⟩
    · rw [LeanVM.Guest.Memory.events_node find_vtT hwf,
        allocDsts_flatQ vt_sFlatQ, vt_sAllocs]
      exact hzc
    · exact (congrArg (fun x : E => x.limb 0 * addressOfIndex (3 * i)) zR).symm
  · rw [hacc]; exact (chainAccs_ok hinj).1
  · rw [hacc]; exact (chainAccs_ok hinj).2

end Root

end
end LeanVM.Guest.B1.Tables
