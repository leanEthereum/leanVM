/-
  LeanVM.Guest.B1.Digest.AnyPlain

  `child_claim_list_any`'s tree reads, but its token loads, only its claims' coverage slots and cells: each claim
  through its popped index into the caller's coverage table and claims table.
-/

module

public import LeanVM.Guest.B1.Digest.ChildPtrs
public import LeanVM.Guest.B1.Digest.AnyOwn
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.child_claim_list_any
import Mathlib.Tactic.Ring

/-!
# The walk by hinted indices' plain reads

A child's list on `n` claims at slots `o j` of a coverage table at `g^rg` and a claims table at `g^eP`, its indices
popped: every read of its walk's tree but a token load is a coverage word `rg + o j` or a cell
`eP + 2 o j + c` (`Tree.PlainAt`): each function reads through its claims' pointers (`anyPtrs`, decided on its body):
a frame loop its frame's claims (`anyLoop_plain`), a last claims' function its claims (`anyLast_plain`),
`child_claim_list_any` its first frame's (`any_plain`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Main (spliceS)

@[expose] public section

/-! ## The frame loops -/

theorem any_loops_via :
    (fn% «child_claim_list_any_loop0»).body.dropLast.all (plainVia (tb anyLoopBits)
      (anyPtrs (leadAtoms (fn% «child_claim_list_any_loop0»).body) (.n 3) (.n 4) claimGroup)) = true ∧
    (fn% «child_claim_list_any_loop1»).body.dropLast.all (plainVia (tb anyLoop1Bits)
      (anyPtrs (leadAtoms (fn% «child_claim_list_any_loop1»).body) (.n 3) (.n 4) claimBig)) = true ∧
    (fn% «child_claim_list_any_loop2»).body.dropLast.all (plainVia (tb anyLoopBits)
      (anyPtrs (leadAtoms (fn% «child_claim_list_any_loop2»).body) (.n 3) (.n 4) claimGroup)) = true := by
  decide +kernel

/-- **A frame loop of the walk by hinted indices from iteration `j`, `d + 1` iterations left**: it pops
`G (d + 1)` entries; popping the indices of claims `I0 + G j ..< I0 + G (j + d + 1)`, it reads, but its tokens,
only their coverage words and cells. -/
theorem anyLoop_plain {L : FnId} {fn : Fn} {B : ℕ} {rec tin tout cond m k1 nx k2 : V} {G : ℕ}
    (hfind : coreProgram.find? L = some fn) (hok : AnyLoopOk L fn B rec tin tout cond m k1 nx k2 G = true)
    (hvia : fn.body.dropLast.all (plainVia (tb B) (anyPtrs (leadAtoms fn.body) (.n 3) (.n 4) G)) = true)
    {tk : FnId → V → Bool} (htk : ∀ v, tk L v = tb B v) {rdm : Reader} {M eP rg I0 n : ℕ} {o : ℕ → ℕ}
    {X : ℕ → Prop} (hM : M < 2 ^ 64 - 1) (hN : I0 + G * M ≤ n) (hRc : ∀ j < n, X (rg + o j))
    (hRe : ∀ j < n, ∀ c < claimCells, X (eP + claimCells * o j + c)) {cv mk lg : E} :
    ∀ (d j : ℕ) (t : Tree), j + d + 1 = M → t.name = L →
      t.Valid coreProgram rdm [gen ^ j, gen ^ M, cv, gen ^ eP, gen ^ rg, mk, lg] [] →
      (t.pops coreProgram rdm).length = G * (d + 1) ∧
      (t.pops coreProgram rdm = idxPops o (I0 + G * j) (G * (d + 1)) → t.PlainAt coreProgram tk X) := by
  obtain ⟨hpar, hbody, hlp, hst, hfl, hcs, -, hk1, hmm, hcond, hk2, hnx, -, -, -, hW, -⟩ := AnyLoopOk.parts hok
  set as := leadAtoms fn.body with has
  have hstruct : ∀ σ, walk σ fn.body = .ret (fn.body.dropLast.flatMap (flEvs σ)) [] := fun σ => by
    rw [hbody, walk_straight σ [] _ hst, flEvs_straight σ _ hst, List.dropLast_concat]
  have hown : ∀ (σ : Val) (ks : List (List Pop)), splice rdm σ (fn.body.dropLast.flatMap (flEvs σ)) ks =
      (as.flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ)) ++ ks.headD [] := by
    intro σ ks
    have he : flEvs σ (.callIf cond L [nx, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6]) =
        [.inK cond, if σ cond = 0 then .skip L [nx, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6]
          else .call L [nx, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6] []] := rfl
    rw [hlp, List.flatMap_append, atoms_flEvs, List.flatMap_cons, List.flatMap_nil, List.append_nil, he,
      splice_append_of_calls_nil _ _ (vp_calls_atoms as), vp_evPops_atoms, flatMap_atom_pops]
    congr 1
    split <;> simp [splice]
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro j t hjd hn hv
    cases t with
    | phantom => exact hv.elim
    | node f σ bufs kids => ?_
    simp only [Tree.name] at hn
    subst f
    obtain ⟨fn, hf', hp, es, vs, hw, -, hes, hk⟩ := hv
    rw [hfind, Option.some.injEq] at hf'
    subst hf'
    rw [hpar] at hp
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := hp
    have hw0 := hw
    rw [hstruct σ, Out.ret.injEq] at hw0
    obtain ⟨rfl, rfl⟩ := hw0
    have hat : ∀ a ∈ as, a.Holds rdm σ := fun a ha =>
      lead_holds hw hes (List.any_eq_true.mpr ⟨a, ha, atomEqb_self a⟩)
    have vnx : σ nx = gen ^ (j + 1) := by
      rw [mono_sound hat 40, (List.isPerm_iff.mp hnx).map σ |>.prod_eq]
      simp [p0, const_sound hk2 hat, word_gen, pow_succ]
    have vcond : σ cond = gen ^ (j + 1) + gen ^ M := by
      rw [add_sound hcond hat, mono_sound hat 40 m, (List.isPerm_iff.mp hmm).map σ |>.prod_eq]
      simp [p0, p1, const_sound hk1 hat, word_gen, pow_succ]
    have hpk : (Memory.Tree.node L σ bufs kids).pops coreProgram rdm =
        (as.flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ)) ++
          (Tree.popsKids coreProgram rdm kids).headD [] := by
      rw [Tree.pops_node hfind (hstruct σ), hown]
    have hlenW : ((as.flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ))).length = G := by
      rw [List.length_map, hW]
    have hsplit : ∀ (P : List Pop) (D : ℕ), (as.flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ)) ++ P =
        idxPops o (I0 + G * j) (G * (D + 1)) →
        (as.flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ)) = idxPops o (I0 + G * j) G ∧
          P = idxPops o (I0 + G * (j + 1)) (G * D) := by
      intro P D h
      rw [show G * (D + 1) = G + G * D by ring, ← idxPops_append,
        show I0 + G * j + G = I0 + G * (j + 1) by ring] at h
      exact List.append_inj h (by rw [hlenW, length_idxPops])
    have hplain : (as.flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ)) = idxPops o (I0 + G * j) G →
        ∀ e ∈ (Memory.Tree.node L σ bufs kids).events coreProgram, ∀ A ∈ e.plainAddrs (tk L) σ,
          ∃ i, A = addressOfIndex i ∧ X i := by
      intro hpo
      rw [Memory.events_node hfind (hstruct σ), funext htk]
      refine plain_via hfl hvia (anyPtrs_in hat hpo ?_ p4 p3 hRc hRe)
      have : G * (j + 1) ≤ G * M := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at this; omega
    have hcalls : calls (fn.body.dropLast.flatMap (flEvs σ)) =
        [⟨L, [nx, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6], [], decide (σ cond ≠ 0)⟩] := by
      rw [← flEvs_straight σ _ hst, (straight_parts σ _ hst).2.2.2, hcs]; rfl
    rw [hcalls] at hk
    obtain _ | ⟨k, _ | ⟨k', ks⟩⟩ := kids
    · exact hk.elim
    · obtain ⟨hkn, hkv, -⟩ := hk
      by_cases hlast : j + 1 = M
      · first
        | exact absurd hjd (by omega)
        | (have hc0 : σ cond = 0 := vcond.trans (hlast ▸ CharTwo.add_self_eq_zero _)
           simp only [hc0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
           obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
           have hpk' : (Memory.Tree.node L σ bufs [Memory.Tree.phantom g σk]).pops coreProgram rdm =
               (as.flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ)) ++ [] := by
             rw [hpk, Tree.popsKids, Tree.popsKids, Tree.pops]; rfl
           refine ⟨by rw [hpk', List.append_nil, hlenW]; ring, fun hpo => ?_⟩
           obtain ⟨hpo1, -⟩ := hsplit [] 0 (by rw [← hpk']; exact hpo)
           refine plainAt_node (hplain hpo1) fun k' hk' => ?_
           rw [List.mem_singleton] at hk'
           subst hk'
           exact plainAt_phantom)
      · first
        | exact absurd hjd (by omega)
        | (have hc0 : σ cond ≠ 0 := fun h => absurd ((gen_add_gen_eq_zero (by omega) hM).mp (vcond ▸ h)) (by omega)
           simp only [hc0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
           rw [vnx, p1, p2, p3, p4, p5, p6] at hkv
           obtain ⟨hkl, hkk⟩ := ih (j + 1) k (by omega) hkn hkv
           have hpk' : (Memory.Tree.node L σ bufs [k]).pops coreProgram rdm =
               (as.flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ)) ++ k.pops coreProgram rdm := by
             rw [hpk, Tree.popsKids, Tree.popsKids]; rfl
           refine ⟨by rw [hpk', List.length_append, hlenW, hkl]; ring, fun hpo => ?_⟩
           obtain ⟨hpo1, hpo2⟩ := hsplit _ (d + 1) (by rw [← hpk']; exact hpo)
           refine plainAt_node (hplain hpo1) fun k' hk' => ?_
           rw [List.mem_singleton] at hk'
           subst hk'
           exact hkk hpo2)
    · exact hk.2.2.elim

/-! ## The last claims -/

/-- A last claims' function reads, but its token, only through its claims' pointers from its second and third
parameters. -/
noncomputable def anyLastViaOk (fn : Fn) (k B : ℕ) : Bool :=
  match atomsRet fn.body, fn.params with
  | some (as, _), [_, p1, p2, _, _] => (as.map Stmt.atom).all (plainVia (tb B) (anyPtrs as p1 p2 k))
  | _, _ => false

theorem ccaLast_viaOk : (List.range claimGroup).all (fun k => (List.range 2).all fun f =>
    anyLastViaOk (ccaLastFn k f) k (anyLastBits k f)) = true := by
  decide +kernel

/-- **A last claims' node of the walk by hinted indices**: on `[st, g^eP, g^rg, marks, last_g]` popping the indices
of claims `S ..< S + k`, it reads, but its token, only their coverage words and cells. -/
theorem anyLast_plain {tk : FnId → V → Bool} (hK : AnyKinds tk) {k f : ℕ} (hk : k < claimGroup) (hf : f < 2)
    {rdm : Reader} {t : Tree} {st mk lg : E} {rets : List E} {eP rg S n : ℕ} {o : ℕ → ℕ} {X : ℕ → Prop}
    (hn : t.name = ccaLastIdx k f + 1) (hv : t.Valid coreProgram rdm [st, gen ^ eP, gen ^ rg, mk, lg] rets)
    (hpo : t.pops coreProgram rdm = idxPops o S k) (hSk : S + k ≤ n) (hRc : ∀ j < n, X (rg + o j))
    (hRe : ∀ j < n, ∀ c < claimCells, X (eP + claimCells * o j + c)) : t.PlainAt coreProgram tk X := by
  have hok := List.all_eq_true.mp (List.all_eq_true.mp ccaLast_viaOk k (List.mem_range.mpr hk)) f
    (List.mem_range.mpr hf)
  have htk : tk (ccaLastIdx k f + 1) = tb (anyLastBits k f) := funext (hK.2.2.2.2.2.2 k hk f hf)
  obtain ⟨as, vs, p0, p1, p2, p3, p4, has, hpar, hok'⟩ : ∃ as vs p0 p1 p2 p3 p4,
      atomsRet (ccaLastFn k f).body = some (as, vs) ∧ (ccaLastFn k f).params = [p0, p1, p2, p3, p4] ∧
      (as.map Stmt.atom).all (plainVia (tb (anyLastBits k f)) (anyPtrs as p1 p2 k)) = true := by
    unfold anyLastViaOk at hok
    split at hok
    · exact ⟨_, _, _, _, _, _, _, by assumption, by assumption, hok⟩
    · exact absurd hok (by simp)
  have hfind := ccaLast_find (f := f) hk
  have hbody : (ccaLastFn k f).body = as.map Stmt.atom ++ [.ret vs] := atomsRet_eq has
  have hstruct : ∀ σ, walk σ (ccaLastFn k f).body = .ret ((as.map Stmt.atom).flatMap (flEvs σ)) vs := fun σ => by
    rw [atoms_flEvs, hbody, vp_walk_atoms]
    simp [walk, walk1, Out.seq, Out.pre]
  cases t with
  | phantom => exact hv.elim
  | node g σ bufs ks =>
    simp only [Tree.name] at hn
    subst g
    have hv0 := hv
    obtain ⟨fn', hf', hp, es, vs', hw, -, hes, -⟩ := hv
    rw [hfind, Option.some.injEq] at hf'
    subst hf'
    have hw0 := hw
    rw [hstruct σ, Out.ret.injEq] at hw0
    obtain ⟨rfl, rfl⟩ := hw0
    obtain rfl : ks = [] := kids_nil_of_atoms hfind has hv0
    rw [hpar] at hp
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨-, h1, h2, -, -⟩ := hp
    have hat : ∀ a ∈ as, a.Holds rdm σ := fun a ha =>
      hes (.atom a) (by rw [atoms_flEvs]; exact List.mem_map_of_mem ha)
    have hw' : walk σ (ccaLastFn k f).body = .ret (as.map Ev.atom) vs := by rw [hstruct σ, atoms_flEvs]
    have hpops : (as.flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ)) = idxPops o S k := by
      rw [← flatMap_atom_pops, ← hpo, Tree.pops_node hfind hw', ← vp_evPops_atoms,
        ← splice_nil_of_calls _ (vp_calls_atoms as)]
      rfl
    refine plainAt_node ?_ fun k hk => (List.not_mem_nil hk).elim
    rw [Memory.events_node hfind (hstruct σ), htk]
    exact plain_via (all_atom_sFlat as) hok' (anyPtrs_in hat hpops hSk h2 h1 hRc hRe)

/-! ## The walk -/

theorem anSel_via :
    anSel0.all (plainVia (tb anyBits) []) = true ∧
    anSel1.all (plainVia (tb anyBits) (anyPtrs (atomsIn anSel1) (.n (val% «child_claim_list_any» "entries_ptr"))
      (.n (val% «child_claim_list_any» "region")) claimGroup)) = true ∧
    anSel2.all (plainVia (tb anyBits) (anyPtrs (atomsIn anSel2) (.n (val% «child_claim_list_any» "entries_ptr"))
      (.n (val% «child_claim_list_any» "region")) claimBig)) = true := by
  decide +kernel

/-- **A valid `child_claim_list_any` tree of honest shape** on `n` claims at slots `o j` of a coverage table at
`g^rg` and a claims table at `g^eP`, popping their indices, reads, but its tokens, only those claims' coverage
words and cells. -/
theorem any_plain {tk : FnId → V → Bool} (hK : AnyKinds tk) {n eP rg : ℕ} {o : ℕ → ℕ} (hn0 : 0 < n)
    (hn : n < 2 ^ 23) {rdm : Reader} {t : Tree} {base lim : E} {rets : List E}
    (hv : t.Valid coreProgram rdm [gen ^ eP, gen ^ rg, base, lim, gen ^ bigsOf n, gen ^ groupsOf n,
      gen ^ (n % claimGroup)] rets)
    (hH : anyHonest n t) (hpo : t.pops coreProgram rdm = idxPops o 0 n) {X : ℕ → Prop}
    (hRc : ∀ j < n, X (rg + o j)) (hRe : ∀ j < n, ∀ c < claimCells, X (eP + claimCells * o j + c)) :
    t.PlainAt coreProgram tk X := by
  obtain ⟨σ, ks, rfl, hQ, hcs, -, -⟩ := hH
  obtain ⟨hb, hg, hr, -, h1, h0⟩ := hQ
  obtain ⟨fn', hf', hp, es, vs, hw, -, hes, hk⟩ := hv
  rw [an_find] at hf'
  obtain rfl := Option.some.inj hf'
  have hr17 : n % claimGroup < 17 := Nat.mod_lt _ (by decide)
  have hwalk := an_walk σ hr hr17
  have hw' := hw
  rw [hwalk] at hw'
  obtain ⟨rfl, rfl⟩ := Out.ret.inj hw'
  rw [hcs _ _ _ an_find hw] at hk
  have hpk := hpo
  rw [Tree.pops_node an_find hwalk] at hpk
  rw [an_params] at hp
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
  obtain ⟨pe, pr, -, -, -, -, -⟩ := hp
  obtain ⟨c36, cC, c38, cC2, -, -, f0, f1, f2, -⟩ := any_ownOk
  obtain ⟨w1, w2, sk0, sk1, sk2, -⟩ := any_ownOk2
  obtain ⟨fl0, fl1, fl2⟩ := anSel_flatND
  obtain ⟨v0, v1, v2⟩ := anSel_via
  obtain ⟨lv0, lv1, lv2⟩ := any_loops_via
  have htk : tk fn_idx% «child_claim_list_any» = tb anyBits := funext hK.2.2.1
  set a := bigsOf n with ha
  set b := groupsOf n with hb'
  set r := n % claimGroup with hr'
  have hn' : n = claimBig * a + claimGroup * b + r := by
    simp only [ha, hb', hr', bigsOf, groupsOf, claimBig, claimGroup]; omega
  have hb8 : b < 8 := by simp only [hb', groupsOf]; omega
  have hpre : ∀ a' ∈ atomsIn anPre, a'.Holds rdm σ := by
    have hsub : ∀ l : List Stmt, (∀ e ∈ l.flatMap (flEvs σ), e.Holds rdm σ) → ∀ l', l = anPre ++ l' →
        ∀ a' ∈ atomsIn anPre, a'.Holds rdm σ := fun l h l' e a' ha' => by
      subst e
      exact atoms_hold_of (l := anPre ++ l') h a' (by rw [atomsIn_append]; exact List.mem_append_left _ ha')
    split_ifs at hes
    · exact hsub _ hes _ rfl
    · exact hsub _ hes _ rfl
    · exact hsub _ hes _ rfl
  have hC : σ anC = 0 ↔ a = 0 := by
    rw [add_sound cC hpre, const_sound c36 hpre]
    exact one_add_ne hb (by simp only [ha, bigsOf]; omega)
  -- the node's own reads, on the run it selects
  have hownS : ∀ (sel : List Stmt) (ptrs : List (V × ℕ × ℕ)), sel.all sFlat = true →
      sel.all (plainVia (tb anyBits) ptrs) = true →
      (if σ anC = 0 then (if σ anC2 = 0 then anSel0 else anSel1) else anSel2) = sel → PtrsIn σ ptrs X →
      ∀ e ∈ (Memory.Tree.node fn_idx% «child_claim_list_any» σ (anyBufs n σ) ks).events coreProgram,
        ∀ A ∈ e.plainAddrs (tk fn_idx% «child_claim_list_any») σ, ∃ i, A = addressOfIndex i ∧ X i := by
    intro sel ptrs hfl hvia hsel hX
    rw [Memory.events_node an_find hwalk, hsel, htk]
    exact plain_via hfl hvia hX
  have hpops : ∀ sel : List Stmt, sel.all flatND = true →
      (if σ anC = 0 then (if σ anC2 = 0 then anSel0 else anSel1) else anSel2) = sel →
      spliceS rdm σ (sel.filterMap popSD) (Tree.popsKids coreProgram rdm ks) = idxPops o 0 n := by
    intro sel hfl hsel
    rw [← splice_flatND _ hfl, ← hsel]; exact hpk
  -- the last claims, on the list's last claims
  have htl : ∀ (f : ℕ) (k : Tree) (rets' : List E), f < 2 → lastIdx n = claimGroup * f + r →
      k.name = cclNames[lastIdx n]! →
      k.Valid coreProgram rdm [σ (.n (val% «child_claim_list_any» "last")),
        σ (.n (val% «child_claim_list_any» "entries_ptr")), σ (.n (val% «child_claim_list_any» "region")),
        σ (.n (val% «child_claim_list_any» "tail_base")), σ (.n (val% «child_claim_list_any» "last_g"))] rets' →
      k.pops coreProgram rdm = idxPops o (claimBig * a + claimGroup * b) r → k.PlainAt coreProgram tk X := by
    intro f k rets' hf hfi hkn hkv hkp
    have hname : k.name = ccaLastIdx r f + 1 := by
      rw [hkn, cclNames_getElem! _ (lastIdx_lt34 n), hfi, cclNames_idx _ hr17 _ hf]
    rw [pe, pr] at hkv
    exact anyLast_plain hK hr17 hf hname hkv hkp (by omega) hRc hRe
  have hfirst : ∀ (sel : List Stmt) (G : ℕ), (∀ e ∈ sel.flatMap (flEvs σ), e.Holds rdm σ) → G ≤ n →
      ((atomsIn sel).flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ)) = idxPops o 0 G →
      PtrsIn σ (anyPtrs (atomsIn sel) (.n (val% «child_claim_list_any» "entries_ptr"))
        (.n (val% «child_claim_list_any» "region")) G) X :=
    fun sel G hes' hGn hp0 => anyPtrs_in (atoms_hold_of hes') hp0 (by omega) pr pe hRc hRe
  by_cases ha0 : a = 0
  · have hC0 : σ anC = 0 := hC.mpr ha0
    rw [ite_eq_left hC0] at hes
    have hz : ∀ a' ∈ atomsIn anZpre, a'.Holds rdm σ := by
      have hsub : ∀ z : List Stmt, (∀ e ∈ (anPre ++ .ite anC [] [] :: (anZpre ++ z)).flatMap (flEvs σ),
          e.Holds rdm σ) → ∀ a' ∈ atomsIn anZpre, a'.Holds rdm σ := fun z h a' ha' =>
        atoms_hold_of h a' (by
          rw [atomsIn_append, show atomsIn (Stmt.ite anC [] [] :: (anZpre ++ z)) = atomsIn anZpre ++ atomsIn z by
            rw [← atomsIn_append]; rfl]
          exact List.mem_append_right _ (List.mem_append_left _ ha'))
      split_ifs at hes
      · exact hsub (.ite anC2 [] [] :: (anZ1 ++ anPost)) hes
      · exact hsub (.ite anC2 [] [] :: (anZ2 ++ anPost)) hes
    have hC2 : σ anC2 = 0 ↔ b = 0 := by
      rw [add_sound cC2 hz, const_sound c38 hz]
      exact one_add_ne hg (by simp only [hb', groupsOf]; omega)
    by_cases hb0 : b = 0
    · -- the fresh last claims
      have hC2' : σ anC2 = 0 := hC2.mpr hb0
      have hsel : (if σ anC = 0 then (if σ anC2 = 0 then anSel0 else anSel1) else anSel2) = anSel0 := by
        simp [hC0, hC2']
      simp only [anyCalls, ← ha, ← hb', ha0, hb0, ↓reduceIte, anyLast] at hk
      obtain ⟨k, rfl⟩ : ∃ k, ks = [k] := by
        have := B1.kidsValid_length hk
        simp only [List.length_cons, List.length_nil] at this
        match ks, this with
        | [k], _ => exact ⟨k, rfl⟩
      obtain ⟨hkn, hkv, -⟩ := hk
      simp only [ite_true, List.map_cons, List.map_nil] at hkv
      have hkp : k.pops coreProgram rdm = idxPops o (claimBig * a + claimGroup * b) r := by
        have := hpops anSel0 fl0 hsel
        rw [sk0, show ([none] : List (Option (String × Dest))) = (([] : List (String × Dest)).map some ++
          List.replicate 1 none) from rfl, spliceS_wits] at this
        simp only [List.map_nil, List.nil_append, List.range_one, List.map_cons, Tree.popsKids, List.getD_cons_zero,
          List.flatten_cons, List.flatten_nil, List.append_nil] at this
        rw [this]
        refine idxPops_congr o (by rw [ha0, hb0]; simp) ?_
        rw [ha0, hb0] at hn'; simpa using hn'
      have hfi : lastIdx n = claimGroup * 1 + r := by
        unfold lastIdx
        rw [ite_eq_left (show bigsOf n = 0 ∧ groupsOf n = 0 from ⟨ha0, hb0⟩), Nat.mul_one]
      refine plainAt_node (hownS anSel0 [] f0 v0 hsel fun q hq => (List.not_mem_nil hq).elim) fun k' hk' => ?_
      rw [List.mem_singleton] at hk'
      subst hk'
      exact htl 1 _ _ (by norm_num) hfi hkn hkv hkp
    · -- a first group frame, the groups' loop, the last claims
      have hC2' : σ anC2 ≠ 0 := fun h => hb0 (hC2.mp h)
      have hsel : (if σ anC = 0 then (if σ anC2 = 0 then anSel0 else anSel1) else anSel2) = anSel1 := by
        simp [hC0, hC2']
      rw [ite_eq_right hC2'] at hes
      simp only [anyCalls, ← ha, ← hb', ha0, hb0, ↓reduceIte, anyLast] at hk
      obtain ⟨k1, k2, rfl⟩ : ∃ k1 k2, ks = [k1, k2] := by
        have := B1.kidsValid_length hk
        simp only [List.length_cons, List.length_nil] at this
        match ks, this with
        | [k1, k2], _ => exact ⟨k1, k2, rfl⟩
      obtain ⟨hn1, hv1, hn2, hv2, -⟩ := hk
      simp only [ite_true, List.map_cons, List.map_nil] at hv2
      have hloop : (k1.pops coreProgram rdm).length = claimGroup * (b - 1) ∧
          (k1.pops coreProgram rdm = idxPops o claimGroup (claimGroup * (b - 1)) → k1.PlainAt coreProgram tk X) := by
        by_cases hb1 : b = 1
        · simp only [hb1, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hv1
          obtain ⟨⟨g, σk, rfl⟩, -⟩ := hv1
          exact ⟨by rw [Tree.pops, hb1]; rfl, fun _ => plainAt_phantom⟩
        · simp only [hb1, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hv1
          rw [(h0 ha0), hg, pe, pr, ← pow_one gen] at hv1
          have := anyLoop_plain any_find0 any_loop0_ok lv0 hK.2.2.2.1 (M := b) (I0 := 0) (n := n) (o := o)
            (by omega) (by simp only [claimBig, claimGroup] at hn' ⊢; omega) hRc hRe (b - 2) 1 k1 (by omega) hn1 hv1
          rwa [show b - 2 + 1 = b - 1 by omega, show 0 + claimGroup * 1 = claimGroup by ring] at this
      have hsplit := hpops anSel1 fl1 hsel
      rw [sk1, show ([none, none] : List (Option (String × Dest))) = List.replicate 2 none from rfl,
        spliceS_wits] at hsplit
      simp only [Tree.popsKids] at hsplit
      rw [flatten_range2] at hsplit
      rw [show idxPops o 0 n = idxPops o 0 (n - 0) by rw [Nat.sub_zero],
        idxPops_split3 o (A := claimGroup) (B := claimGroup * (b - 1)) (C := r)
          (by simp only [claimGroup, claimBig] at hn' ⊢; rw [ha0] at hn'; omega)] at hsplit
      obtain ⟨hp0, hp12⟩ := List.append_inj hsplit (by rw [List.length_map, w1, length_idxPops])
      obtain ⟨hp1, hp2⟩ := List.append_inj hp12 (by rw [hloop.1, length_idxPops])
      have hfi : lastIdx n = claimGroup * 0 + r := by
        unfold lastIdx
        rw [ite_eq_right (show ¬(bigsOf n = 0 ∧ groupsOf n = 0) from fun h => hb0 h.2), Nat.mul_zero, Nat.zero_add]
      refine plainAt_node (hownS anSel1 _ f1 v1 hsel (hfirst anSel1 claimGroup hes
        (by simp only [claimGroup, claimBig] at hn' ⊢; omega) hp0)) fun k' hk' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
      rcases hk' with rfl | rfl
      · exact hloop.2 (by rw [hp1, Nat.zero_add])
      · exact htl 0 _ _ (by norm_num) hfi hn2 hv2
          (by rw [hp2]; exact idxPops_congr o (by rw [ha0]; simp only [claimGroup, claimBig]; omega) rfl)
  · -- a first big frame, the big frames' loop, the groups' loop, the last claims
    have hC0 : σ anC ≠ 0 := fun h => ha0 (hC.mp h)
    have hsel : (if σ anC = 0 then (if σ anC2 = 0 then anSel0 else anSel1) else anSel2) = anSel2 := by
      simp [hC0]
    rw [ite_eq_right hC0] at hes
    obtain ⟨hq1, hq2⟩ := h1 ha0
    simp only [anyCalls, ← ha, ← hb', ha0, ↓reduceIte, anyLast] at hk
    obtain ⟨k1, k2, k3, rfl⟩ : ∃ k1 k2 k3, ks = [k1, k2, k3] := by
      have := B1.kidsValid_length hk
      simp only [List.length_cons, List.length_nil] at this
      match ks, this with
      | [k1, k2, k3], _ => exact ⟨k1, k2, k3, rfl⟩
    obtain ⟨hn1, hv1, hn2, hv2, hn3, hv3, -⟩ := hk
    simp only [ite_true, List.map_cons, List.map_nil] at hv3
    have ha' : a < 2 ^ 23 := by simp only [ha, bigsOf]; omega
    have hloop1 : (k1.pops coreProgram rdm).length = claimBig * (a - 1) ∧
        (k1.pops coreProgram rdm = idxPops o claimBig (claimBig * (a - 1)) → k1.PlainAt coreProgram tk X) := by
      by_cases ha1 : a = 1
      · simp only [ha1, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hv1
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hv1
        exact ⟨by rw [Tree.pops, ha1]; rfl, fun _ => plainAt_phantom⟩
      · simp only [ha1, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hv1
        rw [hq1, hb, pe, pr, ← pow_one gen] at hv1
        have := anyLoop_plain any_find1 any_loop1_ok lv1 hK.2.2.2.2.1 (M := a) (I0 := 0) (n := n) (o := o)
          (by omega) (by simp only [claimBig, claimGroup] at hn' ⊢; omega) hRc hRe (a - 2) 1 k1 (by omega) hn1 hv1
        rwa [show a - 2 + 1 = a - 1 by omega, show 0 + claimBig * 1 = claimBig by ring] at this
    have hloop2 : (k2.pops coreProgram rdm).length = claimGroup * b ∧
        (k2.pops coreProgram rdm = idxPops o (claimBig * a) (claimGroup * b) → k2.PlainAt coreProgram tk X) := by
      by_cases hb0 : b = 0
      · simp only [hb0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hv2
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hv2
        exact ⟨by rw [Tree.pops, hb0]; rfl, fun _ => plainAt_phantom⟩
      · simp only [hb0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hv2
        rw [hq2, hg, pe, pr, ← pow_zero gen] at hv2
        have := anyLoop_plain any_find2 any_loop2_ok lv2 hK.2.2.2.2.2.1 (M := b) (I0 := claimBig * a) (n := n)
          (o := o) (by omega) (by simp only [claimBig, claimGroup] at hn' ⊢; omega) hRc hRe (b - 1) 0 k2 (by omega)
          hn2 hv2
        rwa [show b - 1 + 1 = b by omega, show claimBig * a + claimGroup * 0 = claimBig * a by ring] at this
    have hsplit := hpops anSel2 fl2 hsel
    rw [sk2, show ([none, none, none] : List (Option (String × Dest))) = List.replicate 3 none from rfl,
      spliceS_wits] at hsplit
    simp only [Tree.popsKids] at hsplit
    rw [flatten_range3] at hsplit
    rw [show idxPops o 0 n = idxPops o 0 claimBig ++ idxPops o (0 + claimBig) (n - claimBig) by
      rw [idxPops_append]; exact idxPops_congr o rfl (by simp only [claimBig, claimGroup] at hn' ⊢; omega)] at hsplit
    rw [show 0 + claimBig = claimBig by ring,
      show n - claimBig = (claimBig * a + claimGroup * b + r) - claimBig by omega,
      idxPops_split3 o (s := claimBig) (A := claimBig * (a - 1)) (B := claimGroup * b) (C := r)
        (by simp only [claimGroup, claimBig] at hn' ⊢; omega)] at hsplit
    obtain ⟨hp0, hp123⟩ := List.append_inj hsplit (by rw [List.length_map, w2, length_idxPops])
    obtain ⟨hp1, hp23⟩ := List.append_inj hp123 (by rw [hloop1.1, length_idxPops])
    obtain ⟨hp2, hp3⟩ := List.append_inj hp23 (by rw [hloop2.1, length_idxPops])
    have hfi : lastIdx n = claimGroup * 0 + r := by
      unfold lastIdx
      rw [ite_eq_right (show ¬(bigsOf n = 0 ∧ groupsOf n = 0) from fun h => ha0 h.1), Nat.mul_zero, Nat.zero_add]
    have hs1 : claimBig + claimBig * (a - 1) = claimBig * a := by
      simp only [claimBig] at ha0 ⊢; rw [Nat.mul_sub, Nat.mul_one]; omega
    refine plainAt_node (hownS anSel2 _ f2 v2 hsel (hfirst anSel2 claimBig hes
      (by simp only [claimGroup, claimBig] at hn' ⊢; omega) hp0)) fun k' hk' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
    rcases hk' with rfl | rfl | rfl
    · exact hloop1.2 hp1
    · exact hloop2.2 (by rw [hp2, hs1])
    · exact htl 0 _ _ (by norm_num) hfi hn3 hv3 (by rw [hp3, hs1])

end

end LeanVM.Guest.B1.Digest
