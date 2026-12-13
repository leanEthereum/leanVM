/-
  Guest.Functions.VerifySub.ChildPopsHon

  `verify_sub`'s node on an honest child pops `Hints.childHints`, stream by stream: its own stream and heights from
  its own buffers, its `certify_placement`, `verify_tables` and `open_stacked` callees' entries from their predicates.
-/

module

public import Guest.Functions.VerifySub.CompletePops
public import Guest.Functions.VerifySub.CompleteBP
public import Guest.Functions.VerifySub.CSig
public import Guest.Functions.Tables.VerifyTablesComplete.Pops
public import Guest.Functions.Terminal.KidsDepBP
public import Guest.Hints
import Guest.ValRef
import Iop.ToMathlib.List
import Guest.Functions.VerifySub.Honest.Runs
import Guest.Data.ValNames.verify_sub

/-!
# A child's pops against its hints

* `childHints_some`, `childPops_sameStreams`: on an announced layout, `childHints` is the stream, `zc_tau_max`, the
  heights, the two group orders, then the Merkle entries, the same streams as `verify_sub`'s own entries followed by
  its callees';
* `vsPops_honest`: `verify_sub`'s own entries where its stream and `dims_g` point at runs of their honest words;
* `flatShape_kid`, `namedP_get`, `vsNamesA_slot`: a valid callee of a node of `FlatShape` on `namedP` satisfies the
  predicate at its name's position, and among `vsNamesA` the slots' names are at `3`, `9` and `14` alone;
* `cp_hint`, `vt_hint`: `certify_placement`'s and `verify_tables`' honest entries are `childHints`';
* `vs_childPops`: `verify_sub`'s node of `verify_sub_completeHon` pops `childHints`, given its slots' predicates
  `P 3`, `P 9`, `P 14` give their entries.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Node Common
open LeanVM.Guest.Value
open Pcs.Parameters

@[expose] public section

/-! ## The hints -/

/-- The entries `childHints` pushes before its Merkle entries. -/
def childMid (stream : List E) (layout : Layout) : List (String × Hints.Entry) :=
  [("stream", vsStreamW stream), ("zc_tau_max", [Hints.count (layout.tableLogHeights.foldl max 0)]),
    ("table_logs", layout.tableLogHeights.map Hints.count), ("col_group_order", Hints.colGroupOrder layout),
    ("block_group_order", Hints.blockGroupOrder layout)]

theorem childHints_some {bytecode : List K} {iv : Digest256} {c : Child} {layout : Layout} {r : ℕ}
    (hann : announcedLayoutAndRate bytecode c.proof = some (layout, r))
    (hread : (Coverage.childRead bytecode iv c).isSome) :
    Hints.childHints bytecode iv c = childMid (Coverage.childStream bytecode iv c) layout ++
      Hints.merkleHints true (2 ^ Whir.initialFold - layout.stackLanes)
        (Coverage.childOpenings bytecode iv c) := by
  obtain ⟨read, hr⟩ := Option.isSome_iff_exists.mp hread
  simp only [Hints.childHints, hann, hr, Coverage.childStream, Coverage.childOpenings,
    Option.getD_some, childMid, vsStreamW, List.cons_append, List.nil_append]

/-- **A child's pops are its hints**, stream by stream: the stream and the heights, the column group
order, the block group order and the round count, then `open_stacked`'s, given those are the Merkle entries. -/
theorem childPops_sameStreams {bytecode : List K} {iv : Digest256} {c : Child} {layout : Layout} {r : ℕ}
    (hann : announcedLayoutAndRate bytecode c.proof = some (layout, r))
    (hread : (Coverage.childRead bytecode iv c).isSome) {os : List Pop}
    (hos : SameStreams os (Hints.merkleHints true (2 ^ Whir.initialFold - layout.stackLanes)
            (Coverage.childOpenings bytecode iv c))) :
    SameStreams ([("stream", vsStreamW (Coverage.childStream bytecode iv c)),
        ("table_logs", layout.tableLogHeights.map Hints.count)] ++
      [("col_group_order", Hints.colGroupOrder layout)] ++
      [("block_group_order", Hints.blockGroupOrder layout),
        ("zc_tau_max", [Hints.count (layout.tableLogHeights.foldl max 0)])] ++ os)
      (Hints.childHints bytecode iv c) := by
  rw [childHints_some hann hread, childMid]
  refine SameStreams.append ?_ hos
  have e : ∀ (a b c d e : Pop), [a, b] ++ [c] ++ [d, e] = [a] ++ ([b, c, d] ++ [e]) := fun _ _ _ _ _ => rfl
  rw [e, show ∀ (a b c d e : Pop), [a, b, c, d, e] = [a] ++ ([b] ++ [c, d, e]) from fun _ _ _ _ _ => rfl]
  refine (SameStreams.refl _).append (sameStreams_append_comm ?_)
  intro p hp q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl <;> (rw [hq]; dsimp only; decide)

/-! ## The own entries -/

/-- **`verify_sub`'s own entries on the honest buffers**: the stream padded, the heights. -/
theorem vsPops_honest {rd : Reader} {σ : Val} {lm : ℕ} {stream : List E} {hs : List ℕ}
    (hm1 : ReadsAt rd (σ (.n (val% «verify_sub» "stream"))) (vsStreamW stream))
    (hm3 : ReadsAt rd (σ (.n (val% «verify_sub» "dims_g"))) (vsDimsW lm hs))
    (hst : stream.length ≤ Coverage.childStreamCap) (hl : hs.length = 6) :
    vsPops rd σ = [("stream", vsStreamW stream), ("table_logs", hs.map Hints.count)] := by
  have hw : (vsStreamW stream).length = 8192 := by
    simp only [vsStreamW, List.length_append, List.length_replicate]
    have : Coverage.childStreamCap = 8192 := rfl
    omega
  rw [vsPops, heap_words hm1 (by omega), heap_words hm3 (by simp [vsDimsW, hl, Tables.nTables]), List.drop_zero,
    List.take_of_length_le (by omega)]
  simp [vsDimsW, hl]

theorem vsStreamW_ne_nil (stream : List E) : vsStreamW stream ≠ [] := by
  intro h
  have e := congrArg List.length h
  have : Coverage.childStreamCap = 8192 := rfl
  simp only [vsStreamW, List.length_append, List.length_replicate, List.length_nil] at e
  omega

/-- A buffer of words in `bufL`, at its base. -/
theorem mem_bufL_of {b : ℕ} {sizes : List ℕ} {own : List (List E)} {i : ℕ} (h1 : i < sizes.length)
    (h2 : own.getD i [] ≠ []) : ((bases b sizes).getD i 0, own.getD i []) ∈ bufL b sizes own := by
  have h2' : i < own.length := by
    by_contra h
    exact h2 (List.getD_eq_default _ _ (by omega))
  have hb : i < (bases b sizes).length := by rw [length_bases]; exact h1
  rw [bufL, List.mem_iff_getElem]
  refine ⟨i, by simp [hb, h2'], ?_⟩
  rw [List.getElem_zip, List.getD_eq_getElem _ _ hb, List.getD_eq_getElem _ _ h2']

/-! ## The callees by name -/

/-- **A valid callee of entered frames satisfying `Ts`** satisfies the predicate at its position. -/
theorem kidsT_mem {P : Core.Program} {rd : Reader} {σ : Val} {k : Memory.Tree} (hkv : ∃ a r, k.Valid P rd a r) :
    ∀ {cs : List Call} {Ts : List (Memory.Tree → Prop)} {ks : List Memory.Tree}, Memory.Tree.KidsValid P rd σ cs ks →
      cs.length ≤ Ts.length → KidsT cs Ts ks → k ∈ ks → ∃ (i : ℕ) (T : Memory.Tree → Prop), Ts[i]? = some T ∧ T k
  | [], _, [], _, _, _, hk => absurd hk List.not_mem_nil
  | [], _, _ :: _, h, _, _, _ => h.elim
  | _ :: _, _, [], h, _, _, _ => h.elim
  | _ :: _, [], _ :: _, _, hl, _, _ => absurd hl (by simp)
  | c :: _, T :: _, k' :: _, ⟨_, hc, hv⟩, hl, ⟨hT, hK⟩, hk => by
    rcases List.mem_cons.1 hk with rfl | hk
    · cases ht : c.taken
      · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hc
        obtain ⟨⟨f, σ', rfl⟩, -⟩ := hc
        obtain ⟨a, r, h⟩ := hkv
        exact h.elim
      · exact ⟨0, T, rfl, hT ht⟩
    · obtain ⟨i, T', h1, h2⟩ := kidsT_mem hkv hv (by simpa using hl) hK hk
      exact ⟨i + 1, T', h1, h2⟩

/-- **A valid callee of a node of `FlatShape`** satisfies the predicate at its position. -/
theorem flatShape_kid {f : FnId} {Ts : List (Memory.Tree → Prop)} {σ : Val} {bufs : List ℕ} {ks : List Memory.Tree}
    {rd : Reader} {args rets : List E} (hF : Budget.FlatShape coreProgram f Ts (.node f σ bufs ks))
    (hv : (Memory.Tree.node f σ bufs ks).Valid coreProgram rd args rets) {k : Memory.Tree} (hk : k ∈ ks)
    (hkv : ∃ a r, k.Valid coreProgram rd a r) :
    ∃ (i : ℕ) (T : Memory.Tree → Prop), Ts[i]? = some T ∧ T k := by
  obtain ⟨σ', bufs', ks', e, hc⟩ := hF
  obtain ⟨rfl, rfl, rfl⟩ : σ = σ' ∧ bufs = bufs' ∧ ks = ks' := by
    injection e with _ h1 h2 h3; exact ⟨h1, h2, h3⟩
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hK⟩ := hv
  obtain ⟨hl, hKT⟩ := hc fn es vs hf hw
  exact kidsT_mem hkv hK hl hKT hk

/-- **`namedP`'s predicate at `i`**: a call of `ns[i]`, then `Ps[i]`. -/
theorem namedP_get {fs : FnId → ℕ} : ∀ {ns : List FnId} {Bs : List ℕ} {Ps : List (Memory.Tree → Prop)} {i : ℕ}
    {T : Memory.Tree → Prop}, (namedP fs ns Bs Ps)[i]? = some T → ∀ t, T t →
      ∃ P, Ps[i]? = some P ∧ t.name = ns.getD i 0 ∧ P t
  | [], _, _, _, _, h, _, _ => by simp [namedP] at h
  | _ :: _, [], _, _, _, h, _, _ => by simp [namedP] at h
  | _ :: _, _ :: _, [], _, _, h, _, _ => by simp [namedP] at h
  | n :: _, b :: _, P :: _, 0, T, h, t, ht => by
    simp only [namedP, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨P, rfl, ht.1.1, ht.2⟩
  | _ :: _, _ :: _, _ :: _, i + 1, _, h, t, ht => by
    simp only [namedP, List.getElem?_cons_succ] at h
    exact namedP_get h t ht

/-- `certify_placement`'s, `verify_tables`' and `open_stacked`'s arms' names: none of the slots'. -/
def slotFree (n : FnId) : Bool :=
  n != fn_idx% «certify_placement» && n != fn_idx% «verify_tables» && !vsOpen.contains n

theorem specId_cases (S : SpecTab) (ns : List ℕ) : specId S ns = 0 ∨ ∃ e ∈ S, specId S ns = e.2 := by
  rw [specId_eq]
  cases h : S.find? (·.1 == ns) with
  | none => exact .inl rfl
  | some e => exact .inr ⟨e, List.mem_of_find?_eq_some h, rfl⟩

theorem slotFree_spf (μ : ℕ) : slotFree (spfName μ) = true := by
  have hS : ∀ e ∈ squeezePointFromS, slotFree e.2 = true := by decide +kernel
  rcases specId_cases squeezePointFromS [μ] with h | ⟨e, he, h⟩
  · rw [spfName, h]; decide +kernel
  · rw [spfName, h]; exact hS e he

theorem getD_mem_or {α : Type} (l : List α) (i : ℕ) (d : α) : l.getD i d = d ∨ l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => exact .inl rfl
  | some x =>
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
    exact .inr (List.getElem_mem hi)

theorem slotFree_bus (d : ℕ) : slotFree (busGrindName d) = true := by
  unfold busGrindName
  rcases getD_mem_or _ d 0 with h | h
  · rw [h]; decide +kernel
  · exact List.all_eq_true.1 (by decide +kernel) _ h

theorem openName_ne (μ : ℕ) :
    Whir.openName μ ≠ fn_idx% «certify_placement» ∧ Whir.openName μ ≠ fn_idx% «verify_tables» := by
  have hS : ∀ e ∈ openStackedS, e.2 ≠ fn_idx% «certify_placement» ∧ e.2 ≠ fn_idx% «verify_tables» := by
    decide +kernel
  rcases specId_cases openStackedS [μ - Whir.minOpenLog] with h | ⟨e, he, h⟩
  · rw [Whir.openName, openStackedName, h]; decide +kernel
  · rw [Whir.openName, openStackedName, h]; exact hS e he

theorem slotFree_spec {n : FnId} (h : slotFree n = true) :
    n ≠ fn_idx% «certify_placement» ∧ n ≠ fn_idx% «verify_tables» ∧ n ∉ vsOpen := by
  simp only [slotFree, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  exact ⟨h.1.1, h.1.2, fun hm ↦ by rw [List.contains_iff_mem.2 hm] at h; exact Bool.noConfusion h.2⟩

/-- `verify_sub`'s callees' names at the honest slots. -/
def vsSlotNames (μ d : ℕ) : List FnId :=
  vsNamesA μ d fn_idx% «certify_placement» fn_idx% «verify_tables» (Whir.openName μ) fn_idx% «check_opening_terminal»

/-- **The slots' names are at `3`, `9` and `14` alone.** -/
theorem vsSlotNames_slot (μ d : ℕ) {i : ℕ} (hi : i < 16) :
    ((vsSlotNames μ d).getD i 0 = fn_idx% «certify_placement» → i = 3) ∧
      ((vsSlotNames μ d).getD i 0 = fn_idx% «verify_tables» → i = 9) ∧
      ((vsSlotNames μ d).getD i 0 ∈ vsOpen → i = 14) := by
  have ho := openName_ne μ
  have hcv : fn_idx% «certify_placement» ≠ fn_idx% «verify_tables» ∧ fn_idx% «certify_placement» ∉ vsOpen ∧
      fn_idx% «verify_tables» ∉ vsOpen := by decide +kernel
  interval_cases i
  all_goals first
    | exact ⟨fun _ ↦ rfl, fun h ↦ absurd h hcv.1, fun h ↦ absurd h hcv.2.1⟩
    | exact ⟨fun h ↦ absurd h.symm hcv.1, fun _ ↦ rfl, fun h ↦ absurd h hcv.2.2⟩
    | exact ⟨fun h ↦ absurd h ho.1, fun h ↦ absurd h ho.2, fun _ ↦ rfl⟩
    | (refine ⟨fun h ↦ ((slotFree_spec ?_).1 h).elim, fun h ↦ ((slotFree_spec ?_).2.1 h).elim,
          fun h ↦ ((slotFree_spec ?_).2.2 h).elim⟩ <;>
        first | exact rfl | exact slotFree_spf μ | exact slotFree_bus _)

/-- **A valid callee named `ns[j]` alone at `j`** of a node of `FlatShape` on `namedP` satisfies `Ps[j]`. -/
theorem flatShape_named {fs : FnId → ℕ} {f : FnId} {ns : List FnId} {Bs : List ℕ} {Ps : List (Memory.Tree → Prop)}
    {σ : Val} {bufs : List ℕ} {ks : List Memory.Tree} {rd : Reader} {args rets : List E}
    (hF : Budget.FlatShape coreProgram f (namedP fs ns Bs Ps) (.node f σ bufs ks))
    (hv : (Memory.Tree.node f σ bufs ks).Valid coreProgram rd args rets) {k : Memory.Tree} (hk : k ∈ ks)
    (hkv : ∃ a r, k.Valid coreProgram rd a r) {j : ℕ} {P : Memory.Tree → Prop} (hj : Ps[j]? = some P)
    (hu : ∀ i < Ps.length, k.name = ns.getD i 0 → i = j) : P k := by
  obtain ⟨i, T, hT, hTk⟩ := flatShape_kid hF hv hk hkv
  obtain ⟨P', hP', hn, hP'k⟩ := namedP_get hT k hTk
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 hP'
  obtain rfl := hu i hi hn
  rw [hj, Option.some.injEq] at hP'
  exact hP' ▸ hP'k

/-! ## The callees' entries as the hints -/

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **`certify_placement`'s honest entry is `childHints`'.** -/
theorem cp_hint (hbl : bytecode.length = 2 ^ 23) {rd : Reader} {t : Memory.Tree} (h : vsPcp S.logMem S.hs rd t) :
    t.pops coreProgram rd = [("col_group_order", Hints.colGroupOrder S.layout)] := by
  rw [h, S.hlayout, colGroupOrder_layoutOf hbl S.logMem S.hrowsL]
  rfl

theorem nT_lt (hbl : bytecode.length = 2 ^ 23) : S.nT < 2 ^ 64 := by
  show S.hs.foldl max 0 < 2 ^ 64
  rcases List.foldl_max_mem S.hs 0 with h | h
  · omega
  · have := (S.hs_bounds hbl).1 _ h
    omega

/-- **`verify_tables`' honest entries are `childHints`'.** -/
theorem vt_hint (hbl : bytecode.length = 2 ^ 23) {rd : Reader} {t : Memory.Tree} (h : Tables.VtPops S.H rd t) :
    t.pops coreProgram rd = [("block_group_order", Hints.blockGroupOrder S.layout),
      ("zc_tau_max", [Hints.count (S.layout.tableLogHeights.foldl max 0)])] := by
  rw [h, S.hlayout, blockGroupOrder_eq hbl S.logMem S.hrowsL, count_eq_gen (by
    show S.nT < 2 ^ 64; exact S.nT_lt hbl)]
  rfl

end ChildSegs

/-! ## The node -/

/-- **`verify_sub`'s node on an honest child pops `childHints`**, stream by stream: a valid node of `FlatShape` on the
slots' predicates `P` whose valuation is the oracle's (`vsQnV`), its own buffers of the honest shape, given `P 3`,
`P 9` and `P 14` give `certify_placement`'s, `verify_tables`' and `open_stacked`'s entries. -/
theorem vs_childPops {bytecode : List K} {iv : Digest256} {c : Child} {S : ChildSegs bytecode iv c}
    (hst : (Coverage.childStream bytecode iv c).length ≤ Coverage.childStreamCap) {fs : FnId → ℕ}
    {cert : FnId → V → ℕ} {sqE : ℕ} {Q : ℕ → VsKidSlots} {own : ℕ → List (List E)}
    (hOw : ∀ fp, VsOwnShape S (own fp)) {args : List E} (hl : args.length = 6) {Bs : List ℕ}
    {P : ℕ → Reader → Memory.Tree → Prop} {rd : Reader}
    (hcp : ∀ t, P 3 rd t → t.pops coreProgram rd = [("col_group_order", Hints.colGroupOrder S.layout)])
    (hvt : ∀ t, P 9 rd t → t.pops coreProgram rd = [("block_group_order", Hints.blockGroupOrder S.layout),
      ("zc_tau_max", [Hints.count (S.layout.tableLogHeights.foldl max 0)])])
    (hos : ∀ t, P 14 rd t → SameStreams (t.pops coreProgram rd)
      (Hints.merkleHints true (2 ^ Whir.initialFold - S.layout.stackLanes) (Coverage.childOpenings bytecode iv c)))
    {t : Memory.Tree} {rets : List E} (hv : t.Valid coreProgram rd args rets)
    (hT : Budget.FlatShape coreProgram fn_idx% «verify_sub»
        (namedP fs (vsSlotNames S.μs S.d) Bs ((vsPsE P).map (· rd))) t ∧
      ∃ σ ks, t = .node fn_idx% «verify_sub» σ vsSizes ks ∧ vsQnV S fs cert sqE Q own args rd σ) :
    SameStreams (t.pops coreProgram rd) (Hints.childHints bytecode iv c) := by
  obtain ⟨hF, σ, ks, rfl, fp, kw, outs, -, rfl, hB, -⟩ := hT
  set bs := vsBases fs fp
  have hst' := (vs_oracle_static kw bs (vsRunsAt cert fp) outs (rd := rd) hl (vsBases_length fs fp)).2.1
  have hptr : ∀ i < 18, ∀ n, vsAllocVars[i]? = some n →
      vsσAt fs cert args rd fp kw outs (.n n) = ofK (addressOfIndex (bs.getD i 0)) := by
    intro i hi n hn
    have e := congrArg (·[i]?) hst'
    simp only [List.getElem?_map, hn, List.getElem?_eq_getElem (show i < bs.length by
      rw [vsBases_length]; exact hi), Option.map_some, Option.some.injEq] at e
    rw [List.getD_eq_getElem _ _ (by rw [vsBases_length]; exact hi)]
    exact e
  have hmem : ∀ i < 18, (own fp).getD i [] ≠ [] → ReadsAt rd (ofK (addressOfIndex (bs.getD i 0))) ((own fp).getD i []) :=
    fun i hi hne ↦ hB _ (List.mem_append_right _ (mem_bufL_of (hi.trans_eq rfl) hne))
  have hh : S.layout.tableLogHeights = S.hs := by rw [S.hlayout]; rfl
  have hm1 : ReadsAt rd (vsσAt fs cert args rd fp kw outs (.n (val% «verify_sub» "stream")))
      (vsStreamW (Coverage.childStream bytecode iv c)) := by
    rw [hptr 1 (by norm_num) (val% «verify_sub» "stream") (by decide +kernel), ← (hOw fp).stream]
    exact hmem 1 (by norm_num) (by rw [(hOw fp).stream]; exact vsStreamW_ne_nil _)
  have hm3 : ReadsAt rd (vsσAt fs cert args rd fp kw outs (.n (val% «verify_sub» "dims_g")))
      (vsDimsW S.logMem S.layout.tableLogHeights) := by
    rw [hptr 3 (by norm_num) (val% «verify_sub» "dims_g") (by decide +kernel), hh, ← (hOw fp).dims]
    exact hmem 3 (by norm_num) (by rw [(hOw fp).dims]; exact List.cons_ne_nil _ _)
  have hl6 : S.layout.tableLogHeights.length = 6 := by
    rw [hh, ChildSegs.hs]
    simp [Tables.tableHeightsOf, S.hrowsL, tableLogFloors]
  obtain ⟨tcp, tvt, tos, i, hi, -, ncp, vcp, nvt, vvt, nos, vos, icp, ivt, ios, e⟩ := vs_pops hv
  have hlen : ((vsPsE P).map (· rd)).length = 16 := by simp [vsPsE]
  have hcp' := flatShape_named hF hv icp ⟨_, _, vcp⟩ (j := 3) (P := P 3 rd) (by simp [vsPsE])
    fun m hm hn ↦ (vsSlotNames_slot S.μs S.d (hlen ▸ hm)).1 (hn.symm.trans ncp)
  have hvt' := flatShape_named hF hv ivt ⟨_, _, vvt⟩ (j := 9) (P := P 9 rd) (by simp [vsPsE])
    fun m hm hn ↦ (vsSlotNames_slot S.μs S.d (hlen ▸ hm)).2.1 (hn.symm.trans nvt)
  have hos' := flatShape_named hF hv ios ⟨_, _, vos⟩ (j := 14) (P := P 14 rd) (by simp [vsPsE])
    fun m hm hn ↦ (vsSlotNames_slot S.μs S.d (hlen ▸ hm)).2.2 (by rw [← hn, nos]; exact List.getElem_mem hi)
  rw [e, vsPops_honest hm1 hm3 hst hl6, hcp _ hcp', hvt _ hvt', List.append_assoc]
  exact childPops_sameStreams S.hann S.hread (hos _ hos')

/-- **`vs_childPops` at the honest slots and own buffers**, the slots' predicates giving `vsPcp`, `Tables.VtPops` and
the Merkle entries. -/
theorem vs_childPops_hon {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) {iv : Digest256} {c : Child}
    {S : ChildSegs bytecode iv c} (hst : (Coverage.childStream bytecode iv c).length ≤ Coverage.childStreamCap)
    (hOw : VsOwnShape S S.ownW) {fs : FnId → ℕ} {cert : FnId → V → ℕ} {sqE : ℕ} {args : List E}
    (hl : args.length = 6) {Bs : List ℕ} {P : ℕ → Reader → Memory.Tree → Prop} {rd : Reader} {t : Memory.Tree}
    {rets : List E} {σ : Val} {ks : List Memory.Tree} (e : t = .node fn_idx% «verify_sub» σ vsSizes ks)
    (hq : vsQnV S fs cert sqE (fun fp ↦ S.honQ (vsBases fs fp) sqE (vsRunsAt cert fp)) (fun _ ↦ S.ownW) args rd σ)
    (hF : Budget.FlatShape coreProgram fn_idx% «verify_sub»
      (namedP fs (vsSlotNames S.μs S.d) Bs ((vsPsE P).map (· rd))) t)
    (hv : t.Valid coreProgram rd args rets) (h3 : ∀ t, P 3 rd t → vsPcp S.logMem S.hs rd t)
    (h9 : ∀ t, P 9 rd t → Tables.VtPops S.H rd t)
    (h14 : ∀ t, P 14 rd t → SameStreams (t.pops coreProgram rd)
      (Hints.merkleHints true (2 ^ Whir.initialFold - S.layout.stackLanes) (Coverage.childOpenings bytecode iv c))) :
    SameStreams (t.pops coreProgram rd) (Hints.childHints bytecode iv c) :=
  vs_childPops hst (fun _ ↦ hOw) hl (fun _ h ↦ S.cp_hint hbl (h3 _ h)) (fun _ h ↦ S.vt_hint hbl (h9 _ h)) h14 hv
    ⟨hF, σ, ks, e, hq⟩

end
end LeanVM.Guest.Functions.VerifySub
