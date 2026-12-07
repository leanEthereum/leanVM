/-
  LeanVM.Guest.B1.VerifySub.ChildPopsHon

  `verify_sub`'s honest valuation on an honest child (`vsσ` on the oracle `vsW`, its own buffers holding `ChildSegs.ownW`) pops the child's stream and heights as `Hints.childHints` pushes them.
-/

module

import LeanVM.Guest.B1.VerifySub.CSig
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_sub
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.VerifySub.NodePops
public import LeanVM.Guest.B1.VerifySub.C.Own
import LeanVM.Guest.Data.ValNames.certify_placement
import LeanVM.Guest.Data.ValNames.verify_tables
public import LeanVM.Guest.B1.VerifySub.H.Lin
public import LeanVM.Guest.B1.VerifySub.C.Hon

/-!
# The honest valuation's own entries

`vs_hon_ptrs`: the honest valuation points the stream and `dims_g` at their buffers' bases (`vs_alloc_bases`). `vs_hon_child_pops`: on a memory holding the own buffers, a valid `verify_sub` node of the honest valuation pops `childHints`, stream by stream, given its `certify_placement`, `verify_tables` and `open_stacked` callees pop theirs (`vs_child_pops`).
-/

/-!
# A child's pops against its hints

* `childHints_some`: on an announced layout, `childHints` is the stream, `zc_tau_max`, the heights, the two group orders, then the Merkle entries;
* `heap_words`: a heap hint's words, read where the memory holds a buffer;
* `vsPops_honest`, `cpPop_honest`: the nodes' own entries on the honest buffers and values;
* `childPops_sameStreams`: those entries, and `open_stacked`'s, are `childHints`', stream by stream;
* `vs_child_pops`: a valid `verify_sub` node on the honest stream and `dims_g` pops them, given its `certify_placement`, `verify_tables` and `open_stacked` callees pop theirs.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Node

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
    SameStreams ([("stream", vsStreamW (Coverage.childStream bytecode iv c)), ("table_logs", layout.tableLogHeights.map Hints.count)] ++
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

/-! ## The honest entries -/

variable {rd : Reader} {σ : Val}

/-- **A heap hint's words** where the memory holds a buffer. -/
theorem heap_words {p : V} {b off len : ℕ} {ws : List E} (hp : σ p = ofK (addressOfIndex b))
    (h : ReadsAt rd (ofK (addressOfIndex b)) ws) (hl : off + len ≤ ws.length) :
    (Dest.heap p off len).words rd σ = (ws.drop off).take len := by
  refine List.ext_getElem (by simp [Dest.words]; omega) fun k h1 h2 => ?_
  simp only [Dest.words, List.length_map, List.length_range] at h1
  simp only [Dest.words, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop, hp]
  rw [(h (off + k) (by omega)).2]
  rfl

/-- **`verify_sub`'s own entries on the honest buffers**: the stream padded, the heights. -/
theorem vsPops_honest {b1 b3 lm : ℕ} {stream : List E} {hs : List ℕ} (h1 : σ (.n (val% «verify_sub» "stream")) = ofK (addressOfIndex b1))
    (h3 : σ (.n (val% «verify_sub» "dims_g")) = ofK (addressOfIndex b3)) (hm1 : ReadsAt rd (ofK (addressOfIndex b1)) (vsStreamW stream))
    (hm3 : ReadsAt rd (ofK (addressOfIndex b3)) (vsDimsW lm hs)) (hst : stream.length ≤ Coverage.childStreamCap)
    (hl : hs.length = 6) :
    vsPops rd σ = [("stream", vsStreamW stream), ("table_logs", hs.map Hints.count)] := by
  have hw : (vsStreamW stream).length = 8192 := by
    simp only [vsStreamW, List.length_append, List.length_replicate]
    have : Coverage.childStreamCap = 8192 := rfl
    omega
  rw [vsPops, heap_words h1 hm1 (by omega), heap_words h3 hm3 (by simp [vsDimsW, hl]), List.drop_zero,
    List.take_of_length_le (by omega)]
  simp [vsDimsW, hl]

/-- **`certify_placement`'s entry on its group order's buffer.** -/
theorem cpPop_honest {b : ℕ} {ws : List E} (h : σ (.n (val% «certify_placement» "group_order")) = ofK (addressOfIndex b))
    (hm : ReadsAt rd (ofK (addressOfIndex b)) ws) (hl : ws.length = 9) : cpPop rd σ = ("col_group_order", ws) := by
  rw [cpPop, heap_words h hm (by omega), List.drop_zero, List.take_of_length_le (by omega)]

/-! ## The node -/

/-- **A valid `verify_sub` node on the honest stream and `dims_g` pops `childHints` past its sizes**, stream by
stream, given its `certify_placement` callee pops the column group order, its `verify_tables` callee the block group
order and the round count, and its `open_stacked` callee the Merkle entries. -/
theorem vs_child_pops {bytecode : List K} {iv : Digest256} {c : Child} {layout : Layout} {r : ℕ}
    (hann : announcedLayoutAndRate bytecode c.proof = some (layout, r))
    (hread : (Coverage.childRead bytecode iv c).isSome) {bufs : List ℕ} {kids : List Memory.Tree}
    {args rets : List E} (hv : (Memory.Tree.node fn_idx% «verify_sub» σ bufs kids).Valid coreProgram rd args rets)
    {b1 b3 lm : ℕ} (h1 : σ (.n (val% «verify_sub» "stream")) = ofK (addressOfIndex b1)) (h3 : σ (.n (val% «verify_sub» "dims_g")) = ofK (addressOfIndex b3))
    (hm1 : ReadsAt rd (ofK (addressOfIndex b1)) (vsStreamW (Coverage.childStream bytecode iv c)))
    (hm3 : ReadsAt rd (ofK (addressOfIndex b3)) (vsDimsW lm layout.tableLogHeights))
    (hst : (Coverage.childStream bytecode iv c).length ≤ Coverage.childStreamCap) (hl : layout.tableLogHeights.length = 6) :
    ∃ (tcp tvt tos : Memory.Tree) (i : ℕ), ∃ hi : i < vsOpen.length, σ (.n (val% «verify_sub» "size_sel")) = ofK (addressOfIndex i) ∧
      tcp.name = fn_idx% «certify_placement» ∧ tcp.Valid coreProgram rd [σ (.n (val% «verify_sub» "kappa_base")), σ (.n (val% «verify_sub» "g_squares"))] [σ (.n (val% «verify_sub» "g_total")), σ (.n (val% «verify_sub» "col_offsets"))] ∧
      tvt.name = fn_idx% «verify_tables» ∧
      tvt.Valid coreProgram rd
        (([597, 598, 599, 600, 601, 602, 0, 1, 254, 253, 71, 26, 4, 386, 582, 6, 604, 603, 607, 605, 25].map V.n).map σ)
        (((List.range 10).map fun k => V.n ((val% «verify_sub» "fs0@4") + k)).map σ) ∧
      tos.name = vsOpen[i] ∧
      tos.Valid coreProgram rd (([66, 1441, 1442, 1443, 1444, 1445, 1987, 268, 271, 274, 1989, 1991, 4].map V.n).map σ)
        (((List.range 5).map fun k => V.n ((val% «verify_sub» "sumcheck_target") + k)).map σ) ∧ tcp ∈ kids ∧ tvt ∈ kids ∧ tos ∈ kids ∧
      (tcp.pops coreProgram rd = [("col_group_order", Hints.colGroupOrder layout)] →
        tvt.pops coreProgram rd = [("block_group_order", Hints.blockGroupOrder layout),
          ("zc_tau_max", [Hints.count (layout.tableLogHeights.foldl max 0)])] →
        SameStreams (tos.pops coreProgram rd)
          (Hints.merkleHints true (2 ^ Whir.initialFold - layout.stackLanes)
            (Coverage.childOpenings bytecode iv c)) →
        SameStreams ((Memory.Tree.node fn_idx% «verify_sub» σ bufs kids).pops coreProgram rd)
          (Hints.childHints bytecode iv c)) := by
  obtain ⟨tcp, tvt, tos, i, hi, hx, ncp, vcp, nvt, vvt, nos, vos, icp, ivt, ios, e⟩ := vs_pops hv
  refine ⟨tcp, tvt, tos, i, hi, hx, ncp, vcp, nvt, vvt, nos, vos, icp, ivt, ios, fun ecp evt eos => ?_⟩
  rw [e, vsPops_honest h1 h3 hm1 hm3 hst hl, ecp, evt, List.append_assoc]
  exact childPops_sameStreams hann hread eos

end
end LeanVM.Guest.B1.VerifySub

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Node

@[expose] public section

/-- **The honest valuation's stream and `dims_g` pointers** are their buffers' bases. -/
theorem vs_hon_ptrs {rd : Reader} {args : List E} (hl : args.length = 6) (gw : E × E) (bs : List ℕ)
    (outs : List (List E × Main.Layout)) (hbs : bs.length = 15) :
    vsσ rd (vsW gw bs outs) args (.n (val% «verify_sub» "stream")) = ofK (addressOfIndex (bs.getD 1 0)) ∧
      vsσ rd (vsW gw bs outs) args (.n (val% «verify_sub» "dims_g")) = ofK (addressOfIndex (bs.getD 3 0)) := by
  have h := vs_alloc_bases (rd := rd) hl gw bs outs hbs
  rw [vs_allocs] at h
  have h1 := congrArg (·[1]?) h
  have h3 := congrArg (·[3]?) h
  simp only [vsAllocVars, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
    List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem?_map] at h1 h3
  obtain ⟨b0, b1, b2, b3, rest, rfl⟩ : ∃ b0 b1 b2 b3 rest, bs = b0 :: b1 :: b2 :: b3 :: rest := by
    match bs, hbs with
    | b0 :: b1 :: b2 :: b3 :: rest, _ => exact ⟨b0, b1, b2, b3, rest, rfl⟩
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at h1 h3
  exact ⟨h1, h3⟩

/-- **The honest valuation pops the child's stream and heights**, then its callees' entries: on a memory holding
the own buffers, a valid `verify_sub` node of `vsσ` pops `childHints`, stream by stream, given its
`certify_placement`, `verify_tables` and `open_stacked` callees pop theirs. -/
theorem vs_hon_child_pops {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    {rd : Reader} {args : List E} (hl : args.length = 6) (b : ℕ) (outs : List (List E × Main.Layout))
    (hB : Main.MemL rd (bufL b (vsSizes) S.ownW)) (hst : (Coverage.childStream bytecode iv c).length ≤ Coverage.childStreamCap)
    {bufs : List ℕ} {kids : List Memory.Tree} {args' rets : List E}
    (hv : (Memory.Tree.node fn_idx% «verify_sub» (vsσ rd (vsW S.gw (bases b (vsSizes)) outs) args) bufs kids).Valid
      coreProgram rd args' rets) :
    ∃ (tcp tvt tos : Memory.Tree), tcp.name = fn_idx% «certify_placement» ∧ tvt.name = fn_idx% «verify_tables» ∧
      tos.name ∈ vsOpen ∧ (∀ t ∈ [tcp, tvt, tos], t ∈ kids ∧ ∃ a r, t.Valid coreProgram rd a r) ∧
      (tcp.pops coreProgram rd = [("col_group_order", Hints.colGroupOrder S.layout)] →
        tvt.pops coreProgram rd = [("block_group_order", Hints.blockGroupOrder S.layout),
          ("zc_tau_max", [Hints.count (S.layout.tableLogHeights.foldl max 0)])] →
        SameStreams (tos.pops coreProgram rd)
          (Hints.merkleHints true (2 ^ Whir.initialFold - S.layout.stackLanes)
            (Coverage.childOpenings bytecode iv c)) →
        SameStreams ((Memory.Tree.node fn_idx% «verify_sub» (vsσ rd (vsW S.gw (bases b (vsSizes)) outs) args) bufs
          kids).pops coreProgram rd) (Hints.childHints bytecode iv c)) := by
  have hbl : (bases b (vsSizes)).length = 15 := by rw [bases_length]; rfl
  obtain ⟨p1, p3⟩ := vs_hon_ptrs (rd := rd) hl _ _ outs hbl
  have hm1 := hB _ (vs_own_mem S b (i := 1) (by norm_num))
  have hm3 := hB _ (vs_own_mem S b (i := 3) (by norm_num))
  have hh : S.layout.tableLogHeights = S.hs := by rw [S.hlayout]; rfl
  have hl6 : S.layout.tableLogHeights.length = 6 := by
    rw [hh, ChildSegs.hs]
    simp [Tables.tableHeightsOf, S.hrowsL, tableLogFloors]
  obtain ⟨tcp, tvt, tos, i, hi, -, ncp, vcp, nvt, vvt, nos, vos, icp, ivt, ios, h⟩ := vs_child_pops S.hann S.hread hv p1 p3
    hm1 (by rw [hh]; exact hm3) hst hl6
  refine ⟨tcp, tvt, tos, ncp, nvt, by rw [nos]; exact List.getElem_mem hi, fun t ht => ?_, h⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨icp, _, _, vcp⟩
  · exact ⟨ivt, _, _, vvt⟩
  · exact ⟨ios, _, _, vos⟩

end
end LeanVM.Guest.B1.VerifySub
