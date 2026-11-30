module

public import X86.Pilot.NodeAggStepDa3
import all X86.Pilot.NodeAggWalks
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: the root's search (81), `DaOk`

Walk `w81` at child `i`: its tag's byte nonzero, the root found (`da_pick = i`, the tag and the 32 bytes copied to the
frame, `copyOk`), to `after_call`; zero and a next child, to 81; zero and the last, no root (`da_pick = n`), to
`after_call`.
-/

namespace X86.Pilot.NodeAggStepDa

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] {F : Fns} {k K Kc D : Nat} {m : MachineData}

omit [XHost] in
/-- The first child with a root. -/
theorem daPick_eq {i : Nat} (hi : i < nCh m) (hn : ∀ j < i, (childOf m j).da = none)
    (hs : (childOf m i).da.isSome) : daPick m = i := by
  unfold daPick
  have h : (inOf m).children.findIdx? (·.da.isSome) = some i := by
    rw [List.findIdx?_eq_some_iff_getElem]
    have hl : i < (inOf m).children.length := by simp [inOf, hi]
    refine ⟨hl, ?_, fun j hj => ?_⟩
    · simp only [inOf, List.getElem_map, List.getElem_range]; exact hs
    · simp only [inOf, List.getElem_map, List.getElem_range]; rw [hn j hj]; decide
  rw [h]; rfl

/-- No child with a root. -/
theorem daPick_none (hn : ∀ j < nCh m, (childOf m j).da = none) : daPick m = nCh m ∧ daRoot m = none := by
  have h : (inOf m).children.findIdx? (·.da.isSome) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro c hc
    simp only [inOf, List.mem_map, List.mem_range] at hc
    obtain ⟨j, hj, rfl⟩ := hc
    rw [hn j hj]; decide
  have hp : daPick m = nCh m := by unfold daPick; rw [h, nC_eq]; rfl
  refine ⟨hp, ?_⟩
  unfold daRoot
  rw [hp]
  simp [inOf]

/-- Frame words through a walk's writes in region 0 that miss them. -/
theorem ws_lim [AllocModel] (hpre : Pre K Kc F m) {d d' : DataMem} {ws : List (Nat × BitVec 64)}
    (h : WordsAt d (G m) ws) {lim : List (Nat × Nat × Nat)} (hf : SameOutside d d' (InLim m lim))
    (hok : ws.all (fun p => decide (p.1 + 8 ≤ 1376) && lim.all fun q => decide (q.2.2 ≤ p.1 + 32) ||
      decide (p.1 + 40 ≤ q.2.1)) = true) : WordsAt d' (G m) ws := by
  obtain ⟨h1, h2, h3, -, hg, -, hr, -⟩ := geo hpre
  refine h.keep hf fun p hp i hi hx => ?_
  obtain ⟨q, hq, a, b⟩ := hx
  have hp' := List.all_eq_true.mp hok p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp'
  have hq' := hp'.2 q hq
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hq'
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at a b
  omega

end

end X86.Pilot.NodeAggStepDa
