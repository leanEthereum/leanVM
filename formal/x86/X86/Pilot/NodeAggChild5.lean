module

public import X86.Pilot.NodeAggChild4
import all X86.Pilot.NodeAggWalksChild
public meta import X86.Code.F.Node_aggregate_with_457a6d33
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: the children's loop, 564 to 574

Walk `wC564` (child `i` as region 1): `2 i` to 64, `bytecode_sums(336, table, point)`; back at 574 the carried
claim's sums at 336 are `cSumsM`'s `i`-th, their block new and apart from the others (`c564Ok`).
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with_457a6d33

@[expose] public section

theorem mul2 : ∀ i < 17, BinOp.apply .mul .W64 (BitVec.ofNat 64 (80 * i)) (BitVec.ofNat 64 2) =
    BitVec.ofNat 64 (160 * i) := by
  decide +kernel

theorem slot64 : ∀ o, Slot 64 8 o → MKFree o ∧ ¬VSW o := fun o h => by
  unfold Slot at h; unfold MKFree VSW; omega

theorem slot336 : ∀ o, Slot 336 24 o → MKFree o ∧ ¬VSW o := fun o h => by
  unfold Slot at h; unfold MKFree VSW; omega

variable [XHostV] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

omit [XHostV] in
/-- A vector's block's range does not wrap. -/
theorem blkR_nw {d : DataMem} {o : BitVec 64} {e : Nat} (hv : VecAt d o e) : NoWrap (blkR d o e).1 (blkR d o e).2 := by
  by_cases h0 : capAt d o = 0
  · simp only [blkR, blkAt, ite_eq_left h0]; unfold NoWrap; have := (ptrAt d o).isLt; omega
  · simp only [blkR, blkAt, ite_eq_right h0]; exact (hv.own h0).2.2.2.1

theorem lim564_safe (hpre : Pre K Kc F m) {d : DataMem} :
    SafeG (Slot 64 8) m d (InLim m [(0, 24, 32), (0, 96, 104)]) :=
  lim_safeG hpre fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by decide, by decide, fun x a b => .inl (by dsimp only at a b; omega)⟩
    · exact ⟨by decide, by decide, fun x a b => .inr (by unfold Slot; dsimp only at a b; omega)⟩

omit [XHostV] in
/-- **A fresh vector joins `VSepX`**: its block not data memory before the change, the others mapped then. -/
theorem vsep_fresh {d d' : DataMem} {L P S L' P' S' : BitVec 64} {i : Nat} {ex : List (BitVec 64 × Nat)}
    (hM : MK F m d L P S) (hmap : MapB d (ex ++ vsBlks m d i)) (hs : VSepX m d' L' P' S' i ex)
    (hE1 : mkBlks m d' L' P' S' = mkBlks m d L P S) (hE2 : vsBlks m d' i = vsBlks m d i) {o : BitVec 64}
    (hv : VecAt d' o 16) (hn : NewBlk d 0 0 (blkR d' o 16)) : VSepX m d' L' P' S' i (blkR d' o 16 :: ex) := by
  have hfr : ∀ j < (blkR d' o 16).2, d.get? ((blkR d' o 16).1 + BitVec.ofNat 64 j) = none :=
    fun j hj => hn j hj (by unfold InRange; omega)
  refine vsepX_cons hs (fun x hx => ?_) (fun r hr => ?_)
  · rw [hE2] at hx
    exact fresh_apart hfr (blkR_nw hv) hmap x hx
  · rw [hE1] at hr
    exact mk_apart hM hfr (blkR_nw hv) r hr

end

end X86.Pilot.NodeAggChild
