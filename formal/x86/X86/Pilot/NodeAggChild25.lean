module

public import X86.Pilot.NodeAggChild23
public import X86.Pilot.NodeAggWalksChild
public import X86.Code.F.Node_aggregate_with_457a6d33
public import X86.Sym

/-!
# `Node::__aggregate_with`: the children's loop, `reserve` of the sums (the vector after)

`R653`: `reserve(280, n)` from 647's memory `d0` to `d2`: a move of the sums' block (`G280`), the length kept, room for
`n` more, the new block live, the elements kept. Its consequences: the sums' vector new since the entry (`s280`) with
the same elements (`v280`).
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan

@[expose] public section

variable [XHostV] [AllocModel] {F : Fns} {K Kc : Nat} {m : MachineData}

/-- **`reserve` of the sums**: 647's memory `d0`, the call's result `d2`, room for `n` more. -/
structure R653 (F : Fns) (K : Nat) (m : MachineData) (i : Nat) (d0 d2 : DataMem) (n : Nat) : Prop where
  g : G280 F K m i d0 d2
  len : lenAt d2 (fa m 280) = lenAt d0 (fa m 280)
  room : lenAt d0 (fa m 280) + n ≤ capAt d2 (fa m 280)
  capOk : capAt d2 (fa m 280) * 16 < 2 ^ 63
  p0 : ptrAt d2 (fa m 280) ≠ 0
  live : live d2 (ptrAt d2 (fa m 280)) = some (capAt d2 (fa m 280) * 16)
  map : Mapped d2 (ptrAt d2 (fa m 280)) (capAt d2 (fa m 280) * 16)
  ag : Apart (ptrAt d2 (fa m 280)) (capAt d2 (fa m 280) * 16) base size
  keep : ∀ u < lenAt d0 (fa m 280) * 16,
    d2.get? (ptrAt d2 (fa m 280) + BitVec.ofNat 64 u) = d0.get? (ptrAt d0 (fa m 280) + BitVec.ofNat 64 u)

namespace R653
variable {i : Nat} {d0 d2 : DataMem} {n : Nat}

/-- **The sums' vector after `reserve`**, its block new since the entry. -/
theorem s280 (hpre : Pre K Kc F m) (h : R653 F K m i d0 d2 n) : NewVec m d2 (fa m 280) 16 := by
  have hc := h.g.c2
  have pnw := h.g.nw2
  refine ⟨⟨by rw [h.len]; have := h.room; omega, h.capOk, fun _ => ⟨h.p0, h.live, h.map, pnw, h.ag, ?_⟩⟩,
    fun t ht _ => ?_⟩
  · refine (apart_of_out pnw (Nat.pos_of_ne_zero (Nat.mul_ne_zero hc (by omega))) (by omega) fun j hj hin => ?_)
    rw [fa_add] at hin
    exact h.g.fr_new hpre (o := 280 + j) (by omega) hin
  · have e : blkAt d2 (fa m 280) 16 = capAt d2 (fa m 280) * 16 := by unfold blkAt; rw [ite_eq_right hc]
    have ht' : t < capAt d2 (fa m 280) * 16 := by rw [← e]; exact ht
    by_cases hx : InRange (ptrAt d0 (fa m 280)) (blkAt d0 (fa m 280) 16) (ptrAt d2 (fa m 280) + BitVec.ofNat 64 t)
    · exact in_blk (P := fun q => m.dmem.get? q = none) (newBlk_fr h.g.sfr) hx
    · exact none_of_kept h.g.hk1 (h.g.hR t ht' hx)

omit [XHostV] in
/-- **The sums' elements kept.** -/
theorem v280 (h : R653 F K m i d0 d2 n) : vecV d2 (fa m 280) = vecV d0 (fa m 280) := by
  unfold vecV elV
  rw [h.len]
  refine List.map_congr_left fun t ht => ?_
  have := List.mem_range.mp ht
  have w8 : word d2 (ptrAt d2 (fa m 280) + BitVec.ofNat 64 (16 * t + 8)) =
      word d0 (ptrAt d0 (fa m 280) + BitVec.ofNat 64 (16 * t + 8)) := word_shift fun j hj => by
    rw [add3, add3]; exact h.keep _ (by omega)
  have w0 : word d2 (ptrAt d2 (fa m 280) + BitVec.ofNat 64 (16 * t)) =
      word d0 (ptrAt d0 (fa m 280) + BitVec.ofNat 64 (16 * t)) := word_shift fun j hj => by
    rw [add3, add3]; exact h.keep _ (by omega)
  unfold word128
  rw [add3, add3, w8, w0]

end R653

end

end X86.Pilot.NodeAggChild
