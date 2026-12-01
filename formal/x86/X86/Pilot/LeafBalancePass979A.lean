module

public import X86.Pilot.LeafBalancePass979Y

/-!
# `prove_balance`: the partials' block (`__rust_alloc` at 1070)

`allocTo1071`: from `P979`, the walk to the call (frame writes `limX1`, frame 8 untouched, so `RC` holds) and
`__rust_alloc(192 blocks, 8)` returning non-null, the cut `A1071`: the fresh block owned, `P979`'s facts and the
walk's words kept (`SrcF.keep`, `wsView`).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalancePW X86.Code.F.Leaf_prove_balance_bdf7219a
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

/-- The views' words with another memory's equal pointers. -/
theorem wsView {d d0 d1 : DataMem} {m : MachineData} {L : LSt} (hw : WordsAt d (B m) (wkWs m L ++ viewWs d0 m L))
    (hp : ∀ t < 3, ptrAt d1 (fa m (544 + 24 * t)) = ptrAt d0 (fa m (544 + 24 * t))) :
    WordsAt d (B m) (wkWs m L ++ viewWs d1 m L) := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact hw q (List.mem_append_left _ hq)
  obtain ⟨t, ht, hq⟩ := List.mem_flatMap.mp hq
  have ht := List.mem_range.mp ht
  have hm : ∀ q ∈ [(1568 + 32 * t, ptrAt d0 (fa m (544 + 24 * t))), (1576 + 32 * t, BitVec.ofNat 64 (widN L)),
      (1584 + 32 * t, BitVec.ofNat 64 (spLen L t)), (1592 + 32 * t, BitVec.ofNat 64 (cntN L t))],
      word d (B m + BitVec.ofNat 64 q.1) = q.2 := fun q hq =>
    hw q (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, hq⟩))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · rw [hp t ht]; exact hm _ (by simp)
  all_goals exact hm _ (by simp)

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

omit [XHostV] in
/-- **`SrcF` through steps** keeping its frame ranges and blocks. -/
theorem SrcF.keep {point : List V} {j : Nat} {r : Option V} {L : LSt} {st0 st' : MachineState}
    (hs : SrcF m point j r L st0)
    (hagL : ∀ r ∈ spBlks st0.data.dmem m ++ eqBlks st0.data.dmem m (eqOf point j),
      Ag st0.data.dmem st'.data.dmem r.1 r.2 ∧ (r.2 ≠ 0 → live st'.data.dmem r.1 = live st0.data.dmem r.1))
    (hQ : QAg m st0.data.dmem st'.data.dmem) (h648 : Ag st0.data.dmem st'.data.dmem (fa m 648) 8)
    (h1408 : Ag st0.data.dmem st'.data.dmem (fa m 1408) 1) (h1440 : Ag st0.data.dmem st'.data.dmem (fa m 1440) 128) :
    SrcF m point j r L st' ∧ spBlks st'.data.dmem m = spBlks st0.data.dmem m ∧
      eqBlks st'.data.dmem m (eqOf point j) = eqBlks st0.data.dmem m (eqOf point j) ∧
      ∀ t < 3, ptrAt st'.data.dmem (fa m (544 + 24 * t)) = ptrAt st0.data.dmem (fa m (544 + 24 * t)) := by
  obtain ⟨kws, keq, keqB, ksp⟩ := keepQ hQ hagL (fun q hq => hs.ws q (List.mem_append_left _ hq)) hs.eq
    (fun _ hr => List.mem_append_right _ hr) (fun t' ht' => (hs.sp t' ht').1)
    (fun t' ht' => List.mem_append_left _ (List.mem_map.mpr ⟨t', List.mem_range.mpr ht', rfl⟩))
  refine ⟨⟨fun q hq => ?_, ?_, ?_, keq, fun t' ht' => ⟨(ksp t' ht').1, (ksp t' ht').2.1.trans (hs.sp t' ht').2⟩⟩,
    List.map_congr_left fun t' ht' => (ksp t' (List.mem_range.mp ht')).2.2, keqB,
    fun t ht => congrArg Prod.fst (ksp t ht).2.2⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact kws q hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact (agW h648 (by decide)).trans (hs.ws (648, _) (by simp))
  · have := h1408 _ (StackOpenPs.inR (a := fa m 1408) (o := 0) (by decide))
    rw [show fa m 1408 + BitVec.ofNat 64 0 = fa m 1408 from BitVec.add_zero _] at this
    rw [this]; exact hs.tag
  · intro x hx e he
    obtain ⟨v1, v2⟩ := hs.spl x hx e he
    have a := h1440.word (o := 16 * e) (by omega)
    have b := h1440.word (o := 8 + 16 * e) (by omega)
    rw [at_fa] at a b
    rw [show 1440 + (8 + 16 * e) = 1448 + 16 * e by omega] at b
    exact ⟨a.trans v1, b.trans v2⟩

end

end

end X86.Pilot.LeafBalanceRound
