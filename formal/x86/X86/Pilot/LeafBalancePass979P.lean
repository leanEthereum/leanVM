module

public import X86.Pilot.LeafBalancePass979D

/-!
# `prove_balance`: the cut at the pass's `dispatch` from its parts

`px1095`: `P1095` from a source state (`SrcF`, at 979 or back from `__rust_alloc`) and a later one: `RN`, the owned
blocks, the frame ranges `SrcF` reads agreeing, the words the walks wrote (`wkWs`, `viewWs`, `pWs`), the registers.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

theorem agW {d d' : DataMem} {m : MachineData} {o n : Nat} (h : Ag d d' (fa m o) n) (hn : 8 ≤ n) :
    word d' (fa m o) = word d (fa m o) := by
  have := h.word (o := 0) (by omega)
  rwa [at_fa, Nat.add_zero] at this

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

/-- **`P1095` from its parts.** -/
theorem px1095 {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat}
    {r : Option V} {L : LSt} {chi : List V} {st0 st' : MachineState} {p : BitVec 64}
    (hs : SrcF m point j r L st0) (hrn : RN C I K m al be point ls lam j r L chi st')
    (hrcE : rcBlks st'.data.dmem m = rcBlks st0.data.dmem m)
    (hown : Own K m st'.data.dmem (rcBlks st0.data.dmem m ++
      (spBlks st0.data.dmem m ++ eqBlks st0.data.dmem m (eqOf point j) ++ parB L p)))
    (hagL : ∀ r ∈ spBlks st0.data.dmem m ++ eqBlks st0.data.dmem m (eqOf point j),
      Ag st0.data.dmem st'.data.dmem r.1 r.2 ∧ (r.2 ≠ 0 → live st'.data.dmem r.1 = live st0.data.dmem r.1))
    (hQ : QAg m st0.data.dmem st'.data.dmem) (h648 : Ag st0.data.dmem st'.data.dmem (fa m 648) 8)
    (h1408 : Ag st0.data.dmem st'.data.dmem (fa m 1408) 1) (h1440 : Ag st0.data.dmem st'.data.dmem (fa m 1440) 128)
    (hws : WordsAt st'.data.dmem (B m) (wkWs m L ++ viewWs st0.data.dmem m L ++ pWs m L p))
    (hpc : st'.pc = Host.addrOf (k + 1095)) (hdi : reg st'.data .rdi = BitVec.ofNat 64 (blkN L))
    (hsi : DispatchKit.callOf st'.data = Labels.label X86.Code.F.New_call_48a0ed0b.sym)
    (hdx : reg st'.data .rdx = fa m 672) (h12 : reg st'.data .r12 = fa m 672)
    (hbx : reg st'.data .rbx = BitVec.ofNat 64 (192 * blkN L)) (h15 : reg st'.data .r15 = BitVec.ofNat 64 (mxN L))
    (h14 : reg st'.data .r14 = fa m 160) (h13 : reg st'.data .r13 = fa m 864)
    (hp8 : mxN L = 0 → p = 8#64) (hpG : mxN L ≠ 0 → p ≠ 0 ∧ Apart p (192 * blkN L) base size) :
    P1095 C I k K m al be point ls lam j r L chi p st' := by
  obtain ⟨kws, keq, keqB, ksp⟩ := keepQ hQ hagL (fun q hq => hs.ws q (List.mem_append_left _ hq)) hs.eq
    (fun _ hr => List.mem_append_right _ hr) (fun t' ht' => (hs.sp t' ht').1)
    (fun t' ht' => List.mem_append_left _ (List.mem_map.mpr ⟨t', List.mem_range.mpr ht', rfl⟩))
  have hspE : spBlks st'.data.dmem m = spBlks st0.data.dmem m := by
    unfold spBlks
    exact List.map_congr_left fun t' ht' => (ksp t' (List.mem_range.mp ht')).2.2
  have hptr : ∀ t < 3, ptrAt st'.data.dmem (fa m (544 + 24 * t)) = ptrAt st0.data.dmem (fa m (544 + 24 * t)) :=
    fun t ht => congrArg Prod.fst (ksp t ht).2.2
  have hW : ∀ q ∈ wkWs m L ++ viewWs st0.data.dmem m L ++ pWs m L p, word st'.data.dmem (fa m q.1) = q.2 := hws
  refine ⟨hpc, hrn, hdi, hsi, hdx, h12, hbx, h15, h14, h13, fun q hq => ?_, ?_, ?_, keq,
    fun t' ht' => ⟨(ksp t' ht').1, (ksp t' ht').2.1.trans (hs.sp t' ht').2⟩, ?_, hp8, hpG⟩
  · show word _ (fa m q.1) = q.2
    simp only [passWs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (hq | hq) | hq
    · exact kws q hq
    · rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl
      · exact (agW h648 (by decide)).trans (hs.ws (648, _) (by simp))
      all_goals exact hW _ (by simp [wkWs, pWs])
    · simp only [viewWs, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hq
      obtain ⟨t, ht, hq⟩ := hq
      have hm : ∀ q ∈ [(1568 + 32 * t, ptrAt st0.data.dmem (fa m (544 + 24 * t))),
          (1576 + 32 * t, BitVec.ofNat 64 (widN L)), (1584 + 32 * t, BitVec.ofNat 64 (spLen L t)),
          (1592 + 32 * t, BitVec.ofNat 64 (cntN L t))], word st'.data.dmem (fa m q.1) = q.2 := fun q hq =>
        hW q (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, hq⟩)))
      rcases hq with rfl | rfl | rfl | rfl
      · rw [hptr t ht]; exact hm _ (by simp)
      all_goals exact hm _ (by simp)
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
  · rw [hrcE, hspE, keqB]
    exact hown

end

end

end X86.Pilot.LeafBalanceRound
