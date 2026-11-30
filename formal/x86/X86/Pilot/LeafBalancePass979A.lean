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
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalancePW X86.Code.F.Leaf_prove_balance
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
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

omit [XHost] in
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

/-- **The partials' block**: back from `__rust_alloc`, `A1071`. -/
theorem allocTo1071 (hK4 : 40 ≤ K) (hpre : Pre C I K m) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V}
    {st st1 st2 : MachineState} (h : P979 C I k K m al be point ls lam j r L chi st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (FW m limX1)) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24)
    (hws1 : WordsAt st1.data.dmem (B m) (wkWs m L ++ viewWs st.data.dmem m L))
    (h121 : reg st1.data .r12 = BitVec.ofNat 64 (blkN L))
    (hbx1 : reg st1.data .rbx = BitVec.ofNat 64 (192 * blkN L)) (h151 : reg st1.data .r15 = BitVec.ofNat 64 (mxN L))
    (h131 : reg st1.data .r13 = fa m 864) (h141 : reg st1.data .r14 = fa m 160)
    (hrbp1 : reg st1.data .rbp = reg st.data .rbp) (hdf1 : st1.data.df = st.data.df) (hmx : mxN L ≠ 0)
    (hsize : RustAlloc.sizeOf st1.data = 192 * blkN L)
    (hpc2 : st2.pc = Host.addrOf (k + 1071)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hq : NonNull RustAlloc.Post st1.data st2.data) :
    A1071 C I k K m al be point ls lam j r L chi (reg st2.data .rax) st2 := by
  have hK : 32 ≤ K := by omega
  have hrc := h.rc
  have hbd := hrc.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  have hn0 : 0 < 192 * blkN L := by unfold blkN; omega
  obtain ⟨-, hnn, hsv2⟩ := hq.1
  obtain ⟨hfr, -, hadd, hf2⟩ := hnn hq.2
  rw [hsize] at hfr hadd hf2
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv2.2.1
  have hcs2 : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := hsv2.1
  have hax : st2.data.regs.get64 .rax ≠ 0 := hq.2
  have hnone : ∀ i < 192 * blkN L, st.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) = none :=
    fun i hi => by
      have h1 := hfr.2.1 i hi
      cases hs : st.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) with
      | none => rfl
      | some v =>
        have := hk1 _ (by rw [hs]; rfl)
        rw [h1] at this
        exact absurd this (by decide)
  have hnoneQ : ∀ q, InRange (reg st2.data .rax) (192 * blkN L) q → st.data.dmem.get? q = none :=
    fun q hq' => by
      have := hnone _ hq'
      rwa [LeafBalanceFree.at_off] at this
  have hrsp2 : rspOf st2.data = B m := by
    rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 + 8 = 32 from rfl, b0_add]
  have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by
    rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega), e0]; omega
  have hWn : (RustAlloc.W st1.data).toNat = (B m).toNat - 40 - stack := by
    unfold RustAlloc.W; rw [toNat_below (by omega), hs1]; omega
  have hWb : ∀ q, InRange (RustAlloc.W st1.data) (stack + 32) q → BW K m q := fun q hq' => by
    rw [X86.Sym.inRange_iff (by rw [hWn]; omega), hWn] at hq'
    refine ⟨?_, by omega⟩
    rw [inStack_iff hpre, g4, g5]
    omega
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_eq hf1 fun i hi hx =>
    LeafBalanceStepKit.stack_notBase hpre (fw_stack hpre hK (by decide) hx) (inRange_add base_nw hi)
  have hl : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q hs => by
    have hne : q ≠ reg st2.data .rax := fun he => by
      have := hnone 0 hn0
      rw [BitVec.add_zero, ← he] at this
      rw [this] at hs
      exact absurd hs (by decide)
    rw [hadd.2 q hne, hl1]
  have hf12 : SameOutside st1.data.dmem st2.data.dmem (SW K m [] st.data.dmem) := hf2.mono fun q hq' => by
    rcases hq' with h2 | h2 | h2
    · exact .inr (.inr (.inr (hnoneQ q h2)))
    · exact .inr (.inr (.inl h2))
    · exact .inr (.inl (hWb q h2))
  have hf : SameOutside st.data.dmem st2.data.dmem (SW K m limX1 st.data.dmem) :=
    (hf1.trans hf12).mono fun q hq' => by
      rcases hq' with h1 | h1
      · exact .inl h1
      · rcases h1 with ⟨w, hw, -⟩ | h1
        · simp at hw
        · exact .inr h1
  have hk : Kept st.data.dmem st2.data.dmem := hk1.trans hk2
  have hrbp2 : reg st2.data .rbp = reg st.data .rbp := (hcs2 .rbp rfl).trans hrbp1
  have hdf2 : st2.data.df = st.data.df := hsv2.2.2.trans hdf1
  obtain ⟨hrc2, hrcE, hown2, hagL, -⟩ := freshStep hK hpre hrc
    (Z := spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j))
    (by simpa only [List.append_assoc] using h.own) (by decide) (by decide) hf hk hl hrsp2 hrbp2 hdf2 hn0 hnone
    hadd.1 hfr.2.2.1 hfr.1 hfr.2.2.2
  have sA : ∀ {o n : Nat}, o + n ≤ 2368 →
      (limX1.all fun p => decide (p.2.2 ≤ o + 32) || decide (o + n + 32 ≤ p.2.1)) = true →
      Ag st.data.dmem st2.data.dmem (fa m o) n := fun ho hav => swAg hK hpre hbd hf ho hav
  obtain ⟨hsrc, hspE, heqE, hptr⟩ := SrcF.keep h.src (fun r hr => hagL r (List.mem_append_right _ hr))
    ⟨sA (by decide) (by decide), sA (by decide) (by decide), sA (by decide) (by decide),
      sA (by decide) (by decide), sA (by decide) (by decide), sA (by decide) (by decide)⟩
    (sA (by decide) (by decide)) (sA (by decide) (by decide)) (sA (by decide) (by decide))
  have s12 : ∀ {o n : Nat}, o + n ≤ 2368 → Ag st1.data.dmem st2.data.dmem (fa m o) n := fun ho =>
    swAg hK hpre hbd hf12 ho rfl
  have hws2 := wsKeep hws1 (s12 (by decide)) (s12 (by decide)) (s12 (by decide)) (s12 (by decide))
  have hparB : parB L (reg st2.data .rax) = [(reg st2.data .rax, 192 * blkN L)] := by
    simp only [parB, hmx, ↓reduceIte]
  refine ⟨hpc2, hrc2, hsrc, wsView hws2 hptr, ?_, rfl, ?_, ?_, ?_, ?_, ?_, hmx, hax, hfr.2.2.2⟩
  · rw [hrcE, hspE, heqE, hparB]
    refine Own.perm hown2 (List.Perm.filter _ ?_)
    exact (List.perm_append_singleton _ _).symm.trans (List.Perm.of_eq (by simp only [List.append_assoc]))
  · exact (hcs2 .r12 rfl).trans h121
  · exact (hcs2 .rbx rfl).trans hbx1
  · exact (hcs2 .r15 rfl).trans h151
  · exact (hcs2 .r14 rfl).trans h141
  · exact (hcs2 .r13 rfl).trans h131

end

end

end X86.Pilot.LeafBalanceRound
