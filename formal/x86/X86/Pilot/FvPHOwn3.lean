module

public import X86.Pilot.FvPHOwn2

/-!
# `leanvm_fv_prove`'s guest: the error path's pending drops from `HS`

`own_hs`: `HS` with nothing else pending and the hints' vector give `Own` of `hintDrops`: `Drop4` of the groups
(`d4_ok`, the groups' buffer holding the elements), the groups' buffer's and the instructions' buffer's `free`s
(`FvPHd.frP_ok`), apart by `HS.dist` (`psep_fr`).
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf)
open X86.Pilot.DropKit X86.Pilot.DropCall
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPMem X86.Pilot.FvPOwn X86.Pilot.FvPCuts

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

omit [XHostV] in
/-- A later `free` apart from an earlier drop's blocks. -/
theorem psep_fr {d : MachineData} {p : Pd} {x : BitVec 64}
    (h : ∀ b ∈ p.C.blk (vm m d p), FvPPg.DistR b (x, szOf d.dmem x) ∧ NoWrap b.1 b.2)
    (hx : NoWrap x (szOf d.dmem x)) : PSep m d p (frP x) := by
  refine ⟨fun b hb y hy i hi => ?_, fun b hb b' hb' => ?_⟩
  · rw [FvPHd.free_foot, List.mem_singleton] at hy
    subst hy
    exact not_inRange_of_apart (h b hb).1.2.symm hx (h b hb).2 hi
  · rw [FvPNode.free_blk, List.mem_singleton] at hb'
    subst hb'
    exact (h b hb).1.1

omit [XHostV] in
theorem own_of {d : DataMem} {L : List (BitVec 64 × Nat)} (h : ∀ b ∈ L, OwnF m d b) {b : BitVec 64 × Nat}
    (hb : b ∈ L) : OwnF m d b := h b hb

/-- **The error path's pending drops** from `HS` and the hints' vector. -/
theorem own_hs (hpre : Pre K Kn M m) {d : MachineData} (hk : Kept m.dmem d.dmem) (hdf : d.df = false)
    (himg : ImageLoaded d) {hs : List (Nat × List HintV)} (hS : HS m d.dmem []) (hh : HintsAt d.dmem (fa m 6384) hs) :
    Own K m d (hintDrops m d.dmem) := by
  have hown := hS.own
  have hdist := hS.dist
  rw [List.append_nil] at hown hdist
  unfold hbl at hown hdist
  rw [bufB_fa, bufB_fa] at hown hdist
  generalize hD : Drop4.blks d.dmem (word d.dmem (fa m 6392)) (word d.dmem (fa m 6400)).toNat = D at hown hdist
  obtain ⟨hdA, hdO, hdX⟩ := List.pairwise_append.mp hdist
  obtain ⟨hdD, -, hdDH⟩ := List.pairwise_append.mp hdA
  have hg : Drop4.Good d.dmem (word d.dmem (fa m 6392)) (word d.dmem (fa m 6400)).toNat := by
    have := hh.good; rw [ptr_fa, ← hh.len, len_fa] at this; exact this
  -- the groups' buffer and the instructions' buffer
  have hH : word d.dmem (fa m 6384) ≠ 0 → ((word d.dmem (fa m 6392), szOf d.dmem (word d.dmem (fa m 6392))) ∈
      (if word d.dmem (fa m 6384) = 0 then [] else
        [(word d.dmem (fa m (6384 + 8)), szOf d.dmem (word d.dmem (fa m (6384 + 8))))])) := fun hc => by
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact List.mem_singleton_self _
  have hO : word d.dmem (fa m 480) ≠ 0 → ((word d.dmem (fa m 488), szOf d.dmem (word d.dmem (fa m 488))) ∈
      (if word d.dmem (fa m 480) = 0 then [] else
        [(word d.dmem (fa m (480 + 8)), szOf d.dmem (word d.dmem (fa m (480 + 8))))])) := fun hc => by
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact List.mem_singleton_self _
  have frH : word d.dmem (fa m 6384) ≠ 0 → PdOk K m d (frP (word d.dmem (fa m 6392))) := fun hc => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hown _ (List.mem_append_left _ (List.mem_append_right _ (hH hc)))
    exact FvPHd.frP_ok hpre hk hdf h1 h2 (Nat.pos_of_ne_zero h6) h7 h3 h4 h5
  have frO : word d.dmem (fa m 480) ≠ 0 → PdOk K m d (frP (word d.dmem (fa m 488))) := fun hc => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hown _ (List.mem_append_right _ (hO hc))
    exact FvPHd.frP_ok hpre hk hdf h1 h2 (Nat.pos_of_ne_zero h6) h7 h3 h4 h5
  have d4 : PdOk K m d (d4P (word d.dmem (fa m 6392)) (word d.dmem (fa m 6400))) := by
    refine d4_ok hpre hk hdf himg hg (hD ▸ fun b hb => hown b (List.mem_append_left _ (List.mem_append_left _ hb)))
      (hD ▸ hdD) ?_
    rw [hD]
    by_cases hc : word d.dmem (fa m 6384) = 0
    · have hc' : capAt d.dmem (fa m 6384) = 0 := by unfold capAt; rw [hc]; rfl
      have h8 := hh.p8 hc'
      rw [ptr_fa] at h8
      have hl := hh.vec.le
      rw [hc', len_fa] at hl
      simp only [Nat.reduceAdd] at hl
      exact .inr ⟨h8, by omega⟩
    · have hm := hH hc
      have hE := hown _ (List.mem_append_left _ (List.mem_append_right _ hm))
      have hv := (hh.vec.own (cap_ne hc)).2.1
      have hl := hh.vec.le
      rw [ptr_fa] at hv
      rw [len_fa] at hl
      simp only [Nat.reduceAdd] at hl
      refine .inl ⟨_, hE, rfl, ?_, fun b hb => hdDH b hb _ hm⟩
      unfold szOf
      rw [hv]
      show 32 * _ ≤ capAt d.dmem (fa m 6384) * 32
      omega
  have nwD : ∀ b ∈ D, NoWrap b.1 b.2 := fun b hb =>
    (hown b (List.mem_append_left _ (List.mem_append_left _ hb))).2.2.2.1
  have hd4b : (d4P (word d.dmem (fa m 6392)) (word d.dmem (fa m 6400))).C.blk
      (vm m d (d4P (word d.dmem (fa m 6392)) (word d.dmem (fa m 6400)))) = D := by
    rw [FvPHd.d4_blk]; exact hD
  refine ⟨fun p hp => ?_, ?_⟩
  · simp only [hintDrops, opsDrop, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | hp) | hp
    · exact d4
    · obtain ⟨rfl, hc⟩ := FvPPg.optF_eq hp; exact frH hc
    · obtain ⟨rfl, hc⟩ := FvPPg.optF_eq hp; exact frO hc
  · show List.Pairwise _ (d4P _ _ :: (optF _ _ ++ optF _ _))
    refine List.pairwise_cons.mpr ⟨fun q hq => ?_, ?_⟩
    · rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨rfl, hc⟩ := FvPPg.optF_eq hq
        have hE := hown _ (List.mem_append_left _ (List.mem_append_right _ (hH hc)))
        exact psep_fr (fun b hb => by rw [hd4b] at hb; exact ⟨hdDH b hb _ (hH hc), nwD b hb⟩) hE.2.2.2.1
      · obtain ⟨rfl, hc⟩ := FvPPg.optF_eq hq
        have hE := hown _ (List.mem_append_right _ (hO hc))
        exact psep_fr (fun b hb => by
          rw [hd4b] at hb; exact ⟨hdX b (List.mem_append_left _ hb) _ (hO hc), nwD b hb⟩) hE.2.2.2.1
    · refine List.pairwise_append.mpr ⟨?_, ?_, fun p hp q hq => ?_⟩
      · unfold optF; split <;> simp
      · unfold optF; split <;> simp
      · obtain ⟨rfl, hc⟩ := FvPPg.optF_eq hp
        obtain ⟨rfl, hc'⟩ := FvPPg.optF_eq hq
        have hE := hown _ (List.mem_append_right _ (hO hc'))
        refine psep_fr (fun b hb => ?_) hE.2.2.2.1
        rw [FvPNode.free_blk, List.mem_singleton] at hb
        subst hb
        have hm := hH hc
        exact ⟨hdX _ (List.mem_append_right _ hm) _ (hO hc'),
          (hown _ (List.mem_append_left _ (List.mem_append_right _ hm))).2.2.2.1⟩

end

end

end X86.Pilot.FvPH
