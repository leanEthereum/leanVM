module

public import X86.Pilot.PutEff
public import X86.Pilot.PutStore

/-!
# `Mem::put`: the `Mem` through `at`'s growth

`grown_inv`: from the invariant before `at` and its growth (`Grown`, the rest of the footprint kept), the invariant
after it, the blocks still apart from the header, and each block's bytes old `Mem` bytes or fresh (`NewB`).
`newB_apart`: a range data memory before and missing the old `Mem` is apart from every block after.
-/

namespace X86.Pilot.Put

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsKeep
  X86.Pilot.ExecScalarsMemCall X86.Pilot.PutStore

@[expose] public section

variable [AllocModel]

/-- The blocks apart from the 144-byte header. -/
def HdrApart (d : DataMem) (M : BitVec 64) : Prop := ∀ b ∈ memBlocks d M, b.2 ≠ 0 → Apart b.1 b.2 M 144

/-- Each block's bytes in `d'` old `Mem` bytes of `d` or not data memory in `d`. -/
def NewB (d d' : DataMem) (M : BitVec 64) : Prop :=
  ∀ b ∈ memBlocks d' M, ∀ i < b.2, InMem d M (b.1 + BitVec.ofNat 64 i) ∨ d.get? (b.1 + BitVec.ofNat 64 i) = none

omit [AllocModel] in
/-- A range whose bytes are in `O` or not data memory is apart from a data-memory range missing `O`. -/
theorem frold_apart {s : DataMem} {O : BitVec 64 → Prop} {a b : BitVec 64} {n k : Nat}
    (ha : ∀ i < n, O (a + BitVec.ofNat 64 i) ∨ s.get? (a + BitVec.ofNat 64 i) = none) (hna : NoWrap a n)
    (hn : 0 < n) (hk : 0 < k) (hbm : Mapped s b k) (hbn : NoWrap b k) (hO : ∀ q, O q → ¬InRange b k q) :
    Apart a n b k :=
  apart_of_out hna hn hk fun i hi h => by
    obtain ⟨hj, e⟩ := inRange_eq h
    rcases ha _ hj with h1 | h1
    · rw [e] at h1
      exact hO _ h1 (inRange_self hbn hi)
    · rw [e] at h1
      have := hbm i hi
      rw [h1] at this
      exact absurd this (by decide)

/-- **A range data memory before and missing the old `Mem` is apart from every block after.** -/
theorem newB_apart {d d' : DataMem} {M : BitVec 64} (hn : NewB d d' M) (hi' : MemInv d' M) {b : BitVec 64 × Nat}
    (hb : b ∈ memBlocks d' M) (h0 : b.2 ≠ 0) {a : BitVec 64} {k : Nat} (hk : 0 < k) (ham : Mapped d a k)
    (han : NoWrap a k) (hout : ∀ q, InMem d M q → ¬InRange a k q) : Apart b.1 b.2 a k :=
  frold_apart (hn b hb) (hi'.own b hb h0).2 (by omega) hk ham han hout

/-- The links', `chains`', `edges`' and `unread`'s blocks. -/
def lb (d : DataMem) (M : BitVec 64) : List (BitVec 64 × Nat) :=
  [(GPowX.mP d (at' M 24), 24 * GPowX.mN d (at' M 24)), vblk d (at' M 56) 8, vblk d (at' M 80) 8,
    vblk d (at' M 104) 4]

omit [AllocModel] in
theorem blocks_split (d : DataMem) (M : BitVec 64) :
    memBlocks d M = (List.range (lenAt d M)).map (fun j => (pptr d M j, 1572864)) ++ vblk d M 24 :: lb d M := rfl

omit [AllocModel] in
theorem lb_mem {d : DataMem} {M : BitVec 64} {b : BitVec 64 × Nat} (hb : b ∈ lb d M) : b ∈ memBlocks d M := by
  rw [blocks_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)

omit [AllocModel] in
/-- What the invariant's apartness says of the array and the other blocks. -/
theorem split_apart {d : DataMem} {M : BitVec 64} (h : apartL (memBlocks d M)) :
    (∀ b ∈ lb d M, (vblk d M 24).2 ≠ 0 → b.2 ≠ 0 → Apart (vblk d M 24).1 (vblk d M 24).2 b.1 b.2) ∧
      apartL (lb d M) ∧ ∀ j < lenAt d M, ∀ b ∈ lb d M, b.2 ≠ 0 → Apart (pptr d M j) 1572864 b.1 b.2 := by
  rw [blocks_split] at h
  unfold apartL at h
  rw [List.pairwise_append, List.pairwise_cons] at h
  obtain ⟨-, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨h1, h2, fun j hj b hb h0 =>
    h3 _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩) b (List.mem_cons_of_mem _ hb)
    (show (1572864 : Nat) ≠ 0 by decide) h0⟩

variable {s d : DataMem} {M : BitVec 64}

/-- **The invariant through `at`'s growth.** -/
theorem grown_inv (hi : MemInv s M) (hhd : HdrApart s M)
    (hg : Grown s d M) (hu : UsedOk d M) (hR : ∀ q, Rest s M q → d.get? q = s.get? q) :
    MemInv d M ∧ HdrApart d M ∧ NewB s d M ∧ lb d M = lb s M := by
  obtain ⟨a24, -, aT, -, -, -⟩ := rest_agree hR
  obtain ⟨p56, l56, p80, l80, p104, l104⟩ := hdr_eqs a24
  have eP : GPowX.mP d (at' M 24) = GPowX.mP s (at' M 24) := Agree.atR a24 (o := 8) (by decide)
  have eN : GPowX.mN d (at' M 24) = GPowX.mN s (at' M 24) := by
    unfold GPowX.mN; rw [Agree.atR a24 (o := 16) (by decide)]
  have eL : GPowX.mL d (at' M 24) = GPowX.mL s (at' M 24) := by
    unfold GPowX.mL; rw [Agree.atR a24 (o := 24) (by decide)]
  have hv : ∀ o, o + 24 ≤ 104 → Agree s d (at' (at' M 24) o) 24 := fun o ho => Agree.sub a24 ho
  have elb : lb d M = lb s M := by
    unfold lb
    rw [eP, eN, ← at_add M 24 32, ← at_add M 24 56, ← at_add M 24 80, vblk_eq (hv 32 (by decide)),
      vblk_eq (hv 56 (by decide)), vblk_eq (hv 80 (by decide))]
  obtain ⟨sA1, sA2, sA3⟩ := split_apart hi.apart
  have hlbS : ∀ b ∈ lb s M, b.2 ≠ 0 → Mapped s b.1 b.2 ∧ NoWrap b.1 b.2 := fun b hb => hi.own b (lb_mem hb)
  -- a byte of an `lb` block is not in the old array
  have hlbA : ∀ b ∈ lb s M, ∀ i < b.2, ¬InArr s M (b.1 + BitVec.ofNat 64 i) := fun b hb i hi' ha => by
    have hb0 : b.2 ≠ 0 := by omega
    have hc : blkAt s M 24 ≠ 0 := by intro h0; unfold InArr at ha; rw [h0] at ha; unfold InRange at ha; omega
    exact not_inRange_of_apart (apart_symm (sA1 b hb hc hb0)) (hlbS b hb hb0).2 (hi.own _ mem_arr hc).2 hi' ha
  have hlbK : ∀ b ∈ lb s M, b.2 ≠ 0 → Mapped d b.1 b.2 := fun b hb h0 i hi' =>
    hg.kept _ (hlbA b hb i hi') ((hlbS b hb h0).1 i hi')
  -- the array's and the pages' bytes
  have hpgO : ∀ j < lenAt d M, ∀ i < 1572864, InArr s M (pptr d M j + BitVec.ofNat 64 i) ∨
      (j < lenAt s M ∧ pptr d M j = pptr s M j) ∨ s.get? (pptr d M j + BitVec.ofNat 64 i) = none := by
    intro j hj i hi'
    rcases Nat.lt_or_ge j (lenAt s M) with h | h
    · exact .inr (.inl ⟨h, hg.ptr j h⟩)
    · by_cases ha : InArr s M (pptr d M j + BitVec.ofNat 64 i)
      · exact .inl ha
      · exact .inr (.inr (hg.fresh j h hj i hi' ha))
  have hnew : NewB s d M := by
    intro b hb i hi'
    rw [blocks_split] at hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      have hj' := List.mem_range.mp hj
      rcases hpgO j hj' i hi' with h | ⟨h1, h2⟩ | h
      · exact .inl ⟨_, mem_arr, h⟩
      · left
        dsimp only
        rw [h2]
        exact inMem_of hi (mem_page h1) hi'
      · exact .inr h
    · rcases List.mem_cons.mp hb with rfl | hb
      · by_cases ha : InArr s M ((vblk d M 24).1 + BitVec.ofNat 64 i)
        · exact .inl ⟨_, mem_arr, ha⟩
        · exact .inr (hg.arr i hi' ha)
      · rw [elb] at hb
        exact .inl (inMem_of hi (lb_mem hb) hi')
  -- apart from data memory of `s` missing the old array
  have hfrA : ∀ {a : BitVec 64} {n : Nat}, (∀ i < n, InArr s M (a + BitVec.ofNat 64 i) ∨
      s.get? (a + BitVec.ofNat 64 i) = none) → NoWrap a n → 0 < n → ∀ b ∈ lb s M, b.2 ≠ 0 →
      Apart a n b.1 b.2 := fun ha hna hn b hb h0 =>
    frold_apart ha hna hn (by omega) (hlbS b hb h0).1 (hlbS b hb h0).2 fun q hq hin => by
      obtain ⟨hk, he⟩ := inRange_eq hin
      exact hlbA b hb _ hk (by rw [he]; exact hq)
  have hpg := hg.pages
  have hArrO : ∀ i < blkAt d M 24, InArr s M (ptrAt d M + BitVec.ofNat 64 i) ∨
      s.get? (ptrAt d M + BitVec.ofNat 64 i) = none := fun i hi' => by
    by_cases ha : InArr s M (ptrAt d M + BitVec.ofNat 64 i)
    · exact .inl ha
    · exact .inr (hg.arr i hi' ha)
  have hpgL : ∀ j < lenAt d M, ∀ b ∈ lb s M, b.2 ≠ 0 → Apart (pptr d M j) 1572864 b.1 b.2 := by
    intro j hj b hb h0
    rcases Nat.lt_or_ge j (lenAt s M) with h | h
    · rw [hg.ptr j h]; exact sA3 j h b hb h0
    · refine hfrA (fun i hi' => ?_) (hpg.own j hj).2.2.2.1 (by decide) b hb h0
      rcases hpgO j hj i hi' with h1 | ⟨h1, -⟩ | h1
      · exact .inl h1
      · omega
      · exact .inr h1
  have harL : ∀ b ∈ lb s M, (vblk d M 24).2 ≠ 0 → b.2 ≠ 0 → Apart (vblk d M 24).1 (vblk d M 24).2 b.1 b.2 :=
    fun b hb ha h0 => by
      have hc : capAt d M ≠ 0 := by intro hc; unfold vblk blkAt at ha; simp [hc] at ha
      have hnw : NoWrap (ptrAt d M) (blkAt d M 24) := by rw [blk_eq hc]; exact (hpg.vec.own hc).2.2.2.1
      have ha' : blkAt d M 24 ≠ 0 := ha
      exact hfrA hArrO hnw (by omega) b hb h0
  have hvk : ∀ {o e : Nat}, 0 < e → o + 24 ≤ 104 → VecAt s (at' (at' M 24) o) e →
      (vblk s (at' (at' M 24) o) e) ∈ lb s M → VecAt d (at' (at' M 24) o) e := by
    intro o e he ho hV hb
    have ⟨w0, wp, wl⟩ := vec_hdr (hv o ho)
    have hc : capAt d (at' (at' M 24) o) = capAt s (at' (at' M 24) o) := by unfold capAt; rw [w0]
    refine ⟨by rw [wl, hc]; exact hV.le, by rw [hc]; exact hV.capOk, fun h0 => ?_⟩
    rw [hc] at h0 ⊢
    rw [wp]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hV.own h0
    have hb0 : (vblk s (at' (at' M 24) o) e).2 ≠ 0 := by
      show blkAt _ _ _ ≠ 0
      unfold blkAt; simp only [h0, ↓reduceIte]; intro hz
      have := Nat.mul_eq_zero.mp hz; omega
    have e2 : (vblk s (at' (at' M 24) o) e).2 = capAt s (at' (at' M 24) o) * e := by
      show blkAt _ _ _ = _; unfold blkAt; simp [h0]
    have hk := hlbK _ hb hb0
    rw [e2] at hk
    refine ⟨o1, ?_, hk, o4, o5, o6⟩
    refine (hg.live _ _ (by rw [← e2]; omega) o2 o3 fun i hi' => ?_)
    have := hlbA _ hb i (by rw [e2]; exact hi')
    exact this
  have hlinks : GPowX.MapOk d (at' M 24) := by
    have hf : SameOutside s d fun q => ¬Rest s M q := fun q hq => hR q (Classical.not_not.mp hq)
    refine (hi.links.keep hf (fun q hq => ⟨fun hin => hq ?_, fun hn hin => hq ?_⟩) fun hn => ?_).1
    · obtain ⟨hk, he⟩ := inRange_eq hin
      exact ⟨_, List.mem_cons_self .., _, (by omega : (q - at' M 24).toNat < 104), he.symm⟩
    · obtain ⟨hk, he⟩ := inRange_eq hin
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), _, hk, he.symm⟩
    · obtain ⟨t1, t2, -, -, t5, -, -⟩ := hi.links.tbl hn
      exact (hg.live _ _ (by omega) t5 t1 fun i hi' => hlbA _ (List.mem_cons_self ..) i hi').trans t5.symm
  have hown : ∀ b ∈ memBlocks d M, b.2 ≠ 0 → Mapped d b.1 b.2 ∧ NoWrap b.1 b.2 := by
    intro b hb h0
    rw [blocks_split] at hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      obtain ⟨-, -, o3, o4, -⟩ := hpg.own j (List.mem_range.mp hj)
      exact ⟨o3, o4⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · have hc : capAt d M ≠ 0 := by intro hc; unfold vblk blkAt at h0; simp [hc] at h0
        obtain ⟨-, -, o3, o4, -⟩ := hpg.vec.own hc
        show Mapped d (ptrAt d M) (blkAt d M 24) ∧ NoWrap (ptrAt d M) (blkAt d M 24)
        rw [blk_eq hc]
        exact ⟨o3, o4⟩
      · rw [elb] at hb
        exact ⟨hlbK b hb h0, (hlbS b hb h0).2⟩
  have hgh : ∀ b ∈ memBlocks d M, b.2 ≠ 0 → Apart b.1 b.2 base size := by
    intro b hb h0
    rw [blocks_split] at hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      exact (hpg.own j (List.mem_range.mp hj)).2.2.2.2.1
    · rcases List.mem_cons.mp hb with rfl | hb
      · have hc : capAt d M ≠ 0 := by intro hc; unfold vblk blkAt at h0; simp [hc] at h0
        show Apart (ptrAt d M) (blkAt d M 24) base size
        rw [blk_eq hc]
        exact (hpg.vec.own hc).2.2.2.2.1
      · rw [elb] at hb
        exact hi.gh b (lb_mem hb) h0
  have hhd' : HdrApart d M := by
    intro b hb h0
    rw [blocks_split] at hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      exact (hpg.own j (List.mem_range.mp hj)).2.2.2.2.2.1
    · rcases List.mem_cons.mp hb with rfl | hb
      · have hc : capAt d M ≠ 0 := by intro hc; unfold vblk blkAt at h0; simp [hc] at h0
        show Apart (ptrAt d M) (blkAt d M 24) M 144
        rw [blk_eq hc]
        exact hpg.am hc
      · rw [elb] at hb
        exact hhd b (lb_mem hb) h0
  have hap : apartL (memBlocks d M) := by
    rw [blocks_split]
    unfold apartL
    rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨?_, ⟨fun b hb => harL b (by rw [← elb]; exact hb), by rw [elb]; exact sA2⟩, ?_⟩
    · rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp_of_mem fun {i j} hi' hj' hij _ _ =>
        hpg.pp i j (List.mem_range.mp hi') (List.mem_range.mp hj') (by omega)
    · intro a ha b hb _ h0
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      have hj' := List.mem_range.mp hj
      rcases List.mem_cons.mp hb with rfl | hb
      · have hc : capAt d M ≠ 0 := by intro hc; unfold vblk blkAt at h0; simp [hc] at h0
        show Apart (pptr d M j) 1572864 (ptrAt d M) (blkAt d M 24)
        rw [blk_eq hc]
        exact (hpg.own j hj').2.2.2.2.2.2
      · rw [elb] at hb
        exact hpgL j hj' b hb h0
  have vC : VecAt d (at' (at' M 24) 32) 8 := hvk (by decide) (by decide) (by rw [at_add]; exact hi.chains)
    (by rw [at_add]; exact (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have vE : VecAt d (at' (at' M 24) 56) 8 := hvk (by decide) (by decide) (by rw [at_add]; exact hi.edges)
    (by rw [at_add]; exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  have vU : VecAt d (at' (at' M 24) 80) 4 := hvk (by decide) (by decide) (by rw [at_add]; exact hi.unread)
    (by rw [at_add]; exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..)))))
  rw [at_add] at vC vE vU
  exact ⟨⟨hpg, hu, hlinks, vC, vE, vU, hap, hown, by rw [eN, eL]; exact hi.half, hgh⟩, hhd', hnew, elb⟩

end

end X86.Pilot.Put
