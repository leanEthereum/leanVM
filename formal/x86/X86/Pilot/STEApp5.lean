module

public import X86.Pilot.STEApp4

/-!
# `Hints::extend`: a turn's append, the blocks after it

`blksV`, `blksO`: the hints' blocks after the append; `perm_new`: those and the other ranges from the new block's
point of view; `post`: the separation after it, every new block's byte an old block's or not data memory, the frame.
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model
  X86.Pilot.STHPush

@[expose] public section

variable [AllocModel]

section
variable {d d' : DataMem} {v o : BitVec 64} {H O : List Strm} {i t : Nat} {Ex : List (BitVec 64 × Nat)}
  {X : BitVec 64 → Prop}

/-- **`self`'s blocks after the append.** -/
theorem ACtx.blksV (c : ACtx d d' v o H O i t Ex X) : hBlksOf d' v (appI H i (O[t]'c.ht).2) =
    blkR d v 48 :: (Ab d v H i ++ (blkR d (hEnt d v i) 1 :: blkR d' (sA d v i) 24 :: (rI d v H i ++ rI d o O t)) ++
      Bb d v H i) := by
  have hi := c.hi
  have ht := c.ht
  obtain ⟨cv, pv, -⟩ := hdr_at (x := v) (x' := v) c.hdrV (Nat.le_refl _)
  have eE : ∀ j, hEnt d' v j = hEnt d v j := fun j => by unfold hEnt; rw [pv]
  rw [hBlksOf_eq, appI_length, flatMap_at _ hi, blkR_eq cv pv 48]
  have hA : ((List.range i).flatMap fun j => eBlks d' (hEnt d' v j) (cnt (appI H i (O[t]).2) j)) = Ab d v H i :=
    flatMap_eq fun j hj => by
      have hj' := List.mem_range.mp hj
      rw [eE, cnt_appI_ne (by omega) (by omega)]
      exact (c.entV (by omega) (by omega)).2
  have hB : (((List.range (H.length - (i + 1))).map (i + 1 + ·)).flatMap fun j =>
      eBlks d' (hEnt d' v j) (cnt (appI H i (O[t]).2) j)) = Bb d v H i :=
    flatMap_eq fun j hj => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hj
      have hm' := List.mem_range.mp hm
      rw [eE, cnt_appI_ne (by omega) (by omega)]
      exact (c.entV (by omega) (by omega)).2
  rw [hA, hB, eE, cnt_appI hi, cnt_of hi, c.ents.2.1]

/-- **`other`'s blocks after the append.** -/
theorem ACtx.blksO (c : ACtx d d' v o H O i t Ex X) : hBlksOf d' o (emp O t) =
    blkR d o 48 :: (Ab d o O t ++ [blkR d (hEnt d o t) 1, blkR d (sA d o t) 24] ++ Bb d o O t) := by
  have ht := c.ht
  obtain ⟨cv, pv, -⟩ := hdr_at (x := o) (x' := o) c.hdrO (Nat.le_refl _)
  have eE : ∀ j, hEnt d' o j = hEnt d o j := fun j => by unfold hEnt; rw [pv]
  have hl : (emp O t).length = O.length := by simp [emp]
  rw [hBlksOf_eq, hl, flatMap_at _ ht, blkR_eq cv pv 48]
  have hA : ((List.range t).flatMap fun j => eBlks d' (hEnt d' o j) (cnt (emp O t) j)) = Ab d o O t :=
    flatMap_eq fun j hj => by
      have hj' := List.mem_range.mp hj
      rw [eE, cnt_emp_ne (by omega) (by omega)]
      exact (c.entO (by omega) (by omega)).2
  have hB : (((List.range (O.length - (t + 1))).map (t + 1 + ·)).flatMap fun j =>
      eBlks d' (hEnt d' o j) (cnt (emp O t) j)) = Bb d o O t :=
    flatMap_eq fun j hj => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hj
      have hm' := List.mem_range.mp hm
      rw [eE, cnt_emp_ne (by omega) (by omega)]
      exact (c.entO (by omega) (by omega)).2
  rw [hA, hB, eE, cnt_emp ht, c.ents.2.2.2]

theorem ACtx.perm_new (c : ACtx d d' v o H O i t Ex X) :
    ((v, 24) :: (o, 24) :: hBlksOf d' v (appI H i (O[t]'c.ht).2) ++ hBlksOf d' o (emp O t) ++ Ex).Perm
      (blkR d' (sA d v i) 24 :: Q d v o H O i t Ex) := by
  rw [c.blksV, c.blksO]
  unfold Q Rb Ro
  refine List.perm_iff_count.mpr fun x => ?_
  simp only [List.count_cons, List.count_append, List.cons_append, List.count_nil]
  omega

/-- The blocks only. -/
theorem ACtx.perm_blk (c : ACtx d d' v o H O i t Ex X) :
    (hBlksOf d' v (appI H i (O[t]'c.ht).2) ++ hBlksOf d' o (emp O t)).Perm
        (blkR d' (sA d v i) 24 :: blkR d v 48 :: blkR d o 48 :: (Rb d v H i ++ Ro d o O t)) ∧
      (hBlksOf d v H ++ hBlksOf d o O).Perm
        (blkR d (sA d v i) 24 :: blkR d v 48 :: blkR d o 48 :: (Rb d v H i ++ Ro d o O t)) := by
  rw [c.blksV, c.blksO, dec c.hi, decO c.ht]
  unfold Rb Ro
  constructor <;> refine List.perm_iff_count.mpr fun x => ?_ <;>
    simp only [List.count_cons, List.count_append, List.cons_append, List.count_nil] <;> omega

/-- The ranges but the old block: data memory, not wrapping. -/
theorem ACtx.qOk (c : ACtx d d' v o H O i t Ex X) :
    ∀ x ∈ Q d v o H O i t Ex, x.2 ≠ 0 → Mapped d x.1 x.2 ∧ NoWrap x.1 x.2 := by
  intro x hx h0
  have bo : ∀ {w : BitVec 64} {W : List Strm}, HintsAt d w W → ∀ r ∈ hBlksOf d w W, r.2 ≠ 0 →
      Mapped d r.1 r.2 ∧ NoWrap r.1 r.2 := fun hw r hr h0 => (blks_own hw r hr h0).imp_right fun h => h.1
  unfold Q at hx
  simp only [List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | rfl | rfl | rfl | (hx | hx) | hx
  · exact ⟨c.vM, c.vN⟩
  · exact ⟨c.oM, c.oN⟩
  · exact bo c.hv _ mem_blk0 h0
  · exact bo c.ho _ mem_blk0 h0
  · exact bo c.hv _ (memR c.hi hx) h0
  · exact bo c.ho _ (memRo c.ht hx) h0
  · exact c.exM x hx h0

omit [AllocModel] in
theorem inR_sub {a b B : BitVec 64} {k K : Nat} (hB : NoWrap B K) (hb : NoWrap b k) (h1 : B.toNat ≤ b.toNat)
    (h2 : b.toNat + k ≤ B.toNat + K) (h : InRange b k a) : InRange B K a := by
  unfold NoWrap at hB hb
  rw [inRange_iff (by omega)] at h
  rw [inRange_iff (by omega)]
  omega

/-- A stream header lies in its hints' vector block. -/
theorem sA_in {d : DataMem} {w : BitVec 64} {W : List Strm} (hw : HintsAt d w W) {j : Nat} (hj : j < W.length)
    {a : BitVec 64} (h : InRange (sA d w j) 24 a) : InAny (hBlksOf d w W) a := by
  obtain ⟨-, -, hle, hb, -, m2, -, hS⟩ := hgeo hw hj
  refine ⟨_, mem_blk0, ?_⟩
  rw [hb]
  dsimp only
  exact inR_sub (by unfold NoWrap; omega) (sN hw hj) (by omega) (by omega) h

/-- **After the append**: the separation, every new block's byte an old block's or not data memory, every byte outside
the old blocks, the registry, `X` and bytes not data memory as it was, data memory outside the old blocks kept. -/
theorem ACtx.post (c : ACtx d d' v o H O i t Ex X) :
    Sep ((v, 24) :: (o, 24) :: hBlksOf d' v (appI H i (O[t]'c.ht).2) ++ hBlksOf d' o (emp O t) ++ Ex) ∧
      (∀ r ∈ hBlksOf d' v (appI H i (O[t]'c.ht).2) ++ hBlksOf d' o (emp O t), ∀ u < r.2,
        InAny (hBlksOf d v H ++ hBlksOf d o O) (r.1 + BitVec.ofNat 64 u) ∨ d.get? (r.1 + BitVec.ofNat 64 u) = none) ∧
      SameOutside d d' (fun q => InAny (hBlksOf d v H ++ hBlksOf d o O) q ∨ InRange base size q ∨ X q ∨
        d.get? q = none) ∧
      KeptOut d d' (InAny (hBlksOf d v H ++ hBlksOf d o O)) := by
  have hY : blkR d (sA d v i) 24 ∈ hBlksOf d v H ++ hBlksOf d o O := List.mem_append_left _ (mem_O c.hi)
  have nb : ∀ u < (blkR d' (sA d v i) 24).2, InRange (blkR d (sA d v i) 24).1 (blkR d (sA d v i) 24).2
      ((blkR d' (sA d v i) 24).1 + BitVec.ofNat 64 u) ∨
      d.get? ((blkR d' (sA d v i) 24).1 + BitVec.ofNat 64 u) = none := fun u hu => by
    have hc : capAt d' (sA d v i) ≠ 0 := fun h => by simp [blkR, blkAt, h] at hu
    rw [blk_of hc] at hu ⊢
    exact c.newb u hu
  refine ⟨sep_perm c.perm_new.symm (sep_cons.mpr ⟨fun x hx hN hx0 => ?_, c.sr.2⟩), fun r hr u hu => ?_,
    ?_, fun q hq => c.ko q fun h => hq ⟨_, hY, h⟩⟩
  · obtain ⟨m1, m2⟩ := c.qOk x hx hx0
    exact (apart_new m1 m2 (Nat.pos_of_ne_zero hx0) (Nat.pos_of_ne_zero hN) nb
      (notIn_of_sr (c.sr.1 x hx).symm m2 c.yN)).symm
  · rcases List.mem_cons.mp (c.perm_blk.1.mem_iff.mp hr) with rfl | hr'
    · rcases nb u hu with h | h
      · exact .inl ⟨_, hY, h⟩
      · exact .inr h
    · exact .inl ⟨r, c.perm_blk.2.mem_iff.mpr (List.mem_cons_of_mem _ hr'), inRange_self hu⟩
  · obtain ⟨-, -, -, -, -, -, -, -, hfr, -⟩ := c.va
    refine fun q hq => hfr q fun h => hq ?_
    rcases h with h | h | h | h | h | h
    · obtain ⟨r, hr, h'⟩ := sA_in c.hv c.hi h
      exact .inl ⟨r, List.mem_append_left _ hr, h'⟩
    · obtain ⟨r, hr, h'⟩ := sA_in c.ho c.ht h
      exact .inl ⟨r, List.mem_append_right _ hr, h'⟩
    · exact .inl ⟨_, hY, h⟩
    · obtain ⟨u, hu, rfl⟩ := PushSiteKit.of_inRange h
      rcases c.newb u hu with h' | h'
      · exact .inl ⟨_, hY, h'⟩
      · exact .inr (.inr (.inr h'))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))

end

end

end X86.Pilot.STE
