module

public import X86.Pilot.STHHit3

/-!
# `Hints::push`'s postcondition: a push into stream `i`, the result

`Ctx.post`: after the push the hints hold `hsI hs i (vecV d e)`, their blocks (`Ctx.blks'`: the old ones, stream
`i`'s new block for its old one, the entry's) pairwise apart with the header, each byte of them in an old block or the
entry's or not data memory before.
-/

namespace X86.Pilot.STHPush

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model

@[expose] public section

variable [AllocModel]

section
variable {d d' : DataMem} {v e : BitVec 64} {hs : List Strm} {i : Nat} {X : BitVec 64 → Prop}

omit [AllocModel] in
theorem app3 {α : Type} {a b c d e f : List α} (h1 : a = b) (h2 : c = d) (h3 : e = f) : a ++ c ++ e = b ++ d ++ f := by
  rw [h1, h2, h3]

/-- The hints after the push. -/
theorem Ctx.hints' (c : Ctx d d' v e hs i X) : HintsAt d' v (hsI hs i (vecV d e)) := by
  obtain ⟨h0, hl, hle, hb, m1, m2, m3, hS⟩ := c.geo
  obtain ⟨cv, pv, lv⟩ := hdr_at (x := v) (x' := v) c.hdr (Nat.le_refl _)
  obtain ⟨hv, -, -⟩ := hintsAt_iff.mp c.hints
  obtain ⟨s1, -, -, -, -⟩ := c.sr
  have hO := s1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [hb] at hO
  have nO := notIn_of_sr hO.symm (by unfold NoWrap; omega) c.oN
  refine hintsAt_iff.mpr ⟨vec_move hv cv pv lv (fun _ => ⟨fun t ht => c.ko _ (nO t ht) (m1 t ht), ?_⟩)
    (fun h0 => (hv.own h0).2.2.2.2.2), by rw [lv, hl]; simp [hsI], fun j hj => ?_⟩
  · have := c.live_of (m1 0 (by omega)) (nO 0 (by omega))
    rwa [BitVec.add_zero] at this
  · have hj' : j < hs.length := by simpa [hsI] using hj
    rw [c.hEnt' j]
    by_cases hne : j = i
    · subst hne
      simp only [hsI, List.getElem_modify_eq]
      exact c.ent_i.1
    · simp only [hsI]
      rw [List.getElem_modify_ne _ _ (Ne.symm hne)]
      exact (c.ent_ne hj' hne).1

/-- The hints' blocks after the push. -/
theorem Ctx.blks' (c : Ctx d d' v e hs i X) : hBlksOf d' v (hsI hs i (vecV d e)) = blkR d v 48 ::
    (Ab d v hs i ++ (blkR d (hEnt d v i) 1 :: (ptrAt d' (sA d v i), capAt d' (sA d v i) * 24) ::
      (rI d v hs i ++ [blkR d e 16])) ++ Bb d v hs i) := by
  have hi := c.hi
  have hL : (hsI hs i (vecV d e)).length = hs.length := by simp [hsI]
  obtain ⟨cv, pv, -⟩ := hdr_at (x := v) (x' := v) c.hdr (Nat.le_refl _)
  rw [hBlksOf_eq, hL, flatMap_at _ hi, blkR_eq cv pv]
  refine congrArg _ (app3 ?_ ?_ ?_)
  · refine flatMap_eq fun j hj => ?_
    have hj' := List.mem_range.mp hj
    rw [c.hEnt' j, cnt_ne (by omega) (by omega)]
    exact (c.ent_ne (by omega) (by omega)).2
  · rw [c.hEnt' i, cnt_i hi]
    exact c.ent_i.2.2
  · refine flatMap_eq fun j hj => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hj
    have ht' := List.mem_range.mp ht
    rw [c.hEnt' _, cnt_ne (by omega) (by omega)]
    exact (c.ent_ne (by omega) (by omega)).2

/-- The ranges that are not the new block: data memory, apart from the old block. -/
theorem Ctx.oth (c : Ctx d d' v e hs i X) : ∀ y ∈ (v, 24) :: blkR d e 16 :: blkR d v 48 :: Rb d v hs i,
    (y.2 ≠ 0 → Mapped d y.1 y.2 ∧ NoWrap y.1 y.2) ∧ SR y (blkR d (sA d v i) 24) := by
  obtain ⟨s1, -, -, -, -⟩ := c.sr
  intro y hy
  refine ⟨fun h0 => ?_, (s1 y hy).symm⟩
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨c.vM, c.vN⟩
  rcases List.mem_cons.mp hy with rfl | hy
  · exact (own_of c.ev h0).imp_right fun h => h.1
  rcases List.mem_cons.mp hy with rfl | hy
  · exact (blks_own c.hints _ mem_blk0 h0).imp_right fun h => h.1
  · exact (blks_own c.hints _ (memR c.hi hy) h0).imp_right fun h => h.1

/-- **A push into stream `i`, the result.** -/
theorem Ctx.post (c : Ctx d d' v e hs i X) : HintsAt d' v (hsI hs i (vecV d e)) ∧
    Sep ((v, 24) :: hBlksOf d' v (hsI hs i (vecV d e))) ∧
    ∀ r ∈ hBlksOf d' v (hsI hs i (vecV d e)), ∀ t < r.2,
      InAny (blkR d e 16 :: hBlksOf d v hs) (r.1 + BitVec.ofNat 64 t) ∨ d.get? (r.1 + BitVec.ofNat 64 t) = none := by
  have hi := c.hi
  obtain ⟨hc, hnN, nb⟩ := c.newb
  obtain ⟨-, s2, s3, s4, s5⟩ := c.sr
  refine ⟨c.hints', ?_, fun r hr t ht => ?_⟩
  · rw [c.blks']
    have p := (perm_mid (Ab d v hs i) (Bb d v hs i) (rI d v hs i) (blkR d (hEnt d v i) 1) (blkR d (sA d v i) 24)
      (ptrAt d' (sA d v i), capAt d' (sA d v i) * 24) (blkR d e 16)).2
    have p2 : ((v, 24) :: blkR d v 48 :: (ptrAt d' (sA d v i), capAt d' (sA d v i) * 24) :: blkR d e 16 ::
        Rb d v hs i).Perm ((ptrAt d' (sA d v i), capAt d' (sA d v i) * 24) :: blkR d e 16 :: (v, 24) ::
        blkR d v 48 :: Rb d v hs i) :=
      List.perm_iff_count.mpr fun x => by simp only [List.count_cons]; omega
    refine sep_perm (((p.cons _).cons _).trans p2).symm ?_
    refine sep_cons.mpr ⟨fun y hy hN hy0 => ?_, sep_cons.mpr ⟨fun y hy => ?_, sep_cons.mpr
      ⟨fun y hy => s2 y (List.mem_cons_of_mem _ hy), sep_cons.mpr ⟨s4, s5⟩⟩⟩⟩
    · obtain ⟨hm, hO⟩ := c.oth y (by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        rcases List.mem_cons.mp hy with rfl | hy
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))
      obtain ⟨m1, m2⟩ := hm hy0
      exact (apart_new m1 m2 (Nat.pos_of_ne_zero hy0) (Nat.pos_of_ne_zero hN) nb
        (notIn_of_sr hO m2 c.oN)).symm
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact (s2 _ List.mem_cons_self).symm
      · exact s3 y hy
  · have hm : r = (ptrAt d' (sA d v i), capAt d' (sA d v i) * 24) ∨ r ∈ blkR d e 16 :: hBlksOf d v hs := by
      rw [c.blks'] at hr
      rw [dec hi]
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with h | ((h | h | h | h | h) | h) <;> simp [h]
    rcases hm with rfl | hm
    · rcases nb t ht with h | h
      · exact .inl ⟨_, List.mem_cons_of_mem _ (mem_O hi), h⟩
      · exact .inr h
    · exact .inl ⟨r, hm, inRange_self ht⟩

end

end

end X86.Pilot.STHPush
