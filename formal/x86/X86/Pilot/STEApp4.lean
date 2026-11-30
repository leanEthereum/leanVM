module

public import X86.Pilot.STEApp3

/-!
# `Hints::extend`: a turn's append, the hints after it

`ents`: `self`'s stream `i` holds `other`'s stream `t`'s entries after its own, `other`'s stream `t` is empty, with
their blocks. `hintsV`, `hintsO`: the hints after the append (`appI`, `emp`).
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model
  X86.Pilot.STHPush

@[expose] public section

/-- `other`'s stream `t` emptied. -/
def emp (O : List Strm) (t : Nat) : List Strm := O.modify t fun s => (s.1, [])

theorem cnt_appI_ne {H : List Strm} {i j : Nat} {es : List (List V)} (hj : j < H.length) (hne : j ≠ i) :
    cnt (appI H i es) j = cnt H j := by
  rw [cnt_of (by simp [appI, hj]), cnt_of hj]
  simp only [appI]
  rw [List.getElem_modify_ne _ _ (Ne.symm hne)]

theorem cnt_appI {H : List Strm} {i : Nat} {es : List (List V)} (hi : i < H.length) :
    cnt (appI H i es) i = cnt H i + es.length := by
  rw [cnt_of (by simp [appI, hi]), cnt_of hi]
  simp [appI]

theorem cnt_emp_ne {O : List Strm} {t j : Nat} (hj : j < O.length) (hne : j ≠ t) : cnt (emp O t) j = cnt O j := by
  rw [cnt_of (by simp [emp, hj]), cnt_of hj]
  simp only [emp]
  rw [List.getElem_modify_ne _ _ (Ne.symm hne)]

theorem cnt_emp {O : List Strm} {t : Nat} (ht : t < O.length) : cnt (emp O t) t = 0 := by
  rw [cnt_of (by simp [emp, ht])]
  simp [emp]

variable [AllocModel]

section
variable {d d' : DataMem} {v o : BitVec 64} {H O : List Strm} {i t : Nat} {Ex : List (BitVec 64 × Nat)}
  {X : BitVec 64 → Prop}

theorem ACtx.ko (c : ACtx d d' v o H O i t Ex X) :
    KeptOut d d' (InRange (ptrAt d (sA d v i)) (blkAt d (sA d v i) 24)) :=
  c.va.2.2.2.2.2.2.2.2.2

/-- **The two streams after the append**: `self`'s stream `i` holds `other`'s stream `t`'s entries after its own,
`other`'s stream `t` is empty; their blocks. -/
theorem ACtx.ents (c : ACtx d d' v o H O i t Ex X) :
    EntAt d' (hEnt d v i) ((H[i]'c.hi).1, (H[i]'c.hi).2 ++ (O[t]'c.ht).2) ∧
      eBlks d' (hEnt d v i) ((H[i]'c.hi).2.length + (O[t]'c.ht).2.length) =
        blkR d (hEnt d v i) 1 :: blkR d' (sA d v i) 24 :: (rI d v H i ++ rI d o O t) ∧
      EntAt d' (hEnt d o t) ((O[t]'c.ht).1, []) ∧
      eBlks d' (hEnt d o t) 0 = [blkR d (hEnt d o t) 1, blkR d (sA d o t) 24] := by
  have hi := c.hi
  have ht := c.ht
  obtain ⟨-, -, hle, -, -, m2, -, -⟩ := hgeo c.hv hi
  obtain ⟨-, -, hle', -, -, m2', -, -⟩ := hgeo c.ho ht
  obtain ⟨n1, nb, st⟩ := (hintsAt_iff.mp c.hv).2.2 i hi
  obtain ⟨o1, ob, zst⟩ := (hintsAt_iff.mp c.ho).2.2 t ht
  have e1 := (hEnt_nat c.hv hi).1
  have e2 := (hEnt_nat c.ho ht).1
  have hw : ∀ k < 24, d'.get? (hEnt d v i + BitVec.ofNat 64 k) = d.get? (hEnt d v i + BitVec.ofNat 64 k) :=
    fun k hk => by
      have := c.vbyte (u := 48 * i + k) (by omega) (by omega)
      unfold hEnt
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hw' : ∀ k < 24, d'.get? (hEnt d o t + BitVec.ofNat 64 k) = d.get? (hEnt d o t + BitVec.ofNat 64 k) :=
    fun k hk => by
      have := c.obyte (u := 48 * t + k) (by omega) (by omega)
      unfold hEnt
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
  obtain ⟨cw, pw, lw⟩ := hdr_at hw (Nat.le_refl _)
  obtain ⟨cw', pw', lw'⟩ := hdr_at hw' (Nat.le_refl _)
  have bA := (c.bkR (.inl (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))).1
  have bA' := (c.bkR (.inr (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))).1
  have bZ := (c.bkR (.inr (List.mem_append_left _ (List.mem_append_right _
    (List.mem_cons_of_mem _ List.mem_cons_self))))).1
  have hb : ∀ r ∈ eB d (sA d v i) (H[i]).2.length ++ eB d (sA d o t) (O[t]).2.length,
      BK d d' r ∧ SR r (blkR d (sA d v i) 24) := fun r hr => by
    rcases List.mem_append.mp hr with hr | hr
    · refine c.bkR (.inl (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ ?_))))
      unfold rI
      rw [cnt_of hi]
      exact hr
    · refine c.bkR (.inr (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ ?_)))))
      unfold rI
      rw [cnt_of ht]
      exact hr
  obtain ⟨s1, s2, s3, s4⟩ := str_app st zst c.va hb bZ
  refine ⟨⟨vec_move n1 cw pw lw (BM.of_bk (by decide) n1 bA) fun h0 => (n1.own h0).2.2.2.2.2,
    (bytes_move n1 pw lw bA).trans nb, s1⟩, ?_, ⟨vec_move o1 cw' pw' lw' (BM.of_bk (by decide) o1 bA')
    fun h0 => (o1.own h0).2.2.2.2.2, (bytes_move o1 pw' lw' bA').trans ob, s3⟩, ?_⟩
  · unfold eBlks
    rw [blkR_eq cw pw, ← List.length_append]
    show blkR d (hEnt d v i) 1 :: sBlks d' (hEnt d v i + BitVec.ofNat 64 24) ((H[i]).2 ++ (O[t]).2).length = _
    rw [s2]
    unfold rI
    rw [cnt_of hi, cnt_of ht]
    rfl
  · unfold eBlks
    rw [blkR_eq cw' pw']
    show blkR d (hEnt d o t) 1 :: sBlks d' (hEnt d o t + BitVec.ofNat 64 24) 0 = _
    rw [s4]
    rfl

/-- A vector block of the hints still data memory with its registry entry. -/
theorem ACtx.bmV (c : ACtx d d' v o H O i t Ex X) {w : BitVec 64} {W : List Strm} (hw : HintsAt d w W)
    (hY : SR (blkR d w 48) (blkR d (sA d v i) 24)) : BM d d' w 48 := fun h0 => by
  obtain ⟨-, -, o3, o4, -, -⟩ := (hintsAt_iff.mp hw).1.own h0
  rw [blk_of h0] at hY
  have nO := notIn_of_sr hY o4 c.yN
  refine ⟨fun u hu => c.ko _ (nO u hu) (o3 u hu), ?_⟩
  have := c.live_of (o3 0 (by omega)) (nO 0 (by omega))
  rwa [BitVec.add_zero] at this

/-- **`self` after the append.** -/
theorem ACtx.hintsV (c : ACtx d d' v o H O i t Ex X) : HintsAt d' v (appI H i (O[t]'c.ht).2) := by
  have hi := c.hi
  obtain ⟨hv, hl, -⟩ := hintsAt_iff.mp c.hv
  obtain ⟨cv, pv, lv⟩ := hdr_at (x := v) (x' := v) c.hdrV (Nat.le_refl _)
  have hY := c.sr.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine hintsAt_iff.mpr ⟨vec_move hv cv pv lv (c.bmV c.hv hY.symm)
    fun h0 => (hv.own h0).2.2.2.2.2, by rw [lv, hl, appI_length], fun j hj => ?_⟩
  rw [appI_length] at hj
  have eE : hEnt d' v j = hEnt d v j := by unfold hEnt; rw [pv]
  rw [eE]
  by_cases hji : j = i
  · subst hji
    rw [appI_cnt _ hi]
    exact c.ents.1
  · simp only [appI]
    rw [List.getElem_modify_ne _ _ (Ne.symm hji)]
    exact (c.entV hj hji).1

/-- **`other` after the append.** -/
theorem ACtx.hintsO (c : ACtx d d' v o H O i t Ex X) : HintsAt d' o (emp O t) := by
  have ht := c.ht
  obtain ⟨hv, hl, -⟩ := hintsAt_iff.mp c.ho
  obtain ⟨cv, pv, lv⟩ := hdr_at (x := o) (x' := o) c.hdrO (Nat.le_refl _)
  have hY := c.sr.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  refine hintsAt_iff.mpr ⟨vec_move hv cv pv lv (c.bmV c.ho hY.symm)
    fun h0 => (hv.own h0).2.2.2.2.2, by rw [lv, hl]; simp [emp], fun j hj => ?_⟩
  have hj' : j < O.length := by simpa [emp] using hj
  have eE : hEnt d' o j = hEnt d o j := by unfold hEnt; rw [pv]
  rw [eE]
  by_cases hjt : j = t
  · subst hjt
    simp only [emp, List.getElem_modify_eq]
    exact c.ents.2.2.1
  · simp only [emp]
    rw [List.getElem_modify_ne _ _ (Ne.symm hjt)]
    exact (c.entO hj' hjt).1

end

end

end X86.Pilot.STE
