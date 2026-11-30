module

public import X86.Pilot.PutCell

/-!
# `Mem::bump_access_counts`: the model's turn, `at`'s growth on the decoded `Mem`

`bstep`: one turn of `MemW.bump`; `bump_snoc`: the model over a prefix and one more cell. `at_eff`: from the
invariant before `at` and its growth (`Grown`, `used` raised, data memory kept outside `at`'s bytes and a window `Y`
missing the `Mem`), the invariant after it, the blocks apart from the header, `MemW.ensure` on the decoded `Mem`, and
an effect (`Put.Eff`).
-/

namespace X86.Pilot.Bump

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsKeep
  X86.Pilot.ExecScalarsMemCall X86.Pilot.PutStore X86.Pilot.Put

@[expose] public section

/-- One turn of `MemW.bump`: the `Mem` after cell `c`'s bump. -/
def bstep (c : Nat) (m : MemW) : MemW :=
  { (m.ensure c).setCell c { (m.ensure c).cell c with count := (((m.ensure c).cell c).count + 1) % 2 ^ 32 } with
    counts := max (m.ensure c).counts ((((m.ensure c).cell c).count + 1) % 2 ^ 32) }

theorem bump_cons (c : Nat) (cs : List Nat) (m : MemW) :
    MemW.bump (c :: cs) m = (((m.ensure c).cell c).count :: (MemW.bump cs (bstep c m)).1,
      (MemW.bump cs (bstep c m)).2) := rfl

/-- **The model over a prefix and one more cell.** -/
theorem bump_snoc (l : List Nat) (c : Nat) (m : MemW) :
    MemW.bump (l ++ [c]) m = ((MemW.bump l m).1 ++ [(((MemW.bump l m).2.ensure c).cell c).count],
      bstep c (MemW.bump l m).2) := by
  induction l generalizing m with
  | nil => rfl
  | cons a l ih => rw [List.cons_append, bump_cons, ih, bump_cons]; rfl

variable [AllocModel] {s d : DataMem} {M : BitVec 64}

/-- What `at` may change, with the window `Y`. -/
def AtFr (s : DataMem) (M : BitVec 64) (Y : BitVec 64 → Prop) (q : BitVec 64) : Prop :=
  InRange M 24 q ∨ InRange (M + BitVec.ofNat 64 128) 8 q ∨ InArr s M q ∨ InRange base size q ∨ Y q

/-- **`at`'s growth on the decoded `Mem`**: see the module doc. -/
theorem at_eff (hi : MemInv s M) (hhd : HdrApart s M) (hMm : Mapped s M 144) (hMn : NoWrap M 144)
    (hMG : Apart M 144 base size) {c : Nat} (hg : Grown s d M) (hu : usedAt d M = max (usedAt s M) (c + 1))
    (huo : UsedOk d M) {Y X : BitVec 64 → Prop} (hext : Ext s d (AtFr s M Y)) (hY : ∀ q, Y q → ¬Near s M q)
    (hYX : ∀ q, Y q → X q) :
    MemInv d M ∧ HdrApart d M ∧ memOf d M = (memOf s M).ensure c ∧ Eff s d M X := by
  obtain ⟨sA1, -, -⟩ := split_apart hi.apart
  have h128 : ∀ {q}, InRange (M + BitVec.ofNat 64 128) 8 q → InRange M 144 q :=
    fun h => h.widen (by decide) hMn (by decide)
  have h24 : ∀ {q}, InRange M 24 q → InRange M 144 q := fun h => by
    unfold InRange at h ⊢; omega
  have hfr : ∀ q, ¬Near s M q → ¬Y q → ¬AtFr s M Y q := fun q hN hS hF => by
    rcases hF with h | h | h | h | h
    · exact hN (.inl (h24 h))
    · exact hN (.inl (h128 h))
    · exact hN (.inr (.inl ⟨_, mem_arr, h⟩))
    · exact hN (.inr (.inr h))
    · exact hS h
  have hnwA : ∀ (hc : (vblk s M 24).2 ≠ 0), NoWrap (vblk s M 24).1 (vblk s M 24).2 :=
    fun hc => (hi.own _ mem_arr hc).2
  have hcA : ∀ {q}, InArr s M q → (vblk s M 24).2 ≠ 0 := fun h hz => by
    unfold InArr at h; unfold InRange at h; rw [show blkAt _ _ 24 = 0 from hz] at h; omega
  have hdrq : ∀ o, (24 ≤ o ∧ o < 128 ∨ 136 ≤ o ∧ o < 144) →
      (s.get? (M + BitVec.ofNat 64 o)).isSome ∧ ¬AtFr s M Y (M + BitVec.ofNat 64 o) := by
    intro o ho
    have ho' : o < 144 := by omega
    refine ⟨hMm o ho', ?_⟩
    have hq := inRange_self hMn ho'
    unfold NoWrap at hMn
    rintro (h | h | h | h | h)
    · rw [X86.Sym.inRange_iff (by omega), X86.Sym.toNat_add_ofNat _ _ (by omega)] at h; omega
    · rw [X86.Sym.inRange_iff (by rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]; omega),
        X86.Sym.toNat_add_ofNat _ _ (by omega), X86.Sym.toNat_add_ofNat _ _ (by omega)] at h; omega
    · exact not_inRange_of_apart (apart_symm (hhd _ mem_arr (hcA h))) hMn (hnwA (hcA h)) ho' h
    · exact not_inRange_of_apart hMG hMn base_nw ho' h
    · exact hY _ h (.inl hq)
  have lbq : ∀ b ∈ lb s M, ∀ i < b.2, (s.get? (b.1 + BitVec.ofNat 64 i)).isSome ∧
      ¬AtFr s M Y (b.1 + BitVec.ofNat 64 i) := by
    intro b hb i hi'
    have h0 : b.2 ≠ 0 := by omega
    have hbm := lb_mem hb
    have hnb := (hi.own b hbm h0).2
    refine ⟨(hi.own b hbm h0).1 i hi', ?_⟩
    rintro (h | h | h | h | h)
    · exact not_inRange_of_apart (hhd b hbm h0) hnb hMn hi' (h24 h)
    · exact not_inRange_of_apart (hhd b hbm h0) hnb hMn hi' (h128 h)
    · exact not_inRange_of_apart (apart_symm (sA1 b hb (hcA h) h0)) hnb (hnwA (hcA h)) hi' h
    · exact not_inRange_of_apart (hi.gh b hbm h0) hnb base_nw hi' h
    · exact hY _ h (.inr (.inl (inMem_of hi hbm hi')))
  have hR : ∀ q, Rest s M q → d.get? q = s.get? q := by
    intro q ⟨b, hb, i, hi', he⟩
    subst he
    have hfoot : (s.get? (b.1 + BitVec.ofNat 64 i)).isSome ∧ ¬AtFr s M Y (b.1 + BitVec.ofNat 64 i) := by
      simp only [restL, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only at hi' ⊢
        unfold at'; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hdrq _ (by omega)
      · dsimp only at hi' ⊢
        unfold at'; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hdrq _ (by omega)
      · exact lbq _ (List.mem_cons_self ..) i hi'
      · exact lbq _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) i
          (Nat.lt_of_lt_of_le hi' (vec_part hi.chains))
      · exact lbq _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) i
          (Nat.lt_of_lt_of_le hi' (vec_part hi.edges))
      · exact lbq _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_self ..)))) i (Nat.lt_of_lt_of_le hi' (vec_part hi.unread))
    exact hext _ hfoot.2 hfoot.1
  obtain ⟨hid, hhdd, hnew, -⟩ := grown_inv hi hhd hg huo hR
  refine ⟨hid, hhdd, memOf_ensure hg hu hR, ⟨fun q hq => ?_, hnew,
    fun q n hn hl hm ho => hg.live q n hn hl hm fun i hi' h => ho i hi' ⟨_, mem_arr, h⟩,
    fun q hq hs => hg.kept q (fun h => hq ⟨_, mem_arr, h⟩) hs⟩⟩
  have hs : (s.get? q).isSome := by
    rcases h : s.get? q with _ | x
    · exact absurd (.inr (.inr (.inr (.inl h)))) hq
    · rfl
  refine hext q (hfr q ?_ fun h => hq (.inr (.inr (.inl (hYX q h))))) hs
  intro h
  rcases h with h | h | h
  · exact hq (.inl h)
  · exact hq (.inr (.inl h))
  · exact hq (.inr (.inr (.inr (.inr h))))

end

end X86.Pilot.Bump
