module

public import X86.Pilot.STEInv3

/-!
# `Hints::extend`: the hints after a turn's `Hints::stream`

`hsx_stream`: from `AtS` and `Hints::stream`'s postcondition, `self` holds `hApp H name []` (`name` `other`'s stream
`t`'s), RAX its stream `i`'s header, `hApp H name es = appI _ i es`; the hints `HSx` again.
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model
  X86.Pilot.STHPush X86.Pilot.STKAt

@[expose] public section

variable [AllocModel] {K : Nat} {o : BitVec 64} {hs os : List Strm}

section
variable {m m1 mS : MachineData} {H O : List Strm} {t : Nat}

theorem nm1_eq (ha : AtS K o hs os m H O t m1) : nm1 m1 = (O[t]'ha.ht).1 := by
  obtain ⟨-, -, eN⟩ := hintsAt_iff.mp ha.hx.oth
  obtain ⟨-, nb, -⟩ := eN t ha.ht
  rw [← nb]
  unfold nm1 STStream.nmOf STStream.nOf
  rw [ha.rsi, ha.rdx]
  rfl

/-- **After `Hints::stream`.** -/
theorem hsx_stream (hsz : 0 < size) (hK : 344 ≤ K) (hp : Pre K o hs os m) (ha : AtS K o hs os m H O t m1)
    (hl : H.length < 2 ^ 32) (hn : ∀ s ∈ O, s.1.length < 2 ^ 32) (hq : STStream.Post m1 mS) : ∃ i,
    (∀ es, hApp H (O[t]'ha.ht).1 es = appI (hApp H (O[t]'ha.ht).1 []) i es) ∧
      i < (hApp H (O[t]'ha.ht).1 []).length ∧ reg mS .rax = sA mS.dmem (selfOf m) i ∧
      HSx K o hs os m (hApp H (O[t]'ha.ht).1 []) O mS.dmem ∧
      SameOutside m1.dmem mS.dmem (fun q => InRange (selfOf m) 24 q ∨ InAny (hBlksOf m1.dmem (selfOf m) H) q ∨
        InRange base size q ∨ InRange (STStream.W m1) (stack + 280) q ∨ m1.dmem.get? q = none) := by
  have F := hp.far hsz
  obtain ⟨g1, g2, g3, g4⟩ := geoW hK hp
  have hv : STStream.vOf m1 = selfOf m := ha.rdi
  have hW1 : (STStream.W m1).toNat = (rspOf m).toNat - 64 - (stack + 280) := by
    show (rspOf m1 - BitVec.ofNat 64 (stack + 280)).toNat = _
    rw [ha.rsp, toNat_below (by omega), g4]
  have hx := ha.hx
  have c := sc_of hsz hK hp ha hl hn
  obtain ⟨i, happ, hi, HS1, hrax, hsep, hnew, hso, hko, hbk⟩ := c.post hq
  rw [nm1_eq ha] at happ hi HS1 hsep hnew
  rw [hv] at HS1 hrax hsep hnew hso hko hbk
  obtain ⟨sM, oM⟩ := hdrM hp hx
  obtain ⟨-, -, -, hL, h5⟩ := sepx hx.sep
  have wN' : NoWrap (STStream.W m1) (stack + 280) := c.stk.wNw.mono (by omega)
  have offW : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → Apart a n (W K m) (stack + K + 8) →
      ∀ u < n, ¬InRange (STStream.W m1) (stack + 280) (a + BitVec.ofNat 64 u) := fun hN hA u hu =>
    not_inRange_of_apart (by unfold Apart at hA ⊢; omega) hN wN' hu
  have vB : ∀ r ∈ hBlksOf m1.dmem o O, SR r (blkR m1.dmem (selfOf m) 48) := fun r hr =>
    SR.symm ((List.pairwise_append.mp hL).2.2 _ mem_blk0 r hr)
  have bkO : ∀ r ∈ hBlksOf m1.dmem o O, BK m1.dmem mS.dmem r := fun r hr => by
    have hr' := List.mem_append_right (hBlksOf m1.dmem (selfOf m) H) hr
    obtain ⟨a1, a2, a3⟩ := h5 r hr'
    refine hbk r (blks_own hx.oth r hr) a1.symm (vB r hr) fun u hu => ?_
    have h0 : r.2 ≠ 0 := by omega
    exact offW (blks_own hx.oth r hr h0).2.1 (a3 h0 (by omega)) u hu
  have kO : BK m1.dmem mS.dmem (o, 24) := hbk (o, 24) (fun _ => ⟨oM, hp.oMap.2, F.oG⟩)
    (fun _ _ => F.so.symm) (h5 _ (List.mem_append_left _ mem_blk0)).2.1 (offW hp.oMap.2 F.oW)
  obtain ⟨HO, BO⟩ := hints_keep hx.oth (sep_sub (List.sublist_append_right _ _) hL) (kO (by simp)).1 bkO
  have hL1 : ∀ q, InAny (hBlksOf m1.dmem (selfOf m) H) q →
      InAny (hBlksOf m1.dmem (selfOf m) H ++ hBlksOf m1.dmem o O) q :=
    fun q ⟨r, hr, h⟩ => ⟨r, List.mem_append_left _ hr, h⟩
  have new' : ∀ r ∈ hBlksOf mS.dmem (selfOf m) (hApp H (O[t]'ha.ht).1 []) ++ hBlksOf mS.dmem o O, ∀ u < r.2,
      InAny (hBlksOf m1.dmem (selfOf m) H ++ hBlksOf m1.dmem o O) (r.1 + BitVec.ofNat 64 u) ∨
        m1.dmem.get? (r.1 + BitVec.ofNat 64 u) = none := fun r hr u hu => by
    rcases List.mem_append.mp hr with hr | hr
    · rcases hnew r hr u hu with h | h
      · exact .inl (hL1 _ h)
      · exact .inr h
    · rw [BO] at hr
      exact .inl ⟨r, List.mem_append_right _ hr, inRange_self hu⟩
  have hY : ∀ q, (InRange (selfOf m) 24 q ∨ InAny (hBlksOf m1.dmem (selfOf m) H) q ∨ InRange base size q ∨
      InRange (STStream.W m1) (stack + 280) q ∨ m1.dmem.get? q = none) → Xm K o hs os m q ∨
      InAny (hBlksOf m1.dmem (selfOf m) H ++ hBlksOf m1.dmem o O) q ∨ m1.dmem.get? q = none := fun q hq => by
    rcases hq with h | h | h | h | h
    · exact .inl (.inl h)
    · exact .inr (.inl (hL1 q h))
    · exact .inl (.inr (.inr (.inr (.inl h))))
    · refine .inl (.inr (.inr (.inr (.inr (.inl ?_)))))
      rw [inRange_iff (by omega_only [hW1, g1, g2, g3, hK])] at h
      rw [inRange_iff (by omega_only [hW1, g1, g2, g3, hK])]
      omega_only [h, hW1, g1, g2, g3, hK]
    · exact .inr (.inr h)
  have ko' : KeptOut m1.dmem mS.dmem (InAny (hBlksOf m1.dmem (selfOf m) H ++ hBlksOf m1.dmem o O)) :=
    fun q hq h => hko q (fun h' => hq (hL1 q h')) h
  obtain ⟨n2, s2, k2⟩ := frm_trans hx.new hx.so hx.ko new' hso hY ko'
  refine ⟨i, happ, hi, hrax, ⟨HS1, HO, fun u hu => ((kO (by simp)).1 u hu).trans (hx.oh u hu), ?_, n2, s2, k2⟩,
    hso⟩
  rw [BO]
  refine sep_perm (List.perm_iff_count.mpr fun x => ?_) hsep
  simp only [List.count_cons, List.count_append, List.cons_append, List.count_nil]
  omega

end

end

end X86.Pilot.STE
