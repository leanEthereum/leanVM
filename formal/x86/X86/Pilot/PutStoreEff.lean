module

public import X86.Pilot.PutCell
public import X86.Pilot.StoreX

/-!
# `Mem::put`: a `store` call on the decoded `Mem`

`store_step`: from `store`'s contract (`Store.PostX`) and the invariant before it, with the result's bytes and the
callee's stack missing the `Mem`: the tag 1 only on the model's conflict; otherwise the model's `store`, the linked
byte, the invariant, the effect. Data memory missing the `Mem`, the result and the stack is kept, live blocks there
stay live.
-/

namespace X86.Pilot.Put

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsKeep
  X86.Pilot.ExecScalarsMemCall X86.Pilot.PutStore

@[expose] public section

variable [AllocModel]

/-- What `store` may write beyond the `Mem`: its result, its stack. -/
def SY (s : MachineData) (q : BitVec 64) : Prop :=
  InRange (Store.outOf s) 16 q ∨ InRange (W 424 s) (stack + 424) q

/-- The model's value pair of a `store` call. -/
def sv (s : MachineData) : W2 := (Store.vlo s, Store.vhi s)

omit [AllocModel] in
theorem toNat_wordN1 {d : DataMem} {a : BitVec 64} {n : Nat} (hn : n < 256) :
    wordN d a 1 = BitVec.ofNat 64 n ↔ (wordN d a 1).toNat = n := by
  rw [BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

variable {s s' : MachineData}

/-- **`store` on the decoded `Mem`**: see the module doc. -/
theorem store_step (hpre : Store.Pre s) (hq : Store.PostX s s') (hi : MemInv s.dmem (Store.MOf s))
    (hhd : HdrApart s.dmem (Store.MOf s)) (hY : ∀ q, SY s q → ¬Near s.dmem (Store.MOf s) q) :
    (wordN s'.dmem (Store.outOf s) 1 = 1#64 →
      ∃ f, MemW.store (memOf s.dmem (Store.MOf s)) (Store.cOf s) (sv s) = .error f) ∧
    (wordN s'.dmem (Store.outOf s) 1 ≠ 1#64 → ∃ lk : Bool,
      MemW.store (memOf s.dmem (Store.MOf s)) (Store.cOf s) (sv s) = .ok (lk, memOf s'.dmem (Store.MOf s)) ∧
      wordN s'.dmem (Store.outOf s) 1 = 0 ∧
      wordN s'.dmem (Store.outOf s + BitVec.ofNat 64 1) 1 = (if lk then 1#64 else 0#64) ∧
      MemInv s'.dmem (Store.MOf s) ∧ HdrApart s'.dmem (Store.MOf s) ∧ Eff s.dmem s'.dmem (Store.MOf s) (SY s)) ∧
    (∀ q, ¬Near s.dmem (Store.MOf s) q → ¬SY s q → (s.dmem.get? q).isSome →
      s'.dmem.get? q = s.dmem.get? q) ∧
    (∀ q n, 0 < n → live s.dmem q = some n → Mapped s.dmem q n →
      (∀ i < n, ¬InMem s.dmem (Store.MOf s) (q + BitVec.ofNat 64 i)) → live s'.dmem q = some n) ∧
    SavedOut s s' (InArr s.dmem (Store.MOf s)) := by
  obtain ⟨d, hg, hu, huo, hlt, hext, hE, hO, hsv⟩ := hq
  have hMn := hpre.mN
  have hMm := hpre.mM
  obtain ⟨sA1, -, -⟩ := split_apart hi.apart
  have h128 : ∀ {q}, InRange (Store.MOf s + BitVec.ofNat 64 128) 8 q → InRange (Store.MOf s) 144 q :=
    fun h => h.widen (by decide) hMn (by decide)
  have h24 : ∀ {q}, InRange (Store.MOf s) 24 q → InRange (Store.MOf s) 144 q := fun h => by
    unfold InRange at h ⊢; omega
  have hfr : ∀ q, ¬Near s.dmem (Store.MOf s) q → ¬SY s q → ¬Store.Fr s q := fun q hN hS hF => by
    rcases hF with h | h | h | h | h
    · exact hN (.inl (h24 h))
    · exact hN (.inl (h128 h))
    · exact hN (.inr (.inl ⟨_, mem_arr, h⟩))
    · exact hN (.inr (.inr h))
    · exact hS (.inr h)
  have hnwA : ∀ (hc : (vblk s.dmem (Store.MOf s) 24).2 ≠ 0),
      NoWrap (vblk s.dmem (Store.MOf s) 24).1 (vblk s.dmem (Store.MOf s) 24).2 :=
    fun hc => (hi.own _ mem_arr hc).2
  have hcA : ∀ {q}, InArr s.dmem (Store.MOf s) q → (vblk s.dmem (Store.MOf s) 24).2 ≠ 0 := fun h hz => by
    unfold InArr at h; unfold InRange at h; rw [show blkAt _ _ 24 = 0 from hz] at h; omega
  -- the header's rest and the other blocks are not `at`'s
  have hdrq : ∀ o, (24 ≤ o ∧ o < 128 ∨ 136 ≤ o ∧ o < 144) →
      (s.dmem.get? (Store.MOf s + BitVec.ofNat 64 o)).isSome ∧ ¬Store.Fr s (Store.MOf s + BitVec.ofNat 64 o) := by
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
    · exact not_inRange_of_apart hpre.mG hMn base_nw ho' h
    · exact hY _ (.inr h) (.inl hq)
  have lbq : ∀ b ∈ lb s.dmem (Store.MOf s), ∀ i < b.2, (s.dmem.get? (b.1 + BitVec.ofNat 64 i)).isSome ∧
      ¬Store.Fr s (b.1 + BitVec.ofNat 64 i) := by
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
    · exact hY _ (.inr h) (.inr (.inl (inMem_of hi hbm hi')))
  have hR : ∀ q, Rest s.dmem (Store.MOf s) q → d.get? q = s.dmem.get? q := by
    intro q ⟨b, hb, i, hi', he⟩
    subst he
    have hfoot : (s.dmem.get? (b.1 + BitVec.ofNat 64 i)).isSome ∧ ¬Store.Fr s (b.1 + BitVec.ofNat 64 i) := by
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
  have hens := memOf_ensure hg hu hR
  have eSD : Eff s.dmem d (Store.MOf s) (SY s) := by
    refine ⟨fun q hq => ?_, hnew,
      fun q n hn hl hm ho => hg.live q n hn hl hm fun i hi' h => ho i hi' ⟨_, mem_arr, h⟩,
      fun q hq hs => hg.kept q (fun h => hq ⟨_, mem_arr, h⟩) hs⟩
    have hs : (s.dmem.get? q).isSome := by
      rcases h : s.dmem.get? q with _ | x
      · exact absurd (.inr (.inr (.inr (.inl h)))) hq
      · rfl
    refine hext q (hfr q ?_ fun h => hq (.inr (.inr (.inl h)))) hs
    intro h
    rcases h with h | h | h
    · exact hq (.inl h)
    · exact hq (.inr (.inl h))
    · exact hq (.inr (.inr (.inr (.inr h))))
  -- the cell as the model reads it
  have hx : (memOf d (Store.MOf s)).cell (Store.cOf s) = cellOf d (Store.cA s d) := by
    show (if Store.cOf s / 65536 < lenAt d (Store.MOf s) then _ else _) = _
    simp only [hlt, ↓reduceIte]; rfl
  have hst : MemW.store (memOf s.dmem (Store.MOf s)) (Store.cOf s) (sv s) =
      if ((memOf d (Store.MOf s)).cell (Store.cOf s)).st = 2 ∧
        ((memOf d (Store.MOf s)).cell (Store.cOf s)).w ≠ sv s
      then .error (.conflict (Store.cOf s) ((memOf d (Store.MOf s)).cell (Store.cOf s)).w (sv s))
      else .ok (decide (((memOf d (Store.MOf s)).cell (Store.cOf s)).st = 1),
        (memOf d (Store.MOf s)).setCell (Store.cOf s)
          { (memOf d (Store.MOf s)).cell (Store.cOf s) with w := sv s, st := 2 }) := by
    simp only [MemW.store, ← hens]
  have hxc : (((memOf d (Store.MOf s)).cell (Store.cOf s)).st = 2 ∧
      ((memOf d (Store.MOf s)).cell (Store.cOf s)).w ≠ sv s) ↔ Store.Conflict s d := by
    rw [hx]
    unfold cellOf Store.Conflict Store.stOf sv at'
    rw [toNat_wordN1 (by decide)]
    simp only [ne_eq, Prod.mk.injEq]
  have hdm : ∀ q, (s.dmem.get? q).isSome → ¬Near s.dmem (Store.MOf s) q → ¬InMem d (Store.MOf s) q :=
    fun q hs hN h => by
      rcases eSD.inMem h with h | h
      · exact hN (.inr (.inl h))
      · rw [h] at hs; exact absurd hs (by decide)
  have hsame : ∀ q, ¬Near s.dmem (Store.MOf s) q → ¬SY s q → (s.dmem.get? q).isSome →
      d.get? q = s.dmem.get? q :=
    fun q hN hS hs => hext q (hfr q hN hS) hs
  have hok : ∀ hc : ¬Store.Conflict s d, MemInv s'.dmem (Store.MOf s) ∧ HdrApart s'.dmem (Store.MOf s) ∧
      memOf s'.dmem (Store.MOf s) = (memOf d (Store.MOf s)).setCell (Store.cOf s)
        { (memOf d (Store.MOf s)).cell (Store.cOf s) with w := sv s, st := 2 } ∧
      Eff d s'.dmem (Store.MOf s) (SY s) := fun hc => by
    obtain ⟨⟨k0, k1, k2, k3, k4, k5⟩, k16, kk⟩ := hO hc
    have hZ : ∀ q, (InRange (Store.outOf s) 2 q ∨ InRange (W 424 s) (stack + 424) q) →
        ¬Near d (Store.MOf s) q := fun q hq hN => by
      have hS : SY s q := hq.elim (fun h => .inl (by unfold InRange at h ⊢; omega)) .inr
      have hs : (s.dmem.get? q).isSome := by
        rcases hq with h | h
        · obtain ⟨hk', he⟩ := inRange_eq h; rw [← he]; exact hpre.oM _ (by omega)
        · obtain ⟨hk', he⟩ := inRange_eq h; rw [← he]; exact hpre.stk.wMap _ (by omega)
      rcases hN with h | h | h
      · exact hY q hS (.inl h)
      · exact hdm q hs (hY q hS) h
      · exact hY q hS (.inr (.inr h))
    obtain ⟨hi', hh', -, hdec, eDS⟩ := cell_write hid hhdd hMn hlt (Z := fun q => InRange (Store.outOf s) 2 q ∨
      InRange (W 424 s) (stack + 424) q) (k5.mono fun q h => by
        rcases h with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr h)) hZ kk (v := sv s) k2 k3 k4 k16 (X := SY s)
      fun q h => h.elim (fun h => .inl (by unfold InRange at h ⊢; omega)) .inr
    exact ⟨hi', hh', hdec, eDS⟩
  refine ⟨fun htag => ?_, fun htag => ?_, fun q hN hS hs => ?_, fun q n hn hl hm ho => ?_, hsv⟩
  · by_cases hc : Store.Conflict s d
    · rw [hst]
      split
      · exact ⟨_, rfl⟩
      · rename_i h; exact absurd (hxc.mpr hc) h
    · rw [(hO hc).1.1] at htag; exact absurd htag (by decide)
  · have hc : ¬Store.Conflict s d := fun hc => htag (hE hc).1
    obtain ⟨⟨k0, k1, -, -, -, -⟩, -, -⟩ := hO hc
    obtain ⟨hi', hh', hdec, eDS⟩ := hok hc
    refine ⟨decide (((memOf d (Store.MOf s)).cell (Store.cOf s)).st = 1), ?_, k0, ?_, hi', hh', eSD.trans eDS⟩
    · rw [hst]
      split
      · rename_i h; exact absurd (hxc.mp h) hc
      · rw [hdec]
    · rw [k1, hx]
      unfold cellOf at'
      by_cases h1 : Store.stOf s d = 1#64
      · have : (wordN d (Store.cA s d + BitVec.ofNat 64 20) 1).toNat = 1 := (toNat_wordN1 (by decide)).mp h1
        simp only [h1, ↓reduceIte, this, decide_true]
      · have : (wordN d (Store.cA s d + BitVec.ofNat 64 20) 1).toNat ≠ 1 := fun h =>
          h1 ((toNat_wordN1 (by decide)).mpr h)
        simp only [h1, ↓reduceIte, this, decide_false, Bool.false_eq_true]
  · have e1 := hsame q hN hS hs
    have hsd : (d.get? q).isSome := by rw [e1]; exact hs
    rw [← e1]
    by_cases hc : Store.Conflict s d
    · obtain ⟨-, -, -, ⟨-, hfz, -, -⟩, -, -, -, -, -, -, -, -, esame⟩ := hE hc
      refine esame q fun h => ?_
      rcases h with h | h | h | h
      · exact hS (.inl h)
      · obtain ⟨hk', he⟩ := inRange_eq h
        have := hfz _ hk'
        rw [he] at this; rw [this] at hsd; exact absurd hsd (by decide)
      · exact hN (.inr (.inr h))
      · exact hS (.inr h)
    · obtain ⟨⟨-, -, -, -, -, k5⟩, -, -⟩ := hO hc
      refine k5 q fun h => ?_
      rcases h with h | h | h
      · have hP := hid.pages.own _ hlt
        have hmod := Nat.mod_lt (Store.cOf s) (show 0 < 65536 by decide)
        have hin := cell_sub hP.2.2.2.1 (o := 24 * (Store.cOf s % 65536)) (by omega) rfl (by decide) h
        obtain ⟨hk', he⟩ := inRange_eq hin
        exact hdm q hs hN ⟨_, mem_page hlt, by rw [← he]; exact inRange_self hP.2.2.2.1 hk'⟩
      · exact hS (.inl (by unfold InRange at h ⊢; omega))
      · exact hS (.inr h)
  · have hd := hg.live q n hn hl hm fun i hi' h => ho i hi' ⟨_, mem_arr, h⟩
    by_cases hc : Store.Conflict s d
    · obtain ⟨-, -, -, ⟨-, hfz, -, -⟩, ⟨-, hadd⟩, -⟩ := hE hc
      rw [hadd q fun he => by
        have h0 := hfz 0 (by decide)
        rw [BitVec.add_zero, ← he] at h0
        have := hg.kept q (fun h => ho 0 hn (by rw [BitVec.add_zero]; exact ⟨_, mem_arr, h⟩))
          (by have := hm 0 hn; rwa [BitVec.add_zero] at this)
        rw [h0] at this; exact absurd this (by decide)]
      exact hd
    · exact (hok hc).2.2.2.live q n hn hd (fun i hi' => hg.kept _ (fun h => ho i hi' ⟨_, mem_arr, h⟩) (hm i hi'))
        fun i hi' h => (eSD.inMem h).elim (ho i hi') fun h' => by
          have := hm i hi'; rw [h'] at this; exact absurd this (by decide)

end

end X86.Pilot.Put
