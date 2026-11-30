module

public import X86.Pilot.StackOpenBasis400Terms

/-!
# `stack_open::open`'s basis: pattern `j`'s claims' block moved by `grow_one`, in memory

`pat_grow`: `grow_one` on pattern `j`'s claims' header (its capacity and pointer written, the old block freed, a new
one with the same words) and writes to the stack and the registry: the same terms, still owned, the patterns' blocks
still fresh.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.GrowKit
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenSpec
  X86.Pilot.StackOpenHead X86.Pilot.StackOpenPs

@[expose] public section

section
variable [AllocModel]

/-- **Pattern `j`'s claims' block moved.** -/
theorem pat_grow {m : MachineData} {d0 d d' : DataMem} {a : BitVec 64} {t : Terms} {j : Nat} {Z : BitVec 64 → Prop}
    (ht : TermsAt d a t) (ho : TermsOwn m d a) (hpf : PatsFresh d0 d a) (hold : ClOld d0 d a) (hr0 : t.rings = [])
    (hj : j < t.patterns.length) (hk0 : ∀ q, (d0.get? q).isSome → (d.get? q).isSome)
    (hmE : ∀ q, d.get? q = none → (mE m).dmem.get? q = none)
    (hZ : ∀ q, Z q → ((mE m).dmem.get? q).isSome ∨ InRange base size q)
    (hA : ∀ q, InRange a 80 q → d'.get? q = d.get? q)
    (hV : VecAt d' (patV d a j) 8) (hlen : lenAt d' (patV d a j) = lenAt d (patV d a j))
    (hM : Moved d d' (ptrAt d (patV d a j)) (blkAt d (patV d a j) 8) (ptrAt d' (patV d a j))
      (capAt d' (patV d a j) * 8) 8)
    (hF : SameOutside d d' fun q => InRange (patV d a j) 16 q ∨
      InRange (ptrAt d (patV d a j)) (blkAt d (patV d a j) 8) q ∨
      InRange (ptrAt d' (patV d a j)) (capAt d' (patV d a j) * 8) q ∨ Z q)
    (hkO : ∀ q, ¬InRange (ptrAt d (patV d a j)) (blkAt d (patV d a j) 8) q → (d.get? q).isSome →
      (d'.get? q).isSome) (hpos : capAt d (patV d a j) < capAt d' (patV d a j)) :
    TermsAt d' a t ∧ TermsOwn m d' a ∧ PatsFresh d0 d' a := by
  have hnP : lenAt d (at' a 24) = t.patterns.length := ht.np
  have hjP : j < lenAt d (at' a 24) := by omega
  have hpl := ho.pats.vec.le
  have hcP : capAt d (at' a 24) ≠ 0 := by omega
  obtain ⟨-, -, -, pN, -, -⟩ := ho.pats.vec.own hcP
  unfold NoWrap at pN
  have oJ : OwnV m d (patV d a j) 8 := ho.patCl j hjP
  have hjl := oJ.vec.le
  have hpb : ∀ p < lenAt d (at' a 24), 1048 * p + 1048 ≤ capAt d (at' a 24) * 1048 := fun p hp => by
    have := Nat.mul_le_mul_left 1048 (show p + 1 ≤ capAt d (at' a 24) by omega); omega
  -- the old block is pattern `j`'s claims' block
  have inOld : ∀ q, InRange (ptrAt d (patV d a j)) (blkAt d (patV d a j) 8) q → InBlk d (patV d a j) 8 q :=
    fun q hq => by
      unfold blkAt at hq
      split at hq
      · unfold InRange at hq; omega
      · exact hq
  -- a byte of data memory at `d` outside the old block is outside the new one
  have nNew : ∀ q, (d.get? q).isSome → ¬InBlk d (patV d a j) 8 q →
      ¬InRange (ptrAt d' (patV d a j)) (capAt d' (patV d a j) * 8) q :=
    fun q hs ho' => hM.not_new hs fun h => ho' (inOld q h)
  -- what the change keeps
  have kQ : ∀ q, ¬InRange (patV d a j) 16 q → ¬InBlk d (patV d a j) 8 q → (d.get? q).isSome →
      (mE m).dmem.get? q = none → ¬InRange base size q → d'.get? q = d.get? q := fun q h1 h2 h3 h4 h5 =>
    hF q fun hx => by
      rcases hx with hx | hx | hx | hx
      · exact h1 hx
      · exact h2 (inOld q hx)
      · exact nNew q h3 h2 hx
      · rcases hZ q hx with hz | hz
        · rw [h4] at hz; exact absurd hz (by decide)
        · exact h5 hz
  -- bytes of data memory at `d0`
  have kOld : ∀ q, (d0.get? q).isSome → (mE m).dmem.get? q = none → ¬InRange base size q →
      d'.get? q = d.get? q := fun q hs h4 h5 => kQ q (fun h => by
        have := hpf.pats q (inR_shift (o := 1048 * j) (by unfold patV at h; exact h)
          (by have := hpb j hjP; omega))
        rw [this] at hs; exact absurd hs (by decide)) (fun h => by
        rw [hpf.cl j hjP q h] at hs; exact absurd hs (by decide)) (hk0 q hs) h4 h5
  -- pattern `p`'s bytes
  have hIn : ∀ p < lenAt d (at' a 24), ∀ o w, 0 < w → o + w ≤ 1048 → ∀ q, InRange (at' (patV d a p) o) w q →
      InBlk d (at' a 24) 1048 q ∧ (ptrAt d (at' a 24)).toNat + (1048 * p + o) ≤ q.toNat ∧
        q.toNat < (ptrAt d (at' a 24)).toNat + (1048 * p + o) + w := fun p hp o w hw hw' q hq => by
    unfold patV at hq
    rw [at2] at hq
    exact ⟨inR_shift (o := 1048 * p + o) hq (by have := hpb p hp; omega),
      (inR_at (N := capAt d (at' a 24) * 1048) pN hw (by have := hpb p hp; omega)).mp hq⟩
  have kP : ∀ p < lenAt d (at' a 24), ∀ o w, 0 < w → o + w ≤ 1048 → (p ≠ j ∨ 16 ≤ o) →
      ∀ q, InRange (at' (patV d a p) o) w q → d'.get? q = d.get? q := fun p hp o w hw hw' hne q hq => by
    obtain ⟨hb, h1, h2⟩ := hIn p hp o w hw hw' q hq
    obtain ⟨b1, b2, b3⟩ := ho.pats.blk hb
    refine kQ q (fun h => ?_) (fun h => hpf.clP j hjP q h hb) b1 b2 b3
    obtain ⟨-, h3, h4⟩ := hIn j hjP 0 16 (by decide) (by decide) q (by
      rwa [show at' (patV d a j) 0 = patV d a j from BitVec.add_zero _])
    rcases hne with hne | hne
    · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := Nat.mul_le_mul_left 1048 (show p + 1 ≤ j by omega); omega
      · have := Nat.mul_le_mul_left 1048 (show j + 1 ≤ p by omega); omega
    · rcases Nat.lt_or_ge p j with hlt | hlt
      · have := Nat.mul_le_mul_left 1048 (show p + 1 ≤ j by omega); omega
      · rcases Nat.lt_or_ge j p with hlt' | hlt'
        · have := Nat.mul_le_mul_left 1048 (show j + 1 ≤ p by omega); omega
        · obtain rfl : p = j := by omega
          omega
  have kC : ∀ p < lenAt d (at' a 24), p ≠ j → ∀ q, InBlk d (patV d a p) 8 q → d'.get? q = d.get? q :=
    fun p hp hne q hq => by
      have oP : OwnV m d (patV d a p) 8 := ho.patCl p hp
      obtain ⟨b1, b2, b3⟩ := oP.blk hq
      exact kQ q (fun h => hpf.clP p hp q hq (inR_shift (o := 1048 * j) (by unfold patV at h; exact h)
        (by have := hpb j hjP; omega))) (hpf.clQ p hp j hjP hne q hq) b1 b2 b3
  have h24 : ∀ q, InRange (at' a 24) 24 q → d'.get? q = d.get? q :=
    fun q hq => hA q (inR_shift (o := 24) hq (by decide))
  obtain ⟨-, hpP, hlP⟩ := hdr3 h24
  have hpv : ∀ p, patV d' a p = patV d a p := fun p => by unfold patV; rw [hpP]
  have z0 : ∀ x : BitVec 64, at' x 0 = x := fun x => BitVec.add_zero _
  -- pattern `j`'s words, moved
  have hwj : wsAt d' (ptrAt d' (patV d a j)) (lenAt d (patV d a j)) =
      wsAt d (ptrAt d (patV d a j)) (lenAt d (patV d a j)) := by
    unfold wsAt
    refine List.map_congr_left fun i hi => word_shift fun k hk => ?_
    have hi := List.mem_range.mp hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine hM.2.2.2.2.2.1 _ ?_
    have hc0 : capAt d (patV d a j) ≠ 0 := by omega
    have hn' := hV.le
    rw [hlen] at hn'
    have : blkAt d (patV d a j) 8 = capAt d (patV d a j) * 8 := by unfold blkAt; simp [hc0]
    rw [this]
    have := Nat.mul_le_mul_left 8 (show i + 1 ≤ lenAt d (patV d a j) by omega)
    omega
  have inS : ∀ {x : BitVec 64} {n : Nat}, 0 < n → InRange x n x := fun {x n} hn => by
    unfold InRange; rw [BitVec.sub_self]; exact hn
  -- the registry at the blocks the terms keep
  have lv : ∀ q, (d.get? q).isSome → ¬InBlk d (patV d a j) 8 q → live d' q = live d q := fun q hs hn =>
    hM.2.2.2.2.2.2.2.2.2.2 q (fun h0 he => hn (inOld q (by rw [he]; exact inS (Nat.pos_of_ne_zero h0))))
      fun he => nNew q hs hn (by rw [he]; exact inS (by omega))
  -- the new block
  have newN : ∀ q, InRange (ptrAt d' (patV d a j)) (capAt d' (patV d a j) * 8) q →
      d0.get? q = none ∧ (mE m).dmem.get? q = none := fun q hq => by
    by_cases ho' : InRange (ptrAt d (patV d a j)) (blkAt d (patV d a j) 8) q
    · have hc0 : capAt d (patV d a j) ≠ 0 := fun h0 => by
        simp only [blkAt, h0, ↓reduceIte] at ho'
        unfold InRange at ho'; omega
      exact ⟨hpf.cl j hjP q (inOld q ho'), oJ.fr hc0 q (inOld q ho')⟩
    · have e : ptrAt d' (patV d a j) + BitVec.ofNat 64 (q - ptrAt d' (patV d a j)).toNat = q := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have hn := hM.2.2.2.2.2.2.1 _ hq (by rw [e]; exact ho')
      rw [e] at hn
      refine ⟨?_, hmE q hn⟩
      cases h0 : d0.get? q with
      | none => rfl
      | some v => have := hk0 q (by rw [h0]; rfl); rw [hn] at this; exact absurd this (by decide)
  have newA : ∀ q, InRange (ptrAt d' (patV d a j)) (capAt d' (patV d a j) * 8) q → (d.get? q).isSome →
      InBlk d (patV d a j) 8 q := fun q hq hs => Classical.byContradiction fun hn => nNew q hs hn hq
  have notOldPats : ∀ q, InBlk d (at' a 24) 1048 q → ¬InBlk d (patV d a j) 8 q := fun q hq h =>
    hpf.clP j hjP q h hq
  have h16 : ∀ p < lenAt d (at' a 24), p ≠ j → ∀ q, InRange (patV d a p) 16 q → d'.get? q = d.get? q :=
    fun p hp hne q hq => kP p hp 0 16 (by decide) (by decide) (.inl hne) q (by rwa [z0])
  have hcpp : ∀ p < lenAt d (at' a 24), p ≠ j → word d' (patV d a p) = word d (patV d a p) ∧
      ptrAt d' (patV d a p) = ptrAt d (patV d a p) := fun p hp hne => by
    have hw := word_in (a := patV d a p) (o := 0) (by decide) (h16 p hp hne)
    rw [z0] at hw
    exact ⟨hw, word_in (a := patV d a p) (o := 8) (by decide) (h16 p hp hne)⟩
  have hblp : ∀ p < lenAt d (at' a 24), p ≠ j → InBlk d' (patV d' a p) 8 = InBlk d (patV d a p) 8 :=
    fun p hp hne => by unfold InBlk capAt; rw [hpv, (hcpp p hp hne).1, (hcpp p hp hne).2]
  have hblj : InBlk d' (patV d' a j) 8 = InRange (ptrAt d' (patV d a j)) (capAt d' (patV d a j) * 8) := by
    unfold InBlk; rw [hpv]
  obtain ⟨hwP, -, -⟩ := hdr3 h24
  have hbl : InBlk d' (at' a 24) 1048 = InBlk d (at' a 24) 1048 := by unfold InBlk capAt; rw [hpP, hwP]
  have pf' : PatsFresh d0 d' a := by
    refine ⟨fun q hq => hpf.pats q (by rwa [← hbl]), fun p hp q hq => ?_, fun p hp q hq hq' => ?_,
      fun p hp p' hp' hne q hq hq' => ?_⟩
    · rw [hlP] at hp
      by_cases hpj : p = j
      · subst hpj; rw [hblj] at hq; exact (newN q hq).1
      · rw [hblp p hp hpj] at hq; exact hpf.cl p hp q hq
    · rw [hlP] at hp
      rw [hbl] at hq'
      by_cases hpj : p = j
      · subst hpj; rw [hblj] at hq
        exact notOldPats q hq' (newA q hq (ho.pats.blk hq').1)
      · rw [hblp p hp hpj] at hq; exact hpf.clP p hp q hq hq'
    · rw [hlP] at hp hp'
      by_cases hpj : p = j
      · subst hpj
        have hpj' : p' ≠ p := fun h => hne h.symm
        rw [hblj] at hq; rw [hblp p' hp' hpj'] at hq'
        have oP : OwnV m d (patV d a p') 8 := ho.patCl p' hp'
        exact hpf.clQ p' hp' p hjP hpj' q hq' (newA q hq (oP.blk hq').1)
      · rw [hblp p hp hpj] at hq
        by_cases hpj' : p' = j
        · subst hpj'; rw [hblj] at hq'
          have oP : OwnV m d (patV d a p) 8 := ho.patCl p hp
          exact hpf.clQ p hp p' hjP hpj q hq (newA q hq' (oP.blk hq).1)
        · rw [hblp p' hp' hpj'] at hq'; exact hpf.clQ p hp p' hp' hne q hq hq'
  -- the terms
  have dOld : ∀ q, (d0.get? q).isSome → ¬InBlk d (patV d a j) 8 q := fun q hs h => by
    rw [hpf.cl j hjP q h] at hs; exact absurd hs (by decide)
  have pat : ∀ p < t.patterns.length,
      (vecW d' (patV d' a p)).map BitVec.toNat = (t.patterns.getD p ⟨[], []⟩).claims ∧
        esAt d' (at' (patV d' a p) 24) 64 = (t.patterns.getD p ⟨[], []⟩).pi := fun p hp => by
    have hp' : p < lenAt d (at' a 24) := by omega
    rw [hpv]
    obtain ⟨q1, q2⟩ := ht.pat p hp
    by_cases hpj : p = j
    · subst hpj
      refine ⟨?_, ?_⟩
      · change (wsAt d' (ptrAt d' (patV d a p)) (lenAt d' (patV d a p))).map BitVec.toNat = _
        rw [hlen, hwj]; exact q1
      · rw [← q2]
        refine esAt_congr fun o ho' => ?_
        rw [atAdd]
        exact word_congr fun i hi => kP p hp' (24 + o) 8 (by decide) (by omega) (.inr (by omega)) _ (inR hi)
    · have oP : OwnV m d (patV d a p) 8 := ho.patCl p hp'
      exact pat_keep ⟨q1, q2⟩ (fun q hq => kP p hp' 0 1048 (by decide) (by decide) (.inl hpj) q (by rwa [z0]))
        fun q hq => kC p hp' hpj q (inR_mono hq (by have := oP.vec.le; omega))
  have patCl : ∀ p < lenAt d' (at' a 24), OwnV m d' (patV d' a p) 8 := fun p hp => by
    rw [hlP] at hp
    rw [hpv]
    by_cases hpj : p = j
    · subst hpj
      exact ⟨hV, fun _ q hq => (newN q hq).2⟩
    · have oP : OwnV m d (patV d a p) 8 := ho.patCl p hp
      refine oP.keepH (fun q hq => kP p hp 0 24 (by decide) (by decide) (.inl hpj) q (by rwa [z0])) (fun h0 => ?_)
        fun _ q hq => hkO q (fun h => hpf.clQ p hp j hjP hpj q hq (inOld q h)) (oP.blk hq).1
      have hs := oP.self (by decide) h0
      exact lv _ (oP.blk hs).1 (hpf.clQ p hp j hjP hpj _ hs)
  have pats : OwnV m d' (at' a 24) 1048 := ho.pats.keepH h24 (fun h0 => by
      have hs := ho.pats.self (by decide) h0
      exact lv _ (ho.pats.blk hs).1 (notOldPats _ hs))
    fun _ q hq => hkO q (fun h => notOldPats q hq (inOld q h)) (ho.pats.blk hq).1
  obtain ⟨hT, hO⟩ := terms_mk (t' := t) ht ho hold hr0 rfl rfl hr0
    (fun q hq => hA q (inR_mono hq (by decide)))
    (fun q hq => hA q (inR_shift (a := a) (o := 48) (m := 32) hq (by decide)))
    (fun q hq => kOld q (hold.cl q hq) (ho.claims.blk hq).2.1 (ho.claims.blk hq).2.2)
    (fun c hc q hq => kOld q (hold.gam c hc q hq) ((ho.gamma c hc).blk hq).2.1 ((ho.gamma c hc).blk hq).2.2)
    (fun q hs => lv q (hk0 q hs) (dOld q hs)) (fun q hs hd => hkO q (fun h => dOld q hs (inOld q h)) hd)
    (by rw [hlP, hnP]) pats pat patCl
  exact ⟨hT, hO, pf'⟩
end

end

end X86.Pilot.StackOpenBasis
