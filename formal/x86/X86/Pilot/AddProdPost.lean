module

public import X86.Pilot.AddProdKeep

/-!
# `constraints::Form::add_product`: the postcondition

`post`: the contract's postcondition from the tail's memory (`Mid`), the jump (`TailAt`) and `add_term`'s (`AT`).
-/

namespace X86.Pilot.AddProd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit

@[expose] public section

variable [AllocModel]

/-- The groups' header after `add_term`. -/
theorem hdrAfter {m : MachineData} (hpre : Pre m) {d0 : DataMem} {d1 m' : MachineData} (hM : Mid m d0)
    (hA : AT m d0 d1 m') :
    word m'.dmem (gv m) = word d0 (gv m) ∧ ptrAt m'.dmem (gv m) = ptrAt d0 (gv m) ∧
      lenAt m'.dmem (gv m) = lenAt d0 (gv m) := by
  have h : ∀ o, o + 8 ≤ 24 → word m'.dmem (gv m + BitVec.ofNat 64 o) = word d0 (gv m + BitVec.ofNat 64 o) :=
    fun o ho => PushKit.word_shift fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact gvKeep hpre hM hA (by omega)
  have h0 := h 0 (by decide)
  rw [BitVec.add_zero] at h0
  exact ⟨h0, h 8 (by decide), by unfold lenAt; rw [h 16 (by decide)]⟩

/-- A word of the groups' block outside the acted-on terms' header, kept. -/
theorem wordAfter {m : MachineData} (hpre : Pre m) {d0 : DataMem} {d1 m' : MachineData} (hM : Mid m d0)
    (hA : AT m d0 d1 m') {o : Nat} (ho : o + 8 ≤ capAt d0 (gv m) * 32)
    (hout : o + 8 ≤ 32 * gOf m + 8 ∨ 32 * gOf m + 32 ≤ o) :
    word m'.dmem (ptrAt d0 (gv m) + BitVec.ofNat 64 o) = word d0 (ptrAt d0 (gv m) + BitVec.ofNat 64 o) :=
  PushKit.word_shift fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact blkKeep hpre hM hA (by omega) (by omega)

/-- **The postcondition.** -/
theorem post {m : MachineData} (hpre : Pre m) {d0 : DataMem} {d1 m' : MachineData} (hM : Mid m d0)
    (hT : TailAt m d0 d1) (hA : AT m d0 d1 m') : Post m m' := by
  obtain ⟨hc, hgc, hgl, pn, ln, pM, p1, p2, pG, pV, pW⟩ := tg hM
  obtain ⟨hv0, hv8, hv16⟩ := hdrAfter hpre hM hA
  have hcap : capAt m'.dmem (gv m) = capAt d0 (gv m) := by unfold capAt; rw [hv0]
  have hlv : linV m'.dmem m = linV d0 m := by unfold linV slotAt; rw [hv8]
  have hsl : slotAt m'.dmem m (gOf m) = ptrAt d0 (gv m) + BitVec.ofNat 64 (32 * gOf m) := by unfold slotAt; rw [hv8]
  -- the terms after `add_term` are not empty
  have hlen' : 0 < lenAt m'.dmem (linV d0 m) := by
    have := congrArg List.length hA.xs
    simp only [elems, List.length_map, List.length_range] at this
    rw [this]
    exact addTerm_pos _
  have hlc' : 0 < capAt m'.dmem (linV d0 m) := by have := hA.vec.le; omega
  have hlb : blkAt d0 (linV d0 m) 24 ≠ 0 → capAt d0 (linV d0 m) ≠ 0 := fun h h0 =>
    h (by unfold blkAt; simp only [h0, ↓reduceIte])
  have hlp : ∀ q, ¬InRange (linP0 m) (linBlk0 m) q →
      ¬InRange (ptrAt d0 (linV d0 m)) (blkAt d0 (linV d0 m) 24) q :=
    fun q hq h => by
      by_cases h0 : blkAt d0 (linV d0 m) 24 = 0
      · rw [h0] at h; exact inRange_zero h
      · rw [hM.lblk] at h0
        rw [hM.lptr h0, hM.lblk] at h
        exact hq h
  -- the groups' block is not the terms' old or new one
  have hP0 : (d0.get? (ptrAt d0 (gv m))).isSome := by
    have := pM 0 (by omega); rwa [BitVec.add_zero] at this
  have hPold : ¬InRange (ptrAt d0 (linV d0 m)) (blkAt d0 (linV d0 m) 24) (ptrAt d0 (gv m)) := by
    have := lold_out hM hM.lbB (addrIn' (by unfold NoWrap; omega_only [pn]) (show 0 < capAt d0 (gv m) * 32 by omega))
      (by unfold NoWrap; omega_only [pn])
    rwa [BitVec.add_zero] at this
  have hne1 : blkAt d0 (linV d0 m) 24 ≠ 0 → ptrAt d0 (gv m) ≠ ptrAt d0 (linV d0 m) := fun h he => by
    have hc' := hlb h
    obtain ⟨-, -, -, o4, -, -⟩ := hM.lvec.own hc'
    have hA' := hM.lbB hc'
    rw [← he] at hA'
    unfold Apart at hA'
    omega_only [hA', hc, hc']
  have hne2 : ptrAt d0 (gv m) ≠ ptrAt m'.dmem (linV d0 m) := fun he => by
    have hn := rel_not_new hA.rel hP0 hPold
    rw [he] at hn
    obtain ⟨-, -, -, o4, -, -⟩ := hA.vec.own (by omega)
    apply hn
    have := addrIn' o4 (show 0 < capAt m'.dmem (linV d0 m) * 24 by omega)
    rwa [BitVec.add_zero] at this
  have hko : ∀ q, ¬InRange (ptrAt d0 (linV d0 m)) (blkAt d0 (linV d0 m) 24) q → (d0.get? q).isSome →
      (m'.dmem.get? q).isSome := fun q h1 h2 => hA.so.2.1 q h1 (by rw [hT.dmem]; exact h2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the groups still a vector
    refine ⟨by rw [hv16, hcap]; exact hM.vec.le, by rw [hcap]; exact hM.vec.capOk, fun h0 => ?_⟩
    rw [hcap] at h0 ⊢
    rw [hv8]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hM.vec.own h0
    refine ⟨o1, ?_, fun i hi => hko _ ?_ (o3 i hi), o4, o5, o6⟩
    · rw [hA.rel.2.2 _ hne1 hne2]
      exact o2
    · exact lold_out hM hM.lbB (addrIn' o4 hi) o4
  · rw [hv16]; exact hM.len
  · intro t ht hne
    rw [hv8, ← hM.keep t ht]
    unfold elem
    have htc : t < capAt d0 (gv m) := by have := hM.vec.le; have := hM.len; split at this <;> omega
    refine List.map_congr_left fun i hi => wordAfter hpre hM hA ?_ ?_
    · have := List.mem_range.mp hi
      omega
    · have := List.mem_range.mp hi
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · left; omega
      · right; omega
  · rw [hsl, wordAfter hpre hM hA (by omega) (by omega)]
    exact hM.key
  · rw [hlv]; exact hA.vec
  · rw [hlv, hA.xs, hM.lxs]
  · rw [hv8, hcap]; exact hM.old
  · intro i hi
    rw [hlv] at hi ⊢
    by_cases h1 : InRange (ptrAt d0 (linV d0 m)) (blkAt d0 (linV d0 m) 24)
      (ptrAt m'.dmem (linV d0 m) + BitVec.ofNat 64 i)
    · have h0 : blkAt d0 (linV d0 m) 24 ≠ 0 := fun h => by rw [h] at h1; exact inRange_zero h1
      rw [hM.lblk] at h0 h1
      rw [hM.lptr h0] at h1
      exact .inr (.inr h1)
    · have hn := hA.rel.1 i hi h1
      by_cases h2 : InRange (ptrM m) (blkM m) (ptrAt m'.dmem (linV d0 m) + BitVec.ofNat 64 i)
      · exact .inr (.inl h2)
      · left
        cases e : m.dmem.get? (ptrAt m'.dmem (linV d0 m) + BitVec.ofNat 64 i) with
        | none => rfl
        | some _ =>
          have := hM.ko _ h2 (by rw [e]; rfl)
          rw [hn] at this
          exact absurd this (by decide)
  · intro q h1 h2 h3 h4
    rw [hv8] at h2
    rw [hlv] at h4
    rw [hA.rel.2.2 q (fun h => fun he => h3 (by rw [he, hM.lptr (by rwa [← hM.lblk])])) h4]
    exact hM.live q h1 h2
  · refine (hM.fr.trans hA.fr).mono fun q h => ?_
    unfold Fr
    rw [hv8, hcap, hlv]
    obtain ⟨hB, hW, h0, w0⟩ := nats hpre.stk
    rcases h with (h | h | h | h | h) | (h | h | h | h | h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr h)))))
    · refine .inr (.inr (.inl ?_))
      rw [inRange_iff (by omega_only [ln, hgc, pn]), ln] at h
      rw [inRange_iff pn]
      omega_only [h, hgc]
    · have h0' : blkAt d0 (linV d0 m) 24 ≠ 0 := fun he => by rw [he] at h; exact inRange_zero h
      rw [hM.lblk] at h0' h
      rw [hM.lptr h0'] at h
      exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · refine .inr (.inr (.inr (.inr (.inr (.inr ?_)))))
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [w0])]; omega_only [w0]),
        toNat_add_ofNat _ _ (by omega_only [w0])] at h
      rw [inRange_iff (by omega_only [w0])]
      omega_only [h]
  · refine ⟨fun r hr => (hA.so.1 r hr).trans (hT.cs r hr), fun q hq hs => ?_, hA.so.2.2.trans hT.df⟩
    exact hko q (hlp q fun h => hq (.inr h)) (hM.ko q (fun h => hq (.inl h)) hs)

end

end X86.Pilot.AddProd
