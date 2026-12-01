module

public import X86.Pilot.NC39AKit3

/-!
# `eq_sums`' fold block task: the kit of the allocation and the zeroing

Zero words from a zeroed range (`word_zero_of`), a block allocated since the entry against memory mapped at it
(`blk_ap`), the frame's words against the callee's frame of `malloc` or `memset` (`fr_notX`).
-/

namespace X86.Pilot.NC39A

open X86.Sym X86.Cfg X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model X86.Alloc X86.AllocModel

@[expose] public section

theorem word_zero_of {d : DataMem} {a : BitVec 64} {n : Nat} (h : bytesOf d a n = List.replicate n 0)
    (hm : Mapped d a n) {o : Nat} (ho : o + 8 ≤ n) : word d (a + BitVec.ofNat 64 o) = 0 := by
  have hget : ∀ i < 8, d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = some ((fun _ => (0 : UInt8)) i) :=
    fun i hi => by
      rw [← add_ofNat_add]
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm (o + i) (by omega))
      have hb := congrArg (fun l => l[o + i]?) h
      simp only [bytesOf, List.getElem?_map, List.getElem?_range (show o + i < n by omega), Option.map_some, hy,
        Option.getD_some, List.getElem?_replicate, show o + i < n by omega, ↓reduceIte] at hb
      rw [hy, hb]
  unfold word
  rw [loadInt_of_get? _ _ 8 _ hget]
  rfl

section
variable [AllocModel] [XHostV]

omit [XHostV] in
/-- A nonempty block allocated since the entry is apart from memory mapped at the entry. -/
theorem blk_ap {m : MachineData} {d : DataMem} {p a : BitVec 64} {n k : Nat} (hB : Blk m d p n) (hn : 0 < n)
    (hm : Mapped m.dmem a k) (hk : 0 < k) (ha : NoWrap a k) : Apart p n a k :=
  fresh_ap (d' := d) ⟨hB.nw, hB.fresh, hB.map, hB.rg⟩ hn hm hk ha

/-- A frame byte at offset `o`, as a number. -/
theorem fr_nat {m : MachineData} (hpre : Pre m) {o j : Nat} (ho : o + j < 336) :
    (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = (G m).toNat + o + j := by
  rw [add_off, gk hpre ho]
  omega

/-- **A frame byte past 8 is not in the callee's frame**: a block allocated since the entry, the 40 bytes below
`G + 8`, the registry, the allocator's window below `G + 8`. -/
theorem fr_notX {m : MachineData} (hpre : Pre m) {p : BitVec 64} {n : Nat} (hB : NoWrap p n)
    (hfr : ∀ i < n, m.dmem.get? (p + BitVec.ofNat 64 i) = none) {o j : Nat} (ho : 8 ≤ o) (hj : o + j < 336) :
    ¬(InRange p n (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      InRange (G m - BitVec.ofNat 64 32) 40 (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      InRange base size (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      InRange (G m + BitVec.ofNat 64 8 - BitVec.ofNat 64 stack) stack (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j))
    := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hq := fr_nat hpre hj
  have kG := hpre.kG
  have k0 := hpre.kNw
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at kG
  unfold NoWrap at k0 b0 hB
  simp only [← Nat.add_assoc] at kG k0
  rintro (h | h | h | h)
  · rw [inRange_iff hB, hq] at h
    have hm := (mapG hpre (Kept.refl m.dmem)).1 (o + j) hj
    rw [show G m + BitVec.ofNat 64 (o + j) = p + BitVec.ofNat 64 ((G m).toNat + o + j - p.toNat) from by
      apply BitVec.eq_of_toNat_eq; rw [gk hpre hj, toNat_add_ofNat _ _ (by omega)]; omega,
      hfr _ (by omega)] at hm
    exact absurd hm (by decide)
  · have e : (G m - BitVec.ofNat 64 32).toNat = (G m).toNat - 32 := toNat_below (by omega)
    rw [inRange_iff (by omega), hq, e] at h
    omega
  · rw [inRange_iff b0, hq] at h
    omega
  · have e : (G m + BitVec.ofNat 64 8 - BitVec.ofNat 64 stack).toNat = (G m).toNat + 8 - stack := by
      rw [toNat_below (by rw [gk hpre (by decide)]; omega), gk hpre (by decide)]
    rw [inRange_iff (by rw [e]; omega), hq, e] at h
    omega

end

end

end X86.Pilot.NC39A
