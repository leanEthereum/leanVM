module

public import X86.Pilot.STStreamMiss
public import X86.Pilot.GrowNNOne

/-!
# `Hints::stream`: room for the element

`St0`: after the capacity test (and `grow_one` when full), the vector not full, its elements the entry's, its block
reallocated, the name's copy as at 64; `St`: with the block's pointer in R13, at the store (70). `noGrow`: room
already; the facts at 64 on the header and the old block (`hdr_Z`, `blk_Z`, `vec1`).
-/

namespace X86.Pilot.STStream

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.STStreamWalks

@[expose] public section

variable [AllocModel]

/-- After the capacity test: the vector not full, its elements the entry's, its block reallocated; the name's copy as
at 64; the push's words in registers but the block's pointer. -/
structure St0 (m : MachineData) (q : BitVec 64) (d : MachineData) : Prop where
  rbx : reg d .rbx = vOf m
  r15 : reg d .r15 = capW m
  r14 : reg d .r14 = reg m .rdx
  rbp : reg d .rbp = BitVec.ofNat 64 (lenM m)
  r12 : reg d .r12 = BitVec.ofNat 64 (48 * lenM m)
  rsp : rspOf d = B m + BitVec.ofNat 64 8
  slot : word d.dmem (B m + BitVec.ofNat 64 8) = q
  vec : VecAt d.dmem (vOf m) 48
  len : lenAt d.dmem (vOf m) = lenM m
  lt : lenM m < capAt d.dmem (vOf m)
  xs : elems d.dmem (ptrAt d.dmem (vOf m)) 6 (lenM m) = xsOf m
  nb : ∀ i < capAt d.dmem (vOf m) * 48, ¬InRange (ptrM m) (blkM m) (ptrAt d.dmem (vOf m) + BitVec.ofNat 64 i) →
    m.dmem.get? (ptrAt d.dmem (vOf m) + BitVec.ofNat 64 i) = none
  ol : blkM m ≠ 0 → ptrM m ≠ ptrAt d.dmem (vOf m) → live d.dmem (ptrM m) = none
  lv : ∀ a, (blkM m ≠ 0 → a ≠ ptrM m) → a ≠ ptrAt d.dmem (vOf m) → (nOf m ≠ 0 → a ≠ q) →
    live d.dmem a = live m.dmem a
  qq : nOf m = 0 → q = 1
  q1 : nOf m ≠ 0 → Fresh m.dmem d.dmem q (nOf m) ∧ live d.dmem q = some (nOf m) ∧
    bytesOf d.dmem q (nOf m) = bytesOf m.dmem (nmOf m) (nOf m)
  bW : Apart (ptrAt d.dmem (vOf m)) (capAt d.dmem (vOf m) * 48) (W m) (stack + 288)
  bq : nOf m ≠ 0 → Apart (ptrAt d.dmem (vOf m)) (capAt d.dmem (vOf m) * 48) q (nOf m)
  words : WordsAt d.dmem (B m) (ws m)
  df : d.df = m.df
  ko : KeptOut m.dmem d.dmem (InRange (ptrM m) (blkM m))
  fr : SameOutside m.dmem d.dmem (Fr m d.dmem q)
  none : idxOf m = none
  qnz : nOf m ≠ 0 → q ≠ 0

/-- At the store: `St0`, the block's pointer in R13. -/
structure St (m : MachineData) (q : BitVec 64) (d : MachineData) : Prop extends St0 m q d where
  r13 : reg d .r13 = ptrAt d.dmem (vOf m)

/-- A byte of data memory at the entry misses the name's copy. -/
theorem q_out {m d : MachineData} {q : BitVec 64} (hZ : Z m q d) {a : BitVec 64} (ha : (m.dmem.get? a).isSome) :
    ¬InRange q (nOf m) a := by
  by_cases hn : nOf m = 0
  · rw [hn]
    unfold InRange
    omega
  · exact notFresh (hZ.q1 hn).1 ha

/-- The header's bytes are the entry's at 64. -/
theorem hdr_Z {m d : MachineData} (hpre : Pre m) {q : BitVec 64} (hZ : Z m q d) :
    ∀ i < 24, d.dmem.get? (vOf m + BitVec.ofNat 64 i) = m.dmem.get? (vOf m + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w0, wG, b0, vN, vW, vG⟩ := geo hpre
  intro i hi
  have e : (vOf m + BitVec.ofNat 64 i).toNat = (vOf m).toNat + i := toNat_add_ofNat _ _ (by omega)
  refine hZ.fr _ ?_
  rintro (h | h | h)
  · exact q_out hZ (hpre.vM i hi) h
  · rw [inRange_iff b0, e] at h
    omega_only [h, vG, hi]
  · rw [inRange_iff (by omega_only [w0]), e] at h
    omega_only [h, vW, hi]

/-- The old block's bytes are the entry's at 64. -/
theorem blk_Z {m d : MachineData} (hpre : Pre m) {q : BitVec 64} (hZ : Z m q d) (hc : capM m ≠ 0) :
    ∀ i < capM m * 48, d.dmem.get? (ptrM m + BitVec.ofNat 64 i) = m.dmem.get? (ptrM m + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w0, wG, b0, vN, vW, vG⟩ := geo hpre
  obtain ⟨-, -, oM, oN, oG, -⟩ := hpre.vec.own hc
  have bW := hpre.bW hc
  unfold capM ptrM at *
  unfold NoWrap at oN
  unfold Apart at oG bW
  intro i hi
  have e : (ptrAt m.dmem (vOf m) + BitVec.ofNat 64 i).toNat = (ptrAt m.dmem (vOf m)).toNat + i :=
    toNat_add_ofNat _ _ (by omega)
  refine hZ.fr _ ?_
  rintro (h | h | h)
  · exact q_out hZ (oM i hi) h
  · rw [inRange_iff b0, e] at h
    omega_only [h, oG, hi]
  · rw [inRange_iff (by omega_only [w0]), e] at h
    omega_only [h, bW, hi]

/-- A byte of data memory at the entry is not the name's copy's address. -/
theorem q_ne {m d : MachineData} {q : BitVec 64} (hZ : Z m q d) (hn : nOf m ≠ 0) {a : BitVec 64}
    (ha : (m.dmem.get? a).isSome) : a ≠ q := by
  rintro rfl
  have h := (hZ.q1 hn).1.2.1 0 (by omega)
  simp only [BitVec.add_zero] at h
  rw [h] at ha
  exact absurd ha (by decide)

theorem live_Z {m d : MachineData} {q : BitVec 64} (hZ : Z m q d) {a : BitVec 64} (ha : nOf m ≠ 0 → a ≠ q) :
    live d.dmem a = live m.dmem a := by
  by_cases hn : nOf m = 0
  · exact (hZ.z0 hn).2 a
  · exact (hZ.q1 hn).2.1.2 a (ha hn)

/-- **Room in the vector**: nothing moved. -/
theorem noGrow {m d d' : MachineData} (hpre : Pre m) {q : BitVec 64} (hZ : Z m q d) (hd : d'.dmem = d.dmem)
    (hdf : d'.df = d.df) (hbx : reg d' .rbx = vOf m) (h15 : reg d' .r15 = capW m) (h14 : reg d' .r14 = reg m .rdx)
    (hbp : reg d' .rbp = BitVec.ofNat 64 (lenM m)) (h12 : reg d' .r12 = BitVec.ofNat 64 (48 * lenM m))
    (h13 : reg d' .r13 = ptrM m) (hsp : rspOf d' = B m + BitVec.ofNat 64 8) (hne : lenM m ≠ capM m) : St m q d' := by
  have hle := hpre.vec.le
  have hc : capM m ≠ 0 := by unfold lenM capM at *; omega
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hpre.vec.own hc
  have hh := hdr_Z hpre hZ
  have hb := blk_Z hpre hZ hc
  have hv0 : word d'.dmem (vOf m) = word m.dmem (vOf m) := by
    rw [hd]; exact word_congr fun i hi => hh i (by omega)
  have hw : ∀ o, o + 8 ≤ 24 →
      word d'.dmem (vOf m + BitVec.ofNat 64 o) = word m.dmem (vOf m + BitVec.ofNat 64 o) := fun o ho => by
    rw [hd]
    exact word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hh _ (by omega)
  have hcap : capAt d'.dmem (vOf m) = capM m := by unfold capAt capM capAt; rw [hv0]
  have hptr : ptrAt d'.dmem (vOf m) = ptrM m := hw 8 (by decide)
  have hlen : lenAt d'.dmem (vOf m) = lenM m := by unfold lenAt lenM lenAt; rw [hw 16 (by decide)]
  unfold capM ptrM at *
  have hpq : nOf m ≠ 0 → ptrAt m.dmem (vOf m) ≠ q := fun hn => q_ne hZ hn (by
    have := o3 0 (Nat.mul_pos (Nat.pos_of_ne_zero hc) (by decide))
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using this)
  have hblk : blkM m = capAt m.dmem (vOf m) * 48 := by unfold blkM blkAt; exact PushSiteKit.if_neg' hc
  have hk : Kept m.dmem d'.dmem := by rw [hd]; exact hZ.kept
  have hpos : 0 < capAt m.dmem (vOf m) * 48 := Nat.mul_pos (Nat.pos_of_ne_zero hc) (by decide)
  refine ⟨⟨hbx, h15, h14, hbp, h12, hsp, by rw [hd]; exact hZ.slot, ⟨by rw [hlen, hcap]; exact hle,
    by rw [hcap]; exact hpre.vec.capOk, fun _ => ?_⟩, hlen, by rw [hcap]; unfold lenM at *; omega, ?_, ?_,
    fun _ h => absurd hptr.symm h, fun a _ _ ha => by rw [hd]; exact live_Z hZ ha, (hZ.z0 · |>.1), fun hn => ?_, ?_,
    fun hn => ?_, by rw [hd]; exact hZ.words, hdf.trans hZ.df, KeptOut.of_kept hk _, ?_, hZ.none,
    hZ.qnz⟩, h13.trans hptr.symm⟩
  · rw [hcap, hptr]
    exact ⟨o1, by rw [hd, live_Z hZ hpq]; exact o2, o3.of_kept hk, o4, o5, o6⟩
  · rw [hptr, elems_moved fun i hi => ?_]
    · rfl
    · rw [hd]
      have := hpre.vec.le
      unfold lenM at hi
      exact hb i (by omega)
  · intro i hi h
    rw [hcap] at hi
    rw [hptr, hblk] at h
    exact absurd (inRange_add o4 hi) h
  · obtain ⟨f1, f2, f3⟩ := hZ.q1 hn
    exact ⟨⟨f1.1, f1.2.1, by rw [hd]; exact f1.2.2.1, f1.2.2.2⟩, by rw [hd]; exact f2.1, by rw [hd]; exact f3⟩
  · rw [hcap, hptr]; exact hpre.bW hc
  · rw [hcap, hptr]
    exact (fresh_apart (hZ.q1 hn).1 (by omega) o3 hpos).symm
  · rw [hd]
    exact hZ.fr.mono fun a h => h.elim (.inr ∘ .inr ∘ .inr ∘ .inl)
      fun h => h.elim (.inr ∘ .inr ∘ .inr ∘ .inr ∘ .inl) (.inr ∘ .inr ∘ .inr ∘ .inr ∘ .inr)

/-- The old block misses a range apart from it. -/
theorem oldOut {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hn : NoWrap a n)
    (h : capM m ≠ 0 → Apart (ptrM m) (capM m * 48) a n) :
    ∀ i < n, ¬InRange (ptrM m) (blkM m) (a + BitVec.ofNat 64 i) := by
  intro i hi
  unfold blkM blkAt
  split
  · intro hin
    unfold InRange at hin
    omega
  · next hc =>
    obtain ⟨-, -, -, o4, -, -⟩ := hpre.vec.own hc
    exact not_inRange_of_apart (h hc).symm hn o4 hi

/-- A byte that was not data memory misses the old block. -/
theorem oldOutM {m : MachineData} (hpre : Pre m) {a : BitVec 64} (ha : m.dmem.get? a = none) :
    ¬InRange (ptrM m) (blkM m) a := by
  unfold blkM blkAt
  split
  · intro hin
    unfold InRange at hin
    omega
  · next hc =>
    obtain ⟨-, -, o3, -, -, -⟩ := hpre.vec.own hc
    intro hin
    have := PushSiteKit.mapped_in o3 hin
    rw [ha] at this
    exact absurd this (by decide)

/-- At the call of `grow_one`: the header and the old block the entry's, the vector as at the entry. -/
theorem vec1 {m d d1 : MachineData} (hpre : Pre m) {q : BitVec 64} (hZ : Z m q d)
    (hf1 : SameOutside d.dmem d1.dmem (InRange (B m) 8)) (hk1 : Kept d.dmem d1.dmem) :
    VecAt d1.dmem (vOf m) 48 ∧ capAt d1.dmem (vOf m) = capM m ∧ ptrAt d1.dmem (vOf m) = ptrM m ∧
      lenAt d1.dmem (vOf m) = lenM m ∧ blkAt d1.dmem (vOf m) 48 = blkM m ∧
      ∀ i < capM m * 48, d1.dmem.get? (ptrM m + BitVec.ofNat 64 i) = m.dmem.get? (ptrM m + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w0, wG, b0, vN, vW, vG⟩ := geo hpre
  have hh : ∀ i < 24, d1.dmem.get? (vOf m + BitVec.ofNat 64 i) = m.dmem.get? (vOf m + BitVec.ofNat 64 i) :=
    fun i hi => by
      rw [hf1 _ fun h => ?_, hdr_Z hpre hZ i hi]
      rw [inRange_iff (by omega_only [hB, h0, w0]), toNat_add_ofNat _ _ (by omega_only [vN, hi])] at h
      omega_only [h, vW, hB, hW, h0, hi]
  have hv0 : word d1.dmem (vOf m) = word m.dmem (vOf m) := word_congr fun i hi => hh i (by omega)
  have hw : ∀ o, o + 8 ≤ 24 →
      word d1.dmem (vOf m + BitVec.ofNat 64 o) = word m.dmem (vOf m + BitVec.ofNat 64 o) := fun o ho =>
    word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hh _ (by omega)
  have hcap : capAt d1.dmem (vOf m) = capM m := by unfold capAt capM capAt; rw [hv0]
  have hptr : ptrAt d1.dmem (vOf m) = ptrM m := hw 8 (by decide)
  have hlen : lenAt d1.dmem (vOf m) = lenM m := by unfold lenAt lenM lenAt; rw [hw 16 (by decide)]
  have hblk : blkAt d1.dmem (vOf m) 48 = blkM m := by unfold blkM blkAt; rw [hcap]; rfl
  have hb : ∀ i < capM m * 48,
      d1.dmem.get? (ptrM m + BitVec.ofNat 64 i) = m.dmem.get? (ptrM m + BitVec.ofNat 64 i) := fun i hi => by
      have hc : capM m ≠ 0 := by intro h; rw [h] at hi; omega
      obtain ⟨-, -, -, o4, -, -⟩ := hpre.vec.own hc
      have bW := hpre.bW hc
      unfold NoWrap at o4
      unfold Apart at bW
      unfold capM ptrM at *
      rw [hf1 _ fun h => ?_]
      · exact blk_Z hpre hZ hc i hi
      rw [inRange_iff (by omega_only [hB, h0, w0]), toNat_add_ofNat _ _ (by omega_only [o4, hi])] at h
      omega_only [h, bW, hB, hW, h0, hi]
  refine ⟨⟨by rw [hlen, hcap]; exact hpre.vec.le, by rw [hcap]; exact hpre.vec.capOk, fun hc => ?_⟩, hcap, hptr,
    hlen, hblk, hb⟩
  rw [hcap] at hc ⊢
  rw [hptr]
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hpre.vec.own hc
  have hpq : nOf m ≠ 0 → ptrM m ≠ q := fun hn => q_ne hZ hn (by
    have := o3 0 (Nat.mul_pos (Nat.pos_of_ne_zero hc) (by decide))
    simp only [BitVec.add_zero] at this
    exact this)
  have hl : live d1.dmem (ptrM m) = live d.dmem (ptrM m) :=
    MallocKit.live_eq hf1 (fun i hi h => by
      rw [inRange_iff (by omega_only [hB, h0, w0]), toNat_add_ofNat _ _ (by omega_only [b0, hi])] at h
      omega_only [h, wG, hB, hW, h0, hi]) _
  exact ⟨o1, by rw [hl, live_Z hZ hpq]; exact o2, o3.of_kept (hZ.kept.trans hk1), o4, o5, o6⟩

end

end X86.Pilot.STStream
