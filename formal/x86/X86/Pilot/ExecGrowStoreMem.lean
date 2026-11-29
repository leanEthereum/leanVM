module

public import X86.Pilot.ExecGrowCap

/-!
# `cpu::execute::Mem::grow`: the memory after the store

The page's descriptor `[65536, p, 65536]` written at slot `L` of the array, the length `L + 1`: the pages one more
(`storePages`), grown from the head's (`storeStep`).
-/

namespace X86.Pilot.ExecGrow

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.GrowKit
  X86.Pilot.ExecPages

@[expose] public section

variable [AllocModel]

/-- One turn's memory step from the head's `h`. -/
def Step (m : MachineData) (h d : DataMem) : Prop :=
  Grown h d (MOf m) ∧ lenAt d (MOf m) = lenAt h (MOf m) + 1 ∧ usedAt d (MOf m) = usedAt h (MOf m) ∧
    Ext h d fun q => InRange (MOf m) 24 q ∨ InArr h (MOf m) q ∨ InRange base size q ∨
      InRange (W 296 m) (stack + 296) q

/-- The store's writes: the length, the slot. -/
structure StoreAt (m : MachineData) (h : DataMem) (p : BitVec 64) (d : MachineData) (d' : DataMem) : Prop where
  st : St36 m h p d
  k : Kept d.dmem d'
  f : SameOutside d.dmem d' fun q => InRange (MOf m + BitVec.ofNat 64 16) 8 q ∨
    InRange (ptrAt d.dmem (MOf m) + BitVec.ofNat 64 (24 * lenAt h (MOf m))) 24 q
  len : word d' (MOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenAt h (MOf m) + 1)
  s0 : word d' (ptrAt d.dmem (MOf m) + BitVec.ofNat 64 (24 * lenAt h (MOf m))) = BitVec.ofNat 64 65536
  s8 : word d' (ptrAt d.dmem (MOf m) + BitVec.ofNat 64 (24 * lenAt h (MOf m)) + BitVec.ofNat 64 8) = p
  s16 : word d' (ptrAt d.dmem (MOf m) + BitVec.ofNat 64 (24 * lenAt h (MOf m)) + BitVec.ofNat 64 16) =
    BitVec.ofNat 64 65536

/-- The numbers the store's proofs use. -/
structure StN (m : MachineData) (h : DataMem) (d : MachineData) : Prop where
  c0 : capAt d.dmem (MOf m) ≠ 0
  pN : (ptrAt d.dmem (MOf m)).toNat + capAt d.dmem (MOf m) * 24 ≤ 2 ^ 64
  room : lenAt h (MOf m) + 1 ≤ capAt d.dmem (MOf m)
  cap : capAt d.dmem (MOf m) ≤ 2 ^ 20
  am : (ptrAt d.dmem (MOf m)).toNat + capAt d.dmem (MOf m) * 24 ≤ (MOf m).toNat ∨
    (MOf m).toNat + 144 ≤ (ptrAt d.dmem (MOf m)).toNat

theorem stN {m : MachineData} {h : DataMem} {p : BitVec 64} {d : MachineData} (hS : St36 m h p d) : StN m h d := by
  have c0 : capAt d.dmem (MOf m) ≠ 0 := by have := hS.room; omega
  obtain ⟨-, -, -, o4, -, -⟩ := hS.vec.own c0
  have a := hS.am
  unfold Apart at a
  exact ⟨c0, o4, hS.room, hS.cap, a⟩

/-- The header's words but the length, and the array's first `L` elements, as at the store's start. -/
theorem storeKeep {m : MachineData} (hpre : Pre m) {h : DataMem} {p : BitVec 64} {d : MachineData} {d' : DataMem}
    (hT : StoreAt m h p d d') :
    word d' (MOf m) = word d.dmem (MOf m) ∧ ptrAt d' (MOf m) = ptrAt d.dmem (MOf m) ∧
      lenAt d' (MOf m) = lenAt h (MOf m) + 1 ∧ usedAt d' (MOf m) = usedAt d.dmem (MOf m) ∧
      ∀ i < 24 * lenAt h (MOf m),
        d'.get? (ptrAt d.dmem (MOf m) + BitVec.ofNat 64 i) =
          d.dmem.get? (ptrAt d.dmem (MOf m) + BitVec.ofNat 64 i) := by
  obtain ⟨c0, pN, room, cap, am⟩ := stN hT.st
  have mN := hpre.mN
  unfold NoWrap at mN
  have hw : ∀ o, (o + 8 ≤ 16 ∨ 128 ≤ o ∧ o + 8 ≤ 144) →
      word d' (MOf m + BitVec.ofNat 64 o) = word d.dmem (MOf m + BitVec.ofNat 64 o) :=
    fun o ho => hT.f.word fun i hi hx => by rcases hx with hx | hx <;> revert hx <;> exec_range
  refine ⟨by simpa only [BitVec.add_zero] using hw 0 (by omega), hw 8 (by omega), ?_, ?_, fun i hi => ?_⟩
  · show (word d' (MOf m + BitVec.ofNat 64 16)).toNat = _
    rw [hT.len, BitVec.toNat_ofNat]
    have := hT.st.hh.pg.len
    omega
  · unfold usedAt; rw [hw 128 (by omega)]
  · exact hT.f _ fun hx => by rcases hx with hx | hx <;> revert hx <;> exec_range

/-- Data memory of the head outside its array is apart from the store's array. -/
theorem apart_arr {m : MachineData} {h : DataMem} {p : BitVec 64} {d : MachineData} (hS : St36 m h p d)
    {b : BitVec 64} {n : Nat} (hn : 0 < n) (hb : Mapped h b n)
    (hout : ∀ i < n, ¬InArr h (MOf m) (b + BitVec.ofNat 64 i)) :
    Apart (ptrAt d.dmem (MOf m)) (capAt d.dmem (MOf m) * 24) b n := by
  obtain ⟨c0, pN, room, cap, am⟩ := stN hS
  refine apart_of_out pN (by omega) hn fun i hi hx => ?_
  obtain ⟨hi', hq⟩ := inRange_eq hx
  have e := hS.arr _ hi' (by rw [hq]; exact hout i hi)
  rw [hq] at e
  have := hb i hi
  rw [e] at this
  exact absurd this (by decide)

/-- The head's pages and the new one, at the store's end. -/
structure PgF (m : MachineData) (h : DataMem) (p : BitVec 64) (d' : DataMem) : Prop where
  old : ∀ j < lenAt h (MOf m), pptr d' (MOf m) j = pptr h (MOf m) j
  new : pptr d' (MOf m) (lenAt h (MOf m)) = p
  bytes : ∀ j < lenAt h (MOf m), ∀ i < 1572864,
    d'.get? (pptr h (MOf m) j + BitVec.ofNat 64 i) = h.get? (pptr h (MOf m) j + BitVec.ofNat 64 i)
  zero : ∀ i < 1572864, d'.get? (p + BitVec.ofNat 64 i) = some 0

/-- **The store's pages**: the head's pages kept with their bytes, the new page `p` zero. -/
theorem storePg {m : MachineData} (hpre : Pre m) {h : DataMem} {p : BitVec 64} {d : MachineData} {d' : DataMem}
    (hT : StoreAt m h p d d') : PgF m h p d' := by
  have hS := hT.st
  have hh := hS.hh
  have hpg := hh.pg
  obtain ⟨hF0, hW, h0, w0, mN, mW, wG, mG, b0, al, fw⟩ := geo hpre
  obtain ⟨c0, pN, room, cap, am⟩ := stN hS
  obtain ⟨hc', hp', hl', hu', hwd'⟩ := storeKeep hpre hT
  have hwh : ∀ i < 24 * lenAt h (MOf m), d'.get? (ptrAt d.dmem (MOf m) + BitVec.ofNat 64 i) =
      h.get? (ptrAt h (MOf m) + BitVec.ofNat 64 i) := fun i hi => (hwd' i hi).trans (hS.wd i hi)
  have hold : ∀ j < lenAt h (MOf m), pptr d' (MOf m) j = pptr h (MOf m) j := fun j hj => by
    unfold pptr
    rw [hp']
    exact word_shift fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hwh _ (by omega)
  -- a head's page: data memory there, apart from the struct, outside its array, apart from the stack
  have hpgj : ∀ j < lenAt h (MOf m), ∀ i < 1572864,
      d'.get? (pptr h (MOf m) j + BitVec.ofNat 64 i) = h.get? (pptr h (MOf m) j + BitVec.ofNat 64 i) := by
    intro j hj i hi
    obtain ⟨-, -, o3, o4, o5, o6, o7⟩ := hpg.own j hj
    have hout := notArr hpg o4 fun _ => o7.symm
    have hA := apart_arr hS (by decide) o3 hout
    have hw := hh.pW j hj
    unfold NoWrap at o4
    unfold Apart at o5 o6 hA hw
    rw [hT.f _ fun hx => by rcases hx with hx | hx <;> revert hx <;> exec_range]
    refine hS.ext _ (fun hx => ?_) (o3 i hi)
    rcases hx with hx | hx | hx | hx
    · revert hx; exec_range
    · exact hout i hi hx
    · revert hx; exec_range
    · revert hx; exec_range
  have pM : Apart p 1572864 (MOf m) 144 := apart_fresh hS.nw (by decide) (by decide) hS.fresh hh.mM
  have pa := hS.pa
  have pnw := hS.nw
  unfold Apart at pM pa
  unfold NoWrap at pnw
  refine ⟨hold, ?_, hpgj, fun i hi => ?_⟩
  · unfold pptr
    rw [hp', show 24 * lenAt h (MOf m) + 8 = 24 * lenAt h (MOf m) + 8 from rfl, add_ofNat_add]
    exact hT.s8
  · rw [hT.f _ fun hx => by rcases hx with hx | hx <;> revert hx <;> exec_range]
    exact hS.zero i hi

/-- **The store's memory**: one page more, a step from the head's, the head's facts again. -/
theorem storeStep {m : MachineData} (hpre : Pre m) {h : DataMem} {p : BitVec 64} {d : MachineData} {d' : DataMem}
    (hT : StoreAt m h p d d') : Step m h d' ∧ HdM m d' := by
  have hS := hT.st
  have hh := hS.hh
  have hpg := hh.pg
  obtain ⟨hF0, hW, h0, w0, mN, mW, wG, mG, b0, al, fw⟩ := geo hpre
  obtain ⟨c0, pN, room, cap, am⟩ := stN hS
  obtain ⟨hc', hp', hl', hu', hwd'⟩ := storeKeep hpre hT
  obtain ⟨hold, hnew, hbytes, hzero⟩ := storePg hpre hT
  have hlt := hS.lt
  have hidx := hpre.idx
  have hcap' : capAt d' (MOf m) = capAt d.dmem (MOf m) := by unfold capAt; rw [hc']
  have hblk' : blkAt d' (MOf m) 24 = capAt d.dmem (MOf m) * 24 := by unfold blkAt; rw [hcap']; simp [c0]
  have hlv : ∀ q, live d' q = live d.dmem q := live_eq hT.f fun i hi hx => by
    obtain ⟨-, -, -, -, o5, -⟩ := hS.vec.own c0
    unfold Apart at o5
    rcases hx with hx | hx <;> revert hx <;> exec_range
  have hwh : ∀ i < 24 * lenAt h (MOf m), d'.get? (ptrAt d.dmem (MOf m) + BitVec.ofNat 64 i) =
      h.get? (ptrAt h (MOf m) + BitVec.ofNat 64 i) := fun i hi => (hwd' i hi).trans (hS.wd i hi)
  have hwj : ∀ j < lenAt h (MOf m), ∀ o, o + 8 ≤ 24 →
      word d' (ptrAt d.dmem (MOf m) + BitVec.ofNat 64 (24 * j + o)) =
        word h (ptrAt h (MOf m) + BitVec.ofNat 64 (24 * j + o)) := fun j hj o ho => word_shift fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hwh _ (by omega)
  have hkd : KeptOut h d' (InArr h (MOf m)) := fun q hq hs => hT.k q (hS.kept q hq hs)
  have hlive : ∀ q n, 0 < n → live h q = some n → Mapped h q n →
      (∀ i < n, ¬InArr h (MOf m) (q + BitVec.ofNat 64 i)) → live d' q = some n := fun q n hn hq hm ho => by
    rw [hlv]; exact hS.live q n hn hq hm ho
  have hpM : Mapped d' p 1572864 := fun i hi => by rw [hzero i hi]; rfl
  have pM : Apart p 1572864 (MOf m) 144 := apart_fresh hS.nw (by decide) (by decide) hS.fresh hh.mM
  have pW : Apart p 1572864 (W 296 m) (stack + 304) := apart_fresh hS.nw (by decide) (by omega) hS.fresh hh.wM
  have hL1 : lenAt h (MOf m) + 1 ≤ 65536 := by omega
  -- the pages at the end
  have hpg' : PagesAt d' (MOf m) := by
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hS.vec.own c0
    refine ⟨⟨by rw [hl', hcap']; omega, by rw [hcap']; exact hS.vec.capOk, fun _ => ?_⟩, by rw [hcap']; exact cap,
      by rw [hl']; exact hL1, fun j hj => ?_, fun j hj => ?_, fun i j hi hj hne => ?_, fun _ => ?_⟩
    · rw [hcap', hp', hlv]
      exact ⟨o1, o2, o3.of_kept hT.k, o4, o5, o6⟩
    · rw [hl'] at hj
      rw [hp']
      rcases Nat.lt_or_ge j (lenAt h (MOf m)) with hj' | hj'
      · rw [show 24 * j = 24 * j + 0 from rfl, hwj j hj' 0 (by decide), hwj j hj' 16 (by decide)]
        exact hpg.desc j hj'
      · obtain rfl : j = lenAt h (MOf m) := by omega
        rw [add_ofNat_add]
        exact ⟨hT.s0, hT.s16⟩
    · rw [hl'] at hj
      rw [hcap', hp']
      rcases Nat.lt_or_ge j (lenAt h (MOf m)) with hj' | hj'
      · rw [hold j hj']
        obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hpg.own j hj'
        have hout := notArr hpg q4 fun _ => q7.symm
        exact ⟨q1, hlive _ _ (by decide) q2 q3 hout, fun i hi => hkd _ (hout i hi) (q3 i hi), q4, q5, q6,
          (apart_arr hS (by decide) q3 hout).symm⟩
      · obtain rfl : j = lenAt h (MOf m) := by omega
        rw [hnew, hlv]
        exact ⟨hS.p0, hS.lp, hpM, hS.nw, hS.pG, pM, hS.pa⟩
    · rw [hl'] at hi hj
      rcases Nat.lt_or_ge i (lenAt h (MOf m)) with hi' | hi' <;>
        rcases Nat.lt_or_ge j (lenAt h (MOf m)) with hj' | hj'
      · rw [hold i hi', hold j hj']; exact hpg.pp i j hi' hj' hne
      · obtain rfl : j = lenAt h (MOf m) := by omega
        rw [hold i hi', hnew]
        exact (apart_fresh hS.nw (by decide) (by decide) hS.fresh (hpg.own i hi').2.2.1).symm
      · obtain rfl : i = lenAt h (MOf m) := by omega
        rw [hold j hj', hnew]
        exact apart_fresh hS.nw (by decide) (by decide) hS.fresh (hpg.own j hj').2.2.1
      · omega
    · rw [hcap', hp']; exact hS.am
  have hG : Grown h d' (MOf m) := by
    refine ⟨hpg', by rw [hl']; omega, hold, hbytes, fun j h1 h2 i hi => ?_, fun j h1 h2 i hi _ => ?_,
      fun i hi hn => ?_, hkd, hlive⟩
    · rw [hl'] at h2
      obtain rfl : j = lenAt h (MOf m) := by omega
      rw [hnew]; exact hzero i hi
    · rw [hl'] at h2
      obtain rfl : j = lenAt h (MOf m) := by omega
      rw [hnew]; exact hS.fresh i hi
    · rw [hblk'] at hi
      rw [hp'] at hn ⊢
      exact hS.arr i hi hn
  have husedh : usedAt d.dmem (MOf m) = usedAt h (MOf m) := by
    unfold usedAt
    rw [ext_word hS.ext (hh.mM.shift (by omega)) fun i hi hx => by
      rcases hx with hx | hx | hx | hx
      · revert hx; exec_range
      · exact notArr hpg hpre.mN hpg.am (128 + i) (by omega) (by rw [add_ofNat_add]; exact hx)
      · revert hx; exec_range
      · revert hx; exec_range]
  refine ⟨⟨hG, hl', by rw [hu', husedh], (hS.ext.trans (Ext.of_same hT.f)).mono fun q hx hs => ?_⟩,
    ⟨hpg', by rw [hu', husedh]; exact hh.used, hS.wM.of_kept hT.k, hS.mM.of_kept hT.k, fun _ => ?_,
      fun j hj => ?_⟩⟩
  · rcases hx with hx | hx | hx
    · exact hx
    · exact .inl (by revert hx; exec_range)
    · by_cases hn' : InArr h (MOf m) q
      · exact .inr (.inl hn')
      exfalso
      have hin : InRange (ptrAt d.dmem (MOf m)) (capAt d.dmem (MOf m) * 24) q := by revert hx; exec_range
      obtain ⟨hi', hq⟩ := inRange_eq hin
      have e := hS.arr _ hi' (by rw [hq]; exact hn')
      rw [hq] at e
      rw [e] at hs
      exact absurd hs (by decide)
  · rw [hcap', hp']; exact hS.aW
  · rw [hl'] at hj
    rcases Nat.lt_or_ge j (lenAt h (MOf m)) with hj' | hj'
    · rw [hold j hj']; exact hh.pW j hj'
    · obtain rfl : j = lenAt h (MOf m) := by omega
      rw [hnew]; exact pW

end

end X86.Pilot.ExecGrow
