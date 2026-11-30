module

public import X86.Pilot.STHPre

/-!
# `Hints::push` in `ADCallees.HPush`'s terms: `Hints::stream`'s precondition at its call

`at_get`, `at_word`: a machine `AtCall` (memory the entry's but the frame below RSP) agrees with the entry on every
range apart from the window. `hdr`: the hints' header words there; `str`: stream `i`'s name as `Hints::stream` reads
it; `stream_pre`: `STStream.Pre` there.
-/

namespace X86.Pilot.STHPush

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Pilot.STKAt

@[expose] public section

variable [AllocModel]

theorem at_get {K : Nat} (hK : 328 ≤ K) {m m1 : MachineData} (hs : Stk K m) (hA : STPush.AtCall m m1)
    {a : BitVec 64} {n : Nat} (hN : NoWrap a n) (hW : Apart a n (W K m) (stack + K + 8)) {i : Nat} (hi : i < n) :
    m1.dmem.get? (a + BitVec.ofNat 64 i) = m.dmem.get? (a + BitVec.ofNat 64 i) := by
  refine hA.fr _ fun hx => ?_
  obtain ⟨hWn, -⟩ := hs.nat
  have h0 := hs.sp
  have w0 := hs.wNw
  unfold NoWrap at w0 hN
  unfold Apart at hW
  have hB : (STPush.B m).toNat = (rspOf m).toNat - 48 := toNat_below (by omega)
  rw [inRange_iff (by omega_only [hB, h0, w0, hK]), toNat_add_ofNat _ _ (by omega_only [hN, hi])] at hx
  omega_only [hx, hB, hWn, hW, h0, hi, hN, hK]

theorem at_word {K : Nat} (hK : 328 ≤ K) {m m1 : MachineData} (hs : Stk K m) (hA : STPush.AtCall m m1)
    {a : BitVec 64} {n : Nat} (hN : NoWrap a n) (hW : Apart a n (W K m) (stack + K + 8)) {o : Nat} (ho : o + 8 ≤ n) :
    word m1.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) :=
  word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact at_get hK hs hA hN hW (by omega)

theorem at_live {K : Nat} (hK : 328 ≤ K) {m m1 : MachineData} (hs : Stk K m) (hA : STPush.AtCall m m1) :
    ∀ q, live m1.dmem q = live m.dmem q := by
  refine live_eq hA.fr fun i hi hx => ?_
  have g := hs.wG
  unfold Apart at g
  have hb := base_nw (self := ‹AllocModel›)
  have := at_get hK hs hA hb (by unfold Apart; omega) hi
  obtain ⟨hWn, -⟩ := hs.nat
  have h0 := hs.sp
  have w0 := hs.wNw
  unfold NoWrap at w0 hb
  have hB : (STPush.B m).toNat = (rspOf m).toNat - 48 := toNat_below (by omega)
  rw [inRange_iff (by omega_only [hB, h0, w0, hK]), toNat_add_ofNat _ _ (by omega_only [hb, hi])] at hx
  omega_only [hx, hB, hWn, g, h0, hi, hb, hK]

/-- The hints' header words at a machine `AtCall`. -/
theorem hdr {K : Nat} (hK : 328 ≤ K) {hs : List Strm} {m m1 : MachineData} (h : HPush.Pre K hs m)
    (F : Far K hs m) (hA : STPush.AtCall m m1) :
    word m1.dmem (HPush.hOf m) = word m.dmem (HPush.hOf m) ∧
      ptrAt m1.dmem (HPush.hOf m) = ptrAt m.dmem (HPush.hOf m) ∧
      lenAt m1.dmem (HPush.hOf m) = lenAt m.dmem (HPush.hOf m) := by
  refine ⟨?_, at_word hK h.stk hA h.hMap.2 F.hW (o := 8) (by decide), ?_⟩
  · have := at_word hK h.stk hA h.hMap.2 F.hW (o := 0) (by decide)
    rwa [BitVec.add_zero] at this
  · unfold lenAt
    rw [at_word hK h.stk hA h.hMap.2 F.hW (o := 16) (by decide)]

/-- Stream `i`'s name as `Hints::stream` reads it at a machine `AtCall`: entry `i`'s byte vector's pointer and
length. -/
theorem str {K : Nat} (hK : 328 ≤ K) {hs : List Strm} {m m1 : MachineData} (h : HPush.Pre K hs m)
    (F : Far K hs m) (hA : STPush.AtCall m m1) {i : Nat} (hi : i < hs.length) :
    STStream.sPtr m1.dmem (ptrAt m1.dmem (HPush.hOf m)) i = ptrAt m.dmem (hEnt m.dmem (HPush.hOf m) i) ∧
      STStream.sLen m1.dmem (ptrAt m1.dmem (HPush.hOf m)) i = lenAt m.dmem (hEnt m.dmem (HPush.hOf m) i) := by
  obtain ⟨hvec, hlen, -⟩ := h.hints
  have hc : capAt m.dmem (HPush.hOf m) ≠ 0 := by have := hvec.le; omega
  obtain ⟨-, -, -, bN, -, -⟩ := hvec.own hc
  have bW : Apart (ptrAt m.dmem (HPush.hOf m)) (capAt m.dmem (HPush.hOf m) * 48) (W K m) (stack + K + 8) := by
    have := F.bW _ mem_blk0 (by simp only [blkR, blkAt, hc, ↓reduceIte]; omega)
    simpa only [blkR, blkAt, hc, ↓reduceIte] using this
  have hle : i + 1 ≤ capAt m.dmem (HPush.hOf m) := by have := hvec.le; omega
  rw [(hdr hK h F hA).2.1]
  have e1 : ∀ o, ptrAt m.dmem (HPush.hOf m) + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 o =
      ptrAt m.dmem (HPush.hOf m) + BitVec.ofNat 64 (48 * i + o) := fun o => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  constructor
  · show word m1.dmem (ptrAt m.dmem (HPush.hOf m) + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 8) =
      word m.dmem (ptrAt m.dmem (HPush.hOf m) + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 8)
    rw [e1]
    exact at_word hK h.stk hA bN bW (by omega)
  · show (word m1.dmem (ptrAt m.dmem (HPush.hOf m) + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 16)).toNat =
      (word m.dmem (ptrAt m.dmem (HPush.hOf m) + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 16)).toNat
    rw [e1, at_word hK h.stk hA bN bW (by omega)]

end

end X86.Pilot.STHPush
