module

public import X86.Pilot.DispatchAllocProject

/-!
# `Terms::project`'s join: every slot, its block fresh, live and apart from the others

From `AJoined (fam V) m m'` (`dispatch`'s return through `ADispatchSpec`): every slot below `n` is `NC35Model.Slot`
of the run of its range, over the join's memory, its block's bytes not data memory at the dispatch entry (`slots`);
two slots' blocks are apart (`slots_apart`), within a range by the task's `Done.ap` and across ranges by the join's
apartness of new bytes. The slot's words are read over the dispatch entry (`capJ`, `ptrJ`).
-/

namespace X86.Pilot.DispatchAllocProject

open X86 X86.Sym X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc

@[expose] public section

variable [AllocModel] {V : MachineData → Nat → Nat → BitVec 64} {m m' : MachineData}

/-- Slot `b`'s capacity and pointer in `d`. -/
def capJ (m : MachineData) (d : DataMem) (b : Nat) : BitVec 64 := word d (outD m b)
def ptrJ (m : MachineData) (d : DataMem) (b : Nat) : BitVec 64 := word d (outD m b + BitVec.ofNat 64 8)

omit [AllocModel] in
theorem outD_add (b o : Nat) : outD m b + BitVec.ofNat 64 o = outB m + BitVec.ofNat 64 (24 * b + o) := by
  unfold outD
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A byte of slot `b` is an output of a range holding `b`. -/
theorem inOut (hA : At m) {s e b o : Nat} (hs : s ≤ b) (hb : b < e) (he : e ≤ nOf m) (ho : o < 24) :
    InRange (outD m s) (24 * (e - s)) (outD m b + BitVec.ofNat 64 o) := by
  have h := hA.oNw
  unfold NoWrap at h
  rw [out_iff hA (by omega) he, outD_add, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **Slot `b` from its range's run `r`**: the slot over the join, its words the run's, its block new bytes of the
run. -/
structure SlotRun (m m' : MachineData) (V : MachineData → Nat → Nat → BitVec 64) (r : MachineData × MachineData)
    (b : Nat) : Prop where
  slot : NC35Model.Slot r.1 V m'.dmem b
  cap : capJ m m'.dmem b = NC35Model.capS r.1 r.2.dmem b
  ptr : ptrJ m m'.dmem b = NC35Model.slotP r.1 r.2.dmem b
  new : capJ m m'.dmem b ≠ 0 → ∀ i < 16 * (capJ m m'.dmem b).toNat,
    NewIn r.1 r.2 (ptrJ m m'.dmem b + BitVec.ofNat 64 i)

omit [AllocModel] in
theorem pos_of_ne {c : BitVec 64} (hc : c ≠ 0) : 0 < c.toNat :=
  Nat.pos_of_ne_zero fun h0 ↦ hc (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))

theorem slot_of (hA : At m) {t : Nat × Nat} {r : MachineData × MachineData} (h : TileRun (fam V) m m' t r)
    (hs : t.1 < t.2) (he : t.2 ≤ nOf m) {b : Nat} (h1 : t.1 ≤ b) (h2 : b < t.2) : SlotRun m m' V r b := by
  have hi := h.entry
  have hq : NC35Model.Post V r.1 r.2 := h.ret.1
  have hsl := hq.1.slot b (by rw [sOf_eq hi hs he]; exact h1) (by rw [eOf_eq hi he]; exact h2)
  have hO := outE_eq hA hi b
  have wO : ∀ o, o + 8 ≤ 24 →
      word m'.dmem (outD m b + BitVec.ofNat 64 o) = word r.2.dmem (outD m b + BitVec.ofNat 64 o) :=
    fun o ho ↦ word_congr fun j hj ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h.out _ (inOut hA h1 h2 he (by omega))
  have w0 : word m'.dmem (outD m b) = word r.2.dmem (outD m b) := by
    have := wO 0 (by omega)
    simpa using this
  have cE : capJ m m'.dmem b = NC35Model.capS r.1 r.2.dmem b := by
    unfold capJ NC35Model.capS
    rw [hO, w0]
  have pE : ptrJ m m'.dmem b = NC35Model.slotP r.1 r.2.dmem b := by
    unfold ptrJ NC35Model.slotP
    rw [hO, wO 8 (by omega)]
  have cE' : NC35Model.capS r.1 m'.dmem b = NC35Model.capS r.1 r.2.dmem b := by
    rw [← cE]; unfold capJ NC35Model.capS; rw [hO]
  have pE' : NC35Model.slotP r.1 m'.dmem b = NC35Model.slotP r.1 r.2.dmem b := by
    rw [← pE]; unfold ptrJ NC35Model.slotP; rw [hO]
  have hN : NC35Model.capS r.1 r.2.dmem b ≠ 0 → ∀ i < 16 * (NC35Model.capS r.1 r.2.dmem b).toNat,
      NewIn r.1 r.2 (NC35Model.slotP r.1 r.2.dmem b + BitVec.ofNat 64 i) := fun hc ↦
    newIn_of_block (hsl.blk hc).nw (hsl.blk hc).rg (hsl.blk hc).fresh (hsl.blk hc).map
  refine ⟨⟨?_, ?_, ?_, fun hc ↦ ?_, fun i hi ↦ ?_⟩, cE, pE, ?_⟩
  · rw [hO, wO 16 (by omega), ← hO]; exact hsl.len
  · rw [cE']; exact hsl.cap
  · rw [cE']; exact hsl.c63
  · rw [cE'] at hc ⊢
    rw [pE']
    have B := hsl.blk hc
    have hp := pos_of_ne hc
    have h0 := hN hc 0 (by omega)
    rw [show NC35Model.slotP r.1 r.2.dmem b + BitVec.ofNat 64 0 = NC35Model.slotP r.1 r.2.dmem b by simp] at h0
    refine ⟨B.ne, B.nw, fun i hi ↦ ?_, B.rg, B.fresh, ?_⟩
    · rw [h.new _ (hN hc i hi)]; exact B.map i hi
    · rw [h.reg _ h0]; exact B.lv
  · rw [pE']
    by_cases hc : NC35Model.capS r.1 r.2.dmem b = 0
    · have := hsl.cap
      rw [hc] at this
      have : NC35Model.nT r.1 = 0 := by simpa using this
      omega
    · have := hsl.cap
      rw [← hsl.val i hi]
      exact word_congr fun j hj ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact h.new _ (hN hc _ (by omega))
  · rw [cE, pE]; exact hN

/-- **Every slot**, from the run of its range: the slot over the join, its block's bytes not data memory at the
dispatch entry. -/
theorem slots (hA : At m) (hj : AJoined (fam V) m m') : ∀ b, b < nOf m → ∃ t r, t.1 ≤ b ∧ b < t.2 ∧
    TileRun (fam V) m m' t r ∧ NC35Model.Slot r.1 V m'.dmem b ∧
    (capJ m m'.dmem b ≠ 0 → ∀ i < 16 * (capJ m m'.dmem b).toNat,
      m.dmem.get? (ptrJ m m'.dmem b + BitVec.ofNat 64 i) = none) :=
  hj.each fun t r hs he h _ h1 h2 ↦ ⟨t, r, h1, h2, h, (slot_of hA h hs he h1 h2).slot,
    fun hc i hi ↦ h.fresh _ ((slot_of hA h hs he h1 h2).new hc i hi)⟩

/-- **Two slots' blocks are apart.** -/
theorem slots_apart (hA : At m) (hj : AJoined (fam V) m m') {b1 b2 : Nat} (h12 : b1 < b2) (hb : b2 < nOf m)
    (hc1 : capJ m m'.dmem b1 ≠ 0) (hc2 : capJ m m'.dmem b2 ≠ 0) :
    Apart (ptrJ m m'.dmem b1) (16 * (capJ m m'.dmem b1).toNat) (ptrJ m m'.dmem b2)
      (16 * (capJ m m'.dmem b2).toNat) := by
  obtain ⟨t, r, t', r', h1, h2, he, h, h1', h2', he', h', hor⟩ := hj.pair (i := b1) (j := b2) (by omega) hb
  have S1 := slot_of hA h (by omega) he h1 h2
  have S2 := slot_of hA h' (by omega) he' h1' h2'
  rcases hor with ⟨rfl, rfl⟩ | hd
  · have hi := h.entry
    have hq : NC35Model.Post V r.1 r.2 := h.ret.1
    rw [S1.cap, S1.ptr, S2.cap, S2.ptr] at *
    exact hq.1.ap b1 b2 (by rw [sOf_eq hi (by omega) he]; exact h1) h12 (by rw [eOf_eq hi he]; exact h2') hc1 hc2
  · exact apart_of_newIn hd (by have := pos_of_ne hc1; omega) (by have := pos_of_ne hc2; omega) (S1.new hc1)
      (S2.new hc2)

end

end X86.Pilot.DispatchAllocProject
