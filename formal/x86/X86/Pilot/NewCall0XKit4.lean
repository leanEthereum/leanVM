module

public import X86.Pilot.NewCall0XKit2
public import X86.Pilot.NewCall0XPacked
public import X86.Pilot.ADEqT

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's memory since the entry, the streams' names

A byte that was data memory at the entry, outside the outputs, the registry and the stack window, is as at the entry
(`m_st`): the tuple's 16-byte values (`tup128`) and the loaded image's bytes, the streams' names among them
(`name_st`). `FK`: the frame's bytes from offset 16 outside the hints' header kept; `XL` through it (`xl_fk`).
`hat_push`: the hints `HAt` through `push_packed`'s stream-level postcondition.
-/

namespace X86.Pilot.NewCall0XKit4

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit

@[expose] public section

/-- The bytes `bs` at `a` are `bytesAt`'s. -/
theorem bytesAt_of {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    bytesAt d a bs.length = bs := by
  unfold bytesAt
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, h j h2, Option.getD_some]

/-- The names' bytes in the image. -/
theorem name20 [XHostV] {m : MachineData} (h : X86.Code.ImageLoaded m) :
    BytesAt m.dmem (Labels.label (anonL 20)).toBitVec (nm "lx_path") := Loaded.bytesAt h (by decide +kernel)
theorem name17 [XHostV] {m : MachineData} (h : X86.Code.ImageLoaded m) :
    BytesAt m.dmem (Labels.label (anonL 17)).toBitVec (nm "randomizer") := Loaded.bytesAt h (by decide +kernel)
theorem name19 [XHostV] {m : MachineData} (h : X86.Code.ImageLoaded m) :
    BytesAt m.dmem (Labels.label (anonL 19)).toBitVec (nm "chain_starts") := Loaded.bytesAt h (by decide +kernel)
theorem name18 [XHostV] {m : MachineData} (h : X86.Code.ImageLoaded m) :
    BytesAt m.dmem (Labels.label (anonL 18)).toBitVec (nm "lx_digits") := Loaded.bytesAt h (by decide +kernel)

theorem size20 : ((X86.Code.image.find (anonL 20)).map fun p => usizes p.1) = some 7 := by decide +kernel
theorem size17 : ((X86.Code.image.find (anonL 17)).map fun p => usizes p.1) = some 10 := by decide +kernel
theorem size19 : ((X86.Code.image.find (anonL 19)).map fun p => usizes p.1) = some 12 := by decide +kernel
theorem size18 : ((X86.Code.image.find (anonL 18)).map fun p => usizes p.1) = some 9 := by decide +kernel

/-- A frame offset's address. -/
theorem sp_add (m : MachineData) (o j : Nat) :
    SP m + BitVec.ofNat 64 o + BitVec.ofNat 64 j = R m + BitVec.ofNat 64 (16 + o + j) := by
  rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The frame's bytes from offset 16 outside the hints' header kept.** -/
def FK (m : MachineData) (d d' : DataMem) : Prop :=
  ∀ o, 16 ≤ o → o < 3392 → (o < 192 ∨ 216 ≤ o) →
    d'.get? (R m + BitVec.ofNat 64 o) = d.get? (R m + BitVec.ofNat 64 o)

theorem FK.trans {m : MachineData} {d d' d'' : DataMem} (h : FK m d d') (h' : FK m d' d'') : FK m d d'' :=
  fun o a b c => (h' o a b c).trans (h o a b c)

theorem FK.word {m : MachineData} {d d' : DataMem} (h : FK m d d') {o : Nat} (ho : 200 ≤ o) (ho' : o + 8 ≤ 3376) :
    word d' (SP m + BitVec.ofNat 64 o) = word d (SP m + BitVec.ofNat 64 o) :=
  word_congr fun j hj => by rw [sp_add]; exact h _ (by omega) (by omega) (by omega)

theorem FK.cw {m : MachineData} {d d' : DataMem} (h : FK m d d') {o s n : Nat} (ho : 200 ≤ o) (ho' : o + n ≤ 3376)
    {x : BitVec 128} (hc : CwSeg d (SP m + BitVec.ofNat 64 o) x s n) : CwSeg d' (SP m + BitVec.ofNat 64 o) x s n :=
  fun j hj => by rw [← hc j hj, sp_add]; exact h _ (by omega) (by omega) (by omega)

/-- `XL` through `FK`. -/
theorem xl_fk {m : MachineData} {i : Nat} {d d' : DataMem} {l : Nat} (h : XL m i d l) (hk : FK m d d') :
    XL m i d' l := by
  obtain ⟨lt, ok0, ok1, ⟨p0, p1, c0⟩, c1, cw, fl⟩ := h
  refine ⟨lt, ok0, ok1, ⟨(hk.word (by decide) (by decide)).trans p0, (hk.word (by decide) (by decide)).trans p1,
    hk.cw (by decide) (by decide) c0⟩, hk.cw (by decide) (by decide) c1, hk.cw (by decide) (by decide) cw, ?_⟩
  rw [← fl, sp_r]
  exact hk _ (by decide) (by decide) (by decide)

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- What `XB` keeps of the head's memory. -/
def Fr (m : MachineData) (d0 d : DataMem) : Prop :=
  SameOutside d0 d fun q => InRange (Z m) (stack + KS + 8) q ∨ InRange base size q ∨ d0.get? q = none

omit [XHostV] in
/-- **A byte as at the entry**: data memory then, outside the outputs, the registry and the stack window. -/
theorem m_st {d : DataMem} (hfr : Fr m d0 d) (h0 : SameOutside m.dmem d0 (XT m i)) {q : BitVec 64}
    (hq : (m.dmem.get? q).isSome) (ho : ¬InRange (outE m (sOf m)) (48 * (i - sOf m)) q)
    (hg : ¬InRange base size q) (hz : ¬InRange (Z m) (stack + KS + 8) q) :
    d.get? q = m.dmem.get? q := by
  have e0 : d0.get? q = m.dmem.get? q := h0 q fun h => by
    rcases h with h | h | h | h
    · exact ho h
    · exact hg h
    · exact hz h
    · rw [h] at hq; exact absurd hq (by decide)
  rw [← e0]
  refine hfr q fun h => ?_
  rcases h with h | h | h
  · exact hz h
  · exact hg h
  · rw [e0] at h; rw [h] at hq; exact absurd hq (by decide)

omit [AllocModel] [XHostV] in
/-- Fewer outputs. -/
theorem out_le {q : BitVec 64} (hi : i < eOf m) (h : InRange (outE m (sOf m)) (48 * (i - sOf m)) q) :
    InRange (outE m (sOf m)) (48 * (eOf m - sOf m)) q := by
  unfold InRange at h ⊢
  have : 48 * (i - sOf m) ≤ 48 * (eOf m - sOf m) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- **The tuple's bytes as at the entry.** -/
theorem tup_st (hpre : Pre m) (hx : PX m) (hi : nC m ≤ i ∧ i < nC m + nX m) {d : DataMem} (hfr : Fr m d0 d)
    (h0 : NewCall0XComp.M0 m i d0) {o : Nat} (ho : o < 2468) :
    d.get? (xT m i + BitVec.ofNat 64 o) = m.dmem.get? (xT m i + BitVec.ofNat 64 o) := by
  obtain ⟨tM, tN, tZ, tG, tO⟩ := hx.tM i hi.1 hi.2
  exact m_st hfr h0.2 (tM o ho) (fun h => not_inRange_of_apart tO tN hpre.oNw ho (out_le h0.1 h))
    (fun h => not_inRange_of_apart tG tN base_nw ho h) (fun h => not_inRange_of_apart tZ tN hpre.kNw ho h)

/-- **The tuple's 16-byte values as at the entry.** -/
theorem tup128 (hpre : Pre m) (hx : PX m) (hi : nC m ≤ i ∧ i < nC m + nX m) {d : DataMem} (hfr : Fr m d0 d)
    (h0 : NewCall0XComp.M0 m i d0) {o : Nat} (ho : o + 16 ≤ 2468) :
    word128 d (xT m i + BitVec.ofNat 64 o) = word128 m.dmem (xT m i + BitVec.ofNat 64 o) := by
  unfold word128
  rw [word_congr (d := m.dmem) fun j hj => by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact tup_st hpre hx hi hfr h0 (by omega),
    word_congr (d := m.dmem) (a := xT m i + BitVec.ofNat 64 o) fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact tup_st hpre hx hi hfr h0 (by omega)]

/-- **An item of the image as at the entry.** -/
theorem name_st (hx : PX m) {d : DataMem} (hfr : Fr m d0 d) (h0 : NewCall0XComp.M0 m i d0)
    {l : Label} {n : Nat} (hz : ((X86.Code.image.find l).map fun p => usizes p.1) = some n) {bs : List UInt8}
    (hn : n < 2 ^ 64) (hb : BytesAt m.dmem (Labels.label l).toBitVec bs) (hl : bs.length = n) :
    BytesAt d (Labels.label l).toBitVec bs := fun j hj => by
  have hI := ADEqT.imgByte_of hz (by omega) (i := j) (by omega)
  have hA := hx.imgA _ hI
  rw [← hb j hj]
  refine m_st hfr h0.2 (by rw [hb j hj]; rfl) (fun h => hA ⟨_, List.mem_cons_self, out_le h0.1 h⟩)
    (fun h => hA ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩)
    (fun h => hA ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩)

end

end X86.Pilot.NewCall0XKit4
