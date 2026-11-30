module

public import X86.Pilot.SweepHPProgram
public import X86.Pilot.ImageFacts

/-!
# `eq_table_serial` as `aggregate_deferred_claims` assumes it (`ADCallees.EqT`), in the program

`EqT.Pre` gives `EqTableSerial.TSExtra` (the reduction table `.LCPI289_0` from the loaded image, apart from what the
function writes by `ImgApart`; `field::mul`'s table `G_SPILL`), and `EqTS.Post` is `EqT.Post` once `G_SPILL` is at
`FieldMul.tableAddr` (`eqT48`).
-/

namespace X86.Pilot.ADEqT

open X86 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees

@[expose] public section

theorem inRange_self {a : BitVec 64} {i n : Nat} (h : i < n) (hn : n < 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

/-- An item of the image of a known size. -/
theorem find_size {l : Label} {n : Nat} (h : ((X86.Code.image.find l).map fun p => usizes p.1) = some n) :
    ∃ ds a, X86.Code.image.find l = some (ds, a) ∧ usizes ds = n := by
  cases hf : X86.Code.image.find l with
  | none => rw [hf] at h; cases h
  | some p =>
    rw [hf] at h
    obtain ⟨ds, a⟩ := p
    exact ⟨ds, a, rfl, Option.some.inj h⟩

section
variable [XHost] [AllocModel]

omit [AllocModel] in
/-- A byte of an item of the image. -/
theorem imgByte_of {l : Label} {n : Nat} (h : ((X86.Code.image.find l).map fun p => usizes p.1) = some n)
    (hn : n < 2 ^ 64) {i : Nat} (hi : i < n) : ImgByte ((Labels.label l).toBitVec + BitVec.ofNat 64 i) := by
  obtain ⟨ds, a, hf, hs⟩ := find_size h
  exact ⟨l, ds, a, hf, by rw [hs]; exact inRange_self hi hn⟩

omit [AllocModel] in
/-- A range the image is apart from, apart from an item of it. -/
theorem apart_img {l : Label} {n : Nat} (h : ((X86.Code.image.find l).map fun p => usizes p.1) = some n)
    (hn : 0 < n) (hn' : n < 2 ^ 64) {R : List (BitVec 64 × Nat)} (hR : ImgApart R) {r : BitVec 64 × Nat}
    (hr : r ∈ R) (hnw : NoWrap r.1 r.2) (h0 : 0 < r.2) : Apart (Labels.label l).toBitVec n r.1 r.2 :=
  Or.symm (apart_of_out hnw h0 hn fun _ hi hin => hR _ (imgByte_of h hn' hi) ⟨r, hr, hin⟩)

omit [XHost] [AllocModel] in
theorem lcpi289 : ((X86.Code.image.find ".LCPI289_0").map fun p => usizes p.1) = some 16 := by decide +kernel

/-- **`EqT.Pre` gives `EqTableSerial`'s extra facts.** -/
theorem tsExtra {m : MachineData} (hp : EqT.Pre 48 m) : EqTableSerial.TSExtra m := by
  have hb : BytesAt m.dmem EqTableSerial.T ImageFacts.gSpill := Loaded.bytesAt hp.img (by decide +kernel)
  obtain ⟨t0, t1⟩ := ImageFacts.gSpill_words hb
  have hw := hp.ts.stk.wNw
  have ho := hp.ts.oNw
  refine ⟨hp.rG, Mapped.of_bytesAt hb, hp.tNw, hp.tAl, t0, t1, ?_, ?_, ?_, ?_⟩
  · exact apart_img lcpi289 (by decide) (by decide) hp.imgSep (r := (W 48 m, stack + 48 + 8)) (by simp) hw
      (by omega)
  · exact hp.tG
  · exact apart_img lcpi289 (by decide) (by decide) hp.imgSep (r := (EqTS.outOf m, 24)) (by simp) ho
      (by show 0 < 24; decide)
  · obtain ⟨-, hg⟩ := ImageFacts.fieldMul_table hp.img
    exact hg

omit [AllocModel] in
/-- `G_SPILL` at `FieldMul.tableAddr`, from the image. -/
theorem gOf_eq {m : MachineData} (h : X86.Code.ImageLoaded m) : gOf m.dmem = gS :=
  (ImageFacts.fieldMul_table h).2

end

/-- **`eq_table_serial(r)` as `aggregate_deferred_claims` assumes it**, at its address in the program. -/
theorem _root_.X86.Pilot.eqT48 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Multilinear_eq_table_serial.offset) (EqT.Pre 48) (EqT.Post 48) :=
  Spec.post (Spec.pre (X86.Pilot.eqTableSerialTS h hlibc) fun _ hp => ⟨hp.ts, tsExtra hp⟩) fun m _ hp hq => by
    obtain ⟨a, b, c, d, e, f, g⟩ := hq
    exact ⟨a, b, by rw [c, gOf_eq hp.img], d, e, f, g⟩

end

end X86.Pilot.ADEqT
