module

public import X86.Pilot.FvPNodeMem
public import X86.Pilot.ImageFacts

/-!
# `leanvm_fv_prove`: the image at the node's call

The image's items the node reads keep their bytes at every cut (`keep_item`: the item found in the image, its end an
address, apart from the writable ranges by `Pre.imgW`, `imgR`, `imgO`): the streams' names (`names_at`) and `g_pow`'s
tables, so the node's `count` is still `g_pow` (`fok_at`).
-/

namespace X86.Pilot.FvPNode

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.ADCallees X86.Pilot.NodeAggModel
open X86.Pilot.FvPModel X86.Pilot.FvPDefs

@[expose] public section

/-- The item at `l`: found, its size `n`, its end an address. -/
noncomputable def itemOk (l : Label) (n : Nat) : Bool :=
  match image.find l with
  | some (ds, a) => decide (a + usizes ds < 2 ^ 64) && usizes ds == n
  | none => false

/-- The item at `l` found, `n` bytes from its address an address (its size not computed). -/
noncomputable def itemA (l : Label) (n : Nat) : Bool :=
  match image.find l with
  | some (_, a) => decide (a + n < 2 ^ 64)
  | none => false

theorem item_of {l : Label} {n : Nat} (h : itemOk l n = true) :
    ∃ ds a, image.find l = some (ds, a) ∧ a + usizes ds < 2 ^ 64 ∧ usizes ds = n := by
  unfold itemOk at h
  split at h
  · rename_i ds a hf
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨ds, a, hf, h.1, h.2⟩
  · cases h

theorem itemA_of {l : Label} {n : Nat} {ds : List Directive} (h : itemA l n = true)
    (hd : (image.find l).map (·.1) = some ds) (hn : usizes ds = n) :
    ∃ a, image.find l = some (ds, a) ∧ a + usizes ds < 2 ^ 64 := by
  unfold itemA at h
  split at h
  · rename_i ds' a hf
    rw [hf] at hd
    simp only [Option.map_some, Option.some.injEq] at hd
    subst hd hn
    exact ⟨a, hf, by simpa using h⟩
  · cases h

/-- The names' items. -/
def nmL (k : String) : Label := ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced." ++ k

theorem names_items : ∀ p ∈ NodeAggDefs.nameLabels, itemOk (nmL p.2) (nm p.1).length = true ∧
    (image.find (nmL p.2)).bind (constBytes ·.1) = some (nm p.1) := by decide +kernel

theorem tables_a : itemA GPow.loL 524288 = true ∧ itemA GPow.hiL 524288 = true := by decide +kernel

theorem lo_item : ∃ ds a, image.find GPow.loL = some (ds, a) ∧ a + usizes ds < 2 ^ 64 ∧ usizes ds = 524288 := by
  obtain ⟨a, hf, hl⟩ := itemA_of tables_a.1 (ds := [.label GPow.loL, .byteArray X86.Tables.gLow]) rfl
    (by rw [usizes_computed, X86.Tables.gLow_size])
  exact ⟨_, a, hf, hl, by rw [usizes_computed, X86.Tables.gLow_size]⟩

theorem hi_item : ∃ ds a, image.find GPow.hiL = some (ds, a) ∧ a + usizes ds < 2 ^ 64 ∧ usizes ds = 524288 := by
  obtain ⟨a, hf, hl⟩ := itemA_of tables_a.2 (ds := [.label GPow.hiL, .byteArray X86.Tables.gHigh]) rfl
    (by rw [usizes_computed, X86.Tables.gHigh_size])
  exact ⟨_, a, hf, hl, by rw [usizes_computed, X86.Tables.gHigh_size]⟩

section
variable [XHost] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

/-- **A byte of an item** kept by a change within the writable ranges and bytes not data memory at the entry. -/
theorem keep_item (hpre : Pre K Kn M m) {d : DataMem}
    (hfr : SameOutside m.dmem d (fun q => InAny (wrL K m) q ∨ m.dmem.get? q = none)) {l : Label} {n : Nat}
    (hl : ∃ ds a, image.find l = some (ds, a) ∧ a + usizes ds < 2 ^ 64 ∧ usizes ds = n) {i : Nat} (hi : i < n)
    (hd : (m.dmem.get? ((Labels.label l).toBitVec + BitVec.ofNat 64 i)).isSome) :
    d.get? ((Labels.label l).toBitVec + BitVec.ofNat 64 i) = m.dmem.get? ((Labels.label l).toBitVec + BitVec.ofNat 64 i)
    := by
  obtain ⟨ds, a, hf, hlt, rfl⟩ := hl
  have hlab : (Labels.label l).toBitVec.toNat = a := by
    rw [hpre.atBinary.find hf, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]; omega
  have hq : ((Labels.label l).toBitVec + BitVec.ofNat 64 i).toNat = a + i := by
    rw [toNat_add_ofNat _ _ (by omega), hlab]
  have ho := hpre.imgO.find hf
  have hw := hpre.imgW.find hf
  have hr := hpre.imgR.find hf
  have hon := hpre.oNw
  have hwn := hpre.stk.wNw
  have hb := base_nw
  rw [Apart, hlab] at ho hw hr
  rw [NoWrap] at hon hwn hb
  have hwk : (MallocKit.W K m, stack + K).1 = MallocKit.W K m := rfl
  refine hfr _ fun h => ?_
  rcases h with ⟨r, hr', hin⟩ | h
  · simp only [wrL, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl
    · rw [inRange_iff hon, hq] at hin; omega
    · rw [hwk, inRange_iff (by omega), hq] at hin; omega
    · rw [inRange_iff hb, hq] at hin; omega
  · rw [h] at hd; cases hd

omit [AllocModel] in
/-- The names' bytes at the entry. -/
theorem names_img (h : ImageLoaded m) : ∀ p ∈ NodeAggDefs.nameLabels, BytesAt m.dmem (NodeAggDefs.labA p.2) (nm p.1) :=
  fun p hp => Loaded.bytesAt h (names_items p hp).2

/-- **The names** at a cut. -/
theorem names_at (hpre : Pre K Kn M m) {d : DataMem}
    (hfr : SameOutside m.dmem d (fun q => InAny (wrL K m) q ∨ m.dmem.get? q = none)) : NodeAggDefs.NamesAt d := by
  intro p hp
  have hb := names_img hpre.image p hp
  unfold bytesAt
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < (nm p.1).length := by simpa using h1
  simp only [List.getElem_map, List.getElem_range]
  have hs := hb i hi
  rw [show NodeAggDefs.labA p.2 = (Labels.label (nmL p.2)).toBitVec from rfl] at hs ⊢
  rw [keep_item hpre hfr (item_of (names_items p hp).1) hi (by rw [hs]; rfl), hs]
  rfl

omit [XHost] [AllocModel] in
theorem len_toList (t : ByteArray) : t.data.toList.length = t.size := by rw [Array.length_toList]; rfl

omit [AllocModel] in
/-- `g_pow` reads the same tables. -/
theorem gpow_congr {m1 m2 : MachineData} (hr : m2.regs.get64 .rdi = m1.regs.get64 .rdi)
    (hl : ∀ i < 524288, m2.dmem.get? (GPow.loT + BitVec.ofNat 64 i) = m1.dmem.get? (GPow.loT + BitVec.ofNat 64 i))
    (hh : ∀ i < 524288, m2.dmem.get? (GPow.hiT + BitVec.ofNat 64 i) = m1.dmem.get? (GPow.hiT + BitVec.ofNat 64 i)) :
    GPow.gpowM m2 = GPow.gpowM m1 := by
  have he : GPow.eOf m2 = GPow.eOf m1 := by unfold GPow.eOf; rw [hr]
  have hlo : ∀ j < 65536, GPow.gLo m2 j = GPow.gLo m1 j := fun j hj =>
    word_congr fun t ht => by rw [← add_ofNat_add]; exact hl _ (by omega)
  have hhi : ∀ j < 65536, GPow.gHi m2 j = GPow.gHi m1 j := fun j hj =>
    word_congr fun t ht => by rw [← add_ofNat_add]; exact hh _ (by omega)
  have h32 : GPow.eOf m1 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  unfold GPow.gpowM GPow.aOf GPow.bOf
  rw [he]
  split
  · exact hlo _ (by omega)
  · rw [hlo _ (Nat.mod_lt _ (by decide)), hhi _ (by omega)]

/-- **`count` is still `g_pow`** at a machine whose memory is a cut's. -/
theorem fok_at (hpre : Pre K Kn M m) {d : MachineData}
    (hfr : SameOutside m.dmem d.dmem (fun q => InAny (wrL K m) q ∨ m.dmem.get? q = none)) :
    NodeAggDefs.FnsOk d M.F := by
  obtain ⟨hlo, hhi⟩ := ImageFacts.gPow_tables hpre.image
  refine ⟨fun n hn => (hpre.fok.count n hn).trans ?_⟩
  unfold NodeAggDefs.gpowAt
  congr 1
  refine gpow_congr (by rfl) (fun i hi => ?_) (fun i hi => ?_)
  · have hs : m.dmem.get? ((Labels.label GPow.loL).toBitVec + BitVec.ofNat 64 i) = _ :=
      hlo i (by rw [show X86.Tables.gLow.data.toList.length = 524288 from
        (len_toList _).trans X86.Tables.gLow_size]; exact hi)
    have hd : (m.dmem.get? ((Labels.label GPow.loL).toBitVec + BitVec.ofNat 64 i)).isSome := by
      rw [hs]; exact Option.isSome_some
    have hk := keep_item hpre hfr lo_item hi hd
    exact hk.symm
  · have hs : m.dmem.get? ((Labels.label GPow.hiL).toBitVec + BitVec.ofNat 64 i) = _ :=
      hhi i (by rw [show X86.Tables.gHigh.data.toList.length = 524288 from
        (len_toList _).trans X86.Tables.gHigh_size]; exact hi)
    have hd : (m.dmem.get? ((Labels.label GPow.hiL).toBitVec + BitVec.ofNat 64 i)).isSome := by
      rw [hs]; exact Option.isSome_some
    have hk := keep_item hpre hfr hi_item hi hd
    exact hk.symm

end

end

end X86.Pilot.FvPNode
