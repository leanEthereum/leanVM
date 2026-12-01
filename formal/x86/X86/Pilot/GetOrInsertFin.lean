module

public import X86.Pilot.GetOrInsertInv

/-!
# `cpu::hints::WordMap::get_or_insert`'s last `slot`

From `AtFin`: `slot`'s contract (its precondition from the model's empty slot, `cnt_tbl1`; its probe the model's
`j1`), then `wE` to the return: the key's value, or the entry put in the empty slot.
-/

namespace X86.Pilot.GetOrInsert

open X86.Sym X86.Code.F.Get_or_insert_9a0e55ef X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.GetOrInsertOk X86.Cfg
open X86.Pilot.WordMapSlot (stops probe hashOf)

@[expose] public section

def slotL : Label := "_RNvMNtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu5hintsNtB2_7WordMap4slot"

/-- After the rehash, if any, the table has an empty slot. -/
theorem cnt_tbl1 {t : Tbl} {n len : Nat} (hc : cntT t n ≤ len) :
    cntT (tbl1 t n len) (n1 n len) < n1 n len := by
  unfold tbl1 n1
  by_cases hg : grows n len
  · simp only [hg, ↓reduceIte]
    have h1 := cntT_rehash t (newSize n) n
    have h2 := cntT_le t n
    unfold newSize at *
    omega
  · simp only [hg, ↓reduceIte]
    unfold grows at hg
    omega

/-- `slot`'s stops over a table whose tags are 0 or 1 are the view's. -/
theorem stops_all {d : DataMem} {Q key : BitVec 64} {n : Nat} (hm : Mapped d Q (24 * n)) (ht : TagsOk d Q n) :
    ∀ i < n, stops d Q key i = stopsT (view d Q) key i := fun i hi => stops_view (hm.shift (by omega)) (ht i hi)

section
variable [AllocModel]

/-- A block kept by a change outside the registry and the freed bytes. -/
theorem Blk.keep {m : MachineData} {d d' : DataMem} {Q : BitVec 64} (h : Blk m d Q) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hG : ∀ i < size, ¬X (base + BitVec.ofNat 64 i))
    (hP : grOf m → ∀ i < 24 * nOf m, ¬X (ptrW m + BitVec.ofNat 64 i)) (hk : Kept d d') : Blk m d' Q := by
  have hl : ∀ q, live d' q = live d q := live_eq hf hG
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · obtain ⟨hF, hq, hp, ho⟩ := h1 hg
    refine ⟨⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk, hF.2.2.2⟩, (hl Q).trans hq, fun hn => ?_,
      fun q h1 h2 => (hl q).trans (ho q h1 h2)⟩
    obtain ⟨hp1, hp2⟩ := hp hn
    exact ⟨(hl _).trans hp1, fun i hi => (hf _ (hP hg i hi)).trans (hp2 i hi)⟩
  · obtain ⟨hq, ho⟩ := h2 hg
    exact ⟨hq, fun q => (hl q).trans (ho q)⟩

variable [XHostV]

/-- The return's environment: the frame, the key's slot, the header. -/
abbrev EE (m : MachineData) (Q : BitVec 64) (j : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(G m, 176), (Q + BitVec.ofNat 64 (24 * j), 24), (selfOf m, 32)] (fun _ => 0) 0

omit [XHostV] in
/-- **`slot`'s precondition** at the final call. -/
theorem finPre {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {d : MachineData} (hA : AtFin m Q d) :
    WordMapSlot.Pre d := by
  obtain ⟨n2, npow, n63, -⟩ := nnOf_ok hpre
  have g := hpre.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have hl : WordMapSlot.lenOf d = nnOf m := by
    show (reg d .rsi).toNat = _
    rw [hA.rsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hs : WordMapSlot.slotsOf d = Q := hA.rdi
  have hk : WordMapSlot.keyOf d = keyOf m := hA.rdx
  have qw := hA.qW
  have qnw := hA.nw
  unfold Apart at qw
  unfold NoWrap at qnw
  have hrsp := hA.rsp
  have hr8 : (rspOf d).toNat = (rspOf m).toNat - 160 := by
    rw [hrsp, toNat_add_ofNat _ _ (by omega)]; omega
  have hK : Mapped d.dmem (rspOf d) 8 := fun i hi => by
    have hm0 := (stk hpre (Kept.refl _) (b := rspOf d) (n := 8) (by omega) (by omega)).1 i hi
    refine hA.kept _ (notP hpre (.inl ⟨?_, ?_⟩)) hm0 <;> rw [toNat_add_ofNat _ _ (by omega)] <;> omega
  refine ⟨by rw [hl]; exact n2, by rw [hl]; exact npow, by rw [hl, hs]; exact hA.map, by rw [hl, hs]; exact hA.nw,
    hK, by unfold NoWrap; omega, by rw [hl, hs]; unfold Apart; omega, ?_⟩
  rw [hl, hs, hk]
  obtain ⟨e, he, hz⟩ := exists_empty (cnt_tbl1 hpre.cnt)
  have hz' : view d.dmem Q e = none := by rw [hA.tbl e he]; exact hz
  have hh := WordMapSlot.hash_lt (key := keyOf m) npow (by omega) (by omega)
  obtain ⟨j, hj, hsj⟩ := found_of_empty (key := keyOf m) hh he hz'
  refine ⟨j, hj, ?_⟩
  rw [stops_all hA.map hA.tags _ (Nat.mod_lt _ (by omega))]
  exact hsj

omit [XHostV] in
/-- `slot`'s probe is the model's `j1`. -/
theorem finProbe {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {d : MachineData} (hA : AtFin m Q d) :
    probe d.dmem Q (keyOf m) (nnOf m) (nnOf m) (hashOf (keyOf m) (nnOf m)) =
      j1 (tOf m) (nOf m) (lenOf m) (keyOf m) := by
  obtain ⟨n2, npow, n63, -⟩ := nnOf_ok hpre
  have hh := WordMapSlot.hash_lt (key := keyOf m) npow (by omega) (by omega)
  rw [probe_view (by omega) (stops_all hA.map hA.tags) _ _ hh,
    probeT_congr (by omega) hA.tbl _ _ hh]
  rfl

end

end

end X86.Pilot.GetOrInsert
