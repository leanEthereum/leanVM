module

public import ProverAsm.Bus.X64.Products.Slots.Effect
public import ProverAsm.Witness.Commit

/-!
# A slot job's invariant holds

`slot_inv`: one memory `dS` and, for each slot size, one slot view `yS st k` on which the invariant
of `SlotJobSpec` holds, so the slot jobs' contracts are not vacuous. One worker (`T = 1`), its slot of
`st ≤ 384` bytes holding `k` `F192`s at `0x20000` (`yS 128 4`, an `Option<[F192; 4]>`; `yS 384 12`, an
`Option<[[F192; 4]; 3]>`); the environment's words at `0x10000`; the map closure's environment `env`
at `0x30000`, the one input, a word `42` (`PS`); outputs within `1536` bytes at `0x40000` (`WS`); the
`tls_index` at `0x70000`; the products' constants from `0x80000`, `0x80` bytes apart (`labelsS`). The
memory is the bytes of a list of apart regions (`storeAll`), whose layout is checked once (`layOk`).
-/

@[expose] public section

namespace ProverAsm.Witness.GkrSlot

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement ProverAsm.Statement.Bus ProverAsm.Bus.X64.Products ProverAsm.Witness.Commit XmssAsm.Witness

/-- The constants' labels. -/
def rodNames : List Label := productsRodata.map (·.1)

/-- The `tls_index` at `0x70000`, the products' constants from `0x80000`, `0x80` bytes apart, every
other label at `0x60000`. -/
instance (priority := high) labelsS : Kraken.Labels where
  label? l := some <| if l = tlsIndex then 0x70000
    else if l ∈ rodNames then Int64.ofNat (0x80000 + 0x80 * rodNames.idxOf l) else 0x60000

/-- The slot view: the environment's words at `0x10000` (`data`), `0x10100` (the view `v`),
`0x10200` (the closures `rc`); the closure's environment at `0x30000`; one slot of `st` bytes holding
`k` `F192`s at `0x20000`. -/
def yS (st k : Nat) : SlotView := ⟨0x10000, 0x10100, 0x10200, 0x30000, 0x20000, 1, st, k⟩

/-- The input: the environment's word. -/
def inRegs : List (BitVec 64 × Nat) := [(0x30000, 8)]

/-- The output. -/
def outRegs : List (BitVec 64 × Nat) := [(0x40000, 1536)]

/-- The inputs' bytes. -/
def inS (p : BitVec 64) : Prop := InRegions inRegs p

/-- The outputs' bytes. -/
def WS (p : BitVec 64) : Prop := InRegions outRegs p

/-- The map closure's environment: its word is `42`. -/
def PS (d : DataMem) : Prop := WordAt d 0x30000 8 42

/-- The words, the slot, the input, the output, the `tls_index`. -/
def baseEnts : List Ent := [
  (0x10000, 8, w 0x10100), (0x10008, 8, w 0x10200),
  (0x10100, 8, w 0x20000), (0x10108, 8, w 1), (0x10110, 8, w 1),
  (0x10200, 8, w 0x30000),
  (0x20000, 384, z 384),
  (0x30000, 8, w 42),
  (0x40000, 1536, z 1536),
  (0x70000, 8, w 0), (0x70008, 8, w 0)]

/-- The constants, at their labels. -/
def rodEnts : List Ent := productsRodata.map fun t ↦ ((Kraken.label! t.1).toBitVec, t.2.length, t.2)

/-- All the regions. -/
def ents : List Ent := baseEnts ++ rodEnts

theorem layOk : LayOk (ents.map fun e ↦ (e.1, e.2.1)) := by decide +kernel

theorem ents_len : ∀ e ∈ ents, e.2.2.length = e.2.1 := by decide +kernel

/-- The memory. -/
def dS : DataMem := storeAll {} ents

theorem hold {e : Ent} (h : e ∈ ents) : HoldsAt dS e.1 e.2.2 :=
  holdsAt_storeAll _ {} ents_len layOk e h

theorem holdB {e : Ent} (h : e ∈ baseEnts) : HoldsAt dS e.1 e.2.2 := hold (List.mem_append_left _ h)

theorem wordAtS {a : BitVec 64} {n : Nat} (h : (a, 8, w n) ∈ baseEnts) (hn : n < 2 ^ 64) :
    WordAt dS a 8 n := by
  have := ProverAsm.Witness.TranscriptTier.wordAt8 (holdB h)
  rwa [Nat.toUInt64, UInt64.toNat_ofNat_of_lt' hn] at this

theorem mappedS {e : Ent} (h : e ∈ baseEnts) {q : BitVec 64} (hq : InRange e.1 e.2.1 q) :
    (dS.get? q).isSome := by
  have hl := ents_len e (List.mem_append_left _ h)
  exact mapped_inRange (mapped_of (holdB h) e.2.1 (by omega)) hq

theorem addr_tls : addrOf tlsIndex = (0x70000 : BitVec 64) := by decide

/-- A slot byte of a view of at most `384` bytes is in the slot's region. -/
theorem slots_le {st k : Nat} (hst : st ≤ 384) {p : BitVec 64} (h : (yS st k).Slots p) :
    InRegions [(0x20000, 384)] p :=
  ⟨_, List.mem_singleton_self _, by
    unfold SlotView.Slots InRange at h; unfold InRange; simp only [yS] at h ⊢; omega⟩

/-- No byte of the `n` bytes from `a` is the slot's, by deciding each. -/
theorem notSlots {st k : Nat} (hst : st ≤ 384) {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, ¬ ((a + BitVec.ofNat 64 i - 0x20000).toNat < 384)) :
    ∀ i < n, ¬ (yS st k).Slots (a + BitVec.ofNat 64 i) := fun i hi hs ↦ by
  obtain ⟨_, hr, hin⟩ := slots_le hst hs
  rw [List.mem_singleton] at hr; subst hr
  exact h i hi hin

theorem rod_ok : ∀ t ∈ productsRodata, NoWrap (Kraken.label! t.1).toBitVec t.2.length ∧
    (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0 := by unfold NoWrap; decide +kernel

/-- **The slots' invariant holds** on `dS`, a slot of `st ≤ 384` bytes holding `k` `F192`s. -/
theorem slotView_inv {st k : Nat} (hst : st ≤ 384) (hk : 8 + 24 * k ≤ st) : (yS st k).Inv dS := by
  refine ⟨fun x hx ↦ ?_, fun i hi ↦ mappedS (e := (0x20000, 384, z 384)) (by simp [baseEnts])
      (inRange_off_self (show i < 384 by simp [yS] at hi; omega)),
    by simp [yS]; omega, hk, ⟨fun i hi ↦ ?_, by rw [addr_tls]; unfold NoWrap; decide, ?_⟩,
    by rw [addr_tls]; exact notSlots hst (by decide),
    show (0x10000 : BitVec 64).toNat + 16 ≤ 2 ^ 64 by decide,
    show (0x10100 : BitVec 64).toNat + 24 ≤ 2 ^ 64 by decide⟩
  · simp only [SlotView.words, yS, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨wordAtS (by decide) (by decide), by decide, notSlots hst (by decide)⟩
  · rw [addr_tls]
    rcases Nat.lt_or_ge i 8 with h | h
    · exact mappedS (e := (0x70000, 8, w 0)) (by decide) (inRange_off_self h)
    · have := mappedS (e := (0x70008, 8, w 0)) (by decide) (inRange_off_self (n := 8) (i := i - 8) (by omega))
      rwa [off, show (0x70008 : BitVec 64) = 0x70000 + BitVec.ofNat 64 8 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at this
  · rw [addr_tls]; exact wordAtS (by decide) (by decide)

/-- The constants are in place. -/
theorem rodata_in : RodataIn dS := fun t ht ↦
  ⟨hold (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)), (rod_ok t ht).1, (rod_ok t ht).2⟩

theorem reads_in : Reads inS PS dS := fun d hd ↦
  (wordAtS (by decide) (by decide)).of_agree fun i hi ↦
    hd _ ⟨_, List.mem_singleton_self _, inRange_off_self hi⟩

/-- **The invariant of `SlotJobSpec` holds** on `dS`, a slot of `st ≤ 384` bytes holding `k`
`F192`s, for the input `inS`, the environment `PS` and outputs `W` within `WS`. -/
theorem slot_inv {st k : Nat} (hst : st ≤ 384) (hk : 8 + 24 * k ≤ st) {W : BitVec 64 → Prop}
    (hW : ∀ p, W p → WS p) : (yS st k).Inv dS ∧ RodataIn dS ∧ Reads inS PS dS ∧
    (∀ p, inS p ∨ RodataBytes p → ¬ (yS st k).Slots p ∧ ¬ W p) ∧ (∀ p, W p → ¬ (yS st k).Slots p) ∧
    ∀ p, inS p ∨ W p → (dS.get? p).isSome := by
  have hs := regionsApart_of (inRegs ++ tableRegions productsRodata) [(0x20000, 384)] (by decide +kernel)
  have hw := regionsApart_of (inRegs ++ tableRegions productsRodata) outRegs (by decide +kernel)
  have ho := regionsApart_of outRegs [(0x20000, 384)] (by decide +kernel)
  have hin : ∀ p, inS p ∨ RodataBytes p → InRegions (inRegs ++ tableRegions productsRodata) p :=
    fun p h ↦ h.elim (fun ⟨r, hr, h⟩ ↦ ⟨r, List.mem_append_left _ hr, h⟩)
      fun ⟨r, hr, h⟩ ↦ ⟨r, List.mem_append_right _ hr, h⟩
  refine ⟨slotView_inv hst hk, rodata_in, reads_in, fun p hp ↦ ⟨fun h ↦ hs p (hin p hp) (slots_le hst h),
    fun h ↦ hw p (hin p hp) (hW p h)⟩, fun p hp h ↦ ho p (hW p hp) (slots_le hst h), fun p hp ↦ ?_⟩
  rcases hp with ⟨r, hr, h⟩ | hp
  · simp only [inRegs, List.mem_singleton] at hr; subst hr
    exact mappedS (e := (0x30000, 8, w 42)) (by decide) h
  · obtain ⟨r, hr, h⟩ := hW p hp
    simp only [outRegs, List.mem_singleton] at hr; subst hr
    exact mappedS (e := (0x40000, 1536, z 1536)) (by simp [baseEnts]) h

end ProverAsm.Witness.GkrSlot

end
