module

public import X86.Pilot.WitPH209P

/-!
# `Witness::prove`'s head: `slot_weights`' result as the model's (cut 219)

`swVal`: `OSW.val` at the call is `swE` of the first claim (`first = 1`, `count = segments - 1`). `swVec`: the
output vector at frame 8224 holds `swL`.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.EqTableSerial (El toV TblAt)

@[expose] public section

/-- `getD` of a vector's elements. -/
theorem esAt_getD (d : DataMem) (p : BitVec 64) {n i : Nat} (h : i < n) : (esAt d p n).getD i 0 = eAt d p i := by
  unfold esAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

/-- **`slot_weights`' entries are the model's**, given the call's view of the claim. -/
theorem swVal {d1 d : DataMem} {m1 : MachineData} (hd : m1.dmem = d1) {sh : Shape} {inst seg rl : List V}
    {pv wv : BitVec 64} (hptP : OSW.ptP m1 = ptrAt d pv) (hptL : OSW.ptL m1 = lenAt d pv)
    (hwP : OSW.wP m1 = ptrAt d wv) (hnl : OSW.nLog m1 = sh.nLog) (hf1 : OSW.fOf m1 = 1)
    (hc1 : OSW.cOf m1 = sh.segments - 1)
    (hpE : vecE d pv = inst.drop 4 ++ seg) (hwE : vecE d wv = (firstM inst seg rl).weights)
    (hpb : ∀ i < 16 * lenAt d pv, d1.get? (ptrAt d pv + BitVec.ofNat 64 i) = d.get? (ptrAt d pv + BitVec.ofNat 64 i))
    (hwb : ∀ i < 25600, d1.get? (ptrAt d wv + BitVec.ofNat 64 i) = d.get? (ptrAt d wv + BitVec.ofNat 64 i))
    (hwl : lenAt d wv = 1600) (hpl : sh.nLog - 4 ≤ lenAt d pv) (i : Nat) :
    OSW.val m1 i = swE sh (firstM inst seg rl) 1 (sh.segments - 1) i := by
  have hpt : (firstM inst seg rl).point = inst.drop 4 ++ seg := rfl
  unfold OSW.val swE
  rw [hf1, hc1, hpt, ← hpE]
  rcases Decidable.em (1 ≤ i / 1600 ∧ i / 1600 < 1 + (sh.segments - 1)) with hc | hc
  · simp only [hc, and_self, ↓reduceIte]
    refine congr (congrArg OSW.mulW ?_) ?_
    · unfold OSW.eqV
      have hn : OSW.nE m1 = (vecE d pv).length - (sh.nLog - 4) := by
        unfold OSW.nE; rw [hptL, hnl]; simp [vecE, esAt]
      rw [hn]
      refine EqTab.eqTab_congr _ (fun k hk => ?_) _
      have hk' : sh.nLog - 4 + k < lenAt d pv := by simp [vecE, esAt] at hk; omega
      unfold vecE
      rw [esAt_getD _ _ hk', WitPHead.elOf_eAt]
      unfold OSW.rV OSW.rE
      rw [hptP, hnl, hd, BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * (sh.nLog - 4) + 16 * k =
        16 * (sh.nLog - 4 + k) by omega]
      have w1 : ∀ o, o ≤ 8 → word d1 (ptrAt d pv + BitVec.ofNat 64 (16 * (sh.nLog - 4 + k)) + BitVec.ofNat 64 o) =
          word d (ptrAt d pv + BitVec.ofNat 64 (16 * (sh.nLog - 4 + k)) + BitVec.ofNat 64 o) := fun o ho =>
        word_congr fun t ht => by
          rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
          exact hpb _ (by omega)
      have w0 := w1 0 (by decide)
      rw [BitVec.add_zero] at w0
      rw [w0, w1 8 (by decide)]
    · rw [← hwE]
      unfold vecE
      rw [hwl, esAt_getD _ _ (Nat.mod_lt _ (by decide)), WitPHead.elOf_eAt]
      unfold OSW.wV
      rw [hwP, hd]
      have w1 : ∀ o, o ≤ 8 → word d1 (ptrAt d wv + BitVec.ofNat 64 (16 * (i % 1600)) + BitVec.ofNat 64 o) =
          word d (ptrAt d wv + BitVec.ofNat 64 (16 * (i % 1600)) + BitVec.ofNat 64 o) := fun o ho =>
        word_congr fun t ht => by
          rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
          exact hwb _ (by have := Nat.mod_lt i (show 1600 > 0 by decide); omega)
      have w0 := w1 0 (by decide)
      rw [BitVec.add_zero] at w0
      rw [w0, w1 8 (by decide)]
  · simp only [hc, ↓reduceIte]

/-- **A table's elements** from `TblAt`. -/
theorem tblEs {d : DataMem} {p : BitVec 64} {f : Nat → El} {n : Nat} (ht : TblAt d p f n) :
    esAt d p n = (List.range n).map fun i => toV (f i) := by
  unfold esAt
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.mp hi
  obtain ⟨t0, t8⟩ := ht i hi'
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at t8
  unfold eAt toV
  rw [t8, t0]

end

end X86.Pilot.WitPHead
