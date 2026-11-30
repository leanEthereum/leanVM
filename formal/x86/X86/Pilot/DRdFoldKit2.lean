module

public import X86.Pilot.DRdFold

/-!
# `round`'s second phase: vectors through writes elsewhere

`vec_keep`: a vector whose header and block bytes are kept and whose block stays in the registry. `elV_keep`,
`elV_snoc`: elements through kept bytes, and one more. `lap`: two ranges of a layout by index.
-/

namespace X86.Pilot.DRd.F2

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees

@[expose] public section

theorem elV_keep {d d' : DataMem} {p : BitVec 64} {n : Nat}
    (h : ∀ i < 16 * n, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : elV d' p n = elV d p n := by
  unfold elV
  refine List.map_congr_left fun t ht => ?_
  have := List.mem_range.mp ht
  exact word128_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ (by omega)

theorem elV_snoc (d : DataMem) (p : BitVec 64) (n : Nat) :
    elV d p (n + 1) = elV d p n ++ [word128 d (p + BitVec.ofNat 64 (16 * n))] := by
  simp only [elV, List.range_succ, List.map_append, List.map_cons, List.map_nil]

/-- A header's words through its 24 bytes kept. -/
theorem hdr_keep {d d' : DataMem} {v : BitVec 64}
    (h : ∀ i < 24, d'.get? (v + BitVec.ofNat 64 i) = d.get? (v + BitVec.ofNat 64 i)) :
    word d' v = word d v ∧ ptrAt d' v = ptrAt d v ∧ lenAt d' v = lenAt d v := by
  have hw : ∀ o, o + 8 ≤ 24 → word d' (v + BitVec.ofNat 64 o) = word d (v + BitVec.ofNat 64 o) := fun o ho =>
    word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ (by omega)
  have h0 := hw 0 (by decide)
  rw [BitVec.add_zero] at h0
  exact ⟨h0, hw 8 (by decide), by unfold lenAt; rw [hw 16 (by decide)]⟩

theorem blkR_keep {d d' : DataMem} {v : BitVec 64} {e : Nat}
    (h : ∀ i < 24, d'.get? (v + BitVec.ofNat 64 i) = d.get? (v + BitVec.ofNat 64 i)) : blkR d' v e = blkR d v e := by
  obtain ⟨h0, h1, -⟩ := hdr_keep h
  unfold blkR blkAt capAt
  rw [h0, h1]

section
variable [AllocModel]

/-- **A vector through writes elsewhere**: its header and block bytes kept, its block still in the registry. -/
theorem vec_keep {d d' : DataMem} {v : BitVec 64} (hV : VecAt d v 16)
    (hh : ∀ i < 24, d'.get? (v + BitVec.ofNat 64 i) = d.get? (v + BitVec.ofNat 64 i))
    (hb : ∀ i < capAt d v * 16, d'.get? (ptrAt d v + BitVec.ofNat 64 i) = d.get? (ptrAt d v + BitVec.ofNat 64 i))
    (hlive : capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v)) (hk : Kept d d') :
    VecAt d' v 16 ∧ vecV d' v = vecV d v := by
  obtain ⟨hc, hp, hl⟩ := hdr_keep hh
  have hc' : capAt d' v = capAt d v := by unfold capAt; rw [hc]
  have hle := hV.le
  refine ⟨⟨by rw [hl, hc']; exact hV.le, by rw [hc']; exact hV.capOk, fun h0 => ?_⟩, ?_⟩
  · rw [hc'] at h0 ⊢
    rw [hp]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hV.own h0
    exact ⟨o1, by rw [hlive h0]; exact o2, o3.of_kept hk, o4, o5, o6⟩
  · unfold vecV
    rw [hp, hl]
    exact elV_keep fun i hi => hb i (by omega)

variable {K : Nat} {m : MachineData}

/-- Two ranges of a layout, by index. -/
theorem lap {d : DataMem} {ps : List (BitVec 64 × Nat)} (h : Lay K m d ps) (i j : Nat) (hij : i < j)
    (hj : j < 7 + ps.length) {a b : BitVec 64 × Nat} (ha : (Fx K m ++ (base, size) :: ps)[i]? = some a)
    (hb : (Fx K m ++ (base, size) :: ps)[j]? = some b) : SepR a b := by
  have := Lay.ap h hij hj
  rw [List.getElem?_eq_some_iff] at ha hb
  obtain ⟨_, rfl⟩ := ha
  obtain ⟨_, rfl⟩ := hb
  exact this

end

end

end X86.Pilot.DRd.F2
