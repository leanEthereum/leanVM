module

public import X86.Pilot.NewCall0SKit5
public import X86.Pilot.NewCall0XKit6

/-!
# `__aggregate_with`'s witness task (`New_call`): the hints' blocks through a frame walk, the digits' vector's block

`blks_walk`: a walk writing the frame off the hints' header keeps the hints' blocks. `apart_of_notIn`: two nonempty
ranges with no common byte are apart.
-/

namespace X86.Pilot.NewCall0SKit15

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XKit6 X86.Pilot.NewCall0SModel
  X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SKit

@[expose] public section

/-- Two ranges with no common byte, both nonempty, are apart. -/
theorem apart_of_notIn {a b : BitVec 64} {n k : Nat} (hn : 0 < n) (hk : 0 < k) (ha : NoWrap a n)
    (h : ∀ i < n, ¬InRange b k (a + BitVec.ofNat 64 i)) : Apart a n b k := by
  unfold NoWrap at ha
  unfold Apart
  refine Classical.byContradiction fun hc => ?_
  simp only [not_or, Nat.not_le] at hc
  rcases Nat.lt_or_ge a.toNat b.toNat with hab | hab
  · refine h (b.toNat - a.toNat) (by omega) ?_
    unfold InRange
    rw [show a + BitVec.ofNat 64 (b.toNat - a.toNat) = b by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega]
    simp only [BitVec.sub_self, BitVec.toNat_zero]
    exact hk
  · refine h 0 hn ?_
    unfold InRange
    rw [BitVec.add_zero, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hab)]
    omega

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **The hints' blocks through a walk** writing the frame off the header. -/
theorem blks_walk (hpre : Pre m) {st : MachineState} (hB : SB m i d0 st) {hs : List Strm}
    (hH : HAt d0 st.data.dmem (SP m + BitVec.ofNat 64 96) hs) {d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside st.data.dmem d' (WY m lim))
    (hl : lim.all (fun q => decide (q.2.2 ≤ 3392) && (decide (q.2.2 ≤ 112) || decide (136 ≤ q.2.1))) = true)
    (hlv : live d' = live st.data.dmem) :
    hBlksOf d' (SP m + BitVec.ofNat 64 96) hs = hBlksOf st.data.dmem (SP m + BitVec.ofNat 64 96) hs := by
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  have hl' : ∀ q ∈ lim, q.2.2 ≤ 3392 ∧ (q.2.2 ≤ 112 ∨ 136 ≤ q.2.1) := fun q hq => by
    have := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at this
    exact this
  refine blks_move hH hf (fun k hk ⟨p, hp, h1, h2⟩ => ?_) (fun q ⟨p, hp, h1, h2⟩ => ?_) fun q _ => by rw [hlv]
  · have := hl' p hp
    rw [sp_add, r_off hpre (by omega)] at h1 h2
    omega
  · have := hl' p hp
    exact STKAt.mapped_in (z_d0 hpre hB) (r_in_Z hpre (by omega) (by omega))

end

end X86.Pilot.NewCall0SKit15
