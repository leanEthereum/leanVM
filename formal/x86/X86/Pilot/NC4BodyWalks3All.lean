module

public import X86.Pilot.NC4BodyWalks3R0A
public import X86.Pilot.NC4BodyWalks3R0B
public import X86.Pilot.NC4BodyWalks3R1A
public import X86.Pilot.NC4BodyWalks3R1B
public import X86.Pilot.NC4BodyWalks3R2A
public import X86.Pilot.NC4BodyWalks3R2B
public import X86.Pilot.NC4BodyWalks3R3A
public import X86.Pilot.NC4BodyWalks3R3B
public import X86.Pilot.NC4BodyWalks3R4A
public import X86.Pilot.NC4BodyWalks3R4B

/-! # The weights' runs of every step (`New_call_4`): each walk's leaves -/

namespace X86.Pilot.NC4BodyWalks3

open X86.Sym X86.Pilot.NC4BodyModel2

@[expose] public section

theorem wW_some {r z : Nat} (hr : r < 5) (hz : z < 8) :
    ∃ lv, wW r z = some lv ∧ ∀ lf ∈ lv, lf.stop = .call "memcpy" 251 ∧
      (wLeaf r z lf = true ∨ ∃ p ∈ lf.conds, p.2 = true ∧ isFlagZ p.1 = true) := by
  have h : wOk r z = true := by
    rcases Nat.lt_or_ge z 4 with hz4 | hz4
    · rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      · exact wOk0A z hz4
      · exact wOk1A z hz4
      · exact wOk2A z hz4
      · exact wOk3A z hz4
      · exact wOk4A z hz4
    · obtain ⟨z, rfl⟩ : ∃ z', z = z' + 4 := ⟨z - 4, by omega⟩
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      · exact wOk0B z (by omega)
      · exact wOk1B z (by omega)
      · exact wOk2B z (by omega)
      · exact wOk3B z (by omega)
      · exact wOk4B z (by omega)
  unfold wOk at h
  split at h
  next lv hlv =>
    refine ⟨lv, hlv, fun lf hlf => ?_⟩
    obtain ⟨h0, h2⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h lf hlf)
    refine ⟨beq_iff_eq.mp h0, ?_⟩
    rcases Bool.or_eq_true_iff.mp h2 with h1 | h1
    · exact .inl h1
    · obtain ⟨p, hp, hp'⟩ := List.any_eq_true.mp h1
      exact .inr ⟨p, hp, (Bool.and_eq_true_iff.mp hp').1, (Bool.and_eq_true_iff.mp hp').2⟩
  next => exact absurd h Bool.false_ne_true

end

end X86.Pilot.NC4BodyWalks3
