module

public import X86.Pilot.NC4BodyTurnsX00
public import X86.Pilot.NC4BodyTurnsX01
public import X86.Pilot.NC4BodyTurnsX02
public import X86.Pilot.NC4BodyTurnsX03
public import X86.Pilot.NC4BodyTurnsX04

/-! # `New_call_4`'s sums: `xOk` for every value, decided -/

namespace X86.Pilot.NC4BodyWalks5

@[expose] public section

theorem xOk_all (t : Nat) (ht : t < 130) : xOk t = true := by
  rcases Nat.lt_or_ge t 26 with h0 | h0
  · exact xOkR00 t (by omega) h0
  rcases Nat.lt_or_ge t 52 with h1 | h1
  · exact xOkR01 t (by omega) h1
  rcases Nat.lt_or_ge t 78 with h2 | h2
  · exact xOkR02 t (by omega) h2
  rcases Nat.lt_or_ge t 104 with h3 | h3
  · exact xOkR03 t (by omega) h3
  exact xOkR04 t (by omega) ht

theorem wX_some {t : Nat} (ht : t < 130) : ∃ lv, wX t = some lv ∧ ∀ lf ∈ lv, xLeaf t lf = true := by
  have h := xOk_all t ht
  unfold xOk at h
  split at h
  next lv hlv => exact ⟨lv, hlv, fun lf hlf => List.all_eq_true.mp h lf hlf⟩
  next => exact absurd h Bool.false_ne_true

end

end X86.Pilot.NC4BodyWalks5
