module

public import X86.Pilot.NC4BodyTurnsT00
public import X86.Pilot.NC4BodyTurnsT01
public import X86.Pilot.NC4BodyTurnsT02
public import X86.Pilot.NC4BodyTurnsT03
public import X86.Pilot.NC4BodyTurnsT04
public import X86.Pilot.NC4BodyTurnsT05
public import X86.Pilot.NC4BodyTurnsT06
public import X86.Pilot.NC4BodyTurnsT07
public import X86.Pilot.NC4BodyTurnsT08
public import X86.Pilot.NC4BodyTurnsT09

/-! # `New_call_4`'s sums: `tOk` for every value, decided -/

namespace X86.Pilot.NC4BodyWalks5

@[expose] public section

theorem tOk_all (t : Nat) (ht : t < 130) : tOk t = true := by
  rcases Nat.lt_or_ge t 13 with h0 | h0
  · exact tOkR00 t (by omega) h0
  rcases Nat.lt_or_ge t 26 with h1 | h1
  · exact tOkR01 t (by omega) h1
  rcases Nat.lt_or_ge t 39 with h2 | h2
  · exact tOkR02 t (by omega) h2
  rcases Nat.lt_or_ge t 52 with h3 | h3
  · exact tOkR03 t (by omega) h3
  rcases Nat.lt_or_ge t 65 with h4 | h4
  · exact tOkR04 t (by omega) h4
  rcases Nat.lt_or_ge t 78 with h5 | h5
  · exact tOkR05 t (by omega) h5
  rcases Nat.lt_or_ge t 91 with h6 | h6
  · exact tOkR06 t (by omega) h6
  rcases Nat.lt_or_ge t 104 with h7 | h7
  · exact tOkR07 t (by omega) h7
  rcases Nat.lt_or_ge t 117 with h8 | h8
  · exact tOkR08 t (by omega) h8
  exact tOkR09 t (by omega) ht

theorem wT_some {t : Nat} (ht : t < 130) : ∃ lv, wT t = some lv ∧ ∀ lf ∈ lv, tLeaf t lf = true := by
  have h := tOk_all t ht
  unfold tOk at h
  split at h
  next lv hlv => exact ⟨lv, hlv, fun lf hlf => List.all_eq_true.mp h lf hlf⟩
  next => exact absurd h Bool.false_ne_true

end

end X86.Pilot.NC4BodyWalks5
