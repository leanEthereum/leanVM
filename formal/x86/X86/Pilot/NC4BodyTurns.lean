module

public import X86.Pilot.NC4BodyTurns00
public import X86.Pilot.NC4BodyTurns01
public import X86.Pilot.NC4BodyTurns02
public import X86.Pilot.NC4BodyTurns03
public import X86.Pilot.NC4BodyTurns04
public import X86.Pilot.NC4BodyTurns05
public import X86.Pilot.NC4BodyTurns06
public import X86.Pilot.NC4BodyTurns07
public import X86.Pilot.NC4BodyTurns08
public import X86.Pilot.NC4BodyTurns09
public import X86.Pilot.NC4BodyTurns10
public import X86.Pilot.NC4BodyTurns11
public import X86.Pilot.NC4BodyTurns12
public import X86.Pilot.NC4BodyTurns13
public import X86.Pilot.NC4BodyTurns14
public import X86.Pilot.NC4BodyTurns15
public import X86.Pilot.NC4BodyTurns16
public import X86.Pilot.NC4BodyTurns17
public import X86.Pilot.NC4BodyTurns18
public import X86.Pilot.NC4BodyTurns19
public import X86.Pilot.NC4BodyTurns20
public import X86.Pilot.NC4BodyTurns21
public import X86.Pilot.NC4BodyTurns22
public import X86.Pilot.NC4BodyTurns23
public import X86.Pilot.NC4BodyTurns24
public import X86.Pilot.NC4BodyTurns25
public import X86.Pilot.NC4BodyTurns26
public import X86.Pilot.NC4BodyTurns27
public import X86.Pilot.NC4BodyTurns28
public import X86.Pilot.NC4BodyTurns29
public import X86.Pilot.NC4BodyTurns30
public import X86.Pilot.NC4BodyTurns31
public import X86.Pilot.NC4BodyTurns32
public import X86.Pilot.NC4BodyTurns33
public import X86.Pilot.NC4BodyTurns34
public import X86.Pilot.NC4BodyTurns35
public import X86.Pilot.NC4BodyTurns36
public import X86.Pilot.NC4BodyTurns37
public import X86.Pilot.NC4BodyTurns38
public import X86.Pilot.NC4BodyTurns39
public import X86.Pilot.NC4BodyTurns40
public import X86.Pilot.NC4BodyTurns41
public import X86.Pilot.NC4BodyTurns42
public import X86.Pilot.NC4BodyTurns43

/-! # The mixed points' loop (`New_call_4`): every turn's walk, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk_all (t : Nat) (ht : t < 130) : mOk t = true := by
  rcases Nat.lt_or_ge t 3 with h0 | h0
  · exact mOkR00 t (by omega) h0
  rcases Nat.lt_or_ge t 6 with h1 | h1
  · exact mOkR01 t (by omega) h1
  rcases Nat.lt_or_ge t 9 with h2 | h2
  · exact mOkR02 t (by omega) h2
  rcases Nat.lt_or_ge t 12 with h3 | h3
  · exact mOkR03 t (by omega) h3
  rcases Nat.lt_or_ge t 15 with h4 | h4
  · exact mOkR04 t (by omega) h4
  rcases Nat.lt_or_ge t 18 with h5 | h5
  · exact mOkR05 t (by omega) h5
  rcases Nat.lt_or_ge t 21 with h6 | h6
  · exact mOkR06 t (by omega) h6
  rcases Nat.lt_or_ge t 24 with h7 | h7
  · exact mOkR07 t (by omega) h7
  rcases Nat.lt_or_ge t 27 with h8 | h8
  · exact mOkR08 t (by omega) h8
  rcases Nat.lt_or_ge t 30 with h9 | h9
  · exact mOkR09 t (by omega) h9
  rcases Nat.lt_or_ge t 33 with h10 | h10
  · exact mOkR10 t (by omega) h10
  rcases Nat.lt_or_ge t 36 with h11 | h11
  · exact mOkR11 t (by omega) h11
  rcases Nat.lt_or_ge t 39 with h12 | h12
  · exact mOkR12 t (by omega) h12
  rcases Nat.lt_or_ge t 42 with h13 | h13
  · exact mOkR13 t (by omega) h13
  rcases Nat.lt_or_ge t 45 with h14 | h14
  · exact mOkR14 t (by omega) h14
  rcases Nat.lt_or_ge t 48 with h15 | h15
  · exact mOkR15 t (by omega) h15
  rcases Nat.lt_or_ge t 51 with h16 | h16
  · exact mOkR16 t (by omega) h16
  rcases Nat.lt_or_ge t 54 with h17 | h17
  · exact mOkR17 t (by omega) h17
  rcases Nat.lt_or_ge t 57 with h18 | h18
  · exact mOkR18 t (by omega) h18
  rcases Nat.lt_or_ge t 60 with h19 | h19
  · exact mOkR19 t (by omega) h19
  rcases Nat.lt_or_ge t 63 with h20 | h20
  · exact mOkR20 t (by omega) h20
  rcases Nat.lt_or_ge t 66 with h21 | h21
  · exact mOkR21 t (by omega) h21
  rcases Nat.lt_or_ge t 69 with h22 | h22
  · exact mOkR22 t (by omega) h22
  rcases Nat.lt_or_ge t 72 with h23 | h23
  · exact mOkR23 t (by omega) h23
  rcases Nat.lt_or_ge t 75 with h24 | h24
  · exact mOkR24 t (by omega) h24
  rcases Nat.lt_or_ge t 78 with h25 | h25
  · exact mOkR25 t (by omega) h25
  rcases Nat.lt_or_ge t 81 with h26 | h26
  · exact mOkR26 t (by omega) h26
  rcases Nat.lt_or_ge t 84 with h27 | h27
  · exact mOkR27 t (by omega) h27
  rcases Nat.lt_or_ge t 87 with h28 | h28
  · exact mOkR28 t (by omega) h28
  rcases Nat.lt_or_ge t 90 with h29 | h29
  · exact mOkR29 t (by omega) h29
  rcases Nat.lt_or_ge t 93 with h30 | h30
  · exact mOkR30 t (by omega) h30
  rcases Nat.lt_or_ge t 96 with h31 | h31
  · exact mOkR31 t (by omega) h31
  rcases Nat.lt_or_ge t 99 with h32 | h32
  · exact mOkR32 t (by omega) h32
  rcases Nat.lt_or_ge t 102 with h33 | h33
  · exact mOkR33 t (by omega) h33
  rcases Nat.lt_or_ge t 105 with h34 | h34
  · exact mOkR34 t (by omega) h34
  rcases Nat.lt_or_ge t 108 with h35 | h35
  · exact mOkR35 t (by omega) h35
  rcases Nat.lt_or_ge t 111 with h36 | h36
  · exact mOkR36 t (by omega) h36
  rcases Nat.lt_or_ge t 114 with h37 | h37
  · exact mOkR37 t (by omega) h37
  rcases Nat.lt_or_ge t 117 with h38 | h38
  · exact mOkR38 t (by omega) h38
  rcases Nat.lt_or_ge t 120 with h39 | h39
  · exact mOkR39 t (by omega) h39
  rcases Nat.lt_or_ge t 123 with h40 | h40
  · exact mOkR40 t (by omega) h40
  rcases Nat.lt_or_ge t 126 with h41 | h41
  · exact mOkR41 t (by omega) h41
  rcases Nat.lt_or_ge t 129 with h42 | h42
  · exact mOkR42 t (by omega) h42
  exact mOkR43 t (by omega) ht

theorem wM_some {t : Nat} (ht : t < 130) : ∃ lv, wM t = some lv ∧ ∀ lf ∈ lv, mLeaf t lf = true := by
  have h := mOk_all t ht
  unfold mOk at h
  split at h
  next lv hlv => exact ⟨lv, hlv, fun lf hlf => List.all_eq_true.mp h lf hlf⟩
  next => exact absurd h Bool.false_ne_true

end

end X86.Pilot.NC4BodyWalks4
