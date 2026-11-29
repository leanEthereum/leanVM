module

public import X86.Pilot.PermuteAvx2TurnsA
public import X86.Pilot.PermuteAvx2TurnsB
public import X86.Pilot.PermuteAvx2TurnsC
public import X86.Pilot.PermuteAvx2TurnsD

/-! The 24 half turns of `lanes::permute::<Avx2>`, decided three turns a file so that they build in parallel. -/

namespace X86.Pilot.PermuteAvx2

public section

theorem half1_ok : ∀ r < 12, half1 r = true
  | 0, _ => half1_0
  | 1, _ => half1_1
  | 2, _ => half1_2
  | 3, _ => half1_3
  | 4, _ => half1_4
  | 5, _ => half1_5
  | 6, _ => half1_6
  | 7, _ => half1_7
  | 8, _ => half1_8
  | 9, _ => half1_9
  | 10, _ => half1_10
  | 11, _ => half1_11
  | _ + 12, h => absurd h (by omega)

theorem half2_ok : ∀ r < 12, half2 r = true
  | 0, _ => half2_0
  | 1, _ => half2_1
  | 2, _ => half2_2
  | 3, _ => half2_3
  | 4, _ => half2_4
  | 5, _ => half2_5
  | 6, _ => half2_6
  | 7, _ => half2_7
  | 8, _ => half2_8
  | 9, _ => half2_9
  | 10, _ => half2_10
  | 11, _ => half2_11
  | _ + 12, h => absurd h (by omega)

end

end X86.Pilot.PermuteAvx2
