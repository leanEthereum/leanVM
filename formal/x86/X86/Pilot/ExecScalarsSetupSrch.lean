module

public import X86.Pilot.ExecScalarsSetupDefs

/-!
# `cpu::execute::execute_scalars`: the witness names' check composed

`search`: from the entry to 50 (`At50`), by `Sym.loop` over the cuts 22, 31, 37 (`Srch`, measure lexicographic in
`(i, j, t)`), from the four steps.
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts

@[expose] public section

variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem kT_pos (t : Nat) (ht : t < 2 ^ 64) : 1 ≤ kT - 1 - t := by unfold kT; omega

omit [AllocModel] in
/-- A `Next` exit is a cut of smaller measure, or the end. -/
theorem next_srch {k : Nat} {m : MachineData} {i j : Nat} {st : MachineState} {mu : Nat}
    (hmu : (nStreams m - i - 1) * kJ (nStreams m) + (i - j - 1) * kT < mu)
    (h : Next k m i j st) : At50 k m st ∨ ∃ mu' < mu, Srch k m mu' st := by
  rcases h with ⟨h1, h⟩ | ⟨h1, h2, h⟩ | ⟨-, -, h⟩
  · refine .inr ⟨_, ?_, .inr (.inl ⟨i, j + 1, rfl, h⟩)⟩
    rw [show i - (j + 1) = i - j - 1 by omega]
    exact hmu
  · refine .inr ⟨_, ?_, .inl ⟨i + 1, rfl, h⟩⟩
    rw [show nStreams m - (i + 1) = nStreams m - i - 1 by omega]
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hmu
  · exact .inl h

/-- **The check**: from the entry to 50. -/
theorem search {k : Nat} (hp : ProOk k) (ho : OOk k) (hj : JOk k) (hi : IOk k) {m : MachineData} (he : EP m) :
    Eventually stepX (At50 k m) ⟨m, Host.addrOf k⟩ := by
  refine Eventually.bind (hp m he) fun st h => ?_
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  rotate_left
  · exact .done _ h
  refine Sym.loop (Q := At50 k m) (Srch k m) (fun mu st hs => ?_) (Or.inl ⟨1, rfl, h⟩)
  rcases hs with ⟨i, rfl, hA⟩ | ⟨i, j, rfl, hA⟩ | ⟨i, j, t, rfl, hA⟩
  · -- 22 to 31
    have hl := hA.lt
    refine Eventually.mono (ho m i st he hA) fun st' h' => .inr ⟨_, ?_, .inr (.inl ⟨i, 0, rfl, h'⟩)⟩
    have e : nStreams m - i = (nStreams m - i - 1) + 1 := by omega
    rw [e, Nat.add_mul, Nat.one_mul, Nat.sub_zero]
    refine Nat.add_lt_add_left ?_ _
    unfold kJ
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by unfold kT; omega)
  · -- 31 to 37 or the exits
    have hl := hA.lt
    refine Eventually.mono (hj m i j st he hA) fun st' h' => ?_
    rcases h' with ⟨-, h'⟩ | h'
    · refine .inr ⟨_, ?_, .inr (.inr ⟨i, j, 0, rfl, h'⟩)⟩
      have e : i - j = (i - j - 1) + 1 := by omega
      rw [e, Nat.add_mul, Nat.one_mul]
      have := kT_pos 0 (by decide)
      unfold kT at *
      omega
    · exact next_srch (by
        have e : i - j = (i - j - 1) + 1 := by omega
        rw [e, Nat.add_mul, Nat.one_mul]
        unfold kT; omega) h'
  · -- 37 to 37 or the exits
    have hl := hA.lt
    have hle := hA.le
    have hL : nameL m i < 2 ^ 64 := BitVec.isLt _
    refine Eventually.mono (hi m i j t st he hA) fun st' h' => ?_
    rcases h' with ⟨h1, h'⟩ | h'
    · refine .inr ⟨_, ?_, .inr (.inr ⟨i, j, t + 1, rfl, h'⟩)⟩
      unfold kT
      omega
    · exact next_srch (by have := kT_pos t (by omega); omega) h'

end

end X86.Pilot.ExecScalarsSetup
