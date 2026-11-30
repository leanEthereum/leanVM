module

public import X86.Pilot.NewCall0CKit

/-!
# `New_call`: the child's entry at frame 40

The head stores `children[i]`'s address (`chA`) at frame 40 before `Sponge::new`, and the child arm never writes
it again: `gen_verify`'s stream length check reads the proof through it. `w40_walk`: a walk whose frame writes miss
frame 40..48 (`L40`, decided) keeps it; `w40_keep`: any change missing it.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1

@[expose] public section

/-- A walk's frame writes (region 0) miss frame 40..48. -/
def L40 (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => q.1 == 0 && (decide (q.2.2 ≤ 40) || decide (48 ≤ q.2.1))

variable [AllocModel] {m : MachineData}

/-- **Frame 40 through a change missing it**. -/
theorem w40_keep (hpre : Pre m) {d d' : DataMem} {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y)
    (hY : ∀ q, Y q → q.toNat < (R m).toNat + 40 ∨ (R m).toNat + 48 ≤ q.toNat) :
    word d' (R m + BitVec.ofNat 64 40) = word d (R m + BitVec.ofNat 64 40) :=
  keepW hf (by
    obtain ⟨g0, -, -, g3, -, -, g6⟩ := geo hpre
    rw [r_off hpre (by omega)]
    omega) fun q hq => by
    have := hY q hq
    rw [r_off hpre (by omega)]
    omega

/-- **Frame 40 through a walk** whose frame writes miss it. -/
theorem w40_walk [Labels] (hpre : Pre m) {st st' : MachineState} {Rs : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine st.data Rs vars ret) S st'.data)
    (hwf : (Env.ofMachine st.data Rs vars ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hr : Rs[0]? = some (R m, 3392)) (hl : L40 lim = true) :
    word st'.data.dmem (R m + BitVec.ofNat 64 40) = word st.data.dmem (R m + BitVec.ofNat 64 40) := by
  have hl' : ∀ q ∈ lim, q.1 = 0 ∧ (q.2.2 ≤ 40 ∨ 48 ≤ q.2.1) := fun q hq => by
    have := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at this
    exact this
  have hf := frR hm hwf hw hr (List.all_eq_true.mpr fun q hq => beq_iff_eq.mpr (hl' q hq).1)
  exact w40_keep hpre hf fun q ⟨p, hp, h1, h2⟩ => by have := (hl' p hp).2; omega

end

end X86.Pilot.NewCall0CCuts
