module

public import X86.Auto.FRVals

/-!
# `fold_reduce` for `find_first`: the task's values at a range's entry

`FF m` is the family over `map_collect`'s entry `m`. At a range's entry `m1` (`TaskIn (FF m) d s e m1`) the values
the grind task reads are the entry's (`Same2`): the closure's words from `dispatch`'s data, the frame's slots and the
captures from `m`'s and `m0`'s bytes.
-/

namespace X86.Auto.FR

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.DispatchKit X86.Pilot.FoldReduce
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.TransposeProg (mapped_in fresh_none inN ofNatT)
open X86.End (stackWin)

@[expose] public section

/-- The tasks' family. -/
abbrev FF [XHostV] (m : MachineData) : Family := slotsF 2928 16 32 (roP m) RdP

/-- The frame's slots the task reads. -/
def frS (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(B0 m0 + BitVec.ofNat 64 16, 8), (B0 m0 + BitVec.ofNat 64 32, 8), (B0 m0 + BitVec.ofNat 64 24, 8)]

section
variable [XHostV] [AllocModel] {D : Nat} {m0 m d m1 : MachineData} {G : BitVec 64} {s e : Nat}

omit [AllocModel] in
theorem mem_rS {x : BitVec 64 × Nat} (hx : x ∈ frS m0 ++ insE m0) : x ∈ frR m0 ++ insE m0 := by
  rcases List.mem_append.1 hx with hx | hx
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ hx)
  · exact List.mem_append_right _ hx

omit [AllocModel] in
theorem rS_pos {x : BitVec 64 × Nat} (hx : x ∈ frS m0 ++ insE m0) : 0 < x.2 := by
  rcases List.mem_append.1 hx with hx | hx
  · simp only [frS, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> (dsimp only; decide)
  · exact insE_pos hx

theorem AtD.nIn' (a : AtD D m0 m d G) : nIn m = nb m0 := a.hL.nInEq (nums a.h)

/-- The inputs at a range's entry: mapped at `m` and at the entry, data memory there, not wrapping. -/
theorem inM (a : AtD D m0 m d G) (hi : TaskIn (FF m) d s e m1) :
    ∀ x ∈ frS m0 ++ insE m0, Mapped m.dmem x.1 x.2 ∧ Mapped m1.dmem x.1 x.2 ∧ NoWrap x.1 x.2 ∧ 0 < x.2 := by
  intro x hx
  have h1 := a.hr.map x (a.mem (mem_rS hx))
  have h2 := a.hr.nw x (a.mem (mem_rS hx))
  exact ⟨h1, mapped_of_agree (mapped_of_agree h1 h2 (a.agD (mem_rS hx))) h2
    (fun q hq => hi.shared q (.inl (.inr ⟨x, a.mem (mem_rS hx), hq⟩))), h2, rS_pos hx⟩

omit [XHostV] [AllocModel] in
/-- The task's stack misses the inputs and the outputs. -/
theorem kA2 {F : Family} (hS : F.S = 2928) {m : MachineData} (hi : TaskIn F m s e m1) {x : BitVec 64} {n : Nat}
    (hn : 0 < n) (hin : ∀ q, InRange x n q → F.ro m q ∨ F.out m s e q) : Apart (GrindTask.G m1) 2936 x n :=
  apart_of_notIn (by decide) hn fun q hq hk => by
    have hq' : InRange (stackWin F.S m1) (F.S + 8) q := by rw [hS]; exact hq
    exact hi.apart q hq' (hin q hk)

theorem kAI (a : AtD D m0 m d G) (hi : TaskIn (FF m) d s e m1) {x : BitVec 64 × Nat}
    (hx : x ∈ frS m0 ++ insE m0) : Apart (GrindTask.G m1) 2936 x.1 x.2 :=
  kA2 rfl hi (inM a hi x hx).2.2.2 fun _ hq => .inl (.inr ⟨x, a.mem (mem_rS hx), hq⟩)

theorem slot_in (a : AtD D m0 m d G) (hs : s < e) (he : e ≤ nb m0) {q : BitVec 64}
    (hq : InRange (G + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) q) : InRange G (16 * nIn m) q :=
  slots_sub a.hS.bf.nw hs (by rw [a.nIn']; exact he) hq

theorem oIn (a : AtD D m0 m d G) (he : e ≤ nb m0) {q : BitVec 64}
    (hq : InRange (G + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) q) : (FF m).out d s e q := by
  have hb : word d.dmem (dataOf d + BitVec.ofNat 64 32) = G := a.hS.buf
  have h1 : e ≤ nOf d := by rw [a.v.n]; exact he
  have h2 : InRange (word d.dmem (dataOf d + BitVec.ofNat 64 32) + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) q := by
    rw [hb]; exact hq
  exact ⟨h1, h2⟩

/-- The range's slots miss what was data memory at `m`. -/
theorem oAp (a : AtD D m0 m d G) (hs : s < e) (he : e ≤ nb m0) {x : BitVec 64 × Nat}
    (hm : Mapped m.dmem x.1 x.2) (hn : 0 < x.2) : Apart (G + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) x.1 x.2 :=
  apart_of_notIn (by omega) hn fun q hq hk => by
    have h1 := (a.hS.bf.none (slot_in a hs he hq)).1
    have h2 := mapped_in hm hk
    rw [h1] at h2
    exact absurd h2 (by decide)

theorem oMap (a : AtD D m0 m d G) (hi : TaskIn (FF m) d s e m1) (hs : s < e) (he : e ≤ nb m0) :
    Mapped m1.dmem (G + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) ∧
      NoWrap (G + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) := by
  have hn := a.nIn'
  have pnw : NoWrap G (16 * nb m0) := by rw [← hn]; exact a.hS.bf.nw
  have a1 : NoWrap (G + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) := pnw.shift (by omega) (by omega)
  have md : Mapped d.dmem (G + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) := by
    have this : Mapped d.dmem G (16 * nIn m) := a.hS.bf.map
    rw [hn] at this
    exact this.shift (by omega)
  exact ⟨mapped_of_agree md a1 fun q hq => hi.shared q (.inr (oIn a he hq)), a1⟩

theorem kO (a : AtD D m0 m d G) (hi : TaskIn (FF m) d s e m1) (hs : s < e) (he : e ≤ nb m0) :
    Apart (GrindTask.G m1) 2936 (G + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) :=
  kA2 rfl hi (by omega) fun _ hq => .inr (oIn a he hq)

theorem oAI (a : AtD D m0 m d G) (hi : TaskIn (FF m) d s e m1) (hs : s < e) (he : e ≤ nb m0)
    {x : BitVec 64 × Nat} (hx : x ∈ frS m0 ++ insE m0) :
    Apart (G + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) x.1 x.2 :=
  oAp a hs he (inM a hi x hx).1 (inM a hi x hx).2.2.2

end

end

end X86.Auto.FR
