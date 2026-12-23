module

public import NativeRustcVmX64.Program.Evaluate.Start

/-!
# `evaluate`: what the loop's callees keep and read (x86-64)

`low` and the frame's cursor kept by a callee below the frame (`low_callee`, `cur_callee`); the
frame's slots as a callee's areas (`frame_area`); the high coordinates' slice (`hi_area`); the
words apart from the frame (`w_frame`, `l_frame`).
-/

namespace NativeRustcVmX64.Program.Evaluate

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Ring NativeVm.Model
open NativeRustcVm.Program.Evaluate
open NativeRustcVmX64.Vm.ProgramEvaluate
open NativeRustcVm (wordOf wordsOf ewOf ewsOf WordAt EWAt EWsAt)

public section

variable {m0 : MachineData}

/-- **A callee keeps `low`**, writing only its stack below the frame and `W` apart from `low`. -/
theorem low_callee (h : P m0) {mc m' : MachineData} (hsp : rspOf mc = stackBelow m0 224)
    {S : Nat} (hS : 224 + S ≤ NE) {W : BitVec 64 → Prop}
    (hq : SameOutside mc.dmem m'.dmem (fun q ↦ InRange (stackBelow mc S) S q ∨ W q))
    (hW : ∀ j < nL, ¬W (lA m0 + BitVec.ofNat 64 j)) {xs : List EW} (hl : 24 * xs.length ≤ nL)
    (hx : LowAt m0 mc xs) : LowAt m0 m' xs := by
  intro i hi
  have hi' : i < nL := by
    have := hi
    rw [NativeRustcVm.length_ewsBytes] at this
    omega
  rw [hq _ fun h' ↦ h'.elim (fun h1 ↦ (lay h).region_not_stack hS hsp (r := 4)
    (vals := fun _ ↦ 0) (ret := 0) rfl hi' h1) (hW i hi')]
  exact hx i hi

/-- **A callee keeps the frame's word at `o`**, writing only its stack and `W` apart from it. -/
theorem word_callee (h : P m0) {mc m' : MachineData} (hsp : rspOf mc = stackBelow m0 224)
    {S : Nat} (hS : 224 + S ≤ NE) {W : BitVec 64 → Prop}
    (hq : SameOutside mc.dmem m'.dmem (fun q ↦ InRange (stackBelow mc S) S q ∨ W q))
    {o : Nat} (ho : o + 8 ≤ 232)
    (hW : ∀ j < 8, ¬W (stackBelow m0 224 + BitVec.ofNat 64 (o + j))) {w : UInt64}
    (hx : WordAt mc.dmem (stackBelow m0 224 + BitVec.ofNat 64 o) w) :
    WordAt m'.dmem (stackBelow m0 224 + BitVec.ofNat 64 o) w := by
  intro i hi
  rw [NativeRustcVm.length_wordBytes] at hi
  rw [NativeRustcVm.addr_add_add, frame_callee h hsp hS hq (by omega) (hW i hi),
    ← NativeRustcVm.addr_add_add]
  exact hx i (by rw [NativeRustcVm.length_wordBytes]; exact hi)

/-- A frame byte as a number. -/
theorem frame_toNat (h : P m0) {j : Nat} (hj : j < 232) :
    (stackBelow m0 224 + BitVec.ofNat 64 j).toNat = (rspOf m0).toNat - 224 + j :=
  (lay h).geo.addr hj

/-- **The frame's bytes from `o`** as a callee's area: mapped, not wrapping, apart from its
stack. -/
theorem frame_area (h : P m0) {mc : MachineData} (hk : Kept m0.dmem mc.dmem)
    (hsp : rspOf mc = stackBelow m0 224) {S : Nat} (hS : 224 + S ≤ NE) {o n : Nat}
    (h8 : 8 ≤ o) (hon : o + n ≤ 232) (ho : o < 232) :
    Readable mc (stackBelow m0 224 + BitVec.ofNat 64 o) n ∧
      OffStack mc (stackBelow m0 224 + BitVec.ofNat 64 o) n S := by
  have g := (lay h).geo
  have hs := g.sp
  have ht := g.top
  have hb := g.base
  have ha := frame_toNat h (j := o) ho
  refine ⟨⟨fun i hi ↦ ?_, ?_⟩, ?_⟩
  · rw [NativeRustcVm.addr_add_add]
    refine hk _ (g.mapped ?_ ?_) <;> rw [frame_toNat h (by omega)] <;> omega
  · unfold NoWrap; rw [ha]; omega
  · have hmb : (stackBelow mc S).toNat = (rspOf m0).toNat - 224 - S := by
      rw [NativeRustcVmX64.Field.stackBelow_toNat' (by rw [hsp, hb]; omega), hsp, hb]
    unfold OffStack Apart
    rw [hmb, ha]
    omega

/-- A frame byte in the frame's slot from `o` of `n` bytes: its offset there. -/
theorem frame_inRange (h : P m0) {o n j : Nat} (hon : o + n ≤ 232) (ho' : o < 232) (hj : j < 232)
    (hq : InRange (stackBelow m0 224 + BitVec.ofNat 64 o) n (stackBelow m0 224 + BitVec.ofNat 64 j)) :
    o ≤ j ∧ j < o + n := by
  have ho := frame_toNat h ho'
  have hj' := frame_toNat h hj
  have ht := (lay h).geo.top
  rw [Sym.inRange_iff (by rw [ho]; omega), ho, hj'] at hq
  omega

/-- **The high coordinates**: their slice within the point's. -/
theorem hi_area (h : P m0) :
    Readable m0 (hA m0) (24 * hN m0) ∧ OffStack m0 (hA m0) (24 * hN m0) NE := by
  have hl : lowN m0 ≤ pN m0 := Nat.min_le_left _ _
  have hnw := h.p.1.2
  have hoff := h.p.2
  have hpN : (reg m0 .r8).toNat = pN m0 := rfl
  have hhN : hN m0 = pN m0 - lowN m0 := rfl
  unfold NoWrap at hnw
  rw [hpN] at hnw hoff
  by_cases h0 : hN m0 = 0
  · rw [h0]
    refine ⟨⟨fun i hi ↦ absurd hi (by omega), ?_⟩, ?_⟩
    · unfold NoWrap; have := (hA m0).isLt; omega
    · have h16 : 24 * lowN m0 ≤ 24 * pN m0 := by omega
      have hmod : (hA m0).toNat = ((pA m0).toNat + 24 * lowN m0) % 2 ^ 64 := by
        simp only [hA, BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.add_mod_mod]
      unfold OffStack Apart at *
      rw [hmod]
      rcases Nat.lt_or_ge ((pA m0).toNat + 24 * lowN m0) (2 ^ 64) with hw | hw
      · rw [Nat.mod_eq_of_lt hw]; omega
      · rw [show (pA m0).toNat + 24 * lowN m0 = 2 ^ 64 by omega, Nat.mod_self]; omega
  have h16 : 24 * lowN m0 ≤ 24 * pN m0 := by omega
  have ha : (hA m0).toNat = (pA m0).toNat + 24 * lowN m0 := toNat_add_ofNat _ _ (by omega)
  refine ⟨⟨fun i hi ↦ ?_, ?_⟩, ?_⟩
  · rw [NativeRustcVm.addr_add_add]
    exact h.p.1.1 _ (by rw [hpN]; omega)
  · unfold NoWrap; rw [ha]; omega
  · unfold OffStack Apart at *; rw [ha]; omega

/-- An entry input apart from the stack is apart from the frame's bytes. -/
theorem in_frame (h : P m0) {a : BitVec 64} {n : Nat} (hin : OffStack m0 a n NE) {o c : Nat}
    (hoc : o + c ≤ 232) (ho' : o < 232) : Apart (stackBelow m0 224 + BitVec.ofNat 64 o) c a n := by
  have g := (lay h).geo
  have hs := g.sp
  have hb := g.below
  have ho := frame_toNat h ho'
  have hle : 224 ≤ NE := by native_decide
  unfold OffStack Apart at hin
  unfold Apart
  rw [hb] at hin
  rw [ho]
  omega

/-- The program's words: as many as the entry's count. -/
theorem prg_size : (prg m0).words.size = wN m0 := by simp [prg, progOf, wordsOf]

end

end NativeRustcVmX64.Program.Evaluate
