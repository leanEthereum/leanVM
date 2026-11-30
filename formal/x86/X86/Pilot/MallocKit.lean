module

public import X86.Spec.Alloc
public import X86.Spec.CallStep
public import X86.Pilot.AllocZeroed

/-!
# A function that calls `malloc` and traps on null

Rust's `handle_alloc_error` is a `ud2` in the binary, and a trap never returns, so a function that allocates returns
only when the allocation does not fail. Its contract takes its allocator's contract with a nonnull result
(`NonNull Q`: `Q` and RAX nonzero, `Alloc.Success`), which libc's gives (`Alloc.Libc.mallocOk`): an allocation returns
only on success, or the run aborts, an allocation request failed.

The stack of a function with `fr` bytes of pushes and return slot below its return address, calling `malloc`
(`Stk`): the function's frame `R` and, below it, `malloc`'s window, together `W`. `mallocPre` gives `malloc`'s
precondition at the call; `afterMalloc` the block it returns, stated against the function's entry.
-/

namespace X86.Pilot.MallocKit

open X86.Sym X86.Alloc X86.AllocModel

@[expose] public section

/-- A contract's postcondition with a nonnull result: the allocation did not fail (`Alloc.Success`). -/
def NonNull (Q : MachineData → MachineData → Prop) (m m' : MachineData) : Prop := Q m m' ∧ reg m' .rax ≠ 0

variable [AllocModel]

/-- The function's frame: `fr` bytes below the return address. -/
def R (fr : Nat) (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 fr
/-- The frame and `malloc`'s window below it. -/
def W (fr : Nat) (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + fr)

/-- The stack a function with frame `fr` and a `malloc` call needs: the window, the frame and the return address data
memory, not wrapping, apart from the registry; DF clear. -/
structure Stk (fr : Nat) (m : MachineData) : Prop where
  sp : stack + fr ≤ (rspOf m).toNat
  wMap : Mapped m.dmem (W fr m) (stack + fr + 8)
  wNw : NoWrap (W fr m) (stack + fr + 8)
  wG : Apart (W fr m) (stack + fr + 8) base size
  df : m.df = false

omit [AllocModel] in
theorem r_add (fr : Nat) (m : MachineData) : R fr m + BitVec.ofNat 64 fr = rspOf m := below_add _ _

theorem r_eq (fr : Nat) (m : MachineData) : R fr m = W fr m + BitVec.ofNat 64 stack := by
  unfold R W
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := (rspOf m).isLt
  omega

theorem Stk.nat {fr : Nat} {m : MachineData} (h : Stk fr m) :
    (W fr m).toNat = (rspOf m).toNat - (stack + fr) ∧ (R fr m).toNat = (rspOf m).toNat - fr := by
  have := h.sp
  exact ⟨toNat_below (by omega), toNat_below (by omega)⟩

/-- The frame and the return address: mapped, not wrapping. -/
theorem Stk.frame {fr : Nat} {m : MachineData} (h : Stk fr m) :
    Mapped m.dmem (R fr m) (fr + 8) ∧ NoWrap (R fr m) (fr + 8) := by
  have w0 := h.wNw
  unfold NoWrap at w0
  rw [r_eq]
  exact ⟨h.wMap.shift (by omega), h.wNw.shift (by omega) (by omega)⟩

/-- The frame apart from the registry. -/
theorem Stk.frameG {fr : Nat} {m : MachineData} (h : Stk fr m) : Apart (R fr m) (fr + 8) base size := by
  have g := h.wG
  have w0 := h.wNw
  unfold Apart at g ⊢
  unfold NoWrap at w0
  rw [r_eq, toNat_add_ofNat _ _ (by omega)]
  omega

/-- A byte of the frame is a byte of the window and frame. -/
theorem Stk.inW {fr : Nat} {m : MachineData} (h : Stk fr m) {q : BitVec 64} (hq : InRange (R fr m) fr q) :
    InRange (W fr m) (stack + fr) q := by
  rw [r_eq] at hq
  rcases Nat.eq_zero_or_pos fr with h0 | hpos
  · subst h0; unfold InRange at hq; omega
  · exact hq.widen (Nat.le_refl _) (h.wNw.mono (by omega)) hpos

/-- `malloc`'s precondition at the call, RSP at the frame's base. -/
theorem mallocPre {fr : Nat} {m d : MachineData} (h : Stk fr m) (hsp : rspOf d = R fr m) (hk : Kept m.dmem d.dmem)
    (hdf : d.df = m.df) : MallocPre d := by
  obtain ⟨hW, hR⟩ := h.nat
  have hs0 := h.sp
  have w0 := h.wNw
  unfold NoWrap at w0
  have hwin : win d = W fr m := by
    unfold win
    rw [hsp]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by omega), hR, hW]
    have := h.sp
    omega
  refine ⟨by rw [hsp, hR]; have := h.sp; omega, ?_, ?_, ?_, hdf.trans h.df⟩
  · rw [hwin]; exact (h.wMap.mono (by omega)).of_kept hk
  · rw [hwin]; exact h.wNw.mono (by omega)
  · rw [hwin]; exact h.wG.mono (by omega) (Nat.le_refl _)

/-- The registry kept by a change outside it. -/
theorem live_eq {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ i < size, ¬X (base + BitVec.ofNat 64 i)) : ∀ q, live d' q = live d q := fun q => by
  rw [live_congr fun i hi => hf _ (hX i hi)]

/-- **After `malloc`**, called from the frame's base after writes in the frame only: a fresh nonnull block of `n`
bytes at RAX, 16-byte aligned, in the registry; every byte outside it, the registry, the window and the frame as at
the entry. -/
theorem afterMalloc {fr : Nat} {m d d' : MachineData} (h : Stk fr m) (hsp : rspOf d = R fr m) (hk : Kept m.dmem d.dmem)
    (hf : SameOutside m.dmem d.dmem (InRange (R fr m) fr)) (hq : NonNull MallocPost d d') :
    reg d' .rax ≠ 0 ∧ Fresh m.dmem d'.dmem (reg d' .rax) (reg d .rdi).toNat ∧ (reg d' .rax).toNat % 16 = 0 ∧
      Adds m.dmem d'.dmem (reg d' .rax) (reg d .rdi).toNat ∧
      SameOutside m.dmem d'.dmem (fun q => InRange (reg d' .rax) (reg d .rdi).toNat q ∨ InRange base size q ∨
        InRange (W fr m) (stack + fr) q) ∧
      SameOutside d.dmem d'.dmem (fun q => InRange (reg d' .rax) (reg d .rdi).toNat q ∨ InRange base size q ∨
        InRange (W fr m) stack q) ∧ Saved d d' := by
  obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq
  obtain ⟨hF, h16, hadd, hfr⟩ := hok h0
  obtain ⟨hW, hR⟩ := h.nat
  have hs0 := h.sp
  have w0 := h.wNw
  have g := h.frameG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at w0 b0
  unfold Apart at g
  have hl : ∀ q, live d.dmem q = live m.dmem q := live_eq hf fun i hi hr => by
    revert hr
    range_omega
  have hwin : win d = W fr m := by
    unfold win
    rw [hsp]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by omega), hR, hW]
    have := h.sp
    omega
  refine ⟨h0, ⟨hF.1, fun i hi => ?_, hF.2.2.1, hF.2.2.2⟩, h16, ⟨hadd.1, fun q hq => (hadd.2 q hq).trans (hl q),
      (hl _).symm.trans hadd.3⟩,
    (hf.trans hfr).mono fun q hq => ?_, by rw [← hwin]; exact hfr, hsv⟩
  · rcases hm : m.dmem.get? (reg d' .rax + BitVec.ofNat 64 i) with _ | x
    · rfl
    · have := hk _ (by rw [hm]; rfl)
      rw [hF.2.1 i hi] at this
      exact absurd this (by decide)
  · rcases hq with hq | hq | hq | hq
    · exact .inr (.inr (h.inW hq))
    · exact .inl hq
    · exact .inr (.inl hq)
    · rw [hwin] at hq
      exact .inr (.inr (hq.mono (by omega)))

end

end X86.Pilot.MallocKit
