module

public import X86.Pilot.MallocKit

/-!
# A function that calls `__rust_alloc` and traps on null

As `MallocKit` for `__rust_alloc` (`RustAlloc`): the caller's frame `fr` bytes below its return address
(`MallocKit.R`), the callee's window `RustAlloc.W` and the frame together from `WR` (`RStk`). `rustAllocPre` gives the
callee's precondition at the call, `afterRustAlloc` the block it returns.
-/

namespace X86.Pilot.RustAllocKit

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

variable [AllocModel]

/-- `__rust_alloc`'s window and the caller's frame. -/
def WR (fr : Nat) (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 32 + fr)

/-- The stack a function with frame `fr` and a `__rust_alloc` call needs: the window, the frame and the return address
data memory, not wrapping, apart from the registry; DF clear. -/
structure RStk (fr : Nat) (m : MachineData) : Prop where
  sp : stack + 32 + fr ≤ (rspOf m).toNat
  wMap : Mapped m.dmem (WR fr m) (stack + 40 + fr)
  wNw : NoWrap (WR fr m) (stack + 40 + fr)
  wG : Apart (WR fr m) (stack + 40 + fr) base size
  df : m.df = false

theorem RStk.nat {fr : Nat} {m : MachineData} (h : RStk fr m) :
    (WR fr m).toNat = (rspOf m).toNat - (stack + 32 + fr) ∧ (R fr m).toNat = (rspOf m).toNat - fr := by
  have := h.sp
  exact ⟨toNat_below (by omega), toNat_below (by omega)⟩

theorem r_eqR (fr : Nat) (m : MachineData) : R fr m = WR fr m + BitVec.ofNat 64 (stack + 32) := by
  unfold R WR
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := (rspOf m).isLt
  omega

/-- The frame and the return address: mapped, not wrapping, apart from the registry. -/
theorem RStk.frame {fr : Nat} {m : MachineData} (h : RStk fr m) :
    Mapped m.dmem (R fr m) (fr + 8) ∧ NoWrap (R fr m) (fr + 8) ∧ Apart (R fr m) (fr + 8) base size := by
  have w0 := h.wNw
  have g := h.wG
  unfold NoWrap at w0
  rw [r_eqR]
  refine ⟨h.wMap.shift (by omega), h.wNw.shift (by omega) (by omega), ?_⟩
  unfold Apart at g ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- The callee's window, at the call. -/
theorem RStk.atCall {fr : Nat} {m d : MachineData} (h : RStk fr m) (hsp : rspOf d = R fr m) :
    RustAlloc.W d = WR fr m := by
  obtain ⟨hW, hR⟩ := h.nat
  have := h.sp
  apply BitVec.eq_of_toNat_eq
  unfold RustAlloc.W
  rw [hsp, toNat_below (by omega), hR, hW]
  omega

/-- `__rust_alloc`'s precondition at the call, RSP at the frame's base. -/
theorem rustAllocPre {fr : Nat} {m d : MachineData} (h : RStk fr m) (hsp : rspOf d = R fr m)
    (hk : Kept m.dmem d.dmem) (hdf : d.df = m.df) (hal : RustAlloc.alignOf d = 2 ^ (RustAlloc.alignOf d).log2) :
    RustAlloc.Pre d := by
  obtain ⟨hW, hR⟩ := h.nat
  have eW := h.atCall hsp
  have := h.sp
  have w0 := h.wNw
  unfold NoWrap at w0
  have hrsp : (rspOf d).toNat = (rspOf m).toNat - fr := by rw [hsp, hR]
  refine ⟨hal, by omega, ?_, ?_, ?_, hdf.trans h.df⟩
  · rw [eW]; exact (h.wMap.mono (by omega)).of_kept hk
  · rw [eW]; exact h.wNw.mono (by omega)
  · rw [eW]; exact h.wG.mono (by omega) (Nat.le_refl _)

/-- **After `__rust_alloc`**, called from the frame's base after writes in the frame only: a fresh nonnull block of `n`
bytes at RAX, aligned, in the registry; every byte outside it, the registry, the window and the frame as at the entry;
from the call, every byte outside it, the registry and the window. -/
theorem afterRustAlloc {fr : Nat} {m d d' : MachineData} (h : RStk fr m) (hsp : rspOf d = R fr m)
    (hk : Kept m.dmem d.dmem) (hf : SameOutside m.dmem d.dmem (InRange (R fr m) fr))
    (hq : NonNull RustAlloc.Post d d') :
    reg d' .rax ≠ 0 ∧ Fresh m.dmem d'.dmem (reg d' .rax) (reg d .rdi).toNat ∧
      (reg d' .rax).toNat % (reg d .rsi).toNat = 0 ∧ Adds m.dmem d'.dmem (reg d' .rax) (reg d .rdi).toNat ∧
      SameOutside m.dmem d'.dmem (fun q => InRange (reg d' .rax) (reg d .rdi).toNat q ∨ InRange base size q ∨
        InRange (WR fr m) (stack + 32 + fr) q) ∧
      SameOutside d.dmem d'.dmem (fun q => InRange (reg d' .rax) (reg d .rdi).toNat q ∨ InRange base size q ∨
        InRange (WR fr m) (stack + 32) q) ∧ Saved d d' := by
  obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq
  obtain ⟨hF, hal, hadd, hfr⟩ := hok h0
  have eW := h.atCall hsp
  obtain ⟨hW, hR⟩ := h.nat
  obtain ⟨-, hRn, g⟩ := h.frame
  have hs0 := h.sp
  have w0 := h.wNw
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at w0 b0 hRn
  unfold Apart at g
  have hl : ∀ q, live d.dmem q = live m.dmem q := live_eq hf fun i hi hr => by
    revert hr
    range_omega
  rw [eW] at hfr
  refine ⟨h0, ⟨hF.1, fun i hi => ?_, hF.2.2.1, hF.2.2.2⟩, hal, ⟨hadd.1, fun q hq => (hadd.2 q hq).trans (hl q),
      (hl _).symm.trans hadd.3⟩,
    (hf.trans hfr).mono fun q hq => ?_, hfr, hsv⟩
  · rcases hm : m.dmem.get? (reg d' .rax + BitVec.ofNat 64 i) with _ | x
    · rfl
    · have := hk _ (by rw [hm]; rfl)
      rw [hF.2.1 i hi] at this
      exact absurd this (by decide)
  · rcases hq with hq | hq | hq | hq
    · rw [r_eqR] at hq
      rcases Nat.eq_zero_or_pos fr with h0 | hpos
      · subst h0; unfold InRange at hq; omega
      · exact .inr (.inr (hq.widen (Nat.le_refl _) (h.wNw.mono (by omega)) hpos))
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (hq.mono (by omega)))

end

end X86.Pilot.RustAllocKit
