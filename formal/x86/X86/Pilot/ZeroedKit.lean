module

public import X86.Pilot.MallocKit

/-!
# A function that calls `__rust_alloc_zeroed` and traps on null

As `MallocKit` for `__rust_alloc_zeroed` (`AllocZeroed`): the caller's frame `fr` bytes below its return address
(`MallocKit.R`), the callee's window `RustAlloc.W` and the frame together from `WZ`, `memset`'s red zone `ZZ`
(`ZStk`). `zeroedPre` gives the callee's precondition at the call, `afterZeroed` the zeroed block it returns.
-/

namespace X86.Pilot.ZeroedKit

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

variable [AllocModel]

/-- `__rust_alloc_zeroed`'s window and the caller's frame. -/
def WZ (fr : Nat) (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 32 + fr)
/-- `memset`'s red zone below the callee's return address. -/
def ZZ (fr : Nat) (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (72 + fr)

/-- The stack a function with frame `fr` and a `__rust_alloc_zeroed` call needs: the window, the frame and the return
address, and the red zone, data memory, not wrapping, apart from the registry; aligned as at a call; DF clear. -/
structure ZStk (fr : Nat) (m : MachineData) : Prop where
  sp : stack + 32 + fr ≤ (rspOf m).toNat
  zLo : 72 + fr ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (WZ fr m) (stack + 40 + fr)
  wNw : NoWrap (WZ fr m) (stack + 40 + fr)
  wG : Apart (WZ fr m) (stack + 40 + fr) base size
  zMap : Mapped m.dmem (ZZ fr m) 48
  zNw : NoWrap (ZZ fr m) 48
  zG : Apart (ZZ fr m) 48 base size
  df : m.df = false

theorem ZStk.nat {fr : Nat} {m : MachineData} (h : ZStk fr m) :
    (WZ fr m).toNat = (rspOf m).toNat - (stack + 32 + fr) ∧ (R fr m).toNat = (rspOf m).toNat - fr ∧
      (ZZ fr m).toNat = (rspOf m).toNat - (72 + fr) := by
  have := h.sp
  have := h.zLo
  exact ⟨toNat_below (by omega), toNat_below (by omega), toNat_below (by omega)⟩

theorem r_eqZ (fr : Nat) (m : MachineData) : R fr m = WZ fr m + BitVec.ofNat 64 (stack + 32) := by
  unfold R WZ
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := (rspOf m).isLt
  omega

/-- The frame and the return address: mapped, not wrapping, apart from the registry. -/
theorem ZStk.frame {fr : Nat} {m : MachineData} (h : ZStk fr m) :
    Mapped m.dmem (R fr m) (fr + 8) ∧ NoWrap (R fr m) (fr + 8) ∧ Apart (R fr m) (fr + 8) base size := by
  have w0 := h.wNw
  have g := h.wG
  unfold NoWrap at w0
  rw [r_eqZ]
  refine ⟨h.wMap.shift (by omega), h.wNw.shift (by omega) (by omega), ?_⟩
  unfold Apart at g ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- The callee's window and red zone, at the call. -/
theorem ZStk.atCall {fr : Nat} {m d : MachineData} (h : ZStk fr m) (hsp : rspOf d = R fr m) :
    RustAlloc.W d = WZ fr m ∧ AllocZeroed.Z d = ZZ fr m := by
  obtain ⟨hW, hR, hZ⟩ := h.nat
  have := h.sp
  have := h.zLo
  constructor
  · apply BitVec.eq_of_toNat_eq
    unfold RustAlloc.W
    rw [hsp, toNat_below (by omega), hR, hW]
    omega
  · apply BitVec.eq_of_toNat_eq
    unfold AllocZeroed.Z
    rw [hsp, toNat_below (by omega), hR, hZ]
    omega

/-- `__rust_alloc_zeroed`'s precondition at the call, RSP at the frame's base `fr`, a multiple of 16. -/
theorem zeroedPre {fr : Nat} {m d : MachineData} (h : ZStk fr m) (h16 : fr % 16 = 0) (hsp : rspOf d = R fr m)
    (hk : Kept m.dmem d.dmem) (hdf : d.df = m.df) (hal : AllocZeroed.alignOf d = 2 ^ (AllocZeroed.alignOf d).log2)
    (hsz : AllocZeroed.sizeOf d ≠ 0) : AllocZeroed.Pre d := by
  obtain ⟨hW, hR, hZ⟩ := h.nat
  obtain ⟨eW, eZ⟩ := h.atCall hsp
  have := h.sp
  have := h.zLo
  have := h.al
  have w0 := h.wNw
  unfold NoWrap at w0
  have hrsp : (rspOf d).toNat = (rspOf m).toNat - fr := by rw [hsp, hR]
  refine ⟨⟨hal, by omega, ?_, ?_, ?_, hdf.trans h.df⟩, hsz, by omega, by omega, ?_, ?_, ?_⟩
  · rw [eW]; exact (h.wMap.mono (by omega)).of_kept hk
  · rw [eW]; exact h.wNw.mono (by omega)
  · rw [eW]; exact h.wG.mono (by omega) (Nat.le_refl _)
  · rw [eZ]; exact h.zMap.of_kept hk
  · rw [eZ]; exact h.zNw
  · rw [eZ]; exact h.zG

/-- **After `__rust_alloc_zeroed`**, called from the frame's base after writes in the frame only: a fresh nonnull block
of `n` zero bytes at RAX, aligned, in the registry; every byte outside it, the registry, the window, the frame and the
red zone as at the entry; from the call, every byte outside it, the registry, the window and the red zone. -/
theorem afterZeroed {fr : Nat} {m d d' : MachineData} (h : ZStk fr m) (hsp : rspOf d = R fr m)
    (hk : Kept m.dmem d.dmem) (hf : SameOutside m.dmem d.dmem (InRange (R fr m) fr))
    (hq : NonNull AllocZeroed.Post d d') :
    reg d' .rax ≠ 0 ∧ Fresh m.dmem d'.dmem (reg d' .rax) (reg d .rdi).toNat ∧
      (reg d' .rax).toNat % (reg d .rsi).toNat = 0 ∧
      (∀ i < (reg d .rdi).toNat, d'.dmem.get? (reg d' .rax + BitVec.ofNat 64 i) = some 0) ∧
      Adds m.dmem d'.dmem (reg d' .rax) (reg d .rdi).toNat ∧
      SameOutside m.dmem d'.dmem (fun q => InRange (reg d' .rax) (reg d .rdi).toNat q ∨ InRange base size q ∨
        InRange (WZ fr m) (stack + 32 + fr) q ∨ InRange (ZZ fr m) 40 q) ∧
      SameOutside d.dmem d'.dmem (fun q => InRange (reg d' .rax) (reg d .rdi).toNat q ∨ InRange base size q ∨
        InRange (WZ fr m) (stack + 32) q ∨ InRange (ZZ fr m) 40 q) ∧ Saved d d' := by
  obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq
  obtain ⟨hF, hal, hz, hadd, hfr⟩ := hok h0
  obtain ⟨eW, eZ⟩ := h.atCall hsp
  obtain ⟨hW, hR, hZ⟩ := h.nat
  obtain ⟨-, hRn, g⟩ := h.frame
  have hs0 := h.sp
  have w0 := h.wNw
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at w0 b0 hRn
  unfold Apart at g
  have hl : ∀ q, live d.dmem q = live m.dmem q := live_eq hf fun i hi hr => by
    revert hr
    range_omega
  rw [eW, eZ] at hfr
  refine ⟨h0, ⟨hF.1, fun i hi => ?_, hF.2.2.1, hF.2.2.2⟩, hal, hz, ⟨hadd.1, fun q hq => (hadd.2 q hq).trans (hl q),
      (hl _).symm.trans hadd.3⟩,
    (hf.trans hfr).mono fun q hq => ?_, hfr, hsv⟩
  · rcases hm : m.dmem.get? (reg d' .rax + BitVec.ofNat 64 i) with _ | x
    · rfl
    · have := hk _ (by rw [hm]; rfl)
      rw [hF.2.1 i hi] at this
      exact absurd this (by decide)
  · rcases hq with hq | hq | hq | hq | hq
    · rw [r_eqZ] at hq
      rcases Nat.eq_zero_or_pos fr with h0 | hpos
      · subst h0; unfold InRange at hq; omega
      · exact .inr (.inr (.inl (hq.widen (Nat.le_refl _) (h.wNw.mono (by omega)) hpos)))
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl (hq.mono (by omega))))
    · exact .inr (.inr (.inr hq))

end

end X86.Pilot.ZeroedKit
