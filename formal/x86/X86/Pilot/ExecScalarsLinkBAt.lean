module

public import X86.Pilot.ExecScalarsLinkSpec
public import X86.Pilot.ExecScalarsReadEff
public import X86.Pilot.BumpAtEff
public import X86.Pilot.ExecAtDefs

/-!
# `cpu::execute::execute_scalars`: `Mem::at`'s contract in the model's terms

`at_pre`: `AtPre` (a call from the loop) gives `ExecAt.Pre`, the proved contract's precondition. `at_post`:
`ExecAt.Post` gives `AtPost`, through `Bump.at_eff` (`Grown`, the rest of the footprint kept, is `MemW.ensure`; the
change an effect with `at`'s stack inside the loop's callee window).
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsRead X86.Pilot.ExecScalarsCuts

@[expose] public section

variable [AllocModel] {m m' : MachineData}

/-- A range apart from the loop's callee window is apart from `Mem::at`'s stack range. -/
theorem apart_w328 (hs : Stk (cStk - 8) m) {b : BitVec 64} {n : Nat}
    (h : Apart b n (W (cStk - 8) m) (stack + cStk)) : Apart b n (W 328 m) (stack + 336) := by
  have hc : cStk = 4096 := rfl
  obtain ⟨hW, -⟩ := hs.nat
  have hsp := hs.sp
  have hW' : (W 328 m).toNat = (rspOf m).toNat - (stack + 328) := toNat_below (by omega_only [hsp, hc])
  unfold Apart at h ⊢
  omega_only [h, hW, hW', hsp, hc]

/-- `Mem::at`'s stack is in the loop's callee window. -/
theorem win328 (hs : Stk (cStk - 8) m) {q : BitVec 64} (h : InRange (W 328 m) (stack + 328) q) : Win m q := by
  have hc : cStk = 4096 := rfl
  obtain ⟨hW, -⟩ := hs.nat
  have hsp := hs.sp
  have w0 := hs.wNw
  unfold NoWrap at w0
  have hW' : (W 328 m).toNat = (rspOf m).toNat - (stack + 328) := toNat_below (by omega_only [hsp, hc])
  have hr := (rspOf m).isLt
  unfold Win
  rw [X86.Sym.inRange_iff (by omega_only [hW', hsp, hc, hr])] at h
  rw [X86.Sym.inRange_iff (by omega_only [w0, hc])]
  omega_only [h, hW, hW', hsp, hc]

/-- The window, not wrapping, apart from the registry. -/
theorem win_nw {M : BitVec 64} (hc : MemCallAt m M) :
    NoWrap (W (cStk - 8) m) (stack + cStk) ∧ Apart (W (cStk - 8) m) (stack + cStk) base size := by
  have e : stack + (cStk - 8) + 8 = stack + cStk := by
    have : cStk = 4096 := rfl
    omega
  have h1 := hc.stk.wNw
  have h2 := hc.stk.wG
  rw [e] at h1 h2
  exact ⟨h1, h2⟩

/-- A byte of the window is not the header's, a block's or the registry's. -/
theorem win_near {M : BitVec 64} (hc : MemCallAt m M) {q : BitVec 64} (h : Win m q) : ¬Put.Near m.dmem M q := by
  obtain ⟨hWn, hWG⟩ := win_nw hc
  rintro (h1 | ⟨b, hb, h1⟩ | h1)
  · exact nin hc.hW hc.hNw hWn h1 h
  · exact nin (hc.win b hb (ne0 h1)) (hc.inv.own b hb (ne0 h1)).2 hWn h1 h
  · exact nin hWG hWn base_nw h h1

/-- **The proved contract's precondition** from `AtPre`. -/
theorem at_pre (h : AtPre m) : ExecAt.Pre m := by
  obtain ⟨hc, -⟩ := h
  have hi := hc.inv
  have hmb : ∀ b ∈ memBlocks m.dmem (reg m .rdi), b.2 ≠ 0 → Apart b.1 b.2 (W 328 m) (stack + 336) :=
    fun b hb h0 => apart_w328 hc.stk (hc.win b hb h0)
  have harr : vblk m.dmem (reg m .rdi) 24 ∈ memBlocks m.dmem (reg m .rdi) := List.mem_append_right _ (by simp)
  refine ⟨stk_le hc.stk (by decide), hc.al, hc.hMap, hc.hNw, hc.hG, apart_w328 hc.stk hc.hW, hi.pages, hi.used,
    fun hc0 => ?_, fun j hj => hmb _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
      (by show (1572864 : Nat) ≠ 0; decide)⟩
  have hc0' : capAt m.dmem (reg m .rdi) ≠ 0 := hc0
  have := hmb _ harr (by show blkAt _ _ _ ≠ 0; rw [blk_eq hc0']; omega)
  unfold vblk at this
  rw [blk_eq hc0'] at this
  exact this

/-- **`Mem::at`'s effect in the model's terms**, from the proved contract's postcondition. -/
theorem at_post (h : AtPre m) (hq : ExecAt.Post m m') : AtPost m m' := by
  obtain ⟨hc, hc32⟩ := h
  obtain ⟨hg, hu, huo, hlt, hrax, hext, hsv⟩ := hq
  have ec : ExecAt.cOf m = (reg m .rsi).toNat := Nat.mod_eq_of_lt hc32
  rw [ec] at hu hlt hrax
  obtain ⟨hi', -, hdec, heff⟩ := Bump.at_eff hc.inv hc.hdr hc.hMap hc.hNw hc.hG hg hu huo
    (Y := InRange (W 328 m) (stack + 328)) (X := Win m) hext (fun q hq => win_near hc (win328 hc.stk hq))
    (fun q hq => win328 hc.stk hq)
  have he := heff.mem hi' (X' := Win m) fun q hq => .inr (.inr (.inl hq))
  rw [hdec] at he
  exact ⟨he, hlt, hrax, hsv.1, hsv.2.2⟩

end

end X86.Pilot.ExecScalarsLink
