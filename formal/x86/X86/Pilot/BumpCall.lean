module

public import X86.Pilot.BumpEntry

/-!
# `Mem::bump_access_counts`: a turn up to `at`'s return

`atPre`: `at`'s precondition at the call (RSP at the frame, RDI the `Mem`). `turnA`: from the loop head, `w13` reads
cell `i` and calls `at`; `A18` is the point after it returns: the `Mem` grown (`MemW.ensure`), RAX the cell's address.
-/

namespace X86.Pilot.Bump

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsKeep
  X86.Pilot.ExecScalarsMemCall X86.Pilot.PutStore X86.Pilot.Put X86.Pilot.ExecScalarsMemSpec
  X86.Pilot.ExecScalarsCuts X86.Code.F.Bump_access_counts_e4dfe3e1

@[expose] public section

def atL : Label := "_RNvMs6_NtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu7executeNtB5_3Mem2at"

variable [AllocModel] {m : MachineData}

theorem notAtFr {s : DataMem} {M : BitVec 64} {Y : BitVec 64 → Prop} {q : BitVec 64} (hMn : NoWrap M 144)
    (hN : ¬Near s M q) (hY : ¬Y q) : ¬AtFr s M Y q := by
  rintro (h | h | h | h | h)
  · exact hN (.inl (by unfold InRange at h ⊢; omega))
  · exact hN (.inl (h.widen (by decide) hMn (by decide)))
  · exact hN (.inr (.inl ⟨_, mem_arr, h⟩))
  · exact hN (.inr (.inr h))
  · exact hY h

omit [AllocModel] in
theorem apart_sub {a b b' : BitVec 64} {n k k' : Nat} (h : Apart a n b' k') (h1 : b'.toNat ≤ b.toNat)
    (h2 : b.toNat + k ≤ b'.toNat + k') : Apart a n b k := by
  unfold Apart at *; omega

/-- `at`'s window below the frame. -/
theorem w328 (hp : P m) {s : MachineData} (hsp : rspOf s = F m) :
    (W 328 s).toNat = (rspOf m).toNat - (stack + 392) := by
  obtain ⟨-, g2, g3, -⟩ := geo hp
  unfold W
  rw [hsp, toNat_below (by rw [g2]; omega_only [g3]), g2]
  omega_only [g3]

/-- **`at`'s precondition at the call.** -/
theorem atPre (hp : P m) {s : MachineData} (hsp : rspOf s = F m) (hdi : reg s .rdi = MOf m) (hdf : s.df = m.df)
    (he : Eff m.dmem s.dmem (MOf m) (Xs m)) (hi : MemInv s.dmem (MOf m)) : ExecAt.Pre s := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hp
  have hW := w328 hp hsp
  have hM : ExecAt.MOf s = MOf m := hdi
  have b1 : (rspOf m).toNat - (stack + 4088) ≤ (W 328 s).toNat := by rw [hW]; omega_only [g3]
  have b2 : (W 328 s).toNat + (stack + 336) ≤ (rspOf m).toNat + 8 := by rw [hW]; omega_only [g3]
  have mWn := win_mapped hp he b1 b2
  have hmapm : Mapped m.dmem (W 328 s) (stack + 336) := fun j hj => win_map hp (win_of hp b1 b2 hj)
  have aWin : ∀ b ∈ memBlocks s.dmem (MOf m), b.2 ≠ 0 → Apart b.1 b.2 (W 328 s) (stack + 336) := fun b hb h0 =>
    blk_apart he hi hb h0 (by omega) hmapm mWn.2 fun j hj => win_notMem hp (win_of hp b1 b2 hj)
  have hal := hp.mc.al
  have c1 : (W (cStk - 8) m).toNat ≤ (W 328 s).toNat := by rw [hW, g1]; omega_only [g3]
  have c2 : (W 328 s).toNat + (stack + 336) ≤ (W (cStk - 8) m).toNat + (stack + cStk) := by
    rw [hW, g1, cStk_eq]; omega_only [g3]
  refine ⟨⟨by rw [hsp, g2]; omega_only [g3], mWn.1.mono (by omega_only []), mWn.2.mono (by omega_only []), ?_,
    by rw [hdf]; exact hp.mc.stk.df⟩, by rw [hsp, g2]; omega_only [g3, hal], ?_, by rw [hM]; exact hp.mc.hNw,
    by rw [hM]; exact hp.mc.hG, ?_, by rw [hM]; exact hi.pages, by rw [hM]; exact hi.used, fun hc => ?_,
    fun j hj => ?_⟩
  · exact (apart_symm (apart_sub (apart_symm (win_g hp)) c1 c2)).mono (by omega_only []) (Nat.le_refl _)
  · rw [hM]
    refine kept_of he hp.mc.hMap fun j hj ⟨b, hb, hin⟩ => ?_
    have hb0 : b.2 ≠ 0 := fun h0 => by unfold InRange at hin; omega
    exact inRange_both (hp.mc.hdr b hb hb0) (hp.mc.inv.own b hb hb0).2 hp.mc.hNw hin (inRange_self hp.mc.hNw hj)
  · rw [hM]; exact apart_sub hp.mc.hW c1 c2
  · rw [hM] at hc ⊢
    have h := aWin _ mem_arr (by show blkAt _ _ 24 ≠ 0; rw [blk_eq hc]; omega)
    have e : (vblk s.dmem (MOf m) 24).2 = capAt s.dmem (MOf m) * 24 := by
      show blkAt _ _ 24 = _; rw [blk_eq hc]
    rw [e] at h
    exact h
  · rw [hM] at hj ⊢
    exact aWin _ (mem_page hj) (show (1572864 : Nat) ≠ 0 by decide)

end

end X86.Pilot.Bump
