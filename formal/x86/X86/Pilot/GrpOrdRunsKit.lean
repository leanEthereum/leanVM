module

public import X86.Pilot.GrpOrdTurn

/-!
# `child::group_order`: what a step of the runs' loop keeps

`RW`: the bytes a step of the runs' loop may write (`len` in the frame, `runs`' block, the stack below the frame).
`MemR.keep`: `MemR`, the frame's other words and `order`'s entries through such writes. `lowMerge`, `cl_eval`: the
loop's flag in CL. `ovf_eval`: the capacity check on `16 groups` passes.
-/

namespace X86.Pilot.GrpOrd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

theorem lowMerge (y b : BitVec 64) : low .W8 (BinOp.apply .merge .W8 y b) = low .W8 b := by
  simp only [BinOp.apply, low, BitVec.replaceLow, Width.bits]
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth]
  rw [show (y.drop 8).append (BitVec.setWidth 8 b) = (y.drop 8) ++ (BitVec.setWidth 8 b) from rfl,
    BitVec.getLsbD_append]
  simp [hi, show i < 64 by omega]

/-- The flag's test, from CL. -/
theorem cl_eval [Labels] (E : Env) {i : Nat} (h : low .W8 (E.regs .rcx) = BitVec.ofNat 8 (if i = 0 then 0 else 1)) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rcx) (.lit 1)) (.lit 0)).eval E = decide (i = 0) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits] at h ⊢
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), h]
  by_cases hi : i = 0 <;> simp [hi] <;> decide

/-- The capacity check on `16 groups`, as the binary computes it. -/
def ovfC : SBool :=
  .cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.lit 9223372036854775800) (.ite (.and (.not (.cmp .ult .W64
    (.bin .shl .W64 (.reg .r8) (.lit 4)) (.lit 9223372036854775800))) (.not (.cmp .eq .W64 (.bin .shl .W64 (.reg .r8)
    (.lit 4)) (.lit 9223372036854775800)))) (.lit 1) (.lit 0))) (.bin .merge .W8 (.bin .shr .W64 (.reg .r8) (.lit 60))
    (.ite (.not (.cmp .eq .W64 (.bin .shr .W64 (.reg .r8) (.lit 60)) (.lit 0))) (.lit 1) (.lit 0)))) (.lit 0)

theorem shl4 {g : Nat} (hg : 16 * g < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 g) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * g) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := g) (show g < 2 ^ 64 by omega_only [hg]), show g * 2 ^ 4 = 16 * g by omega_only []]

theorem shr60 {g : Nat} (hg : 16 * g < 2 ^ 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 g) (BitVec.ofNat 64 60) = 0 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 60) = 60 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [show (BitVec.ofNat 64 g).ushiftRight 60 = BitVec.ofNat 64 g >>> 60 from rfl, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := g) (show g < 2 ^ 64 by omega_only [hg]),
    Nat.div_eq_of_lt (by omega_only [hg])]
  rfl

/-- **The check passes** for `16 groups ≤ isize::MAX - 7`. -/
theorem ovf_eval [Labels] (E : Env) {g : Nat} (hr : E.regs .r8 = BitVec.ofNat 64 g)
    (hg : 16 * g ≤ 9223372036854775800) : ovfC.eval E = true := by
  have h1 : 16 * g < 2 ^ 64 := by omega_only [hg]
  have hc : (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 (16 * g)) (BitVec.ofNat 64 9223372036854775800) &&
      !CmpOp.apply .eq .W64 (BitVec.ofNat 64 (16 * g)) (BitVec.ofNat 64 9223372036854775800)) = false := by
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Width.bits, Nat.reducePow, Nat.reduceMod]
    rw [Nat.mod_eq_of_lt h1]
    by_cases hlt : 16 * g < 9223372036854775800
    · simp [hlt]
    · have he : 16 * g = 9223372036854775800 := by omega_only [hg, hlt]
      simp [he]
  simp only [ovfC, SBool.eval, Sym.eval, hr, shl4 h1, shr60 h1, hc]
  decide

section
variable [AllocModel] [XHostV]

/-- The bytes a step of the runs' loop may write: `len` at 48 in the frame, `runs`' block, the stack below the
frame and a callee's return slot. -/
def RW (m : MachineData) (rb q : BitVec 64) : Prop :=
  InRange (B m + BitVec.ofNat 64 48) 8 q ∨ InRange rb (16 * gN m) q ∨ InRange (W m) (stack + 128) q

theorem W_B {m : MachineData} (h : Pre m) : (W m).toNat + (stack + 120) = (B m).toNat + 8 := by
  have g := h.geo
  have := g.w
  have := g.b
  have := g.lo
  omega_only [g.w, g.b, g.lo]

/-- **`MemR` through a step of the runs' loop**, with the frame's other words and `order`'s bytes. -/
theorem MemR.keep {m : MachineData} (h : Pre m) {ob rb : BitVec 64} {d d' : MachineData} (hM : MemR m ob rb d)
    {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X) (hX : ∀ q, X q → RW m rb q)
    (hdf : d'.df = d.df) (hk : Kept d.dmem d'.dmem) :
    MemR m ob rb d' ∧ (∀ o, 16 ≤ o → o + 8 ≤ 160 → (o + 8 ≤ 48 ∨ 56 ≤ o) →
      word d'.dmem (B m + BitVec.ofNat 64 o) = word d.dmem (B m + BitVec.ofNat 64 o)) ∧
      (nOf m ≠ 0 → ∀ j < 24 * nOf m, d'.dmem.get? (ob + BitVec.ofNat 64 j) = d.dmem.get? (ob + BitVec.ofNat 64 j)) := by
  have bnw := base_nw (self := ‹AllocModel›)
  have wb := W_B h
  have fn := h.frame.2.1
  have hwn := h.wNw
  unfold NoWrap at fn hwn
  -- `runs`' block, empty or apart from the frame and `order`'s
  have rbF : ∀ q, InRange rb (16 * gN m) q → m.dmem.get? q = none ∧ (nOf m ≠ 0 → ¬InRange ob (24 * nOf m) q) := by
    intro q hq
    by_cases hg : gN m = 0
    · rw [hg] at hq; unfold InRange at hq; omega
    · obtain ⟨-, hF, -, hA⟩ := hM.blk.nz hg
      refine ⟨fresh_none hF hq, fun hn hx => ?_⟩
      obtain ⟨-, hF', -⟩ := hM.blk.onz hn
      have a := hA hn
      have p1 := hF.1
      have p2 := hF'.1
      unfold Apart at a
      unfold NoWrap at p1 p2
      rw [inRange_iff p1] at hq
      rw [inRange_iff p2] at hx
      omega_only [a, hq, hx]
  have notFr : ∀ o, 16 ≤ o → o + 8 ≤ 160 → (o + 8 ≤ 48 ∨ 56 ≤ o) → ∀ j < 8, ¬RW m rb (B m + BitVec.ofNat 64 o +
      BitVec.ofNat 64 j) := by
    intro o h8 ho ho' j hj hx
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · rw [fr_in h (by decide) (by decide) (by omega)] at hx; omega
    · have h1 := (rbF _ hx).1
      have h2 := h.frame.1 (o + j) (by omega)
      rw [h1] at h2
      exact absurd h2 (by decide)
    · rw [inRange_iff (by omega_only [hwn]), toNat_add_ofNat _ _ (by omega_only [fn, ho, hj])] at hx
      omega_only [hx, wb, h8]
  have hw : ∀ o, 16 ≤ o → o + 8 ≤ 160 → (o + 8 ≤ 48 ∨ 56 ≤ o) →
      word d'.dmem (B m + BitVec.ofNat 64 o) = word d.dmem (B m + BitVec.ofNat 64 o) :=
    fun o h8 ho ho' => hf.word fun j hj hx => notFr o h8 ho ho' j hj (hX _ hx)
  have inWW : ∀ q, InRange (W m) (stack + 128) q → InRange (W m) (stack + 264) q := fun q hq => by
    rw [inRange_iff (by omega_only [hwn])] at hq
    exact (inRange_iff (by omega_only [hwn])).mpr (by omega_only [hq])
  have hl : ∀ q, live d'.dmem q = live d.dmem q := live_eq hf fun i hi hx => by
    rcases hX _ hx with hx | hx | hx
    · exact not_inRange_of_apart (h.wG.symm.mono (Nat.le_refl _) (by omega_only [])) bnw
        (h.wNw.mono (by omega_only [])) hi (inW h (lo := 48) (hi := 56) (by decide) (by decide) hx)
    · by_cases hg : gN m = 0
      · rw [hg] at hx; unfold InRange at hx; omega
      · obtain ⟨-, hF, -, -⟩ := hM.blk.nz hg
        exact not_inRange_of_apart hF.2.2.2.symm bnw hF.1 hi hx
    · exact not_inRange_of_apart (h.wG.symm.mono (Nat.le_refl _) (by omega_only [])) bnw
        (h.wNw.mono (by omega_only [])) hi (inWW _ hx)
  obtain ⟨z, nz, lv, o8, onz⟩ := hM.blk
  refine ⟨⟨⟨z, fun hg => ?_, fun q h1 h2 => (hl q).trans (lv q h1 h2), o8, fun hn => ?_⟩,
    (hM.f.trans hf).mono fun q hq => ?_, hM.cf.keep hf (fun p hp j hj hx => ?_) hdf hk, fun p hp => ?_⟩,
    hw, fun hn j hj => hf _ fun hx => ?_⟩
  · obtain ⟨r0, hF, hlv, hA⟩ := nz hg
    exact ⟨r0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk, hF.2.2.2⟩, by rw [hl]; exact hlv, hA⟩
  · obtain ⟨o0, hF, hlv⟩ := onz hn
    exact ⟨o0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk, hF.2.2.2⟩, by rw [hl]; exact hlv⟩
  · rcases hq with hq | hq
    · exact hq
    · rcases hX q hq with hx | hx | hx
      · exact .inr (.inl (inW h (lo := 48) (hi := 56) (by decide) (by decide) hx))
      · exact .inr (.inr (rbF _ hx).1)
      · exact .inr (.inl (inWW _ hx))
  · have ho := ws_off hp
    exact notFr p.1 (by omega) (by omega) (by omega) j hj (hX _ hx)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (hw 16 (by decide) (by decide) (by decide)).trans (hM.vec (16, _) (by simp))
    · exact (hw 24 (by decide) (by decide) (by decide)).trans (hM.vec (24, _) (by simp))
    · exact (hw 32 (by decide) (by decide) (by decide)).trans (hM.vec (32, _) (by simp))
    · exact (hw 40 (by decide) (by decide) (by decide)).trans (hM.vec (40, _) (by simp))
  · obtain ⟨-, hF, -⟩ := onz hn
    rcases hX _ hx with hx | hx | hx
    · have a := ob_apart h hF hn
      have p := hF.1
      unfold Apart at a
      unfold NoWrap at p
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [fn])]; omega_only [fn]),
        toNat_add_ofNat _ _ (by omega_only [fn]), toNat_add_ofNat _ _ (by omega_only [p, hj])] at hx
      omega_only [hx, a, hj]
    · exact (rbF _ hx).2 hn ((inRange_iff hF.1).mpr (by
        have p := hF.1
        unfold NoWrap at p
        rw [toNat_add_ofNat _ _ (by omega_only [p, hj])]; omega_only [hj]))
    · have a := AllocZeroed.fresh_apart hF (by omega) h.wMap (by omega) h.wNw
      exact not_inRange_of_apart (a.mono (Nat.le_refl _) (by omega)) hF.1 (h.wNw.mono (by omega)) hj hx

end

end

end X86.Pilot.GrpOrd
