module

public import X86.Pilot.MlFoldInnerEnv

/-!
# `multilinear::fold`: a turn of the inner loop

Output element `p width + j` written; the inner head with `j + 1`, or at the row's end the outer head with `p + 1`,
or the return after the last pair.
-/

namespace X86.Pilot.MlFold

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Multilinear_fold

@[expose] public section

theorem cj_nat (w j : Nat) (hw : w < 2 ^ 64) (hj : j + 1 < 2 ^ 64) :
    CmpOp.apply .eq .W64 (-BitVec.ofNat 64 w) (BinOp.apply .sub .W64 (0 - BitVec.ofNat 64 j) (BitVec.ofNat 64 1)) =
      decide (w = j + 1) := by
  simp only [CmpOp.apply, low_W64, sub_eval]
  rw [BitVec.sub_sub, add_nat, show (0 : BitVec 64) - BitVec.ofNat 64 (j + 1) = -BitVec.ofNat 64 (j + 1) from
    BitVec.zero_sub _]
  by_cases h : w = j + 1
  · subst h
    simp
  · have hne : -BitVec.ofNat 64 w ≠ -BitVec.ofNat 64 (j + 1) := fun e => h (by
      have := congrArg BitVec.toNat (BitVec.neg_inj.mp e)
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hj] at this)
    simp [hne, h]

theorem lenS_val (a j : Nat) : BitVec.ofNat 64 a - ((0 - BitVec.ofNat 64 j) - BitVec.ofNat 64 1) =
    BitVec.ofNat 64 (a + (j + 1)) := by
  rw [BitVec.sub_sub, add_nat, show (0 : BitVec 64) - BitVec.ofNat 64 (j + 1) = -BitVec.ofNat 64 (j + 1) from
    BitVec.zero_sub _, BitVec.sub_neg, add_nat]

section
variable [AllocModel] [XHost]

/-- The bytes a turn writes: `len` in the frame and the output element. -/
def TurnW (m : MachineData) (blk : BitVec 64) (p j : Nat) (q : BitVec 64) : Prop :=
  InRange (B m + BitVec.ofNat 64 24) 8 q ∨ InRange (outA m blk p j) 16 q

theorem turn_frame {k : Nat} {m : MachineData} (hpre : Pre m) {blk : BitVec 64} {p j : Nat} {st : MachineState}
    (hH : IH k m blk p j st) {S : SState} {d : MachineData} (hm : Match (EI m st.data blk p j) S d)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hl : ∀ q ∈ lim, q = (0, 24, 32) ∨ q = (3, 0, 16)) :
    SameOutside st.data.dmem d.dmem (TurnW m blk p j) := by
  have hwf := wf_I hpre hH
  have hB : NoWrap (B m) 152 := hpre.stk.frame.2
  have hO : NoWrap (outA m blk p j) 16 := hwf.noWrap 3 _ _ rfl
  unfold NoWrap at hB hO
  refine (hm.sameOutside_within hwf hw).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => ?_
  rcases hl pr hpr with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    refine .inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr ?_)
    rw [toNat_add_ofNat _ _ (by omega)]
    dsimp only at h1 h2
    omega
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact .inr ((inRange_iff hO).mpr ⟨by dsimp only at h1; omega, by dsimp only at h2; omega⟩)

/-- What survives a turn's writes. -/
theorem turn_keep {k : Nat} {m : MachineData} (hpre : Pre m) {blk : BitVec 64} {p j : Nat} {st : MachineState}
    (hH : IH k m blk p j st) {d : MachineData} (hf : SameOutside st.data.dmem d.dmem (TurnW m blk p j))
    (hk : Kept st.data.dmem d.dmem) :
    Body m blk d ∧ Done m blk d.dmem (p * wOf m + j) ∧
      word d.dmem (B m + BitVec.ofNat 64 8) = BitVec.ofNat 64 (capOf m) ∧
      word d.dmem (B m + BitVec.ofNat 64 16) = blk ∧
      word d.dmem (B m + BitVec.ofNat 64 48) = BitVec.ofNat 64 (32 * wOf m) := by
  have hs := hpre.stk
  have hwf := wf_I hpre hH
  obtain ⟨b1, b2⟩ := bounds m hH.lp.lt
  obtain ⟨e1, e2, e3⟩ := mulX (wOf m) p
  have hj := hH.jlt
  obtain ⟨hL, hHi, hO⟩ := places hpre hH
  have hc := cap_pos hpre hH.lp.lt
  obtain ⟨-, -, hF, -⟩ := hH.body.heap.h1 hc
  have f0 := hF.1
  have fB := AllocZeroed.fresh_apart hF (by omega) hs.frame.1 (by decide) hs.frame.2
  have hB : NoWrap (B m) 152 := hs.frame.2
  unfold NoWrap at f0 hB
  unfold Apart at fB
  have hBn : (B m).toNat + 152 ≤ 2 ^ 64 := hB
  have fB' : blk.toNat + 16 * capOf m ≤ (B m).toNat ∨ (B m).toNat + 152 ≤ blk.toNat := fB
  have hout : ∀ i, i < 8 → ∀ o, o + 8 ≤ 152 → (o + 8 ≤ 24 ∨ 32 ≤ o) →
      ¬TurnW m blk p j (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
    intro i hi o ho ho'
    rw [BitVec.add_assoc, add_nat]
    intro hx
    rcases hx with hx | hx
    · revert hx
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
        toNat_add_ofNat _ _ (by omega)]
      omega
    · revert hx
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
  refine ⟨Body.step hs hH.body hf (fun q hq => ?_) hk, hH.done.keep hf fun i hi hx => ?_,
    (hf.word (hout · · 8 (by decide) (by decide))).trans (hH.vec (8, BitVec.ofNat 64 (capOf m)) (by simp)),
    (hf.word (hout · · 16 (by decide) (by decide))).trans (hH.vec (16, blk) (by simp)),
    (hf.word (hout · · 48 (by decide) (by decide))).trans hH.lp.w48⟩
  · rcases hq with hq | hq
    · exact .inl (hq.widen0 (by decide) (hs.frame.2.mono (by omega)))
    · refine .inr (InRange.widen0 (o := 16 * (p * wOf m + j)) hq (by omega) hF.1)
  · rcases hx with hx | hx
    · revert hx
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
        toNat_add_ofNat _ _ (by omega)]
      omega
    · revert hx
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
      omega

end

end

end X86.Pilot.MlFold
