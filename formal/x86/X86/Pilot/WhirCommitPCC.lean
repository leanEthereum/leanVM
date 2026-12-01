module

public import X86.Pilot.WhirCommitPCFrame
public import X86.Pilot.WhirCommitA1
public import X86.Pilot.WhirCommitSpec
public import X86.Pilot.WhirCommitWalks
public meta import X86.Code.F.Whir_commit_words_41efdcb8
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: the end of a step of `standard`'s outer loop

`pcClose`: from `.LWhir_commit_words_41efdcb8_12` (`A187 i`), `v187` counts the step: the next head (`T120 (i + 1)`), or after
the last step `encode`'s division (`D206`, the transform moved to `G + 112`, `n_lanes`, `lane_major`, the
message's length and `n_lanes` in RAX, RSI).
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words_41efdcb8 X86.Pilot.WhirCommitPCWalks

@[expose] public section


/-- A frame word kept by a walk writing only region-0 ranges off it. -/
theorem fw_lim {m : MachineData} {d d' : DataMem} (hBn : NoWrap (B0 m) 1168) {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d'
      (fun q => ∃ p ∈ lim, (B0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + p.2.2))
    {o : Nat} (ho : o + 8 ≤ 1152)
    (hav : lim.all (fun p => decide (p.2.2 ≤ o + 16) || decide (o + 24 ≤ p.2.1)) = true) :
    fw m d' o = fw m d o :=
  fw_keep hf fun j hj ⟨p, hp, h1, h2⟩ => by
    rw [frame_word_nat hBn ho hj] at h1 h2
    have := List.all_eq_true.mp hav p hp
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    omega

theorem sub1_eval [Labels] (E : Env) (r : Reg64) :
    (Sym.bin .sub .W64 (.reg r) (.lit 1)).eval E = E.regs r - BitVec.ofNat 64 1 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem add8_eval [Labels] (E : Env) (r : Reg64) :
    (Sym.bin .add .W64 (.lit 8) (.reg r)).eval E = BitVec.ofNat 64 8 + E.regs r := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem sub_sub1 (a : BitVec 64) (n : Nat) :
    a - BitVec.ofNat 64 n - BitVec.ofNat 64 1 = a - BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := a.isLt
  omega

theorem ofNat_sub1 {n : Nat} (h1 : 1 ≤ n) (_h : n < 2 ^ 64) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 1 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem byte_trunc (y : BitVec 64) : byteOf (UnOp.apply .trunc .W8 y) 0 = byteOf y 0 := by
  simp only [UnOp.apply, ext, low, byteOf, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat', BitVec.toNat_setWidth, Width.bits]
  omega

/-- The byte `lane_major`'s copy takes. -/
theorem byte_lm [Labels] (E : Env) (x : BitVec 64) :
    byteOf (UnOp.apply .trunc .W8 (BinOp.apply .merge .W8 x (UnOp.apply .trunc .W8 ((Sym.load 0 1160 1).eval E)))) 0
      = (E.mem0.get? (E.base 0 + BitVec.ofNat 64 1160)).getD 0 := by
  have e1 := byte_trunc
  rw [e1, BinOp.apply, byteOf_merge_lo _ _ _ (by decide), e1]
  have hl : E.load 0 1160 1 = BitVec.ofNat 64 ((E.mem0.get? (E.base 0 + BitVec.ofNat 64 1160)).getD 0).toNat := by
    show BitVec.ofInt 64 (Int.ofBytes [(E.mem0.get? (E.base 0 + BitVec.ofNat 64 (1160 + 0))).getD 0]) = _
    rw [ofBytes_natCast, BitVec.ofInt_natCast, Nat.add_zero]
    show BitVec.ofNat 64 (Nat.ofBytes [] * 256 + _) = _
    rw [show Nat.ofBytes [] = 0 from rfl, Nat.zero_mul, Nat.zero_add]
  show byteOf (E.load 0 1160 1) 0 = _
  rw [hl]
  apply UInt8.toNat_inj.mp
  simp only [byteOf, Nat.mul_zero, Nat.pow_zero, Nat.div_one, UInt8.toNat_ofNat', BitVec.toNat_ofNat]
  have := ((E.mem0.get? (E.base 0 + BitVec.ofNat 64 1160)).getD 0).toNat_lt
  omega

section
variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
theorem fwB (m : MachineData) (d : DataMem) (o : Nat) : fw m d o = word d (B0 m + BitVec.ofNat 64 (o + 16)) := by
  unfold fw; rw [G_off]

/-- `lane_major`'s byte above the return address: data memory, as at the entry. -/
theorem lmByte {SX : Nat} {m : MachineData} (hpre : Pre SX m) (hSX : 296 ≤ SX) {d : DataMem}
    (hfr : SameOutside m.dmem d (Xf SX m)) :
    B0 m + BitVec.ofNat 64 1160 = rspOf m + BitVec.ofNat 64 16 ∧
      d.get? (rspOf m + BitVec.ofNat 64 16) = m.dmem.get? (rspOf m + BitVec.ofNat 64 16) ∧
      (m.dmem.get? (rspOf m + BitVec.ofNat 64 16)).isSome := by
  have g := geo hpre (by omega)
  have e1 : B0 m + BitVec.ofNat 64 1160 = rspOf m + BitVec.ofNat 64 16 := by unfold B0; bv_omega
  have hq : (rspOf m + BitVec.ofNat 64 16).toNat = (rspOf m).toNat + 16 :=
    toNat_add_ofNat _ _ (by omega_only [g.w0, g.hW, g.sp])
  have e2 : W SX m + BitVec.ofNat 64 (SX + 1144) = rspOf m + BitVec.ofNat 64 16 := by
    apply BitVec.eq_of_toNat_eq
    rw [hq, toNat_add_ofNat _ _ (by omega_only [g.w0, g.hW, g.sp]), g.hW]
    omega_only [g.sp]
  have hs : (m.dmem.get? (rspOf m + BitVec.ofNat 64 16)).isSome := by
    rw [← e2]; exact hpre.wMap _ (by omega)
  refine ⟨e1, hfr _ fun hx => ?_, hs⟩
  rcases hx with hx | hx | hx
  · rw [inW hpre (by omega), hq] at hx
    omega_only [hx, g.hW, g.sp]
  · rw [inRange_iff g.b0, hq] at hx
    omega_only [hx, g.wG, g.hW, g.sp, g.w0]
  · rw [hx] at hs; exact absurd hs (by decide)

end

end

end X86.Pilot.WhirCommit
