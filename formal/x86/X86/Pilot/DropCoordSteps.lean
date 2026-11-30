module

public import X86.Pilot.DropCoordKit

/-!
# The drop glue of `Vec<Coord>`: the steps

The branch conditions read back (`len_eval`, `cap_eval`, `tag_eval`, `cnt_eval`), the child's precondition at the
recursive call (`child_pre`), what the call leaves (`after_call`), and the walks: the entry (`entry`), the head
(`head`, the recursive call's contract assumed), after an element (`bstep`), the exit (`xstep`).
-/

namespace X86.Pilot.DropCoord

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall X86.Code.F.Ptr_drop_glue_177f19e7

@[expose] public section

section
variable [AllocModel] {N : Nat} {m : MachineData}

/-! ## Conditions -/

omit [AllocModel] in
theorem len_eval [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} (hR : R[0]? = some (selfOf m, 24)) (hsm : Mapped d.dmem (selfOf m) 24)
    (hs : SameB m.dmem d.dmem (selfOf m) 24) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 16 8) (.load 0 16 8)) (.lit 0)).eval (Env.ofMachine d R vars ret) =
      decide (ln m = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Env.ofMachine d R vars ret).load 0 16 8)
    ((Env.ofMachine d R vars ret).load 0 16 8)) (BitVec.ofNat 64 0) = _
  rw [load_eq hR hsm (by decide), word_congr (same_off hs (o := 16) (by omega))]
  unfold ln lenOf
  generalize word m.dmem (selfOf m + BitVec.ofNat 64 16) = x
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq (by rw [h]; rfl)⟩

omit [AllocModel] in
theorem cap_eval [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} (hR : R[0]? = some (selfOf m, 24)) (hsm : Mapped d.dmem (selfOf m) 24)
    (hs : SameB m.dmem d.dmem (selfOf m) 24) :
    (SBool.cmp .eq .W64 (.load 0 0 8) (.lit 0)).eval (Env.ofMachine d R vars ret) =
      decide (capOf m.dmem (selfOf m) = 0) := by
  show CmpOp.apply .eq .W64 ((Env.ofMachine d R vars ret).load 0 0 8) (BitVec.ofNat 64 0) = _
  rw [load_eq hR hsm (by decide), BitVec.add_zero, word_congr fun i hi => hs i (by omega)]
  unfold capOf
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact Iff.rfl

omit [AllocModel] in
theorem tag_eval [Labels] {d : MachineData} {i : Nat} {vars : Nat → BitVec 64} {ret : BitVec 64}
    (hem : Mapped d.dmem (el m i) 32) (hs : SameB m.dmem d.dmem (el m i) 32) :
    (SBool.cmp .ult .W32 (.load 2 0 4) (.lit 6)).eval (Env.ofMachine d (R2 m i) vars ret) = small m.dmem (el m i) := by
  show CmpOp.apply .ult .W32 ((Env.ofMachine d (R2 m i) vars ret).load 2 0 4) (BitVec.ofNat 64 6) = _
  rw [load_eqN (r := 2) rfl hem (by decide), BitVec.add_zero, wordN_congr fun j hj => hs j (by omega)]
  rfl

omit [AllocModel] in
theorem cnt_eval [Labels] {E : Env} {i : Nat} (hr : E.regs .r12 = BitVec.ofNat 64 (ln m - i))
    (hi : i < ln m) (hL : ln m < 2 ^ 64) :
    (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .r12) (.lit 1)) (.lit 0))).eval E = !decide (i + 1 = ln m) := by
  show (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (E.regs .r12) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = _
  rw [hr]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  have h1 : BitVec.ofNat 64 (ln m - i) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (ln m - (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [h1]
  by_cases h : i + 1 = ln m
  · simp [h]
  · have : BitVec.ofNat 64 (ln m - (i + 1)) ≠ 0 := by
      intro h'
      have h2 : (BitVec.ofNat 64 (ln m - (i + 1))).toNat = 0 := by rw [h']; rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2
      omega
    simpa [h] using this

omit [AllocModel] in
theorem ln_lt : ln m < 2 ^ 64 := (word m.dmem (selfOf m + BitVec.ofNat 64 16)).isLt

/-! ## The recursive call -/

theorem WK {d : MachineData} (hr : rspOf d = F m) : W N d = W (N + 1) m := by
  unfold W F at *
  rw [hr, BitVec.sub_sub, ← BitVec.ofNat_add, show 48 + K N = K (N + 1) by unfold K; omega]

/-- **The child's precondition** at the recursive call on element `i`'s vector. -/
theorem child_pre (hpre : Pre (N + 1) m) {d : MachineData} (hc : Com m d) {i : Nat}
    (he : Eff m d (ks N m i) (W (N + 1) m) (K (N + 1))) (hi : i < ln m) (hsi : small m.dmem (el m i) = false)
    (hrsp : rspOf d = F m) (hrdi : reg d .rdi = kidOf (el m i)) (hdf : d.df = false) :
    Pre N d ∧ blkM N d = kd N m i := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  obtain ⟨b0, b1, b2, b3, b4, bm, -, -⟩ := bufN hpre (by omega)
  have hkn := kid_nat b0 b1 hi
  have hg : Good N m.dmem (kidOf (el m i)) := (hpre.good : _ ∧ _ ∧ _).2.2 i hi hsi
  have hsd : selfOf d = kidOf (el m i) := hrdi
  have hS : SameB m.dmem d.dmem (kidOf (el m i)) 24 := same_off (el_same hc hi) (o := 8) (by omega)
  have hbs : ∀ b ∈ ks N m i, b ∈ blkM (N + 1) m := fun b hb => ks_sub (Nat.le_of_lt hi) hb
  have hkb : ∀ b ∈ blk N m.dmem (kidOf (el m i)), b ∈ kd N m i := fun b hb => mem_kid hsi hb
  have hown : ∀ b ∈ blk N m.dmem (kidOf (el m i)),
      live d.dmem b.1 = some b.2 ∧ Mapped d.dmem b.1 b.2 ∧ SameB m.dmem d.dmem b.1 b.2 := fun b hb =>
    own_at hpre he hbs (kd_sub hi (hkb b hb)) fun b' hb' => kd_dist hpre hi hb' (hkb b hb)
  obtain ⟨hg', hbl⟩ := congr N hg hS fun b hb => ⟨(hown b hb).2.2,
    (hown b hb).1.trans (hpre.own b (kd_sub hi (hkb b hb))).2.1.symm⟩
  have hbk : blk N m.dmem (kidOf (el m i)) = kd N m i := (kid_big hsi).symm
  have hblk : blkM N d = kd N m i := by unfold blkM; rw [hsd, hbl, hbk]
  have hWK := WK (N := N) hrsp
  have w0 := hpre.wNw; have wg := hpre.wG; have hsp := hpre.sp
  unfold NoWrap at w0; unfold Apart at b4 wg
  have hKs : K (N + 1) = K N + 48 := by unfold K; omega
  refine ⟨⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdf, hsd ▸ hg', fun b hb => ?_, ?_⟩, hblk⟩
  · rw [hsd, hS j hj]
    show (m.dmem.get? (pt m + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 8 + BitVec.ofNat 64 j)).isSome
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact bm _ (by omega)
  · rw [hsd]; unfold NoWrap; omega
  · rw [hrsp]; omega
  · rw [hWK]; exact (wmap hpre he hbs).mono (by omega)
  · rw [hWK]; exact hpre.wNw.mono (by omega)
  · rw [hWK]; exact hpre.wG.mono (by omega) (Nat.le_refl _)
  · rw [hsd, hWK]; unfold Apart; omega
  · rw [hsd]; unfold Apart; omega
  · rw [hblk] at hb
    have hb' := kd_sub hi hb
    obtain ⟨h0, -, -, hn, hgb, hw, -⟩ := hpre.own b hb'
    obtain ⟨hl, hmp, -⟩ := own_at hpre he hbs hb' fun b' hb'' => kd_dist hpre hi hb'' hb
    obtain ⟨-, hap⟩ := buf_dist hpre (by omega) (mem_kids hi hb)
    unfold Apart at hap
    refine ⟨h0, hl, hmp, hn, hgb, hWK ▸ hw.mono (Nat.le_refl _) (by omega), ?_⟩
    rw [hsd]; unfold Apart; omega
  · rw [hblk]; exact kd_pw hpre hi

/-- Bytes in the stack range above a callee's part: not freed, not the registry, not the callee's stack. -/
theorem notIn_top (hpre : Pre (N + 1) m) {bs : List (BitVec 64 × Nat)} (hbs : ∀ b ∈ bs, b ∈ blkM (N + 1) m)
    {a : BitVec 64} {n : Nat} (h1 : (W (N + 1) m).toNat + K N ≤ a.toNat)
    (h2 : a.toNat + n ≤ (W (N + 1) m).toNat + (K (N + 1) + 8)) {j : Nat} (hj : j < n) :
    ¬((∃ b ∈ bs, InRange b.1 b.2 (a + BitVec.ofNat 64 j)) ∨ InRange base size (a + BitVec.ofNat 64 j) ∨
      InRange (W (N + 1) m) (K N) (a + BitVec.ofNat 64 j)) := by
  have w0 := hpre.wNw; have wg := hpre.wG; have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at w0 b0; unfold Apart at wg
  rintro (⟨b, hbm, h⟩ | h | h)
  · obtain ⟨-, -, -, hn, -, hw, -⟩ := hpre.own b (hbs b hbm)
    unfold NoWrap at hn; unfold Apart at hw
    revert h; range_omega
  · revert h; range_omega
  · revert h; range_omega

/-- Bytes apart from the blocks, the registry and the stack range: none of them. -/
theorem notIn_apart {bs : List (BitVec 64 × Nat)} {WB : BitVec 64} {WN : Nat} {a : BitVec 64} {n : Nat}
    (hn : NoWrap a n) (hb : ∀ b ∈ bs, NoWrap b.1 b.2 ∧ Apart a n b.1 b.2) (hg : Apart a n base size)
    (hw : NoWrap WB WN) (hW : Apart a n WB WN) {j : Nat} (hj : j < n) :
    ¬((∃ b ∈ bs, InRange b.1 b.2 (a + BitVec.ofNat 64 j)) ∨ InRange base size (a + BitVec.ofNat 64 j) ∨
      InRange WB WN (a + BitVec.ofNat 64 j)) := by
  rintro (h | h | h)
  · exact notIn_any hn hb hj h
  · exact notIn_of_apart hg hn base_nw hj h
  · exact notIn_of_apart hW hn hw hj h

/-- **After the recursive call** on element `i`'s vector: the point's facts, element `i`'s blocks freed. -/
theorem after_call (hpre : Pre (N + 1) m) {d d2 : MachineData} (hc : Com m d) {i : Nat}
    (he : Eff m d (ks N m i) (W (N + 1) m) (K (N + 1))) (hi : i < ln m)
    (hq : Eff d d2 (kd N m i) (W (N + 1) m) (K N)) (hcs : ∀ r, calleeSaved r = true → reg d2 r = reg d r) :
    Com m d2 ∧ Eff m d2 (ks N m (i + 1)) (W (N + 1) m) (K (N + 1)) := by
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre
  obtain ⟨b0, b1, b2, b3, b4, -, -, -⟩ := bufN hpre (by omega)
  have hsp := hpre.sp; have w0 := hpre.wNw; have s0 := hpre.sNw
  have hKs : K (N + 1) = K N + 48 := by unfold K; omega
  have hkb : ∀ b ∈ kd N m i, b ∈ blkM (N + 1) m := fun b hb => kd_sub hi hb
  have hs := hq.2.2.1
  have hwN : NoWrap (W (N + 1) m) (K N) := hpre.wNw.mono (by omega)
  refine ⟨⟨(hcs _ rfl).trans hc.r14, (hcs _ rfl).trans hc.rbx, (hcs _ rfl).trans hc.rbp, (hcs _ rfl).trans hc.r13,
    fun q hq' => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := saves_off q hq'
    have ha : (F m + BitVec.ofNat 64 q.2).toNat = (F m).toNat + q.2 := toNat_add_ofNat _ _ (by omega)
    rw [hs.word fun j hj => notIn_top hpre hkb (by rw [ha]; omega) (by rw [ha]; omega) hj]
    exact hc.sv q hq'
  · rw [hs _ (notIn_top hpre hkb (by omega) (by omega) hj)]; exact hc.ret j hj
  · rw [hs _ (notIn_apart hpre.sNw (fun b hb => ⟨(hpre.own b (hkb b hb)).2.2.2.1,
      (hpre.own b (hkb b hb)).2.2.2.2.2.2.symm⟩) hpre.sG hwN (hpre.sW.mono (Nat.le_refl _) (by omega)) hj)]
    exact hc.self j hj
  · have hbn : NoWrap (pt m) (32 * ln m) := by unfold NoWrap; omega
    rw [hs _ (notIn_apart hbn (fun b hb => ⟨(hpre.own b (hkb b hb)).2.2.2.1,
      ((buf_dist hpre (by omega) (mem_kids hi hb)).2.mono (Nat.le_refl _) b1).symm⟩)
      (b4.mono b1 (Nat.le_refl _)) hwN (by unfold Apart; omega) hj)]
    exact hc.elems j hj
  · rw [show ks N m (i + 1) = ks N m i ++ kd N m i from kids_succ _ _ _ _]
    refine he.trans (hq.widen fun q h => InRange.mono h (by omega)) (hpre.wNw.mono (by omega)) (fun b hb => ?_)
      fun b hb b' hb' => ?_
    · obtain ⟨-, -, -, hn, hg, hw, -⟩ := hpre.own b (ks_sub (Nat.le_of_lt hi) hb)
      exact ⟨hn, hg, hw.mono (Nat.le_refl _) (by omega)⟩
    · obtain ⟨h1, h2⟩ := kd_dist hpre hi hb hb'
      exact ⟨h1, (hpre.own b' (hkb b' hb')).2.2.2.1, h2⟩

end

end

end X86.Pilot.DropCoord
