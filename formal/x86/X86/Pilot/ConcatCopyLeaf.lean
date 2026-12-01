module

public import X86.Pilot.ConcatCopy

/-!
# `concat`: `memcpy` of a nonempty slice

From the copy loop's call leaf with slice `j` nonempty: `memcpy`'s precondition (the destination the block's part from
`16 pre j`, apart from the slice and the red zone), its contract, and the state it returns (`AtC`): the block holds
`concat` of `j + 1` slices.
-/

namespace X86.Pilot.Concat

open X86.Sym X86.Code.F.Concat_3cd5b863 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ConcatWalks X86.Cfg

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **The copy of slice `j`.** -/
theorem leafCopy {k : Nat} (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {m : MachineData}
    (hpre : Pre m) {b : BitVec 64} {j : Nat} {st st1 : MachineState} (hL : AtL k m b j st)
    (hwf : (EL k m j st.data).WF) (hm1 : Match (EL k m j st.data) wL.S1 st1.data)
    (hpc : Stop.Ok (EL k m j st.data) k st1 (.call "memcpy" 68)) (hl : lenAt m.dmem (srcOf m) j ≠ 0) :
    Eventually (stepX) (AtC k m b j) st1 := by
  ok_split wL_ok with kl bx dx si di sp r13 ww kl2 sp2 r132 ww2
  have hj := hL.jl
  have hs := hpre.stk
  have hRn := hs.frame.2
  obtain ⟨hR, hW, hsp, hWn, ha, htot⟩ := hpre.nums
  have hzl := hpre.zLo
  have hZ : (Zc m).toNat = (rspOf m).toNat - 136 := toNat_below hzl
  have hpm := pre_mono m.dmem (srcOf m) (show j + 1 ≤ nOf m by omega)
  have hpj : pre m.dmem (srcOf m) j + lenAt m.dmem (srcOf m) j ≤ T m := hpm
  have hT0 : T m ≠ 0 := by omega
  obtain ⟨-, -, hF, -⟩ := hL.blk.nz hT0
  have hsl := hpre.sl j hj hl
  have hAm : Mapped st.data.dmem (srcOf m + BitVec.ofNat 64 (16 * j)) 16 :=
    (hpre.aMap.shift (by omega)).of_kept hL.cf.kept
  have hlen : (EL k m j st.data).load 1 8 8 = lenWord m.dmem (srcOf m) j := by
    rw [load_eq (r := 1) rfl hAm (by decide), ref_word hpre hL.blk hj hL.fr (o := 8) (by decide)]
    rfl
  have hptr : (EL k m j st.data).load 1 0 8 = ptrAt m.dmem (srcOf m) j := by
    rw [load_eq (r := 1) rfl hAm (by decide), ref_word hpre hL.blk hj hL.fr (o := 0) (by decide)]
    rfl
  have hk1 : Kept m.dmem st1.data.dmem := hL.cf.kept.trans (hm1.kept hwf)
  have hlt : 16 * lenAt m.dmem (srcOf m) j < 2 ^ 64 := by unfold T at htot hpj; omega
  have hpl : 16 * pre m.dmem (srcOf m) j < 2 ^ 64 := by unfold T at htot hpj; omega
  have hdst : st1.data.regs.get64 .rdi = b + BitVec.ofNat 64 (16 * pre m.dmem (srcOf m) j) := by
    rw [reg_of hm1 di]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rax)
      (BinOp.apply .shl .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 4)) = _
    rw [hL.rax, hL.rbp, shl4_eq, lt64 (by omega)]
    rfl
  have hsrc : st1.data.regs.get64 .rsi = ptrAt m.dmem (srcOf m) j := (reg_of hm1 si).trans hptr
  have hn16 : (st1.data.regs.get64 .rdx).toNat = 16 * lenAt m.dmem (srcOf m) j := by
    rw [reg_of hm1 dx]
    show (BinOp.apply .shl .W64 ((EL k m j st.data).load 1 8 8) (BitVec.ofNat 64 4)).toNat = _
    rw [hlen, shl4]
    exact Nat.mod_eq_of_lt hlt
  have hsp1 : rspOf st1.data = R 96 m := by reg_auto []
  have hdf1 : st1.data.df = m.df := hm1.df.trans hL.cf.df
  have hbp : Apart b (16 * T m) (ptrAt m.dmem (srcOf m) j) (16 * lenAt m.dmem (srcOf m) j) :=
    AllocZeroed.fresh_apart hF (by omega) hsl.map (by omega) hsl.nw
  have hbz : Apart b (16 * T m) (Zc m) 48 := AllocZeroed.fresh_apart hF (by omega) hpre.zMap (by decide) hpre.zNw
  have hbR : Apart b (16 * T m) (R 96 m) 104 :=
    AllocZeroed.fresh_apart hF (by omega) hs.frame.1 (by decide) hs.frame.2
  have hbn := hF.1
  unfold NoWrap at hbn
  have hbd : (b + BitVec.ofNat 64 (16 * pre m.dmem (srcOf m) j)).toNat = b.toNat + 16 * pre m.dmem (srcOf m) j :=
    toNat_add_ofNat _ _ (by omega)
  have hzone : Memcpy.zone st1.data = Zc m := by
    unfold Memcpy.zone Zc
    rw [hsp1, zone_eq]
  have hP : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp -failIfUnchanged only [Memcpy.dst, Memcpy.src, Memcpy.len, hzone, reg, hdst, hsrc, hn16]
    · exact (hF.2.2.1.of_kept (hm1.kept hwf)).shift (by omega)
    · exact NoWrap.shift hF.1 (by omega) (by omega)
    · exact hsl.map.of_kept hk1
    · exact hsl.nw
    · unfold Apart at hbp ⊢
      rw [hbd]
      omega
    · exact hpre.zMap.of_kept hk1
    · exact hpre.zNw
    · unfold Apart at hbz ⊢
      rw [hbd]
      omega
    · exact hsl.z
    · rw [hsp1, hR]
      have := hpre.al
      omega
    · exact hdf1.trans hs.df
  have hcf1 : CallFrame m (R 96 m) (ws m) st1.data := CallFrame.walk1 hL.cf hm1 hwf ww (r := 0) rfl rfl rfl
  have f1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 96 m) 8) := by
    have h := hm1.sameOutside_range hwf ww (r := 0) (lo := 0) (hi := 8) rfl (hRn.mono (by omega)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  unfold Apart at hbR hbz
  unfold NoWrap at hRn
  refine CallFrame.step hcf1 hpc hmc hP (fun _ hq => ⟨hq.2.2.1, hq.2.2.2⟩) ?_
    fun st2 hpc2 hsp2 hq hcf2 hcs => .done _ ?_
  · intro p hp i hi hx
    have ho : 48 ≤ p.1 ∧ p.1 ≤ 96 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    simp only [Memcpy.dst, Memcpy.len, hzone, reg, hdst, hn16] at hx
    revert hx
    range_omega
  have f2 : SameOutside st1.data.dmem st2.data.dmem (fun q =>
      InRange (b + BitVec.ofNat 64 (16 * pre m.dmem (srcOf m) j)) (16 * lenAt m.dmem (srcOf m) j) q ∨
        InRange (Zc m) 40 q) := by
    have h := hq.2.2.1
    simp only [Memcpy.dst, Memcpy.len, hzone, reg, hdst, hn16] at h
    exact h
  have hcp := hq.1
  simp only [Memcpy.dst, Memcpy.src, Memcpy.len, reg, hdst, hsrc, hn16] at hcp
  have hk12 : Kept st1.data.dmem st2.data.dmem := hq.2.2.2.2.1
  have hRw : ∀ o, 8 ≤ o → o + 8 ≤ 104 →
      word st2.data.dmem (R 96 m + BitVec.ofNat 64 o) = word st.data.dmem (R 96 m + BitVec.ofNat 64 o) := by
    intro o ho1 ho2
    rw [f2.word fun i hi hx => by revert hx; range_omega, f1.word fun i hi hx => by revert hx; range_omega]
  have hfr1 : SameOutside m.dmem st1.data.dmem (Out m b) := (hL.fr.trans f1).mono fun q h =>
    h.elim id fun h => .inr (.inr (.inl (hs.inW (by unfold InRange at h ⊢; omega))))
  have hX : ∀ i < size, ¬(InRange (R 96 m) 8 (base + BitVec.ofNat 64 i) ∨
      (InRange (b + BitVec.ofNat 64 (16 * pre m.dmem (srcOf m) j)) (16 * lenAt m.dmem (srcOf m) j)
        (base + BitVec.ofNat 64 i) ∨ InRange (Zc m) 40 (base + BitVec.ofNat 64 i))) := by
    intro i hi hx
    rcases hx with hx | hx | hx
    · exact not_inRange_of_apart (hs.frameG.symm.mono (Nat.le_refl _) (by omega)) base_nw
        (hs.frame.2.mono (by omega)) hi hx
    · exact hL.blk.registry i hi (hx.widen0 (by omega) hF.1)
    · exact not_inRange_of_apart (hpre.zG.symm.mono (Nat.le_refl _) (by omega)) base_nw
        (hpre.zNw.mono (by omega)) hi hx
  refine ⟨hpc2, hj, by rw [hsp2, hsp1], (hcs .rbx rfl).trans ((reg_of hm1 bx).trans hL.rax),
    (hcs .rbp rfl).trans ((reg_all hm1 kl (q := .rbp) (by simp)).trans hL.rbp),
    (hcs .r13 rfl).trans ((reg_of hm1 r13).trans hlen),
    (hcs .r12 rfl).trans ((reg_all hm1 kl (q := .r12) (by simp)).trans hL.r12),
    (hcs .r14 rfl).trans ((reg_all hm1 kl (q := .r14) (by simp)).trans hL.r14),
    (hcs .r15 rfl).trans ((reg_all hm1 kl (q := .r15) (by simp)).trans hL.r15),
    (hRw 16 (by decide) (by decide)).trans hL.w16, (hRw 24 (by decide) (by decide)).trans hL.w24,
    (hRw 40 (by decide) (by decide)).trans hL.w40, hcf2,
    hL.blk.keep (f1.trans f2) hX ((hm1.kept hwf).trans hk12), ?_,
    (hL.fr.trans (f1.trans f2)).mono fun q h => ?_⟩
  · have e16 : 16 * pre m.dmem (srcOf m) (j + 1) =
        16 * pre m.dmem (srcOf m) j + 16 * lenAt m.dmem (srcOf m) j := by
      simp only [pre]
      omega
    rw [e16, bytesOf_append, concat_succ, ← hL.cp]
    congr 1
    · refine (f1.trans f2).bytesOf fun i hi hx => ?_
      rcases hx with hx | hx | hx
      · revert hx
        range_omega
      · revert hx
        range_omega
      · revert hx
        range_omega
    · rw [hcp]
      exact hfr1.bytesOf fun i hi => slice_notOut hpre hL.blk hj hl hi
  · rcases h with h | h | h | h
    · exact h
    · exact .inr (.inr (.inl (hs.inW (by unfold InRange at h ⊢; omega))))
    · exact .inl (h.widen0 (by omega) hF.1)
    · exact .inr (.inr (.inr h))

end

end

end X86.Pilot.Concat
