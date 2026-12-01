module

public import X86.Pilot.WsqEntry

/-!
# `sample_queries`' entry, the error return stating `block_length` is not a power of two

`WsqEntry.entry` with the error leaf's test kept: `WsqG` composes the strengthened run.
-/

namespace X86.Pilot.WsqGEntry

open X86.Sym X86.Model.Sponge X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Cfg X86.Code.F.Whir_sample_queries_4a2092a6
open X86.Pilot.WsqWalks X86.Pilot.WsqModel X86.Pilot.WsqEntry

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The entry**: the error return (`block_length` not a power of two), or directive 19 past `divb`. -/
theorem entryG {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => (Ret m st ∧ ∀ d, blOf m ≠ 2 ^ d) ∨ ∃ d, At19 k m d st)
      ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hB, hW, hsp, hsp8, hBm⟩ := geo hpre
  pre_facts hpre
  have oW := hpre.oW
  rw [Apart] at oW
  have hom : Mapped m.dmem (outOf m) 16 := hpre.oMap.mono (by decide)
  let E := Env.ofMachine m [(B m, 152), (outOf m, 16)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E S0 m := by match_auto using [S0] [b_add, outOf]
  ok_split w0_ok0 with a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
  ok_split w0_ok1 with b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
  ok_split w0_ok2 with c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14
  have hw : ∀ {S : SState} {st : MachineState}, Match E S st.data → S.regions = [152, 16] → ∀ o,
      o + 8 ≤ 152 →
      word st.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval E :=
    fun hm' hr o ho => hm'.word hwf (r := 0) (by rw [hr]; rfl) rfl ho
  walk_leaves hp w0 hwf rfl hm []
  · -- `Err(NotPowerOfTwo)`
    have h1 : (SBool.not (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.bin .sub .W64 (.reg .rdx) (.lit 1)))
      (.lit 0))).eval E = true := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.not_eq_true', beq_eq_false_iff_ne] at h1
    have hd' : ∀ d, blOf m ≠ 2 ^ d := fun d hd => h1 (blsr_of_pow hd)
    have w1 := hm'.word hwf (r := 1) (o := 0) (by rw [a14]; rfl) rfl (by decide)
    have w2 := hm'.word hwf (r := 1) (o := 8) (by rw [a14]; rfl) rfl (by decide)
    rw [a4, add_ofNat_zero] at w1
    rw [a5] at w2
    refine .done _ (.inl ⟨⟨exit_ret (r := 0) rfl hBm (by decide) (by rw [b_add]) hpc',
      exit_rsp hm' rfl a3 (by rw [← b_add m, BitVec.add_assoc]; rfl), fun _ => ⟨w1, w2⟩,
      fun d hd => absurd hd (hd' d), ?_, fun r hr => hm'.calleeSaved a0 r hr, hm'.kept hwf, hm'.df⟩, hd'⟩)
    refine ((hm'.sameOutside_within hwf a13).mono fun p ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_).mono
      fun p (hp : InRange (outOf m) 16 p ∨ InRange (B m) 144 p) =>
        hp.elim (fun h => .inl (h.mono (by decide))) fun h => .inr (.inr (.inr (.inr (b_win hpre h))))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> cases hb <;> simp only at h1 h2
    · exact .inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
    · exact .inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
    · exact .inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
  · -- `block_length = 1`, refuted
    exfalso
    have h1 : (SBool.cmp .eq .W64 (.un .tzcnt .W64 (.reg .rdx)) (.lit 0)).eval E = true := hc.1
    have h2 : (SBool.not (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.bin .sub .W64 (.reg .rdx) (.lit 1)))
      (.lit 0))).eval E = false := hc.2.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_iff_eq, Bool.not_eq_false'] at h1 h2
    obtain ⟨d, hd1, hd64, -, ht⟩ := blsr_pow (x := reg m .rdx) hpre.bl2 h2
    change UnOp.apply .tzcnt .W64 (reg m .rdx) = _ at h1
    rw [ht] at h1
    have := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_ofNat] at this
    omega
  · -- `divb`
    have h2 : (SBool.not (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.bin .sub .W64 (.reg .rdx) (.lit 1)))
      (.lit 0))).eval E = false := hc.2.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_iff_eq, Bool.not_eq_false'] at h2
    obtain ⟨d, hd1, hd64, hd, ht⟩ := blsr_pow (x := reg m .rdx) hpre.bl2 h2
    unfold WsqWalks.keeps at c0
    have hax : (st'.data.regs.get (.low .rax .W16)).toNat = 128 := by
      rw [get_low, toNat_low, reg_of hm' c1]
      exact zext_merge _
    have hsil : (st'.data.regs.get (.low .rsi .W8)).toNat = d := by
      rw [get_low, toNat_low, reg_of hm' c2]
      change (UnOp.apply .tzcnt .W64 (reg m .rdx)).toNat % _ = d
      rw [ht, BitVec.toNat_ofNat]
      simp only [Width.bits]
      omega
    have hq : (st'.data.regs.get (.low .rax .W16)).toNat / (st'.data.regs.get (.low .rsi .W8)).toNat < 2 ^ 8 := by
      rw [hax, hsil]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
    have hdp : (divD .W8 .rsi :: code.drop 19).IsInfixAt Host.prog (k + 18) :=
      List.IsInfixAt.trans (show (divD .W8 .rsi :: code.drop 19).IsInfixAt code 18 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    obtain ⟨d2, pc2⟩ := st'
    simp only at hpc' hm' hax hsil hq
    subst hpc'
    refine Eventually.bind (div8_ok hdp d2 (by rw [hsil]; omega) hq) fun st2 ⟨hpc2, hst2⟩ =>
      .done _ (.inr ⟨d, ?_⟩)
    have hr : ∀ q, q ≠ .rax → reg st2.data q = d2.regs.get64 q := fun q hq => by
      rw [hst2]; exact div8_get64_ne _ _ hq
    have hdm : st2.data.dmem = d2.dmem := by rw [hst2]
    have hfr : SameOutside m.dmem d2.dmem (InRange (B m) 144) := by
      frame_auto [frR hm' hwf c13 (r := 0) rfl rfl]
    refine ⟨hpc2, hd, hd1, hd64, ?_, by rw [hr _ (by decide)]; reg_auto [], by rw [hr _ (by decide)]; reg_auto [],
      by rw [hr _ (by decide)]; reg_auto [], ?_,
      by show reg st2.data .rsp = _; rw [hr _ (by decide)]; reg_auto [], ?_, ?_,
      hdm ▸ hfr⟩
    · rw [hst2]
      show ((div8Regs d2.regs .rsi).get64 .rax).toNat % 2 ^ 8 = 128 / d
      rw [div8_al _ _ hq, hax, hsil]
    · rw [hr _ (by decide), reg_of hm' c2]
      exact ht
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> (rw [hr _ (by decide)]; reg_auto [])
    · refine ⟨fun p hp => ?_, by rw [hst2]; exact hm'.df, by rw [hdm]; exact hm'.kept hwf⟩
      rw [hdm]
      simp only [ws19, ws0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
      · rw [hw (st := ⟨d2, 0⟩) hm' c14 96 (by decide), c7]; rfl
      · rw [hw (st := ⟨d2, 0⟩) hm' c14 104 (by decide), c8]; rfl
      · rw [hw (st := ⟨d2, 0⟩) hm' c14 112 (by decide), c9]; rfl
      · rw [hw (st := ⟨d2, 0⟩) hm' c14 120 (by decide), c10]; rfl
      · rw [hw (st := ⟨d2, 0⟩) hm' c14 128 (by decide), c11]; rfl
      · rw [hw (st := ⟨d2, 0⟩) hm' c14 136 (by decide), c12]; rfl
      · rw [← b_add m]; keep_auto [hfr]
      · rw [hw (st := ⟨d2, 0⟩) hm' c14 56 (by decide), c5]; rfl
      · rw [hw (st := ⟨d2, 0⟩) hm' c14 80 (by decide), c6]; rfl

end

end X86.Pilot.WsqGEntry
