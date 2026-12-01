module

public import X86.Pilot.HashManyTail2

/-!
# Pilot: `hash_many_from_state_uninit`, past the tail's whole words

Lane `w` of the four states saved (`wB`, the lane at R14 a region of its own): to the partial words, or with no
partial word to the padding (`bstep`).
-/

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a

@[expose] public section

/-- No partial word: its bytes are all zero. -/
theorem pw0 {m : MachineData} (h : ptOf m = 0) (i : Nat) : pw m i = 0 := by
  simp only [pw, h, Nat.not_lt_zero, ite_false]
  rfl

section
variable [XHostV]

/-- **Past the tail's whole words**: lane `w` saved; to the first partial word, or to the padding. -/
theorem bstep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {g : Nat} (st : MachineState)
    (hB : B147 k m g st) : Eventually (stepX) (fun st' => T160 k m g 0 st' ∨ V251 k m g st') st := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hgc := hB.gc
  have hk : Kept m.dmem st.data.dmem := hgc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2944) (by decide)
  have hmG2 : Mapped st.data.dmem (G m) 2112 := hmG.mono (by decide)
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have g0 := hnG
  unfold NoWrap at g0
  have hwl : wOf m < 17 := by unfold wOf; omega
  have hmI : Mapped st.data.dmem (G m + BitVec.ofNat 64 (2112 + 32 * wOf m)) 32 := hmG.shift (by omega)
  have eI : (G m + BitVec.ofNat 64 (2112 + 32 * wOf m)).toNat = (G m).toNat + (2112 + 32 * wOf m) :=
    toNat_add_ofNat _ _ (by omega)
  let E := Env.ofMachine st.data [(G m, 2112), (SA m, 56), (G m + BitVec.ofNat 64 (2112 + 32 * wOf m), 32)]
    (fun _ => 0) 0
  have hwf : E.WF := by simp only [E]; env_wf
  have hz0 : BitVec.ofInt 64 0 = 0#64 := by decide
  have hal : AllOf (fun p : Sym × Nat × Int => p.1.eval E = E.base p.2.1 + BitVec.ofInt 64 p.2.2)
      [(.reg .r14, 2, 0)] := by
    refine ⟨?_, trivial⟩
    show st.data.regs.get64 .r14 = E.base 2 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := G m + BitVec.ofNat 64 (2112 + 32 * wOf m)) (n := 32) rfl, hz0, BitVec.add_zero, hB.r14, fo,
      show 1024 + (1088 + 32 * wOf m) = 2112 + 32 * wOf m by omega]
  have hm0 : Match E (init [2112, 56, 32] [(.rsp, .ptr 0 1024)] [] [] [(.reg .r14, 2, 0)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨hgc.rsp.trans (by rw [fG]; exact (eval_ptr rfl 1024).symm), trivial⟩ trivial trivial hal
  have hm : Match E SB st.data := ((hm0.withAlign (r := 0) (k := 5) (by align_omega)).withAlign (r := 2) (k := 5)
    (by align_omega)).withVReg .mm1 (by rw [hB.z1]; exact eval_zeroLanes.symm)
  have hcs : ∀ o v, (o, v) ∈ cs m ++ gw m g → o + 8 ≤ 2112 → E.load 0 o 8 = v :=
    fun o v h ho => (load_eq (r := 0) rfl hmG2 ho).trans (hgc.cc.word_at h)
  have hpt : E.load 0 1048 8 = BitVec.ofNat 64 (ptOf m) := hcs _ _ (by simp [cs, gw]) (by decide)
  have hptl : ptOf m < 8 := by unfold ptOf; omega
  have hl2 : ∀ s < 4, E.load 2 (8 * s) 8 = (lane (Ab m (4 * g + s) (nbOf m)) (wOf m)).toBitVec := by
    intro s hs
    rw [load_eq (r := 2) rfl hmI (by omega)]
    have h := hB.st (wOf m) (by omega) s hs
    rw [fo, show 1024 + (1088 + 32 * wOf m + 8 * s) = 2112 + 32 * wOf m + 8 * s by omega, add_ofNat_add] at h
    rw [h]
    simp [stK]
  refine walk_then hp wB hwf (by walk_ret) hB.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · ok_split wB_0 with hsp hkp hv0 hld hww hr
    have hp0 : ptOf m = 0 := by
      have hc1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 1048 8) (.load 0 1048 8)) (.lit 0)).eval E = true :=
        hc.1
      simp only [SBool.eval, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self, hpt] at hc1
      rw [eqN (by omega) (by decide)] at hc1
      simpa using hc1
    have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (G m) 2112) := frameW hm' hwf hww (by decide)
    refine ⟨hpc', GC.step hpre hgc (hgc.cf.walk hm' hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap))
      (hgc.cc.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap))
      ((hm'.regs .rsp _ hsp).trans (by rw [fG]; exact eval_ptr rfl 1024)) (hkq .rbp (by simp)) (hkq .r12 (by simp))
      (hkq .r13 (by simp)) (hkq .rbx (by simp)) hf (fun p h => gT0 hpre (by decide) h),
      hB.c2.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap), (hkq .r15 (by simp)).trans hB.r15,
      (hkq .r14 (by simp)).trans hB.r14, (hm'.vregs _ _ hv0).trans ?_,
      stAtK hB.st hf (fun j hj s hs t ht => stLo hpre hj hs ht)⟩
    have h0 : E.load 2 0 8 = (lane (Ab m (4 * g + 0) (nbOf m)) (wOf m)).toBitVec := hl2 0 (by decide)
    have h1 : E.load 2 8 8 = (lane (Ab m (4 * g + 1) (nbOf m)) (wOf m)).toBitVec := hl2 1 (by decide)
    have h2 : E.load 2 16 8 = (lane (Ab m (4 * g + 2) (nbOf m)) (wOf m)).toBitVec := hl2 2 (by decide)
    have h3 : E.load 2 24 8 = (lane (Ab m (4 * g + 3) (nbOf m)) (wOf m)).toBitVec := hl2 3 (by decide)
    show L4 (E.load 2 0 8) (E.load 2 8 8) (E.load 2 16 8) (E.load 2 24 8) = _
    rw [h0, h1, h2, h3]
    simp [vw, pw0 hp0]
  · ok_split wB_1 with hsp hkp hax hcx h14 h15 h56 hld hww hr
    have hp0 : 0 < ptOf m := by
      have hc1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 1048 8) (.load 0 1048 8)) (.lit 0)).eval E = false :=
        hc.1
      simp only [SBool.eval, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self, hpt] at hc1
      rw [eqN (by omega) (by decide)] at hc1
      simp only [decide_eq_false_iff_not] at hc1
      omega
    have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (G m) 2112) := frameW hm' hwf hww (by decide)
    have hW : ∀ o, o + 8 ≤ 2112 →
        word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wB.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 2112) (by rw [hr]; rfl) rfl ho
    refine ⟨hpc', GC.step hpre hgc (hgc.cf.walk hm' hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap))
      (hgc.cc.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap))
      ((hm'.regs .rsp _ hsp).trans (by rw [fG]; exact eval_ptr rfl 1024)) (hkq .rbp (by simp)) (hkq .r12 (by simp))
      (hkq .r13 (by simp)) (hkq .rbx (by simp)) hf (fun p h => gT0 hpre (by decide) h),
      hB.c2.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap), by decide, hp0,
      (hm'.regs .rax _ hax).trans rfl, (hm'.regs .rcx _ hcx).trans hpt, (hm'.regs .r15 _ h15).trans ?_,
      (hm'.regs .r14 _ h14).trans ?_,
      ⟨?_, fun s hs => ?_, stAtK hB.st hf (fun j hj s hs t ht => stLo hpre hj hs ht)⟩,
      fun s hs => absurd hs (Nat.not_lt_zero _)⟩
    · exact (hcs 1152 (BitVec.ofNat 64 (136 * nbOf m + 8 * wOf m)) (by simp [cs, gw]) (by decide)).trans (by simp)
    · exact (hcs 1144 (BitVec.ofNat 64 (5 * lenOf m - 8 * wOf m - 136 * nbOf m)) (by simp [cs, gw])
        (by decide)).trans (by simp)
    · rw [hW 1056 (by decide), h56]
      exact hB.r15
    · rw [hW (1216 + 8 * s) (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp hld s (List.mem_range.mpr hs))]
      exact hl2 s hs

end

end

end X86.Pilot.HashMany
