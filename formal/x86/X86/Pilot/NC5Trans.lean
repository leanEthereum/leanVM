module

public import X86.Pilot.NC5Calls

/-!
# `keccak_gkr::open::slices`' pool task: the transpose, the second copy, the fold's tables

`s123`: `transpose64` on the copied words (`trW`); `s125`: the transposed words copied to the rows (`mc_step`);
`s130`: the fold's tables (RCX) and eight lookups per row (RAX), to row 0's head.
-/

namespace X86.Pilot.NC5Model

open X86.Sym X86.Code.F.New_call_5 X86.Pilot.NC5Walks X86.Pilot.Transpose64 X86.Cfg

@[expose] public section

/-- A region-0 walk's frame, as numbers. -/
theorem frN {Fb : BitVec 64} {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d' (fun a => ∃ p ∈ lim, InRange (Fb + BitVec.ofNat 64 p.2.1) (p.2.2 - p.2.1) a))
    (hn : Fb.toNat + 1256 ≤ 2 ^ 64) (hl : ∀ p ∈ lim, p.2.1 < p.2.2 ∧ p.2.2 ≤ 1256) :
    SameOutside d d' (fun a => ∃ p ∈ lim, Fb.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < Fb.toNat + p.2.2) :=
  hf.mono fun a ⟨p, hp, h⟩ => ⟨p, hp, by
    have := hl p hp
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
    omega⟩

/-- A frame word at `o` as numbers: its bytes. -/
theorem fw_nat {Fb : BitVec 64} (hn : Fb.toNat + 1256 ≤ 2 ^ 64) {o b : Nat} (ho : o + 8 ≤ 1256) (hb : b < 8) :
    (Fb + BitVec.ofNat 64 o + BitVec.ofNat 64 b).toNat = Fb.toNat + o + b := by
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]

/-- The range below the frame misses its words. -/
theorem notBelow {B : BitVec 64} {n : Nat} {ws : List (Nat × BitVec 64)} (hn : B.toNat + 1256 ≤ 2 ^ 64)
    (hb : n ≤ B.toNat) (hw : ws.all (fun p => decide (p.1 + 8 ≤ 1256)) = true) :
    ∀ p ∈ ws, ∀ jj < 8, ¬InRange (B - BitVec.ofNat 64 n) n (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 jj) := by
  intro p hp jj hj h
  have hq := List.all_eq_true.mp hw p hp
  simp only [decide_eq_true_eq] at hq
  revert h
  unfold InRange
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, fw_nat hn hq hj, toNat_below hb]; omega), fw_nat hn hq hj,
    toNat_below hb]
  omega

section
variable [Host]

/-- **The transpose**: the copied words transposed in `transpose64`'s buffer. -/
theorem s123 {k : Nat} (hp : Placed code k) (ht64 : Spec (Labels.label t64L) Transpose64.Pre Transpose64.Post)
    {m : MachineData} (hpre : Pre m) {j c i : Nat} (st : MachineState) (hP : P123 k m j c i st) :
    Eventually (step1 Host.exe) (P125 k m j c i) st := by
  have hI := hP.inn
  have hk := hI.cf.kept
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have k1 := hpre.kNw
  unfold NoWrap at k1 hnF
  let E := Env.ofMachine st.data [(Fb m, 1256)] (fun _ => 0) (Host.addrOf (k + 125)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, by unfold NoWrap; omega⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SM st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hP.rsp.trans (eval_ptr rfl 8).symm, hP.r14.trans (eval_ptr rfl 688).symm, trivial⟩ trivial trivial trivial
  ok_split w123_ok with hkp hdi hsp hr14 hra hww hrg
  refine walk_then hp w123 hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 := frN (Match.sameOutside_lim hm1 hwf hww (r := 0) (b := Fb m) (sz := 1256) rfl (by unfold NoWrap; omega)
    rfl) (by omega) (by simp)
  simp only [List.mem_singleton, exists_eq_left] at hf1
  have hsp1 : rspOf st1.data = Fb m := (hm1.regs .rsp _ hsp).trans (ptr0 rfl)
  have hcf1 : CallFrame m (Fb m) (wsC m j c) st1.data := CallFrame.walk1 hI.cf hm1 hwf hww (r := 0) rfl rfl rfl
  obtain ⟨hI1, hC1⟩ := In.after hpre hI hcf1 (hkr .rbx (by simp)) (hkr .rbp (by simp)) (hkr .r13 (by simp))
    (hkr .r15 (by simp)) hf1 fun p hp => by omega
  have hrows : ∀ t < 64, word st1.data.dmem (Fb m + BitVec.ofNat 64 (688 + 8 * t)) = gw m j c i t := fun t ht => by
    rw [hf1.word fun b hb hx => by rw [fw_nat (by omega) (by omega) hb] at hx; omega]
    exact hP.rows t ht
  have hA : Transpose64.aOf st1.data = Fb m + BitVec.ofNat 64 688 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 688)
  have hB : Transpose64.B st1.data = Fb m - BitVec.ofNat 64 96 := by unfold Transpose64.B; rw [hsp1]
  have hB96 : (Fb m - BitVec.ofNat 64 96).toNat = (Fb m).toNat - 96 := toNat_below (by omega)
  have hA0 : (Fb m + BitVec.ofNat 64 688).toNat = (Fb m).toNat + 688 := toNat_add_ofNat _ _ (by omega)
  have m1 := hpre.mNw
  have m2 := hpre.mK
  have m3 := hpre.mO
  unfold NoWrap at m1
  unfold Apart at m2 m3
  have hge := hI.ge
  have hlt := hI.lt
  have o1 := hpre.oNw
  unfold NoWrap at o1
  have hm16 : 16384 * (j - sOf m) + 16384 ≤ 16384 * (eOf m - sOf m) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have htb : BytesAt st1.data.dmem tbl maskBytes := hpre.mAt.of_sameOutside hI1.frame fun b hb =>
    notWr hpre (by omega) hpre.mNw hpre.mO hpre.mK (by rw [maskBytes_length] at hb; omega)
  obtain ⟨hmF1, -⟩ := mapF hpre hcf1.kept
  obtain ⟨hmA, hnA⟩ := frame_part hmF1 (by unfold NoWrap; omega) (Kept.refl _) (o := 688) (n := 512) (by omega)
    (by decide)
  have hPre : Transpose64.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, htb, hpre.mNw, ?_, ?_, ?_⟩
    · rw [hA]; exact hmA
    · rw [hA]; exact hnA
    · rw [hB]; exact (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hcf1.kept
    · rw [hB]; unfold NoWrap; omega
    · rw [hA, hB]; unfold Apart; omega
    · rw [hA]; unfold Apart; omega
    · rw [hB]; unfold Apart; omega
  refine CallFrame.step hcf1 hpc1 ht64 hPre (X := fun a => InRange (Fb m + BitVec.ofNat 64 688) 512 a ∨
    InRange (Fb m - BitVec.ofNat 64 96) 96 a) (fun d' hq => ⟨hq.2.1.mono fun a h => by rwa [hA, hB] at h, hq.2.2⟩)
    (fun p hp jj hj => ?_) fun st2 hpc2 hsp2 hq hcf2 hcs => ?_
  · rintro (h | h)
    · exact words_off (by unfold NoWrap; omega) (show wordsOff (wsC m j c) 1256 688 512 = true from rfl) (by decide) p
        hp jj hj h
    · exact notBelow (by omega) (by omega) (show (wsC m j c).all (fun p => decide (p.1 + 8 ≤ 1256)) = true from rfl) p
        hp jj hj h
  · have hf2 : SameOutside st1.data.dmem st2.data.dmem (fun a => InRange (Fb m + BitVec.ofNat 64 688) 512 a ∨
        InRange (Fb m - BitVec.ofNat 64 96) 96 a) := hq.2.1.mono fun a h => by rwa [hA, hB] at h
    obtain ⟨hI2, hC2⟩ := In.after hpre hI1 hcf2 (hcs .rbx rfl) (hcs .rbp rfl) (hcs .r13 rfl) (hcs .r15 rfl) hf2
      fun p hp => by
        rcases hp with h | h
        · rw [inRange_iff (by omega), hA0] at h; omega
        · rw [inRange_iff (by omega), hB96] at h; omega
    refine .done _ ⟨hpc2, by rw [hsp2, hsp1], hI2, hC2 _ _ _ (hC1 _ _ _ hP.cur),
      (hcs .r14 rfl).trans ((hm1.regs .r14 _ hr14).trans (eval_ptr rfl 688)), fun z hz => ?_⟩
    have h1 := hq.1 z hz
    rw [hA, BitVec.add_assoc, ← BitVec.ofNat_add] at h1
    have hl : Transpose64.words st1.data = (List.range 64).map (gw m j c i) := by
      unfold Transpose64.words
      apply List.map_congr_left
      intro t ht
      rw [hA, BitVec.add_assoc, ← BitVec.ofNat_add, hrows t (List.mem_range.mp ht)]
    rw [h1, hl]
    rfl

/-- **The second copy**: the transposed words to the rows the fold reads. -/
theorem s125 {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {j c i : Nat} (st : MachineState) (hP : P125 k m j c i st) :
    Eventually (step1 Host.exe) (P130 k m j c i) st := by
  have hI := hP.inn
  have hk := hI.cf.kept
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have k1 := hpre.kNw
  unfold NoWrap at k1 hnF
  let E := Env.ofMachine st.data [(Fb m, 1256)] (fun _ => 0) (Host.addrOf (k + 130)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, by unfold NoWrap; omega⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SM st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hP.rsp.trans (eval_ptr rfl 8).symm, hP.r14.trans (eval_ptr rfl 688).symm, trivial⟩ trivial trivial trivial
  ok_split w125_ok with hkp hdx hsi hdi hsp hr12 hra hww hrg
  refine walk_then hp w125 hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 := frN (Match.sameOutside_lim hm1 hwf hww (r := 0) (b := Fb m) (sz := 1256) rfl (by unfold NoWrap; omega)
    rfl) (by omega) (by simp)
  simp only [List.mem_singleton, exists_eq_left] at hf1
  have hsp1 : rspOf st1.data = Fb m := (hm1.regs .rsp _ hsp).trans (ptr0 rfl)
  have hcf1 : CallFrame m (Fb m) (wsC m j c) st1.data := CallFrame.walk1 hI.cf hm1 hwf hww (r := 0) rfl rfl rfl
  obtain ⟨hI1, hC1⟩ := In.after hpre hI hcf1 (hkr .rbx (by simp)) (hkr .rbp (by simp)) (hkr .r13 (by simp))
    (hkr .r15 (by simp)) hf1 fun p hp => by omega
  have htr : ∀ z < 64, word st1.data.dmem (Fb m + BitVec.ofNat 64 (688 + 8 * z)) = trW m j c i z := fun z hz => by
    rw [hf1.word fun b hb hx => by rw [fw_nat (by omega) (by omega) hb] at hx; omega]
    exact hP.tr z hz
  refine mc_step hmc hpre hcf1 hpc1 hsp1 (o := 160) (os := 688) rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 160)) ((hm1.regs .rsi _ hsi).trans (eval_ptr rfl 688))
    (hm1.regs .rdx _ hdx) fun st2 hpc2 hsp2 hcs hcf2 hf2 hb => ?_
  have h160 : (Fb m + BitVec.ofNat 64 160).toNat = (Fb m).toNat + 160 := toNat_add_ofNat _ _ (by omega)
  have h40 : (Fb m - BitVec.ofNat 64 40).toNat = (Fb m).toNat - 40 := toNat_below (by omega)
  obtain ⟨hI2, hC2⟩ := In.after hpre hI1 hcf2 (hcs .rbx rfl) (hcs .rbp rfl) (hcs .r13 rfl) (hcs .r15 rfl) hf2
    fun p hp => by
      rcases hp with h | h
      · rw [inRange_iff (by omega), h160] at h; omega
      · rw [inRange_iff (by omega), h40] at h; omega
  obtain ⟨hmF1, -⟩ := mapF hpre hcf1.kept
  obtain ⟨hmF2, -⟩ := mapF hpre hcf2.kept
  refine .done _ ⟨hpc2, hsp2, hI2, hC2 _ _ _ (hC1 _ _ _ hP.cur),
    (hcs .r12 rfl).trans ((hm1.regs .r12 _ hr12).trans (eval_ptr rfl 160)), fun z hz => ?_⟩
  have e := word_of_bytesOf hb
    (frame_part hmF1 (by unfold NoWrap; omega) (Kept.refl _) (o := 688) (n := 512) (by omega) (by decide)).1
    (frame_part hmF2 (by unfold NoWrap; omega) (Kept.refl _) (o := 160) (n := 512) (by omega) (by decide)).1
    (o := 8 * z) (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add] at e
  rw [e, htr z hz]

end

end

end X86.Pilot.NC5Model
