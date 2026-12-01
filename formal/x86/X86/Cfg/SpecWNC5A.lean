module

public import X86.Cfg.SpecWNC5Kit
public import X86.Cfg.SpecWMemcpy
public import X86.Cfg.SpecWTranspose64
public import X86.Cfg.SpecWTac

/-!
# `keccak_gkr::open::slices`' pool task, every step's writes confined: the gathers and the calls

The pilot's `mc_step`, `s123`, `s125`, `sA`, `gcall`, `sB`, `sAL`, `sBL` over `wstep (Wt m)`: the walks write the
frame (`covF`), `memcpy` and `transpose64` their windows in the stack (`wrT`).
-/

namespace X86.Pilot.NC5Model

open X86.Sym X86.Code.F.New_call_a0181791 X86.Pilot.NC5Walks X86.Pilot.Transpose64 X86.Cfg

@[expose] public section

section
variable [XHostV]

/-- **A copy of 512 bytes within the frame** from a call leaf, RSP at the frame's base: the frame's words carried, the
copy, its frame (the destination and `memcpy`'s red zone below the frame). -/
theorem mc_stepW {k i : Nat} (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) {m : MachineData}
    (hpre : Pre m) {ws : List (Nat × BitVec 64)} {env : Env} {st : MachineState} (hcf : CallFrame m (Fb m) ws st.data)
    (hpc : Stop.Ok env k st (.call "memcpy" i)) (hsp : rspOf st.data = Fb m) {o os : Nat}
    (hwo : wordsOff ws 1256 o 512 = true) (ho1 : 8 ≤ o) (ho2 : o + 512 ≤ 1200) (hs1 : 8 ≤ os) (hs2 : os + 512 ≤ 1200)
    (hap : o + 512 ≤ os ∨ os + 512 ≤ o) (hdi : st.data.regs.get64 .rdi = Fb m + BitVec.ofNat 64 o)
    (hsi : st.data.regs.get64 .rsi = Fb m + BitVec.ofNat 64 os) (hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 512)
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = Fb m + BitVec.ofNat 64 8 →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) → CallFrame m (Fb m) ws st'.data →
      SameOutside st.data.dmem st'.data.dmem
        (fun a => InRange (Fb m + BitVec.ofNat 64 o) 512 a ∨ InRange (Fb m - BitVec.ofNat 64 40) 40 a) →
      X86.bytesOf st'.data.dmem (Fb m + BitVec.ofNat 64 o) 512 =
        X86.bytesOf st.data.dmem (Fb m + BitVec.ofNat 64 os) 512 →
      Eventually (wstep (Wt m)) R st') :
    Eventually (wstep (Wt m)) R st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hk := hcf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have k1 := hpre.kNw
  unfold NoWrap at k1 hnF
  have hdst : Memcpy.dst st.data = Fb m + BitVec.ofNat 64 o := hdi
  have hsrc : Memcpy.src st.data = Fb m + BitVec.ofNat 64 os := hsi
  have hlen : Memcpy.len st.data = 512 := by
    show (st.data.regs.get64 .rdx).toNat = 512
    rw [hdx]
    rfl
  have hzone : Memcpy.zone st.data = Fb m - BitVec.ofNat 64 40 := by
    unfold Memcpy.zone
    rw [hsp]
  have hz : (Fb m - BitVec.ofNat 64 40).toNat = (Fb m).toNat - 40 := toNat_below (by omega)
  obtain ⟨hdm, hdn⟩ := frame_part hmF (by unfold NoWrap; omega) (Kept.refl _) (o := o) (n := 512) (by omega)
    (by decide)
  obtain ⟨hsm, hsn⟩ := frame_part hmF (by unfold NoWrap; omega) (Kept.refl _) (o := os) (n := 512) (by omega)
    (by decide)
  have hzm : Mapped st.data.dmem (Fb m - BitVec.ofNat 64 40) 48 :=
    (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hk
  have hfo := frame_nat (B := Fb m) (N := 1256) (o := o) (by unfold NoWrap; omega) (by omega)
  have hfs := frame_nat (B := Fb m) (N := 1256) (o := os) (by unfold NoWrap; omega) (by omega)
  have hP : Memcpy.Pre st.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdst, hlen]; exact hdm
    · rw [hdst, hlen]; exact hdn
    · rw [hsrc, hlen]; exact hsm
    · rw [hsrc, hlen]; exact hsn
    · rw [hdst, hsrc, hlen]; unfold Apart; omega
    · rw [hzone]; exact hzm
    · rw [hzone]; unfold NoWrap; omega
    · rw [hdst, hlen, hzone]; unfold Apart; omega
    · rw [hsrc, hlen, hzone]; unfold Apart; omega
    · rw [hsp]; omega
    · exact hcf.df.trans hpre.df
  refine CallFrame.stepW hcf hpc hmc hP
    (fun q h => h.elim (fun h => wrT hpre (by rwa [hdst, hlen] at h) (lo := 96 + o) (by rw [hfo]; omega) (by omega))
        fun h => wrT hpre (by rwa [hzone] at h) (lo := 56) (by rw [hz]; omega) (by decide)) (X := fun a => InRange (Fb
        m + BitVec.ofNat 64 o) 512 a ∨
    InRange (Fb m - BitVec.ofNat 64 40) 40 a) (fun d' hq => ⟨hq.2.2.1.mono fun a h => by
      rwa [hdst, hlen, hzone] at h, hq.2.2.2⟩) (fun p hp jj hj => ?_) fun st' hpc' hsp' hq hcf' hcs => ?_
  · rintro (h | h)
    · exact words_off (by unfold NoWrap; omega) hwo (by omega) p hp jj hj h
    · have hq := List.all_eq_true.mp hwo p hp
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hq
      revert h
      unfold InRange
      rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
          toNat_add_ofNat _ _ (by omega)]
        omega), toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega), hz]
      omega
  · refine cont st' hpc' (by rw [hsp', hsp]) hcs hcf' (hq.2.2.1.mono fun a h => by rwa [hdst, hlen, hzone] at h) ?_
    have hb := hq.1
    rwa [hdst, hsrc, hlen] at hb

/-- **The transpose**: the copied words transposed in `transpose64`'s buffer. -/
theorem s123W {k : Nat} (hp : Placed code k) (ht64 : SpecW (Labels.label t64L) Transpose64.Pre Transpose64.Wt
    Transpose64.Post)
    {m : MachineData} (hpre : Pre m) {j c i : Nat} (st : MachineState) (hP : P123 k m j c i st) :
    Eventually (wstep (Wt m)) (P125 k m j c i) st := by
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
  refine walk_thenW hp w123 hwf (by walk_ret)
    (allWithin_box w123 w123_w (r := 0) (lo := 0) (hi := 1248) rfl (by decide) (covF hpre)) hP.pc hm ⟨fun st1 ⟨hm1, _,
        hpc1⟩ => ?_, trivial⟩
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
  refine CallFrame.stepW hcf1 hpc1 ht64 hPre
    (fun q h => h.elim (fun h => wrT hpre (by rwa [hA] at h) (lo := 784) (by rw [hA0]; omega) (by decide)) fun h => wrT
        hpre (by rwa [hB] at h) (lo := 0) (by rw [hB96]; omega) (by decide)) (X := fun a => InRange (Fb m +
        BitVec.ofNat 64 688) 512 a ∨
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
theorem s125W {k : Nat} (hp : Placed code k) (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {j c i : Nat} (st : MachineState) (hP : P125 k m j c i st) :
    Eventually (wstep (Wt m)) (P130 k m j c i) st := by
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
  refine walk_thenW hp w125 hwf (by walk_ret)
    (allWithin_box w125 w125_w (r := 0) (lo := 0) (hi := 1248) rfl (by decide) (covF hpre)) hP.pc hm ⟨fun st1 ⟨hm1, _,
        hpc1⟩ => ?_, trivial⟩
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
  refine mc_stepW hmc hpre hcf1 hpc1 hsp1 (o := 160) (os := 688) rfl (by decide) (by decide) (by decide) (by decide)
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

/-- **A word's head, before the last**: past `n` a zero gathered, else its read. -/
theorem sAW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j c i t : Nat} (ht : t < 63)
    (st : MachineState) (hP : P111 k m j c i t st) :
    Eventually (wstep (Wt m)) (fun st' => P111 k m j c i (t + 1) st' ∨ P102 k m j c i t st') st := by
  obtain ⟨l0, l1, hw, hok⟩ := wA_some (t := t) (by omega)
  simp only [ht, ↓reduceIte] at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨hok, hl1⟩ := hok
  unfold nextLeaf at hl1
  ok_split hok with s0 c0 c1 k0 dx0 sp0 m0 r0 r1
  ok_split hl1 with s1 k1 ax1 cx1 dx1 sp1 v1 ww1
  have hI := hP.inn
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmF, hnF⟩ := mapF hpre hI.cf.kept
  have hx := idx_lt hpre hI.hc hI.hi hP.ht
  let E := Env.ofMachine st.data [(Fb m, 1256)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E (SA t) st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hP.rsp.trans (eval_ptr rfl 8).symm, hP.rdx, trivial⟩ trivial trivial trivial
  have hlt := lt_eval (E := E) hx hP.rax hI.rbx
  refine walk_thenW hp hw hwf (by simp only [AllOf, s0, s1, Stop.RetOk, and_self]) (allWithin_box hw (wA_w t
      (by omega)) (r := 0) (lo := 0) (hi := 1248) rfl (by decide) (covF hpre)) hP.pc hm
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inr ?_), fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inl ?_), trivial⟩
  · -- The read.
    rw [c0] at hc
    rw [s0] at hpc1
    have hin : 1024 * c + i + 16 * t < (word m.dmem (cw m 16)).toNat := by
      have h : ltS.eval E = true := hc.1
      rw [hlt] at h
      exact of_decide_eq_true h
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf m0
    have hkr : ∀ q ∈ [Reg64.rax, .rbx, .rcx, .rbp, .r12, .r13, .r14, .r15],
        st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp k0 q hq))
    have hcf : CallFrame m (Fb m) (wsC m j c) st1.data := hI.cf.keep (SameOutside.of_eq hd (fun _ => False))
      (fun _ _ _ _ h => h) hm1.df (hm1.kept hwf)
    obtain ⟨hI1, hC1⟩ := In.after hpre hI hcf (hkr .rbx (by simp)) (hkr .rbp (by simp)) (hkr .r13 (by simp))
      (hkr .r15 (by simp)) (SameOutside.of_eq hd (fun _ => False)) fun p hp => hp.elim
    exact ⟨hpc1, (hm1.regs .rsp _ sp0).trans (eval_ptr rfl 8), hI1, hC1 _ _ _ hP.cur, hP.ht, hin,
      hm1.regs .rdx _ dx0, (hkr .rax (by simp)).trans hP.rax, (hkr .rcx (by simp)).trans hP.rcx, hd ▸ hP.gath⟩
  · -- Past `n`.
    rw [c1] at hc
    rw [s1] at hpc1
    have hout : ¬1024 * c + i + 16 * t < (word m.dmem (cw m 16)).toNat := by
      have h : ltS.eval E = false := hc.1
      rw [hlt] at h
      exact of_decide_eq_false h
    have hz : gw m j c i t = 0 := by
      unfold gw nN
      simp only [show ¬16 * (64 * c + t) + i < (word m.dmem (cw m 16)).toNat by omega, ↓reduceIte]
    obtain ⟨hcf, hI1, hC1, hg1⟩ := gwalk hpre hP.ht hI hP.gath rfl hwf (by rw [r1]; rfl) hm1 ww1
      (wavoid hP.ht) (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩)
      (by simp only [kept] at k1 ⊢; simp_all)
      (by rw [v1, hz]; rfl)
    refine ⟨hpc1, (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 8), hI1, hC1 _ _ _ hP.cur, by omega,
      hm1.regs .rdx _ dx1, (hm1.regs .rax _ ax1).trans ?_, (hm1.regs .rcx _ cx1).trans ?_, hg1⟩
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .rax) = _
      rw [hP.rax, ax_eval, show 1024 * c + i + 16 * t + 16 = 1024 * c + i + 16 * (t + 1) by omega]
    · show BinOp.apply .sub .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 18446744073709551488) = _
      rw [hP.rcx, cx_eval, show 1024 * c + i + 16 * t + 16 = 1024 * c + i + 16 * (t + 1) by omega]

/-- **The first copy**, from the gather's last leaf: the 64 words in `transpose64`'s buffer. -/
theorem gcallW {k : Nat} (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) {m : MachineData}
    (hpre : Pre m) {j c i : Nat} {env : Env} {st : MachineState} (hcf : CallFrame m (Fb m) (wsC m j c) st.data)
    (hI : In m j c i st) (hC : Cur m st.data.dmem j c i 0)
    (hg : ∀ t < 64, word st.data.dmem (Fb m + BitVec.ofNat 64 (128 + 8 * t)) = gw m j c i t)
    (hpc : Stop.Ok env k st (.call "memcpy" 123)) (hsp : rspOf st.data = Fb m)
    (hdi : st.data.regs.get64 .rdi = Fb m + BitVec.ofNat 64 688)
    (hsi : st.data.regs.get64 .rsi = Fb m + BitVec.ofNat 64 128)
    (hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 512) (h14 : st.data.regs.get64 .r14 = Fb m + BitVec.ofNat 64 688) :
    Eventually (wstep (Wt m)) (P123 k m j c i) st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  refine mc_stepW hmc hpre hcf hpc hsp (o := 688) (os := 128) rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) hdi hsi hdx fun st2 hpc2 hsp2 hcs hcf2 hf2 hb => ?_
  have h688 : (Fb m + BitVec.ofNat 64 688).toNat = (Fb m).toNat + 688 := toNat_add_ofNat _ _ (by omega)
  have h40 : (Fb m - BitVec.ofNat 64 40).toNat = (Fb m).toNat - 40 := toNat_below (by omega)
  obtain ⟨hI2, hC2⟩ := In.after hpre hI hcf2 (hcs .rbx rfl) (hcs .rbp rfl) (hcs .r13 rfl) (hcs .r15 rfl) hf2
    fun p hp => by
      rcases hp with h | h
      · rw [inRange_iff (by omega), h688] at h; omega
      · rw [inRange_iff (by omega), h40] at h; omega
  obtain ⟨hmF1, -⟩ := mapF hpre hcf.kept
  obtain ⟨hmF2, -⟩ := mapF hpre hcf2.kept
  refine .done _ ⟨hpc2, hsp2, hI2, hC2 _ _ _ hC, (hcs .r14 rfl).trans h14, fun t ht => ?_⟩
  have e := word_of_bytesOf hb
    (frame_part hmF1 (by unfold NoWrap; omega) (Kept.refl _) (o := 128) (n := 512) (by omega) (by decide)).1
    (frame_part hmF2 (by unfold NoWrap; omega) (Kept.refl _) (o := 688) (n := 512) (by omega) (by decide)).1
    (o := 8 * t) (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add] at e
  rw [e, hg t ht]

/-- **A word's read, before the last.** -/
theorem sBW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j c i t : Nat} (ht : t < 63)
    (st : MachineState) (hP : P102 k m j c i t st) : Eventually (wstep (Wt m)) (P111 k m j c i (t + 1)) st := by
  obtain ⟨l0, hw, hok⟩ := wB_some (t := t) (by omega)
  simp only [ht, ↓reduceIte] at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨r0, hl1⟩ := hok
  unfold nextLeaf at hl1
  ok_split hl1 with s1 k1 ax1 cx1 dx1 sp1 v1 ww1
  have hI := hP.inn
  have hk := hI.cf.kept
  have hge := hI.ge
  have hlt := hI.lt
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hin := hP.hin
  obtain ⟨he1, he2, he3⟩ := elemW hpre hge hlt hin
  have w1 := hpre.wNw
  have w2 := hpre.wK
  have w3 := hpre.wO
  have o1 := hpre.oNw
  unfold NoWrap at w1 o1 hnF
  unfold Apart at w2 w3
  have hmE : Mapped st.data.dmem (wP m j + BitVec.ofNat 64 (8 * (1024 * c + i + 16 * t))) 8 :=
    (mapped_sub hpre.wMap hpre.wNw (by omega) (by omega)).of_kept hk
  let E := Env.ofMachine st.data [(Fb m, 1256), (wP m j + BitVec.ofNat 64 (8 * (1024 * c + i + 16 * t)), 8)]
    (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E (SB t) st.data := by
    have h0 : Match E (init [1256, 8] [(.rsp, .ptr 0 8), (.rdx, .lit t)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hP.rsp.trans (eval_ptr rfl 8).symm, hP.rdx, trivial⟩ trivial trivial trivial
    exact h0.withAlias (x := .reg .rcx) (r := 1) (o := 0) (by
      show st.data.regs.get64 .rcx = _
      rw [hP.rcx, Env.base_eq (n := 8) rfl]
      simp)
  have hv : E.load 1 0 8 = gw m j c i t := by
    rw [load_eq (r := 1) rfl hmE (by decide), BitVec.add_zero, he3]
    exact keepRd hpre (j := j + 1) (by omega) hI.frame (by unfold NoWrap; omega) (by unfold Apart; omega)
      (by unfold Apart; omega)
  refine walk_thenW hp hw hwf (by simp only [AllOf, s1, Stop.RetOk, and_self]) (allWithin_box hw (wB_w t (by omega)) (r
      := 0) (lo := 0) (hi := 1248) rfl (by decide) (covF hpre)) hP.pc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  rw [s1] at hpc1
  obtain ⟨hcf, hI1, hC1, hg1⟩ := gwalk hpre hP.ht hI hP.gath rfl hwf (by rw [beq_iff_eq.mp r0]; rfl) hm1 ww1
    (wavoid hP.ht) (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩)
    (by simp only [kept] at k1 ⊢; simp_all) (by rw [v1]; exact hv)
  refine ⟨hpc1, (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 8), hI1, hC1 _ _ _ hP.cur, by omega,
    hm1.regs .rdx _ dx1, (hm1.regs .rax _ ax1).trans ?_, (hm1.regs .rcx _ cx1).trans ?_, hg1⟩
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .rax) = _
    rw [hP.rax, ax_eval, show 1024 * c + i + 16 * t + 16 = 1024 * c + i + 16 * (t + 1) by omega]
  · show BinOp.apply .sub .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 18446744073709551488) = _
    rw [hP.rcx, cx_eval, show 1024 * c + i + 16 * t + 16 = 1024 * c + i + 16 * (t + 1) by omega]

/-- **Word 63's head**: its read, or a zero gathered and the first copy. -/
theorem sALW {k : Nat} (hp : Placed code k) (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {j c i : Nat} (st : MachineState) (hP : P111 k m j c i 63 st) :
    Eventually (wstep (Wt m)) (fun st' => P102 k m j c i 63 st' ∨ P123 k m j c i st') st := by
  obtain ⟨l0, l1, hw, hok⟩ := wA_some (t := 63) (by decide)
  simp only [Nat.lt_irrefl, ↓reduceIte] at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨hok, hl1⟩ := hok
  unfold callLeaf at hl1
  ok_split hok with s0 c0 c1 k0 dx0 sp0 m0 r0 r1
  ok_split hl1 with s1 k1 di1 si1 dx1 sp1 h14 ra1 v1 ww1
  have hI := hP.inn
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmF, hnF⟩ := mapF hpre hI.cf.kept
  have hx := idx_lt hpre hI.hc hI.hi hP.ht
  let E := Env.ofMachine st.data [(Fb m, 1256)] (fun _ => 0) (Host.addrOf (k + 123)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E (SA 63) st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hP.rsp.trans (eval_ptr rfl 8).symm, hP.rdx, trivial⟩ trivial trivial trivial
  have hlt := lt_eval (E := E) hx hP.rax hI.rbx
  refine walk_thenW hp hw hwf (by simp only [AllOf, s0, s1, Stop.RetOk]; exact ⟨trivial, rfl, trivial⟩) (allWithin_box
      hw (wA_w 63 (by decide)) (r := 0) (lo := 0) (hi := 1248) rfl (by decide) (covF hpre)) hP.pc hm
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inl ?_), fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · rw [c0] at hc
    rw [s0] at hpc1
    have hin : 1024 * c + i + 16 * 63 < (word m.dmem (cw m 16)).toNat := by
      have h : ltS.eval E = true := hc.1
      rw [hlt] at h
      exact of_decide_eq_true h
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf m0
    have hkr : ∀ q ∈ [Reg64.rax, .rbx, .rcx, .rbp, .r12, .r13, .r14, .r15],
        st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp k0 q hq))
    have hcf : CallFrame m (Fb m) (wsC m j c) st1.data := hI.cf.keep (SameOutside.of_eq hd (fun _ => False))
      (fun _ _ _ _ h => h) hm1.df (hm1.kept hwf)
    obtain ⟨hI1, hC1⟩ := In.after hpre hI hcf (hkr .rbx (by simp)) (hkr .rbp (by simp)) (hkr .r13 (by simp))
      (hkr .r15 (by simp)) (SameOutside.of_eq hd (fun _ => False)) fun p hp => hp.elim
    exact ⟨hpc1, (hm1.regs .rsp _ sp0).trans (eval_ptr rfl 8), hI1, hC1 _ _ _ hP.cur, hP.ht, hin,
      hm1.regs .rdx _ dx0, (hkr .rax (by simp)).trans hP.rax, (hkr .rcx (by simp)).trans hP.rcx, hd ▸ hP.gath⟩
  · rw [c1] at hc
    rw [s1] at hpc1
    have hout : ¬1024 * c + i + 16 * 63 < (word m.dmem (cw m 16)).toNat := by
      have h : ltS.eval E = false := hc.1
      rw [hlt] at h
      exact of_decide_eq_false h
    have hz : gw m j c i 63 = 0 := by
      unfold gw nN
      simp only [show ¬16 * (64 * c + 63) + i < (word m.dmem (cw m 16)).toNat by omega, ↓reduceIte]
    obtain ⟨hcf, hI1, hC1, hg1⟩ := gwalk hpre hP.ht hI hP.gath rfl hwf (by rw [r1]; rfl) hm1 ww1 rfl lastL
      (by simp only [kept] at k1 ⊢; simp_all) (by rw [v1, hz]; rfl)
    exact Eventually.monoW (gcallW hmc hpre hcf hI1 (hC1 _ _ _ hP.cur) hg1 hpc1 ((hm1.regs .rsp _ sp1).trans (ptr0 rfl))
      ((hm1.regs .rdi _ di1).trans (eval_ptr rfl 688)) ((hm1.regs .rsi _ si1).trans (eval_ptr rfl 128))
      (hm1.regs .rdx _ dx1) ((hm1.regs .r14 _ h14).trans (eval_ptr rfl 688))) fun _ h => .inr h

/-- **Word 63's read**, then the first copy. -/
theorem sBLW {k : Nat} (hp : Placed code k) (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {j c i : Nat} (st : MachineState) (hP : P102 k m j c i 63 st) :
    Eventually (wstep (Wt m)) (P123 k m j c i) st := by
  obtain ⟨l0, hw, hok⟩ := wB_some (t := 63) (by decide)
  simp only [Nat.lt_irrefl, ↓reduceIte] at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨r0, hl1⟩ := hok
  unfold callLeaf at hl1
  ok_split hl1 with s1 k1 di1 si1 dx1 sp1 h14 ra1 v1 ww1
  have hI := hP.inn
  have hk := hI.cf.kept
  have hge := hI.ge
  have hlt := hI.lt
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hin := hP.hin
  obtain ⟨he1, he2, he3⟩ := elemW hpre hge hlt hin
  have w1 := hpre.wNw
  have w2 := hpre.wK
  have w3 := hpre.wO
  have o1 := hpre.oNw
  unfold NoWrap at w1 o1 hnF
  unfold Apart at w2 w3
  have hmE : Mapped st.data.dmem (wP m j + BitVec.ofNat 64 (8 * (1024 * c + i + 16 * 63))) 8 :=
    (mapped_sub hpre.wMap hpre.wNw (by omega) (by omega)).of_kept hk
  let E := Env.ofMachine st.data [(Fb m, 1256), (wP m j + BitVec.ofNat 64 (8 * (1024 * c + i + 16 * 63)), 8)]
    (fun _ => 0) (Host.addrOf (k + 123)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E (SB 63) st.data := by
    have h0 : Match E (init [1256, 8] [(.rsp, .ptr 0 8), (.rdx, .lit 63)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hP.rsp.trans (eval_ptr rfl 8).symm, hP.rdx, trivial⟩ trivial trivial trivial
    exact h0.withAlias (x := .reg .rcx) (r := 1) (o := 0) (by
      show st.data.regs.get64 .rcx = _
      rw [hP.rcx, Env.base_eq (n := 8) rfl]
      simp)
  have hv : E.load 1 0 8 = gw m j c i 63 := by
    rw [load_eq (r := 1) rfl hmE (by decide), BitVec.add_zero, he3]
    exact keepRd hpre (j := j + 1) (by omega) hI.frame (by unfold NoWrap; omega) (by unfold Apart; omega)
      (by unfold Apart; omega)
  refine walk_thenW hp hw hwf (by simp only [AllOf, s1, Stop.RetOk]; exact ⟨rfl, trivial⟩) (allWithin_box hw (wB_w 63
      (by decide)) (r := 0) (lo := 0) (hi := 1248) rfl (by decide) (covF hpre)) hP.pc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  rw [s1] at hpc1
  obtain ⟨hcf, hI1, hC1, hg1⟩ := gwalk hpre hP.ht hI hP.gath rfl hwf (by rw [beq_iff_eq.mp r0]; rfl) hm1 ww1 rfl
    lastL (by simp only [kept] at k1 ⊢; simp_all) (by rw [v1]; exact hv)
  exact gcallW hmc hpre hcf hI1 (hC1 _ _ _ hP.cur) hg1 hpc1 ((hm1.regs .rsp _ sp1).trans (ptr0 rfl))
    ((hm1.regs .rdi _ di1).trans (eval_ptr rfl 688)) ((hm1.regs .rsi _ si1).trans (eval_ptr rfl 128))
    (hm1.regs .rdx _ dx1) ((hm1.regs .r14 _ h14).trans (eval_ptr rfl 688))

end

end

end X86.Pilot.NC5Model
