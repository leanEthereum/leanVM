module

public import X86.Pilot.EmbedRunFrame

/-!
# `kernels::embed_run` up to the loop: the positions copied, transposed and copied again

The entry and the bounds checks (`wE`, `wA`), the first `memcpy` (`entry`, to `At20`); the transpose (`wB`) and the
second `memcpy` (`toLoop`, to `At108`): the transposed words in the frame from 1184, each byte the positions' byte
`srcB`.
-/

namespace X86.Pilot.EmbedRun

open X86.Sym X86.Code.F.Kernels_embed_run_82bfd8a1 X86.Pilot.VecBytes X86.Pilot.EmbedRunModel X86.Pilot.EmbedRunWalks

@[expose] public section

section
variable [XHostV]

/-- Back from the first `memcpy`: the positions in the frame from 672. -/
structure At20 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 20)
  rsp : rspOf st.data = Fb m + BitVec.ofNat 64 64
  rbx : st.data.regs.get64 .rbx = outA m
  r15 : st.data.regs.get64 .r15 = Fb m + BitVec.ofNat 64 192
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 32
  r13 : st.data.regs.get64 .r13 = m.regs.get64 .r13
  cf : CallFrame m (SA m) (ws m) st.data
  fr : SameOutside m.dmem st.data.dmem (Wr m)
  cp : ∀ n < 512, VecBytes.memByte st.data.dmem (Fb m + BitVec.ofNat 64 (672 + n)) =
    VecBytes.memByte m.dmem (slice m + BitVec.ofNat 64 n)

/-- Back from the second `memcpy`: the transposed words in the frame from 1184. -/
structure At108 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 108)
  rsp : rspOf st.data = Fb m + BitVec.ofNat 64 64
  rbx : st.data.regs.get64 .rbx = outA m
  r12 : st.data.regs.get64 .r12 = Fb m + BitVec.ofNat 64 96
  r14 : st.data.regs.get64 .r14 = Fb m + BitVec.ofNat 64 160
  r15 : st.data.regs.get64 .r15 = Fb m + BitVec.ofNat 64 192
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 32
  r13 : st.data.regs.get64 .r13 = m.regs.get64 .r13
  cf : CallFrame m (SA m) (ws m) st.data
  fr : SameOutside m.dmem st.data.dmem (Wr m)
  tr : ∀ n < 512, VecBytes.memByte st.data.dmem (Fb m + BitVec.ofNat 64 (1184 + n)) =
    VecBytes.memByte m.dmem (slice m + BitVec.ofNat 64 (srcB n - 672))

end

/-! ## The entry -/

theorem alS_eval [Labels] {E : Env} {b : BitVec 64} {n : Nat} (h : E.regions[0]? = some (b, n)) :
    alS.eval E = (b &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 1664 := by
  have h0 : (Sym.ptr 0 0).eval E = b := ptr0 h
  simp only [alS, Sym.eval, BinOp.apply, low_W64, ext_W64] at h0 ⊢
  rw [h0]

theorem jS_eval [Labels] {E : Env} {x : BitVec 64} (h : E.regs .rsi = x) :
    jS.eval E = BitVec.ofNat 64 (8 * x.toNat) := by
  simp only [jS, Sym.eval, BinOp.apply, ext_W64, shiftCount, shiftMask, low, h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits, Nat.reducePow,
    Nat.reduceMod, Nat.reduceAnd, Nat.shiftLeft_eq]
  omega

theorem conds_false [Labels] {E : Env} {j : Nat} (h : jS.eval E = BitVec.ofNat 64 (8 * j)) (hj : 8 * j + 64 ≤ 12800) :
    c1.eval E = false ∧ c2.eval E = false := by
  simp only [c1, c2, SBool.eval, CmpOp.apply, h, low_W64, Sym.eval]
  constructor <;> simp [BitVec.ult, BitVec.toNat_ofNat] <;> omega


/-! ## A `memcpy` of 512 bytes into the frame -/

section
variable [XHostV]

/-- **A copy of 512 bytes into the frame** from a call leaf with RSP at 56: the caller's frame words carried, the
copy, the frame (the destination and `memcpy`'s red zone). -/
theorem mc_step {k i : Nat} (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {m : MachineData}
    (hpre : Pre m) {env : Env} {st : MachineState} (hcf : CallFrame m (SA m) (ws m) st.data)
    (hpc : Stop.Ok env k st (.call "memcpy" i)) (hsp : rspOf st.data = Fb m + BitVec.ofNat 64 56) {o : Nat}
    (ho1 : 64 ≤ o) (ho2 : o + 512 ≤ 1728) (hdi : st.data.regs.get64 .rdi = Fb m + BitVec.ofNat 64 o) {s : BitVec 64}
    (hsi : st.data.regs.get64 .rsi = s) (hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 512)
    (hsm : Mapped st.data.dmem s 512) (hsn : NoWrap s 512) (hsa : Apart s 512 (Fb m + BitVec.ofNat 64 o) 512)
    (hsz : Apart s 512 (Fb m + BitVec.ofNat 64 16) 48) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = Fb m + BitVec.ofNat 64 64 →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) → CallFrame m (SA m) (ws m) st'.data →
      SameOutside st.data.dmem st'.data.dmem
        (fun a => InRange (Fb m + BitVec.ofNat 64 o) 512 a ∨ InRange (Fb m + BitVec.ofNat 64 16) 40 a) →
      X86.bytesOf st'.data.dmem (Fb m + BitVec.ofNat 64 o) 512 = X86.bytesOf st.data.dmem s 512 →
      Eventually (stepX) R st') :
    Eventually (stepX) R st := by
  obtain ⟨hsa', ht, hg, hfb, hr8⟩ := geo hpre
  have hl := hpre.kLo
  have hk := hcf.kept
  have hdst : Memcpy.dst st.data = Fb m + BitVec.ofNat 64 o := hdi
  have hsrc : Memcpy.src st.data = s := hsi
  have hlen : Memcpy.len st.data = 512 := by
    show (st.data.regs.get64 .rdx).toNat = 512
    rw [hdx]
    rfl
  have hfn : (Fb m + BitVec.ofNat 64 16).toNat = (Fb m).toNat + 16 := nat_add (by omega)
  have hzone : Memcpy.zone st.data = Fb m + BitVec.ofNat 64 16 := by
    unfold Memcpy.zone
    rw [hsp]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by rw [nat_add (by omega)]; omega), nat_add (by omega), hfn]
    omega
  obtain ⟨hdm, hdn⟩ := stk hpre hk (b := Fb m + BitVec.ofNat 64 o) (n := 512) (by rw [nat_add (by omega)]; omega)
    (by rw [nat_add (by omega)]; omega)
  obtain ⟨hzm, hzn⟩ := stk hpre hk (b := Fb m + BitVec.ofNat 64 16) (n := 48) (by omega) (by omega)
  have hP : Memcpy.Pre st.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdst, hlen]; exact hdm
    · rw [hdst, hlen]; exact hdn
    · rw [hsrc, hlen]; exact hsm
    · rw [hsrc, hlen]; exact hsn
    · rw [hdst, hsrc, hlen]; exact hsa.symm
    · rw [hzone]; exact hzm
    · rw [hzone]; exact hzn
    · rw [hdst, hlen, hzone]
      unfold Apart
      rw [nat_add (by omega), hfn]
      omega
    · rw [hsrc, hlen, hzone]; exact hsz
    · rw [hsp, nat_add (by omega)]; omega
    · exact hcf.df.trans hpre.df
  refine CallFrame.step hcf hpc hmc hP (X := fun a => InRange (Fb m + BitVec.ofNat 64 o) 512 a ∨
    InRange (Fb m + BitVec.ofNat 64 16) 40 a) (fun d' hq => ⟨hq.2.2.1.mono fun a h => by
      rwa [hdst, hlen, hzone] at h, hq.2.2.2⟩) (fun p hp j hj => ?_) fun st' hpc' hsp' hq hcf' hcs => ?_
  · have hp40 : p.1 ≤ 40 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rintro (h | h) <;> revert h <;> range_omega
  · refine cont st' hpc' (rsp_back hsp hsp') hcs hcf' (hq.2.2.1.mono fun a h => by rwa [hdst, hlen, hzone] at h) ?_
    have hb := hq.1
    rwa [hdst, hsrc, hlen] at hb

end

/-! ## To the first copy's return -/

section
variable [XHostV]

omit [XHostV] in
/-- Bytes the function never writes are the caller's. -/
theorem memByte_keep {m : MachineData} {d : DataMem} (hf : SameOutside m.dmem d (Wr m)) {a : BitVec 64}
    (h : ¬Wr m a) : VecBytes.memByte d a = VecBytes.memByte m.dmem a := by
  unfold VecBytes.memByte
  rw [hf a h]

/-- **The entry**: the pushes, the alignment, the checks, the first copy. -/
theorem entry {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) : Eventually (stepX) (At20 k m) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hsa, ht, hg, hfb, hr8⟩ := geo hpre
  have hl := hpre.kLo
  have hj := hpre.jB
  have hbk := hpre.bk
  have hbn := hpre.bNw
  unfold Apart at hbk
  unfold NoWrap at hbn
  obtain ⟨hmS, hnS⟩ := stk hpre (Kept.refl _) (b := SA m) (n := 48) (by omega) (by omega)
  have hwf : (Env.ofMachine m [(SA m, 48)]).WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (Env.ofMachine m [(SA m, 48)]) SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 40).trans (below_add _ _)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with hsp1 hbp1 hk1 hpush1 hww1 hr1
  ok_split wA_ok with hsi0 hsi1 hdi2 hsi2 hdx2 hsp2 hbx2 h152 hk2 hww2 hr2
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hkp1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hrsp1 : rspOf st1.data = G m := (hm1.regs .rsp _ hsp1).trans (alS_eval rfl)
  have hrbp1 : st1.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 32 := (hm1.regs .rbp _ hbp1).trans (eval_ptr rfl 32)
  have hreg1 : ∀ q ∈ [Reg64.rdi, .rsi, .rdx, .r13], st1.data.regs.get64 q = m.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk1 q hq))
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (SA m) 40) := by
    have h := hm1.sameOutside_range hwf hww1 (r := 0) (sz := 48) (lo := 0) (hi := 40) rfl (hnS.mono (by decide))
      (by decide)
    simpa using h
  have hcf1 : CallFrame m (SA m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hkp1⟩
    have hw : ∀ i < 5, word st1.data.dmem (SA m + BitVec.ofNat 64 (8 * i)) =
        m.regs.get64 ([Reg64.rbx, .r12, .r14, .r15, .rbp].getD i .rax) := fun i hi => by
      rw [hm1.word hwf (r := 0) (o := 8 * i) (sz := 48) (by rw [hr1]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp hpush1 i (List.mem_range.mpr hi))]
      rfl
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hw 0 (by decide)
    · exact hw 1 (by decide)
    · exact hw 2 (by decide)
    · exact hw 3 (by decide)
    · exact hw 4 (by decide)
    · show word st1.data.dmem (SA m + BitVec.ofNat 64 40) = word m.dmem (rspOf m)
      rw [hf1.word fun i hi h => by revert h; range_omega]
      exact congrArg (word m.dmem) (below_add _ _)
  obtain ⟨hmF, hnF⟩ := stk hpre hkp1 (b := Fb m) (n := 1728) (by omega) (by omega)
  have hwfA : (Env.ofMachine st1.data [(Fb m, 1728)] (fun _ => 0) (Host.addrOf (k + 20)).toBitVec).WF :=
    Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hGF : G m = Fb m + BitVec.ofNat 64 64 := (below_add _ _).symm
  have hmA : Match (Env.ofMachine st1.data [(Fb m, 1728)] (fun _ => 0) (Host.addrOf (k + 20)).toBitVec)
      EmbedRunWalks.SA st1.data := by
    have h0 : Match (Env.ofMachine st1.data [(Fb m, 1728)] (fun _ => 0) (Host.addrOf (k + 20)).toBitVec)
        (init [1728] [(.rsp, .ptr 0 64)]) st1.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hrsp1.trans hGF).trans (eval_ptr rfl 64).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by align_omega)
  have hrsi : st1.data.regs.get64 .rsi = m.regs.get64 .rsi := hreg1 .rsi (by simp)
  have hjv := jS_eval (E := Env.ofMachine st1.data [(Fb m, 1728)] (fun _ => 0) (Host.addrOf (k + 20)).toBitVec) hrsi
  obtain ⟨hc1, hc2⟩ := conds_false hjv (by unfold jOf at hj; omega)
  refine walk_then hp wA hwfA (by walk_ret) hpc1 hmA ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st2 ⟨hm2, _, hpc2⟩ => ?_, trivial⟩
  · have h : c1.eval _ = true := hc.1
    rw [hc1] at h
    cases h
  · have h : c2.eval _ = true := hc.1
    rw [hc2] at h
    cases h
  have hkp2 : Kept m.dmem st2.data.dmem := hkp1.trans (hm2.kept hwfA)
  have hf2 : SameOutside st1.data.dmem st2.data.dmem (InRange (Fb m + BitVec.ofNat 64 56) 8) := by
    have h := hm2.sameOutside_range hwfA hww2 (r := 0) (sz := 1728) (lo := 56) (hi := 64) rfl (hnF.mono (by decide))
      (by decide)
    simpa using h
  have hcf2 : CallFrame m (SA m) (ws m) st2.data := hcf1.keep hf2 (fun p hp j hj h => by
    have hp40 : p.1 ≤ 40 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    revert h; range_omega) hm2.df (hm2.kept hwfA)
  have hsrc : st2.data.regs.get64 .rsi = slice m := by
    rw [hm2.regs .rsi _ hsi2]
    simp only [srcS, Sym.eval, BinOp.apply, low_W64, ext_W64, hjv]
    rw [show (Env.ofMachine st1.data [(Fb m, 1728)] (fun _ => 0) (Host.addrOf (k + 20)).toBitVec).regs .rdi =
      m.regs.get64 .rdi from hreg1 .rdi (by simp)]
    unfold slice P
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits, Nat.reducePow, Nat.reduceMod]
    unfold jOf
    omega
  have hf12 : SameOutside m.dmem st2.data.dmem (Wr m) := (hf1.trans hf2).mono fun a h => by
    rcases h with h | h
    · exact wr_T hpre (by revert h; range_omega) (by revert h; range_omega)
    · exact wr_T hpre (by revert h; range_omega) (by revert h; range_omega)
  have hsm : Mapped st2.data.dmem (slice m) 512 := hpre.bMap.of_kept hkp2
  refine mc_step hmc hpre hcf2 hpc2 ((hm2.regs .rsp _ hsp2).trans (eval_ptr rfl 56)) (o := 672) (by decide) (by decide)
    ((hm2.regs .rdi _ hdi2).trans (eval_ptr rfl 672)) hsrc (hm2.regs .rdx _ hdx2) hsm hpre.bNw
    (by unfold Apart; rw [nat_add (by omega)]; omega) (by unfold Apart; rw [nat_add (by omega)]; omega)
    fun st3 hpc3 hsp3 hcs3 hcf3 hf3 hb3 => .done _ ⟨hpc3, hsp3, ?_, ?_, ?_, ?_, hcf3, ?_, fun n hn => ?_⟩
  · rw [hcs3 .rbx rfl, hm2.regs .rbx _ hbx2]
    exact hreg1 .rdx (by simp)
  · rw [hcs3 .r15 rfl, hm2.regs .r15 _ h152]
    exact eval_ptr rfl 192
  · rw [hcs3 .rbp rfl, hm2.regs .rbp _ (beq_iff_eq.mp (List.all_eq_true.mp hk2 .rbp (by simp)))]
    exact hrbp1
  · rw [hcs3 .r13 rfl, hm2.regs .r13 _ (beq_iff_eq.mp (List.all_eq_true.mp hk2 .r13 (by simp)))]
    exact hreg1 .r13 (by simp)
  · refine hf12.trans hf3 |>.mono fun a h => ?_
    rcases h with h | h | h
    · exact h
    · exact wr_T hpre (by revert h; range_omega) (by revert h; range_omega)
    · exact wr_T hpre (by revert h; range_omega) (by revert h; range_omega)
  · rw [add_ofNat_add, memByte_of_bytesOf hb3 hn]
    exact memByte_keep hf12 (not_wr hpre hpre.bNw hpre.bo hpre.bk hn)

end

/-! ## The transpose and the second copy -/

/-- A byte a walk moved, by `symBitF`. -/
theorem movedF [Labels] {E : Env} {S : SState} {st : MachineData} (hm : Match E S st) (hwf : E.WF) {r o sz : Nat}
    (hr : S.regions[r]? = some sz) (ho : o < sz) {f r' o' : Nat}
    (h : ∀ t < 8, symBitF f (loadSym S.mem r o 1) t = some ⟨false, [.bit r' o' t]⟩) :
    VecBytes.memByte st.dmem (E.base r + BitVec.ofNat 64 o) =
      VecBytes.memByte E.mem0 (E.base r' + BitVec.ofNat 64 o') := by
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  rw [region_bitF hm hwf hr ho (h t ht) ht]
  simp [NF.eval, xorAll, Atom.eval]

section
variable [XHostV]

/-- **The transpose and the second copy.** -/
theorem toLoop {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) (st : MachineState) (hA : At20 k m st) :
    Eventually (stepX) (At108 k m) st := by
  obtain ⟨hsa, ht, hg, hfb, hr8⟩ := geo hpre
  have hl := hpre.kLo
  have hkp := hA.cf.kept
  obtain ⟨hmF, hnF⟩ := stk hpre hkp (b := Fb m) (n := 1728) (by omega) (by omega)
  have hbt := (tabs_kept hpre hA.fr).1
  have h0m : (t0A, 32) ∈ allTabs := List.mem_cons_self
  have ht0n : NoWrap t0A 32 := hpre.tNw _ h0m
  have ht0 : Apart t0A 32 (T m) 1808 := (hpre.tOut _ h0m).2.2
  unfold Apart at ht0
  have hwfB : (Env.ofMachine st.data [(Fb m, 1728), (t0A, 32)] (fun _ => 0) (Host.addrOf (k + 108)).toBitVec).WF :=
    Env.wf_of ⟨⟨hmF, hnF⟩, ⟨Mapped.of_bytesAt hbt, ht0n⟩, trivial⟩
      (List.pairwise_pair.mpr (by show Apart (Fb m) 1728 t0A 32; unfold Apart; omega))
  have hmB : Match (Env.ofMachine st.data [(Fb m, 1728), (t0A, 32)] (fun _ => 0) (Host.addrOf (k + 108)).toBitVec)
      SB st.data := by
    have h0 : Match (Env.ofMachine st.data [(Fb m, 1728), (t0A, 32)] (fun _ => 0) (Host.addrOf (k + 108)).toBitVec)
        (init [1728, 32] [(.rsp, .ptr 0 64), (.r15, .ptr 0 192)] [(".LCPI.Kernels_embed_run_82bfd8a1.0", 1)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 64).symm, hA.r15.trans (eval_ptr rfl 192).symm,
        trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    have hal := hpre.al0
    exact ((h0.withAlign (r := 0) (k := 5) (by align_omega)).withAlign (r := 1) (k := 5)
      (by align_omega)).withKnownTable
      (r := 1) (by rw [Env.base_eq (b := t0A) (n := 32) rfl]; exact hbt) t0_known
  ok_split wB_ok with hdi hsi hdx hsp h12 h14 h15 hk hww hr
  refine walk_then hp wB hwfB (by walk_ret) hA.pc hmB ⟨fun st2 ⟨hm2, _, hpc2⟩ => ?_, trivial⟩
  have hf2 := X86.Match.sameOutside_lim hm2 hwfB hww (r := 0) (b := Fb m) (sz := 1728) rfl hnF (by decide)
  have hcf2 : CallFrame m (SA m) (ws m) st2.data := hA.cf.keep hf2 (fun p hp j hj ⟨q, hq, h⟩ => by
    have hp40 : p.1 ≤ 40 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> revert h <;> range_omega) hm2.df (hm2.kept hwfB)
  have hfr2 : SameOutside m.dmem st2.data.dmem (Wr m) := (hA.fr.trans hf2).mono fun a h => by
    rcases h with h | ⟨q, hq, h⟩
    · exact h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;>
        exact wr_T hpre (by revert h; range_omega) (by revert h; range_omega)
  have hkp2 : Kept m.dmem st2.data.dmem := hcf2.kept
  have hreg : ∀ q ∈ [Reg64.rbx, .rbp, .r13], st2.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm2.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk q hq))
  obtain ⟨hsm, hsn⟩ := stk hpre hkp2 (b := Fb m + BitVec.ofNat 64 160) (n := 512) (by rw [nat_add (by omega)]; omega)
    (by rw [nat_add (by omega)]; omega)
  refine mc_step hmc hpre hcf2 hpc2 ((hm2.regs .rsp _ hsp).trans (eval_ptr rfl 56)) (o := 1184) (by decide)
    (by decide) ((hm2.regs .rdi _ hdi).trans (eval_ptr rfl 1184)) ((hm2.regs .rsi _ hsi).trans (eval_ptr rfl 160))
    (hm2.regs .rdx _ hdx) hsm hsn (by unfold Apart; rw [nat_add (by omega), nat_add (by omega)]; omega)
    (by unfold Apart; rw [nat_add (by omega), nat_add (by omega)]; omega)
    fun st3 hpc3 hsp3 hcs3 hcf3 hf3 hb3 => .done _ ⟨hpc3, hsp3, ?_, ?_, ?_, ?_, ?_, ?_, hcf3, ?_, fun n hn => ?_⟩
  · rw [hcs3 .rbx rfl, hreg .rbx (by simp)]
    exact hA.rbx
  · rw [hcs3 .r12 rfl, hm2.regs .r12 _ h12]
    exact eval_ptr rfl 96
  · rw [hcs3 .r14 rfl, hm2.regs .r14 _ h14]
    exact eval_ptr rfl 160
  · rw [hcs3 .r15 rfl, hm2.regs .r15 _ h15]
    exact eval_ptr rfl 192
  · rw [hcs3 .rbp rfl, hreg .rbp (by simp)]
    exact hA.rbp
  · rw [hcs3 .r13 rfl, hreg .r13 (by simp)]
    exact hA.r13
  · refine (hfr2.trans hf3).mono fun a h => ?_
    rcases h with h | h | h
    · exact h
    · exact wr_T hpre (by revert h; range_omega) (by revert h; range_omega)
    · exact wr_T hpre (by revert h; range_omega) (by revert h; range_omega)
  · have hs : srcB n - 672 < 512 := by unfold srcB; omega
    have hmv : VecBytes.memByte st2.data.dmem (Fb m + BitVec.ofNat 64 (160 + n)) =
        VecBytes.memByte st.data.dmem (Fb m + BitVec.ofNat 64 (srcB n)) :=
      movedF (E := Env.ofMachine st.data [(Fb m, 1728), (t0A, 32)] (fun _ => 0) (Host.addrOf (k + 108)).toBitVec)
        (r := 0) (r' := 0) (o' := srcB n) hm2 hwfB (by rw [hr]; rfl) (by omega) fun t ht =>
        beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp wB_moved n (List.mem_range.mpr hn)) t
          (List.mem_range.mpr ht))
    obtain ⟨s', hs', hs'l⟩ : ∃ s', srcB n = 672 + s' ∧ s' < 512 := ⟨srcB n - 672, by unfold srcB; omega, hs⟩
    rw [add_ofNat_add, memByte_of_bytesOf hb3 hn, ← add_ofNat_add, hmv, hs', Nat.add_sub_cancel_left]
    exact hA.cp _ hs'l

end

end

end X86.Pilot.EmbedRun
