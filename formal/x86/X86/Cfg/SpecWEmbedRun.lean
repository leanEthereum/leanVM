module

public import X86.Pilot.EmbedRun
public import X86.Cfg.SpecWMemcpy

/-!
# `kernels::embed_run`, every step's writes confined

`Wt m`, what `Post` frames: the output and the stack below the return address (`Wr`). The pushes write the saves'
area (`covSA`), the frame walks the frame (`covFb`), each turn the frame and the output (`covEC`); `memcpy`'s window
is its destination and red zone in the frame (`mcWin`).
-/

namespace X86.Pilot.EmbedRunWalks

open X86.Sym X86.Code.F.Kernels_embed_run_82bfd8a1 X86.Pilot.VecBytes X86.Pilot.EmbedRunModel

@[expose] public section

theorem wE_w : allWithin (run code jumps [9] 0 SE) [(0, 0, 40)] = true := by decide +kernel
theorem wA_w : allWithin (run code jumps [] 9 SA) [(0, 0, 1728)] = true := by decide +kernel
theorem wB_w : allWithin (run code jumps [] 20 SB) [(0, 0, 1728)] = true := by decide +kernel
theorem wS_nil : allWithin (run code jumps [122] 108 SC) [] = true := by decide +kernel
theorem wT_w : ∀ c < 8, allWithin (wT c) [(0, 0, 1728), (1, 0, 2048)] = true := by decide +kernel

end

end X86.Pilot.EmbedRunWalks

namespace X86.Pilot.EmbedRun

open X86.Sym X86.Code.F.Kernels_embed_run_82bfd8a1 X86.Pilot.VecBytes X86.Pilot.EmbedRunModel X86.Pilot.EmbedRunWalks

@[expose] public section

section
variable [XHostV]

/-- What every step may write: the output, the stack below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := Wr m

theorem covSA {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (SA m).toNat + 0 ≤ q.toNat → q.toNat < (SA m).toNat + 40 → Wt m q := by
  obtain ⟨hsa, ht, hg, hfb, hr8⟩ := geo hpre
  have hl := hpre.kLo
  exact fun q h1 h2 => wr_T hpre (by omega) (by omega)

theorem covFb {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (Fb m).toNat + 0 ≤ q.toNat → q.toNat < (Fb m).toNat + 1728 → Wt m q := by
  obtain ⟨hsa, ht, hg, hfb, hr8⟩ := geo hpre
  have hl := hpre.kLo
  exact fun q h1 h2 => wr_T hpre (by omega) (by omega)

/-- A turn's writes: the frame (region 0) and the output (region 1). -/
theorem covEC {m : MachineData} (hpre : Pre m) {env : Env} (h0 : env.regions[0]? = some (Fb m, 1728))
    (h1 : env.regions[1]? = some (outA m, 2048)) :
    ∀ p ∈ [((0 : Nat), (0 : Nat), (1728 : Nat)), (1, 0, 2048)], ∀ b sz, env.regions[p.1]? = some (b, sz) →
      ∀ a : BitVec 64, b.toNat + p.2.1 ≤ a.toNat → a.toNat < b.toNat + p.2.2 → Wt m a := by
  intro p hp b sz hb a ha1 ha2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact covFb hpre a ha1 ha2
  · rw [h1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact wr_O hpre (by simpa using ha1) ha2

/-- `memcpy`'s window, a copy into frame bytes `o .. o + 512` with its red zone at 16. -/
theorem mcWin {m : MachineData} (hpre : Pre m) {o : Nat} (ho1 : 64 ≤ o) (ho2 : o + 512 ≤ 1728) {d : MachineData}
    (hdst : Memcpy.dst d = Fb m + BitVec.ofNat 64 o) (hlen : Memcpy.len d = 512)
    (hzone : Memcpy.zone d = Fb m + BitVec.ofNat 64 16) : ∀ p, Memcpy.Wt d p → Wt m p := by
  obtain ⟨hsa, ht, hg, hfb, hr8⟩ := geo hpre
  have hl := hpre.kLo
  intro p hp
  rcases hp with h | h
  · rw [hdst, hlen, inRange_iff (by rw [nat_add (by omega)]; omega), nat_add (by omega)] at h
    exact covFb hpre p (by omega) (by omega)
  · rw [hzone, inRange_iff (by rw [nat_add (by omega)]; omega), nat_add (by omega)] at h
    exact covFb hpre p (by omega) (by omega)

/-- **A copy of 512 bytes into the frame** from a call leaf with RSP at 56: the caller's frame words carried, the
copy, the frame (the destination and `memcpy`'s red zone). -/
theorem mc_stepW {k i : Nat} (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) {m : MachineData}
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
      Eventually (wstep (Wt m)) R st') :
    Eventually (wstep (Wt m)) R st := by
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
  refine CallFrame.stepW hcf hpc hmc hP (mcWin hpre ho1 ho2 hdst hlen hzone)
    (X := fun a => InRange (Fb m + BitVec.ofNat 64 o) 512 a ∨
    InRange (Fb m + BitVec.ofNat 64 16) 40 a) (fun d' hq => ⟨hq.2.2.1.mono fun a h => by
      rwa [hdst, hlen, hzone] at h, hq.2.2.2⟩) (fun p hp j hj => ?_) fun st' hpc' hsp' hq hcf' hcs => ?_
  · have hp40 : p.1 ≤ 40 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rintro (h | h) <;> revert h <;> range_omega
  · refine cont st' hpc' (rsp_back hsp hsp') hcs hcf' (hq.2.2.1.mono fun a h => by rwa [hdst, hlen, hzone] at h) ?_
    have hb := hq.1
    rwa [hdst, hsrc, hlen] at hb

/-- **The entry**: the pushes, the alignment, the checks, the first copy. -/
theorem entryW {k : Nat} (hp : Placed code k) (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    {m : MachineData} (hpre : Pre m) : Eventually (wstep (Wt m)) (At20 k m) ⟨m, Host.addrOf k⟩ := by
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
  refine walk_thenW hp wE hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 40) wE wE_w rfl (by decide) (covSA hpre)) rfl hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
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
  refine walk_thenW hp wA hwfA (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 1728) wA wA_w rfl (by decide) (covFb hpre)) hpc1 hmA
      ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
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
  refine mc_stepW hmc hpre hcf2 hpc2 ((hm2.regs .rsp _ hsp2).trans (eval_ptr rfl 56)) (o := 672) (by decide) (by decide)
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

/-- **The transpose and the second copy.** -/
theorem toLoopW {k : Nat} (hp : Placed code k) (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    {m : MachineData} (hpre : Pre m) (st : MachineState) (hA : At20 k m st) :
    Eventually (wstep (Wt m)) (At108 k m) st := by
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
  refine walk_thenW hp wB hwfB (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 1728) wB wB_w rfl (by decide) (covFb hpre)) hA.pc hmB
      ⟨fun st2 ⟨hm2, _, hpc2⟩ => ?_, trivial⟩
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
  refine mc_stepW hmc hpre hcf2 hpc2 ((hm2.regs .rsp _ hsp).trans (eval_ptr rfl 56)) (o := 1184) (by decide)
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

/-- **The loop's setup**: the vector registers loaded, the head of turn 0. -/
theorem setupW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hA : At108 k m st) : Eventually (wstep (Wt m)) (TH k m 0) st := by
  have hwf := wf_EC hpre hA.cf.kept hA.fr
  have hm : Match (EC m st.data) SC st.data := match_base hpre hA.fr ⟨hA.rsp.trans (eval_ptr rfl 64).symm,
    hA.r15.trans (eval_ptr rfl 192).symm, hA.r12.trans (eval_ptr rfl 96).symm, hA.r14.trans (eval_ptr rfl 160).symm,
    hA.rbx.trans (ptr0 rfl).symm, hA.rbp.trans (eval_ptr rfl 32).symm, trivial⟩
  ok_split wS_ok with hhead hmem
  refine walk_thenW hp wS hwf (by walk_ret) (allWithin_cov wS wS_nil nofun) hA.pc hm
    ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  obtain ⟨hsp, h15, h12, h14, hbx, hbp, hax, hcx, h13, hvr, -⟩ := head_of hm' hhead
  have hsame : SameOutside st.data.dmem st'.data.dmem (fun _ => False) :=
    (hm'.sameOutside_within hwf (lim := [])
      (by show writesWithin wS.S0 [] = true; unfold writesWithin; rw [hmem]; rfl)).mono fun a ⟨q, hq, _⟩ => by
        simp at hq
  refine ⟨hpc', by decide, hsp, h15, h12, h14, hbx, hbp, hax, hcx, h13.trans hA.r13, hvr,
    hA.cf.keep hsame (fun _ _ _ _ h => h) hm'.df (hm'.kept hwf), (hA.fr.trans hsame).mono fun a h => h.elim id
      False.elim, fun n hn => ?_, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
  rw [← hA.tr n hn]
  unfold VecBytes.memByte
  rw [hsame _ id]

/-- **A turn**: its four outputs; the next turn's head, or, after the last, the return. -/
theorem turnW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {c : Nat} (st : MachineState)
    (hH : TH k m c st) : Eventually (wstep (Wt m)) (fun st' => Ret m st' ∨ TH k m (c + 1) st') st := by
  obtain ⟨hsa, ht, hg, hfb, hr8⟩ := geo hpre
  have hl := hpre.kLo
  have hon := hpre.oNw
  have hok := hpre.ok
  unfold NoWrap at hon
  unfold Apart at hok
  have hc := hH.lt
  have hwf := wf_EC hpre hH.cf.kept hH.fr
  have hm := match_T hpre hH
  have htok := t_ok c hc
  unfold tOk at htok
  split at htok
  next lf hlf =>
    simp only [Bool.and_eq_true] at htok
    obtain ⟨hww, htok⟩ := htok
    -- what every leaf of the turn gives: its frame, the outputs before and its own
    have post : ∀ st' : MachineState, Match (EC m st.data) lf.S st'.data → lf.S.regions = sizesC →
        CallFrame m (SA m) (ws m) st'.data ∧ SameOutside m.dmem st'.data.dmem (Wr m) ∧
        (∀ n < 512, VecBytes.memByte st'.data.dmem (Fb m + BitVec.ofNat 64 (1184 + n)) =
          VecBytes.memByte m.dmem (slice m + BitVec.ofNat 64 (srcB n - 672))) ∧
        (∀ q < c + 1, ∀ f < 4, ∀ i < 8, word st'.data.dmem (outA m + BitVec.ofNat 64 (64 * (4 * q + f) + 8 * i)) =
          mapField (posW m i q) f) := by
      intro st' hm' hr
      have hfT := turn_frame hm' hwf hww
      have hk' : Kept m.dmem st'.data.dmem := hH.cf.kept.trans (hm'.kept hwf)
      refine ⟨hH.cf.keep hfT (fun p hp j hj h => ?_) hm'.df (hm'.kept hwf), (hH.fr.trans hfT).mono fun a h => ?_,
        fun n hn => ?_, fun q hq f hf i hi => ?_⟩
      · have := ws_off hp
        revert h
        range_omega
      · rcases h with h | h | h | h
        · exact h
        · exact wr_T hpre (by omega) (by omega)
        · exact wr_T hpre (by omega) (by omega)
        · exact wr_O hpre (by omega) (by omega)
      · rw [← hH.tr n hn]
        unfold VecBytes.memByte
        rw [hfT _ (by range_omega)]
      · rcases Nat.lt_or_ge q c with hq' | hq'
        · rw [hfT.word fun j hj => by range_omega]
          exact hH.done q hq' f hf i hi
        · obtain rfl : q = c := by omega
          exact out_words hpre rfl rfl hH.tr (hpre.oMap.of_kept hk') hc (bits_of hc hlf hm' hwf hr) f hf i hi
    split at htok
    next h7 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at htok
      obtain ⟨hstop, hhead⟩ := htok
      refine walk_thenW hp hlf hwf ⟨show Stop.RetOk _ k lf.stop by rw [hstop]; trivial, trivial⟩
        (allWithin_cov hlf (wT_w c hc) (covEC hpre rfl rfl)) hH.pc hm
        ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ (.inr ?_), trivial⟩
      rw [hstop] at hpc'
      obtain ⟨hsp, h15, h12, h14, hbx, hbp, hax, hcx, h13, hvr, hr⟩ := head_of hm' hhead
      obtain ⟨hcf, hfr, htr, hdone⟩ := post st' hm' hr
      exact ⟨hpc', by omega, hsp, h15, h12, h14, hbx, hbp, hax, hcx, h13.trans hH.r13, hvr, hcf, hfr, htr, hdone⟩
    next h7 =>
      obtain rfl : c = 7 := by omega
      simp only [Bool.and_eq_true, beq_iff_eq] at htok
      obtain ⟨⟨⟨hstop, hsp⟩, hpops⟩, hr⟩ := htok
      refine walk_thenW hp hlf hwf ⟨show Stop.RetOk _ k lf.stop by rw [hstop]; trivial, trivial⟩
        (allWithin_cov hlf (wT_w 7 (by decide)) (covEC hpre rfl rfl)) hH.pc hm
        ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ (.inl ?_), trivial⟩
      rw [hstop] at hpc'
      obtain ⟨hcf, hfr, -, hdone⟩ := post st' hm' hr
      obtain ⟨hmS, -⟩ := stk hpre hH.cf.kept (b := SA m) (n := 48) (by omega) (by omega)
      refine ⟨exit_ret (rc2 m) hmS (o := 40) (by decide) (hH.cf.word_at (by simp [ws])) hpc',
        exit_rsp hm' (rc2 m) hsp ?_, hdone, hfr, exit_saved hm' (rc2 m) hmS hpops (fun p hp => ?_) (fun q hq hn => ?_),
        hcf.kept, hcf.df⟩
      · rw [SA, show BitVec.ofNat 64 48 = BitVec.ofNat 64 40 + 8#64 from rfl, ← BitVec.add_assoc, below_add]
      · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, hH.cf.word_at (by simp [ws])⟩
      · have : q = .r13 := by cases q <;> simp_all [calleeSaved, pops]
        subst this
        exact hH.r13
  next => exact absurd htok Bool.false_ne_true

/-- **The contract**: placed anywhere, with `memcpy`'s contract, `embed_run` writes `out[4 q + f]` lane `i` as
`map_fields(&EMBEDDING, words[q])[f]` lane `i`, `words` the transposed positions. -/
theorem specW {k : Nat} (hp : Placed code k) (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) :
    SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  refine Eventually.bindW (entryW hp hmc hpre) fun st1 h1 => Eventually.bindW (toLoopW hp hmc hpre st1 h1) fun st2 h2 =>
    Eventually.bindW (setupW hp hpre st2 h2) fun st3 h3 => ?_
  exact Sym.loop (tr := wstep (Wt m)) (Q := Ret m) (fun n st => ∃ c, n = 8 - c ∧ TH k m c st)
    (fun _ st ⟨c, hn, hH⟩ => Eventually.monoW (turnW hp hpre st hH) fun st' h =>
      h.elim .inl fun hH' => .inr ⟨8 - (c + 1), by have := hH.lt; omega, c + 1, rfl, hH'⟩)
    ⟨0, rfl, h3⟩

end

end

end X86.Pilot.EmbedRun
