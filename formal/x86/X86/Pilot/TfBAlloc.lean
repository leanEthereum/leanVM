module

public import X86.Pilot.TfBAlloc65

/-!
# `transform_block`: the slices' `Vec`

From 65 (`St65`): the division `len / sub` (`2^g` chunks, no remainder), walk `w66` to `__rust_alloc(16 · 2^g, 8)`,
its contract (`afterRustAlloc`), walk `w72` to the slices' loop head (`At89` at turn 0). A null block is excluded by
the contract, an empty loop by `sub ≤ len`.
-/

namespace X86.Pilot.TfB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Code.F.Transform_block_d4d1c2fa
open X86.Cfg

@[expose] public section

theorem ws_avA (m : MachineData) : wordsAvoid (ws m) 0 216 [(0, 32, 40), (0, 96, 104)] = true := rfl
theorem fwA_avA (m : MachineData) : wordsAvoid (fwA m) 0 216 [(0, 32, 40), (0, 96, 104)] = true := rfl
theorem ws_avB (m : MachineData) : wordsAvoid (ws m) 0 216 [(0, 112, 120)] = true := rfl
theorem fw_avB (m : MachineData) : wordsAvoid (fwA m ++ [(96, BitVec.ofNat 64 (cnt m))]) 0 216 [(0, 112, 120)] = true :=
  rfl
theorem ws_in (m : MachineData) : (ws m).all (fun p => decide (32 ≤ p.1 ∧ p.1 + 8 ≤ 216)) = true := rfl
theorem fw_in (m : MachineData) : (fwA m ++ [(96, BitVec.ofNat 64 (cnt m))]).all
    (fun p => decide (32 ≤ p.1 ∧ p.1 + 8 ≤ 216)) = true := rfl

theorem shl_small {c i : Nat} : BitVec.ofNat 64 c <<< i = BitVec.ofNat 64 (c * 2 ^ i) := by
  rw [shl_eq_mul, ← BitVec.ofNat_mul_ofNat]

theorem mul_ofNat (a b : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) :=
  BitVec.ofNat_mul_ofNat ..

section
variable [AllocModel] [XHostV]

theorem Pre.rstk {m : MachineData} (hpre : Pre m) : RStk 144 m := by
  have g := hpre.geo
  have gs := g.sp
  have gw := g.w
  have gws := g.ws
  have gt := g.top
  have hw : (WR 144 m).toNat = (rspOf m).toNat - (stack + 32 + 144) := by unfold WR; exact toNat_below (by omega)
  obtain ⟨kM, kN, kG, -, -⟩ := hpre.win (b := WR 144 m) (k := stack + 40 + 144) (by omega) (by unfold wN; omega)
  exact ⟨by omega, kM, kN, kG, hpre.df⟩

/-- A frame table at offsets `32..216` through `__rust_alloc`. -/
theorem words_ra {m : MachineData} (hpre : Pre m) {d d' : DataMem} {v : BitVec 64} {n : Nat}
    (hF : ∀ i < n, m.dmem.get? (v + BitVec.ofNat 64 i) = none) {t : List (Nat × BitVec 64)}
    (ht : t.all (fun p => decide (32 ≤ p.1 ∧ p.1 + 8 ≤ 216)) = true) (h : WordsAt d (Bm m) t)
    (hf : SameOutside d d' fun q => InRange v n q ∨ InRange base size q ∨ InRange (WR 144 m) (stack + 32) q) :
    WordsAt d' (Bm m) t :=
  h.keep hf fun p hp i hi => by
    have := List.all_eq_true.mp ht p hp
    simp only [decide_eq_true_eq] at this
    exact frame_miss hpre hF this.1 (by omega)

/-- **The `Vec`'s allocation**: from 65 to the slices' loop at turn 0. -/
theorem alloc {k : Nat} (hp : Placed code k) (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    {m : MachineData} (hpre : Pre m) {st : MachineState} (hA : At65 k m st) :
    Eventually (stepX) (fun st' => ∃ v, At89 k m v 0 st') st := by
  have h := at65 hpre hA
  have hsub := hpre.sub
  have hrl := hpre.rLt
  have hc8 := cnt8 m
  have hlen := hpre.lenLt
  have hR := hpre.rstk
  obtain ⟨rM, rN, rG, -, -⟩ := hpre.bm
  obtain ⟨d1, pc1⟩ := st
  have hpc : pc1 = Host.addrOf (k + 65) := h.pc
  subst hpc
  have hax : d1.regs.get64 .rax = m.regs.get64 .rdx := h.rax
  have hdx : d1.regs.get64 .rdx = BitVec.ofNat 64 0 := h.rdx
  have hr12 : d1.regs.get64 .r12 = BitVec.ofNat 64 (subOf m) := h.r12
  have hk1 : Kept m.dmem d1.dmem := h.cf.kept
  have hwf : (EF k 72 m d1).WF := ef_wf hpre hk1 k 72
  have hmF : Match (EF k 72 m d1) SF d1 := ef_matchF h.rsp
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp w66_d
  have hdp : (divD .W64 .r12 :: code.drop 66).IsInfixAt Host.prog (k + 65) :=
    List.IsInfixAt.trans (show (divD .W64 .r12 :: code.drop 66).IsInfixAt code 65 from ⟨[], by rfl⟩) hp.1
      (List.cons_ne_nil _ _)
  have hsl : subOf m ≤ lenOf m := by rw [hsub.2.1]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hsubN : (BitVec.ofNat 64 (subOf m)).toNat = subOf m := toN (by omega)
  refine Eventually.bind (div_ok rfl hdp hwf hmF hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => ?_
  · rw [get_low, low_W64, hdx]; rfl
  · rw [get_low, low_W64, hr12, hsubN]; omega
  have hst : (divState .W64 .r12 SF).getD SF = S' := by rw [hS']; rfl
  refine walk_then hp w66 hwf (by walk_ret) hpc2 (hst ▸ hm2) ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  ok_split w66_c with c1 c2 c3 c4 c5 c6 c7 c8
  have hcnt : BitVec.ofNat 64 ((m.regs.get64 .rdx).toNat / subOf m) = BitVec.ofNat 64 (cnt m) :=
    congrArg (BitVec.ofNat 64) hsub.2.2.1
  have hdi3 : st3.data.regs.get64 .rdi = BitVec.ofNat 64 (16 * cnt m) := by
    rw [hm3.regs _ _ c1]
    show BinOp.apply .shl .W64 (BinOp.apply .udiv .W64 (d1.regs.get64 .rax) (d1.regs.get64 .r12))
      (BitVec.ofNat 64 4) = _
    rw [hax, hr12, udivE, hsubN, hcnt, shlE _ (by omega), shl_small, Nat.mul_comm]
  have hsp3 : rspOf st3.data = R 144 m := (hm3.regs _ _ c3).trans ((eval_ptr rfl 32).trans (rbm32 hpre))
  have hbp3 : st3.data.regs.get64 .rbp = BitVec.ofNat 64 0 := by
    rw [hm3.regs _ _ c4]
    show BinOp.apply .umod .W64 (d1.regs.get64 .rax) (d1.regs.get64 .r12) = _
    rw [hax, hr12, umodE, hsubN]
    exact congrArg (BitVec.ofNat 64) hsub.2.2.2.1
  have hk3 : Kept m.dmem st3.data.dmem := hk1.trans (hm3.kept hwf)
  have hw3 : SameOutside d1.dmem st3.data.dmem (InRange (Bm m + BitVec.ofNat 64 32) 144) :=
    hm3.sameOutside_range hwf c7 (r := 0) (sz := 216) (lo := 32) (hi := 176) rfl (rN.mono (by omega)) (by decide)
  have hf3 : SameOutside m.dmem st3.data.dmem (InRange (R 144 m) 144) := by
    rw [← rbm32 hpre]; exact (h.f.trans hw3).mono fun q h => h.elim id id
  have hdf3 : st3.data.df = m.df := hm3.df.trans h.cf.df
  have hal : RustAlloc.alignOf st3.data = 2 ^ (RustAlloc.alignOf st3.data).log2 := by
    have hsi3 : st3.data.regs.get64 .rsi = BitVec.ofNat 64 8 := hm3.regs _ _ c2
    show (st3.data.regs.get64 .rsi).toNat = 2 ^ (st3.data.regs.get64 .rsi).toNat.log2
    rw [hsi3]; decide
  have hcf3 := CallFrame.walk1 h.cf hm3 hwf c7 (r := 0) (sz := 216) rfl (ws_avA m) rfl
  have hfw3 := WordsAt.walk1 h.fw hm3 hwf c7 (r := 0) (sz := 216) rfl (fwA_avA m) rfl
  have h96 := words_walk hm3 hwf (r := 0) (sz := 216) (by rw [c8]; rfl) rfl c6
  simp only [List.map] at h96
  obtain ⟨h96, -⟩ := wuncons h96
  have h96' : X86.word st3.data.dmem (Bm m + BitVec.ofNat 64 96) = BitVec.ofNat 64 (cnt m) := by
    rw [h96]
    show BinOp.apply .udiv .W64 (d1.regs.get64 .rax) (d1.regs.get64 .r12) = _
    rw [hax, hr12, udivE, hsubN, hcnt]
  have hfw3' : WordsAt st3.data.dmem (Bm m) (fwA m ++ [(96, BitVec.ofNat 64 (cnt m))]) :=
    WordsAt.append hfw3 (wcons h96' wnil)
  have hcs3 : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st3.data.regs.get64 q = d1.regs.get64 q :=
    fun q hq => hm3.regs q _ (keeps_reg c5 hq)
  refine call_leaf hpc3 hra (rustAllocPre hR hsp3 hk3 hdf3 hal) fun st4 hpc4 hsp4 hq => ?_
  obtain ⟨hnz, hfr, -, hadd, hfm, hfd, hsv⟩ := afterRustAlloc hR hsp3 hk3 hf3 hq
  have hn : (reg st3.data .rdi).toNat = 16 * cnt m := by
    show (st3.data.regs.get64 .rdi).toNat = _; rw [hdi3]; exact toN (by omega)
  rw [hn] at hfr hadd hfm hfd
  have hk4 : Kept m.dmem st4.data.dmem := hk3.trans hsv.2.1
  have hcs4 : ∀ q, calleeSaved q = true → st4.data.regs.get64 q = st3.data.regs.get64 q := hsv.1
  have hcf4 : CallFrame m (Bm m) (ws m) st4.data := hcf3.call hsv hfd fun p hp i hi => by
    have := List.all_eq_true.mp (ws_in m) p hp
    simp only [decide_eq_true_eq] at this
    exact frame_miss hpre hfr.2.1 this.1 (by omega)
  have hfw4 := words_ra hpre hfr.2.1 (fw_in m) hfw3' hfd
  have hsp4' : rspOf st4.data = Bm m + 40#64 := by
    rw [hsp4, hsp3, ← rbm32 hpre, BitVec.add_assoc]; rfl
  have hwf4 : (EF k 104 m st4.data).WF := ef_wf hpre hk4 k 104
  have hm4 : Match (EF k 104 m st4.data) SF st4.data := ef_matchF hsp4'
  have e12 : st4.data.regs.get64 .r12 = BitVec.ofNat 64 (subOf m) := by
    rw [hcs4 _ rfl, hcs3 _ (by simp), hr12]
  have e13 : st4.data.regs.get64 .r13 = m.regs.get64 .rdx := by rw [hcs4 _ rfl, hcs3 _ (by simp), h.r13]
  have ebp : st4.data.regs.get64 .rbp = BitVec.ofNat 64 0 := by rw [hcs4 _ rfl, hbp3]
  have hlenN : (m.regs.get64 .rdx).toNat = lenOf m := rfl
  refine walk_then hp w72 hwf4 (by walk_ret) hpc4 hm4 ⟨fun _ ⟨_, hc, _⟩ => ?_, fun st5 ⟨hm5, _, hpc5⟩ => ?_,
    fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · exfalso
    have hh : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st4.data.regs.get64 .rax) (st4.data.regs.get64 .rax))
        (BitVec.ofNat 64 0) = true := hc.1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at hh
    exact hnz hh
  rotate_left
  · exfalso
    have hh : (CmpOp.apply .ult .W64 (st4.data.regs.get64 .r12) (BinOp.apply .sub .W64 (st4.data.regs.get64 .r13)
        (st4.data.regs.get64 .rbp)) || CmpOp.apply .eq .W64 (st4.data.regs.get64 .r12)
        (BinOp.apply .sub .W64 (st4.data.regs.get64 .r13) (st4.data.regs.get64 .rbp))) = false := hc.1
    rw [e12, e13, ebp, subE, BitVec.sub_zero] at hh
    simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne,
      hsubN, hlenN] at hh
    obtain ⟨h1, h2⟩ := hh
    exact h2 (BitVec.eq_of_toNat_eq (by rw [hsubN, hlenN]; omega))
  ok_split w72_1 with e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12'
  have hld : ∀ o, o + 8 ≤ 216 → (Sym.load 0 o 8).eval (EF k 104 m st4.data) =
      X86.word st4.data.dmem (Bm m + BitVec.ofNat 64 o) := fun o ho => ef_load hpre hk4 ho
  have hk5 : Kept m.dmem st5.data.dmem := hk4.trans (hm5.kept hwf4)
  have hw5 : SameOutside st4.data.dmem st5.data.dmem (InRange (Bm m + BitVec.ofNat 64 32) 144) :=
    hm5.sameOutside_range hwf4 e11 (r := 0) (sz := 216) (lo := 32) (hi := 176) rfl (rN.mono (by omega)) (by decide)
  have hkp : ∀ q ∈ [Reg64.rax, .rbx, .r12, .r14, .r15], st5.data.regs.get64 q = st4.data.regs.get64 q :=
    fun q hq => hm5.regs q _ (keeps_reg e1 hq)
  have h112 := words_walk hm5 hwf4 (r := 0) (sz := 216) (by rw [e12']; rfl) rfl e10
  simp only [List.map] at h112
  obtain ⟨h112, -⟩ := wuncons h112
  have e14 : st4.data.regs.get64 .r14 = blkOf m := by rw [hcs4 _ rfl, hcs3 _ (by simp), h.r14]
  have hfw5 : WordsAt st5.data.dmem (Bm m) (fwB m) := by
    have := WordsAt.append (WordsAt.walk1 hfw4 hm5 hwf4 e11 (r := 0) (sz := 216) rfl (fw_avB m) rfl)
      (wcons (h112.trans e14) wnil)
    unfold fwB
    rwa [List.append_assoc] at this
  have wv : ∀ o v, (o, v) ∈ fwA m ++ [(96, BitVec.ofNat 64 (cnt m))] →
      (Sym.load 0 o 8).eval (EF k 104 m st4.data) = v := fun o v hov => by
    have := List.all_eq_true.mp (fw_in m) _ hov
    simp only [decide_eq_true_eq] at this
    exact (hld o this.2).trans (hfw4 _ hov)
  have hfs : SameOutside m.dmem st5.data.dmem (fun q => FrS m q ∨ InRange (reg st4.data .rax) (16 * cnt m) q) := by
    refine ((((h.f.trans hw3).trans hfd).trans hw5)).mono fun q hq => ?_
    rcases hq with ((hq | hq) | hq | hq | hq) | hq
    · exact .inl (w32in hpre hq)
    · exact .inl (w32in hpre hq)
    · exact .inr hq
    · exact .inl (.inr (.inl hq))
    · exact .inl (fr_wr hpre hq)
    · exact .inl (w32in hpre hq)
  refine .done _ ⟨st4.data.regs.get64 .rax, hpc5, hA.big, hA.r1, Nat.two_pow_pos _,
    (hm5.regs _ _ e5).trans (eval_ptr rfl 40), hkp _ (by simp),
    ?_, (hm5.regs _ _ e2).trans (wv _ _ (by simp [fwA])), hm5.regs _ _ e3, (hm5.regs _ _ e4).trans
    (wv _ _ (by simp [fwA])), (hm5.regs _ _ e6).trans (wv _ _ (by simp [fwA])), ?_, ?_, ?_, ?_, ?_, ?_, hfw5,
    ⟨CallFrame.walk1 hcf4 hm5 hwf4 e11 (r := 0) (sz := 216) rfl (ws_avB m) rfl, hfs.mono fun q h =>
      h.elim (fun h => .inl (frS_fr h)) .inr, ?_⟩, hfs⟩
  · simp only [reg]
    rw [hkp _ (by simp), hcs4 _ rfl, hcs3 _ (by simp)]; exact h.rbx
  · simp only [reg]
    rw [hm5.regs _ _ e7]
    show BinOp.apply .mul .W64 (st4.data.regs.get64 .r12) (BitVec.ofNat 64 8) = _
    rw [mulE, e12, mul_ofNat, Nat.mul_comm]
  · simp only [reg]
    rw [hm5.regs _ _ e8]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st4.data.regs.get64 .rax) = _
    rw [addE, BitVec.add_comm]
  · simp only [reg]
    rw [hkp _ (by simp), e12]
  · simp only [reg]
    rw [hm5.regs _ _ e9]
    show BinOp.apply .sub .W64 (st4.data.regs.get64 .r13) (st4.data.regs.get64 .rbp) = _
    rw [subE, e13, ebp, BitVec.sub_zero, Nat.mul_zero, Nat.sub_zero]
    exact (ofNat_toNat64 _).symm
  · simp only [reg]
    rw [hkp _ (by simp), e14]
    unfold blkAt
    rw [Nat.mul_zero, Nat.mul_zero, BitVec.add_zero]
  · simp only [reg]
    rw [hkp _ (by simp), hcs4 _ rfl, hcs3 _ (by simp), h.r15]
    exact (ofNat_toNat64 _).symm
  · have hl5 : live st5.data.dmem = live st4.data.dmem := live_frame hpre hw5
    refine ⟨hnz, ⟨hfr.1, hfr.2.1, hfr.2.2.1.of_kept (hm5.kept hwf4), hfr.2.2.2⟩, by rw [hl5]; exact hadd.1,
      fun q hq => .inl ?_, fun c hc => absurd hc (Nat.not_lt_zero _)⟩
    rw [hl5]
    refine hadd.2 q fun e => ?_
    have h0 := hfr.2.1 0 (by have := Nat.two_pow_pos (gOf m); unfold cnt; omega)
    rw [BitVec.add_zero, ← e] at h0
    rw [h0] at hq
    exact absurd hq (by decide)

end

end

end X86.Pilot.TfB
