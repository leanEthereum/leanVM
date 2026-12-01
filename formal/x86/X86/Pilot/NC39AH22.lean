module

public import X86.Pilot.NC39AKit4
public import X86.Pilot.NC39Iface

/-!
# `eq_sums`' fold block task: a block's head

`vec![ZERO; n]`: the capacity check (its `ud2` refuted by `Pre.n16`), then `malloc(16 n)` (back at 40), or for
`n = 0` the dangling pointer 8, past `memset` to 60. The `memset` leaf with `16 n = 0` and `n ≠ 0` is refuted.
-/

namespace X86.Pilot.NC39A

open X86.Sym X86.Cfg X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model X86.Alloc X86.AllocModel

@[expose] public section

theorem shl4 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]

theorem shr60 (x : BitVec 64) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 60) = BitVec.ofNat 64 (x.toNat / 2 ^ 60) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 60) = 60 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (show x.toNat / 2 ^ 60 < 2 ^ Width.W64.bits from Nat.lt_of_le_of_lt (Nat.div_le_self _ _)
    x.isLt)]

/-- Two flags set by `setcc` and tested together: both set, the test is nonzero. -/
theorem flags_and [Labels] (E : Env) (x y : Sym) {c1 c2 : SBool} (h1 : c1.eval E = true) (h2 : c2.eval E = true) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 x (.ite c1 (.lit 1) (.lit 0)))
      (.bin .merge .W8 y (.ite c2 (.lit 1) (.lit 0)))) (.lit 0)).eval E = false := by
  simp only [SBool.eval, Sym.eval, h1, h2, ite_true, CmpOp.apply]
  rw [beq_eq_false_iff_ne]
  intro h
  have := congrArg (fun v => v.getLsbD 0) h
  simp [BinOp.apply, low, ext, BitVec.replaceLow, Width.bits] at this
  rw [BitVec.getElem_append, BitVec.getElem_append] at this
  simp at this


section
variable [AllocModel] [XHostV]

/-- `malloc`'s window below `G + 8` is in the stack window. -/
theorem win_T {m : MachineData} (hpre : Pre m) {q : BitVec 64}
    (h : InRange (G m + BitVec.ofNat 64 8 - BitVec.ofNat 64 stack) stack q) : InRange (T m) (stack + 408) q := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have k0 := hpre.kNw
  unfold NoWrap at k0
  simp only [← Nat.add_assoc] at k0
  have e : (G m + BitVec.ofNat 64 8 - BitVec.ofNat 64 stack).toNat = (G m).toNat + 8 - stack := by
    rw [toNat_below (by rw [gk hpre (by decide)]; omega), gk hpre (by decide)]
  rw [inRange_iff (by rw [e]; omega), e] at h
  rw [inRange_iff (show (T m).toNat + (stack + 408) ≤ 2 ^ 64 by rw [← Nat.add_assoc]; omega)]
  omega

/-- **`malloc(16 n)`**: from the call leaf of `w22`, back at 40 with a fresh block. -/
theorem mallocStep {k : Nat}
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost)) {m : MachineData}
    (hpre : Pre m) {b : Nat} {st st1 : MachineState} (hH : H22 k m b st)
    (hm1 : Match (Env.ofMachine st.data [(G m, 336), (pP m, 16)] (fun _ => 0) (Host.addrOf (k + 40)).toBitVec)
      w22.S2 st1.data)
    (hwf : (Env.ofMachine st.data [(G m, 336), (pP m, 16)] (fun _ => 0) (Host.addrOf (k + 40)).toBitVec).WF)
    (hpc1 : Stop.Ok (Env.ofMachine st.data [(G m, 336), (pP m, 16)] (fun _ => 0) (Host.addrOf (k + 40)).toBitVec) k
      st1 (.call "malloc" 40))
    (hn : (Sym.load 1 8 8).eval
      (Env.ofMachine st.data [(G m, 336), (pP m, 16)] (fun _ => 0) (Host.addrOf (k + 40)).toBitVec) = nW m)
    (hn16 : n16S.eval
      (Env.ofMachine st.data [(G m, 336), (pP m, 16)] (fun _ => 0) (Host.addrOf (k + 40)).toBitVec) =
      BitVec.ofNat 64 (16 * nA m))
    (hn0 : nA m ≠ 0) :
    Eventually (stepX) (fun st' => ((∃ p, A40 k m b p st') ∨ A60 k m b (BitVec.ofNat 64 8) st') ∧
      NC39Iface.Lv m st.data.dmem st'.data.dmem) st1 := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hB := hH.bs
  have n16 := hpre.n16
  have hn64 : 16 * nA m < 2 ^ 64 := by omega
  ok_split w22_2 with hrg hkp hmi hww hrr
  have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hB1 := bs_keepF hpre hB hf1 (by decide) (by decide) hH.ge hH.lt hm1.df hk1
  have hkm1 : Kept m.dmem st1.data.dmem := hB1.cf.kept
  obtain ⟨hmG1, -⟩ := mapG hpre hkm1
  have hw1 : ∀ o, o + 8 ≤ 336 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
      (loadSym w22.S2.mem 0 o 8).eval
        (Env.ofMachine st.data [(G m, 336), (pP m, 16)] (fun _ => 0) (Host.addrOf (k + 40)).toBitVec) :=
    fun o ho => hm1.word hwf (r := 0) (sz := 336) (by rw [hrr]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 :=
    (hm1.regs .rsp _ (regs_of hrg (s := .ptr 0 8) (by simp))).trans (eval_ptr rfl 8)
  have h12 : st1.data.regs.get64 .r12 = G m + BitVec.ofNat 64 264 :=
    (hm1.regs .r12 _ (regs_of hrg (s := .ptr 0 264) (by simp))).trans (eval_ptr rfl 264)
  have h13 : st1.data.regs.get64 .r13 = G m + BitVec.ofNat 64 80 :=
    (hm1.regs .r13 _ (regs_of hrg (s := .ptr 0 80) (by simp))).trans (eval_ptr rfl 80)
  have h14 : st1.data.regs.get64 .r14 = BitVec.ofNat 64 b := (hm1.regs .r14 _ (kp_of hkp (by simp))).trans hH.r14
  have h15 : st1.data.regs.get64 .r15 = outP m := (hm1.regs .r15 _ (kp_of hkp (by simp))).trans hH.r15
  have hbx : st1.data.regs.get64 .rbx = eW m :=
    (hm1.regs .rbx _ (regs_of hrg (s := .reg .rdx) (by simp))).trans hH.rdx
  have hbp : st1.data.regs.get64 .rbp = BitVec.ofNat 64 (16 * nA m) :=
    (hm1.regs .rbp _ (regs_of hrg (s := n16S) (by simp))).trans hn16
  have hdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 (16 * nA m) :=
    (hm1.regs .rdi _ (regs_of hrg (s := n16S) (by simp))).trans hn16
  have w24 : word st1.data.dmem (G m + BitVec.ofNat 64 24) = nW m := by
    rw [hw1 24 (by decide), mem_of hmi (s := .load 1 8 8) (by simp)]; exact hn
  have w128 : word st1.data.dmem (G m + BitVec.ofNat 64 128) = pP m := by
    rw [hw1 128 (by decide), mem_of hmi (s := .reg .rsi) (by simp)]; exact hH.rsi
  have k0 := hpre.kNw
  have kG := hpre.kG
  unfold NoWrap at k0
  unfold Apart at kG
  simp only [← Nat.add_assoc] at k0 kG
  have hwin : Alloc.win st1.data = G m + BitVec.ofNat 64 8 - BitVec.ofNat 64 stack := by
    unfold Alloc.win; rw [hsp1]
  have ew : (G m + BitVec.ofNat 64 8 - BitVec.ofNat 64 stack).toNat = (G m).toNat + 8 - stack := by
    rw [toNat_below (by rw [gk hpre (by decide)]; omega), gk hpre (by decide)]
  have hBase : Alloc.MallocPre st1.data := by
    refine ⟨by rw [hsp1, gk hpre (by decide)]; omega, ?_, ?_, ?_, hm1.df.trans (hB.cf.df.trans hpre.df)⟩
    · rw [hwin]
      exact (mapped_sub hpre.kMap hpre.kNw (by rw [ew]; omega) (by rw [ew]; omega)).of_kept hkm1
    · rw [hwin]; unfold NoWrap; rw [ew]; omega
    · rw [hwin]; unfold Apart; rw [ew]; omega
  have hrdi : (reg st1.data .rdi).toNat = 16 * nA m := by
    rw [show reg st1.data .rdi = _ from hdi, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn64
  let X : BitVec 64 → Prop := fun q => st1.data.dmem.get? q = none ∨ InRange base size q ∨
    InRange (Alloc.win st1.data) stack q
  have hnotX : ∀ o j, 8 ≤ o → o + j < 336 → ¬X (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
    intro o j ho hj hx
    rcases hx with hx | hx | hx
    · have := hmG1 (o + j) hj
      rw [← add_off, hx] at this
      exact absurd this (by decide)
    · exact fr_notX hpre (p := 0) (n := 0) (by unfold NoWrap; omega) (fun i hi => absurd hi (by omega)) ho hj
        (.inr (.inr (.inl hx)))
    · rw [hwin] at hx
      exact fr_notX hpre (p := 0) (n := 0) (by unfold NoWrap; omega) (fun i hi => absurd hi (by omega)) ho hj
        (.inr (.inr (.inr hx)))
  refine CallFrame.step hB1.cf hpc1 hmal hBase (X := X) (fun d' hq => ⟨?_, hq.1.2.2⟩)
    (fun w hw j hj => hnotX w.1 j (by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (by have := ws_le w hw; omega))
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · obtain ⟨⟨-, h2, -⟩, hne⟩ := hq
    obtain ⟨hF, -, -, hA⟩ := h2 hne
    refine hA.mono fun q hq => ?_
    rcases hq with hq | hq | hq
    · exact .inl (none_of_fresh hF hq)
    · exact .inr (.inl hq)
    · exact .inr (.inr hq)
  obtain ⟨⟨-, h2, hsv⟩, hne⟩ := hq
  obtain ⟨hF, hal, hAd, hA⟩ := h2 hne
  rw [hrdi] at hF hA hAd
  have hX2 : SameOutside st1.data.dmem st2.data.dmem X := hA.mono fun q hq => by
    rcases hq with hq | hq | hq
    · exact .inl (none_of_fresh hF hq)
    · exact .inr (.inl hq)
    · exact .inr (.inr hq)
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
  have hL : NC39Iface.Lv m st.data.dmem st2.data.dmem :=
    (NC39Iface.Lv.all (live_frL hpre hf1 (by decide))).trans fun q hq => hAd.2 _ fun he => by
      have h0 := hkm1 q hq
      have h1 := hF.2.1 0 (by omega)
      rw [BitVec.add_zero, ← he] at h1
      rw [h1] at h0
      exact absurd h0 (by decide)
  refine ⟨.inl ⟨reg st2.data .rax, ?_⟩, hL⟩
  have hW : ∀ q, X q → WOk m st1.data.dmem b q := fun q h => by
    rcases h with h | h | h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inl h)
    · rw [hwin] at h; exact .inl (win_T hpre h)
  have hXT : ∀ q, X q → InRange (T m) (stack + 408) q ∨ InRange base size q ∨ st1.data.dmem.get? q = none ∨
      AccB m st1.data.dmem b q := fun q h => by
    rcases h with h | h | h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inl h)
    · rw [hwin] at h; exact .inl (win_T hpre h)
  have wk : ∀ o, 8 ≤ o → o + 8 ≤ 336 →
      word st2.data.dmem (G m + BitVec.ofNat 64 o) = word st1.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho ho' => hX2.word fun j hj hx => hnotX o j ho (by omega) hx
  have hsl : ∀ b', sOf m ≤ b' → b' < b → slotP m st2.data.dmem b' = slotP m st1.data.dmem b' :=
    fun b' h1 h2 => out_keep hpre hkm1 h1 h2 hH.lt hX2 hW (o := 8) (by decide)
  have hlv : ∀ b', sOf m ≤ b' → b' < b → nA m ≠ 0 →
      live st2.data.dmem (slotP m st1.data.dmem b') = live st1.data.dmem (slotP m st1.data.dmem b') := by
    intro b' h1 h2 hw
    refine hAd.2 _ fun he => ?_
    have h0 := ((hB1.done.slot b' h1 h2).blk hw).map 0 (by omega)
    rw [he, hF.2.1 0 (by omega)] at h0
    exact absurd h0 (by decide)
  refine ⟨hpc2, hH.ge, hH.lt, ⟨hcf2, done_keep hpre hH.ge hH.lt hkm1 hB1.done hX2 hW hk2 hlv,
    xt_keep hkm1 hB1.frame hX2 hXT⟩, ⟨rsp_back hsp1 hsp2, (hcs2 .r12 rfl).trans h12, (hcs2 .r13 rfl).trans h13⟩,
    hn0, rfl, ⟨hne, hal, hF.1, hF.2.2.1, hF.2.2.2, fun i hi => ?_, hAd.1⟩, fun b' h1 h2 => ?_,
    (wk 24 (by decide) (by decide)).trans w24, (wk 128 (by decide) (by decide)).trans w128,
    (hcs2 .r14 rfl).trans h14, (hcs2 .r15 rfl).trans h15, (hcs2 .rbx rfl).trans hbx, (hcs2 .rbp rfl).trans hbp⟩
  · rcases hmm : m.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) with _ | x
    · rfl
    · have := hkm1 _ (by rw [hmm]; rfl)
      rw [hF.2.1 i hi] at this
      exact absurd this (by decide)
  · have hBk := (hB1.done.slot b' h1 h2).blk hn0
    rw [hsl b' h1 h2]
    exact (fresh_ap hF (by omega) hBk.map (by omega) hBk.nw).symm

/-- At the join (51) on the empty vector's path: the vector's words, `n = 0` in RDI. -/
structure At51 (k : Nat) (m : MachineData) (b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 51)
  ge : sOf m ≤ b
  lt : b < eOf m
  bs : Bs m b st.data
  rg : Rg m st.data
  n0 : nA m = 0
  w16 : fwd m st.data 16 = BitVec.ofNat 64 8
  w24 : fwd m st.data 24 = nW m
  w32 : fwd m st.data 32 = BitVec.ofNat 64 0
  w128 : fwd m st.data 128 = pP m
  rdi : st.data.regs.get64 .rdi = nW m
  rdx : st.data.regs.get64 .rdx = eW m
  r15 : st.data.regs.get64 .r15 = outP m
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 b

/-- **The join on the empty vector's path**: past `memset` to 60. -/
theorem a51 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b : Nat} {st : MachineState}
    (hA : At51 k m b st) : NC39Iface.EvL m (A60 k m b (BitVec.ofNat 64 8)) st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hB := hA.bs
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hn0 := hA.n0
  have hnW : nW m = 0 := BitVec.eq_of_toNat_eq (by rw [show (nW m).toNat = nA m from rfl, hn0]; rfl)
  let E := Env.ofMachine st.data [(G m, 336)] (fun _ => 0) (Host.addrOf (k + 60)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E (SB []) st.data := by
    have h0 : Match E (init [336] ptrs) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rg.r12.trans (eval_ptr rfl 264).symm,
        hA.rg.r13.trans (eval_ptr rfl 80).symm, hA.rg.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial
        trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 336) rfl]; omega)
  have hrdi : (Sym.reg .rdi).eval E = 0 := hA.rdi.trans hnW
  refine walk_then hp w51 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_,
    fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · ok_split w51_0 with hpt hkp hmi hww hrr
    have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
    refine ⟨?_, NC39Iface.Lv.all (live_frL hpre hf1 (by decide))⟩
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hB1 := bs_keepF hpre hB hf1 (by decide) (by decide) hA.ge hA.lt hm1.df hk1
    have hw1 : ∀ o, o + 8 ≤ 336 →
        word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym w51.S0.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 336) (by rw [hrr]; rfl) rfl ho
    refine ⟨hpc1, ⟨hA.ge, hA.lt, hB1, rg_of hm1 rfl hpt, ⟨?_, ?_, ?_, fun _ => rfl, fun h => absurd hn0 h,
      fun _ _ _ h => absurd hn0 h⟩, ?_, ?_, ?_⟩, ?_, fun t ht => absurd ht (by omega)⟩
    · exact (word_keepL g4 hf1 (by decide) (by decide)).trans hA.w16
    · exact (word_keepL g4 hf1 (by decide) (by decide)).trans hA.w24
    · rw [hnW]; exact (word_keepL g4 hf1 (by decide) (by decide)).trans hA.w32
    · unfold fwd; rw [hw1 104 (by decide), mem_of hmi (s := .reg .r15) (by simp)]; exact hA.r15
    · unfold fwd; rw [hw1 120 (by decide), mem_of hmi (s := .reg .rdx) (by simp)]; exact hA.rdx
    · exact (word_keepL g4 hf1 (by decide) (by decide)).trans hA.w128
    · exact (hm1.regs .r14 _ (kp_of hkp (by simp))).trans hA.r14
  · exfalso
    have h := hc.1
    simp only [SBool.eval, Sym.eval] at h
    rw [show E.regs .rdi = 0 from hrdi] at h
    simp [CmpOp.apply, BinOp.apply] at h

/-- **A block's head**: `malloc(16 n)`, or the dangling vector for `n = 0`. -/
theorem h22Ok {k : Nat} (hp : Placed code k)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost)) :
    NC39Iface.H22Ok k := by
  intro m hpre b st hH
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hb : b ≤ eOf m := Nat.le_of_lt hH.lt
  have hB := hH.bs
  have hkm := hB.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hkm
  have hmP := ro_map hB hpre.pC
  have aGP := ro_apartG hpre hpre.pC
  have n16 := hpre.n16
  have hn64 : 16 * nA m < 2 ^ 64 := by omega
  let E := Env.ofMachine st.data [(G m, 336), (pP m, 16)] (fun _ => 0) (Host.addrOf (k + 40)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmP, hpre.pC.nw⟩, trivial⟩ (List.pairwise_pair.mpr aGP)
  have hm : Match E S22 st.data := by
    have h0 : Match E (init [336, 16] ptrs) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rg.r12.trans (eval_ptr rfl 264).symm,
        hH.rg.r13.trans (eval_ptr rfl 80).symm, hH.rg.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial
        trivial
    refine (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 336) rfl]; omega)).withAlias ?_
    rw [Env.base_eq (b := pP m) (n := 16) rfl]
    simp
    exact hH.rsi
  have hn : (Sym.load 1 8 8).eval E = nW m :=
    (load_eq (r := 1) rfl hmP (by decide)).trans (ro_wd hpre hb hB hpre.pC (o := 8) (by decide))
  have hnT : (nW m).toNat = nA m := rfl
  have hn16 : n16S.eval E = BitVec.ofNat 64 (16 * nA m) := by
    show BinOp.apply .shl .W64 ((Sym.load 1 8 8).eval E) (BitVec.ofNat 64 4) = _
    rw [hn, shl4]
    rfl
  have hc1 : (SBool.cmp .eq .W64 (.bin .shr .W64 (.load 1 8 8) (.lit 60)) (.lit 0)).eval E = true := by
    show CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 ((Sym.load 1 8 8).eval E) (BitVec.ofNat 64 60))
      (BitVec.ofNat 64 0) = true
    rw [hn, shr60, hnT, Nat.div_eq_of_lt (by omega)]
    simp [CmpOp.apply]
  have hc2 : (SBool.cmp .ult .W64 n16S (.reg .rcx)).eval E = true := by
    show CmpOp.apply .ult .W64 (n16S.eval E) (E.regs .rcx) = true
    rw [hn16, show E.regs .rcx = _ from hH.rcx]
    simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 16 * nA m < 2 ^ Width.W64.bits from hn64),
      Nat.mod_eq_of_lt (show 9223372036854775801 < 2 ^ Width.W64.bits by decide)]
    omega
  have hc0 := flags_and E (.bin .shr .W64 (.load 1 8 8) (.lit 60)) (.reg .rcx) hc1 hc2
  have hm16 : ∀ c : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 n16S n16S) (.lit 0)).eval E = c →
      (c = true ↔ nA m = 0) := by
    intro c hc
    rw [← hc]
    show (CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (n16S.eval E) (n16S.eval E)) (BitVec.ofNat 64 0) = true) ↔ _
    rw [hn16]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at this
      simp at this
      omega
    · intro h; rw [h]
  refine walk_then hp w22 hwf (by walk_ret) hH.pc hm ⟨fun _ ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · exact absurd (hc.1.symm.trans hc0) (by decide)
  · -- `n = 0`: the dangling vector, to the join at 51.
    have hn0 : nA m = 0 := (hm16 _ hc.1).mp rfl
    have hnW : nW m = 0 := BitVec.eq_of_toNat_eq (by rw [hnT, hn0]; rfl)
    ok_split w22_1 with hpt hkp hrg hmi hww hrr
    have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hB1 := bs_keepF hpre hB hf1 (by decide) (by decide) hH.ge hH.lt hm1.df hk1
    have hw1 : ∀ o, o + 8 ≤ 336 →
        word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym w22.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 336) (by rw [hrr]; rfl) rfl ho
    refine Eventually.mono (a51 hp hpre ⟨hpc1, hH.ge, hH.lt, hB1, rg_of hm1 rfl hpt, hn0, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩) fun _ ⟨h, hl⟩ => ⟨.inr h, (NC39Iface.Lv.all (live_frL hpre hf1 (by decide))).trans hl⟩
    · unfold fwd; rw [hw1 16 (by decide), mem_of hmi (s := .lit 8) (by simp)]; rfl
    · unfold fwd; rw [hw1 24 (by decide), mem_of hmi (s := .load 1 8 8) (by simp)]; exact hn
    · unfold fwd; rw [hw1 32 (by decide), mem_of hmi (s := .lit 0) (by simp)]; rfl
    · unfold fwd; rw [hw1 128 (by decide), mem_of hmi (s := .reg .rsi) (by simp)]; exact hH.rsi
    · exact (hm1.regs .rdi _ (regs_of hrg (s := .load 1 8 8) (by simp))).trans hn
    · exact (hm1.regs .rdx _ (kp_of hkp (by simp))).trans hH.rdx
    · exact (hm1.regs .r15 _ (kp_of hkp (by simp))).trans hH.r15
    · exact (hm1.regs .r14 _ (kp_of hkp (by simp))).trans hH.r14
  · -- `malloc(16 n)`.
    have hn0 : nA m ≠ 0 := by
      have h := hm16 _ hc.1
      simp only [Bool.false_eq_true, false_iff] at h
      exact h
    exact mallocStep hmal hpre hH hm1 hwf hpc1 hn hn16 hn0

end

end

end X86.Pilot.NC39A
