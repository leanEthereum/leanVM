module

public import X86.Pilot.IsaFromSteps
public import X86.Pilot.FromElemU64
public import X86.Pilot.FromElemUsize

/-!
# `Program::from`: the entry to `vec![0u64; 16 n]` and back

`w0` from the entry (the `popcnt` assert refuted from `n = 2 ^ k`) to the call `vec![0u64; 16 n]` into the frame at
256 (`preFE`), back at 19 (`AtF`): the caller's words, `stacked`'s header, its block `P` fresh, in the registry, zero.
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.MallocKit
open X86.Pilot.ZeroedKit
open X86.Code.F.From

@[expose] public section

/-- `popcnt(2 ^ j) = 1`. -/
theorem pop2 : ∀ j < 64, CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 (BitVec.ofNat 64 (2 ^ j)))
    (BitVec.ofNat 64 1) = true := by decide +kernel

/-- `n << 4`. -/
theorem shl4 (n : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  show n % 2 ^ 64 * 2 ^ 4 % 2 ^ 64 = 16 * n % 2 ^ 64
  omega_only []

section
variable [AllocModel] [XHost]

omit [AllocModel] [XHost] in
theorem word_n (m : MachineData) :
    _root_.X86.word m.dmem (compOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (nOf m) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm

theorem n_pos {m : MachineData} (hpre : Pre m) : 0 < nOf m := by
  obtain ⟨j, hj⟩ := hpre.pow2
  rw [hj]
  exact Nat.two_pow_pos _

/-- **Back from `vec![0u64; 16 n]`** (19). -/
structure AtF (k : Nat) (m : MachineData) (P : BitVec 64) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 19)
  rsp : rspOf st.data = B G m + BitVec.ofNat 64 16
  rbx : reg st.data .rbx = compOf m
  r12 : reg st.data .r12 = BitVec.ofNat 64 (nOf m)
  r15 : reg st.data .r15 = B G m + BitVec.ofNat 64 256
  cf : CallFrame m (B G m) (pushW m ++ [(72, outOf m)] ++ hdrW m P) st.data
  fr : SameOutside m.dmem st.data.dmem (Xk m)
  p0 : P ≠ 0
  fresh : Fresh m.dmem st.data.dmem P (128 * nOf m)
  lvP : live st.data.dmem P = some (128 * nOf m)
  zero : ∀ i < 16 * nOf m, _root_.X86.word st.data.dmem (P + BitVec.ofNat 64 (8 * i)) = 0
  lv : ∀ q, (m.dmem.get? q).isSome → live st.data.dmem q = live m.dmem q

/-- **The entry to back from `vec![0u64; 16 n]`.** -/
theorem toF {k : Nat} (hp : Placed code k) (hfe : Spec (Labels.label feL) FromElemU64.Pre FromElemU64.Post)
    {m : MachineData} (hpre : Pre m) : Eventually (stepX) (fun st => ∃ P, AtF k m P st) ⟨m, Host.addrOf k⟩ := by
  have g := geo hpre.sp hpre.al hpre.kNw
  have hK := g.hK
  have hB := g.hB
  have h0 := g.h0
  have k0 := g.k0
  have e0 := g.e0
  have b16 := g.b16
  have hn := hpre.nLe
  have hn0 := n_pos hpre
  have kg := hpre.kG
  have ck := hpre.comp.k
  have cn := hpre.comp.nw
  have cg := hpre.comp.g
  unfold Apart at kg ck cg
  unfold NoWrap at cn
  obtain ⟨fM, fN, fG⟩ := Pre.fr0 hpre (Kept.refl m.dmem)
  have fG' := fG
  have fN' := fN
  unfold Apart at fG'
  unfold NoWrap at fN'
  have cM : Mapped m.dmem (compOf m) 24 := hpre.comp.map.mono (by decide)
  have cN : NoWrap (compOf m) 24 := hpre.comp.nw.mono (by decide)
  let E := Env.ofMachine m [(B G m, 464), (compOf m, 24)] (fun _ => 0) (Host.addrOf (k + 19)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨cM, cN⟩] [hK, hB, h0, ck]
  have hsp : m.regs.get64 .rsp = B G m + BitVec.ofNat 64 456 := (below_add _ _).symm
  have hsi : m.regs.get64 .rsi = compOf m := rfl
  have hm : Match E S0 m := by match_with using [S0] [hsp, hsi] [b16, hB, h0]
  ok_split w0_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  have ld16 : E.load 1 16 8 = BitVec.ofNat 64 (nOf m) := (load_eq (r := 1) rfl cM (by decide)).trans (word_n m)
  refine walk_then hp w0' hwf ⟨trivial, rfl, trivial⟩ rfl hm
    ⟨fun st0 ⟨_, hc0, _⟩ => ?_, fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · exfalso
    have h : pc0.eval E = true := hc0.1
    rw [show pc0.eval E = !(CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 (E.load 1 16 8)) (BitVec.ofNat 64 1))
      from rfl, ld16] at h
    obtain ⟨j, hj⟩ := hpre.pow2
    have hj64 : j < 64 := by
      refine Classical.byContradiction fun hc => ?_
      have : 2 ^ 64 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      rw [← hj] at this
      omega_only [this, hn]
    rw [hj, pop2 j hj64] at h
    exact absurd h (by decide)
  -- At the call.
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hr1 : rspOf st1.data = B G m + BitVec.ofNat 64 8 := (reg_of hm1 a6).trans (eval_ptr rfl 8)
  have hr1N : (rspOf st1.data).toNat = (rspOf m).toNat - 448 := by
    rw [hr1, toNat_add_ofNat _ _ (by omega_only [hB, h0, e0])]
    omega_only [hB, h0]
  have hdi : reg st1.data .rdi = B G m + BitVec.ofNat 64 256 := (reg_of hm1 a1).trans (eval_ptr rfl 256)
  have hsi1 : reg st1.data .rsi = BitVec.ofNat 64 (16 * nOf m) := by
    refine (reg_of hm1 a2).trans ?_
    show BinOp.apply .shl .W64 (E.load 1 16 8) (BitVec.ofNat 64 4) = _
    rw [ld16, shl4]
  have hb256 : (B G m + BitVec.ofNat 64 256).toNat = (B G m).toNat + 256 :=
    toNat_add_ofNat _ _ (by omega_only [hB, h0, e0])
  have hnF : FromElemU64.nOf st1.data = 16 * nOf m := by
    show (reg st1.data .rsi).toNat = _
    rw [hsi1, BitVec.toNat_ofNat]
    omega_only [hn]
  have hoF : FromElemU64.outOf st1.data = B G m + BitVec.ofNat 64 256 := hdi
  have hWZ : (WZ 32 st1.data).toNat = (rspOf m).toNat - (stack + 512) := by
    unfold WZ
    rw [toNat_below (by omega_only [hr1N, h0]), hr1N]
    omega_only [h0]
  have hZZ : (ZZ 32 st1.data).toNat = (rspOf m).toNat - 552 := by
    unfold ZZ
    rw [toNat_below (by omega_only [hr1N, h0]), hr1N]
    omega_only [h0]
  obtain ⟨wM, wN⟩ := part_ok hpre.kMap hpre.kNw hk1 (b := WZ 32 st1.data) (n := stack + 72)
    (by omega_only [hWZ, hK, h0]) (by omega_only [hWZ, hK, h0])
  obtain ⟨zM, zN⟩ := part_ok hpre.kMap hpre.kNw hk1 (b := ZZ 32 st1.data) (n := 48)
    (by omega_only [hZZ, hK, h0]) (by omega_only [hZZ, hK, h0])
  obtain ⟨oM, oN⟩ := part_ok fM fN hk1 (b := B G m + BitVec.ofNat 64 256) (n := 24) (by omega_only [hb256])
    (by omega_only [hb256])
  have hP : FromElemU64.Pre st1.data := by
    refine ⟨⟨by omega_only [hr1N, h0], by omega_only [hr1N, h0], by omega_only [hr1N, hB, b16, h0], wM, wN,
      by unfold Apart; omega_only [hWZ, kg, hK, h0], zM, zN, by unfold Apart; omega_only [hZZ, kg, hK, h0],
      hm1.df.trans hpre.df⟩, by rw [hnF]; omega_only [hn], by rw [hoF]; exact oM, by rw [hoF]; exact oN,
      by rw [hoF]; unfold Apart; omega_only [hb256, hWZ, hB, h0],
      by rw [hoF]; unfold Apart; omega_only [hb256, hZZ, hB, h0],
      by rw [hoF]; unfold Apart; omega_only [hb256, fG', hB, h0]⟩
  refine call_leaf hpc1 hfe hP fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨q8, q24, -, hqn, hfr, hsv⟩ := hq
  rw [hoF, hnF] at hfr
  rw [hnF] at hqn
  rw [show 8 * (16 * nOf m) = 128 * nOf m from by omega_only []] at hqn hfr
  have hblk : FromElemU64.blk st1.data st2.data = _root_.X86.word st2.data.dmem (B G m + BitVec.ofNat 64 264) := by
    unfold FromElemU64.blk
    rw [hoF, ← add_ofNat_add]
  rw [hblk] at hfr hqn
  generalize hPd : _root_.X86.word st2.data.dmem (B G m + BitVec.ofNat 64 264) = P at hfr hqn
  obtain ⟨hp0, -, hF, hz, hadd⟩ := hqn (by omega_only [hn0])
  obtain ⟨pN, pnone, pM, pG⟩ := hF
  have pN' := pN
  unfold NoWrap at pN'
  -- The writes of `w0`.
  have hf1 := frR hm1 hwf a11 (r := 0) rfl rfl
  have iK : ∀ q : BitVec 64, (∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat)), (0, 72, 80), (0, 408, 456)],
      (B G m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B G m).toNat + p.2.2) → InRange (K m) (stack + 1800) q := by
    intro q hq
    have := inLim (lo := 8) (hi := 456) (by decide) hq
    rw [inK_iff hpre]
    omega_only [this, hK, hB, h0]
  have hXf : ∀ q, (InRange (B G m + BitVec.ofNat 64 256) 24 q ∨ InRange P (128 * nOf m) q ∨
      InRange base size q ∨ InRange (WZ 32 st1.data) (stack + 64) q ∨ InRange (ZZ 32 st1.data) 40 q) →
      InRange (K m) (stack + 1800) q ∨ InRange base size q ∨ st1.data.dmem.get? q = none := by
    intro q hq
    rcases hq with hq | hq | hq | hq | hq
    · rw [inRange_iff (by omega_only [hb256, hB, h0, e0]), hb256] at hq
      exact .inl (by rw [inK_iff hpre]; omega_only [hq, hK, hB, h0])
    · exact .inr (.inr (none_of_in pnone hq))
    · exact .inr (.inl hq)
    · rw [inRange_iff (by omega_only [hWZ, h0, e0]), hWZ] at hq
      exact .inl (by rw [inK_iff hpre]; omega_only [hq, hK, h0])
    · rw [inRange_iff (by omega_only [hZZ, h0, e0]), hZZ] at hq
      exact .inl (by rw [inK_iff hpre]; omega_only [hq, hK, h0])
  -- The frame's words through the call.
  have hfw : ∀ o, o + 8 ≤ 464 → (o + 8 ≤ 256 ∨ 280 ≤ o) → 16 ≤ o →
      _root_.X86.word st2.data.dmem (B G m + BitVec.ofNat 64 o) = (loadSym w0.S1.mem 0 o 8).eval E := by
    intro o ho h1 h2
    rw [← hm1.word hwf (r := 0) (sz := 464) (by rw [a12]; rfl) rfl ho]
    refine hfr.word fun i hi hx => ?_
    rw [← add_ofNat_add] at hx
    have hoN : (B G m + BitVec.ofNat 64 (o + i)).toNat = (B G m).toNat + (o + i) :=
      toNat_add_ofNat _ _ (by omega_only [fN', ho, hi])
    rcases hx with hx | hx | hx | hx | hx
    · rw [inRange_iff (by omega_only [hb256, hB, h0, e0]), hb256, hoN] at hx
      omega_only [hx, h1, hi]
    · have := none_of_in pnone hx
      have h3 := fM.of_kept hk1 (o + i) (by omega_only [ho, hi])
      rw [this] at h3
      exact absurd h3 (by decide)
    · have b0 := base_nw (self := ‹AllocModel›)
      rw [inRange_iff b0, hoN] at hx
      omega_only [hx, fG', ho, hi]
    · rw [inRange_iff (by omega_only [hWZ, h0, e0]), hWZ, hoN] at hx
      omega_only [hx, hB, h0, h2]
    · rw [inRange_iff (by omega_only [hZZ, h0, e0]), hZZ, hoN] at hx
      omega_only [hx, hB, h0, h2]
  have hbase : ∀ i < size, ¬(∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat)), (0, 72, 80), (0, 408, 456)],
      (B G m).toNat + p.2.1 ≤ (base + BitVec.ofNat 64 i).toNat ∧
        (base + BitVec.ofNat 64 i).toNat < (B G m).toNat + p.2.2) := fun i hi hx => by
    have := inLim (lo := 8) (hi := 456) (by decide) hx
    have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at b0
    rw [toNat_add_ofNat _ _ (by omega_only [b0, hi])] at this
    omega_only [this, fG', hi]
  have hlv1 : ∀ q, live st1.data.dmem q = live m.dmem q := live_eq hf1 hbase
  have hsv1 := hsv.1
  refine ⟨P, hpc2, by rw [hsp2, hr1, BitVec.add_assoc]; rfl, ?_, ?_, ?_, ⟨fun p hp => ?_, hsv.2.2.trans
    (hm1.df), hk1.trans hsv.2.1⟩, ?_, hp0, ⟨pN, fun i hi => none_of_kept hk1 (pnone i (by omega_only [hi])),
    pM.mono (by omega_only []), pG.mono (by omega_only []) (Nat.le_refl _)⟩,
    hadd.1, fun i hi => ?_, fun q hq => ?_⟩
  · exact (hsv1 .rbx rfl).trans ((reg_of hm1 a3).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)))
  · exact (hsv1 .r12 rfl).trans ((reg_of hm1 a4).trans ld16)
  · exact (hsv1 .r15 rfl).trans ((reg_of hm1 a5).trans (eval_ptr rfl 256))
  · simp only [pushW, hdrW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    have hpops := List.all_eq_true.mp a9
    rcases hp with ((hp | hp | hp | hp | hp | hp | hp) | hp) | hp | hp | hp <;> subst hp
    · rw [hfw 408 (by decide) (.inr (by decide)) (by decide), beq_iff_eq.mp (hpops (.rbx, 408) (by simp [pops]))]; rfl
    · rw [hfw 416 (by decide) (.inr (by decide)) (by decide), beq_iff_eq.mp (hpops (.r12, 416) (by simp [pops]))]; rfl
    · rw [hfw 424 (by decide) (.inr (by decide)) (by decide), beq_iff_eq.mp (hpops (.r13, 424) (by simp [pops]))]; rfl
    · rw [hfw 432 (by decide) (.inr (by decide)) (by decide), beq_iff_eq.mp (hpops (.r14, 432) (by simp [pops]))]; rfl
    · rw [hfw 440 (by decide) (.inr (by decide)) (by decide), beq_iff_eq.mp (hpops (.r15, 440) (by simp [pops]))]; rfl
    · rw [hfw 448 (by decide) (.inr (by decide)) (by decide), beq_iff_eq.mp (hpops (.rbp, 448) (by simp [pops]))]; rfl
    · rw [hfw 456 (by decide) (.inr (by decide)) (by decide), a10]
      show E.load 0 456 8 = _
      rw [load_eq (r := 0) rfl fM (by decide), ← hsp]
      rfl
    · rw [hfw 72 (by decide) (.inl (by decide)) (by decide), a8]
      rfl
    · show _root_.X86.word st2.data.dmem (B G m + BitVec.ofNat 64 256) = _
      rw [← hoF, q8, hsi1]
    · exact hPd
    · show _root_.X86.word st2.data.dmem (B G m + BitVec.ofNat 64 272) = _
      rw [show (272 : Nat) = 256 + 16 from rfl, add_ofNat_add, ← hoF, q24, hsi1]
  · refine (hf1.trans hfr).mono fun q hq => ?_
    rcases hq with hq | hq
    · exact .inl (iK q hq)
    · rcases hXf q hq with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (none_of_kept hk1 h))
  · refine FromElemUsize.word_zero (pM.shift (by omega_only [hi])) fun j hj => ?_
    rw [← add_ofNat_add]
    exact hz _ (by omega_only [hi, hj])
  · have hne : q ≠ P := fun he => by
      have := pnone 0 (by omega_only [hn0])
      rw [BitVec.add_zero, ← he] at this
      rw [Kept] at hk1
      have h1 := hk1 q hq
      rw [this] at h1
      exact absurd h1 (by decide)
    rw [hadd.2 q hne, hlv1]

end

end

end X86.Pilot.IsaFrom
