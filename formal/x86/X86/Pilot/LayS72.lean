module

public import X86.Pilot.LayS86

/-!
# `AdditiveNttF64::layers`: a pair candidate

From 72: `j = 2^g` ends layer `i` (the next layer's head, or past the last the first chunk or the end); else `j`'s
bit `half` set skips it, clear pushes its pair through `twiddle` (`tw72`) and the push (`s86`) (`s72`).
-/

namespace X86.Pilot.Lay

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Layers_5895b2a7

@[expose] public section

theorem shr7 (x : BitVec 64) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 7) = BitVec.ofNat 64 (x.toNat / 128) := by
  rw [shr_i _ (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  have := x.isLt
  omega

theorem and127 (x : BitVec 64) :
    BinOp.apply .and .W32 x (BitVec.ofNat 64 127) = BitVec.ofNat 64 (x.toNat % 128) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (127 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem andN {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a &&& b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, lt64 ha, lt64 hb, lt64 (Nat.and_lt_two_pow _ hb)]

/-- The chunks' count, as the walk computes it. -/
theorem ncS_eval [Labels] {E : Env} {L : Nat} (h1 : 1 ≤ L) (h2 : L < 2 ^ 60) (hl : E.load 1 8 8 = BitVec.ofNat 64 L) :
    ncS.eval E = BitVec.ofNat 64 ((L + 127) / 128) := by
  simp only [ncS, Sym.eval, SBool.eval, hl, shr7, and127, ultN, lt64 (show L < 2 ^ 64 by omega),
    lt64 (show L % 128 < 2 ^ 64 by omega), lt64 (show (1 : Nat) < 2 ^ 64 by decide)]
  apply BitVec.eq_of_toNat_eq
  by_cases h : L % 128 < 1
  · simp only [h, decide_true, ↓reduceIte, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub,
      BitVec.toNat_ofNat]
    omega

theorem val00 (P : List Pair) (v : Nat → Nat → BitVec 64) (L k w : Nat) : val P v L 0 0 k w = v k w := by
  unfold val
  simp only [Nat.mul_zero, Nat.not_lt_zero, ↓reduceIte, List.take_zero, colF_nil, ite_self]

/-- A frame word outside a window. -/
theorem frame_out {m : MachineData} (h : NoWrap (B m) 168) {lo n o i : Nat} (hlo : lo + n ≤ 168) (ho : o + 8 ≤ 168)
    (hsep : o + 8 ≤ lo ∨ lo + n ≤ o) (hi : i < 8) :
    ¬InRange (B m + BitVec.ofNat 64 lo) n (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold NoWrap at h
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold InRange; omega
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

section
variable [AllocModel] [XHostV]

/-- The runs at the entry's values: `RunsAt 0 0`. -/
theorem runs0 {m : MachineData} (h : Pre m) {d : DataMem} (hp : SameOutside m.dmem d (Fr m)) : RunsAt m d 0 0 :=
  fun k hk w hw => by
    have r := h.runs k hk
    rw [val00]
    exact hp.word fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact notFr h r.map r.nw r.g r.w _ (by omega)

/-- **A pair candidate.** -/
theorem s72 {k : Nat} (hp : Placed code k) (htw : Spec (Labels.label twL) Twiddle.Pre Twiddle.Post) {m : MachineData}
    (h : Pre m) : S72Ok k m := by
  intro pb i j st hA
  have hi := hA.lt
  have hjle := hA.jle
  have hg32 := h.g32
  have hcap := cap_lt hg32
  have hL := h.Llt
  have hPl := P_len m
  have h2g : 2 ^ gOf m < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hn1 : 1 ≤ nOf m := by rw [h.pw]; exact Nat.one_le_two_pow
  have hpl := pij_len hi hjle
  have hk := hA.mem.cf.kept
  obtain ⟨fM, fN, -, fR, -, -⟩ := h.frame
  have aFR := fR
  unfold Apart at aFR
  have hwf : (E72 m k st.data).WF := by
    env_with [⟨fM.of_kept hk, fN⟩, ⟨(h.rsMap.mono (by omega)).of_kept hk, h.rsNw.mono (by omega)⟩] [aFR, hn1]
  have rsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 8 := hA.rsp
  have r14 : st.data.regs.get64 .r14 = rsOf m := hA.r14
  have hm : Match (E72 m k st.data) S72 st.data := by match_with using [S72] [rsp, r14] []
  have hl : ∀ o, o + 8 ≤ 168 → (E72 m k st.data).load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl (hwf.mapped 0 _ _ rfl) ho
  have l8 : (E72 m k st.data).load 0 8 8 = BitVec.ofNat 64 (pij m i j).length :=
    (hl 8 (by decide)).trans (hA.wds (8, BitVec.ofNat 64 (pij m i j).length) (.head _))
  have l96 : (E72 m k st.data).load 0 96 8 = BitVec.ofNat 64 (gOf m) :=
    (hl 96 (by decide)).trans (hA.wds (96, _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  have l72 : (E72 m k st.data).load 0 72 8 = pb := (hl 72 (by decide)).trans (vec72 hA.mem.vec)
  have l18 : (E72 m k st.data).load 1 8 8 = BitVec.ofNat 64 (LOf m) :=
    (load_eq (r := 1) rfl (hwf.mapped 1 _ _ rfl) (by decide)).trans
      ((rs_word h hA.mem.f (o := 8) (by omega)).trans (ofNat_toNat' _).symm)
  have rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (2 ^ gOf m) := hA.rax
  have r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 j := hA.r15
  have rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 i := hA.rbp
  have r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (hf (gOf m) i) := hA.r13
  have hh : hf (gOf m) i < 2 ^ 64 := by
    have : hf (gOf m) i ≤ 2 ^ gOf m := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  ok_split w72_ok with s0sp s0kp s0bp s0r13 s0mem s0rg s1sp s1ww s1rg s2sp s2kp s2cx s2r12 s2w48 s2w24 s2w16 s2ww
    s2rg s3sp s3kp s3r15 s3mem s3rg s4sp s4kp s4dx s4di s4bx s4r15 s4ret s4w40 s4w32 s4w48 s4ww s4rg
  simp only [keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at s0kp s2kp s3kp
  obtain ⟨kcx, kdx, k12, k14⟩ := s0kp
  obtain ⟨k2dx, k2r14⟩ := s2kp
  obtain ⟨k3ax, k3cx, k3dx, k3si, k3di, k3bp, k3r8, k3r12, k3r13, k3r14⟩ := s3kp
  have hand := Nat.and_lt_two_pow j hh
  refine walk_then hp w72 hwf ?_ hA.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  refine ⟨fun st1 hl1 => ?_, fun st1 hl1 => ?_, fun st1 hl1 => ?_, fun st1 hl1 => ?_, fun st1 hl1 => ?_⟩ <;>
    obtain ⟨hm1, hc1, hpc1⟩ := hl1
  · have hc : i + 1 ≠ gOf m ∧ j = 2 ^ gOf m := by leaf_only hc1 [rbp, l96, rax, r15] [hi, hg32, h2g, hjle]
    have hd := Match.dmem_eq hm1 hwf s0mem
    have hj' : pij m i j = preP (tw m) (gOf m) (layOf m) (idxOf m) (i + 1) := by rw [hc.2]; rfl
    refine .done _ (.inr (.inl ⟨hpc1, by omega, (reg_of hm1 s0sp).trans (eval_ptr rfl 8), ?_,
      (reg_of hm1 kcx).trans hA.rcx, (reg_of hm1 s0r13).trans l96, (reg_of hm1 k12).trans hA.r12,
      (reg_of hm1 k14).trans hA.r14, (reg_of hm1 kdx).trans hA.rdx, by rw [hd, ← hj']; exact hA.wds,
      by rw [hd]; exact hA.pf, hA.mem.congr hd hm1.df, by rw [hd, ← hj']; exact hA.vs⟩))
    refine (reg_of hm1 s0bp).trans ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 1) = _
    rw [rbp, addN]
  · have hc : LOf m = 0 := by leaf_only hc1 [l18, rbp, l96, rax, r15] [hi, hg32, h2g, hjle, hL]
    exact .done _ (.inr (.inr (.inr ⟨hpc1, (reg_of hm1 s1sp).trans (eval_ptr rfl 8),
      hA.mem.walk h hm1 hwf s1ww (lo := 16) (hi := 24) (by decide) (by decide) (by decide) (by decide),
      fun _ _ w hw => absurd hw (by omega)⟩)))
  · have hc : LOf m ≠ 0 ∧ i + 1 = gOf m ∧ j = 2 ^ gOf m := by
      leaf_only hc1 [l18, rbp, l96, rax, r15] [hi, hg32, h2g, hjle, hL]
    have hf1 := walk_fr h hm1 hwf s2ww (lo := 16) (hi := 56) (by decide) (by decide) (by decide)
    have hX1 : ∀ q, InRange (B m + BitVec.ofNat 64 16) (56 - 16) q → InRange (W m) (stack + 192) q :=
      fun q hq => inW h (by decide) (by decide) hq
    have hPj : pij m i j = P m := by
      rw [hc.2.2]
      show preP (tw m) (gOf m) (layOf m) (idxOf m) (i + 1) = preP (tw m) (gOf m) (layOf m) (idxOf m) (gOf m)
      rw [hc.2.1]
    have hd : ∀ o, o + 8 ≤ 168 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
        (loadSym w72.S2.mem 0 o 8).eval (E72 m k st.data) :=
      fun o ho => hm1.word hwf (r := 0) (sz := 168) (o := o) (by rw [s2rg]; rfl) rfl ho
    refine .done _ (.inr (.inr (.inl ⟨hpc1, by unfold ncOf; omega, (reg_of hm1 s2sp).trans (eval_ptr rfl 8),
      (reg_of hm1 s2cx).trans ((ncS_eval (by omega) hL l18).trans (by rw [Nat.sub_zero]; rfl)),
      reg_of hm1 s2r12, (reg_of hm1 k2r14).trans hA.r14, (reg_of hm1 k2dx).trans hA.rdx, ?_,
      hA.mem.walk h hm1 hwf s2ww (lo := 16) (hi := 56) (by decide) (by decide) (by decide) (by decide),
      by rw [← hPj]; exact hA.vs.frame h hA.mem.blk hpl hf1 hX1, runs0 h (pf_frame hA.pf hf1 hX1)⟩)))
    intro q hq
    simp only [bw, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [hf1.word fun i hi => frame_out fN (o := 8) (by decide) (by decide) (by decide) hi, ← hPj]
      exact hA.wds (8, _) (.head _)
    · rw [hd 16 (by decide), s2w16]
      exact l18
    · rw [hd 24 (by decide), s2w24]
      exact l72
    · rw [hd 48 (by decide), s2w48]
      show BinOp.apply .add .W64 ((E72 m k st.data).load 0 72 8) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        ((E72 m k st.data).load 0 8 8) (BinOp.apply .mul .W64 ((E72 m k st.data).load 0 8 8) (BitVec.ofNat 64 2)))
        (BitVec.ofNat 64 8)) = _
      rw [l72, l8, mulN, addN, mulN, hPj]
      simp only [BinOp.apply, low_W64, ext_W64]
      congr 2
      omega
  · have hc : (j &&& hf (gOf m) i) ≠ 0 ∧ j ≠ 2 ^ gOf m := by
      leaf_only hc1 [r15, r13, rax, andN (a := j) (by omega) hh] [hand, hjle, h2g, hh]
    have hd := Match.dmem_eq hm1 hwf s3mem
    refine .done _ (.inl ⟨hpc1, hi, by omega, (reg_of hm1 s3sp).trans (eval_ptr rfl 8), (reg_of hm1 k3ax).trans hA.rax,
      (reg_of hm1 k3cx).trans hA.rcx, (reg_of hm1 k3bp).trans hA.rbp, (reg_of hm1 k3r8).trans hA.r8,
      (reg_of hm1 k3r13).trans hA.r13, (reg_of hm1 k3si).trans hA.rsi, (reg_of hm1 k3di).trans hA.rdi, ?_,
      (reg_of hm1 k3r12).trans hA.r12, (reg_of hm1 k3r14).trans hA.r14, (reg_of hm1 k3dx).trans hA.rdx,
      by rw [hd, pij_skip m hc.1]; exact hA.wds, by rw [hd]; exact hA.pf, hA.mem.congr hd hm1.df,
      by rw [hd, pij_skip m hc.1]; exact hA.vs⟩)
    refine (reg_of hm1 s3r15).trans ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1) = _
    rw [r15, addN]
  · have hc : (j &&& hf (gOf m) i) = 0 ∧ j ≠ 2 ^ gOf m := by
      leaf_only hc1 [r15, r13, rax, andN (a := j) (by omega) hh] [hand, hjle, h2g, hh]
    exact Eventually.bind (tw72 htw h hA hwf (by omega) hc.1 hm1 hpc1) fun _ h2 =>
      Eventually.mono (s86 hp h h2) fun _ h3 => .inl h3

end

end

end X86.Pilot.Lay
