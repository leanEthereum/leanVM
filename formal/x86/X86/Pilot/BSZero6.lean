module

public import X86.Pilot.BSZero5

/-!
# `deferred::bytecode_sums`: the zero point's copy, its last turn and the branch

`exit`: the last element written, `out` set to `Vec { cap: 1024, ptr, len: 1024 }`, the pushes restored, the return
(`Done`). `z177`: a turn, by `turn` or `exit`. `zeroOk`: the branch (`ZeroOk`).
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums
open X86.Pilot.BSWalks

@[expose] public section

variable [AllocModel] [XHost]

/-- The ranges the exit writes: the frame's 32..40, element `t`, `out`. -/
def XE (m : MachineData) (p : BitVec 64) (t : Nat) (q : BitVec 64) : Prop :=
  ((B m).toNat + 32 ≤ q.toNat ∧ q.toNat < (B m).toNat + 40) ∨
    (p.toNat + 16 * t ≤ q.toNat ∧ q.toNat < p.toNat + 16 * t + 16) ∨
    ((outOf m).toNat ≤ q.toNat ∧ q.toNat < (outOf m).toNat + 24)

/-- The exit's environment. -/
abbrev EX (m : MachineData) (p : BitVec 64) (t : Nat) (st : MachineState) : Env :=
  Env.ofMachine st.data (R177 m p t) (fun _ => 0) 0

/-- The exit's frame. -/
theorem exit_hf {k D : Nat} {m : MachineData} (hpre : Pre D m) {p : BitVec 64} {t : Nat} {st st1 : MachineState}
    (h : T177 k D m p t st) (hm1 : Match (EX m p t st) w177.S1 st1.data) :
    SameOutside st.data.dmem st1.data.dmem (XE m p t) := by
  have hwf := wf177 hpre h.a (fun _ => 0) 0
  have hF := h.a.bk.fresh
  have hFn := hF.1
  have hlt := h.a.lt
  unfold NoWrap at hFn
  have e2 : (p + BitVec.ofNat 64 (16 * t)).toNat = p.toNat + 16 * t := toNat_add_ofNat _ _ (by omega_only [hFn, hlt])
  have hww : writesWithin w177.S1 [(0, 32, 40), (2, 0, 16), (3, 0, 24)] = true := by
    ok_split w177_ok with b0kp b0dx b0si b0sp b0r14 b0l8 b0l0 b0ww b0rg b1kp b1bx b1dx b1si b1bp b1sp b1r12 b1r13
      b1r14 b1r15 b1o8 b1o0 b1o16 b1f32 b1e8 b1e0 b1ww b1rg
    exact b1ww
  refine (hm1.sameOutside_within hwf hww).mono fun q ⟨x, hx, b, sz, hb, hq1, hq2⟩ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have hb' : some (B m, 240) = some (b, sz) := hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    exact .inl ⟨hq1, hq2⟩
  · have hb' : some (p + BitVec.ofNat 64 (16 * t), 16) = some (b, sz) := hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    rw [e2] at hq1 hq2
    exact .inr (.inl ⟨hq1, hq2⟩)
  · have hb' : some (outOf m, 24) = some (b, sz) := hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    exact .inr (.inr ⟨hq1, hq2⟩)

/-- The exit's numbers: the block apart from the frame and `out`, the registry apart from what it writes. -/
theorem exit_nat {k D : Nat} {m : MachineData} (hpre : Pre D m) {p : BitVec 64} {t : Nat} {st : MachineState}
    (h : T177 k D m p t st) :
    (p.toNat + 16384 ≤ (rspOf m).toNat - 232 ∨ (rspOf m).toNat - 232 + 240 ≤ p.toNat) ∧
      (p.toNat + 16384 ≤ (outOf m).toNat ∨ (outOf m).toNat + 24 ≤ p.toNat) ∧ p.toNat + 16384 ≤ 2 ^ 64 ∧
      (outOf m).toNat + 24 ≤ 2 ^ 64 ∧ ∀ q, XE m p t q → ¬InRange base size q := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hF := h.a.bk.fresh
  have hFn := hF.1
  have hFg := hF.2.2.2
  have b0 := base_nw (self := ‹AllocModel›)
  have hlt := h.a.lt
  have hk0 : 232 ≤ Kw D + 224 := by unfold Kw; omega
  have on := hpre.oNw
  have og := hpre.oG
  have pB := fresh_apart hF (by decide) hBm (by decide) hBn
  have pO := fresh_apart hF (by decide) hpre.oMap (by decide) hpre.oNw
  unfold NoWrap at hFn b0 on hBn
  unfold Apart at hFg og hBg pB pO
  rw [hB] at pB hBg hBn
  refine ⟨pB, pO, hFn, on, fun q hx hq => ?_⟩
  rw [inRange_iff b0] at hq
  unfold XE at hx
  rw [hB] at hx
  rcases hx with hx | hx | hx
  · omega_only [hx, hq, hBg, h0, hk0]
  · omega_only [hx, hq, hFg, hlt]
  · omega_only [hx, hq, og]

/-- The exit's elements. -/
theorem exit_els {k D : Nat} {m : MachineData} (hpre : Pre D m) {p : BitVec 64} {t : Nat} {st st1 : MachineState}
    (h : T177 k D m p t st) (hm1 : Match (EX m p t st) w177.S1 st1.data) (ht : t = 1023) :
    ∀ s < 1024, ∀ j < 2, word st1.data.dmem (p + BitVec.ofNat 64 (16 * s + 8 * j)) = res m s j := by
  have hwf := wf177 hpre h.a (fun _ => 0) 0
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨pB, pO, hFn, on, -⟩ := exit_nat hpre h
  have hf := exit_hf hpre h hm1
  have hk0 : 232 ≤ Kw D + 224 := by unfold Kw; omega
  have b1rg : w177.S1.regions = [240, 8, 16, 24] := by
    ok_split w177_ok with b0kp b0dx b0si b0sp b0r14 b0l8 b0l0 b0ww b0rg b1kp b1bx b1dx b1si b1bp b1sp b1r12 b1r13
      b1r14 b1r15 b1o8 b1o0 b1o16 b1f32 b1e8 b1e0 b1ww b1rg
    exact b1rg
  have b1e0 : loadSym w177.S1.mem 2 0 8 = .load 1 0 8 := by
    ok_split w177_ok with b0kp b0dx b0si b0sp b0r14 b0l8 b0l0 b0ww b0rg b1kp b1bx b1dx b1si b1bp b1sp b1r12 b1r13
      b1r14 b1r15 b1o8 b1o0 b1o16 b1f32 b1e8 b1e0 b1ww b1rg
    exact b1e0
  have b1e8 : loadSym w177.S1.mem 2 8 8 = .lit 0 := by
    ok_split w177_ok with b0kp b0dx b0si b0sp b0r14 b0l8 b0l0 b0ww b0rg b1kp b1bx b1dx b1si b1bp b1sp b1r12 b1r13
      b1r14 b1r15 b1o8 b1o0 b1o16 b1f32 b1e8 b1e0 b1ww b1rg
    exact b1e8
  have hw2 : ∀ o, o + 8 ≤ 16 → word st1.data.dmem (p + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 o) =
      (loadSym w177.S1.mem 2 o 8).eval (EX m p t st) :=
    fun o ho => hm1.word hwf (r := 2) (sz := 16) (by rw [b1rg]; rfl) rfl ho
  intro s hs j hj
  simp only [res, h.a.z, ↓reduceIte]
  have e3 : (p + BitVec.ofNat 64 (16 * s + 8 * j)).toNat = p.toNat + (16 * s + 8 * j) :=
    toNat_add_ofNat _ _ (by omega_only [hFn, hs, hj])
  by_cases hst : s < t
  · rw [keepW hf (by omega_only [e3, hFn, hs, hj]) fun q hq => by
      unfold XE at hq
      rw [hB] at hq
      rcases hq with hq | hq | hq
      · omega_only [hq, e3, pB, hs, hj, h0, hk0]
      · omega_only [hq, e3, hst, hj]
      · omega_only [hq, e3, pO, hs, hj]]
    obtain ⟨hs0, hs1⟩ := h.a.els s hst
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [Nat.mul_zero, Nat.add_zero]; exact hs0
    · exact hs1
  · have hst' : s = t := by omega_only [hst, hs, ht]
    subst hst'
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · have := hw2 0 (by decide)
      rw [BitVec.add_zero] at this
      rw [Nat.mul_zero, Nat.add_zero, this, b1e0]
      exact h.l1
    · have := hw2 8 (by decide)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
      rw [this, b1e8]
      rfl

omit [AllocModel] [XHost] in
/-- The caller's words a `CallFrame` keeps. -/
theorem cf_words {m d : MachineData} (h : CallFrame m (B m) (ws m) d) :
    word d.dmem (B m + BitVec.ofNat 64 184) = reg m .rbx ∧ word d.dmem (B m + BitVec.ofNat 64 192) = reg m .r12 ∧
      word d.dmem (B m + BitVec.ofNat 64 200) = reg m .r13 ∧ word d.dmem (B m + BitVec.ofNat 64 208) = reg m .r14 ∧
      word d.dmem (B m + BitVec.ofNat 64 216) = reg m .r15 ∧ word d.dmem (B m + BitVec.ofNat 64 224) = reg m .rbp ∧
      word d.dmem (B m + BitVec.ofNat 64 232) = word m.dmem (rspOf m) :=
  ⟨h.words (184, reg m .rbx) (.head _), h.words (192, reg m .r12) (.tail _ (.head _)),
    h.words (200, reg m .r13) (.tail _ (.tail _ (.head _))),
    h.words (208, reg m .r14) (.tail _ (.tail _ (.tail _ (.head _)))),
    h.words (216, reg m .r15) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
    h.words (224, reg m .rbp) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
    h.words (232, word m.dmem (rspOf m)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))⟩

omit [AllocModel] [XHost] in
theorem inR_self {a : BitVec 64} {i n : Nat} (hi : i < n) (hn : n ≤ 2 ^ 64) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

/-- The exit's callee-saved registers, data memory and DF. -/
theorem exit_sv {k D : Nat} {m : MachineData} (hpre : Pre D m) {p : BitVec 64} {t : Nat} {st st1 : MachineState}
    (h : T177 k D m p t st) (hm1 : Match (EX m p t st) w177.S1 st1.data) : Saved m st1.data := by
  have hwf := wf177 hpre h.a (fun _ => 0) 0
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hk := h.a.zf.cf.kept
  have hBm1 : Mapped st.data.dmem (B m) 240 := hBm.of_kept hk
  refine ⟨exit_saved hm1 (r := 0) rfl hBm1 w177_pops (fun x hx => ?_) (fun q hq hn => ?_), hk.trans (hm1.kept hwf),
    hm1.df.trans h.a.zf.cf.df⟩
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨w0, w1, w2, w3, w4, w5, -⟩ := cf_words h.a.zf.cf
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, w0⟩
    · exact ⟨by decide, w1⟩
    · exact ⟨by decide, w2⟩
    · exact ⟨by decide, w3⟩
    · exact ⟨by decide, w4⟩
    · exact ⟨by decide, w5⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pops] at hn

/-- The exit's postcondition. -/
theorem exit_post {k D : Nat} {m : MachineData} (hpre : Pre D m) {p : BitVec 64} {t : Nat} {st st1 : MachineState}
    (h : T177 k D m p t st) (hm1 : Match (EX m p t st) w177.S1 st1.data) (ht : t = 1023) : Post D m st1.data := by
  have hwf := wf177 hpre h.a (fun _ => 0) 0
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hk := h.a.zf.cf.kept
  have hBm1 : Mapped st.data.dmem (B m) 240 := hBm.of_kept hk
  have hF := h.a.bk.fresh
  obtain ⟨pB, pO, hFn, on, hxg⟩ := exit_nat hpre h
  have hlt := h.a.lt
  have hk0 : 232 ≤ Kw D + 224 := by unfold Kw; omega
  have hf := exit_hf hpre h hm1
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hl : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_eq hf fun i hi hx =>
    hxg _ hx (inR_self hi (by omega_only [b0]))
  have b1rg : w177.S1.regions = [240, 8, 16, 24] := by
    ok_split w177_ok with b0kp b0dx b0si b0sp b0r14 b0l8 b0l0 b0ww b0rg b1kp b1bx b1dx b1si b1bp b1sp b1r12 b1r13
      b1r14 b1r15 b1o8 b1o0 b1o16 b1f32 b1e8 b1e0 b1ww b1rg
    exact b1rg
  have hw3 : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym w177.S1.mem 3 o 8).eval (EX m p t st) :=
    fun o ho => hm1.word hwf (r := 3) (sz := 24) (by rw [b1rg]; rfl) rfl ho
  have b1o : loadSym w177.S1.mem 3 8 8 = .load 0 24 8 ∧ loadSym w177.S1.mem 3 0 8 = .load 0 16 8 ∧
      loadSym w177.S1.mem 3 16 8 = .reg .rax := by
    ok_split w177_ok with b0kp b0dx b0si b0sp b0r14 b0l8 b0l0 b0ww b0rg b1kp b1bx b1dx b1si b1bp b1sp b1r12 b1r13
      b1r14 b1r15 b1o8 b1o0 b1o16 b1f32 b1e8 b1e0 b1ww b1rg
    exact ⟨b1o8, b1o0, b1o16⟩
  have l16 : (EX m p t st).load 0 16 8 = BitVec.ofNat 64 1024 :=
    (load_eq (r := 0) (off := 16) rfl hBm1 (by decide)).trans h.a.hd.1
  have l24 : (EX m p t st).load 0 24 8 = p :=
    (load_eq (r := 0) (off := 24) rfl hBm1 (by decide)).trans h.a.hd.2.1
  have hblk : blk m st1.data = p := by
    unfold blk
    rw [hw3 8 (by decide), b1o.1]
    exact l24
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, exit_sv hpre h hm1⟩
  · have := hw3 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [this, b1o.2.1]
    exact l16
  · rw [hw3 16 (by decide), b1o.2.2]
    exact h.a.rax
  · rw [hblk]; exact h.a.bk.ne
  · rw [hblk]; exact ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk1, hF.2.2.2⟩
  · rw [hblk, hl]; exact h.a.bk.lv
  · intro q hq; rw [hl]; exact h.a.zf.lv q hq
  · rw [hblk]; exact exit_els hpre h hm1 ht
  · refine (h.a.zf.fr.trans hf).mono fun q hq => ?_
    rcases hq with (hq | hq | hq) | hq
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr (.inr hq)))
    · unfold XE at hq
      rcases hq with hq | hq | hq
      · refine .inr (.inr (.inr (.inl (frame_in hpre ?_))))
        rw [inRange_iff (by omega_only [hB, h0, h1, hk0])]
        omega_only [hq]
      · refine .inr (.inl ?_)
        rw [hblk, inRange_iff hFn]
        omega_only [hq, hlt]
      · refine .inl ?_
        rw [inRange_iff on]
        exact hq

/-- **The last turn**: the result to `out`, the return. -/
theorem exit {k D : Nat} {m : MachineData} (hpre : Pre D m) {p : BitVec 64} {t : Nat} {st st1 : MachineState}
    (h : T177 k D m p t st) (hm1 : Match (EX m p t st) w177.S1 st1.data)
    (hpc1 : st1.pc = Int64.ofBitVec ((Sym.load 0 232 8).eval (EX m p t st))) (ht : t = 1023) : Done D m st1 := by
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hBm1 : Mapped st.data.dmem (B m) 240 := hBm.of_kept h.a.zf.cf.kept
  have b1sp : w177.S1.reg .rsp = some (.ptr 0 240) := by
    ok_split w177_ok with b0kp b0dx b0si b0sp b0r14 b0l8 b0l0 b0ww b0rg b1kp b1bx b1dx b1si b1bp b1sp b1r12 b1r13
      b1r14 b1r15 b1o8 b1o0 b1o16 b1f32 b1e8 b1e0 b1ww b1rg
    exact b1sp
  have hret : word st.data.dmem (B m + BitVec.ofNat 64 232) = word m.dmem (rspOf m) := (cf_words h.a.zf.cf).2.2.2.2.2.2
  exact ⟨exit_ret (r := 0) (b := B m) (sz := 240) (o := 232) rfl hBm1 (by decide) hret hpc1,
    exit_rsp hm1 (r := 0) (b := B m) (sz := 240) (k := 240) rfl b1sp
      (by rw [← b232 m, BitVec.add_assoc, ← BitVec.ofNat_add]), exit_post hpre h hm1 ht⟩

end

end X86.Pilot.BS
