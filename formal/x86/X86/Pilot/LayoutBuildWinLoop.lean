module

public import X86.Pilot.LayoutBuildWinAlloc

/-!
# `cpu::layout::build`: the windows' fill loop

`w106` from `At106 i`: entry `i` set to `(8, 0)`, to `At106 (i + 1)` or, past the last entry, to the split's outer
head at `MAX_STACKED_LOG` (the column count at 24, the trace at 208). `winOk`: `winEntry` and the loop.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Pilot.LayoutBuildGenWalks
open X86.Cfg
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

section
variable [AllocModel] [XHost]

/-- The windows' entry `c`: data memory, not wrapping, apart from the frame's region; the vector's facts. -/
theorem wpReg {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {G Q Wp : BitVec 64}
    {d : MachineData} (kk : MK D m G Q (bs3 m G Q Wp) d) {c : Nat} (hc : c < ncol m) :
    Mapped d.dmem (Wp + BitVec.ofNat 64 (16 * c)) 16 ∧ NoWrap (Wp + BitVec.ofNat 64 (16 * c)) 16 ∧
      Apart (B0 m) 760 (Wp + BitVec.ofNat 64 (16 * c)) 16 ∧ NoWrap Wp (16 * ncol m) ∧
      Own m d.dmem Wp (16 * ncol m) := by
  have nc := nc158 h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have wO : Own m d.dmem Wp (16 * ncol m) := kk.own (Wp, 16 * ncol m) (by simp [bs3])
  obtain ⟨-, -, wm, wnw, -, wnone⟩ := wO.2 (by omega)
  have hA := fApart wnone wnw b0m (by omega) (by decide)
  have wnw' := wnw
  unfold NoWrap at wnw'
  have e : (Wp + BitVec.ofNat 64 (16 * c)).toNat = Wp.toNat + 16 * c := toNat_add_ofNat _ _ (by omega)
  obtain ⟨pm, pn⟩ := part_ok wm wnw (fun _ h => h) (b := Wp + BitVec.ofNat 64 (16 * c)) (n := 16) (by omega)
    (by omega)
  refine ⟨pm, pn, ?_, wnw, wO⟩
  unfold Apart at hA ⊢
  rw [e]
  omega

omit [AllocModel] [XHost] in
theorem addL (W : BitVec 64) (a b : Nat) : BitVec.ofNat 64 a + (W + BitVec.ofNat 64 b) = W + BitVec.ofNat 64 (b + a) :=
  by rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The buffers `G` and `Q` apart from the windows'. -/
theorem wpGQ {D : Nat} {m : MachineData} {G Q Wp : BitVec 64} {d : MachineData}
    (kk : MK D m G Q (bs3 m G Q Wp) d) :
    (16 * ncol m ≠ 0 → 8 * gpn m ≠ 0 → Apart Wp (16 * ncol m) G (8 * gpn m)) ∧
      (16 * ncol m ≠ 0 → 8 * qn m ≠ 0 → Apart Wp (16 * ncol m) Q (8 * qn m)) := by
  have dj := kk.dj
  simp only [Disj, bs3, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true] at dj
  exact ⟨fun a b => (dj.1.2 b a).symm, fun a b => (dj.2.1 b a).symm⟩

/-- **One turn of the windows' fill loop.** -/
theorem winTurn {D k : Nat} {TP : MachineData → Prop} (hp : Placed code k) {m : MachineData} (h : Pre D TP m)
    {G Q Wp : BitVec 64} {i : Nat} {st : MachineState} (h106 : At106 D k m G Q Wp i st) :
    Eventually stepX (fun st' => (i + 1 < ncol m ∧ At106 D k m G Q Wp (i + 1) st') ∨
      (i + 1 = ncol m ∧ AtO D k m G Q Wp maxStackedLog st')) st := by
  have hN := nums h
  have nc := nc158 h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hil := h106.i_lt
  have hk := h106.kk.cf.kept
  obtain ⟨pm, pn, pa, wnw, wO⟩ := wpReg h h106.kk hil
  have hwf : (Env.ofMachine st.data [(B0 m, 760), (Wp + BitVec.ofNat 64 (16 * i), 16)] (fun _ => 0) 0).WF :=
    Env.wf_of ⟨⟨b0m.of_kept hk, b0n⟩, ⟨pm, pn⟩, trivial⟩ (List.pairwise_pair.mpr pa)
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := h106.rsp.trans (fB hN).symm
  have hrax : st.data.regs.get64 .rax = Wp + BitVec.ofNat 64 (16 * i) + BitVec.ofInt 64 8 := by
    rw [show st.data.regs.get64 .rax = _ from h106.rax, BitVec.add_assoc,
      show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  have hm : Match (Env.ofMachine st.data [(B0 m, 760), (Wp + BitVec.ofNat 64 (16 * i), 16)] (fun _ => 0) 0) S106
      st.data := by
    match_with using [S106] [hrsp, hrax] []
  have hrcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (ncol m - i) := h106.rcx
  ok_split w106_ok with a_cs a_k a_ax a_cx a_sp a8 a0 a_ww a_rg b_cs b_k b_ax b_cx b_dx b_si b_sp b208 b24 b8 b0
    b_ww b_rg
  obtain ⟨hpG, hpQ⟩ := wpGQ h106.kk
  have cfx : CallFrame m (F m) (ws m ++ L14w m G) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (h106.kk.cf.words p) (h106.fw p), h106.kk.cf.df, h106.kk.cf.kept⟩
  have hX : ∀ a, InRange (Wp + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 0) (16 - 0) a →
      InRange (B0 m) 752 a ∨ InRange Wp (16 * ncol m) a := fun a ha =>
    .inr (inSub wnw (o := 16 * i) (n := 16) (by omega) (by simpa using ha))
  have l72 : (Env.ofMachine st.data [(B0 m, 760), (Wp + BitVec.ofNat 64 (16 * i), 16)] (fun _ => 0) 0).load 0 72 8 =
      execP m := by
    rw [load_eq (r := 0) rfl (b0m.of_kept hk) (by decide), ← f_b0]
    exact h106.fw (64, execP m) (by simp [L14w])
  walk_open hp w106 hwf h106.pc hm [hrcx] [] as st1 hm1 hc1 hpc1
  · have hlt : i + 1 < ncol m := by leaf_only hc1 [hrcx] [hil, nc]
    have hk01 := hm1.kept hwf
    have hww : writesWithin w106.S0 [(1, 0, 16)] = true := a_ww
    have hf := hm1.sameOutside_range hwf hww (r := 1) (sz := 16) (lo := 0) (hi := 16) rfl pn (by decide)
    have cf1 := cfW2 cfx hm1 hwf hww rfl (by simp [wordsAvoid, sh, ws, L14w]) (by
      intro q hq hne b sz' hb
      simp only [List.mem_singleton] at hq
      subst hq
      simp at hb
      show (16 : Nat) ≤ sz'
      omega)
    have hcs := hm1.calleeSaved a_cs
    have wk := winsW_keep h106.win hf (fun a ha _ => by simpa using ha) wnw (Nat.le_of_lt hil) hil
    have hrg1 : w106.S0.regions[1]? = some 16 := by rw [a_rg]; rfl
    have w0 := hm1.word hwf (r := 1) (o := 0) hrg1 rfl (by decide)
    have w8 := hm1.word hwf (r := 1) (o := 8) hrg1 rfl (by decide)
    rw [a0] at w0
    rw [a8, BitVec.add_assoc, ← BitVec.ofNat_add] at w8
    rw [BitVec.add_zero] at w0
    refine .done _ (.inl ⟨hlt, hpc1, hlt, (hm1.regs .rsp _ a_sp).trans ((eval_ptr rfl 8).trans (fB hN)), ?_, ?_,
      (hcs .rbx rfl).trans h106.rbx, (hcs .rbp rfl).trans h106.rbp, (reg_all hm1 a_k (by simp)).trans h106.r10,
      (reg_all hm1 a_k (by simp)).trans h106.r11, (hcs .r12 rfl).trans h106.r12, (hcs .r13 rfl).trans h106.r13,
      (hcs .r14 rfl).trans h106.r14, (hcs .r15 rfl).trans h106.r15,
      fun p hp => cf1.words p (List.mem_append_right _ hp), fun c hc => ?_,
      MK.step h h106.kk ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ hk01 (by simp [bs3])
        (by simp [bs3]) wO hpG hpQ hf hX⟩)
    · rw [show reg st1.data .rax = _ from hm1.regs .rax _ a_ax]
      simp only [Sym.eval, Env.ofMachine_regs, BinOp.apply, low_W64, ext_W64]
      rw [show st.data.regs.get64 .rax = _ from h106.rax, addL, show 16 * i + 8 + 16 = 16 * (i + 1) + 8 by omega]
    · rw [show reg st1.data .rcx = _ from hm1.regs .rcx _ a_cx]
      simp only [Sym.eval, Env.ofMachine_regs]
      rw [hrcx]
      show BinOp.apply .sub .W64 (BitVec.ofNat 64 (ncol m - i)) (BitVec.ofNat 64 1) = _
      rw [subN (by omega), show ncol m - i - 1 = ncol m - (i + 1) by omega]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | rfl
      · exact wk c hc (by omega)
      · exact ⟨w0, w8⟩
  · have heq : i + 1 = ncol m := by leaf_only hc1 [hrcx] [hil, nc]
    have hk01 := hm1.kept hwf
    have hww : writesWithin w106.S1 [(0, 32, 40), (0, 216, 224), (1, 0, 16)] = true := b_ww
    have hf0 := hm1.sameOutside_within hwf hww
    have cf1 := cfW2 cfx hm1 hwf hww rfl (by simp [wordsAvoid, sh, ws, L14w]) (by
      intro q hq hne b sz' hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact absurd rfl hne
      · simp at hb
        show (16 : Nat) ≤ sz'
        omega)
    have hcs := hm1.calleeSaved b_cs
    have hrg0 : w106.S1.regions[0]? = some 760 := by rw [b_rg]; rfl
    have hrg1 : w106.S1.regions[1]? = some 16 := by rw [b_rg]; rfl
    have w0 := hm1.word hwf (r := 1) (o := 0) hrg1 rfl (by decide)
    have w8 := hm1.word hwf (r := 1) (o := 8) hrg1 rfl (by decide)
    rw [b0] at w0
    rw [b8, BitVec.add_assoc, ← BitVec.ofNat_add] at w8
    rw [BitVec.add_zero] at w0
    have f24 := fword hm1 hwf rfl hrg0 (o := 24) (by decide)
    have f208 := fword hm1 hwf rfl hrg0 (o := 208) (by decide)
    rw [b24] at f24
    rw [b208] at f208
    -- The writes: the frame's top, entry `i`.
    have hf : SameOutside st.data.dmem st1.data.dmem
        (fun a => InRange (B0 m) 752 a ∨ InRange (Wp + BitVec.ofNat 64 (16 * i)) 16 a) := by
      refine hf0.mono fun a hx => ?_
      obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      have b0n' := b0n
      unfold NoWrap at b0n'
      have pn' := pn
      unfold NoWrap at pn'
      rcases hq with rfl | rfl | rfl
      · simp at hb
        obtain ⟨rfl, -⟩ := hb
        exact .inl ((inRange_iff (by omega)).mpr (by dsimp only at h1 h2; omega))
      · simp at hb
        obtain ⟨rfl, -⟩ := hb
        exact .inl ((inRange_iff (by omega)).mpr (by dsimp only at h1 h2; omega))
      · simp at hb
        obtain ⟨rfl, -⟩ := hb
        exact .inr ((inRange_iff (by omega)).mpr (by dsimp only at h1 h2; omega))
    have wA := fApart (wO.2 (by omega)).2.2.2.2.2 wnw b0m (by omega) (by decide)
    have wk := winsW_keep h106.win hf (fun a ha hin => ha.elim (fun h0 => (apX wA wnw b0n hin (inMono h0
      (by decide))).elim) id) wnw (Nat.le_of_lt hil) hil
    refine .done _ (.inr ⟨heq, hpc1, Nat.le_refl _, (hm1.regs .rsp _ b_sp).trans ((eval_ptr rfl 8).trans (fB hN)),
      hm1.regs .rax _ b_ax, hm1.regs .rcx _ b_cx, ?_, ?_,
      (hcs .rbx rfl).trans h106.rbx, (hcs .rbp rfl).trans h106.rbp, (reg_all hm1 b_k (by simp)).trans h106.r10,
      (reg_all hm1 b_k (by simp)).trans h106.r11, (hcs .r12 rfl).trans h106.r12, (hcs .r13 rfl).trans h106.r13,
      (hcs .r14 rfl).trans h106.r14, (hcs .r15 rfl).trans h106.r15, fun p hp => ?_, fun c hc => ?_,
      MK.step h h106.kk ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ hk01 (by simp [bs3])
        (by simp [bs3]) wO hpG hpQ hf fun a ha => ha.elim .inl fun ha => .inr (inSub wnw (o := 16 * i) (n := 16)
          (by omega) ha)⟩)
    · rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ b_si, pS_top, Nat.mul_zero, BitVec.add_zero]
      exact h106.rbp
    · rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ b_dx, pS_top, Nat.sub_zero]
      exact h106.r12
    · rcases List.mem_append.mp hp with hp | hp
      · exact cf1.words p (List.mem_append_right _ hp)
      · simp only [LOw, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · rw [f24]
          exact h106.r14
        · rw [f208]
          simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
          rw [l72, BitVec.add_comm]
    · rw [winS_top]
      rcases Nat.lt_succ_iff_lt_or_eq.mp (heq ▸ hc : c < i + 1) with hc | rfl
      · exact wk c hc (by omega)
      · exact ⟨w0, w8⟩

/-- **`WinOk`**: block 14 to the split's outer head, `__rust_alloc`'s contract. -/
theorem winOk {D k : Nat} {TP : MachineData → Prop} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) : WinOk D TP k := fun m G Q st h h14 =>
  (winEntry hp hra h h14).bind fun _ ⟨Wp, h1⟩ =>
    (Sym.loop (Q := fun st' => AtO D k m G Q Wp maxStackedLog st')
      (fun r st => ∃ i, r = ncol m - i ∧ At106 D k m G Q Wp i st)
      (fun _ st ⟨i, hr, hi⟩ => (winTurn hp h hi).mono fun st' h' => h'.elim
        (fun ⟨_, h'⟩ => .inr ⟨_, by have := hi.i_lt; omega, i + 1, rfl, h'⟩) fun ⟨_, h'⟩ => .inl h')
      ⟨0, rfl, h1⟩).mono fun _ h' => ⟨Wp, h'⟩

end

end

end X86.Pilot.LayoutBuild
