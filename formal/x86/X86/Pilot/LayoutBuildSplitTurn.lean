module

public import X86.Pilot.LayoutBuildSplitKit

/-!
# `cpu::layout::build`: one column of the split

`w130` from `AtI d c`: column `c` of size `d` gets its window (the carving check passes, `carveB`), else nothing;
then the next column, the next size (`AtO (d - 1)`), or past the last one the call to `from_elem` (`AtFE`, whose
contract `FeOk` takes to `At159`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildGenWalks
open X86.Cfg
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **`from_elem`'s call** to `virt` allocated. -/
def FeOk (D : Nat) (TP : MachineData → Prop) (k : Nat) : Prop :=
  ∀ m G Q Wp st, Pre D TP m → AtFE D k m G Q Wp st →
    Eventually stepX (fun st' => ∃ P cap, At159 D k m G Q Wp P cap st') st

/-- **`InnerOk`**, given `FeOk`. -/
theorem innerOk {D k : Nat} {TP : MachineData → Prop} (hp : Placed code k) (hfe : FeOk D TP k) : InnerOk D TP k := by
  intro m G Q Wp d c st h hI
  have hN := nums h
  have nc := nc158 h
  have hk := hI.kk.cf.kept
  have hc := hI.c_lt
  have hd := hI.d30
  have hwf := e130_wf h hI.kk hc (Host.addrOf (k + 159)).toBitVec
  obtain ⟨l10, l2⟩ := e130_loads h hI.kk hc (Host.addrOf (k + 159)).toBitVec
  obtain ⟨wm, wn, wa, wnw, wO⟩ := wpReg h hI.kk hc
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hI.rsp.trans (fB hN).symm
  have hrbx : st.data.regs.get64 .rbx = plP m := hI.rbx
  have hr9 : st.data.regs.get64 .r9 = BitVec.ofNat 64 (16 * c) := hI.r9
  have hr13 : st.data.regs.get64 .r13 = layP m := hI.r13
  have hr10 : st.data.regs.get64 .r10 = Wp := hI.r10
  have hm : Match (E130 m st.data Wp c (Host.addrOf (k + 159)).toBitVec) S130 st.data := by
    match_with using [S130, E130] [hrsp, hrbx, hr9, hr13, hr10] []
  have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 d := hI.rax
  have hr8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 (ncol m - c) := hI.r8
  have hrdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (qn m - pS (nv m) d c (ncol m)) := hI.rdx
  have hrdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 (2 ^ d) := hI.rdi
  have nvlt : nv m c < 2 ^ 64 := BitVec.isLt _
  have hd30 : d ≤ 30 := hd
  have hcb := carveB h hd hc
  have hp2 : 2 ^ d ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hd
  have hqn : 8 * qn m ≤ 2 ^ 63 - 8 := h.ck.qSz
  have hpsle : pS (nv m) d c (ncol m) ≤ qn m := Nat.le_trans (pS_le _) h.ck.carve
  ok_split w130_ok with z0cs z0k z0sp z0r8 z0r9 z0mem z0rg z1cs z1k z1ax z1sp z1r8 z1r9 z1mem z1rg z2k z2ax z2bx
    z2si z2di z2bp z2sp z2r8 z2r9 z2r12 z2ret z2w64 z2w584 z2w576 z2w568 z2w560 z2ww z2rg z3cs z3k z3dx z3sp z3mem
    z3rg z4cs z4k z4dx z4si z4sp z4r8 z4r9 z4w8 z4w0 z4ww z4rg z5cs z5k z5ax z5dx z5si z5sp z5r8 z5r9 z5w8 z5w0 z5ww
    z5rg z6k z6ax z6bx z6dx z6si z6di z6bp z6sp z6r8 z6r9 z6r12 z6ret z6w64 z6w584 z6w576 z6w568 z6w560 z6w8 z6w0 z6ww
    z6rg
  have l10u : (Env.ofMachine st.data [(B0 m, 760), (plP m + BitVec.ofNat 64 (16 * c), 8), (layP m, 160),
      (Wp + BitVec.ofNat 64 (16 * c), 16)] (fun _ => 0) (Host.addrOf (k + 159)).toBitVec).load 1 0 8 =
      BitVec.ofNat 64 (nv m c) := l10
  have hcfx : CallFrame m (F m) (ws m ++ (L14w m G ++ LOw m)) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hI.kk.cf.words p) (hI.fw p), hI.kk.cf.df, hk⟩
  obtain ⟨hpG, hpQ⟩ := wpGQ hI.kk
  have r9e : ∀ (st1 : MachineState) (q : SState), q.reg .r9 = some (.bin .add .W64 (.lit 16) (.reg .r9)) →
      Match (E130 m st.data Wp c
      (Host.addrOf (k + 159)).toBitVec) q st1.data → reg st1.data .r9 = BitVec.ofNat 64 (16 * (c + 1)) :=
    fun st1 q hq hmq => by
      rw [show reg st1.data .r9 = _ from hmq.regs .r9 _ hq]
      simp only [Sym.eval, E130, Env.ofMachine_regs]
      rw [hr9, addN]
      congr 1
      omega
  have r8e : ∀ (st1 : MachineState) (q : SState), q.reg .r8 = some (.bin .sub .W64 (.reg .r8) (.lit 1)) →
      Match (E130 m st.data Wp c
      (Host.addrOf (k + 159)).toBitVec) q st1.data → reg st1.data .r8 = BitVec.ofNat 64 (ncol m - c - 1) :=
    fun st1 q hq hmq => by
      rw [show reg st1.data .r8 = _ from hmq.regs .r8 _ hq]
      simp only [Sym.eval, E130, Env.ofMachine_regs]
      rw [hr8]
      show BinOp.apply .sub .W64 (BitVec.ofNat 64 (ncol m - c)) (BitVec.ofNat 64 1) = _
      rw [subN (by omega)]
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have wA := fApart (wO.2 (by omega)).2.2.2.2.2 wnw b0m (by omega) (by decide)
  have htau : tau m 5 < 2 ^ 64 := BitVec.isLt _
  have hv := h.ck.virt
  have hst : steps m = 2 ^ (tau m 5 % 64) := rfl
  have h64 : tau m 5 % 64 < 64 := Nat.mod_lt _ (by decide)
  have r12E : (Sym.bin .and .W32 (.load 2 152 8) (.lit 63)).eval (E130 m st.data Wp c (Host.addrOf (k + 159)).toBitVec)
      = BitVec.ofNat 64 (tau m 5 % 64) := by
    simp only [Sym.eval]
    rw [l2, andW32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htau]
  have rsiE : (Sym.bin .shl .W64 (.lit 25) (.bin .and .W32 (.load 2 152 8) (.lit 63))).eval
      (E130 m st.data Wp c (Host.addrOf (k + 159)).toBitVec) = BitVec.ofNat 64 (lanes * steps m) := by
    rw [Sym.eval, r12E, Sym.eval, shlN h64 (by rw [← hst]; unfold lanes at hv; omega)]
    rfl
  have rbpE : (Sym.bin .shl .W64 (.lit 1) (.bin .and .W32 (.load 2 152 8) (.lit 63))).eval
      (E130 m st.data Wp c (Host.addrOf (k + 159)).toBitVec) = BitVec.ofNat 64 (steps m) := by
    rw [Sym.eval, r12E, Sym.eval, shlN h64 (by rw [← hst]; unfold lanes at hv; omega), Nat.one_mul]
    rfl
  walk_open hp w130 hwf hI.pc hm stops [E130] [E130, hrax, hr8, hrdx, hrdi, l10u]
    [hd30, hc, nvlt, hcb, hp2, hqn, hpsle, nc] as st1 hm1 hc1 hpc1
  -- Column `c` not of size `d`, more columns.
  · have h1 : c + 1 < ncol m := by leaf_only hc1 [E130, hrax, hr8, l10u] [hd30, hc, nvlt, nc]
    have hne : nv m c ≠ d := by leaf_only hc1 [E130, hrax, hr8, l10u] [hd30, hc, nvlt, nc]
    have hf := same_nil hm1 hwf z0mem
    have hcs := hm1.calleeSaved z0cs
    have cf1 : CallFrame m (F m) (ws m) st1.data :=
      ⟨fun p hp => (hf.word fun _ _ h => h).trans (hI.kk.cf.words p hp), hm1.df.trans hI.kk.cf.df,
        hk.trans (hm1.kept hwf)⟩
    refine .done _ (.inl ⟨h1, hpc1, hd, h1, (hm1.regs .rsp _ z0sp).trans ((eval_ptr rfl 8).trans (fB hN)),
      (reg_all hm1 z0k (by simp)).trans hI.rax, (reg_all hm1 z0k (by simp)).trans hI.rcx,
      (reg_all hm1 z0k (by simp)).trans (hI.rsi.trans (by rw [pSno hne])),
      (reg_all hm1 z0k (by simp)).trans (hI.rdx.trans (by rw [pSno hne])), (reg_all hm1 z0k (by simp)).trans hI.rdi,
      (r8e _ _ z0r8 hm1).trans (by rw [show ncol m - c - 1 = ncol m - (c + 1) by omega]), r9e _ _ z0r9 hm1,
      (hcs .rbx rfl).trans hI.rbx, (hcs .rbp rfl).trans hI.rbp, (reg_all hm1 z0k (by simp)).trans hI.r10,
      (reg_all hm1 z0k (by simp)).trans hI.r11, (hcs .r12 rfl).trans hI.r12, (hcs .r13 rfl).trans hI.r13,
      (hcs .r14 rfl).trans hI.r14, (hcs .r15 rfl).trans hI.r15, fun p hp => (hf.word fun _ _ h => h).trans (hI.fw p hp),
      winNo hI.win hf hne, MK.step h hI.kk cf1 (hm1.kept hwf) (by simp [bs3]) (by simp [bs3]) own0
        (fun h' => absurd rfl h') (fun h' => absurd rfl h') hf fun _ h => h.elim⟩)
  -- Column `c` not of size `d`, the last one: the next size.
  · have h1 : c + 1 = ncol m := by leaf_only hc1 [E130, hrax, hr8, l10u] [hd30, hc, nvlt, nc]
    have hne : nv m c ≠ d := by leaf_only hc1 [E130, hrax, hr8, l10u] [hd30, hc, nvlt, nc]
    have hd1 : 1 ≤ d := by leaf_only hc1 [E130, hrax, hr8, l10u] [hd30, hc, nvlt, nc]
    have hf := same_nil hm1 hwf z1mem
    have hcs := hm1.calleeSaved z1cs
    have cf1 : CallFrame m (F m) (ws m) st1.data :=
      ⟨fun p hp => (hf.word fun _ _ h => h).trans (hI.kk.cf.words p hp), hm1.df.trans hI.kk.cf.df,
        hk.trans (hm1.kept hwf)⟩
    have eP : pS (nv m) d c (ncol m) = pS (nv m) (d - 1) 0 (ncol m) := by
      rw [← pSno hne, h1, show d = d - 1 + 1 by omega, pS_d, Nat.add_sub_cancel]
    have w1 := winNo hI.win hf hne
    refine .done _ (.inr (.inl ⟨h1, hd1, hpc1, by omega, (hm1.regs .rsp _ z1sp).trans ((eval_ptr rfl 8).trans (fB hN)),
      ?_, (reg_all hm1 z1k (by simp)).trans hI.rcx, (reg_all hm1 z1k (by simp)).trans (hI.rsi.trans (by rw [eP])),
      (reg_all hm1 z1k (by simp)).trans (hI.rdx.trans (by rw [eP])),
      (hcs .rbx rfl).trans hI.rbx, (hcs .rbp rfl).trans hI.rbp, (reg_all hm1 z1k (by simp)).trans hI.r10,
      (reg_all hm1 z1k (by simp)).trans hI.r11, (hcs .r12 rfl).trans hI.r12, (hcs .r13 rfl).trans hI.r13,
      (hcs .r14 rfl).trans hI.r14, (hcs .r15 rfl).trans hI.r15, fun p hp => (hf.word fun _ _ h => h).trans (hI.fw p hp),
      fun c' hc' => ?_, MK.step h hI.kk cf1 (hm1.kept hwf) (by simp [bs3]) (by simp [bs3]) own0
        (fun h' => absurd rfl h') (fun h' => absurd rfl h') hf fun _ h => h.elim⟩))
    · rw [show reg st1.data .rax = _ from hm1.regs .rax _ z1ax]
      simp only [Sym.eval, E130, Env.ofMachine_regs]
      rw [hrax]
      show BinOp.apply .sub .W64 (BitVec.ofNat 64 d) (BitVec.ofNat 64 1) = _
      rw [subN hd1]
    · have := w1 c' hc'
      rwa [h1, show d = d - 1 + 1 by omega, winS_d hc'] at this
  -- Past the last column, no window: `from_elem`.
  · have h1 : c + 1 = ncol m := by leaf_only hc1 [E130, hrax, hr8, l10u] [hd30, hc, nvlt, nc]
    have hne : nv m c ≠ d := by leaf_only hc1 [E130, hrax, hr8, l10u] [hd30, hc, nvlt, nc]
    have hd0 : d = 0 := by leaf_only hc1 [E130, hrax, hr8, l10u] [hd30, hc, nvlt, nc]
    have hww : writesWithin w130.S2 [(0, 0, 8), (0, 64, 72), (0, 560, 592)] = true := z2ww
    have hf := hm1.sameOutside_range hwf hww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl (b0n.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at hf
    have cf1 := cfW2 hcfx hm1 hwf hww rfl (by simp [wordsAvoid, sh, ws, L14w, LOw]) (by
      intro q hq hne' _ _ _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> exact absurd rfl hne')
    have hrg0 : w130.S2.regions[0]? = some 760 := by rw [z2rg]; rfl
    have f552 := fword hm1 hwf rfl hrg0 (o := 552) (by decide)
    have f560 := fword hm1 hwf rfl hrg0 (o := 560) (by decide)
    have f568 := fword hm1 hwf rfl hrg0 (o := 568) (by decide)
    have f576 := fword hm1 hwf rfl hrg0 (o := 576) (by decide)
    have f56 := fword hm1 hwf rfl hrg0 (o := 56) (by decide)
    rw [z2w560] at f552
    rw [z2w568] at f560
    rw [z2w576] at f568
    rw [z2w584] at f576
    rw [z2w64] at f56
    have w1 := winNoX hI.win hf (fun a ha hin => apX wA wnw b0n hin (inMono ha (by decide))) wnw hne
    rw [h1, hd0] at w1
    refine (hfe m G Q Wp st1 h ⟨hpc1.1, hpc1.2, (hm1.regs .rsp _ z2sp).trans (ptr0 rfl),
      (hm1.regs .rdi _ z2di).trans ((eval_ptr rfl 608).trans (f_b0 m 600).symm), (hm1.regs .rsi _ z2si).trans rsiE,
      (hm1.regs .rbx _ z2bx).trans ((eval_ptr rfl 608).trans (f_b0 m 600).symm), (hm1.regs .rbp _ z2bp).trans rbpE,
      (hm1.regs .r12 _ z2r12).trans r12E, (reg_all hm1 z2k (by simp)).trans hI.r13,
      (reg_all hm1 z2k (by simp)).trans hI.r14, (reg_all hm1 z2k (by simp)).trans hI.r15, fun p hp => ?_, w1,
      MK.step h hI.kk ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ (hm1.kept hwf)
        (by simp [bs3]) (by simp [bs3]) own0 (fun h' => absurd rfl h') (fun h' => absurd rfl h') hf
        fun a ha => .inl ha⟩).mono fun st' h' => .inr (.inr ⟨h1, hd0, h'⟩)
    rcases List.mem_append.mp hp with hp | hp
    · exact cf1.words p (List.mem_append_right _ hp)
    · simp only [LSw, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact f552.trans hI.r11
      · exact f560.trans hI.rbp
      · exact f568.trans hI.r12
      · exact f576.trans hI.r15
      · exact f56.trans hI.r10
  -- Column `c` of size `d`: its window, more columns.
  · have h1 : c + 1 < ncol m := by leaf_only hc1 [E130, hrax, hr8, l10u] [hd30, hc, nvlt, nc]
    have heq : nv m c = d := by leaf_only hc1 [E130, hrax, hr8, l10u] [hd30, hc, nvlt, nc]
    have hww : writesWithin w130.S4 [(3, 0, 16)] = true := z4ww
    have hf := hm1.sameOutside_range hwf hww (r := 3) (sz := 16) (lo := 0) (hi := 16) rfl wn (by decide)
    have hrg3 : w130.S4.regions[3]? = some 16 := by rw [z4rg]; rfl
    have w0 := hm1.word hwf (r := 3) (o := 0) hrg3 rfl (by decide)
    have w8 := hm1.word hwf (r := 3) (o := 8) hrg3 rfl (by decide)
    rw [z4w0, BitVec.add_zero] at w0
    rw [z4w8, BitVec.add_assoc, ← BitVec.ofNat_add] at w8
    have hcs := hm1.calleeSaved z4cs
    have cf1 := cfW2 hcfx hm1 hwf hww rfl (by simp [wordsAvoid, sh, ws, L14w, LOw]) (by
      intro q hq hne b sz' hb
      simp only [List.mem_singleton] at hq
      subst hq
      simp at hb
      show (16 : Nat) ≤ sz'
      omega)
    have hcb' := hcb heq
    refine .done _ (.inl ⟨h1, hpc1, hd, h1, (hm1.regs .rsp _ z4sp).trans ((eval_ptr rfl 8).trans (fB hN)),
      (reg_all hm1 z4k (by simp)).trans hI.rax, (reg_all hm1 z4k (by simp)).trans hI.rcx, ?_, ?_,
      (reg_all hm1 z4k (by simp)).trans hI.rdi,
      (r8e _ _ z4r8 hm1).trans (by rw [show ncol m - c - 1 = ncol m - (c + 1) by omega]), r9e _ _ z4r9 hm1,
      (hcs .rbx rfl).trans hI.rbx, (hcs .rbp rfl).trans hI.rbp, (reg_all hm1 z4k (by simp)).trans hI.r10,
      (reg_all hm1 z4k (by simp)).trans hI.r11, (hcs .r12 rfl).trans hI.r12, (hcs .r13 rfl).trans hI.r13,
      (hcs .r14 rfl).trans hI.r14, (hcs .r15 rfl).trans hI.r15,
      fun p hp => cf1.words p (List.mem_append_right _ hp),
      winYes hI.win hf (fun a ha _ => by simpa using ha) wnw hc heq hd (w0.trans hI.rsi) (w8.trans hI.rdi),
      MK.step h hI.kk ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ (hm1.kept hwf)
        (by simp [bs3]) (by simp [bs3]) wO hpG hpQ hf
        fun a ha => .inr (inSub wnw (o := 16 * c) (n := 16) (by omega) (by simpa using ha))⟩)
    · rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ z4si]
      simp only [Sym.eval, E130, Env.ofMachine_regs]
      rw [show st.data.regs.get64 .rsi = _ from hI.rsi, hrdi, mulN]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, pSyes heq hd hc]
      congr 2
      omega
    · rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ z4dx]
      simp only [Sym.eval, E130, Env.ofMachine_regs]
      rw [hrdx, hrdi, subN (by omega), pSyes heq hd hc]
      congr 1
      omega
  -- Column `c` of size `d`, the last one: its window, the next size.
  · have h1 : c + 1 = ncol m := by leaf_only hc1 [E130, hrax, hr8, l10u] [hd30, hc, nvlt, nc]
    have heq : nv m c = d := by leaf_only hc1 [E130, hrax, hr8, l10u] [hd30, hc, nvlt, nc]
    have hd1 : 1 ≤ d := by leaf_only hc1 [E130, hrax, hr8, l10u] [hd30, hc, nvlt, nc]
    have hww : writesWithin w130.S5 [(3, 0, 16)] = true := z5ww
    have hf := hm1.sameOutside_range hwf hww (r := 3) (sz := 16) (lo := 0) (hi := 16) rfl wn (by decide)
    have hrg3 : w130.S5.regions[3]? = some 16 := by rw [z5rg]; rfl
    have w0 := hm1.word hwf (r := 3) (o := 0) hrg3 rfl (by decide)
    have w8 := hm1.word hwf (r := 3) (o := 8) hrg3 rfl (by decide)
    rw [z5w0, BitVec.add_zero] at w0
    rw [z5w8, BitVec.add_assoc, ← BitVec.ofNat_add] at w8
    have hcs := hm1.calleeSaved z5cs
    have cf1 := cfW2 hcfx hm1 hwf hww rfl (by simp [wordsAvoid, sh, ws, L14w, LOw]) (by
      intro q hq hne b sz' hb
      simp only [List.mem_singleton] at hq
      subst hq
      simp at hb
      show (16 : Nat) ≤ sz'
      omega)
    have hcb' := hcb heq
    have eP : pS (nv m) d (c + 1) (ncol m) = pS (nv m) (d - 1) 0 (ncol m) := by
      rw [h1, show d = d - 1 + 1 by omega, pS_d, Nat.add_sub_cancel]
    have w1 := winYes hI.win hf (fun a ha _ => by simpa using ha) wnw hc heq hd (w0.trans hI.rsi) (w8.trans hI.rdi)
    refine .done _ (.inr (.inl ⟨h1, hd1, hpc1, by omega, (hm1.regs .rsp _ z5sp).trans ((eval_ptr rfl 8).trans (fB hN)),
      ?_, (reg_all hm1 z5k (by simp)).trans hI.rcx, ?_, ?_,
      (hcs .rbx rfl).trans hI.rbx, (hcs .rbp rfl).trans hI.rbp, (reg_all hm1 z5k (by simp)).trans hI.r10,
      (reg_all hm1 z5k (by simp)).trans hI.r11, (hcs .r12 rfl).trans hI.r12, (hcs .r13 rfl).trans hI.r13,
      (hcs .r14 rfl).trans hI.r14, (hcs .r15 rfl).trans hI.r15,
      fun p hp => cf1.words p (List.mem_append_right _ hp), fun c' hc' => ?_,
      MK.step h hI.kk ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ (hm1.kept hwf)
        (by simp [bs3]) (by simp [bs3]) wO hpG hpQ hf
        fun a ha => .inr (inSub wnw (o := 16 * c) (n := 16) (by omega) (by simpa using ha))⟩))
    · rw [show reg st1.data .rax = _ from hm1.regs .rax _ z5ax]
      simp only [Sym.eval, E130, Env.ofMachine_regs]
      rw [hrax]
      show BinOp.apply .sub .W64 (BitVec.ofNat 64 d) (BitVec.ofNat 64 1) = _
      rw [subN hd1]
    · rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ z5si]
      simp only [Sym.eval, E130, Env.ofMachine_regs]
      rw [show st.data.regs.get64 .rsi = _ from hI.rsi, hrdi, mulN]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← eP, pSyes heq hd hc]
      congr 2
      omega
    · rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ z5dx]
      simp only [Sym.eval, E130, Env.ofMachine_regs]
      rw [hrdx, hrdi, subN (by omega), ← eP, pSyes heq hd hc]
      congr 1
      omega
    · have := w1 c' hc'
      rwa [h1, show d = d - 1 + 1 by omega, winS_d hc'] at this
  -- Past the last column, its window: `from_elem`.
  · have h1 : c + 1 = ncol m := by leaf_only hc1 [E130, hrax, hr8, l10u] [hd30, hc, nvlt, nc]
    have heq : nv m c = d := by leaf_only hc1 [E130, hrax, hr8, l10u] [hd30, hc, nvlt, nc]
    have hd0 : d = 0 := by leaf_only hc1 [E130, hrax, hr8, l10u] [hd30, hc, nvlt, nc]
    have hww : writesWithin w130.S6 [(0, 0, 8), (0, 64, 72), (0, 560, 592), (3, 0, 16)] = true := z6ww
    have hf0 := hm1.sameOutside_within hwf hww
    have hf : SameOutside st.data.dmem st1.data.dmem
        (fun a => InRange (B0 m) 752 a ∨ InRange (Wp + BitVec.ofNat 64 (16 * c)) 16 a) := by
      refine hf0.mono fun a hx => ?_
      obtain ⟨q, hq, b, sz, hb, h1', h2'⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      have b0n' := b0n
      unfold NoWrap at b0n'
      have wn' := wn
      unfold NoWrap at wn'
      rcases hq with rfl | rfl | rfl | rfl
      · simp [E130] at hb
        obtain ⟨rfl, -⟩ := hb
        exact .inl ((inRange_iff (by omega)).mpr (by dsimp only at h1' h2'; omega))
      · simp [E130] at hb
        obtain ⟨rfl, -⟩ := hb
        exact .inl ((inRange_iff (by omega)).mpr (by dsimp only at h1' h2'; omega))
      · simp [E130] at hb
        obtain ⟨rfl, -⟩ := hb
        exact .inl ((inRange_iff (by omega)).mpr (by dsimp only at h1' h2'; omega))
      · simp [E130] at hb
        obtain ⟨rfl, -⟩ := hb
        exact .inr ((inRange_iff (by omega)).mpr (by dsimp only at h1' h2'; omega))
    have cf1 := cfW2 hcfx hm1 hwf hww rfl (by simp [wordsAvoid, sh, ws, L14w, LOw]) (by
      intro q hq hne' b sz' hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact absurd rfl hne'
      · exact absurd rfl hne'
      · exact absurd rfl hne'
      · simp at hb
        show (16 : Nat) ≤ sz'
        omega)
    have hrg0 : w130.S6.regions[0]? = some 760 := by rw [z6rg]; rfl
    have hrg3 : w130.S6.regions[3]? = some 16 := by rw [z6rg]; rfl
    have w0 := hm1.word hwf (r := 3) (o := 0) hrg3 rfl (by decide)
    have w8 := hm1.word hwf (r := 3) (o := 8) hrg3 rfl (by decide)
    rw [z6w0, BitVec.add_zero] at w0
    rw [z6w8, BitVec.add_assoc, ← BitVec.ofNat_add] at w8
    have f552 := fword hm1 hwf rfl hrg0 (o := 552) (by decide)
    have f560 := fword hm1 hwf rfl hrg0 (o := 560) (by decide)
    have f568 := fword hm1 hwf rfl hrg0 (o := 568) (by decide)
    have f576 := fword hm1 hwf rfl hrg0 (o := 576) (by decide)
    have f56 := fword hm1 hwf rfl hrg0 (o := 56) (by decide)
    rw [z6w560] at f552
    rw [z6w568] at f560
    rw [z6w576] at f568
    rw [z6w584] at f576
    rw [z6w64] at f56
    have w1 := winYes hI.win hf (fun a ha hin => ha.elim (fun h0 => (apX wA wnw b0n hin (inMono h0
      (by decide))).elim) id) wnw hc heq hd (w0.trans hI.rsi) (w8.trans hI.rdi)
    rw [h1, hd0] at w1
    refine (hfe m G Q Wp st1 h ⟨hpc1.1, hpc1.2, (hm1.regs .rsp _ z6sp).trans (ptr0 rfl),
      (hm1.regs .rdi _ z6di).trans ((eval_ptr rfl 608).trans (f_b0 m 600).symm), (hm1.regs .rsi _ z6si).trans rsiE,
      (hm1.regs .rbx _ z6bx).trans ((eval_ptr rfl 608).trans (f_b0 m 600).symm), (hm1.regs .rbp _ z6bp).trans rbpE,
      (hm1.regs .r12 _ z6r12).trans r12E, (reg_all hm1 z6k (by simp)).trans hI.r13,
      (reg_all hm1 z6k (by simp)).trans hI.r14, (reg_all hm1 z6k (by simp)).trans hI.r15, fun p hp => ?_, w1,
      MK.step h hI.kk ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ (hm1.kept hwf)
        (by simp [bs3]) (by simp [bs3]) wO hpG hpQ hf
        fun a ha => ha.elim .inl fun ha => .inr (inSub wnw (o := 16 * c) (n := 16) (by omega) ha)⟩).mono
      fun st' h' => .inr (.inr ⟨h1, hd0, h'⟩)
    rcases List.mem_append.mp hp with hp | hp
    · exact cf1.words p (List.mem_append_right _ hp)
    · simp only [LSw, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact f552.trans hI.r11
      · exact f560.trans hI.rbp
      · exact f568.trans hI.r12
      · exact f576.trans hI.r15
      · exact f56.trans hI.r10
