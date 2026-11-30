module

public import X86.Pilot.LayoutBuildShFree
public import X86.Pilot.LayoutBuildHWalks

/-!
# `cpu::layout::build`: the memory columns' checks and chunk views (`ShChkOk`)

From `At562`, `wH0` (the checks; the column indices below `ncol = 158`, `Wp` nonnull and the windows' lengths `cells`
refute its five panics), the three `DIV`s by 4096 between `wH0`, `wH1`, `wH2`, `wH3`, to the `callq` at 707 (`At707`).
Every write is the frame's: `BodyF.keep`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildHWalks X86.Cfg
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

/-! ## Values -/

theorem eval_leaves [Labels] (E : Env) (v : BitVec 64) :
    ∀ n s, (∀ x ∈ iteLeaves n s, x.eval E = v) → s.eval E = v
  | 0, s, h => h s (by simp [iteLeaves])
  | n + 1, s, h => by
    cases s with
    | ite c a b =>
      simp only [iteLeaves, List.mem_append] at h
      simp only [Sym.eval]
      split
      · exact eval_leaves E v n a fun x hx => h x (.inl hx)
      · exact eval_leaves E v n b fun x hx => h x (.inr hx)
    | _ => exact h _ (by simp [iteLeaves])

theorem ceil_eval [Labels] {E : Env} {a : Sym} {x : Nat} (ha : a.eval E = BitVec.ofNat 64 x) (hx : x < 2 ^ 64) :
    (ceilS a).eval E = BitVec.ofNat 64 (nChunks x) := by
  have hr : x % 4096 < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  have u1 : BitVec.ofNat 64 x / BitVec.ofNat 64 4096 = BitVec.ofNat 64 (x / 4096) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]
  have u2 : BitVec.ofNat 64 x % BitVec.ofNat 64 4096 = BitVec.ofNat 64 (x % 4096) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt hr]
  have hc : (BitVec.ofNat 64 (x % 4096)).ult (BitVec.ofNat 64 1) = decide (x % 4096 = 0) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr]
    by_cases h0 : x % 4096 = 0 <;> simp [h0] <;> omega
  simp only [ceilS, Sym.eval, SBool.eval, ha, BinOp.apply, low_W64, ext_W64, CmpOp.apply, u1, u2, hc]
  apply BitVec.eq_of_toNat_eq
  unfold nChunks chunk
  by_cases h0 : x % 4096 = 0
  · simp only [h0, decide_true, ite_true, BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits,
      Nat.reducePow]
    omega
  · simp only [h0, decide_false, Bool.false_eq_true, ite_false, BitVec.toNat_sub, BitVec.toNat_ofNat,
      Width.bits, Nat.reducePow]
    omega

theorem nChunks_lt (x : Nat) (hx : x < 2 ^ 64) : nChunks x < 2 ^ 64 := by
  unfold nChunks chunk
  omega

section
variable [AllocModel] [XHost]

/-- **`BodyF` through a step** whose writes `X` it survives, the frame's caller words, the registry at its buffers
and `Keep` given. -/
theorem BodyF.keep {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {d d' : MachineData} (hb : BodyF D V m B d) (cf : CallFrame m (F m) (ws m) d') (hkd : Kept d.dmem d'.dmem)
    {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X) (hX : BodyX m d.dmem X)
    (hl : ∀ b ∈ B.listF m, b.2 ≠ 0 → live d'.dmem b.1 = live d.dmem b.1) (kp : Keep D m d'.dmem) :
    BodyF D V m B d' := by
  have nc := h.ck.nc
  have gO := hb.own (B.G, 8 * gpn m) (by simp [Bufs.listF])
  have wO := hb.own (B.Wp, 16 * ncol m) (by simp [Bufs.listF])
  have iO := hb.own (B.I, 200 * nrows m) (by simp [Bufs.listF])
  refine ⟨cf, fun b hb' => (hb.own b hb').keep (hl b hb') hkd, hb.dj, fun i hi => ?_, fun c hc => ?_,
    inAt_keep hb.inp fun i hi => iO.word hf hX hi, kp, hb.pc⟩
  · rw [gO.word hf hX (i := i) (by omega)]
    exact hb.gV i hi
  · obtain ⟨h1, h2⟩ := hb.wins c hc
    have e0 := wO.word hf hX (i := 2 * c) (by omega)
    have e8 := wO.word hf hX (i := 2 * c + 1) (by omega)
    rw [show 8 * (2 * c) = 16 * c by omega] at e0
    rw [show 8 * (2 * c + 1) = 16 * c + 8 by omega] at e8
    exact ⟨e8.trans h1, fun hn => e0.trans (h2 hn)⟩

/-- The checks' environment: the stack, the windows' first three entries. -/
abbrev EH (m : MachineData) (B : Bufs) (d : MachineData) : Env :=
  Env.ofMachine d [(B0 m, 760), (B.Wp, 48)] (fun _ => 0) 0

/-- **What the checks' environment gives**: well formed, the frame's words, the windows' pointers and lengths. -/
theorem eh_facts {D k : Nat} {TP : MachineData → Prop} {V : Vals} {m : MachineData} {B : Bufs} {st : MachineState}
    (h : Pre D TP m) (hA : At562 D V k m B st) :
    (EH m B st.data).WF ∧ (∀ o w, (o, w) ∈ fws m B → o ≤ 744 → (EH m B st.data).load 0 (o + 8) 8 = w) ∧
      (∀ c < 3, (EH m B st.data).load 1 (16 * c) 8 = word st.data.dmem (B.Wp + BitVec.ofNat 64 (16 * c))) ∧
      (∀ c < 3, (EH m B st.data).load 1 (16 * c + 8) 8 = BitVec.ofNat 64 (cells m)) ∧ B.Wp ≠ 0 := by
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hb := hA.bd
  have hk0 := hb.cf.kept
  have nc := h.ck.nc
  have wO := hb.own (B.Wp, 16 * ncol m) (by simp [Bufs.listF])
  have n16 : 16 * ncol m ≠ 0 := by rw [nc]; decide
  obtain ⟨wnz, -, wm, wnw, -, wf⟩ := wO.2 n16
  have wAp : Apart B.Wp (16 * ncol m) (B0 m) 760 := fApart wf wnw b0m (by omega) (by decide)
  have w48 : 48 ≤ 16 * ncol m := by rw [nc]; decide
  refine ⟨Env.wf_of ⟨⟨b0m.of_kept hk0, b0n⟩, ⟨wm.mono w48, wnw.mono w48⟩, trivial⟩
    (show List.Pairwise (fun e e' : BitVec 64 × Nat => Apart e.1 e.2 e'.1 e'.2) [(B0 m, 760), (B.Wp, 48)] by
      simp [(wAp.mono w48 (Nat.le_refl _)).symm]), fun o w hw ho => ?_, fun c hc => ?_, fun c hc => ?_, wnz⟩
  · rw [load_eq (r := 0) rfl (b0m.of_kept hk0) (by omega), ← f_b0]
    exact hA.fw (o, w) hw
  · exact load_eq (r := 1) rfl (wm.mono w48) (by omega)
  · rw [load_eq (r := 1) rfl (wm.mono w48) (by omega),
      (hb.wins c (by rw [nc]; exact Nat.lt_trans hc (by decide))).1, h.ck.mem c hc]

omit [AllocModel] [XHost] in
theorem cells_lt (m : MachineData) : cells m < 2 ^ 64 := by unfold cells; exact BitVec.isLt _

/-- **At the `callq`** (707), from `wH3`'s leaf. -/
theorem shFin {D k : Nat} {TP : MachineData → Prop} {V : Vals} {m : MachineData} {B : Bufs} {st st' : MachineState}
    (h : Pre D TP m) (hA : At562 D V k m B st)
    (hlab : (Labels.label X86.Code.F.New_call_16.sym).toBitVec.toNat < 2 ^ 32)
    (hm : Match (EH m B st.data) wH3.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + 707)) : At707 D V k m B st' := by
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hb := hA.bd
  have hk0 := hb.cf.kept
  obtain ⟨hwf, ld0, ld1p, ld1l, -⟩ := eh_facts h hA
  have l72 : (EH m B st.data).load 0 72 8 = execP m := ld0 64 (execP m) (by simp [fws]) (by decide)
  ok_split wH3_ok with a_sp a_dx a_bx a_12 a_13 a_14 a_si a_di a_ww a_rg
  ok_split wH3_mem with m272 m280 m288 m296 m304 m144 m152 m112 m120 m128 mMax mV
  have hrg : wH3.S0.regions[0]? = some 760 := by rw [a_rg]; rfl
  have wd : ∀ o, o + 16 ≤ 760 → word st'.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym wH3.S0.mem 0 (o + 8) 8).eval (EH m B st.data) := fun o ho => fword hm hwf rfl hrg ho
  have pt : ∀ o, (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval (EH m B st.data) = F m + BitVec.ofNat 64 o :=
    fun o => (eval_ptr rfl (o + 8)).trans (f_b0 m o).symm
  have vw : ∀ c < 3, loadSym wH3.S0.mem 0 (440 + 32 * c) 8 = .load 1 (16 * c) 8 ∧
      loadSym wH3.S0.mem 0 (448 + 32 * c) 8 = .lit 4096 ∧
      loadSym wH3.S0.mem 0 (456 + 32 * c) 8 = .load 1 (16 * c + 8) 8 ∧
      loadSym wH3.S0.mem 0 (464 + 32 * c) 8 = cS c := fun c hc => by
    have := List.all_eq_true.mp mV c (List.mem_range.mpr hc)
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  -- The chunk counts, their maximum, the blocks.
  have hcS : ∀ c < 3, (cS c).eval (EH m B st.data) = BitVec.ofNat 64 (nCe m) := fun c hc =>
    ceil_eval (ld1l c hc) (cells_lt m)
  have hM : (loadSym wH3.S0.mem 0 656 8).eval (EH m B st.data) = BitVec.ofNat 64 (nCe m) :=
    eval_leaves _ _ 4 _ fun x hx => by
      have := List.all_eq_true.mp mMax x hx
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with (rfl | rfl) | rfl
      · exact hcS 0 (by decide)
      · exact hcS 1 (by decide)
      · exact hcS 2 (by decide)
  have hnc : nCe m < 2 ^ 64 := nChunks_lt _ (cells_lt m)
  have hB : (loadSym wH3.S0.mem 0 128 8).eval (EH m B st.data) = BitVec.ofNat 64 (nbCe m) := by
    rw [m128]
    simp only [Sym.eval, SBool.eval, hM]
    rw [ultN hnc (by decide)]
    unfold nbCe
    by_cases hl : nCe m < 128
    · simp [decide_eq_true hl, Nat.min_eq_left (Nat.le_of_lt hl)]
    · simp [decide_eq_false hl, Nat.min_eq_right (show 128 ≤ nCe m by omega)]
  -- The frame.
  have hf : SameOutside st.data.dmem st'.data.dmem (InRange (B0 m) 752) := by
    have h' := hm.sameOutside_range hwf a_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
      (b0n.mono (by decide)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have cfx : CallFrame m (F m) (ws m ++ fws m B) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hb.cf.words p) (hA.fw p), hb.cf.df, hk0⟩
  have cf1 := cfW cfx hm hwf a_ww rfl (by simp [wordsAvoid, sh, ws, fws]) (by decide)
  have gO := hb.own (B.G, 8 * gpn m) (by simp [Bufs.listF])
  obtain ⟨-, kp1, hl1⟩ := memStep h gO hb.gV hb.kp hf fun a ha => b0X h ha
  have hX : BodyX m st.data.dmem (InRange (B0 m) 752) := fun a ha => .inl (b0X h ha).1
  have bd1 := BodyF.keep h hb ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩
    (hm.kept hwf) hf hX (fun b _ _ => hl1 _) kp1
  have qO := hb.own (B.Q, 8 * qn m) (by simp [Bufs.listF])
  have pO := hb.own (B.P, 8 * B.Pc) (by simp [Bufs.listF])
  have wO := hb.own (B.Wp, 16 * ncol m) (by simp [Bufs.listF])
  have nc := h.ck.nc
  have hpcB := hb.pc
  have cols1 := ColsP.keep h hA.cols (fun j hj => qO.word hf hX (by omega)) (fun x hx => pO.word hf hX (by omega))
  refine ⟨hpc, (hm.regs .rsp _ a_sp).trans ((eval_ptr rfl 8).trans (fB hN)), (hm.regs .rdi _ a_di).trans hB, ?_,
    (hm.regs .rdx _ a_dx).trans (pt 264), (hm.regs .rbx _ a_bx).trans (pt 264), hm.regs .r12 _ a_12,
    (hm.regs .r13 _ a_13).trans (pt 432), (hm.regs .r14 _ a_14).trans (pt 368), cf1.df.trans h.df, ?_,
    fun c hc => ?_, cols1, bd1⟩
  · rw [show reg st'.data .rsi = _ from hm.regs .rsi _ a_si]
    apply BitVec.eq_of_toNat_eq
    show (UnOp.apply .trunc .W32 (Labels.label X86.Code.F.New_call_16.sym).toBitVec).toNat = _
    simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
    omega
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact cf1.words p (List.mem_append_right _ hp)
    simp only [LCe, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_range] at hp
    rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨c, hc, rfl | rfl | rfl⟩
    · rw [wd 264 (by decide), m272]; exact pt 15
    · rw [wd 272 (by decide), m280]; exact pt 648
    · rw [wd 280 (by decide), m288]; exact pt 120
    · rw [wd 288 (by decide), m296]; exact pt 136
    · rw [wd 296 (by decide), m304]; rfl
    · rw [wd 136 (by decide), m144]; exact pt 432
    · rw [wd 144 (by decide), m152]; exact pt 104
    · rw [wd 104 (by decide), m112]; exact l72
    · rw [wd 112 (by decide), m120]; exact pt 368
    · rw [wd 120 (by decide)]; exact hB
    · rw [wd 648 (by decide)]; exact hM
    · obtain ⟨-, v, -, -⟩ := vw c hc
      rw [wd (440 + 32 * c) (by omega), show 440 + 32 * c + 8 = 448 + 32 * c by omega, v]
      rfl
    · obtain ⟨-, -, v, -⟩ := vw c hc
      rw [wd (448 + 32 * c) (by omega), show 448 + 32 * c + 8 = 456 + 32 * c by omega, v]
      exact ld1l c hc
    · obtain ⟨-, -, -, v⟩ := vw c hc
      rw [wd (456 + 32 * c) (by omega), show 456 + 32 * c + 8 = 464 + 32 * c by omega, v]
      exact hcS c hc
  · obtain ⟨v, -, -, -⟩ := vw c hc
    rw [wd (432 + 32 * c) (by omega), show 432 + 32 * c + 8 = 440 + 32 * c by omega, v]
    have e := wO.word hf hX (i := 2 * c) (by rw [nc]; exact Nat.le_trans (by omega) (show 48 ≤ 16 * 158 by decide))
    rw [show 8 * (2 * c) = 16 * c by omega] at e
    exact (ld1p c hc).trans e.symm

/-- **The memory columns' checks and chunk views** (562 to 707). -/
theorem shChkOk {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k)
    (hlab : (Labels.label X86.Code.F.New_call_16.sym).toBitVec.toNat < 2 ^ 32) : ShChkOk D TP V k := by
  intro m B st h hA
  have hN := nums h
  obtain ⟨hwf, ld0, -, ld1l, wnz⟩ := eh_facts h hA
  have nc158 : ncol m = 158 := by rw [h.ck.nc]; rfl
  have l32 : (EH m B st.data).load 0 32 8 = BitVec.ofNat 64 (ncol m) := ld0 24 _ (by simp [fws]) (by decide)
  have l64 : (EH m B st.data).load 0 64 8 = B.Wp := ld0 56 _ (by simp [fws]) (by decide)
  have l600 : (EH m B st.data).load 0 600 8 = BitVec.ofNat 64 (cells m) := ld0 592 _ (by simp [fws]) (by decide)
  have l8 : (EH m B st.data).load 1 8 8 = BitVec.ofNat 64 (cells m) := ld1l 0 (by decide)
  have l24 : (EH m B st.data).load 1 24 8 = BitVec.ofNat 64 (cells m) := ld1l 1 (by decide)
  have l40 : (EH m B st.data).load 1 40 8 = BitVec.ofNat 64 (cells m) := ld1l 2 (by decide)
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have hm : Match (EH m B st.data) SH st.data := by
    have h0 : Match (EH m B st.data) (init [760, 48] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlias (x := .load 0 64 8) (r := 1) (o := 0) (by
      rw [show (Sym.load 0 64 8).eval (EH m B st.data) = (EH m B st.data).load 0 64 8 from rfl, l64,
        Env.base_eq (b := B.Wp) (n := 48) rfl]
      simp)
  have hdp : (divD .W64 .rdi :: code.drop 658).IsInfixAt Host.prog (k + 657) :=
    List.IsInfixAt.trans (show (divD .W64 .rdi :: code.drop 658).IsInfixAt code 657 from ⟨[], by decide +kernel⟩)
      hp.1 (List.cons_ne_nil _ _)
  have dv : ∀ {S S' : SState} {d : MachineData}, Match (EH m B st.data) S d → divState .W64 .rdi S = some S' →
      S.reg .rdx = some (.lit 0) → S.reg .rdi = some (.lit 4096) →
      Eventually stepX (fun s => Match (EH m B st.data) S' s.data ∧ s.pc = Host.addrOf (k + 657 + 1))
        ⟨d, Host.addrOf (k + 657)⟩ := fun hm1 hS hx hi =>
    div_ok rfl hdp hwf hm1 hS (by rw [get_low64, hm1.regs .rdx _ hx]; rfl)
      (by rw [get_low64, hm1.regs .rdi _ hi]; show (BitVec.ofNat 64 4096).toNat ≠ 0; decide)
  ok_split wH_regs with r1 r2 r3 r4 r5 r6
  obtain ⟨d0, d1, d2⟩ := wH_div
  have hS1 : divState .W64 .rdi wH0.S4 = some SH1 := by
    unfold SH1
    rw [l0]
    cases e : divState .W64 .rdi wH0.S4 with
    | none => exact absurd (e ▸ d0) (by decide)
    | some S => rfl
  have hS2 : divState .W64 .rdi wH1.S0 = some SH2 := by
    unfold SH2
    rw [l1]
    cases e : divState .W64 .rdi wH1.S0 with
    | none => exact absurd (e ▸ d1) (by decide)
    | some S => rfl
  have hS3 : divState .W64 .rdi wH2.S0 = some SH3 := by
    unfold SH3
    rw [l2]
    cases e : divState .W64 .rdi wH2.S0 with
    | none => exact absurd (e ▸ d2) (by decide)
    | some S => rfl
  walk_open hp wH0 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have c := hc1.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64] at c
    rw [l32, nc158] at c
    exact absurd c (by decide)
  · have c := hc1.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64] at c
    rw [l32, nc158] at c
    exact absurd c (by decide)
  · have c := hc1.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64] at c
    rw [l32, nc158] at c
    exact absurd c (by decide)
  · have c := hc1.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self] at c
    rw [l64] at c
    exact (wnz (beq_iff_eq.mp c)).elim
  · simp only [Stop.Ok] at hpc1
    rcases st1 with ⟨d1, pc1⟩
    simp only at hpc1
    subst hpc1
    refine (dv hm1 hS1 r1 r2).bind fun st2 ⟨hm2, hpc2⟩ => ?_
    walk_open hp wH1 hwf hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
    simp only [Stop.Ok] at hpc3
    rcases st3 with ⟨d3, pc3⟩
    simp only at hpc3
    subst hpc3
    refine (dv hm3 hS2 r3 r4).bind fun st4 ⟨hm4, hpc4⟩ => ?_
    walk_open hp wH2 hwf hpc4 hm4 [] [] as st5 hm5 hc5 hpc5
    simp only [Stop.Ok] at hpc5
    rcases st5 with ⟨d5, pc5⟩
    simp only at hpc5
    subst hpc5
    refine (dv hm5 hS3 r5 r6).bind fun st6 ⟨hm6, hpc6⟩ => ?_
    walk_open hp wH3 hwf hpc6 hm6 [] [] as st7 hm7 hc7 hpc7
    exact .done _ (shFin h hA hlab hm7 hpc7)
  · have c := hc1.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64] at c
    rw [l40, l600] at c
    simp at c
  · have c := hc1.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64] at c
    rw [l24, l600] at c
    simp at c
  · have c := hc1.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64] at c
    rw [l8, l600] at c
    simp at c

end

end

end X86.Pilot.LayoutBuild
