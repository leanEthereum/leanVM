module

public import X86.Cfg.SpecWDotRows

/-!
# `dot_rows`' pool task (`New_call_20`), every step's writes confined: the products and the store
-/

namespace X86.Pilot.DotRowsTask

open X86.Sym X86.Code.F.New_call_69122d05
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.XmulXAtF128 (tmL pL pL_lane0 pL_lane1)

@[expose] public section

section
variable [XHostV]

/-- **A product turn**: weight `j` times word `j` into both limbs' sums; the next turn, or the last into `try_map`. -/
theorem iturnW {k : Nat} (hp : Placed code k) (htm : SpecW (Labels.label tmL) ReduceMap.Pre ReduceMap.Wt ReduceMap.Post)
    {m : MachineData} (hpre : Pre m) {i j : Nat} (st : MachineState) (hH : IHead k m i j st) :
    Eventually (wstep (Wt m)) (fun st' => IHead k m i (j + 1) st' ∨ A89 k m i st') st := by
  obtain ⟨hg, hal⟩ := g_nat hpre
  have k0 := hpre.kNw
  have w0 := hpre.wNw
  have r0 := hpre.rNw
  unfold NoWrap at k0 w0 r0
  have hk := hH.fix.kept
  have hge := hH.ge
  have hlt := hH.lt
  have hjn := hH.jn
  have hb := hpre.bnd i hge hlt
  have hnW : nOf m ≤ (wOf m).toNat := Nat.min_le_left _ _
  have hle : i ≤ eOf m := Nat.le_of_lt hlt
  have hrw : 8 * ((wOf m).toNat * i + j) + 8 ≤ 8 * (rlenOf m).toNat := by
    have : (wOf m).toNat * i + j + 1 ≤ (rlenOf m).toNat := by omega
    omega
  let E := Env.ofMachine st.data [(G m, 208), (wtpOf m + BitVec.ofNat 64 (16 * j), 16),
    (rowsOf m + BitVec.ofNat 64 (8 * ((wOf m).toNat * i + j)), 8)] (fun _ => 0) (Host.addrOf (k + 89)).toBitVec
  have m1 : Mapped st.data.dmem (wtpOf m + BitVec.ofNat 64 (16 * j)) 16 :=
    (hpre.wMap.shift (o := 16 * j) (n' := 16) (by omega)).of_kept hk
  have m2 : Mapped st.data.dmem (rowsOf m + BitVec.ofNat 64 (8 * ((wOf m).toNat * i + j))) 8 :=
    (hpre.rMap.shift (o := 8 * ((wOf m).toNat * i + j)) (n' := 8) hrw).of_kept hk
  have a01 : Apart (G m) 208 (wtpOf m + BitVec.ofNat 64 (16 * j)) 16 :=
    hpre.kw.part hpre.kNw hpre.wNw (by omega) (by decide) (by decide)
  have a02 : Apart (G m) 208 (rowsOf m + BitVec.ofNat 64 (8 * ((wOf m).toNat * i + j))) 8 :=
    hpre.kr.part hpre.kNw hpre.rNw hrw (by decide) (by decide)
  have a12 : Apart (wtpOf m + BitVec.ofNat 64 (16 * j)) 16 (rowsOf m + BitVec.ofNat 64 (8 * ((wOf m).toNat * i + j))) 8
    :=
    hpre.wr.shift hpre.wNw hpre.rNw (by omega) hrw (by decide) (by decide)
  have n1 : NoWrap (wtpOf m + BitVec.ofNat 64 (16 * j)) 16 := hpre.wNw.shift (o := 16 * j) (n' := 16) (by omega)
    (by decide)
  have n2 : NoWrap (rowsOf m + BitVec.ofNat 64 (8 * ((wOf m).toNat * i + j))) 8 :=
    hpre.rNw.shift (o := 8 * ((wOf m).toNat * i + j)) (n' := 8) hrw (by decide)
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap.of_kept hk, hpre.kNw⟩, ⟨m1, n1⟩, ⟨m2, n2⟩, trivial⟩
    (by simp [E, a01, a02, a12])
  have hm : Match E SI st.data := by
    have h0 : Match E (init [208, 16, 8] [(.rsp, .ptr 0 32), (.r12, .ptr 0 96), (.r13, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
        ⟨hH.rsp.trans (eval_ptr rfl 32).symm, hH.r12.trans (eval_ptr rfl 96).symm,
        hH.r13.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlias ?_).withAlias ?_).withAlign (r := 0) (k := 4) ?_
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r9) (BinOp.apply .shl .W64 (st.data.regs.get64 .r10)
        (BitVec.ofNat 64 4)) = _
      rw [Env.base_eq (b := wtpOf m + BitVec.ofNat 64 (16 * j)) (n := 16) rfl, hH.r9, hH.r10]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Nat.shiftLeft_eq,
        Width.bits]
      omega
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r8) (BinOp.apply .mul .W64 (st.data.regs.get64 .r10)
        (BitVec.ofNat 64 8)) = _
      rw [Env.base_eq (b := rowsOf m + BitVec.ofNat 64 (8 * ((wOf m).toNat * i + j))) (n := 8) rfl, hH.r8, hH.r10]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits]
      omega
    · rw [Env.base_eq (b := G m) (n := 208) rfl]; omega
  have hw0 : (Sym.load 1 0 8).eval E = wt m 0 j := by
    show E.load 1 0 8 = _
    rw [load_eq (r := 1) rfl m1 (by decide), BitVec.add_zero, rdw hpre hle hH.prog.frame hpre.ow hpre.kw hpre.wNw
      (by omega)]
    unfold wt
    rw [Nat.mul_zero, Nat.add_zero]
  have hw1 : (Sym.load 1 8 8).eval E = wt m 1 j := by
    show E.load 1 8 8 = _
    rw [load_eq (r := 1) rfl m1 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add,
      rdw hpre hle hH.prog.frame hpre.ow hpre.kw hpre.wNw (by omega)]
    unfold wt
    rw [Nat.mul_one]
  have hr : (Sym.load 2 0 8).eval E = rowW m i j := by
    show E.load 2 0 8 = _
    rw [load_eq (r := 2) rfl m2 (by decide), BitVec.add_zero, rdw hpre hle hH.prog.frame hpre.orr hpre.kr hpre.rNw hrw]
    rfl
  have hl : ∀ (c q : Nat) (a : Sym), a.eval E = wt m c j → (lane a q).eval E =
      (BitVec.clmul (wt m c j) (rowW m i j)).extractLsb' (64 * q) 64 → True := fun _ _ _ _ _ => trivial
  clear hl
  have l00 : (lane (.load 1 0 8) 0).eval E = pLo m 0 i j := by
    show (Sym.vlane (pL (.load 1 0 8) (.load 2 0 8)) 0).eval E = _
    rw [pL_lane0, hw0, hr]; rfl
  have l01 : (lane (.load 1 0 8) 1).eval E = pHi m 0 i j := by
    show (Sym.vlane (pL (.load 1 0 8) (.load 2 0 8)) 1).eval E = _
    rw [pL_lane1, hw0, hr]; rfl
  have l10 : (lane (.load 1 8 8) 0).eval E = pLo m 1 i j := by
    show (Sym.vlane (pL (.load 1 8 8) (.load 2 0 8)) 0).eval E = _
    rw [pL_lane0, hw1, hr]; rfl
  have l11 : (lane (.load 1 8 8) 1).eval E = pHi m 1 i j := by
    show (Sym.vlane (pL (.load 1 8 8) (.load 2 0 8)) 1).eval E = _
    rw [pL_lane1, hw1, hr]; rfl
  have hx : ∀ (r : Reg64) (a : Sym) (v w : BitVec 64), st.data.regs.get64 r = v → a.eval E = w →
      (Sym.bin .xor .W64 (.reg r) a).eval E = v ^^^ w := fun r a v w h1 h2 => by
    show BinOp.apply .xor .W64 (st.data.regs.get64 r) (a.eval E) = _
    rw [h1, h2]; simp only [BinOp.apply, low_W64, ext_W64]
  have hn64 : nOf m < 2 ^ 64 := Nat.lt_of_le_of_lt hnW (wOf m).isLt
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r10) (.lit 1)) (.reg .rdx))).eval E =
      b → (b = true ↔ j + 1 ≠ nOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hb
    rw [← hb, show E.regs .r10 = _ from hH.r10, show E.regs .rdx = _ from hH.rdx, ← BitVec.ofNat_add]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro h h'; exact h (by rw [h'])
    · intro h h'
      apply h
      have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hn64] at this
      exact this
  have hok := wI_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hrg0, hww0⟩, hr0⟩, hrg1⟩, hmi1⟩, hww1⟩, hr1⟩ := hok
  simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg0 hrg1
  simp only [memIs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hmi1
  obtain ⟨ax0, cx0, si0, di0, dx0, r80, r90, r100, sp0, r120, r130, r140⟩ := hrg0
  obtain ⟨si1, di1, sp1, bx1, r141, r121, r131⟩ := hrg1
  obtain ⟨m96, m104, m112, m120⟩ := hmi1
  refine walk_thenW hp wI hwf ⟨trivial, rfl, trivial, rfl, trivial⟩
    (allWithin_box (r := 0) (lo := 0) (hi := 200) wI wI_w rfl (by decide) (covG hpre)) hH.pc hm
      ⟨fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · have hn1 := (hcond _ hc.1).mp rfl
    have hf := hm1.sameOutside_within hwf hww0
    refine ⟨hpc1, hge, hlt, by omega, (hm1.regs .r8 _ r80).trans hH.r8, (hm1.regs .r9 _ r90).trans hH.r9, ?_,
      (hm1.regs .rdx _ dx0).trans hH.rdx, (hm1.regs .rsi _ si0).trans (hx _ _ _ _ hH.rsi l00),
      (hm1.regs .rdi _ di0).trans (hx _ _ _ _ hH.rdi l01), (hm1.regs .rax _ ax0).trans (hx _ _ _ _ hH.rax l10),
      (hm1.regs .rcx _ cx0).trans (hx _ _ _ _ hH.rcx l11), (hm1.regs .r14 _ r140).trans hH.r14,
      (hm1.regs .r12 _ r120).trans (eval_ptr rfl 96), (hm1.regs .r13 _ r130).trans (eval_ptr rfl 32),
      (hm1.regs .rsp _ sp0).trans (eval_ptr rfl 32),
      fix_of hH.fix hf (notW (by decide) rfl hpre.kNw) (hm1.kept hwf) hm1.df,
      prog_of hpre hH.prog hle hf (inG (by decide) rfl hpre.kNw)⟩
    rw [hm1.regs .r10 _ r100]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r10) (BitVec.ofNat 64 1) = _
    rw [hH.r10]; simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  · have hn1 : j + 1 = nOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    simp only [Stop.Ok] at hpc1
    have hwd : ∀ o, o + 8 ≤ 208 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wI.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 208) (by rw [hr1]; rfl) rfl ho
    have hf := hm1.sameOutside_within hwf hww1
    refine Eventually.monoW (callStepW htm hpre st1 ⟨hpc1.1, hpc1.2, hge, hlt,
      (hm1.regs .rdi _ di1).trans (eval_ptr rfl 32), (hm1.regs .rsi _ si1).trans (eval_ptr rfl 96),
      (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 24),
      by rw [hwd 96 (by decide), m96, hx _ _ _ _ hH.rsi l00, ← hn1]; rfl,
      by rw [hwd 104 (by decide), m104, hx _ _ _ _ hH.rdi l01, ← hn1]; rfl,
      by rw [hwd 112 (by decide), m112, hx _ _ _ _ hH.rax l10, ← hn1]; rfl,
      by rw [hwd 120 (by decide), m120, hx _ _ _ _ hH.rcx l11, ← hn1]; rfl,
      by rw [hm1.regs .rbx _ bx1]; show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
         rw [hH.r14]; simp only [BinOp.apply, low_W64, ext_W64]; rfl,
      by rw [hm1.regs .r14 _ r141]; show BinOp.apply .shl .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 4) = _
         rw [hH.r14]; simp only [BinOp.apply, low_W64, ext_W64]; rfl,
      (hm1.regs .r12 _ r121).trans (eval_ptr rfl 96), (hm1.regs .r13 _ r131).trans (eval_ptr rfl 32),
      fix_of hH.fix hf (notW (by decide) rfl hpre.kNw) (hm1.kept hwf) hm1.df,
      prog_of hpre hH.prog hle hf (inG (by decide) rfl hpre.kNw)⟩) fun _ h => .inr h
  · exfalso
    have h : flagC.eval E = false := hc.2.1
    rw [flag_set] at h
    exact absurd h (by decide)
  · exfalso
    have h : flagC.eval E = false := hc.2.1
    rw [flag_set] at h
    exact absurd h (by decide)

/-! ## The store after `try_map` -/

/-- **The store**: the dot product into `out[i]`; the next row's head, or the return. -/
theorem rturnW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hA : A89 k m i st) : Eventually (wstep (Wt m)) (fun st' => OHead k m (i + 1) st' ∨ Ret m st') st := by
  obtain ⟨hg, -⟩ := g_nat hpre
  have k0 := hpre.kNw
  have o0 := hpre.oNw
  have ko := hpre.ko
  unfold NoWrap at k0 o0
  unfold Apart at ko
  simp only [oN] at o0 ko
  have hk := hA.fix.kept
  have hge := hA.ge
  have hlt := hA.lt
  have he : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hoe := outAt_eq (m := m) hge
  have hmo : Mapped st.data.dmem (outAt m i) 16 := by
    rw [hoe]; exact (hpre.oMap.shift (by unfold oN; omega)).of_kept hk
  have hno : NoWrap (outAt m i) 16 := by rw [hoe]; exact hpre.oNw.shift (by unfold oN; omega) (by decide)
  have hgo : Apart (G m) 208 (outAt m i) 16 := by
    rw [hoe]; exact hpre.ko.part hpre.kNw hpre.oNw (by unfold oN; omega) (by decide) (by decide)
  let E := Env.ofMachine st.data [(G m, 208), (outAt m i, 16)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap.of_kept hk, hpre.kNw⟩, ⟨hmo, hno⟩, trivial⟩ (by simp [E, hgo])
  have hl0 : ∀ o, o + 8 ≤ 208 → (Sym.load 0 o 8).eval E = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl (hpre.kMap.of_kept hk) ho
  have hm : Match E SR st.data := by
    have h0 : Match E (init [208, 16] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show BinOp.apply .add .W64 ((Sym.load 0 64 8).eval E) (st.data.regs.get64 .r14) = _
    rw [Env.base_eq (b := outAt m i) (n := 16) rfl, hl0 64 (by decide), hA.fix.s64, hA.r14]
    simp only [BinOp.apply, low_W64, ext_W64]
    unfold outAt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Nat.shiftLeft_eq,
      Width.bits]
    omega
  have hok := wR_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hrg0, hmi0⟩, hww0⟩, hr0⟩, hrg1⟩, hmi1⟩, hww1⟩, hr1⟩ := hok
  simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg0 hrg1
  simp only [memIs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hmi0 hmi1
  obtain ⟨si0, sp0, r120, r130, r140⟩ := hrg0
  obtain ⟨sp1, bx1, r121, r131, r141, r151, rbp1⟩ := hrg1
  obtain ⟨o00, o08⟩ := hmi0
  obtain ⟨o10, o18⟩ := hmi1
  -- What the store leaves.
  have after : ∀ (S : SState) (st' : MachineState), Match E S st'.data → writesWithin S [(1, 0, 16)] = true →
      S.regions = [208, 16] → loadSym S.mem 1 0 8 = .load 0 32 8 → loadSym S.mem 1 8 8 = .load 0 40 8 →
      Fix m st'.data ∧ Prog m st'.data.dmem (i + 1) := by
    intro S st' hm' hww hr ho0 ho8
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (outAt m i) 16) := by
      have h := hm'.sameOutside_range hwf hww (r := 1) (sz := 16) (lo := 0) (hi := 16) rfl hno (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hwo : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (outAt m i + BitVec.ofNat 64 o) = (loadSym S.mem 1 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 1) (sz := 16) (by rw [hr]; rfl) rfl ho
    have hnw' : NoWrap (outR m) (16 * (i + 1 - sOf m)) := by unfold NoWrap; omega
    refine ⟨fix_of hA.fix hf (fun o ho j hj => hgo.symm.notIn hno hpre.kNw (by decide) (by omega) hj)
      (hm'.kept hwf) hm'.df, fun t h1 h2 => ?_, (hA.prog.frame.trans hf).mono fun p hp => ?_⟩
    · rcases Nat.lt_or_ge t i with h | h
      · have he1 := outAt_nat hpre h1 (by omega)
        have he2 := outAt_nat hpre hge hlt
        have hs : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (outAt m t + BitVec.ofNat 64 o) =
            word st.data.dmem (outAt m t + BitVec.ofNat 64 o) := fun o ho => hf.word fun j hj => by range_omega
        obtain ⟨d1, d2⟩ := hA.prog.done t h1 h
        have e0 := hs 0 (by decide)
        rw [BitVec.add_zero] at e0
        exact ⟨e0.trans d1, (hs 8 (by decide)).trans d2⟩
      · obtain rfl : t = i := by omega
        have e0 := hwo 0 (by decide)
        rw [BitVec.add_zero, ho0, hl0 32 (by decide), hA.w32] at e0
        rw [hwo 8 (by decide), ho8, hl0 40 (by decide), hA.w40]
        exact ⟨e0, rfl⟩
    · rcases hp with (hp | hp) | hp
      · exact .inl (hp.mono (by omega))
      · exact .inr hp
      · rw [hoe] at hp
        exact .inl (hp.widen (by omega) hnw' (by decide))
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.reg .rbx) (.load 0 88 8))).eval E = b →
      (b = true ↔ i + 1 ≠ eOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64] at hb
    rw [← hb, show (Sym.reg .rbx).eval E = _ from hA.rbx, show (Sym.load 0 88 8).eval E = _ from
      (hl0 88 (by decide)).trans hA.fix.s88, ← show BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 i + 1 from
      BitVec.ofNat_add _ _]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    unfold eOf
    constructor
    · intro h h'; exact h (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h'))
    · intro h h'
      apply h
      have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold eOf at he hlt; omega)] at this
      exact this
  refine walk_thenW hp wR hwf (by walk_ret)
    (allWithin_box (r := 1) (lo := 0) (hi := 16) wR wR_w rfl (by decide) (covOut hpre hge hlt)) hA.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hn := (hcond _ hc.1).mp rfl
    obtain ⟨hF, hP⟩ := after _ st' hm' hww0 hr0 o00 o08
    exact ⟨hpc', Nat.le_succ_of_le hge, by omega,
      (hm'.regs .r14 _ r140).trans (hA.rbx.trans (BitVec.ofNat_add _ _).symm),
      (hm'.regs .rsi _ si0).trans ((hl0 56 (by decide)).trans hA.fix.s56), (hm'.regs .r12 _ r120).trans hA.r12,
      (hm'.regs .r13 _ r130).trans hA.r13, (hm'.regs .rsp _ sp0).trans (eval_ptr rfl 32), hF, hP⟩
  · have hn : i + 1 = eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    obtain ⟨hF, hP⟩ := after _ st' hm' hww1 hr1 o10 o18
    have hpush : ∀ p ∈ pushL, word st.data.dmem (G m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1 := hA.fix.push
    have hp1 := hpush (.rbx, 152) (by simp [pushL])
    have hp2 := hpush (.r12, 160) (by simp [pushL])
    have hp3 := hpush (.r13, 168) (by simp [pushL])
    have hp4 := hpush (.r14, 176) (by simp [pushL])
    have hp5 := hpush (.r15, 184) (by simp [pushL])
    have hp6 := hpush (.rbp, 192) (by simp [pushL])
    refine ⟨?_, ?_, fun t h1 h2 => hP.done t h1 (by omega), by rw [hn] at hP; exact hP.frame, fun r hr => ?_,
      hF.kept, hF.df⟩
    · rw [hpc', show (Sym.load 0 200 8).eval E = E.load 0 200 8 from rfl, load_eq (r := 0) rfl (hpre.kMap.of_kept hk)
        (by decide), hA.fix.retS]
      rfl
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ sp1]
      refine (eval_ptr (env := E) (sz := 208) rfl 208).trans ?_
      rw [← g_add m, BitVec.add_assoc, ← BitVec.ofNat_add]
    · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
      · exact (hm'.regs .rbx _ bx1).trans ((hl0 152 (by decide)).trans hp1)
      · exact (hm'.regs .rbp _ rbp1).trans ((hl0 192 (by decide)).trans hp6)
      · exact (hm'.regs .r12 _ r121).trans ((hl0 160 (by decide)).trans hp2)
      · exact (hm'.regs .r13 _ r131).trans ((hl0 168 (by decide)).trans hp3)
      · exact (hm'.regs .r14 _ r141).trans ((hl0 176 (by decide)).trans hp4)
      · exact (hm'.regs .r15 _ r151).trans ((hl0 184 (by decide)).trans hp5)

/-! ## The contract -/

/-- **The contract**: placed anywhere, the task writes each row's dot product into its slot. -/
theorem specW {k : Nat} (hp : Placed code k) (htm : SpecW (Labels.label tmL) ReduceMap.Pre ReduceMap.Wt ReduceMap.Post)
  :
    SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  have he : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  refine Eventually.bindW (entryW hp hpre) fun st h => h.elim (fun hR => .done _ ⟨hR.1, hR.2.1, hR.2.2⟩) fun hO => ?_
  refine Sym.loop (tr := wstep (Wt m)) (Q := Ret m)
    (fun n st => (∃ i, n = (eOf m - i) * 73786976294838206464 ∧ OHead k m i st) ∨
      (∃ i j, n = (eOf m - i) * 73786976294838206464 - 1 - j ∧ IHead k m i j st) ∨
      (∃ i, n = (eOf m - i) * 73786976294838206464 - 36893488147419103232 ∧ A89 k m i st)) (fun _ st hs => ?_)
      (.inl ⟨sOf m, rfl, hO⟩)
  rcases hs with ⟨i, hn, hH⟩ | ⟨i, j, hn, hH⟩ | ⟨i, hn, hA⟩
  · have hlt := hH.lt
    exact Eventually.monoW (oturnW hp htm hpre st hH) fun st' h => h.elim
      (fun h => .inr ⟨(eOf m - i) * 73786976294838206464 - 1 - 0, by omega, .inr (.inl ⟨i, 0, rfl, h⟩)⟩)
      fun h => .inr ⟨(eOf m - i) * 73786976294838206464 - 36893488147419103232, by omega, .inr (.inr ⟨i, rfl, h⟩)⟩
  · have hlt := hH.lt
    have hj : j < 18446744073709551616 :=
      Nat.lt_of_lt_of_le hH.jn (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_lt (wOf m).isLt))
    exact Eventually.monoW (iturnW hp htm hpre st hH) fun st' h => h.elim
      (fun h => .inr ⟨(eOf m - i) * 73786976294838206464 - 1 - (j + 1), by omega, .inr (.inl ⟨i, j + 1, rfl, h⟩)⟩)
      fun h => .inr ⟨(eOf m - i) * 73786976294838206464 - 36893488147419103232, by omega, .inr (.inr ⟨i, rfl, h⟩)⟩
  · have hlt := hA.lt
    exact Eventually.monoW (rturnW hp hpre st hA) fun st' h => h.elim
      (fun h => .inr ⟨(eOf m - (i + 1)) * 73786976294838206464, by omega, .inl ⟨i + 1, rfl, h⟩⟩) fun h => .inl h

end

end

end X86.Pilot.DotRowsTask
