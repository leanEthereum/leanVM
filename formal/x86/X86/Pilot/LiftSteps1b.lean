module

public import X86.Pilot.LiftSteps1

/-!
# `stack_open::basis::Terms::lift`'s pool task (`New_call_31`): a pattern's `g`

The pattern's head to its claim loop or, with no claims, the `g` test (`pStep`: `wQ`); a claim (`cStep`: `wC`, its
index's, `a`'s and `gamma`'s bounds traps refuted by `Pre.cIx`, `Pre.cA`, `Pre.gam`; a range missing `h` to the next
claim, else `field::mul` through `CallFrame.step`); back from `field::mul` its product added (`fStep`: `wF`); the `g`
test to the vector loop, the next pattern or the rings (`gtStep`: `wG`).
-/

namespace X86.Pilot.LiftSteps1b

open X86.Sym X86.Model X86.Code.F.New_call_31 X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1

@[expose] public section

theorem ofInt0 (b : BitVec 64) : b + BitVec.ofInt 64 0 = b := BitVec.add_zero _

theorem shl4N (c : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * c) := by
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [Width.bits]
  omega

theorem xorW (a b : BitVec 64) : BinOp.apply .xor .W64 a b = a ^^^ b := by simp only [BinOp.apply, low_W64, ext_W64]

theorem ofNat_succ (r : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (r + 1) :=
  addN r 1

theorem pat_iff {a x y : Nat} (ha : a < 2 ^ 64) (hy : a + y ≤ 2 ^ 64) (hxy : x ≤ y) (hx : 0 < x) :
    (a + x % 2 ^ 64) % 2 ^ 64 = (a + y % 2 ^ 64) % 2 ^ 64 ↔ x = y := by
  omega

theorem lo0 : (0 : V).extractLsb' 0 64 = BitVec.ofNat 64 0 := rfl
theorem hi0 : (0 : V).extractLsb' 64 64 = BitVec.ofNat 64 0 := rfl

section
variable [Host]

/-! ## The pattern's words -/

theorem patA_nat {m : MachineData} (hpre : Pre m) {p : Nat} (hp : p < patsN m) :
    (patA m p).toNat = (patsP m).toNat + 1048 * p := by
  have h0 := (fxP hpre).2
  unfold NoWrap at h0
  unfold patA
  rw [toNat_add_ofNat _ _ (by
    have : 1048 * p + 1048 ≤ 1048 * patsN m := by omega
    omega)]

theorem patA_ok {m : MachineData} (hpre : Pre m) {p : Nat} (hp : p < patsN m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (patA m p) 1048 ∧ NoWrap (patA m p) 1048 := by
  have e := patA_nat hpre hp
  have : 1048 * p + 1048 ≤ 1048 * patsN m := by omega
  exact part_ok (fxP hpre).1 (fxP hpre).2 hk (by omega) (by omega)

/-- Pattern `p` apart from an object apart from the patterns. -/
theorem patA_apart {m : MachineData} (hpre : Pre m) {p : Nat} (hp : p < patsN m) {a : BitVec 64} {n : Nat}
    (hn : 0 < n) (h : Apart a n (patsP m) (1048 * patsN m)) (ha : NoWrap a n) : Apart a n (patA m p) 1048 := by
  have := Apart.part h ha (fxP hpre).2 (o := 1048 * p) (m := 1048) (by omega) hn (by decide)
  exact this

/-- A word of pattern `p` read through a walk's environment. -/
theorem ldPat [Labels] {m : MachineData} (hpre : Pre m) {h : Nat} (hh : h ≤ eOf m) {d : MachineData}
    (hf : SameOutside m.dmem d.dmem (Fr m h)) (hk : Kept m.dmem d.dmem) {R : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {r p : Nat} (hp : p < patsN m) (hr : R[r]? = some (patA m p, 1048))
    {o : Nat} (ho : o + 8 ≤ 1048) : (Sym.load r o 8).eval (Env.ofMachine d R vars ret) = ptW m p o := by
  have hs := sep hpre
  rw [show (Sym.load r o 8).eval (Env.ofMachine d R vars ret) = word d.dmem (patA m p + BitVec.ofNat 64 o) from
    load_eq hr (patA_ok hpre hp hk).1 ho]
  unfold patA ptW
  rw [offA]
  exact keepIn hpre hh hf (fxP hpre).2 hs.kP.symm hs.oP.symm (by
    have : 1048 * p + 1048 ≤ 1048 * patsN m := by omega
    omega)

omit [Host] in
/-- The next pattern's address. -/
theorem pat_add (m : MachineData) (p : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 1048) (patA m p) = patA m (p + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  unfold patA
  rw [show 1048 * (p + 1) = 1048 * p + 1048 by omega, ← offA, BitVec.add_comm (BitVec.ofNat 64 1048)]

/-- The test for the patterns' end. -/
theorem pat_end {m : MachineData} (hpre : Pre m) {p : Nat} (hp : p < patsN m) :
    CmpOp.apply .eq .W64 (patA m (p + 1)) (patsP m + BitVec.ofNat 64 (1048 * patsN m)) = decide (p + 1 = patsN m) := by
  have h0 := (fxP hpre).2
  unfold NoWrap at h0
  have := (patsP m).isLt
  have h1 : 1048 * (p + 1) ≤ 1048 * patsN m := by omega
  simp only [CmpOp.apply, low_W64]
  unfold patA
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_add,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, pat_iff this h0 h1 (by omega)]
  constructor
  · intro he
    omega
  · intro he
    rw [he]

/-! ## The pattern's head -/

/-- The environment at a pattern's head: the frame, `Terms`, the pattern. -/
theorem envQ {m : MachineData} (hpre : Pre m) {p : Nat} (hp : p < patsN m) {st : MachineState} (hB : Base m st)
    (hbx : st.data.regs.get64 .rbx = patA m p) (ret : BitVec 64) :
    (Env.ofMachine st.data [(G m, 2816), (termsP m, 72), (patA m p, 1048)] (fun _ => 0) ret).WF ∧
      Match (Env.ofMachine st.data [(G m, 2816), (termsP m, 72), (patA m p, 1048)] (fun _ => 0) ret) SQ st.data := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hs := sep hpre
  have hk := hB.cf.kept
  have hR := fxR hpre
  have hPa := patA_ok hpre hp hk
  have a1 := g_apart hpre hs.kR.symm
  have a2 := g_apart hpre (patA_apart hpre hp (by decide) hs.kP (fxK hpre).2).symm
  have a3 := patA_apart hpre hp (by decide) hs.rP hR.2
  refine ⟨Env.wf_of ⟨mapG0 hpre hk, ⟨hR.1.of_kept hk, hR.2⟩, hPa, trivial⟩ (by simp [a1, a2, a3]), ?_⟩
  have h0 : Match (Env.ofMachine st.data [(G m, 2816), (termsP m, 72), (patA m p, 1048)] (fun _ => 0) ret)
      (init [2816, 72, 1048] [(.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
  refine ((h0.withAlias ?_).withAlias ?_).withAlign (r := 0) (k := 5)
    (by rw [Env.base_eq (b := G m) (n := 2816) rfl]; omega)
  · rw [show (Sym.load 0 48 8).eval (Env.ofMachine st.data [(G m, 2816), (termsP m, 72), (patA m p, 1048)]
      (fun _ => 0) ret) = fwd m st.data.dmem 48 from ldG rfl (mapG0 hpre hk).1 (by decide), hB.cst.c48,
      Env.base_eq (b := termsP m) (n := 72) rfl, ofInt0]
  · rw [Env.base_eq (b := patA m p) (n := 1048) rfl, ofInt0]
    exact hbx

/-- **A pattern's head**: no claims (`g = 0`, to the test), or the claim loop's start. -/
theorem pStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h p : Nat} (st : MachineState)
    (hP : AtP k m h p st) : Eventually (step1 Host.exe) (fun st' => AtC k m h p 0 st' ∨ AtG k m h p st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hP.base
  have hb := hP.blk
  have hk := hB.cf.kept
  have hlt := hP.lt
  obtain ⟨hwf, hm⟩ := envQ hpre hlt hB hP.rbx 0
  let E := Env.ofMachine st.data [(G m, 2816), (termsP m, 72), (patA m p, 1048)] (fun _ => 0) 0
  have hpat : ∀ o, o + 8 ≤ 1048 → (Sym.load 2 o 8).eval E = ptW m p o :=
    fun o ho => ldPat hpre (Nat.le_of_lt hb.lt) hb.frame hk hlt rfl ho
  have hterm : ∀ o, o + 8 ≤ 72 → (Sym.load 1 o 8).eval E = tw m o :=
    fun o ho => loadIn hpre (Nat.le_of_lt hb.lt) hb.frame hk (r := 1) rfl (fxR hpre).1 (fxR hpre).2 (sep hpre).kR.symm
      (sep hpre).oR.symm ho
  have h16 : E.load 2 16 8 = BitVec.ofNat 64 (pcN m p) := (hpat 16 (by decide)).trans (toN _)
  have hcn : pcN m p < 2 ^ 64 := (ptW m p 16).isLt
  have hcond : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.load 2 16 8) (.load 2 16 8)) (.lit 0)).eval E = b →
      (b = true ↔ pcN m p = 0) := by
    intro b hb'
    simp only [SBool.eval, Sym.eval, h16, eqz hcn] at hb'
    rw [← hb', decide_eq_true_iff]
  ok_split wQ_0 with s0sp s0si s08 s010 s0kp s0mem s0rg
  ok_split wQ_1 with s1sp s1si s1di s18 s110 s112 s114 s115 s1kp s164 s1192 s1ww s1rg
  have h40 : (Sym.load 0 40 8).eval E = BitVec.ofNat 64 h :=
    (ldG rfl (mapG0 hpre hk).1 (by decide)).trans hP.pw.w40
  refine walk_then hp wQ hwf (by walk_ret) hP.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- No claims.
    have h0 := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s0mem
    have hg : gP m p h = 0 := by unfold gP; rw [h0]; rfl
    refine ⟨hpc', hlt, (kp_reg hm' s0kp .rbx (by simp)).trans hP.rbx, ?_, ?_,
      ⟨(fwd_dmem hd 40).trans hP.pw.w40, (fwd_dmem hd 56).trans hP.pw.w56⟩, outw_dmem hd hP.out, blk_dmem hb hd,
      base_dmem hB hd ((hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 32)) (kp_reg hm' s0kp .rbp (by simp)) hm'.df⟩
    · rw [hm'.regs .r8 _ s08]; unfold gHi; rw [hg]; rfl
    · rw [hm'.regs .r10 _ s010]; unfold gLo; rw [hg]; rfl
  · -- The claim loop.
    have h0 : pcN m p ≠ 0 := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff] at this
      exact this
    have hf := walk_lw hm' hwf s1ww rfl (by decide)
    have hw : ∀ o, o + 8 ≤ 2816 → fwd m st'.data.dmem o = (loadSym wQ.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 2816) (by rw [s1rg]; rfl) rfl ho
    have c64 : fwd m st'.data.dmem 64 = patA m p := (hw 64 (by decide)).trans (by rw [s164]; exact hP.rbx)
    have c192 : fwd m st'.data.dmem 192 = pcP m p :=
      (hw 192 (by decide)).trans (by rw [s1192]; exact hpat 8 (by decide))
    refine ⟨hpc', hlt, by omega, (kp_reg hm' s1kp .rbx (by simp)).trans hP.rbx, (hm'.regs .rdi _ s1di).trans
      (hpat 8 (by decide)), (hm'.regs .rsi _ s1si).trans h40, hm'.regs .r14 _ s114, ?_, ?_,
      ⟨c64, c192, (hm'.regs .r12 _ s112).trans (hpat 16 (by decide)),
        (hm'.regs .r15 _ s115).trans (hterm 16 (by decide))⟩,
      ⟨(walk_avoid hm' hwf s1ww rfl (lo := 40) (hi := 64) (by decide) (Nat.le_refl _) (by decide) (by decide)).trans
        hP.pw.w40, (walk_avoid hm' hwf s1ww rfl (lo := 40) (hi := 64) (by decide) (by decide) (by decide)
        (by decide)).trans hP.pw.w56⟩,
      walk_out hm' hwf s1ww rfl (by decide) hP.out, blk_keep hpre hb hf fun p h => lw_T hpre h,
      base_keep hpre hB hf (fun p h => h) ((hm'.regs .rsp _ s1sp).trans (eval_ptr rfl 32))
        (kp_reg hm' s1kp .rbp (by simp)) hm'.df (hm'.kept hwf)⟩
    · rw [hm'.regs .r8 _ s18, gAcc_zero]; rfl
    · rw [hm'.regs .r10 _ s110, gAcc_zero]; rfl


/-! ## Back from `field::mul` -/

/-- The claim loop's test: another claim. -/
theorem cond_next {m : MachineData} {E : Env} {p r : Nat} (h12 : E.regs .r12 = ptW m p 16)
    (h14 : E.regs .r14 = BitVec.ofNat 64 r) (hr : r < pcN m p) (b : Bool)
    (hb : (SBool.not (SBool.cmp .eq .W64 (.reg .r12) (.bin .add .W64 (.reg .r14) (.lit 1)))).eval E = b) :
    b = true ↔ r + 1 < pcN m p := by
  have hpc : pcN m p < 2 ^ 64 := (ptW m p 16).isLt
  simp only [SBool.eval, Sym.eval] at hb
  rw [h12, toN (ptW m p 16), h14, ofNat_succ, eqN (a := (ptW m p 16).toNat) hpc (by omega)] at hb
  rw [← hb]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  unfold pcN at hr ⊢
  omega

/-- `g` over the first `r + 1` claims, the `r`-th's range holding `h`. -/
theorem gAcc_hold {m : MachineData} {p h r : Nat} (hold : rLo m (cIdx m p r) ≤ h ∧ h < rHi m (cIdx m p r)) (s : Nat) :
    (gAcc m p h (r + 1)).extractLsb' s 64 = (gAcc m p h r).extractLsb' s 64 ^^^
      (mulF128 (tbl m) (aV m (cIdx m p r)) (gamV m (cIdx m p r) h)).extractLsb' s 64 := by
  rw [gAcc_succ, gStep_in _ hold, xor_lo]

/-- **Back from a claim's `field::mul`**: the product added to `g`; the next claim, or the `g` test. -/
theorem fStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h p r : Nat} (st : MachineState)
    (hF : AtF k m h p r st) :
    Eventually (step1 Host.exe) (fun st' => AtC k m h p (r + 1) st' ∨ AtG k m h p st') st := by
  have hB := hF.base
  have hb := hF.blk
  have hk := hB.cf.kept
  let E := Env.ofMachine st.data [(G m, 2816)] (fun _ => 0) 0
  have hwf : E.WF := envG hpre hk _ _
  have hm : Match E SM st.data := matchSM hpre hB.rsp _ _
  have hmG := (mapG0 hpre hk).1
  ok_split wF_0 with s0sp s0bx s0si s0di s08 s010 s014 s0kp s0mem s0rg
  have hld : ∀ o, o + 8 ≤ 2816 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => ldG rfl hmG ho
  have v8 : ∀ st' : MachineState, Match E wF.S0 st'.data →
      st'.data.regs.get64 .r8 = (gAcc m p h (r + 1)).extractLsb' 64 64 := fun st' hm' => by
    rw [hm'.regs .r8 _ s08, gAcc_hold hF.hold]
    show BinOp.apply .xor .W64 (st.data.regs.get64 .r13) (st.data.regs.get64 .rdx) = _
    rw [xorW, hF.r13, hF.rdx]
  have v10 : ∀ st' : MachineState, Match E wF.S0 st'.data →
      st'.data.regs.get64 .r10 = (gAcc m p h (r + 1)).extractLsb' 0 64 := fun st' hm' => by
    rw [hm'.regs .r10 _ s010, gAcc_hold hF.hold]
    show BinOp.apply .xor .W64 (st.data.regs.get64 .rbx) (st.data.regs.get64 .rax) = _
    rw [xorW, hF.rbx, hF.rax]
  have vbx : ∀ st' : MachineState, Match E wF.S0 st'.data → st'.data.regs.get64 .rbx = patA m p :=
    fun st' hm' => (hm'.regs .rbx _ s0bx).trans ((hld 64 (by decide)).trans hF.cw.w64)
  have hcond := cond_next (E := E) hF.cw.r12 hF.r14 hF.rl
  refine walk_then hp wF hwf (by walk_ret) hF.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · -- The next claim.
    have hn := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s0mem
    refine ⟨hpc', hF.lt, hn, vbx st' hm', (hm'.regs .rdi _ s0di).trans ((hld 192 (by decide)).trans hF.cw.w192),
      (hm'.regs .rsi _ s0si).trans ((hld 40 (by decide)).trans hF.pw.w40), ?_, v8 st' hm', v10 st' hm',
      ⟨(fwd_dmem hd 64).trans hF.cw.w64, (fwd_dmem hd 192).trans hF.cw.w192,
        (kp_reg hm' s0kp .r12 (by simp)).trans hF.cw.r12, (kp_reg hm' s0kp .r15 (by simp)).trans hF.cw.r15⟩,
      ⟨(fwd_dmem hd 40).trans hF.pw.w40, (fwd_dmem hd 56).trans hF.pw.w56⟩, outw_dmem hd hF.out, blk_dmem hb hd,
      base_dmem hB hd ((hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 32)) (kp_reg hm' s0kp .rbp (by simp)) hm'.df⟩
    rw [hm'.regs .r14 _ s014]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
    rw [hF.r14, ofNat_succ]
  · -- The `g` test.
    have hn : r + 1 = pcN m p := by
      have h1 := hcond _ hc.1
      have := hF.rl
      simp only [Bool.false_eq_true, false_iff, Nat.not_lt] at h1
      omega
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s0mem
    have hg : gP m p h = gAcc m p h (r + 1) := by unfold gP; rw [hn]
    refine ⟨hpc', hF.lt, vbx st' hm', by unfold gHi; rw [hg]; exact v8 st' hm',
      by unfold gLo; rw [hg]; exact v10 st' hm',
      ⟨(fwd_dmem hd 40).trans hF.pw.w40, (fwd_dmem hd 56).trans hF.pw.w56⟩, outw_dmem hd hF.out, blk_dmem hb hd,
      base_dmem hB hd ((hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 32)) (kp_reg hm' s0kp .rbp (by simp)) hm'.df⟩

/-! ## The `g` test -/

/-- The environment of a walk over the frame and pattern `p` (at RBX). -/
theorem wfP {m : MachineData} (hpre : Pre m) {p : Nat} (hp : p < patsN m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (ret : BitVec 64) : (Env.ofMachine d [(G m, 2816), (patA m p, 1048)] (fun _ => 0) ret).WF := by
  have hs := sep hpre
  have a2 := g_apart hpre (patA_apart hpre hp (by decide) hs.kP (fxK hpre).2).symm
  exact Env.wf_of ⟨mapG0 hpre hk, patA_ok hpre hp hk, trivial⟩ (by simp [a2])

/-- `g`'s test: zero iff `g` is. -/
theorem cond_g {m : MachineData} {E : Env} {p h : Nat} (h10 : E.regs .r10 = gLo m p h) (h8 : E.regs .r8 = gHi m p h)
    (b : Bool) (hb : (SBool.cmp .eq .W64 (.bin .or .W64 (.reg .r10) (.reg .r8)) (.lit 0)).eval E = b) :
    b = true ↔ gP m p h = 0 := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, h10, h8] at hb
  rw [← hb, beq_iff_eq, v_zero_iff]
  exact Iff.rfl

/-- The patterns' test: another pattern. -/
theorem cond_pat {m : MachineData} (hpre : Pre m) {E : Env} {p : Nat} (hp : p < patsN m)
    (hbx : E.regs .rbx = patA m p) (h56 : E.load 0 56 8 = patsP m + BitVec.ofNat 64 (1048 * patsN m)) (b : Bool)
    (hb : (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 1048) (.reg .rbx)) (.load 0 56 8))).eval E = b) :
    b = true ↔ p + 1 < patsN m := by
  simp only [SBool.eval, Sym.eval] at hb
  rw [hbx, h56, pat_add, pat_end hpre hp] at hb
  rw [← hb]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- **The `g` test**: `g = 0`, the next pattern or the rings; else the splat of `g` and the vector loop. -/
theorem gtStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h p : Nat} (st : MachineState)
    (hG : AtG k m h p st) :
    Eventually (step1 Host.exe) (fun st' => AtV k m h p 0 st' ∨ AtP k m h (p + 1) st' ∨ AtR0 k m h st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hG.base
  have hb := hG.blk
  have hk := hB.cf.kept
  have hlt := hG.lt
  let E := Env.ofMachine st.data [(G m, 2816), (patA m p, 1048)] (fun _ => 0) 0
  have hwf : E.WF := wfP hpre hlt hk 0
  have hmG := (mapG0 hpre hk).1
  have hm : Match E SG st.data := by
    have h0 : Match E (init [2816, 1048] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2816) rfl]; omega)
    rw [Env.base_eq (b := patA m p) (n := 1048) rfl, ofInt0]
    exact hG.rbx
  have h56 : E.load 0 56 8 = patsP m + BitVec.ofNat 64 (1048 * patsN m) := (ldG rfl hmG (by decide)).trans hG.pw.w56
  have hcg := cond_g (E := E) hG.r10 hG.r8
  have hcp := cond_pat hpre (E := E) hlt hG.rbx h56
  ok_split wG_0 with s0sp s0bx s012 s013 s015 s0kp s0mem s0rg
  ok_split wG_1 with s1sp s114 s112 s113 s115 s1kp s1224 s1232 s1240 s1248 s1ww s1rg
  refine walk_then hp wG hwf (by walk_ret) hG.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- `g = 0`, the next pattern.
    have hg := (hcg _ hc.2.1).mp rfl
    have hn := (hcp _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s0mem
    refine ⟨hpc', hn, ?_, ⟨(fwd_dmem hd 40).trans hG.pw.w40, (fwd_dmem hd 56).trans hG.pw.w56⟩,
      fun x hx w hw => ?_, blk_dmem hb hd,
      base_dmem hB hd ((hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 32)) (kp_reg hm' s0kp .rbp (by simp)) hm'.df⟩
    · rw [hm'.regs .rbx _ s0bx]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 1048) (st.data.regs.get64 .rbx) = _
      rw [hG.rbx, pat_add]
    · rw [patAcc_g0 hg, fwd_dmem hd]
      exact hG.out x hx w hw
  · -- `g = 0`, the rings.
    have hg := (hcg _ hc.2.1).mp rfl
    have hn : p + 1 = patsN m := by
      have := (hcp _ hc.1)
      simp only [Bool.false_eq_true, false_iff, Nat.not_lt] at this
      omega
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s0mem
    refine ⟨hpc', (fwd_dmem hd 40).trans hG.pw.w40, fun x hx w hw => ?_, blk_dmem hb hd,
      base_dmem hB hd ((hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 32)) (kp_reg hm' s0kp .rbp (by simp)) hm'.df⟩
    rw [ringAcc_zero, ← hn, patAcc_g0 hg, fwd_dmem hd]
    exact hG.out x hx w hw
  · -- The vector loop.
    have hg : gP m p h ≠ 0 := by
      have := hcg _ hc.1
      simp only [Bool.false_eq_true, false_iff] at this
      exact this
    have hf := walk_lw hm' hwf s1ww rfl (by decide)
    have hw : ∀ o, o + 8 ≤ 2816 → fwd m st'.data.dmem o = (loadSym wG.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 2816) (by rw [s1rg]; rfl) rfl ho
    have hsp : ∀ j < 4, loadSym wG.S1.mem 0 (224 + 8 * j) 8 = spW j := by
      intro j hj
      obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      · exact s1224
      · exact s1232
      · exact s1240
      · exact s1248
    refine ⟨hpc', hlt, by decide, hg, ⟨(kp_reg hm' s1kp .rbx (by simp)).trans hG.rbx, hm'.regs .r14 _ s114,
      (hm'.regs .r12 _ s112).trans (eval_ptr rfl 608), (hm'.regs .r13 _ s113).trans (eval_ptr rfl 1760),
      (hm'.regs .r15 _ s115).trans (eval_ptr rfl 480), fun j hj => ?_⟩,
      ⟨(walk_avoid hm' hwf s1ww rfl (lo := 40) (hi := 64) (by decide) (Nat.le_refl _) (by decide)
        (by decide)).trans hG.pw.w40, (walk_avoid hm' hwf s1ww rfl (lo := 40) (hi := 64) (by decide) (by decide)
        (by decide) (by decide)).trans hG.pw.w56⟩,
      fun x hx w hw' => ?_, blk_keep hpre hb hf fun p h => lw_T hpre h,
      base_keep hpre hB hf (fun p h => h) ((hm'.regs .rsp _ s1sp).trans (eval_ptr rfl 32))
        (kp_reg hm' s1kp .rbp (by simp)) hm'.df (hm'.kept hwf)⟩
    · rw [hw _ (by omega), hsp j hj, spW_eval E hj]
      by_cases hj2 : j % 2 = 0
      · simp only [hj2, ↓reduceIte]
        exact hG.r10
      · simp only [hj2, ↓reduceIte]
        exact hG.r8
    · rw [walk_out hm' hwf s1ww rfl (by decide) hG.out x hx w hw']
      unfold outV8
      simp only [show ¬x < 8 * 0 by omega, ↓reduceIte]

end

end

end X86.Pilot.LiftSteps1b
