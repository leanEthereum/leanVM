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

open X86.Sym X86.Model X86.Code.F.New_call_95ffed1d X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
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
variable [XHostV]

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

omit [XHostV] in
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

end

end

end X86.Pilot.LiftSteps1b
