module

public import ProverX64V3Clmul.Ntt.Transform.Tp439
public import ProverX64V3Clmul.Ntt.Transform.Tp1160

/-!
# A gathered pass's setup: from its head (`c461`) to its dispatch's head (`c602`)

`Call.s461`: the pass from layer `L` (ghost `80`) of `g = min(deep_start - L, max_g)` layers. The setup divides the
window's length by its `num_ntts` (485, `divq`, ghosts `90`, `91`; or 490, `divl`, ghosts `92`, `93`, when both fit
in 32 bits), then writes `GatheredPass::new`'s fields and the job's environment in the frame (`w486`, `w491`), into
`c602` with `Call.GaAt`: the pass one of the plan's (`Plan.mem_gatheredFrom_next`), its words those of
`gpassWords` (`Call.gaAt_T`). Each leaf into `c602` is laid out as `σT` (`w486T_0` to `w491T_5`), with the source's kind
(`GK`) its tag's (ghost `82`) and the stream test run or not. No panic on the way runs (decision 14(c)):

| site | panic | why it does not run |
| --- | --- | --- |
| 1896 | the division by the window's `num_ntts`, which is zero | the window's `num_ntts` is `TransformPre`'s, positive (`Pre.num_pos`) |
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform
open ProverAsm.Model.Ntt (Plan Gathered)
open ProverAsm.Commit.X64.Keep (sub_nat add_nat eq_nat ult_nat)

set_option Elab.async false

@[expose] public section

/-! ## The plan's passes -/

/-- **The pass from a layer the loop reaches**: from `layer` itself, or from the end of a pass from `layer` on,
below `deep_start`, is one of the passes from `layer`, of `min(deep_start - L, max_g)` layers. -/
theorem Plan.mem_gatheredFrom_next (p : Plan) (hg : 1 ≤ p.maxG) :
    ∀ fuel layer L, p.deepStart - layer ≤ fuel → L < p.deepStart →
      (L = layer ∨ ∃ x ∈ p.gatheredFrom fuel layer, x.1 + x.2 = L) →
      (L, min (p.deepStart - L) p.maxG) ∈ p.gatheredFrom fuel layer
  | 0, layer, L, hf, hL, h => by
    rcases h with rfl | ⟨x, hx, -⟩
    · omega
    · simp [Plan.gatheredFrom] at hx
  | fuel + 1, layer, L, hf, hL, h => by
    rcases h with rfl | ⟨x, hx, hxL⟩
    · simp only [Plan.gatheredFrom, hL, ↓reduceIte]
      exact List.mem_cons_self
    · simp only [Plan.gatheredFrom] at hx ⊢
      split at hx
      · next hlt =>
        rw [ite_eq_left hlt]
        rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_of_mem _ (Plan.mem_gatheredFrom_next p hg fuel _ L (by simp only at hxL; omega) hL
            (.inl hxL.symm))
        · exact List.mem_cons_of_mem _ (Plan.mem_gatheredFrom_next p hg fuel _ L (by omega) hL (.inr ⟨x, hx, hxL⟩))
      · simp at hx

section
variable [Kraken.Labels] {c : Call}

/-- **A layer the loop reaches, below `deep_start`, starts one of the plan's passes**. -/
theorem Call.GLay.mem {L : Nat} (h : c.GLay L) (hL : L < c.plan.deepStart) :
    (L, min (c.plan.deepStart - L) c.plan.maxG) ∈ c.plan.gathered := by
  obtain ⟨-, -, h⟩ := h
  exact Plan.mem_gatheredFrom_next c.plan (Plan.one_le_fit _ _) _ _ L (Nat.le_refl _) hL h

end

/-! ## 64-bit values -/

/-- `a >> m` of a value. -/
theorem shr_nat {a m : Nat} (hm : m < 64) (ha : a < 2 ^ 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 m) = BitVec.ofNat 64 (a / 2 ^ m) := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_table m hm]
  apply BitVec.eq_of_toNat_eq
  rw [show ∀ (x : BitVec 64) (n : Nat), (x.ushiftRight n).toNat = x.toNat >>> n from fun _ _ => rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

/-- A word masked by `!63` is a multiple of `64`. -/
theorem and_m64 (x : BitVec 64) :
    (BinOp.apply .and .W64 x (BitVec.ofNat 64 18446744073709551552)).toNat % 64 = 0 := by
  have key : ∀ a : Nat, (a &&& 18446744073709551552) % 2 ^ 6 = 0 := fun a ↦ by
    rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.and_assoc,
      show (18446744073709551552 : Nat) &&& (2 ^ 6 - 1) = 0 from by decide, Nat.and_zero]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (18446744073709551552 : Nat) % 2 ^ 64 = 18446744073709551552 from Nat.mod_eq_of_lt (by decide)]
  exact key _

/-! ## The source's kind -/

/-- The kind of a source. -/
def GK.of : GSrc → GK
  | .replicas => .rep
  | .lanes .. => .lanes
  | .inPlace => .inPl

theorem gsrc_tag_lt (src : GSrc) : src.tag < 4 := by
  cases src <;> simp [GSrc.tag]

theorem gsrc_staged_eq (src : GSrc) : src.staged = decide (src.tag = 3) := by
  cases src <;> rfl

section
variable [Kraken.Labels] {E : Env} {src : GSrc}

theorem t3_eval (h : E.vars 82 = BitVec.ofNat 64 src.tag) : gaT3.eval E = src.staged := by
  show CmpOp.apply .eq .W64 (E.vars 82) (BitVec.ofNat 64 3) = _
  rw [h, eq_nat (by have := gsrc_tag_lt src; omega) (by decide), gsrc_staged_eq]

/-- The leaf's test of the tag: `tag - 1 < 2`. -/
abbrev tagLowB : SBool := .not (.cmp .ult .W64 (.bin .add .W64 (.var 82) (.lit 18446744073709551615)) (.lit 2))

theorem tagLow_eval (h : E.vars 82 = BitVec.ofNat 64 src.tag) :
    tagLowB.eval E = decide (src.tag = 0 ∨ src.tag = 3) := by
  show (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (E.vars 82) (BitVec.ofNat 64 18446744073709551615))
    (BitVec.ofNat 64 2)) = _
  rw [h]
  cases src with
  | replicas =>
    rw [show GSrc.replicas.tag = 0 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl,
      show BinOp.apply .add .W64 0#64 (BitVec.ofNat 64 18446744073709551615) = BitVec.ofNat 64 18446744073709551615 by
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.zero_add],
      ult_nat (by decide) (by decide)]
    decide
  | inPlace =>
    rw [show GSrc.inPlace.tag = 1 from rfl, add_m1 (by decide), ult_nat (by decide) (by decide)]
    decide
  | lanes =>
    rw [show (GSrc.lanes _ _ _).tag = 3 from rfl, add_m1 (by decide), ult_nat (by decide) (by decide)]
    decide

/-- The leaf's tests: the tag neither `3` nor `1`, `2`: the window's own blocks. -/
theorem kind_rep (h : E.vars 82 = BitVec.ofNat 64 src.tag) (h1 : SBool.eval E (.not gaT3) = true)
    (h2 : tagLowB.eval E = true) : GK.of src = .rep := by
  simp only [SBool.eval, t3_eval h, Bool.not_eq_true'] at h1
  rw [tagLow_eval h] at h2
  cases src
  · rfl
  · simp [GSrc.tag] at h2
  · simp [GSrc.staged] at h1

/-- The tag `3`: the lanes. -/
theorem kind_lanes (h : E.vars 82 = BitVec.ofNat 64 src.tag) (h1 : SBool.eval E (.not gaT3) = false) :
    GK.of src = .lanes := by
  simp only [SBool.eval, t3_eval h, Bool.not_eq_false'] at h1
  cases src
  · simp [GSrc.staged] at h1
  · simp [GSrc.staged] at h1
  · rfl

/-- The tag `1` or `2`: the window's first block. -/
theorem kind_inPl (h : E.vars 82 = BitVec.ofNat 64 src.tag) (h2 : tagLowB.eval E = false) :
    GK.of src = .inPl := by
  rw [tagLow_eval h] at h2
  cases src
  · simp [GSrc.tag] at h2
  · rfl
  · simp [GSrc.tag] at h2

/-- The stream test's byte: `1` when the window's words are 64-byte aligned. -/
theorem gaSt_eval : gaSt.eval E = if gaStB.eval E then 1#64 else 0#64 := by
  show (BitVec.ofNat 64 0).replaceLow (low .W8 (if gaStB.eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) = _
  cases gaStB.eval E <;> decide

theorem gaStTest_eval : SBool.eval E (.not (.cmp .eq .W8 (.bin .and .W8 gaSt gaSt) (.lit 0))) = gaStB.eval E := by
  show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (gaSt.eval E) (gaSt.eval E)) (BitVec.ofNat 64 0)) = _
  rw [gaSt_eval]
  cases gaStB.eval E <;> decide

theorem gaByte_eval (st : Bool) : ((gaByte st).eval E).toNat % 256 = if st && gaStB.eval E then 1 else 0 := by
  cases st
  · rfl
  · show (UnOp.apply .trunc .W8 (gaSt.eval E)).toNat % 256 = _
    rw [gaSt_eval]
    cases gaStB.eval E <;> decide

/-- The stream test passed: the window's words 64-byte aligned. -/
theorem gaStB_align (h : gaStB.eval E = true) : 64 ∣ (E.load 1 0 8).toNat := by
  have h' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 (E.load 1 0 8) (BitVec.ofNat 64 56))
      (BitVec.ofNat 64 18446744073709551552)) (E.load 1 0 8) = true := h
  rw [cmp_eq, decide_eq_true_eq] at h'
  rw [← h']
  exact Nat.dvd_of_mod_eq_zero (and_m64 _)

end

/-! ## The pass's words -/

section
variable [Host] {c : Call}

/-- **A pass's words at `c602`**, from a leaf laid out as `σT`, over an environment with the cut's facts: the
pass from `L`, one of the plan's; the window's header and the source's words loaded; the batch's byte (RBX) the
source's: `Call.GaAt`. -/
theorem Call.gaAt_T (hp : Pre c) {E : Env} {S : SState} {q L : Nat} {k : GK} {st : Bool}
    (hL : c.GLay L) (hLd : L < c.plan.deepStart)
    (v17 : E.base 0 = E.vars 17)
    (v21 : E.vars 21 = BitVec.ofNat 64 c.a.N) (v26 : E.vars 26 = BitVec.ofNat 64 c.plan.deepStart)
    (v27 : E.vars 27 = BitVec.ofNat 64 c.plan.maxG) (v80 : E.vars 80 = BitVec.ofNat 64 L)
    (v81 : E.vars 81 = c.sc.tbs 0 + addrOf inTaskDtpoffLabel) (v82 : E.vars 82 = BitVec.ofNat 64 (c.gsrc L).tag)
    (vq : E.vars q = BitVec.ofNat 64 c.a.windowRows)
    (b1 : E.base 1 = c.a.win) (b2 : E.base 2 = reg c.m0 .rsi)
    (l0 : E.load 1 0 8 = c.a.w) (l16 : E.load 1 16 8 = BitVec.ofNat 64 c.a.numNtts)
    (l24 : E.load 1 24 8 = BitVec.ofNat 64 c.a.firstRow)
    (lsrc : (c.gsrc L).staged = true → E.load 3 8 8 = c.a.msgPtr ∧
      E.load 3 16 8 = BitVec.ofNat 64 c.a.msg.length ∧ E.load 3 24 8 = BitVec.ofNat 64 c.a.nLanes)
    (hk : GK.of (c.gsrc L) = k)
    (h85 : ((regV S .rbx).eval E).toNat % 256 = if (c.gsrc L).staged then 1 else 0) :
    c.GaAt (gOf (σT S q k st) E) := by
  subst hk
  obtain ⟨-, -, -, -, -, -, -, hsN, hN63, -, -, -, -, -, hlen, -, hnlN, -⟩ := hp.args
  have hn0 := hp.num_pos
  have hdom := hp.num_dom
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, hfr, -⟩ := hp.pre
  have hds : c.plan.deepStart ≤ c.a.N := Plan.deepStart_le c.T c.a.N c.a.numNtts c.a.start hsN
  have hmg : c.plan.maxG < 19 := fit_lt (by decide)
  obtain ⟨gg, hgg⟩ : ∃ gg, gg = min (c.plan.deepStart - L) c.plan.maxG := ⟨_, rfl⟩
  have hLN : L < c.a.N := by omega
  have hggD : gg ≤ (c.a.N - L) := by omega
  have hD63 : (c.a.N - L) < 64 := by omega
  -- the sizes: the domain's rows below `2^63`, a row of `num_ntts` words of them below `2^62`
  have hP : 2 ^ c.a.N < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have h62 : (2 : Nat) ^ 62 < 2 ^ 64 := by decide
  have hpD : 2 ^ (c.a.N - L) ≤ 2 ^ c.a.N := Nat.pow_le_pow_right (by decide) (by omega)
  have hpg : 2 ^ gg ≤ 2 ^ c.a.N := Nat.pow_le_pow_right (by decide) (by omega)
  have hnP : c.a.numNtts ≤ c.a.numNtts * 2 ^ c.a.N := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hfrP : c.a.firstRow + c.a.windowRows ≤ 2 ^ c.a.N := hfr
  have tn : ∀ {n : Nat}, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun h ↦ by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have hn64 : c.a.numNtts < 2 ^ 64 := lt_of_le_of_lt (le_trans hnP hdom) h62
  have small : ∀ {n : Nat}, n < 64 → n < 2 ^ 64 := fun h ↦ lt_of_lt_of_le h (by decide)
  have hL64 : L < 2 ^ 64 := small (by omega)
  -- a `Lanes` pass: the first, of at least `8` lanes a row, `3` layers left past it
  have hstg : (c.gsrc L).staged = true → L = c.a.start ∧ 8 ≤ c.a.numNtts ∧ gg + 3 ≤ (c.a.N - L) := by
    intro h
    unfold Call.gsrc at h
    split_ifs at h with h1 h2
    · have e1 : c.plan.numNtts = c.a.numNtts := rfl
      have e2 : c.plan.start = c.a.start := rfl
      have e3 : c.plan.logD = c.a.N := rfl
      simp only [Plan.readsLanes, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
      obtain ⟨⟨-, h8⟩, h3⟩ := h2
      refine ⟨h1, ?_, ?_⟩
      · rw [e1] at h8
        omega
      · rw [e2, e3] at h3
        omega
    · cases h
    · cases h
  -- a group's words: `2^g` rows of the row width
  have hgrp : ∀ w, w = (if (c.gsrc L).staged then 64 else c.a.numNtts) → w * 2 ^ gg ≤ 2 ^ 62 := by
    rintro w rfl
    split
    · next h =>
      obtain ⟨-, h8, h3⟩ := hstg h
      have e : 64 * 2 ^ gg = 8 * 2 ^ (gg + 3) := by rw [Nat.pow_add]; ring
      rw [e]
      exact le_trans (Nat.mul_le_mul h8 (Nat.pow_le_pow_right (by decide) (by omega) : 2 ^ (gg + 3) ≤ 2 ^ c.a.N)) hdom
    · exact le_trans (Nat.mul_le_mul_left _ hpg) hdom
  -- the values
  have eD : BinOp.apply .sub .W64 (E.vars 21) (E.vars 80) = BitVec.ofNat 64 (c.a.N - L) := by
    rw [v21, v80, sub_nat hLN.le (lt_of_le_of_lt (Nat.lt_two_pow_self).le hP)]
  have eSh : gaSh.eval E = BitVec.ofNat 64 (c.a.N - L) := by
    show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BinOp.apply .sub .W64 (E.vars 21) (E.vars 80)))
      (BitVec.ofNat 64 63) = _
    rw [eD, show UnOp.apply .trunc .W32 (BitVec.ofNat 64 (c.a.N - L)) = BitVec.ofNat 64 (c.a.N - L) from
      ext_low_W32 (by rw [tn (lt_of_lt_of_le hD63 (by decide))]; exact lt_of_lt_of_le hD63 (by decide))]
    exact and63_table _ hD63
  have eG : gaG.eval E = BitVec.ofNat 64 gg := by
    show (if CmpOp.apply .ult .W64 (E.vars 27) (BinOp.apply .sub .W64 (E.vars 26) (E.vars 80)) = true then
      E.vars 27 else BinOp.apply .sub .W64 (E.vars 26) (E.vars 80)) = _
    rw [v27, v26, v80, sub_nat hLd.le (lt_of_le_of_lt (le_trans hds (Nat.lt_two_pow_self).le) hP),
      ult_nat (lt_of_lt_of_le hmg (by decide)) (lt_of_le_of_lt (le_trans (Nat.sub_le _ _)
        (le_trans hds (Nat.lt_two_pow_self).le)) hP)]
    split
    · next h =>
      simp only [decide_eq_true_eq] at h
      rw [hgg, Nat.min_eq_right h.le]
    · next h =>
      simp only [decide_eq_true_eq, Nat.not_lt] at h
      rw [hgg, Nat.min_eq_left h]
  have eLs : gaLs.eval E = BitVec.ofNat 64 ((c.a.N - L) - gg) := by
    show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (E.vars 21) (E.vars 80)) (gaG.eval E) = _
    rw [eD, eG, sub_nat hggD (lt_of_lt_of_le hD63 (by decide))]
  have hpow : ∀ m, m < 64 → 1 * 2 ^ m < 2 ^ 64 := fun m hm ↦ by
    rw [Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) hm
  have eStep : (Sym.bin .shl .W64 (.lit 1) gaLs).eval E = BitVec.ofNat 64 (2 ^ ((c.a.N - L) - gg)) := by
    show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (gaLs.eval E) = _
    rw [eLs, shl_nat (by omega) (hpow _ (by omega)), Nat.one_mul]
  have eB : (Sym.bin .shl .W64 (.lit 1) gaSh).eval E = BitVec.ofNat 64 (2 ^ (c.a.N - L)) := by
    show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (gaSh.eval E) = _
    rw [eSh, shl_nat hD63 (hpow _ hD63), Nat.one_mul]
  have hfr64 : c.a.firstRow < 2 ^ 64 := lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) hfrP) hP
  have hwr64 : c.a.windowRows < 2 ^ 64 := lt_of_le_of_lt (le_trans (Nat.le_add_left _ _) hfrP) hP
  have eFb : gaFb.eval E = BitVec.ofNat 64 (c.a.firstRow / 2 ^ (c.a.N - L)) := by
    show BinOp.apply .shr .W64 (E.load 1 24 8) (gaSh.eval E) = _
    rw [l24, eSh, shr_nat hD63 hfr64]
  have eNb : (gaNb q).eval E = BitVec.ofNat 64 (c.a.windowRows / 2 ^ (c.a.N - L)) := by
    show BinOp.apply .shr .W64 (E.vars q) (gaSh.eval E) = _
    rw [vq, eSh, shr_nat hD63 hwr64]
  have hsum : c.a.firstRow / 2 ^ (c.a.N - L) + c.a.windowRows / 2 ^ (c.a.N - L) < 2 ^ 64 :=
    lt_of_le_of_lt (le_trans Nat.div_add_div_le_add_div (le_trans (Nat.div_le_self _ _) hfrP)) hP
  have eW : gaWid.eval E = BitVec.ofNat 64 (if (c.gsrc L).staged then 64 else c.a.numNtts) := by
    show (if gaT3.eval E = true then BitVec.ofNat 64 64 else E.load 1 16 8) = _
    rw [t3_eval v82, l16]
    split <;> rfl
  have eGW : (Sym.bin .shl .W64 gaWid gaG).eval E =
      BitVec.ofNat 64 ((if (c.gsrc L).staged then 64 else c.a.numNtts) * 2 ^ gg) := by
    show BinOp.apply .shl .W64 (gaWid.eval E) (gaG.eval E) = _
    rw [eW, eG, shl_nat (by omega) (lt_of_le_of_lt (hgrp _ rfl) h62)]
  have eGN : (Sym.bin .shl .W64 gaNn gaG).eval E = BitVec.ofNat 64 (c.a.numNtts * 2 ^ gg) := by
    show BinOp.apply .shl .W64 (E.load 1 16 8) (gaG.eval E) = _
    rw [l16, eG, shl_nat (by omega) (lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left _ hpg) hdom) h62)]
  -- the ghosts at `c602`
  set g' := gOf (σT S q (GK.of (c.gsrc L)) st) E with hg'
  have t80 : (g' 80).toNat = L := by
    show (E.vars 80).toNat = L
    rw [v80, tn hL64]
  have t83 : (g' 83).toNat = gg := by
    show (gaG.eval E).toNat = gg
    rw [eG, tn (small (by omega))]
  unfold Call.GaAt
  rw [t80, t83]
  have w106 : (g' 106).toNat = (c.gsrc L).tag := by
    show (E.vars 82).toNat = _
    rw [v82, tn (lt_of_lt_of_le (gsrc_tag_lt _) (by decide))]
  have w113 : (g' 113).toNat = (c.a.N - L) - gg := by
    show (gaLs.eval E).toNat = _
    rw [eLs, tn (small (by omega))]
  have hpD64 : 2 ^ (c.a.N - L) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hD63
  have hnn : (BitVec.ofNat 64 c.a.numNtts).toNat = c.a.numNtts := tn hn64
  have w114 : (g' 114).toNat = 2 ^ (c.a.N - L) := by
    show ((Sym.bin .shl .W64 (.lit 1) gaSh).eval E).toNat = _
    rw [eB, tn hpD64]
  have w122 : (g' 122).toNat = 2 ^ (c.a.N - L) := by
    show ((Sym.bin .shl .W64 (.lit 1) gaSh).eval E).toNat = _
    rw [eB, tn hpD64]
  have w115 : (g' 115).toNat = c.a.numNtts := by
    show (E.load 1 16 8).toNat = _
    rw [l16, hnn]
  have w118 : (g' 118).toNat = c.a.numNtts := by
    show (E.load 1 16 8).toNat = _
    rw [l16, hnn]
  have w116 : (g' 116).toNat = L := by
    show (E.vars 80).toNat = L
    rw [v80, tn hL64]
  have w117 : (g' 117).toNat = gg := by
    show (gaG.eval E).toNat = gg
    rw [eG, tn (small (by omega))]
  have w119 : (g' 119).toNat = c.a.firstRow / 2 ^ (c.a.N - L) := by
    show (gaFb.eval E).toNat = _
    rw [eFb, tn (lt_of_le_of_lt (Nat.div_le_self _ _) hfr64)]
  have w120 : (g' 120).toNat = c.a.firstRow / 2 ^ (c.a.N - L) := by
    show (gaFb.eval E).toNat = _
    rw [eFb, tn (lt_of_le_of_lt (Nat.div_le_self _ _) hfr64)]
  have w121 : (g' 121).toNat = c.a.firstRow / 2 ^ (c.a.N - L) + c.a.windowRows / 2 ^ (c.a.N - L) := by
    show (BinOp.apply .add .W64 ((gaNb q).eval E) (gaFb.eval E)).toNat = _
    rw [eNb, eFb, add_nat, Nat.add_comm (c.a.windowRows / _), tn hsum]
  have w123 : (g' 123).toNat = 2 ^ (c.a.N - L - gg) := by
    show ((Sym.bin .shl .W64 (.lit 1) gaLs).eval E).toNat = _
    rw [eStep, tn (Nat.pow_lt_pow_right (by decide) (by omega))]
  have hW64 : (if (c.gsrc L).staged then 64 else c.a.numNtts) < 2 ^ 64 := by
    split
    · decide
    · exact hn64
  have w124 : (g' 124).toNat = if (c.gsrc L).staged then 64 else c.a.numNtts := by
    show (gaWid.eval E).toNat = _
    rw [eW, tn hW64]
  have w125 : (g' 125).toNat = if (c.gsrc L).staged then 8 else 1 := by
    show (if gaT3.eval E = true then BitVec.ofNat 64 8 else BitVec.ofNat 64 1).toNat = _
    rw [t3_eval v82]
    split <;> rfl
  have hG64 : (if (c.gsrc L).staged then 64 else c.a.numNtts) * 2 ^ gg < 2 ^ 64 :=
    lt_of_le_of_lt (hgrp _ rfl) h62
  have eGrpK : (gaGrp (GK.of (c.gsrc L))).eval E =
      BitVec.ofNat 64 ((if (c.gsrc L).staged then 64 else c.a.numNtts) * 2 ^ gg) := by
    have h1 := eGW
    have h2 := eGN
    revert h1 h2
    cases c.gsrc L <;> intro h1 h2
    · exact h1
    · exact h2
    · exact h1
  have w126 : (g' 126).toNat = if ((c.gsrc L).staged || (c.gsrc L) matches .inPlace) then
      2 ^ gg * (if (c.gsrc L).staged then 64 else c.a.numNtts) else 0 := by
    show ((match GK.of (c.gsrc L) with | .rep => Sym.lit 0 | _ => gaGrp (GK.of (c.gsrc L))).eval E).toNat = _
    have h1 := eGrpK
    have h2 := hG64
    revert h1 h2
    cases c.gsrc L <;> intro h1 h2
    · rfl
    · exact (congrArg BitVec.toNat h1).trans ((tn h2).trans (Nat.mul_comm _ _))
    · exact (congrArg BitVec.toNat h1).trans ((tn h2).trans (Nat.mul_comm _ _))
  have w127 : (g' 127).toNat = if (!((c.gsrc L).staged || (c.gsrc L) matches .inPlace) ||
      1 < c.a.windowRows / 2 ^ (c.a.N - L)) then 2 ^ gg * (if (c.gsrc L).staged then 64 else c.a.numNtts) else 0 := by
    show ((gaW127 q (GK.of (c.gsrc L))).eval E).toNat = _
    have hnb : c.a.windowRows / 2 ^ (c.a.N - L) < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hwr64
    have hfb : c.a.firstRow / 2 ^ (c.a.N - L) < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hfr64
    have key : ∀ kd, kd ≠ GK.rep → ((gaW127 q kd).eval E).toNat = if 1 < c.a.windowRows / 2 ^ (c.a.N - L) then
        ((gaGrp kd).eval E).toNat else 0 := by
      intro kd hkd
      have e : gaW127 q kd = .ite (.cmp .ult .W64 (gaNb q) (.lit 2)) (.lit 0)
          (.ite (.cmp .ult .W64 gaFb (.bin .add .W64 (gaNb q) gaFb)) (gaGrp kd) (.lit 0)) := by
        cases kd
        · exact absurd rfl hkd
        · rfl
        · rfl
      rw [e]
      show (if CmpOp.apply .ult .W64 ((gaNb q).eval E) (BitVec.ofNat 64 2) = true then BitVec.ofNat 64 0 else
        if CmpOp.apply .ult .W64 (gaFb.eval E) (BinOp.apply .add .W64 ((gaNb q).eval E) (gaFb.eval E)) = true then
          (gaGrp kd).eval E else BitVec.ofNat 64 0).toNat = _
      rw [eNb, eFb, add_nat, ult_nat hnb (small (by decide)),
        ult_nat hfb (by rw [Nat.add_comm]; exact hsum)]
      split_ifs with h1 h2 h3 <;> simp only [decide_eq_true_eq] at * <;> first | rfl | omega
    have h1 := eGrpK
    have h2 := hG64
    revert h1 h2
    cases c.gsrc L <;> intro h1 h2
    · exact (congrArg BitVec.toNat h1).trans ((tn h2).trans (Nat.mul_comm _ _))
    · rw [key _ (by intro h; cases h), (congrArg BitVec.toNat h1).trans ((tn h2).trans (Nat.mul_comm _ _))]
      by_cases hnb : 1 < c.a.windowRows / 2 ^ (c.a.N - L) <;> simp [hnb, GSrc.staged]
    · rw [key _ (by intro h; cases h), (congrArg BitVec.toNat h1).trans ((tn h2).trans (Nat.mul_comm _ _))]
      by_cases hnb : 1 < c.a.windowRows / 2 ^ (c.a.N - L) <;> simp [hnb, GSrc.staged]
  have w128 : (g' 128).toNat = if ((c.gsrc L).staged || (st && gaStB.eval E)) then 8 else c.a.numNtts := by
    show ((gaS176 st).eval E).toNat = _
    cases st
    · show (if gaT3.eval E = true then BitVec.ofNat 64 8 else E.load 1 16 8).toNat = _
      rw [t3_eval v82, l16, Bool.false_and, Bool.or_false]
      cases (c.gsrc L).staged
      · exact hnn
      · rfl
    · show (if gaT3.eval E = true then BitVec.ofNat 64 8 else
        if SBool.eval E (.not (.cmp .eq .W8 (.bin .and .W8 gaSt gaSt) (.lit 0))) = true then BitVec.ofNat 64 8
        else E.load 1 16 8).toNat = _
      rw [t3_eval v82, gaStTest_eval, l16, Bool.true_and]
      cases (c.gsrc L).staged <;> cases gaStB.eval E
      · exact hnn
      · rfl
      · rfl
      · rfl
  have w129 : (g' 129).toNat = if (c.gsrc L).staged then c.a.numNtts else
      if (st && gaStB.eval E) then 8 else c.a.numNtts := by
    show (if gaT3.eval E = true then E.load 1 16 8 else (gaS176 st).eval E).toNat = _
    cases st
    · show (if gaT3.eval E = true then E.load 1 16 8 else
        if gaT3.eval E = true then BitVec.ofNat 64 8 else E.load 1 16 8).toNat = _
      rw [t3_eval v82, l16, Bool.false_and]
      cases (c.gsrc L).staged
      · exact hnn
      · exact hnn
    · show (if gaT3.eval E = true then E.load 1 16 8 else if gaT3.eval E = true then BitVec.ofNat 64 8 else
        if SBool.eval E (.not (.cmp .eq .W8 (.bin .and .W8 gaSt gaSt) (.lit 0))) = true then BitVec.ofNat 64 8
        else E.load 1 16 8).toNat = _
      rw [t3_eval v82, gaStTest_eval, l16, Bool.true_and]
      cases (c.gsrc L).staged <;> cases gaStB.eval E
      · exact hnn
      · rfl
      · exact hnn
      · exact hnn
  -- the lanes' words, the source's
  have hlen64 : c.a.msg.length < 2 ^ 64 := by
    rw [hlen]
    refine lt_of_le_of_lt (le_trans (Nat.mul_le_mul hnlN (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
      hdom) h62
  have hnl64 : c.a.nLanes < 2 ^ 64 := lt_of_le_of_lt hnlN hn64
  have e86 : g' 86 = if (c.gsrc L).staged then 8#64 else 1#64 := by
    show (if gaT3.eval E = true then BitVec.ofNat 64 8 else BitVec.ofNat 64 1) = _
    rw [t3_eval v82]
  have e85 : (g' 85).toNat % 256 = if (c.gsrc L).staged then 1 else 0 := h85
  have w106' := w106
  have w110t : (c.gsrc L).staged = false → (g' 110).toNat = 0 := by
    show _ → ((gaW110 (GK.of (c.gsrc L))).eval E).toNat = 0
    cases c.gsrc L <;> intro h
    · rfl
    · rfl
    · cases h
  have wl : (c.gsrc L).staged = true → (g' 107).toNat = c.a.msgPtr.toNat ∧ (g' 108).toNat = c.a.msg.length ∧
      (g' 109).toNat = c.a.nLanes ∧ (g' 110).toNat = c.a.msgPtr.toNat ∧ (g' 111).toNat = c.a.msg.length ∧
      (g' 112).toNat = c.a.nLanes := by
    intro h
    obtain ⟨m8, m16, m24⟩ := lsrc h
    have hk : GK.of (c.gsrc L) = .lanes := by
      revert h
      cases c.gsrc L <;> intro h
      · cases h
      · cases h
      · rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (E.load 3 8 8).toNat = _
      rw [m8]
    · show (E.load 3 16 8).toNat = _
      rw [m16, tn hlen64]
    · show (E.load 3 24 8).toNat = _
      rw [m24, tn hnl64]
    · show ((gaW110 (GK.of (c.gsrc L))).eval E).toNat = _
      rw [hk]
      show (E.load 3 8 8).toNat = _
      rw [m8]
    · show ((gaW111 (GK.of (c.gsrc L))).eval E).toNat = _
      rw [hk]
      show (E.load 3 16 8).toNat = _
      rw [m16, tn hlen64]
    · show ((gaW112 (GK.of (c.gsrc L))).eval E).toNat = _
      rw [hk]
      show (E.load 3 24 8).toNat = _
      rw [m24, tn hnl64]
  refine ⟨v81, st && gaStB.eval E, by rw [hgg]; exact hL.mem hLd, ?_, ?_, l0, ?_, ?_, ?_, ?_, ?_,
    gaByte_eval st, fun h ↦ ?_⟩
  · show ((Sym.bin .shl .W64 (.lit 1) gaLs).eval E).toNat = _
    rw [eStep, tn (Nat.pow_lt_pow_right (by decide) (by omega))]
    rfl
  · rw [e86]
    revert e85
    cases (c.gsrc L).staged <;> intro h <;> exact ⟨h, rfl⟩
  · show E.base 0 + BitVec.ofInt 64 328 = E.vars 17 + 328#64
    rw [v17]
    rfl
  · show E.base 1 + BitVec.ofInt 64 0 = c.a.win
    rw [b1]
    exact BitVec.add_zero _
  · show E.base 2 + BitVec.ofInt 64 0 = reg c.m0 .rsi
    rw [b2]
    exact BitVec.add_zero _
  · show E.base 0 + BitVec.ofInt 64 88 = E.vars 17 + 88#64
    rw [v17]
    rfl
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> dsimp only
      exacts [w106', w113, w114, w115, w116, w117, w118, w119, w120, w121, w122, w123, w124, w125, w126, w127,
        w128, w129]
    · revert hw
      cases hs : c.gsrc L <;> intro hw
      · simp only [List.mem_singleton] at hw
        subst hw
        exact w110t (by rw [hs]; rfl)
      · simp only [List.mem_singleton] at hw
        subst hw
        exact w110t (by rw [hs]; rfl)
      · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := wl (by rw [hs]; rfl)
        have e : c.gsrc L = GSrc.lanes c.a.msgPtr c.a.msg.length c.a.nLanes := by
          have h := hs
          unfold Call.gsrc at h ⊢
          split_ifs at h ⊢
          rfl
        rw [hs] at e
        cases e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
        exacts [a1, a2, a3, a4, a5, a6]
  · rw [← l0]
    exact gaStB_align ((Bool.and_eq_true _ _).mp h).2
end

/-! ## The pass's setup -/

section
variable [Host] {k : Nat} {c : Call} {PM : PMem}

/-- **The source's words from `8`, as at the entry** (`Call.SrcAt`): loaded from region `3`. -/
theorem Call.SrcAt.load (hp : Pre c) {A : Cut2} {i : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hs : c.SrcAt st.data)
    (hA : At2 k c.m0 fsz c.Out (c.heap i) A P g st) (hAp : Plain A) {o v : Nat} (ho8 : 8 ≤ o) (ho : o + 8 ≤ 32)
    (hw : UsizeAt c.m0.dmem (off c.a.src o) v) :
    (A.envAt k g st.data).load 3 o 8 = BitVec.ofNat 64 v := by
  have hb3 : (A.envAt k g st.data).regions[3]? = some (reg c.m0 .r8, 32) := by
    rw [regions_at hAp.r3, hA.fixed.regs .r8]
  obtain ⟨ev, tb, -, -, -, -, -, -, -, hr8, -⟩ := hp.args
  have hw' : UsizeAt c.m0.dmem (reg c.m0 .r8 + BitVec.ofNat 64 o) v := by
    rw [hr8]
    exact hw
  refine ProverAsm.Bus.X64.Coarsen.load_usize hb3 (ProverAsm.Bus.X64.UsizeAt.of_eq hw' fun j hj => ?_)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show o + j = 8 + (o - 8 + j) by omega]
  exact hs _ (by omega)

/-- **A gathered pass's setup** (`c461` to `c602`): the divisions (485 or 490) into the ghosts `90` to `93`, then
the walks `w486` and `w491` into `c602`, the pass's layer (ghost `80`) kept. The leaf at 1896 (the window's
`num_ntts` zero) does not run. -/
theorem Call.s461 (hk : Placed code k) (hp : Pre c) (hPM : PMOk c PM) (hL : PMLoop c PM) {g : Nat → BitVec 64}
    {st : MachineState} (hA : c.AtF k PM c461 g st) :
    Eventually (step1 Host.exe) (fun s ↦ AtStop s ∨ ∃ g', c.AtF k PM c602 g' s ∧ g' 80 = g 80) st := by
  change At2 k c.m0 fsz c.Out (c.heap 461) c461 (fact c PM 461) g st at hA
  obtain ⟨ev, tb, -, hrdx, hwin, -, -, -, -, -, -, h8, h16, h24, -⟩ := hp.args
  have hn0 := hp.num_pos
  have hdom := hp.num_dom
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev', tb', -, -, -, -, -, -, -, -, -, hfr, -⟩ := hp.pre
  have h62 : (2 : Nat) ^ 62 < 2 ^ 64 := by decide
  have hn64 : c.a.numNtts < 2 ^ 64 :=
    lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) hdom) h62
  have hwn : c.a.windowRows * c.a.numNtts ≤ 2 ^ 62 := by
    rw [Nat.mul_comm]
    exact le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.le_add_left _ _) hfr)) hdom
  have hwn64 : c.a.windowRows * c.a.numNtts < 2 ^ 64 := lt_of_le_of_lt hwn h62
  have tn : ∀ {n : Nat}, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun h ↦ by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  -- the divisions' results, as the ghosts `90` to `93`
  let Lw := BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts)
  let Nn := BitVec.ofNat 64 c.a.numNtts
  let g1 := setG (setG (setG (setG g 90 (udivW .W64 Lw Nn)) 91 (umodW .W64 Lw Nn)) 92 (udivW .W32 Lw Nn)) 93
    (umodW .W32 Lw Nn)
  have hr : ∀ j, 41 ≤ j → ∀ p ∈ c461.rs, p.1 ≠ j := fun j hj p hp => by
    have : ∀ p ∈ c461.rs, p.1 < 20 := by decide
    have := this p hp
    omega
  obtain ⟨f90, f91, f92, f93⟩ := c461_free
  have hA1 : At2 k c.m0 fsz c.Out (c.heap 461) c461 (fact c PM 461) g1 st :=
    Call.upd hPM (Call.upd hPM (Call.upd hPM (Call.upd hPM hA (by decide) (hr 90 (by decide)) f90) (by decide)
      (hr 91 (by decide)) f91) (by decide) (hr 92 (by decide)) f92) (by decide) (hr 93 (by decide)) f93
  let E := c461.envAt k g1 st.data
  have hb1 := hA1.p.1.2
  have hStk : StkLike c461 := ⟨rfl, rfl, by decide⟩
  have hAp : Plain c461 := hStk.plain
  -- the cut's facts
  obtain ⟨hLay, hLd, h81, h82⟩ := hb1.seg.1 rfl
  have v21 : E.vars 21 = BitVec.ofNat 64 c.a.N := ofNat_of_toNat hb1.b0.logd
  have v26 : E.vars 26 = BitVec.ofNat 64 c.plan.deepStart := ofNat_of_toNat (hb1.g26 (by decide))
  have v27 : E.vars 27 = BitVec.ofNat 64 c.plan.maxG := ofNat_of_toNat (hb1.g27 (by decide))
  have v80 : E.vars 80 = BitVec.ofNat 64 (g1 80).toNat := ofNat_of_toNat rfl
  have v82 : E.vars 82 = BitVec.ofNat 64 (c.gsrc (g1 80).toNat).tag := ofNat_of_toNat h82
  have v17 : E.base 0 = E.vars 17 :=
    Env.base_eq (regions_at (A := c461) (g := g1) (d := st.data) (k := k) (r := 0) (j := 17) (n := fsz + 8) rfl)
  have b1 : E.base 1 = c.a.win := by
    rw [Env.base_eq (regions_at (A := c461) (g := g1) (d := st.data) (k := k) (r := 1) (j := Reg64.rdx.idx) (n := 33) rfl),
      hA1.fixed.regs .rdx]
    exact hrdx
  have b2 : E.base 2 = reg c.m0 .rsi := by
    rw [Env.base_eq (regions_at (A := c461) (g := g1) (d := st.data) (k := k) (r := 2) (j := Reg64.rsi.idx) (n := 48) rfl)]
    exact hA1.fixed.regs .rsi
  -- the window's header
  have l0 : E.load 1 0 8 = c.a.w := by
    rw [Call.win_load hp hA1 hAp rfl (by decide)
      (by rw [show off c.a.win 0 = c.a.win from BitVec.add_zero _]; exact hwin.1)]
    exact (ofNat_of_toNat rfl).symm
  have l8 : E.load 1 8 8 = Lw := Call.win_load hp hA1 hAp rfl (by decide) hwin.2.1
  have l16 : E.load 1 16 8 = Nn := Call.win_load hp hA1 hAp rfl (by decide) hwin.2.2.1
  have l24 : E.load 1 24 8 = BitVec.ofNat 64 c.a.firstRow := Call.win_load hp hA1 hAp rfl (by decide) hwin.2.2.2.1
  -- the source's words, with its tag `3`
  have lsrc : (c.gsrc (g1 80).toNat).staged = true → E.load 3 8 8 = c.a.msgPtr ∧
      E.load 3 16 8 = BitVec.ofNat 64 c.a.msg.length ∧ E.load 3 24 8 = BitVec.ofNat 64 c.a.nLanes := by
    intro h
    have h3 : g1 82 = 3#64 := by
      rw [gsrc_staged_eq, decide_eq_true_eq] at h
      have := v82
      rw [h] at this
      exact this
    have hs := hb1.src (.inr ⟨rfl, h3⟩)
    refine ⟨?_, Call.SrcAt.load hp hs hA1 hAp (by decide) (by decide) h16,
      Call.SrcAt.load hp hs hA1 hAp (by decide) (by decide) h24⟩
    rw [Call.SrcAt.load hp hs hA1 hAp (by decide) (by decide) h8]
    exact (ofNat_of_toNat rfl).symm
  -- the divisions
  have hq64 : udivW .W64 Lw Nn = BitVec.ofNat 64 c.a.windowRows := by
    simp only [udivW, low_W64]
    rw [tn hwn64, tn hn64, Nat.mul_div_cancel _ hn0]
  have hq32 : c.a.windowRows * c.a.numNtts < 2 ^ 32 → c.a.numNtts < 2 ^ 32 →
      udivW .W32 Lw Nn = BitVec.ofNat 64 c.a.windowRows := fun h hn32 ↦ by
    simp only [udivW, low, BitVec.toNat_setWidth, Width.bits]
    rw [tn hwn64, tn hn64, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt hn32, Nat.mul_div_cancel _ hn0]
  have e90 : E.vars 90 = udivW .W64 Lw Nn := rfl
  have e91 : E.vars 91 = umodW .W64 Lw Nn := rfl
  have e92 : E.vars 92 = udivW .W32 Lw Nn := rfl
  have e93 : E.vars 93 = umodW .W32 Lw Nn := rfl
  have hNn0 : Nn ≠ 0#64 := fun h ↦ by
    have := congrArg BitVec.toNat h
    rw [tn hn64] at this
    simp at this
    omega
  -- a leaf into `c602`
  have leaf : ∀ {S : SState} {s : MachineState} (q : Nat) (kd : GK) (st' : Bool), LeafT S q kd st' →
      Match E S s.data → s.pc = Host.addrOf (k + c602.i) → edgeOk2 (σ602 S) c461 c602 7 S limS = true →
      E.vars q = BitVec.ofNat 64 c.a.windowRows → GK.of (c.gsrc (g1 80).toNat) = kd →
      Eventually (step1 Host.exe) (fun s ↦ AtStop s ∨ ∃ g', c.AtF k PM c602 g' s ∧ g' 80 = g 80) s := by
    intro S s q kd st' ⟨hT, h15, htag⟩ hm hpc hok hq hkd
    have h85 : ((regV S .rbx).eval E).toNat % 256 = if (c.gsrc (g1 80).toNat).staged then 1 else 0 := by
      have e15 : (regV S .r15).eval E = if (c.gsrc (g1 80).toNat).staged then 8#64 else 1#64 := by
        rw [h15]
        show (if gaT3.eval E = true then BitVec.ofNat 64 8 else BitVec.ofNat 64 1) = _
        rw [t3_eval v82]
      rcases tag_of_ok htag E with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [e15] at h2 <;> revert h2 <;>
        cases (c.gsrc (g1 80).toNat).staged <;> intro h2 <;> first | exact h1 | exact absurd h2 (by decide)
    have hGa := Call.gaAt_T (S := S) (q := q) (st := st') hp hLay hLd v17 v21 v26 v27 v80 h81 v82 hq b1 b2 l0
      l16 l24 lsrc hkd h85
    rw [← hT] at hGa
    refine .done _ (.inr ⟨_, Call.stepL (A := c461) (B := c602) hStk rfl rfl rfl hA1 hm hpc hok
      (fun q hq => by simpa [limS, limF] using hq) (fun _ => by decide) (by rw [hT]; rfl)
      (fun q (hq : q ∈ c602.bounds) => absurd hq List.not_mem_nil)
      (baseF_seg (by decide) (by decide) hb1 (gOf_lt30 (by rw [hT]; rfl) _) (hm.df.trans hb1.b0.df)
        ⟨fun h => absurd h (by decide), fun _ => hGa, fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩ (SrcF.none (by decide)))
      (fun hl hs hk => hL.e461 g1 _ st.data s.data hl (by rw [hT]; rfl) hs hk hA1.p.2), by rw [hT]; rfl⟩)
  obtain ⟨rax1, rdx1, r111⟩ := w461_div
  have vr11 : ∀ {d : MachineData}, Match E w461.S1 d → d.regs.get64 .r11 = Nn := fun hm ↦
    (hm.regs .r11 _ r111).trans l16
  have vrax : ∀ {d : MachineData}, Match E w461.S1 d → d.regs.get64 .rax = Lw := fun hm ↦
    (hm.regs .rax _ rax1).trans l8
  refine At2.walk (cuts := gCuts) (jt := jt) hk hA1 w461 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨_, hc, _⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- 1896, the division by the window's `num_ntts`, which is not zero: no run
    obtain ⟨h0, -⟩ := hc
    change SBool.eval E (.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)) = true at h0
    simp only [SBool.eval, Sym.eval, cmp_eq, decide_eq_true_eq] at h0
    rw [ProverAsm.Commit.X64.Absorb.and_self_apply] at h0
    exact (hNn0 ((l16.symm.trans h0).symm.trans rfl |>.symm)).elim
  · -- 490, `divl`: the length and `num_ntts` below `2^32`
    obtain ⟨h0, -⟩ := hc
    change SBool.eval E (.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.load 1 8 8) (.load 1 16 8)) (.lit 32))
      (.lit 0)) = true at h0
    simp only [SBool.eval, Sym.eval, cmp_eq, decide_eq_true_eq, BinOp.apply, low_W64, ext_W64] at h0
    rw [show shiftCount .W64 32#64 = 32 by decide] at h0
    have hn32 : (E.load 1 16 8).toNat < 2 ^ 32 := lt32_of_or h0
    have hL32 : (E.load 1 8 8).toNat < 2 ^ 32 := by
      rw [BitVec.or_comm] at h0
      exact lt32_of_or h0
    rw [l8, tn hwn64] at hL32
    have hn32' : c.a.numNtts < 2 ^ 32 := by
      have := hn32
      rw [l16, tn hn64] at this
      exact this
    have vq : E.vars 92 = BitVec.ofNat 64 c.a.windowRows := e92.trans (hq32 hL32 hn32')
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 490) at hpc
    subst hpc
    exact Eventually.bind (step_div (Or.inl rfl) (i := 92) (j := 93) (placed_infix hk code_div461.2) hm
      (by rw [hm.regs .rdx _ rdx1]; rfl)
      (by rw [vr11 hm]; exact low32_of_lt hNn0 (by rw [← l16]; exact hn32))
      (by rw [vrax hm, vr11 hm]; exact e92) (by rw [vrax hm, vr11 hm]; exact e93)) fun s' ⟨hps, hms⟩ =>
      walk_then hk w491 hA1.wf ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
        (by rw [hps]) hms
        ⟨fun s ⟨hm, ⟨_, h1, h2, _⟩, hpc⟩ => leaf 92 .rep false w491T_0 hm hpc w491_0 vq (kind_rep v82 h1 h2),
          fun s ⟨hm, ⟨_, _, h1, h2, _⟩, hpc⟩ => leaf 92 .rep false w491T_0 hm hpc w491_0 vq (kind_rep v82 h1 h2),
          fun s ⟨hm, ⟨_, _, h1, h2, _⟩, hpc⟩ => leaf 92 .rep true w491T_1 hm hpc w491_1 vq (kind_rep v82 h1 h2),
          fun s ⟨hm, ⟨_, h1, _, _⟩, hpc⟩ => leaf 92 .lanes false w491T_2 hm hpc w491_2 vq (kind_lanes v82 h1),
          fun s ⟨hm, ⟨_, _, h1, _, _⟩, hpc⟩ => leaf 92 .lanes false w491T_2 hm hpc w491_2 vq (kind_lanes v82 h1),
          fun s ⟨hm, ⟨_, _, h1, _, _⟩, hpc⟩ => leaf 92 .lanes true w491T_3 hm hpc w491_3 vq (kind_lanes v82 h1),
          fun s ⟨hm, ⟨_, h2, _⟩, hpc⟩ => leaf 92 .inPl false w491T_4 hm hpc w491_4 vq (kind_inPl v82 h2),
          fun s ⟨hm, ⟨_, _, h2, _⟩, hpc⟩ => leaf 92 .inPl false w491T_4 hm hpc w491_4 vq (kind_inPl v82 h2),
          fun s ⟨hm, ⟨_, _, h2, _⟩, hpc⟩ => leaf 92 .inPl true w491T_5 hm hpc w491_5 vq (kind_inPl v82 h2),
          trivial⟩
  · -- 485, `divq`
    have vq : E.vars 90 = BitVec.ofNat 64 c.a.windowRows := e90.trans hq64
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 485) at hpc
    subst hpc
    exact Eventually.bind (step_div (Or.inr rfl) (i := 90) (j := 91) (placed_infix hk code_div461.1) hm
      (by rw [hm.regs .rdx _ rdx1]; rfl) (by rw [vr11 hm, low_W64]; exact hNn0)
      (by rw [vrax hm, vr11 hm]; exact e90) (by rw [vrax hm, vr11 hm]; exact e91)) fun s' ⟨hps, hms⟩ =>
      walk_then hk w486 hA1.wf ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
        (by rw [hps]) hms
        ⟨fun s ⟨hm, ⟨_, h1, h2, _⟩, hpc⟩ => leaf 90 .rep false w486T_0 hm hpc w486_0 vq (kind_rep v82 h1 h2),
          fun s ⟨hm, ⟨_, _, h1, h2, _⟩, hpc⟩ => leaf 90 .rep false w486T_0 hm hpc w486_0 vq (kind_rep v82 h1 h2),
          fun s ⟨hm, ⟨_, _, h1, h2, _⟩, hpc⟩ => leaf 90 .rep true w486T_1 hm hpc w486_1 vq (kind_rep v82 h1 h2),
          fun s ⟨hm, ⟨_, h1, _, _⟩, hpc⟩ => leaf 90 .lanes false w486T_2 hm hpc w486_2 vq (kind_lanes v82 h1),
          fun s ⟨hm, ⟨_, _, h1, _, _⟩, hpc⟩ => leaf 90 .lanes false w486T_2 hm hpc w486_2 vq (kind_lanes v82 h1),
          fun s ⟨hm, ⟨_, _, h1, _, _⟩, hpc⟩ => leaf 90 .lanes true w486T_3 hm hpc w486_3 vq (kind_lanes v82 h1),
          fun s ⟨hm, ⟨_, h2, _⟩, hpc⟩ => leaf 90 .inPl false w486T_4 hm hpc w486_4 vq (kind_inPl v82 h2),
          fun s ⟨hm, ⟨_, _, h2, _⟩, hpc⟩ => leaf 90 .inPl false w486T_4 hm hpc w486_4 vq (kind_inPl v82 h2),
          fun s ⟨hm, ⟨_, _, h2, _⟩, hpc⟩ => leaf 90 .inPl true w486T_5 hm hpc w486_5 vq (kind_inPl v82 h2),
          trivial⟩

end

end

end ProverX64V3Clmul.Ntt.Transform
