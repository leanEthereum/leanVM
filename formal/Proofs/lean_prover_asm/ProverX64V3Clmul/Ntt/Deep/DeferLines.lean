module

public import ProverX64V3Clmul.Ntt.Deep.DeferReg
public meta import ProverX64V3Clmul.Ntt.Deep.Walks

/-!
# `DeepPass::in_place`'s closure: a deferred task's borrow and its lines' test

- `RunF`: the claim while worker `0`'s scratch is borrowed, its flag `f` and length `len` named (`ScratchF`).
- `c99_next`: the borrow (the flag `-1`), then the lines' test: with `8 · len` at least the task's words, to the
  deferred `run_layers` (`c157`); else with `need = ⌈chunk / 8⌉` lines past the capacity, to
  `do_reserve_and_handle` (`c233`); else to the lines' growth (`c122`). The fourth leaf contradicts the tests.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.DeepDeepPassClosure0
open ProverX64V3Clmul.Ntt (ScratchF)
open ProverX64V3Clmul.Ntt.HandOver (Acc acc_stack inRange_add' inRange_one)

set_option Elab.async false

@[expose] public section

namespace DCtx

variable (x : DCtx)

/-- **The claim while worker `0`'s scratch is borrowed**: as `RunE`, the scratch's flag `f` and length `len`. -/
structure RunF [Kraken.Labels] (Em : DataMem) (G : BitVec 64 → Prop) (σ : RtState) (l : BitVec 64 × Nat)
    (f len : Nat) (d : MachineData) : Prop where
  acc : Acc x.rt x.Stk x.σ0 x.T x.lines (Function.update x.lines 0 l) x.m0 x.j x.Jx x.H G σ d.dmem Em
  scr : ScratchF d.dmem x.cell0 l f len
  win : x.WinEq d.dmem Em
  wr : SameOutside x.m0.dmem d.dmem x.Wr
  df : d.df = false
  lineHeap : ∀ b ∈ x.H d.dmem, b ∉ x.σ0.live → ∀ p, InRange b.1 b.2 p →
    ¬ InRange (lineBlock l).1 (lineBlock l).2 p
  lineOld : lineBlock (x.lines 0) ∈ σ.live →
    lineBlock (x.lines 0) = lineBlock l ∨ lineBlock (x.lines 0) ∈ x.H d.dmem

/-- The lines a task of `chunk` words needs: `⌈chunk / 8⌉`. -/
def need : Nat := (x.chunk + 7) / 8

/-- **The borrowed claim at the lines' test's ends**: task `t`'s ghosts, the claim borrowed (flag `-1`). -/
def PB [Kraken.Labels] (t : Nat) (Q : BitVec 64 × Nat → Nat → (Nat → BitVec 64) → Prop) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  x.PD t g ∧ ∃ G σ l len, x.RunF (x.E t) G σ l (2 ^ 64 - 1) len d ∧ Q l len g

/-- **The deferred `run_layers`' call** (`c157`): the lines hold the task's words (ghost `56` their words). -/
def P157 [Kraken.Labels] (t : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  x.PB t fun _ len g ↦ x.chunk ≤ 8 * len ∧ g 56 = BitVec.ofNat 64 (8 * len)

/-- **`do_reserve_and_handle`'s call** (`c233`): the lines needed past the capacity (ghosts `48` the length, `53` the
lines needed). -/
def P233 [Kraken.Labels] (t : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  x.PB t fun l len g ↦ len < x.need ∧ l.2 < x.need ∧ g 48 = BitVec.ofNat 64 len ∧ g 53 = BitVec.ofNat 64 x.need

/-- **The lines' growth** (`c122`): the lines needed within the capacity (ghost `58` the length). -/
def P122 [Kraken.Labels] (t : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  x.PB t fun l len g ↦ len < x.need ∧ x.need ≤ l.2 ∧ g 48 = BitVec.ofNat 64 len ∧
    g 53 = BitVec.ofNat 64 x.need ∧ g 58 = BitVec.ofNat 64 len

end DCtx

end

public section

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- `y mod 8`, as the code computes it at 32 bits. -/
theorem and7_toNat (Y : BitVec 64) : (BinOp.apply .and .W32 Y (BitVec.ofNat 64 7)).toNat = Y.toNat % 8 := by
  simp only [BinOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_and, Width.bits, BitVec.toNat_ofNat]
  rw [show (7 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- `⌈c / 8⌉`, as the code computes it from ghost `47`: `c / 8`, plus one unless `8` divides `c`. -/
theorem needS_eval' {env : Env} {c : Nat} (h47 : env.vars 47 = BitVec.ofNat 64 c) (hc : c + 7 < 2 ^ 64) :
    needS.eval env = BitVec.ofNat 64 ((c + 7) / 8) := by
  have hS : BinOp.apply .shr .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (c / 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 by decide]
    change ((BitVec.ofNat 64 c) >>> 3).toNat = _
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hcond : (SBool.cmp .ult .W64 (.bin .and .W32 (.var 47) (.lit 7)) (.lit 1)).eval env = decide (c % 8 = 0) := by
    show CmpOp.apply .ult .W64 (BinOp.apply .and .W32 (env.vars 47) (BitVec.ofNat 64 7)) (BitVec.ofNat 64 1) = _
    simp only [CmpOp.apply, low_W64, BitVec.ult]
    rw [h47, and7_toNat, show (BitVec.ofNat 64 1).toNat = 1 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega)]
    exact decide_eq_decide.mpr (by omega)
  show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 (env.vars 47) (BitVec.ofNat 64 3))
    (BitVec.ofNat 64 18446744073709551615))
    (if (SBool.cmp .ult .W64 (.bin .and .W32 (.var 47) (.lit 7)) (.lit 1)).eval env then BitVec.ofNat 64 1
      else BitVec.ofNat 64 0) = _
  rw [hcond, h47, hS]
  simp only [BinOp.apply, low_W64, ext_W64]
  by_cases h0 : c % 8 = 0
  · have e : ∀ y : BitVec 64, y - BitVec.ofNat 64 18446744073709551615 - BitVec.ofNat 64 1 = y := by
      intro y; bv_omega
    simp only [h0, decide_true, ↓reduceIte]
    rw [e]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · have e : ∀ y : BitVec 64, y - BitVec.ofNat 64 18446744073709551615 - BitVec.ofNat 64 0 =
        y + BitVec.ofNat 64 1 := by
      intro y; bv_omega
    simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [e, BitVec.ofNat_add_ofNat]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- `⌈c / 8⌉`, as a number. -/
theorem needS_eval {env : Env} {c : Nat} (h47 : env.vars 47 = BitVec.ofNat 64 c) (hc : c + 7 < 2 ^ 64) :
    (needS.eval env).toNat = (c + 7) / 8 := by
  rw [needS_eval' h47 hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

omit [Kraken.Labels] in
theorem len_toNat {len : Nat} (h : len * 8 < 2 ^ 64) : (BitVec.ofNat 64 len).toNat = len := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

/-- The test `8 · len < c`, as numbers. -/
theorem short_cond {env : Env} {len c : Nat} (hl : (Sym.load 7 24 8).eval env = BitVec.ofNat 64 len)
    (h47 : env.vars 47 = BitVec.ofNat 64 c) (hc : c < 2 ^ 64) (hlen : len * 8 < 2 ^ 64) {b : Bool}
    (h : (SBool.cmp .ult .W64 (.bin .mul .W64 (.load 7 24 8) (.lit 8)) (.var 47)).not.eval env = b) :
    b = decide (c ≤ len * 8) := by
  have hl2 : env.load 7 24 8 = BitVec.ofNat 64 len := hl
  subst h
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Sym.eval, BinOp.apply, ext_W64, hl2, h47]
  rw [BitVec.toNat_mul, len_toNat hlen, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show Width.W64.bits = 64 from rfl, show 8 % 2 ^ 64 = 8 from rfl, Nat.mod_eq_of_lt hlen,
    Nat.mod_eq_of_lt hc, Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- The test `need ≤ len`, as numbers. -/
theorem need_le_cond {env : Env} {len c : Nat} (hl : (Sym.load 7 24 8).eval env = BitVec.ofNat 64 len)
    (h47 : env.vars 47 = BitVec.ofNat 64 c) (hc : c + 7 < 2 ^ 64) (hlen : len * 8 < 2 ^ 64) {b : Bool}
    (h : (SBool.or (SBool.cmp .ult .W64 needS (.load 7 24 8)) (SBool.cmp .eq .W64 needS (.load 7 24 8))).eval
      env = b) : b = decide ((c + 7) / 8 ≤ len) := by
  have hn := needS_eval h47 hc
  have hl2 : env.load 7 24 8 = BitVec.ofNat 64 len := hl
  subst h
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Sym.eval, hl2]
  have he : (needS.eval env == BitVec.ofNat 64 len) = decide ((c + 7) / 8 = len) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h; have := congrArg BitVec.toNat h; rw [hn, len_toNat hlen] at this; exact this
    · intro h; apply BitVec.eq_of_toNat_eq; rw [hn, len_toNat hlen]; exact h
  rw [he, hn, len_toNat hlen, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- The test `need - len > cap - len`, with `len < need` and `len ≤ cap`: `need > cap`. -/
theorem room_cond {env : Env} {len cap c : Nat} (hl : (Sym.load 7 24 8).eval env = BitVec.ofNat 64 len)
    (hcap : (Sym.load 7 8 8).eval env = BitVec.ofNat 64 cap) (h47 : env.vars 47 = BitVec.ofNat 64 c)
    (hc : c + 7 < 2 ^ 64) (hlen : len * 8 < 2 ^ 64) (hcl : cap < 2 ^ 64) (hlc : len ≤ cap)
    (hln : len < (c + 7) / 8) {b : Bool}
    (h : (SBool.and (SBool.cmp .ult .W64 (.bin .sub .W64 needS (.load 7 24 8))
        (.bin .sub .W64 (.load 7 8 8) (.load 7 24 8))).not
      (SBool.cmp .eq .W64 (.bin .sub .W64 needS (.load 7 24 8))
        (.bin .sub .W64 (.load 7 8 8) (.load 7 24 8))).not).eval env = b) :
    b = decide (cap < (c + 7) / 8) := by
  have hn := needS_eval h47 hc
  have hl2 : env.load 7 24 8 = BitVec.ofNat 64 len := hl
  have hc2 : env.load 7 8 8 = BitVec.ofNat 64 cap := hcap
  have hcn : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hcl
  have hs1 : (needS.eval env - BitVec.ofNat 64 len).toNat = (c + 7) / 8 - len := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hn, len_toNat hlen]; omega), hn, len_toNat hlen]
  have hs2 : (BitVec.ofNat 64 cap - BitVec.ofNat 64 len).toNat = cap - len := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hcn, len_toNat hlen]; omega), hcn, len_toNat hlen]
  subst h
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Sym.eval, BinOp.apply, ext_W64, hl2, hc2]
  have he : (needS.eval env - BitVec.ofNat 64 len == BitVec.ofNat 64 cap - BitVec.ofNat 64 len) =
      decide ((c + 7) / 8 - len = cap - len) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h; have := congrArg BitVec.toNat h; rwa [hs1, hs2] at this
    · intro h; apply BitVec.eq_of_toNat_eq; rw [hs1, hs2]; exact h
  rw [he, hs1, hs2, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

omit [Kraken.Labels] in
/-- The flag `-1` written whole. -/
theorem wordAt_m1 {d : DataMem} {c : BitVec 64}
    (h : BytesAt d (c + BitVec.ofNat 64 0) ((List.range 8).map (Sym.byteOf (BitVec.ofNat 64 m1)))) :
    WordAt d c 8 (2 ^ 64 - 1) := by
  refine wordAt_of_digits (by decide) fun i hi ↦ ?_
  have h' := h i (by simpa using hi)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h'
  rw [h']
  simp only [List.getElem_map, List.getElem_range]
  interval_cases i <;> rfl

end

/-- A byte of two ranges: of the first or of the second. -/
theorem inLim_pair {env : Env} {q1 q2 : Nat × Nat × Nat} {a : BitVec 64}
    (h : InLim env [q1, q2] a) : InLim env [q1] a ∨ InLim env [q2] a := by
  obtain ⟨q, hq, rest⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact .inl ⟨q, List.mem_singleton_self _, rest⟩
  · exact .inr ⟨q, List.mem_singleton_self _, rest⟩

namespace DCtx

variable {x : DCtx} [Host] {k : Nat}

/-- **The claim, its scratch with the flag `0`, is `RunF`.** -/
theorem RunE.toF {Em : DataMem} {G : BitVec 64 → Prop} {σ : RtState} {l : BitVec 64 × Nat} {d : MachineData}
    (h : x.RunE Em G σ l d) : ∃ len, x.RunF Em G σ l 0 len d :=
  let ⟨len, hs⟩ := ScratchF.of_scratchAt h.scr
  ⟨len, h.acc, hs, h.win, h.wr, h.df, h.lineHeap, h.lineOld⟩

/-- **`RunF` with the flag `0` is the claim.** -/
theorem RunF.toE {Em : DataMem} {G : BitVec 64 → Prop} {σ : RtState} {l : BitVec 64 × Nat} {len : Nat}
    {d : MachineData} (h : x.RunF Em G σ l 0 len d) : x.RunE Em G σ l d :=
  ⟨h.acc, h.scr.scratchAt, h.win, h.wr, h.df, h.lineHeap, h.lineOld⟩

/-- **The job's regions along the borrowed claim**: `E`. -/
theorem Ok.runF_E (hx : x.Ok) {Em : DataMem} {G : BitVec 64 → Prop} {σ : RtState} {l : BitVec 64 × Nat}
    {f len : Nat} {d : MachineData} (h : x.RunF Em G σ l f len d) : x.toDArgs.E d.dmem := by
  have hrs : ∀ p, InRegions x.rs p → d.dmem.get? p = x.m0.dmem.get? p := fun p hp ↦ by
    have hj : InRegions (x.rs ++ [x.win]) p := let ⟨r, hr, hin⟩ := hp; ⟨r, List.mem_append_left _ hr, hin⟩
    have hsf := hx.jb_safe hj
    refine h.wr p fun hw ↦ ?_
    rcases hw with (h1 | h1) | h1 | h1 | h1 | h1
    · exact hx.stackJ p (hx.scratch_ret h1) (.inl hj)
    · exact (hx.offRt p (.inl (.inl hj))).2.2 0 hx.T_pos (.inl h1)
    · exact hx.winApart p hp h1
    · exact hsf.1 h1
    · obtain ⟨b, hb, hin⟩ := h1
      exact hsf.2.2.2.1 b hb hin
    · exact hsf.not_rtMem h1
  exact (DArgs.inv_iff.mp hx.inv).1.of_agree (fun _ hp ↦ hrs _ hp)
    fun i hi ↦ h.acc.kept _ ((DArgs.inv_iff.mp hx.inv).1.2.2.2.2.2.1 i hi)

/-- **A step that writes only the claim's own bytes**, on the borrowed claim, given the scratch after it. -/
theorem Ok.runF_own (hx : x.Ok) {Em : DataMem} {G : BitVec 64 → Prop} {σ : RtState} {l : BitVec 64 × Nat}
    {f len f' len' : Nat} {d d' : MachineData} (h : x.RunF Em G σ l f len d) {W : BitVec 64 → Prop}
    (hW : ∀ p, W p → x.Stk p) (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hdf : d'.df = false) (hscr : ScratchF d'.dmem x.cell0 l f' len') :
    x.RunF Em (fun p ↦ G p ∨ x.Stk p) σ l f' len' d' := by
  obtain ⟨acc, hH⟩ := acc_stack h.acc hx.heapReads (fun p hp ↦ hx.stk_safe hp) (fun p hp ↦ hx.stk_got hp)
    (hs.mono fun p hp ↦ hW p hp) hk
  refine ⟨acc, hscr, fun i hi ↦ ?_, (h.wr.trans hs).mono fun p hp ↦ hp.elim id fun hw ↦ .inl (hW p hw), hdf,
    fun b hb ↦ h.lineHeap b (hH ▸ hb), fun hl ↦ (h.lineOld hl).imp_right fun hb ↦ hH ▸ hb⟩
  have hwin := win_mem (x := x) (inRange_add' hi)
  rw [hs _ fun hw ↦ ?_]
  · exact h.win i hi
  · rcases hW _ hw with hsc | hc
    · exact hx.stackJ _ (hx.scratch_ret hsc) (.inl hwin)
    · exact (hx.offRt _ (.inl (.inl hwin))).2.2 0 hx.T_pos (.inl hc)

/-- A frame range up to `208` or a cell range, in a cut's coordinates: the claim's own bytes. -/
theorem Ok.stk_lim (hx : x.Ok) {c : Cut2} (hc : c.rs.take 17 = rsH) (h0 : c.rs[0]? = some (17, 216))
    {g : Nat → BitVec 64} (hg : x.Gh g) {d : MachineData} {q1 q2 : Nat × Nat × Nat}
    (h1 : q1.1 = 0 ∧ q1.2.2 ≤ 208) (h2 : q2.1 = 7 ∧ q2.2.2 ≤ 40) {a : BitVec 64}
    (h : InLim (c.envAt k g d) [q1, q2] a) : x.Stk a :=
  (inLim_pair h).elim (fun h ↦ .inl (hx.lim_scratch h0 hg.1 (by simpa using h1) h))
    fun h ↦ .inr (cell_lim hx hc hg (by simpa using h2) h)

/-- **The borrow and the lines' test** (`c99`): to the deferred `run_layers` (the lines long enough), to
`do_reserve_and_handle` (the lines needed past the capacity), or to the lines' growth. -/
theorem c99_next (hp : Placed code k) (hx : x.Ok) {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 208 x.Out NoH c99 (x.P99 t) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k x.m0 208 x.Out NoH c157 (x.P157 t) g' st') ∨
      (∃ g', At2 k x.m0 208 x.Out NoH c233 (x.P233 t) g' st') ∨
      ∃ g', At2 k x.m0 208 x.Out NoH c122 (x.P122 t) g' st') st := by
  obtain ⟨hpd, G, σ, l, hrun⟩ := hA.p
  have hgh := hpd.1
  obtain ⟨len, hF⟩ := hrun.toF
  let env := c99.envAt k g st.data
  have hb7 : env.regions[7]? = some (x.cell0, 40) := by
    rw [show env.regions[7]? = _ from regions_rsH (c := c99) (by decide) hgh (r := 7) (by decide)]; rfl
  have hnw := hF.scr.2.2.2.2.2.2.1
  have hcnw : NoWrap x.cell0 scratchCellBytes := hF.scr.2.2.2.2.2.2.2.2.2
  -- the scratch's words and the task's words, as numbers
  have hcap : l.2 * 64 ≤ 2 ^ 64 := by unfold NoWrap lineBytes at hnw; omega
  have hlenl : len ≤ l.2 := hF.scr.2.2.2.1.2
  have hlen8 : len * 8 < 2 ^ 64 := by omega
  have hl : (Sym.load 7 24 8).eval env = BitVec.ofNat 64 len := by
    show env.load 7 24 8 = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, Env.base_eq hb7]
    show BitVec.ofNat 64 (wordOf st.data.dmem (x.cell0 + 24#64) 8) = _
    rw [show wordOf st.data.dmem (x.cell0 + 24#64) 8 = len from hF.scr.2.2.2.1.1.2]
  have hcp : (Sym.load 7 8 8).eval env = BitVec.ofNat 64 l.2 := by
    show env.load 7 8 8 = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, Env.base_eq hb7]
    show BitVec.ofNat 64 (wordOf st.data.dmem (x.cell0 + 8#64) 8) = _
    rw [show wordOf st.data.dmem (x.cell0 + 8#64) 8 = l.2 from hF.scr.2.1.2]
  have h47 : env.vars 47 = BitVec.ofNat 64 x.chunk := hpd.2.2.2.2.2.2.2.1
  have htk : t < x.held / 2 ^ x.lt := Nat.lt_of_lt_of_le hpd.2.2.2.1 hx.stop_le
  have hc8 : 8 * x.chunk ≤ 2 ^ 64 := by
    have := hx.win_nw; have := hx.len_eq
    have : x.chunk ≤ x.len := by rw [hx.len_eq]; exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  -- the borrow: the flag `-1`, and the frame's `a7`
  have hwr : ∀ {S : SState} {st' : MachineState} {σ' : List (Nat × Sym)} {B : Cut2},
      Match env S st'.data → edgeOk2 σ' c99 B 17 S [(0, 96, 104), (7, 0, 8)] = true →
      (∀ i < 8, findWrite 7 i S.mem = some (.lit m1, i)) →
      x.RunF (x.E t) (fun p ↦ G p ∨ x.Stk p) σ l (2 ^ 64 - 1) len st'.data := by
    intro S st' σ' B hm hok hfl
    have hk := hm.kept_ro hA.wf
    have hW := hm.sameOutside_within hA.wf (wi_edge hok)
    have hflag : WordAt st'.data.dmem x.cell0 8 (2 ^ 64 - 1) := by
      refine wordAt_m1 (hm.bytesAt_write hb7 (o := 0) (n := 8) (v := .lit m1) (by decide) fun i hi ↦ ?_)
      rw [Nat.zero_add]
      exact hfl i hi
    have hF1 : ScratchF st'.data.dmem x.cell0 l (2 ^ 64 - 1) len :=
      hF.scr.setFlag hk hW (fun i h8 hi hR ↦ by
        rcases inLim_pair hR with h | h
        · exact (hx.offRt _ (.inr (hx.scratch_ret (hx.lim_scratch (c := c99) rfl hgh.1 (by decide) h)))).2.2 0
            hx.T_pos (.inl (inRange_add' hi))
        · have hi40 : i < 40 := hi
          obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
          rw [List.mem_singleton] at hq
          subst hq
          rw [hb7] at hb
          cases hb
          unfold NoWrap scratchCellBytes at hcnw
          rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at h2
          have h2' : x.cell0.toNat + i < x.cell0.toNat + 8 := h2
          omega) hflag
    exact hx.runF_own hF (fun a h ↦ hx.stk_lim (c := c99) (by decide) rfl hgh (by decide) (by decide) h) hW hk
      (hm.df.trans hF.df) hF1
  have hfl : ∀ (S : SState), (List.range 8).all (fun i ↦ findWrite 7 i S.mem == some (.lit m1, i)) = true →
      ∀ i < 8, findWrite 7 i S.mem = some (.lit m1, i) := fun S h i hi ↦
    beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
  have hfl0 := hfl w99.S0 (by
    have := w99_flag; simp only [List.all_eq_true, Bool.and_eq_true] at this ⊢; exact fun i hi ↦ (this i hi).1)
  have hfl2 := hfl w99.S2 (by
    have := w99_flag; simp only [List.all_eq_true, Bool.and_eq_true] at this ⊢; exact fun i hi ↦ (this i hi).2)
  have hc7 : x.chunk + 7 < 2 ^ 64 := by omega
  have hcl : x.chunk < 2 ^ 64 := by omega
  have hcap' : l.2 < 2 ^ 64 := by omega
  have hneed : (needS.eval env) = BitVec.ofNat 64 x.need := needS_eval' h47 hc7
  refine At2.walk hp hA w99 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun _ ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the lines long enough: the deferred `run_layers`
    have h8 := short_cond hl h47 hcl hlen8 hc.1
    have hrunF := hwr hm w99_0 hfl0
    have hpd' : x.PD t (gOf σ157 env) := hpd.congrσ (σ' := σ157) (by decide) fun i hi ↦ gOf_none (lookup_none' hi)
    have e56 : gOf σ157 env 56 = BitVec.ofNat 64 (8 * len) := by
      show BinOp.apply .mul .W64 ((Sym.load 7 24 8).eval env) (BitVec.ofNat 64 8) = _
      rw [hl, mul_ofNat, Nat.mul_comm]
    exact .done _ (.inl ⟨gOf σ157 env, hA.next (S := w99.S0) (B := c157) (σ := σ157) (p := 17)
      (lim := [(0, 96, 104), (7, 0, 8)]) hm hpc w99_0 (fresh2_none (by decide))
      (aliasesD_ok (c := c157) (by decide) rfl hpd' (hx.runF_E hrunF)) (fun q hq ↦ by simp [c157, base] at hq)
      (covered_cov (ex := []) (fun _ _ ↦ rfl) w99_0_cov (fun _ h ↦ h))
      ⟨hpd', _, σ, l, len, hrunF, by have := of_decide_eq_true h8.symm; omega, e56⟩⟩)
  · -- `need ≤ len` with `8 · len < chunk`: no run
    have h1 := need_le_cond hl h47 hc7 hlen8 hc.1
    have h2 := short_cond hl h47 hcl hlen8 hc.2.1
    have h1' := of_decide_eq_true h1.symm
    have h2' := of_decide_eq_false h2.symm
    omega
  · -- past the capacity: `do_reserve_and_handle`
    have h2 := need_le_cond hl h47 hc7 hlen8 hc.2.1
    have h2' := of_decide_eq_false h2.symm
    have h1 := room_cond hl hcp h47 hc7 hlen8 hcap' hlenl (by omega) hc.1
    have h1' := of_decide_eq_true h1.symm
    have hrunF := hwr hm w99_2 hfl2
    have hpd' : x.PD t (gOf σ233 env) := hpd.congrσ (σ' := σ233) (by decide) fun i hi ↦ gOf_none (lookup_none' hi)
    exact .done _ (.inr (.inl ⟨gOf σ233 env, hA.next (S := w99.S2) (B := c233) (σ := σ233) (p := 17)
      (lim := [(0, 96, 104), (7, 0, 8)]) hm hpc w99_2 (fresh2_none (by decide))
      (aliasesD_ok (c := c233) (by decide) rfl hpd' (hx.runF_E hrunF)) (fun q hq ↦ by simp [c233, base] at hq)
      (covered_cov (ex := []) (fun _ _ ↦ rfl) w99_2_cov (fun _ h ↦ h))
      ⟨hpd', _, σ, l, len, hrunF, by unfold need; omega, by unfold need; omega, hl, hneed⟩⟩))
  · -- within the capacity: the lines' growth
    have h2 := need_le_cond hl h47 hc7 hlen8 hc.2.1
    have h2' := of_decide_eq_false h2.symm
    have h1 := room_cond hl hcp h47 hc7 hlen8 hcap' hlenl (by omega) hc.1
    have h1' := of_decide_eq_false h1.symm
    have hrunF := hwr hm w99_3 hfl2
    have hpd' : x.PD t (gOf σ122 env) := hpd.congrσ (σ' := σ122) (by decide) fun i hi ↦ gOf_none (lookup_none' hi)
    exact .done _ (.inr (.inr ⟨gOf σ122 env, hA.next (S := w99.S2) (B := c122) (σ := σ122) (p := 17)
      (lim := [(0, 96, 104), (7, 0, 8)]) hm hpc w99_3 (fresh2_none (by decide))
      (aliasesD_ok (c := c122) (by decide) rfl hpd' (hx.runF_E hrunF)) (fun q hq ↦ by simp [c122, base] at hq)
      (covered_cov (ex := []) (fun _ _ ↦ rfl) w99_3_cov (fun _ h ↦ h))
      ⟨hpd', _, σ, l, len, hrunF, by unfold need; omega, by unfold need; omega, hl, hneed, hl⟩⟩))

end DCtx

end

end ProverX64V3Clmul.Ntt.Deep
