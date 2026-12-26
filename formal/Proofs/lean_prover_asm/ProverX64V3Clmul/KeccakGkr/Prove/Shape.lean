module

public import ProverX64V3Clmul.KeccakGkr.Prove.Entry
public import ProverX64V3Clmul.KeccakGkr.Prove.WalksShape
public import ProverX64V3Clmul.KeccakGkr.Prove.Stops
public import ProverX64V3Clmul.Pool.Basic
public import Elf.X64.Sym.Div
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve
import Mathlib.Tactic.IntervalCases
public import ProverAsm.Heavy

/-!
# `Witness::prove`'s shape checks (x86-64)

From the entry through the shape's checks and the two divisions `24 / depth` to the segment's
`sample_vec` call:

- `entry_step`: from the entry, a stop entry (a failed `assert_eq`) or the first division (`c32`);
  the walk's leaves where `depth` is more than `24` contradict `Shape.Valid`;
- `c32_step`, `c54_step`: a division (`step_divb`), to `c33` and `c55`: the edge into it gave its
  quotient a ghost (`quotS`), which is RAX after it.

The facts at these cuts (`PS`): the direction flag clear, the ghosts of `depth` and `n_log`, and
memory the entry's off the frame's region (`keep`), as no call has run yet.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessProve

/-! ## Words and values -/

public section

theorem digits_sum (v : Nat) : ∀ n,
    ((List.range n).map fun i ↦ v / 256 ^ i % 256 * 256 ^ i).sum = v % 256 ^ n
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      digits_sum v n, Nat.mod_pow_succ, Nat.mul_comm (256 ^ n)]

/-- **A layout's number is the runtime's word**: `NatAt`'s little-endian bytes are a `WordAt`. -/
theorem wordAt_of_natAt {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {n v : Nat}
    (h : ProverAsm.Statement.NatAt R d a n v) : WordAt d a n v := by
  obtain ⟨hv, hb, -⟩ := h
  have hg : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some (UInt8.ofNat (v / 256 ^ i % 256)) :=
    fun i hi ↦ by
      rw [hb i (by simpa [ProverAsm.Statement.leBytes] using hi)]
      simp [ProverAsm.Statement.leBytes]
  refine ⟨fun i hi ↦ by rw [hg i hi]; rfl, ?_⟩
  unfold wordOf
  rw [List.map_congr_left (g := fun i ↦ v / 256 ^ i % 256 * 256 ^ i) fun i hi ↦ by
    rw [hg i (List.mem_range.mp hi)]
    simp only [Option.getD_some, UInt8.toNat_ofNat', Nat.mod_mod]]
  rw [digits_sum, Nat.mod_eq_of_lt hv]

/-- A load of a word memory holds. -/
theorem load_of_wordAt [Kraken.Labels] {env : Env} {r off v : Nat} {a : BitVec 64}
    (hb : env.base r + BitVec.ofNat 64 off = a) (h : WordAt env.mem0 a 8 v) :
    (Sym.load r off 8).eval env = BitVec.ofNat 64 v := by
  show env.load r off 8 = _
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, h.2]

theorem quotS_eval [Kraken.Labels] {env : Env} {x : Sym} {d : Nat}
    (hx : x.eval env = BitVec.ofNat 64 d) (hd : d ∣ 24) (h0 : 0 < d) :
    (quotS x).eval env = BitVec.ofNat 64 (24 / d) := by
  have : d ≤ 24 := Nat.le_of_dvd (by decide) hd
  interval_cases d <;> first | (exfalso; revert hd; decide) |
    simp [quotS, Sym.eval, SBool.eval, CmpOp.apply, hx]

/-- The code's `x ≤ n` (`jbe`: below or equal). -/
theorem le_cond [Kraken.Labels] {env : Env} {x : Sym} {d n : Nat}
    (hx : x.eval env = BitVec.ofNat 64 d) (hd : d < 2 ^ 64) (hn : n < 2 ^ 64) :
    (SBool.or (.cmp .ult .W64 x (.lit n)) (.cmp .eq .W64 x (.lit n))).eval env =
      decide (d ≤ n) := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, hx, low_W64]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, BitVec.ult, decide_eq_true_eq, beq_iff_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hn]
  constructor
  · rintro (h | h)
    · omega
    · have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hn] at this
      omega
  · intro h
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact .inl h
    · exact .inr (by rw [h])

theorem low8_merge (x y : BitVec 64) :
    low .W8 (BinOp.apply .merge .W8 x y) = low .W8 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  replace hi : i < 8 := hi
  simp only [BinOp.apply, low, Width.bits, BitVec.replaceLow, BitVec.getLsbD_setWidth, hi,
    decide_true, Bool.true_and]
  have h := BitVec.getLsbD_append (x := x.drop 8) (y := y.setWidth 8) (i := i)
  simp only [hi, ite_true, BitVec.getLsbD_setWidth, decide_true, Bool.true_and] at h
  simp only [show i < 64 by omega, decide_true, Bool.true_and]
  exact h

theorem isZ24_eval [Kraken.Labels] {env : Env} {s : Sym} (h : isZ24 s = true) :
    s.eval env = 24#64 := by
  unfold isZ24 at h
  split at h
  · rename_i X
    show ext .W32 ((low .W8 (BinOp.apply .merge .W8 (X.eval env) (BitVec.ofNat 64 24))).zeroExtend
      32) = _
    rw [low8_merge]
    decide
  · cases h

/-- A register of 64 bits by its low byte, its second byte and the rest. -/
theorem eq_of_bytes {x y : BitVec 64} (h0 : x.setWidth 8 = y.setWidth 8)
    (h1 : (x >>> 8).setWidth 8 = (y >>> 8).setWidth 8) (h2 : x >>> 16 = y >>> 16) : x = y := by
  have e0 := congrArg BitVec.toNat h0
  have e1 := congrArg BitVec.toNat h1
  have e2 := congrArg BitVec.toNat h2
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at e0 e1 e2
  apply BitVec.eq_of_toNat_eq
  have hx := Nat.div_add_mod x.toNat 256
  have hy := Nat.div_add_mod y.toNat 256
  have hx1 := Nat.div_add_mod (x.toNat / 256) 256
  have hy1 := Nat.div_add_mod (y.toNat / 256) 256
  rw [Nat.div_div_eq_div_mul] at hx1 hy1
  omega

/-- A directive of a placed code is a placed one-directive code. -/
theorem infix_one [Host] {code' : List Directive} {k' i : Nat} {d : Directive}
    (hc : code'.IsInfixAt Host.prog k') (h : code'[i]? = some d) :
    [d].IsInfixAt Host.prog (k' + i) := by
  rw [List.isInfixAt_iff_getElem?] at hc ⊢
  intro j hj
  have hj0 : j = 0 := by simpa using hj
  subst hj0
  obtain ⟨hi, hd⟩ := List.getElem?_eq_some_iff.mp h
  rw [Nat.add_zero, hc i hi, hd]
  rfl

theorem code_32 : WitnessProve.code[32]? = some (divbDir .r14) := by heavy_decide
theorem code_54 : WitnessProve.code[54]? = some (divbDir .r14) := by heavy_decide

theorem match_setReg [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}
    (hm : Match env S m) (r : Reg64) {v : Sym} (hv : m.regs.get64 r = v.eval env) :
    Match env (S.setReg r (some v)) m := by
  refine ⟨fun r' u h ↦ ?_, hm.flags, hm.regions, hm.mem, hm.labels, hm.bounds, hm.aliases,
    hm.outside, hm.known, hm.roRegions, hm.vregs, hm.df⟩
  rcases S.reg_setReg r r' (some v) h with ⟨rfl, hu⟩ | ⟨-, hu⟩
  · cases hu; exact hv
  · exact hm.regs r' u hu

end

/-! ## The facts -/

@[expose] public section

variable [Kraken.Labels]

/-- The frame: the `2000` bytes below the entry's RSP, the walks' writes (`lim0`). -/
def InFrame (c : Call) : BitVec 64 → Prop := InRange (rspOf c.m0 - BitVec.ofNat 64 2000) 2000

/-- **The facts before the first call**: the direction flag clear, `depth` (ghost `30`) and `n_log`
(ghost `31`), memory the entry's off the frame's region. -/
structure PS (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  g30 : g 30 = BitVec.ofNat 64 c.w.shape.depth
  g31 : g 31 = BitVec.ofNat 64 c.w.shape.nLog
  keep : SameOutside c.m0.dmem d.dmem (InFrame c)

/-- Before the first division: AX `24` (ghost `57`), its quotient ghost `32`. -/
def P32 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS c g d ∧ g 32 = BitVec.ofNat 64 (24 / c.w.shape.depth) ∧ g 57 = 24#64

/-- After it: RAX the quotient (ghost `32`). -/
def P33 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS c g d ∧ g 32 = BitVec.ofNat 64 (24 / c.w.shape.depth)

/-- Before the second division (`depth` at most `12`: a segment bit): AX `24` (ghost `58`), its
quotient ghost `34`. -/
def P54 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS c g d ∧ c.w.shape.depth ≤ 12 ∧ g 34 = BitVec.ofNat 64 (24 / c.w.shape.depth) ∧ g 58 = 24#64

/-- After it: RAX the quotient (ghost `34`). -/
def P55 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS c g d ∧ c.w.shape.depth ≤ 12 ∧ g 34 = BitVec.ofNat 64 (24 / c.w.shape.depth)

end

/-! ## Steps -/

public section

variable [Host] {k : Nat} {c : Call}

theorem depth_facts (he : Entry c) : 0 < c.w.shape.depth ∧ c.w.shape.depth ≤ 24 ∧
    c.w.shape.depth ∣ 24 :=
  ⟨he.shape.depth_pos, Nat.le_of_dvd (by decide) he.shape.depth_dvd, he.shape.depth_dvd⟩

/-- Region `0` of a cut from the entry on: the frame's region. -/
theorem region0 {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) (h0 : A.rs[0]? = some (17, 2016)) :
    (A.envAt k g st.data).regions[0]? = some (c.base, 2016) := by
  show (A.regions g)[0]? = _
  rw [Cut.regions_get, h0]
  simp only [Option.map_some, hA.fixed.base_eq]

/-- **A leaf at a stop site** (`stopSites`), RSP `16` into the frame's region: the run stops. -/
theorem stop_leaf (hp : Placed code k) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) (h0 : A.rs[0]? = some (17, 2016)) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hrsp : S.reg .rsp = some (.ptr 0 16))
    {i : Nat} (hi : i ∈ stopSites) (hpc : st'.pc = Host.addrOf (k + i)) :
    Eventually (step1 Host.exe) AtStop st' := by
  have hb0 := region0 hA h0
  have hnw := hA.wf.noWrap 0 _ _ hb0
  have hr : rspOf st'.data - 8#64 = c.base + 8#64 := by
    rw [show rspOf st'.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 16 - 8#64 = _
    rw [Env.base_eq hb0, show BitVec.ofInt 64 16 = 8#64 + 8#64 from rfl, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  obtain ⟨d, pc⟩ := st'
  simp only at hpc
  subst hpc
  refine stop_at hp hi (fun j hj ↦ ?_) ?_
  · rw [hr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hm.kept_ro hA.wf _ (hA.wf.mapped 0 _ _ hb0 (8 + j) (by omega))
  · rw [hr]
    unfold NoWrap
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

/-- The frame's region is `16`-aligned. -/
theorem align0 (he : Entry c) {env : Env} (h0 : env.regions[0]? = some (c.base, 2016)) :
    ((alignFact 0 16).1.eval env).toNat < (alignFact 0 16).2 := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hal := he.rsp16
  show (BinOp.apply .and .W64 ((Sym.ptr 0 ((0 : Nat) : Int)).eval env)
    (BitVec.ofNat 64 15)).toNat < 1
  rw [eval_ptr h0 0, BitVec.add_zero]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
  rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, h4]
  omega

/-- A leaf's writes in the frame keep memory off it. -/
theorem keep_leaf (he : Entry c) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) (h0 : A.rs[0]? = some (17, 2016)) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hW : writesWithin S lim0 = true)
    (hk : SameOutside c.m0.dmem st.data.dmem (InFrame c)) :
    SameOutside c.m0.dmem st'.data.dmem (InFrame c) := by
  obtain ⟨r1, r2, -, r4, rn, rS⟩ := he.rsp_toNat
  have hsub : (rspOf c.m0 - BitVec.ofNat 64 2000).toNat = (rspOf c.m0).toNat - 2000 := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  have hb0 := region0 hA h0
  refine (hk.trans (hm.sameOutside_within hA.wf hW)).mono fun a h ↦ h.elim id fun h ↦ ?_
  obtain ⟨q, hq, b, sz, hb, hl, hu⟩ := h
  simp only [lim0, List.mem_singleton] at hq
  subst hq
  rw [hb0] at hb
  cases hb
  simp only at hl hu
  unfold InFrame
  rw [inRange_iff (by rw [hsub]; omega), hsub]
  omega

/-- The entry's loads of the witness's shape. -/
theorem entry_loads (he : Entry c) :
    (Sym.load 2 72 8).eval (entryC.envAt k (gE c) c.m0) = BitVec.ofNat 64 c.w.shape.depth ∧
    (Sym.load 2 64 8).eval (entryC.envAt k (gE c) c.m0) = BitVec.ofNat 64 c.w.shape.nLog := by
  have hb : (entryC.envAt k (gE c) c.m0).base 2 = reg c.m0 .rsi := rfl
  exact ⟨load_of_wordAt (by rw [hb]) (wordAt_of_natAt he.witness.2.2.2.1),
    load_of_wordAt (by rw [hb]) (wordAt_of_natAt he.witness.2.2.1)⟩

/-- **The entry's step**: a stop entry, or the first division. -/
theorem entry_step (hp : Placed code k) (he : Entry c) :
    Eventually (step1 Host.exe) (fun st ↦ AtStop st ∨
      ∃ g, At2 k c.m0 2008 (Out c) NoH c32 (P32 c) g st (rtRel (RelC c))) ⟨c.m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) he
  obtain ⟨hdep, hnl⟩ := entry_loads (k := k) he
  obtain ⟨hd0, hd24, hdvd⟩ := depth_facts he
  obtain ⟨r0, r1, r3, hW, hz⟩ := wEntry_ok
  have hle : ∀ {n : Nat}, n < 2 ^ 64 →
      (SBool.or (.cmp .ult .W64 (.load 2 72 8) (.lit n))
        (.cmp .eq .W64 (.load 2 72 8) (.lit n))).eval (entryC.envAt k (gE c) c.m0) =
        decide (c.w.shape.depth ≤ n) :=
    fun hn ↦ le_cond hdep (by omega) hn
  refine At2.walk hp hA wEntry ⟨trivial, trivial, trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r0 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r1 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st' ⟨hm, _, hpc⟩ ↦ ?_,
      fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r3 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  · let env := entryC.envAt k (gE c) c.m0
    have hb0 : (c32.envAt k (gOf σ32 env) st'.data).regions[0]? = some (c.base, 2016) := by
      show (c32.regions (gOf σ32 env))[0]? = _
      rw [Cut.regions_get]
      rfl
    refine .done _ (.inr ⟨_, At2.nextF (B := c32) (P' := P32 c) (H' := NoH) hA hm hpc e32
      (fresh2_none (Nat.le_refl _)) (fun q hq ↦ by cases hq) (fun q hq ↦ ?_)
      (covered_cov (fun _ _ ↦ rfl) e32_cov fun a h ↦ h) ?_⟩)
    · simp only [c32, base, List.mem_singleton] at hq
      subst hq
      exact align0 he hb0
    · refine ⟨⟨hm.df.trans he.df, hdep, hnl, ?_⟩, quotS_eval hdep hdvd hd0, isZ24_eval hz⟩
      exact keep_leaf he hA rfl hm hW fun _ _ ↦ rfl
  · -- `depth ≤ 12` and not `depth ≤ 24`
    have h1 : (SBool.or (.cmp .ult .W64 (.load 2 72 8) (.lit 12))
      (.cmp .eq .W64 (.load 2 72 8) (.lit 12))).eval (entryC.envAt k (gE c) c.m0) = true := hc.1
    have h2 : (SBool.or (.cmp .ult .W64 (.load 2 72 8) (.lit 24))
      (.cmp .eq .W64 (.load 2 72 8) (.lit 24))).eval (entryC.envAt k (gE c) c.m0) = false :=
      hc.2.2.1
    rw [hle (by decide)] at h1 h2
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2
    omega
  · -- not `depth ≤ 24`
    have h2 : (SBool.or (.cmp .ult .W64 (.load 2 72 8) (.lit 24))
      (.cmp .eq .W64 (.load 2 72 8) (.lit 24))).eval (entryC.envAt k (gE c) c.m0) = false :=
      hc.2.2.1
    rw [hle (by decide)] at h2
    simp only [decide_eq_false_iff_not] at h2
    omega

/-- **A division `24 / depth`** at a cut `A` (directive `A.i`, `divb r`, `r` holding `depth`), RAX
`24`, to the cut `B` whose RAX is the quotient's ghost `j`. -/
theorem div_step {A B : Cut2} {PA PB : (Nat → BitVec 64) → MachineData → Prop} {j : Nat} {r : Reg64}
    (hp : Placed code k) (he : Entry c) (hcode : WitnessProve.code[A.i]? = some (divbDir r))
    (hBi : B.i = A.i + 1)
    (hB0 : B.rs[0]? = some (17, 2016)) (hlen : B.rs.length ≤ 8)
    (hal : B.aliases = []) (hbd : B.bounds = [alignFact 0 16])
    (hr14 : A.S.reg r = some (.var 30))
    (hok : edgeOkF 18 [] A B 8 (afterDivb A.S j) [] = true)
    (hcv : (A.dirty ++ []).all (covered [] [] A B) = true)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A PA g st (rtRel (RelC c)))
    (h30 : g 30 = BitVec.ofNat 64 c.w.shape.depth)
    (hj : g j = BitVec.ofNat 64 (24 / c.w.shape.depth))
    (hrax : st.data.regs.get64 .rax = 24#64)
    (hP : ∀ d, d.dmem = st.data.dmem → d.df = st.data.df → PB g d) :
    Eventually (step1 Host.exe) (fun st' ↦ At2 k c.m0 2008 (Out c) NoH B PB g st' (rtRel (RelC c))) st := by
  obtain ⟨hd0, hd24, hdvd⟩ := depth_facts he
  have hm := hA.m
  have hpc := hA.pc
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  have hk := infix_one hp.1 hcode
  have h14 : d.regs.get64 r = BitVec.ofNat 64 c.w.shape.depth := by
    rw [hm.regs r _ hr14]; exact h30
  have hlow : (d.regs.get (.low r .W8)).toNat = c.w.shape.depth := by
    rw [get_low, h14]
    simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hax : (d.regs.get (.low .rax .W16)).toNat = 24 := by
    rw [get_low, hrax]; rfl
  have hb : d.regs.get (.low r .W8) ≠ 0 := fun h ↦ by
    rw [h] at hlow; simp at hlow; omega
  refine Eventually.bind (step_divb hk hm hb (by
    rw [hax, hlow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide))) fun s hs ↦ ?_
  obtain ⟨hps, hms, hq0, hq1, hq2, hdm⟩ := hs
  rw [hax, hlow] at hq0 hq1
  have hrem : 24 % c.w.shape.depth = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hqd : 24 / c.w.shape.depth ≤ 24 := Nat.div_le_self _ _
  have hv : s.data.regs.get64 .rax = (Sym.var j).eval (A.envAt k g d) := by
    show _ = g j
    rw [hj]
    rw [hrem] at hq1
    refine eq_of_bytes ?_ ?_ ?_
    · rw [hq0]
      generalize 24 / c.w.shape.depth = q at hqd ⊢
      interval_cases q <;> decide
    · rw [hq1]
      generalize 24 / c.w.shape.depth = q at hqd ⊢
      interval_cases q <;> decide
    · rw [hq2, hrax]
      generalize 24 / c.w.shape.depth = q at hqd ⊢
      interval_cases q <;> decide
  have hm3 : Match (A.envAt k g d) (afterDivb A.S j) s.data := match_setReg hms .rax hv
  have hg : gOf [] (A.envAt k g d) = g := funext fun _ ↦ rfl
  have hn := At2.nextF (B := B) (P' := PB) (H' := NoH) hA hm3 (by rw [hps, hBi, Nat.add_assoc])
    hok (fresh2_none hlen) (fun q hq ↦ by rw [hal] at hq; cases hq) (fun q hq ↦ ?_)
    (covered_cov (fun _ _ ↦ rfl) hcv fun a h ↦ h)
    (by rw [hg]; exact hP _ hdm (hms.df.trans hm.df.symm))
  · rw [hg] at hn
    exact .done _ hn
  · rw [hbd, List.mem_singleton] at hq
    subst hq
    refine align0 he ?_
    show (B.regions (gOf [] (A.envAt k g d)))[0]? = _
    rw [hg, Cut.regions_get, hB0]
    simp only [Option.map_some, hA.fixed.base_eq]


/-- **The first division**, to `c33`. -/
theorem c32_step (hp : Placed code k) (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c32 (P32 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ At2 k c.m0 2008 (Out c) NoH c33 (P33 c) g st' (rtRel (RelC c))) st := by
  obtain ⟨hP, h32, h57⟩ := hA.p
  exact div_step (j := 32) hp he code_32 rfl rfl (Nat.le_refl _) rfl rfl rfl e33 e33_cov hA
    hP.g30 h32 (by rw [hA.m.regs .rax (.var 57) rfl]; exact h57)
    fun d hd hdf ↦ ⟨⟨hdf.trans hP.df, hP.g30, hP.g31, hd ▸ hP.keep⟩, h32⟩

/-- **The second division**, to `c55`. -/
theorem c54_step (hp : Placed code k) (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c54 (P54 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ At2 k c.m0 2008 (Out c) NoH c55 (P55 c) g st' (rtRel (RelC c))) st := by
  obtain ⟨hP, h12, h34, h58⟩ := hA.p
  exact div_step (j := 34) hp he code_54 rfl rfl (Nat.le_refl _) rfl rfl rfl e55 e55_cov hA
    hP.g30 h34 (by rw [hA.m.regs .rax (.var 58) rfl]; exact h58)
    fun d hd hdf ↦ ⟨⟨hdf.trans hP.df, hP.g30, hP.g31, hd ▸ hP.keep⟩, h12, h34⟩

end

end ProverX64V3Clmul.KeccakGkr.Prove
