module

public import ProverAsm.Commit.X64.Keep.Plan
public import ProverAsm.Commit.X64.Keep.Lines
public meta import ProverAsm.Commit.X64.Keep.Walks

/-!
# `commit_keeping`'s window buffer (`cP` to `cM`)

At `cP` the code computes the window's word count `n_rows · row_words · (2^ρ >> b)` (`wordsS`, `b` the by-halves
flag) and its bytes (`bytesS`), goes to `handle_error` above `2^61 - 1` words or `2^63 - 8` bytes (`chkB`), and
calls `malloc` of the bytes (`wP`). Under `CommitPre`'s `N ≤ 57` the words are `winWords` (`words_eval`), at most
`2^63`; past the check they are below `2^61`, so the bytes do not wrap and are not zero, and the paths that skip
`malloc` are dead (`bytes_ne`). `malloc` returns at `cM` with `PM` (`cP_step`): the block (ghost 42) null, or
handed out along the fragment with `8 · winWords` bytes, the builder and the table kept.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Parameters
open ProverX64V3Clmul.Prove.CpuProveExecution
open ProverAsm.Commit.X64.Absorb (shr_or_eq_zero div32_apply div64_apply trunc32_apply low32_ne ofNat_ne)

set_option Elab.async false

@[expose] public section

/-! ## 64-bit operations on small values -/

theorem and63_nat {ρ : Nat} (h : ρ < 64) :
    BinOp.apply .and .W32 (BitVec.ofNat 64 ρ) (BitVec.ofNat 64 63) = BitVec.ofNat 64 ρ := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show ρ < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show ρ < 2 ^ 32 by omega),
    show (63 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (show ρ < 2 ^ 6 by omega)]
  omega

theorem shl1_nat {j : Nat} (h : j < 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 j) = BitVec.ofNat 64 (2 ^ j) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 j) = j := by
    simp only [shiftCount, shiftMask, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show j < 2 ^ 8 by omega),
      show (0x3f : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.one_mod_eq_one.mpr
    (by decide), Nat.one_mul]

theorem shr_pow_nat {j b : Nat} (h : j < 64) (hb : b ≤ j) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 (2 ^ j)) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (2 ^ (j - b)) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 b) = b := by
    simp only [shiftCount, shiftMask, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 8 by omega),
      show (0x3f : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 (2 ^ j) >>> b).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h), Nat.shiftRight_eq_div_pow, Nat.pow_div hb (by decide)]
  exact (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (show j - b < 64 by omega))).symm

theorem mul_nat (a c : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 c) = BitVec.ofNat 64 (a * c) := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_mul]

section
variable [Kraken.Labels]

/-- The window's words for the by-halves flag `b`: `2^(N - b)` rows of `row_words`. -/
def winWords (m0 : MachineData) (b : Nat) : Nat := 2 ^ (codeLogOf m0 - b) * rwOf m0

/-- **The blocks the windows' loop holds fixed**, `malloc`'s and the callees' results before it: the by-halves
flag `b`, the builder's buffers `np`, `up`, `ups`, the table's `ev`, `tb`, and the window's buffer `buf`. -/
structure JPins where
  b : Nat
  np : BitVec 64
  up : BitVec 64
  ups : List (BitVec 64)
  ev : BitVec 64
  tb : BitVec 64
  buf : BitVec 64

/-- The blocks the fragment holds besides the builder's: the window's buffer and the table's two. -/
abbrev JPins.os (pin : JPins) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  (pin.buf, 8 * winWords m0 pin.b) :: [(pin.ev, 8 * (nttEvals (codeLogOf m0)).length),
    (pin.tb, tableBytes * codeLogOf m0)]

/-- **The facts at `cM`**: `PQ`'s, the by-halves flag (38), the window's words (43), and the block `malloc`
returned (42): null, or handed out along the fragment with the window's bytes, apart from the table's buffers and
none of the builder's (`malloc` handed it out after both). -/
def PM (rt : Runtime) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ GhostN m0 g ∧ g 34 = BitVec.ofNat 64 (2 ^ logRowsOf m0) ∧ FlagOk T m0 g ∧
    g 43 = BitVec.ofNat 64 (winWords m0 (g 38).toNat) ∧
    ∃ σ, RtK rt σ0 T pool wp cell sc m0 σ d ∧ ∃ np up ups ev tb, BuilderKe σ0 lanes m0 np up ups σ d ∧
      NttKe σ0 m0 ev tb σ d ∧ (∀ r ∈ builderBlocks lanes m0 np up ups, 0 < r.2 → r ∉ tableBlocks m0 ev tb) ∧
      (g 42 = 0#64 ∨ FreshK σ0 σ m0 (g 42, 8 * winWords m0 (g 38).toNat) d ∧ (g 42).toNat % 8 = 0 ∧
        (∀ r ∈ tableBlocks m0 ev tb, 0 < r.2 → Apart (g 42) (8 * winWords m0 (g 38).toNat) r.1 r.2) ∧
        ∀ r ∈ builderBlocks lanes m0 np up ups, 0 < r.2 → r ≠ (g 42, 8 * winWords m0 (g 38).toNat))

theorem PM.of_low {rt : Runtime} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {lanes : Nat} {m0 : MachineData}
    {g g' : Nat → BitVec 64} {d : MachineData} (h : PM rt σ0 T pool wp cell sc lanes m0 g d) (he : ∀ j, j < 44 → g' j = g j) :
    PM rt σ0 T pool wp cell sc lanes m0 g' d := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2.of_low fun j hj => he j (by omega), (he 34 (by omega)).trans h3, ?_, ?_, ?_⟩
  · show g' 38 = _ ∨ g' 38 = _ ∧ _
    rw [he 38 (by omega)]
    exact h4
  · rw [he 43 (by omega), he 38 (by omega)]
    exact h5
  · rw [he 42 (by omega), he 38 (by omega)]
    exact h6

/-- **The facts at `cL`**, the windows' loop head, `J` what the Merkle builder is after `w` windows: `PM`'s
facts but the builder's, the buffer handed out (ghost 42), a window's rows `2^(N - b)` (47), the windows left
`w` (48) from `1` to `2^b`, the flag's byte (49) the flag, RBP's low byte (46) whether the window has `2^23`
words or more, and `J` after the `2^b - w` windows done. The runtime from the start is a call that dispatches,
the scratches holding `lines` (`Keep.Lines`), and the table's buffers and the window's are off those lines. -/
def PL (rt : Runtime) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (m0 : MachineData)
    (J : JRel) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ GhostN m0 g ∧ g 34 = BitVec.ofNat 64 (2 ^ logRowsOf m0) ∧ FlagOk T m0 g ∧
    g 43 = BitVec.ofNat 64 (winWords m0 (g 38).toNat) ∧
    g 47 = BitVec.ofNat 64 (2 ^ (codeLogOf m0 - (g 38).toNat)) ∧ g 49 = g 38 ∧
    g 46 = BinOp.apply .merge .W8 (BitVec.ofNat 64 (2 ^ logRowsOf m0))
      (if winWords m0 (g 38).toNat < 8388608 then 0#64 else 1#64) ∧
    0 < (g 48).toNat ∧ (g 48).toNat ≤ 2 ^ (g 38).toNat ∧
    ∃ σ lines ev tb, DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d ∧
      NttL σ0 m0 σ T lines (g 42, 8 * winWords m0 (g 38).toNat) ev tb d ∧
      FreshK σ0 σ m0 (g 42, 8 * winWords m0 (g 38).toNat) d ∧ OffLines T lines (g 42, 8 * winWords m0 (g 38).toNat) ∧
      ((g 42).toNat % 8 = 0 ∧ g 42 ≠ 0#64) ∧
      J (otherBlocks m0 (g 42, 8 * winWords m0 (g 38).toNat) ev tb) (2 ^ (g 38).toNat - (g 48).toNat) σ lines d

/-- **The blocks `pin` at the loop's entry** `d`, the runtime at `σ`: the runtime from the start a call that
dispatches, the start's data memory kept, the builder `new` left with the buffers `pin.np`, `pin.up`, `pin.ups`
handed out along the fragment, pairwise apart, off the start's lines and apart from the other blocks `pin.os`,
which do not wrap around; the window's buffer `pin.buf` handed out along the fragment, apart from the table's,
which are handed out along the fragment;
the by-halves flag `pin.b` `0`, or `1` when the plan rebuilds from the lanes; the read-only data `CommitPre`
names with its bytes at the start (`RoKept`); the hole left alone since the start (`HoleKept`); the sink's environment
holding the builder's address (`envTab`). -/
def PinStart (rt : Runtime) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (lanes : Nat) (sc : Scratches)
    (m0 : MachineData) (pin : JPins) (σ : RtState) (d : MachineData) : Prop :=
  DispatchRt rt σ0 σ pool wp cell T sc [] sc.lines m0 d ∧ Kept m0.dmem d.dmem ∧
    BuilderKe σ0 lanes m0 pin.np pin.up pin.ups σ d ∧
    (∀ r ∈ builderBlocks lanes m0 pin.np pin.up pin.ups, 0 < r.2 → OffLines T sc.lines r) ∧
    (∀ r ∈ builderBlocks lanes m0 pin.np pin.up pin.ups, 0 < r.2 → ∀ o ∈ pin.os m0, 0 < o.2 →
      Apart r.1 r.2 o.1 o.2) ∧
    (∀ o ∈ pin.os m0, 0 < o.2 → NoWrap o.1 o.2) ∧ FreshK σ0 σ m0 (pin.buf, 8 * winWords m0 pin.b) d ∧
    (∀ r ∈ tableBlocks m0 pin.ev pin.tb, 0 < r.2 → Apart pin.buf (8 * winWords m0 pin.b) r.1 r.2 ∧
      FreshK σ0 σ m0 r d) ∧
    (pin.b = 0 ∨ pin.b = 1 ∧ RebuildsFromLanes T (codeLogOf m0) (rwOf m0) (proveCommitLoc.rate m0)) ∧
    RoKept m0 d ∧ HoleKept m0 d ∧ BytesAt d.dmem (envTab m0).1 (envTab m0).2

/-- **`J` before the first window** (`cM_step`'s bridge hypothesis), for the blocks `pin` the loop holds, at
their entry (`PinStart`). -/
def JStart (rt : Runtime) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (lanes : Nat) (sc : Scratches)
    (m0 : MachineData) (J : JPins → JRel) : Prop :=
  ∀ (pin : JPins) σ (d : MachineData), PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d →
    J pin (pin.os m0) 0 σ sc.lines d

/-- `a > b` as `seta` reads it: neither below nor equal. -/
def aboveB (a b : Sym) : SBool := .and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))

/-- The size check before `malloc`: neither the bytes above `2^63 - 8` (ghost 27) nor the words above
`2^61 - 1` (ghost 44), the `seta` bytes `or`ed. -/
def chkB : SBool :=
  .cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.var 39) (.ite (aboveB bytesS (.var 27)) (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.lit 1) (.ite (aboveB wordsS (.var 44)) (.lit 1) (.lit 0)))) (.lit 0)

/-- The bytes `malloc` would skip on: zero. -/
def noBytesB : SBool := .cmp .eq .W64 (.bin .and .W64 bytesS bytesS) (.lit 0)

/-! ## The window's size -/

theorem rate_eval {env : Env} {ρ : Nat} (h22 : env.vars 22 = BitVec.ofNat 64 ρ) (hρ : ρ < 64) :
    rate63.eval env = BitVec.ofNat 64 ρ := by
  show BinOp.apply .and .W32 (env.vars 22) (BitVec.ofNat 64 63) = _
  rw [h22, and63_nat hρ]

/-- A window's rows over `n_rows`: `2^(ρ - b)`. -/
theorem held_eval {env : Env} {ρ b : Nat} (h22 : env.vars 22 = BitVec.ofNat 64 ρ)
    (h38 : env.vars 38 = BitVec.ofNat 64 b) (hρ : ρ < 64) (hb : b ≤ ρ) :
    heldS.eval env = BitVec.ofNat 64 (2 ^ (ρ - b)) := by
  show BinOp.apply .shr .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (rate63.eval env)) (env.vars 38) = _
  rw [rate_eval h22 hρ, h38, shl1_nat hρ, shr_pow_nat hρ hb]

/-- **The window's word count**: `2^L · row_words · 2^(ρ - b)`, from `n_rows = 2^L`, `row_words`, `ρ`, `b`. -/
theorem words_eval {env : Env} {L ρ rw b : Nat} (h34 : env.vars 34 = BitVec.ofNat 64 (2 ^ L))
    (h33 : env.vars 33 = BitVec.ofNat 64 rw) (h22 : env.vars 22 = BitVec.ofNat 64 ρ)
    (h38 : env.vars 38 = BitVec.ofNat 64 b) (hρ : ρ < 64) (hb : b ≤ ρ) :
    wordsS.eval env = BitVec.ofNat 64 (2 ^ (L + ρ - b) * rw) := by
  have hh := held_eval h22 h38 hρ hb
  show BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (env.vars 34) (env.vars 33)) (heldS.eval env) = _
  rw [h34, h33, hh, mul_nat, mul_nat, Nat.mul_right_comm, ← Nat.pow_add, Nat.add_sub_assoc hb]

/-- The bytes of `w` words, below `2^61`. -/
theorem bytes_eval {env : Env} {w : Nat} (hw : wordsS.eval env = BitVec.ofNat 64 w) :
    bytesS.eval env = BitVec.ofNat 64 (w * 8) := by
  show BinOp.apply .mul .W64 (wordsS.eval env) (BitVec.ofNat 64 8) = _
  rw [hw, mul_nat]

/-- **The size check passed**: the words are not above ghost 44. -/
theorem chk_above {env : Env} (h : chkB.eval env = true) : (aboveB wordsS (.var 44)).eval env = false := by
  revert h
  cases hB : (aboveB wordsS (.var 44)).eval env
  · intro; rfl
  · intro h
    exfalso
    change CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 (env.vars 39)
      (if (aboveB bytesS (.var 27)).eval env = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      (BinOp.apply .merge .W8 (BitVec.ofNat 64 1)
        (if (aboveB wordsS (.var 44)).eval env = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
      (BitVec.ofNat 64 0) = true at h
    simp only [hB, ↓reduceIte] at h
    generalize (if (aboveB bytesS (.var 27)).eval env = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = x
      at h
    simp only [BinOp.apply, CmpOp.apply, low8_merge] at h
    have e : ∀ z : BitVec 8, low .W8 (ext .W8 z) = z := fun z => by
      simp only [low, ext, Width.bits]
      exact BitVec.setWidth_setWidth_of_le z (by decide)
    rw [e] at h
    have h0 := congrArg (fun v : BitVec 8 => v.getLsbD 0) (beq_iff_eq.mp h)
    simp at h0

/-- `a > b` false, on values below `2^64`: `a ≤ b`. -/
theorem above_le {env : Env} {a b : Sym} {x y : Nat} (ha : a.eval env = BitVec.ofNat 64 x)
    (hb : b.eval env = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : (aboveB a b).eval env = false) :
    x ≤ y := by
  simp only [aboveB, SBool.eval, ha, hb, ult_nat hx hy, eq_nat hx hy, Bool.and_eq_false_iff, Bool.not_eq_false',
    decide_eq_true_eq] at h
  omega

/-- **The bytes are not zero** once the size check passed, the words nonzero and at most `2^63`. -/
theorem bytes_ne {env : Env} {w : Nat} (hw : wordsS.eval env = BitVec.ofNat 64 w) (h0 : 0 < w)
    (h44 : env.vars 44 = BitVec.ofNat 64 2305843009213693951) (hw63 : w ≤ 2 ^ 63) (hc : chkB.eval env = true) :
    w ≤ 2305843009213693951 ∧ noBytesB.eval env = false := by
  have hle : w ≤ 2305843009213693951 := above_le hw (show (Sym.var 44).eval env = _ from h44) (by omega) (by decide) (chk_above hc)
  refine ⟨hle, ?_⟩
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (bytesS.eval env) (bytesS.eval env)) (BitVec.ofNat 64 0) = false
  rw [bytes_eval hw]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rw [eq_nat (by omega) (by decide)]
  simp only [decide_eq_false_iff_not]
  omega

/-! ## The windows -/

omit [Kraken.Labels] in
theorem zext8_nat {b : Nat} (hb : b < 256) :
    UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 b) = BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 8 by omega),
    Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]

/-- A window's rows: `2^(L + ρ - b)`. -/
theorem winRows_eval {env : Env} {L ρ b : Nat} (h34 : env.vars 34 = BitVec.ofNat 64 (2 ^ L))
    (h22 : env.vars 22 = BitVec.ofNat 64 ρ) (h38 : env.vars 38 = BitVec.ofNat 64 b) (hρ : ρ < 64) (hb : b ≤ ρ) :
    winRowsS.eval env = BitVec.ofNat 64 (2 ^ (L + ρ - b)) := by
  show BinOp.apply .mul .W64 (heldS.eval env) (env.vars 34) = _
  rw [held_eval h22 h38 hρ hb, h34, mul_nat, ← Nat.pow_add, Nat.add_comm, Nat.add_sub_assoc hb]

/-- The windows: `2^b`. -/
theorem wins_eval {env : Env} {ρ b : Nat} (h22 : env.vars 22 = BitVec.ofNat 64 ρ)
    (h38 : env.vars 38 = BitVec.ofNat 64 b) (hρ : ρ < 64) (hb : b ≤ ρ) :
    winsS.eval env = BitVec.ofNat 64 (2 ^ b) := by
  have hr := rate_eval h22 hρ
  have hz : UnOp.apply (.zext .W8) .W32 (env.vars 38) = BitVec.ofNat 64 b := by rw [h38]; exact zext8_nat (by omega)
  have hsub : BinOp.apply .sub .W32 (BitVec.ofNat 64 ρ) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (ρ - b) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show ρ < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show ρ < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show ρ - b < 2 ^ 64 by omega), show 2 ^ 32 - b + ρ = ρ - b + 2 ^ 32 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (show ρ - b < 2 ^ 32 by omega), Nat.mod_eq_of_lt (by omega)]
  have hm1 : BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ (ρ - b))) (BitVec.ofNat 64 18446744073709551615) =
      BitVec.ofNat 64 (2 ^ (ρ - b) - 1) := by
    rw [add_nat]
    apply BitVec.eq_of_toNat_eq
    have := Nat.two_pow_pos (ρ - b)
    simp only [BitVec.toNat_ofNat]
    rw [show 2 ^ (ρ - b) + 18446744073709551615 = 2 ^ (ρ - b) - 1 + 2 ^ 64 by omega, Nat.add_mod_right]
  have hbit : CmpOp.apply .bit .W64 (BitVec.ofNat 64 (2 ^ (ρ - b) - 1)) (BitVec.ofNat 64 ρ) = false := by
    simp only [CmpOp.apply, low_W64, BitVec.getLsbD_ofNat, BitVec.toNat_ofNat, Width.bits]
    rw [Nat.mod_eq_of_lt (show ρ < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show ρ < 64 by omega),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
        (Nat.pow_le_pow_right (by decide) (Nat.sub_le ρ b)))]
    simp
  show BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (rate63.eval env))
      (BinOp.apply .sub .W32 (rate63.eval env) (UnOp.apply (.zext .W8) .W32 (env.vars 38))))
    (if CmpOp.apply .bit .W64 (BinOp.apply .add .W64 (heldS.eval env) (BitVec.ofNat 64 18446744073709551615))
      (rate63.eval env) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
  rw [hr, hz, hsub, shl1_nat hρ, shr_pow_nat hρ (Nat.sub_le ρ b), held_eval h22 h38 hρ hb, hm1, hbit]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, add_nat, Nat.add_zero, Nat.sub_sub_self hb]

omit [Kraken.Labels] in
/-- `x >> 32 == 0` on a value below `2^64`: below `2^32`. -/
theorem shr32_eq_zero {n : Nat} (hn : n < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) =
      decide (n < 2 ^ 32) := by
  have := shr_or_eq_zero (n := n) (w := n) hn hn
  rw [show BinOp.apply .or .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n) = BitVec.ofNat 64 n by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.or_self]] at this
  simpa only [and_self] using this

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat}

/-- **From `cP`**: the size checks' stops, and `malloc` of the window's bytes to `cM` with `PM` (`Sr + 8 ≤ S`
bytes of stack for `malloc`). -/
theorem cP_step (hp : Placed code k) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cP (PP rt σ0 T pool wp cell sc lanes m0) g st) :
    Eventually (step1 Host.exe) (fun s => (∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cM
      (PM rt σ0 T pool wp cell sc lanes m0) g' s) ∨ AtStop s) st := by
  obtain ⟨hLρ, h57, hρ1, hrw8, hrw64, -, h22⟩ := plan_vals h
  obtain ⟨⟨⟨hdf, hG, σ, hrt, np, up, ups, ev, tb, hbk, hnk, hap⟩, v34⟩, v44, hfl⟩ := hA.p
  have hS8 : 8 ≤ S := by omega
  have v33 : g 33 = BitVec.ofNat 64 (rwOf m0) := hG.2.2.2
  have v22 : g 22 = BitVec.ofNat 64 (proveCommitLoc.rate m0) := (hG.1 22 (by omega) (by omega)).trans h22
  obtain ⟨b, hb1, v38⟩ : ∃ b, b ≤ 1 ∧ g 38 = BitVec.ofNat 64 b :=
    hfl.elim (fun e => ⟨0, by omega, e⟩) fun e => ⟨1, Nat.le_refl _, e.1⟩
  have hb38 : (g 38).toNat = b := by rw [v38, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hW : wordsS.eval (cP.envAt k g st.data) = BitVec.ofNat 64 (winWords m0 b) := by
    rw [words_eval (L := logRowsOf m0) v34 v33 v22 v38 (by omega) (by omega), hLρ]
    rfl
  have hW0 : 0 < winWords m0 b := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have hW63 : winWords m0 b ≤ 2 ^ 63 :=
    Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (show codeLogOf m0 - b ≤ 57 by omega)) hrw64)
      (by decide)
  have hrs : cP.rs[0]? = some (17, 2888 + 8) := rfl
  have h0 := Fragment.region0 hA hrs st.data
  obtain ⟨r0, r1, r5, rdi4, rsp4⟩ := wP_regs
  obtain ⟨hok, hcov, hwr⟩ := wP_ok
  have hdead : ∀ {s : MachineState} {c1 c2 c3 : SBool × Bool} {rest : List (SBool × Bool)},
      CondsOk (cP.envAt k g st.data) (c1 :: c2 :: c3 :: (noBytesB, true) :: (chkB, true) :: rest) →
      Eventually (step1 Host.exe) (fun s => (∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cM
        (PM rt σ0 T pool wp cell sc lanes m0) g' s) ∨ AtStop s) s := fun hc =>
    absurd hc.2.2.2.1 (by
      show ¬ noBytesB.eval (cP.envAt k g st.data) = true
      rw [(bytes_ne hW hW0 v44 hW63 hc.2.2.2.2.1).2]
      decide)
  refine At2.walk (cuts := cuts) (jt := jt) hp hA wP ⟨trivial, trivial, trivial, trivial, rfl, trivial, trivial⟩
    ⟨fun s hs => (stop_leaf hp hA rfl hs.1 r0 (by decide) hs.2.2).mono fun _ h => .inr h,
      fun s hs => (stop_leaf hp hA rfl hs.1 r1 (by decide) hs.2.2).mono fun _ h => .inr h,
      fun s hs => hdead hs.2.1, fun s hs => hdead hs.2.1, fun s ⟨hm, hc, hpc⟩ => ?_,
      fun s hs => (stop_leaf hp hA rfl hs.1 r5 (by decide) hs.2.2).mono fun _ h => .inr h, trivial⟩
  -- `malloc` of the window's bytes
  have hle := (bytes_ne hW hW0 v44 hW63 hc.2.1).1
  have hrdi : (reg s.data .rdi).toNat = 8 * winWords m0 b := by
    have := hm.regs _ _ rdi4
    show (s.data.regs.get64 .rdi).toNat = _
    rw [this, bytes_eval hW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show winWords m0 b * 8 < 2 ^ 64 by omega),
      Nat.mul_comm]
  have hrsp := rsp_frag hA hrs hm rsp4
  have hkw : Kept st.data.dmem s.data.dmem := hm.kept_ro hA.wf
  have hk1 : Kept m0.dmem s.data.dmem := hA.kept.trans hkw
  have hRt : RtPre rt S σ0 m0 := h.2.2.2.1
  have hrt1 : RtK rt σ0 T pool wp cell sc m0 σ s.data := RtK.walk h hS8 hA hrs hrt hm (by decide) (by decide) hwr
  have hσ := hrt1.2.2.2.1
  have hpre : RtPre rt Sr σ s.data :=
    Fragment.callee_rtPre hRt hSr hrsp hk1 hrt1.1 hrt1.2.1 hrt1.2.2.1 hσ
  have hs1 := hm.sameOutside_within hA.wf hwr
  have hb1 : BuilderKe σ0 lanes m0 np up ups σ s.data := hbk.same h hS8 hrt hA.kept hkw (fun _ h => h) hs1
    fun a hw => writes_lim h h0 (by decide) (by decide) hw
  have hn1 : NttKe σ0 m0 ev tb σ s.data := hnk.same h hS8 hrt hA.kept hkw (fun _ h => h) hs1
    fun a hw => writes_lim h h0 (by decide) (by decide) hw
  refine (At2.call (Rc := fun a => σ.own a ∨ scratch s.data Sr a ∨ (s.data.dmem.get? a).isNone) hA hm hpc
    (hmal σ) ⟨hpre, by rw [hrdi]; omega, hm.df.trans hdf⟩ rfl hok fun st2 hq => ?_).mono fun _ h => .inl ⟨_, h⟩
  obtain ⟨⟨σ', hpost, hal⟩, hdf2⟩ := hq
  rw [hrdi] at hal
  have hng : NoGift σ σ' s.data := fun p hp => (hpost.2.2.2.2.1 p hp).elim .inl fun h => h.elim .inr False.elim
  have hkl : KeepsLive σ σ' := fun c hc => by
    rcases hal with ⟨-, hl⟩ | ⟨-, -, -, hl⟩ <;> rw [hl]
    · exact hc
    · exact List.mem_cons_of_mem _ hc
  have hWr : ∀ a, (σ.own a ∨ scratch s.data Sr a ∨ False ∨ (s.data.dmem.get? a).isNone) →
      ∀ o n, Writes S m0 o n σ s.data a := fun a hw o n => by
    rcases hw with ho | hs | hg | hu
    · exact .inr (.inl ho)
    · exact .inr (.inr (.inl (Fragment.callee_scratch hRt.1 hSr hrsp hs).1))
    · exact hg.elim
    · exact .inr (.inr (.inr hu))
  have look : ∀ j, j < 42 → gC σM [(.rax, 42)] [] (cP.envAt k g st.data) st2.data j = g j := fun j hj => by
    rw [gC_gok σM [(.rax, 42)] [] (cP.envAt k g st.data) st2.data j (by simp [exOf]; omega)]
    exact gOf_lt (σ := σM) fun q hq => by simp only [σM, List.mem_singleton] at hq; subst hq; omega
  have e43 : gC σM [(.rax, 42)] [] (cP.envAt k g st.data) st2.data 43 = BitVec.ofNat 64 (winWords m0 b) :=
    (gC_gok σM [(.rax, 42)] [] (cP.envAt k g st.data) st2.data 43 (by decide)).trans hW
  have e38 : (gC σM [(.rax, 42)] [] (cP.envAt k g st.data) st2.data 38).toNat = b := by
    rw [look 38 (by omega), hb38]
  refine ⟨call_eff h hSr hA (fun r b n hr i hi => keepF_region hA rfl rfl hr hi) hm hrsp hσ
      (fun a ha => ha.elim) hpost, fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide),
    fun q hq => by simp [cM] at hq, fun q hq => by simp [cM] at hq,
    fun a ha => .inl (covered_all (gC_gok _ _ _ _ st2.data) hcov (ha.resolve_right fun h => h)),
    hdf2, hG.of_low fun j hj => look j (by omega), (look 34 (by omega)).trans v34, ?_, by rw [e38]; exact e43,
    σ', hrt1.post hk1 hpost hng hkl hal.2 (call_notPool h hSr hrt1 hrsp fun a ha => ha.elim) (fun b hb hn p hp => by
      rcases hal with ⟨-, hl⟩ | ⟨-, hH, -, hl⟩
      · rw [hl] at hb
        exact absurd hb hn
      · rw [hl] at hb
        rcases List.mem_cons.mp hb with rfl | hb
        · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hH.2.1 hp
          rcases (hH.2.2 i hi).1 with ho | hu | hf
          · exact .inl ho
          · exact .inr hu
          · exact hf.elim
        · exact absurd hb hn),
    np, up, ups, ev, tb, hb1.same h hS8 hrt1 hk1 hpost.1.2 hkl hpost.2.2.2.1 fun a hw => hWr a hw 1344 328,
    hn1.same h hS8 hrt1 hk1 hpost.1.2 hkl hpost.2.2.2.1 fun a hw => hWr a hw 1712 48, hap, ?_⟩
  · rcases hfl with e | ⟨e, hr⟩
    · exact .inl ((look 38 (by omega)).trans e)
    · exact .inr ⟨(look 38 (by omega)).trans e, hr⟩
  · -- the block: null, or handed out with the window's bytes
    rw [e38]
    show reg st2.data .rax = 0#64 ∨ FreshK σ0 σ' m0 (reg st2.data .rax, 8 * winWords m0 b) st2.data ∧
      (reg st2.data .rax).toNat % 8 = 0 ∧
      (∀ r ∈ tableBlocks m0 ev tb, 0 < r.2 → Apart (reg st2.data .rax) (8 * winWords m0 b) r.1 r.2) ∧
      ∀ r ∈ builderBlocks lanes m0 np up ups, 0 < r.2 → r ≠ (reg st2.data .rax, 8 * winWords m0 b)
    rcases hal with ⟨hz, -⟩ | ⟨-, hH, hali, hl⟩
    · exact .inl hz
    · have hd := hpost.2.2.1.2.1
      unfold LiveDisjoint at hd
      rw [hl, List.pairwise_cons] at hd
      -- the block was not live before `malloc`, the builder's and the table's buffers were
      have hnot : (reg st2.data .rax, 8 * winWords m0 b) ∉ σ.live := fun hin => by
        have := hd.1 _ hin
        unfold Apart at this
        simp only at this
        omega
      exact .inr ⟨freshK_of_fresh (b := (reg st2.data .rax, 8 * winWords m0 b)) hRt.2.2.1 hk1 hσ
        ⟨hH, by rw [hl]; exact List.mem_cons_self, hnot⟩ (by omega), hali 3 (by decide) (show 8 ≤ _ by omega),
        fun r hr hn => hd.1 r (hn1.2 r hr hn).1, fun r hr hn he => hnot (he ▸ (hb1.2.1 r hr hn).1)⟩

/-- **From `cM` to the windows' loop** (`cL`): `handle_error` on a null block, the panics, or the division of the
window's words by `row_words` (32- or 64-bit, exact) to `cL` with `PL`, no window done, `J 0` from the builder
`new` left. -/
theorem cM_step (hp : Placed code k) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hS : 8 ≤ S) {J : JPins → JRel} (hJ : JStart rt σ0 T pool wp cell lanes sc m0 J) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cM (PM rt σ0 T pool wp cell sc lanes m0) g st) :
    Eventually (step1 Host.exe) (fun s => (∃ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) ∧
      ∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cL (PL rt σ0 T pool wp cell sc m0 (J pin)) g' s) ∨
      AtStop s) st := by
  obtain ⟨hLρ, h57, hρ1, hrw8, hrw64, -, h22⟩ := plan_vals h
  obtain ⟨hdf, hG, v34, hfl, v43, σ, hrt, np, up, ups, ev, tb, hbk, hnk, hap, hbuf⟩ := hA.p
  have v33 : g 33 = BitVec.ofNat 64 (rwOf m0) := hG.2.2.2
  have v22 : g 22 = BitVec.ofNat 64 (proveCommitLoc.rate m0) := (hG.1 22 (by omega) (by omega)).trans h22
  obtain ⟨b, hb1, v38⟩ : ∃ b, b ≤ 1 ∧ g 38 = BitVec.ofNat 64 b :=
    hfl.elim (fun e => ⟨0, by omega, e⟩) fun e => ⟨1, Nat.le_refl _, e.1⟩
  have hb38 : (g 38).toNat = b := by rw [v38, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hb38] at v43 hbuf
  have hW0 : 0 < winWords m0 b := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have hW63 : winWords m0 b ≤ 2 ^ 63 :=
    Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (show codeLogOf m0 - b ≤ 57 by omega)) hrw64)
      (by decide)
  have hq : winWords m0 b / rwOf m0 = 2 ^ (codeLogOf m0 - b) := Nat.mul_div_cancel _ (by omega)
  have hr : winWords m0 b % rwOf m0 = 0 := Nat.mul_mod_left _ _
  -- the quotient and the remainder as ghosts 50 and 51
  have hA1 := At2.update (j := 51) (x := BitVec.ofNat 64 0)
    (At2.update (j := 50) (x := BitVec.ofNat 64 (2 ^ (codeLogOf m0 - b))) hA (by decide) (by decide) cM_free.1
      (fun _ => Iff.rfl) (hA.p.of_low fun j hj => setG_ne (by omega))) (by decide) (by decide) cM_free.2
      (fun _ => Iff.rfl) (hA.p.of_low fun j hj => by rw [setG_ne (by omega), setG_ne (by omega)])
  generalize hg1 : setG (setG g 50 (BitVec.ofNat 64 (2 ^ (codeLogOf m0 - b)))) 51 (BitVec.ofNat 64 0) = g1 at hA1
  have elow : ∀ j, j < 50 → g1 j = g j := fun j hj => by rw [← hg1, setG_ne (by omega), setG_ne (by omega)]
  have e50 : g1 50 = BitVec.ofNat 64 (2 ^ (codeLogOf m0 - b)) := by rw [← hg1, setG_ne (by decide), setG_eq]
  have e51 : g1 51 = BitVec.ofNat 64 0 := by rw [← hg1, setG_eq]
  have e33 : g1 33 = BitVec.ofNat 64 (rwOf m0) := (elow 33 (by omega)).trans v33
  have e43 : g1 43 = BitVec.ofNat 64 (winWords m0 b) := (elow 43 (by omega)).trans v43
  have hrs : cM.rs[0]? = some (17, 2888 + 8) := rfl
  have h0 := Fragment.region0 hA1 hrs st.data
  obtain ⟨r0, r1, r2, rax3, rdx3, rdi3, rax4, rdx4, rdi4, r3d, r4d⟩ := wM_regs
  obtain ⟨ok3, cov, ok4⟩ := wMd_ok
  have env34 : (cM.envAt k g1 st.data).vars 34 = BitVec.ofNat 64 (2 ^ logRowsOf m0) := (elow 34 (by omega)).trans v34
  have env22 : (cM.envAt k g1 st.data).vars 22 = BitVec.ofNat 64 (proveCommitLoc.rate m0) :=
    (elow 22 (by omega)).trans v22
  have env38 : (cM.envAt k g1 st.data).vars 38 = BitVec.ofNat 64 b := (elow 38 (by omega)).trans v38
  -- the edge to `cL`, the buffer not null
  have hnext : ∀ {Sy : SState} {s : MachineState}, g 42 ≠ 0#64 →
      Match (cM.envAt k g1 st.data) Sy s.data → s.pc = Host.addrOf (k + cL.i) →
      edgeOk2 σL cM cL 4 Sy limM = true → writesWithin Sy limM = true →
      Eventually (step1 Host.exe) (fun s => (∃ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) ∧
        ∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cL (PL rt σ0 T pool wp cell sc m0 (J pin)) g' s) ∨
        AtStop s) s := by
    intro Sy s h42 hm hpc hok hw
    have hσL : ∀ j, j < 46 → ∀ q ∈ σL, j < q.1 := fun j hj q hq => by
      simp only [σL, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> simp only <;> omega
    have look : ∀ j, j < 46 → gOf σL (cM.envAt k g1 st.data) j = g j := fun j hj => by
      rw [gOf_lt (hσL j hj)]
      exact elow j (by omega)
    have l38 : (gOf σL (cM.envAt k g1 st.data) 38).toNat = b := by rw [look 38 (by omega), hb38]
    have hk := hm.kept_ro hA1.wf
    have hs1 := hm.sameOutside_within hA1.wf hw
    have hfr : FreshK σ0 σ m0 (g 42, 8 * winWords m0 b) st.data := (hbuf.resolve_left h42).1
    have hfr1 := hfr.keep hfr.1 hk
    have hready := h.2.2.2.2.1
    have hla0 := h.2.2.2.1.2.2.1
    have hnk1 : NttKe σ0 m0 ev tb σ s.data := hnk.same h hS hrt hA1.kept hk (fun _ h => h) hs1
      fun a ha => writes_lim h h0 (by decide) (by decide) ha
    have hrt1 := RtK.walk h hS hA1 hrs hrt hm (by decide) (by decide) hw
    have hAL : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cL (fun _ _ => True) _ s :=
      At2.next hA1 hm hpc hok (fresh2_none (by decide)) (fun q hq => by simp [cL] at hq)
        (fun q hq => by simp [cL] at hq)
        (fun a ha => ha.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) cov h)) fun h => h.elim) trivial
    have hps : PinStart rt σ0 T pool wp cell lanes sc m0 ⟨b, np, up, ups, ev, tb, g 42⟩ σ s.data := by
      refine ⟨rtK_dispatch hrt1,
        hA1.kept.trans hk, hbk.same h hS hrt hA1.kept hk (fun _ h => h) hs1
        fun a ha => writes_lim h h0 (by decide) (by decide) ha,
        fun r hr hn => offLines_start h.2.2.2.2.1 (rtK_start h).2.1 (hbk.2.1 r hr hn),
        fun r hr hn o ho hno => ?_, fun o ho hno => ?_, hfr1,
        fun r hr hn => ⟨(hbuf.resolve_left h42).2.2.1 r hr hn, hnk1.2 r hr hn⟩,
        hfl.elim (fun e => .inl (by rw [← hb38, e]; rfl)) fun e => .inr ⟨by rw [← hb38, e.1]; rfl, e.2⟩,
        roKept_of h hS (fragSame_leaf h hA1 hrs (by decide) hm (by decide) hw),
        hrt1.2.2.2.2.2.2.2.2, envTab_cut hAL rfl (by decide)⟩
      · have hrl : r ∈ σ.live := (hbk.2.1 r hr hn).1
        rcases List.mem_cons.mp ho with he | ho
        · subst he
          exact ProverAsm.Runtime.pairwise_of_mem (fun x y h => by unfold Apart at h ⊢; omega) hrt.2.1.2.1 hrl
            (hbuf.resolve_left h42).1.1 ((hbuf.resolve_left h42).2.2.2 r hr hn)
        · exact ProverAsm.Runtime.pairwise_of_mem (fun x y h => by unfold Apart at h ⊢; omega) hrt.2.1.2.1 hrl
            (hnk.2 o ho hno).1 fun he => hap r hr hn (he ▸ ho)
      · rcases List.mem_cons.mp ho with he | ho
        · subst he
          exact (hbuf.resolve_left h42).1.2.2.2.1
        · exact (hnk.2 o ho hno).2.2.2.1
    refine .done _ (.inl ⟨⟨b, np, up, ups, ev, tb, g 42⟩, ⟨σ, s.data, hps⟩, _, At2.next hA1 hm hpc hok (fresh2_none (by decide)) (fun q hq => by simp [cL] at hq)
      (fun q hq => by simp [cL] at hq)
      (fun a ha => ha.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) cov h)) fun h => h.elim) ?_⟩)
    unfold PL
    rw [l38]
    refine ⟨hm.df.trans hdf, hG.of_low fun j hj => look j (by omega), (look 34 (by omega)).trans v34,
      by show _ ∨ _; rw [look 38 (by omega)]; exact hfl, (look 43 (by omega)).trans v43,
      ?_, ?_, ?_, ?_, ?_, σ, sc.lines, ev, tb,
      rtK_dispatch (RtK.walk h hS hA1 hrs hrt hm (by decide) (by decide) hw),
      by rw [look 42 (by omega)]; exact NttKe.lines hready hla0 hnk1 (hbuf.resolve_left h42).2.2.1,
      by rw [look 42 (by omega)]; exact hfr1, by rw [look 42 (by omega)]; exact offLines_start hready hla0 hfr1,
      by rw [look 42 (by omega)]; exact ⟨(hbuf.resolve_left h42).2.1, h42⟩, ?_⟩
    · show winRowsS.eval _ = _
      rw [winRows_eval env34 env22 env38 (by omega) (by omega), hLρ]
    · show UnOp.apply (.zext .W8) .W32 ((cM.envAt k g1 st.data).vars 38) = _
      rw [look 38 (by omega), env38, v38]
      exact zext8_nat (by omega)
    · show onRowsS.eval _ = _
      show BinOp.apply .merge .W8 ((cM.envAt k g1 st.data).vars 34)
        (if (SBool.not (.cmp .ult .W64 (.var 43) (.lit 8388608))).eval (cM.envAt k g1 st.data) = true
          then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
      have hu : (SBool.cmp .ult .W64 (.var 43) (.lit 8388608)).eval (cM.envAt k g1 st.data) =
          decide (winWords m0 b < 8388608) := by
        show CmpOp.apply .ult .W64 (g1 43) (BitVec.ofNat 64 8388608) = _
        rw [e43, ult_nat (by omega) (by decide)]
      have hn : (SBool.not (.cmp .ult .W64 (.var 43) (.lit 8388608))).eval (cM.envAt k g1 st.data) =
          !decide (winWords m0 b < 8388608) := by
        show (!(SBool.cmp .ult .W64 (.var 43) (.lit 8388608)).eval (cM.envAt k g1 st.data)) = _
        rw [hu]
      rw [env34, hn]
      by_cases hc : winWords m0 b < 8388608 <;> simp [hc]
    · show 0 < (winsS.eval _).toNat
      rw [wins_eval env22 env38 (by omega) (by omega), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
      exact Nat.two_pow_pos _
    · show (winsS.eval _).toNat ≤ _
      rw [wins_eval env22 env38 (by omega) (by omega), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
    · show J ⟨b, np, up, ups, ev, tb, g 42⟩ (otherBlocks m0 (gOf σL (cM.envAt k g1 st.data) 42, 8 * winWords m0 b) ev tb)
        (2 ^ b - (winsS.eval _).toNat) σ sc.lines s.data
      rw [wins_eval env22 env38 (by omega) (by omega), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)), Nat.sub_self, look 42 (by omega)]
      exact hJ _ σ _ hps
  have hne : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 42) (.var 42)) (.lit 0)).eval
      (cM.envAt k g1 st.data) = false → g 42 ≠ 0#64 := fun hc he => by
    have h0 : (cM.envAt k g1 st.data).vars 42 = 0#64 := (elow 42 (by omega)).trans he
    simp only [SBool.eval, Sym.eval, h0] at hc
    exact absurd hc (by decide)
  refine At2.walk (cuts := cuts) (jt := jt) hp hA1 wM ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun s hs => (stop_leaf hp hA1 rfl hs.1 r0 (by decide) hs.2.2).mono fun _ h => .inr h,
      fun s hs => (stop_leaf hp hA1 rfl hs.1 r1 (by decide) hs.2.2).mono fun _ h => .inr h,
      fun s hs => (stop_leaf hp hA1 rfl hs.1 r2 (by decide) hs.2.2).mono fun _ h => .inr h,
      fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the 32-bit `div`
    have h42 := hne hc.2.2.2.1
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 3530) at hpc
    subst hpc
    have hc32 : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (g1 43) (BitVec.ofNat 64 32))
        (BitVec.ofNat 64 0) = true := hc.1
    rw [e43, shr32_eq_zero (by omega), decide_eq_true_iff] at hc32
    obtain ⟨hq32, hr32⟩ := div32_apply (winWords m0 b) (rwOf m0) hc32 (by omega)
    have hrax := hm.regs .rax _ rax3
    have hrdx := hm.regs .rdx _ rdx3
    have hrdi := hm.regs .rdi _ rdi3
    change _ = UnOp.apply .trunc .W32 (g1 43) at hrax
    change _ = g1 33 at hrdi
    rw [e43] at hrax
    rw [e33] at hrdi
    refine Eventually.bind (step_div (Or.inl rfl) (r := .rdi) (i := 50) (j := 51) (placed_infix hp code_divM.1) hm
      (by rw [hrdx]; rfl) (by rw [hrdi]; exact low32_ne (by omega) (by omega))
      (by rw [hrax, hrdi, hq32, hq]; exact e50) (by rw [hrax, hrdi, hr32, hr]; exact e51)) fun s' ⟨hps, hms⟩ => ?_
    refine walk_then hp wM3d hA1.wf ⟨trivial, trivial, trivial⟩ (by rw [hps]) hms
      ⟨fun s'' hs => (stop_leaf hp hA1 rfl hs.1 r3d (by decide) hs.2.2).mono fun _ h => .inr h,
        fun s'' ⟨hm', _, hpc'⟩ => hnext h42 hm' hpc' ok3 ?_, trivial⟩
    simp only [edgeOk2, Bool.and_eq_true] at ok3
    exact ok3.1.1.2
  · -- the 64-bit `div`
    have h42 := hne hc.2.2.2.1
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 3525) at hpc
    subst hpc
    obtain ⟨hq64, hr64⟩ := div64_apply (winWords m0 b) (rwOf m0) (by omega) (by omega)
    have hrax := hm.regs .rax _ rax4
    have hrdx := hm.regs .rdx _ rdx4
    have hrdi := hm.regs .rdi _ rdi4
    change _ = g1 43 at hrax
    change _ = g1 33 at hrdi
    rw [e43] at hrax
    rw [e33] at hrdi
    refine Eventually.bind (step_div (Or.inr rfl) (r := .rdi) (i := 50) (j := 51) (placed_infix hp code_divM.2) hm
      (by rw [hrdx]; rfl) (by rw [hrdi]; exact ofNat_ne (by omega) (by omega))
      (by rw [hrax, hrdi, hq64, hq]; exact e50) (by rw [hrax, hrdi, hr64, hr]; exact e51)) fun s' ⟨hps, hms⟩ => ?_
    refine walk_then hp wM4d hA1.wf ⟨trivial, trivial, trivial⟩ (by rw [hps]) hms
      ⟨fun s'' hs => (stop_leaf hp hA1 rfl hs.1 r4d (by decide) hs.2.2).mono fun _ h => .inr h,
        fun s'' ⟨hm', _, hpc'⟩ => hnext h42 hm' hpc' ok4 ?_, trivial⟩
    simp only [edgeOk2, Bool.and_eq_true] at ok4
    exact ok4.1.1.2

end

end

end ProverAsm.Commit.X64.Keep
