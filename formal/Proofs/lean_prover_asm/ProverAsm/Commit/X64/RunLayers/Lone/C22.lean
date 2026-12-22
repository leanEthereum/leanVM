module

public import ProverAsm.Commit.X64.RunLayers.Lone.Head
public import Common.KBits
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.RunLayers.Lone.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure4

/-!
# The lone-layer closure: from `c22`

`w22`'s eleven leaves: six panics (the source's and the block's bounds, the split of the block at
`half · n`), two returns (`half = 0`; `n = 0` on the add path), the row heads `c109` (twiddle
nonzero) and `c239`, both without a source, and the `memcpy` of the source's block (to `c45`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Lone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.RunLayersClosure4 LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-! ## Numbers -/

/-- `x` with its low `k` bits cleared, below `2 ^ (j + k)`. -/
theorem and_low (x j k : Nat) (hx : x < 2 ^ (j + k)) : x &&& ((2 ^ j - 1) <<< k) = x >>> k <<< k := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one]
  by_cases hk : k ≤ i
  · by_cases hj : i < j + k
    · simp [hk, show i - k < j by omega, show k + (i - k) = i by omega]
    · have : x.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hk, this, show ¬i - k < j by omega]
  · simp [hk]

/-- A word and a mask of its bits from `k` to `j + k`, the word below `2 ^ (j + k)`. -/
theorem and_mask_word {x c j k : Nat} (hx : x < 2 ^ (j + k)) (hjk : j + k ≤ 64)
    (hc : c = (2 ^ j - 1) <<< k) :
    BitVec.ofNat 64 c &&& BitVec.ofNat 64 x = BitVec.ofNat 64 (2 ^ k * (x / 2 ^ k)) := by
  have hx' : x < 2 ^ 64 := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hjk)
  have hc' : c < 2 ^ 64 := by
    rw [hc, Nat.shiftLeft_eq]
    have : (2 ^ j - 1) * 2 ^ k < 2 ^ j * 2 ^ k :=
      Nat.mul_lt_mul_of_pos_right (by have := Nat.one_le_two_pow (n := j); omega) (Nat.two_pow_pos k)
    rw [← Nat.pow_add] at this
    exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) hjk)
  have hq : 2 ^ k * (x / 2 ^ k) < 2 ^ 64 := by
    have := Nat.div_mul_le_self x (2 ^ k); rw [Nat.mul_comm]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hc', Nat.mod_eq_of_lt hq, hc, Nat.and_comm,
    and_low x j k hx, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_comm]

theorem shr_word {x s : Nat} (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x >>> s = BitVec.ofNat 64 (x / 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]

/-- `n mod 4`, as the code computes it at 32 bits. -/
theorem mod4_32 (x : Nat) : BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 x))
    (BitVec.ofNat 64 3) = BitVec.ofNat 64 (x % 4) := by
  have h3 : ∀ y : Nat, y &&& 3 = y % 4 := fun y => Nat.and_two_pow_sub_one_eq_mod y 2
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, UnOp.apply, low, ext, Width.bits, h3]
  omega

/-- `8 · (n mod 4)`, as the code computes it at 32 bits. -/
theorem mod4_32_mul (x : Nat) : UnOp.apply .trunc .W32 (BinOp.apply .mul .W64
    (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 x)) (BitVec.ofNat 64 3))
    (BitVec.ofNat 64 8)) = BitVec.ofNat 64 (8 * (x % 4)) := by
  rw [mod4_32]
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, UnOp.apply, low, ext, Width.bits]
  omega


/-- `wordOf` reads only the word's bytes, wherever they are. -/
theorem wordOf_shift {d d' : DataMem} {p p' : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    wordOf d' p' n = wordOf d p n := by
  unfold wordOf
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [h i (List.mem_range.mp hi)]

theorem shl64 (x : BitVec 64) (s : Nat) (hs : s < 64) :
    BinOp.apply .shl .W64 x (BitVec.ofNat 64 s) = x <<< s := by
  have h8 : (BitVec.setWidth Width.W8.bits (BitVec.ofNat 64 s)).toNat = s := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
    rw [Nat.mod_eq_of_lt (by omega : s < 2 ^ 64), Nat.mod_eq_of_lt (by omega : s < 2 ^ 8)]
  have h63 : s &&& 63 = s := by
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  simp only [BinOp.apply, low, ext, shiftCount, shiftMask, BitVec.setWidth_eq]
  rw [h8, h63]

theorem shl_word {x s : Nat} (hx : 2 ^ s * x < 2 ^ 64) :
    BitVec.ofNat 64 x <<< s = BitVec.ofNat 64 (2 ^ s * x) := by
  apply BitVec.eq_of_toNat_eq
  have : x < 2 ^ 64 := by
    have := Nat.le_mul_of_pos_left x (Nat.two_pow_pos s); omega
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this,
    Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt hx]

/-- The source's facts, when there is one. -/
theorem src_some [Host] {S : Nat} {a : LoneArgs} {m0 : MachineData} (h : LonePre S a m0)
    {p : BitVec 64} {len : Nat} (hs : a.src = some (p, len)) :
    p ≠ 0 ∧ len = a.bufLen ∧ Mapped m0.dmem (p + BitVec.ofNat 64 (8 * a.start)) (8 * a.be) ∧
      OffStackL m0 S (p + BitVec.ofNat 64 (8 * a.start)) (8 * a.be) ∧
      Apart (p + BitVec.ofNat 64 (8 * a.start)) (8 * a.be) a.blk (8 * a.be) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hm⟩ := h
  rw [hs] at hm
  exact hm

/-- The twiddle is zero when its word is. -/
theorem tw_eq_zero {t : K} (h : t.lane.toBitVec = 0) : t = 0 := K.ext (h.trans rfl)

/-- The closure's numbers: the block's words, `n · half` of them a half. -/
theorem nums (a : LoneArgs) {S : Nat} {m0 : MachineData} [Host] (h : LonePre S a m0) :
    a.be = 2 * (a.n * a.half) ∧ a.b * a.be + a.be ≤ a.bufLen ∧ 8 * a.bufLen < 2 ^ 64 ∧ a.b < 2 ^ 64 :=
  by
  obtain ⟨hN, hlN, hlt, -, -, -, -, hb, hl⟩ := pre_nums h
  have hlt' : 2 ^ a.layer ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨by unfold LoneArgs.be; rw [Nat.mul_assoc, Nat.mul_comm a.half], by
    rw [Nat.add_mul, Nat.one_mul] at hb; exact hb, hl, by omega⟩

end

sym_walk w22 := run code (jumpTable code) cuts c22.i c22.S

@[expose] public section

/-! ## The edges -/

/-- The block, as `c22`'s leaves compute it: `bufPtr + 8 · b · block_elems`. -/
def blkS : Sym := .bin .add .W64 (.load 1 40 8) (.bin .mul .W64 (.bin .mul .W64 (.var 4) (.load 7 0 8)) (.lit 8))

/-- `n · half`. -/
def nhS : Sym := .bin .mul .W64 (.load 10 0 8) (.load 9 0 8)

/-- The block's bottom half. -/
def botS (blk : Sym) : Sym := .bin .add .W64 blk (.bin .mul .W64 nhS (.lit 8))

/-- `n mod 4` at 32 bits. -/
def mod4S : Sym := .bin .and .W32 (.un .trunc .W32 (.load 10 0 8)) (.lit 3)

/-- The edge into the mul loop's head, the block `blk`. -/
def σMul (blk : Sym) : List (Nat × Sym) :=
  [(30, .lit 0), (31, .load 10 0 8), (32, .load 9 0 8), (33, blk), (37, blk), (38, botS blk),
    (39, .bin .sub .W64 (.load 7 0 8) nhS),
    (40, .bin .shr .W64 (.bin .add .W64 (.load 10 0 8) (.lit 4)) (.lit 2)),
    (41, .bin .shr .W64 (.load 10 0 8) (.lit 2)), (42, nhS),
    (43, .bin .and .W64 (.lit 1152921504606846972) (.load 10 0 8)), (44, mod4S),
    (45, .un .trunc .W32 (.bin .mul .W64 mod4S (.lit 8))), (46, .bin .mul .W64 (.load 10 0 8) (.lit 8)),
    (47, botS blk)]

/-- The edge into the add loop's head, the block `blk`. -/
def σAdd (blk : Sym) : List (Nat × Sym) :=
  [(30, .lit 0), (31, .load 10 0 8), (32, .load 9 0 8), (37, .bin .add .W64 (.lit 96) blk), (38, blk),
    (39, .bin .mul .W64 nhS (.lit 8)), (40, .bin .and .W64 (.load 10 0 8) (.lit 18446744073709551600)),
    (41, .bin .and .W64 (.load 10 0 8) (.lit 18446744073709551612)),
    (42, .bin .sub .W64 (.load 7 0 8) nhS), (43, nhS), (46, .bin .mul .W64 (.load 10 0 8) (.lit 8))]

/-- The edge to `c45`, after `memcpy`: the block's first word, the buffer's length, `&block_elems`. -/
def σ45 : List (Nat × Sym) :=
  [(34, .bin .mul .W64 (.var 4) (.load 7 0 8)), (35, .load 1 48 8), (36, .load 1 24 8)]

theorem e22_109 : edgeOkF 18 (σMul blkS) c22 c109 13 w22.S6 [(4, 0, 296)] = true := by heavy_decide
theorem e22_239 : edgeOkF 18 (σAdd blkS) c22 c239 13 w22.S5 [(4, 0, 296)] = true := by heavy_decide
theorem c22_109 : (c22.dirty ++ [(4, 0, 296)]).all (covered (σMul blkS) [] c22 c109) = true := by decide
theorem c22_239 : (c22.dirty ++ [(4, 0, 296)]).all (covered (σAdd blkS) [] c22 c239) = true := by decide
theorem e22_45 : callOk2 σ45 [] [] c22 c45 13 w22.S10 [(4, 0, 8)] [] [] = true := by heavy_decide
theorem c22_45 : (c22.dirty ++ [(4, 0, 8)] ++ []).all (covered σ45 (exOf [] []) c22 c45) = true := by
  decide
theorem x22_3 : exitOk 48 c22.toCut w22.S3 (.var 16) [(4, 0, 296)] = true := by heavy_decide
theorem x22_4 : exitOk 48 c22.toCut w22.S4 (.var 16) [(4, 0, 296)] = true := by heavy_decide

/-! ## The loops' numbers from a leaf -/

theorem eval_lit [Kraken.Labels] {E : Env} {n : Nat} : (Sym.lit n).eval E = BitVec.ofNat 64 n := rfl

section
variable [Host] {k S : Nat} {a : LoneArgs} {m0 : MachineData}

/-- **The mul loop's numbers**, from the loads of a cut with `R13`'s regions. -/
theorem mulG_of (h : LonePre S a m0) {E : Env} {blk : Sym} (hhalf : 0 < a.half)
    (h7 : (Sym.load 7 0 8).eval E = BitVec.ofNat 64 a.be)
    (h9 : (Sym.load 9 0 8).eval E = BitVec.ofNat 64 a.half)
    (h10 : (Sym.load 10 0 8).eval E = BitVec.ofNat 64 a.n) (hblk : blk.eval E = a.blk)
    (h29 : E.vars 29 = a.tw.lane.toBitVec) : MulG a (gOf (σMul blk) E) := by
  obtain ⟨hbe, hbl, h8l, -⟩ := nums a h
  have hn : a.n * a.half < 2 ^ 60 := by omega
  have hn1 : a.n ≤ a.n * a.half := Nat.le_mul_of_pos_right _ hhalf
  have enh : nhS.eval E = BitVec.ofNat 64 (a.n * a.half) := by
    show BinOp.apply .mul .W64 ((Sym.load 10 0 8).eval E) ((Sym.load 9 0 8).eval E) = _
    rw [mul64, h10, h9, ← BitVec.ofNat_mul]
  have ebot : (botS blk).eval E = a.blk + BitVec.ofNat 64 (8 * (a.n * a.half)) := by
    show BinOp.apply .add .W64 (blk.eval E) (BinOp.apply .mul .W64 (nhS.eval E) ((Sym.lit 8).eval E)) = _
    rw [add64, mul64, hblk, enh, eval_lit, ← BitVec.ofNat_mul, Nat.mul_comm _ 8]
  refine ⟨h29, h10, h9, hblk, ?_, ?_, ?_, enh, ?_, ?_, ?_, ?_, ebot⟩
  · show BinOp.apply .sub .W64 _ _ = _
    rw [sub64, h7, enh, ofNat_sub (by omega) (by omega)]
    congr 1
    omega
  · show BinOp.apply .shr .W64 (BinOp.apply .add .W64 _ _) (BitVec.ofNat 64 2) = _
    rw [shr64 _ _ (by decide), add64, h10, eval_lit, ← BitVec.ofNat_add, shr_word (by omega)]
    rfl
  · show BinOp.apply .shr .W64 _ (BitVec.ofNat 64 2) = _
    rw [shr64 _ _ (by decide), h10, shr_word (by omega)]
    rfl
  · show BinOp.apply .and .W64 (BitVec.ofNat 64 _) _ = _
    rw [and64, h10, and_mask_word (j := 58) (k := 2) (by omega) (by omega) (by decide)]
    rfl
  · show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 _) (BitVec.ofNat 64 3) = _
    rw [h10, mod4_32]
  · show UnOp.apply .trunc .W32 (BinOp.apply .mul .W64
      (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 _) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 8)) = _
    rw [h10, mod4_32_mul]
  · show BinOp.apply .mul .W64 _ (BitVec.ofNat 64 8) = _
    rw [mul64, h10, ← BitVec.ofNat_mul, Nat.mul_comm]

/-- **The add loop's numbers**, from the loads of a cut with `R13`'s regions. -/
theorem addG_of (h : LonePre S a m0) {E : Env} {blk : Sym} (hhalf : 0 < a.half)
    (h7 : (Sym.load 7 0 8).eval E = BitVec.ofNat 64 a.be)
    (h9 : (Sym.load 9 0 8).eval E = BitVec.ofNat 64 a.half)
    (h10 : (Sym.load 10 0 8).eval E = BitVec.ofNat 64 a.n) : AddG a (gOf (σAdd blk) E) := by
  obtain ⟨hbe, hbl, h8l, -⟩ := nums a h
  have hn : a.n * a.half < 2 ^ 60 := by omega
  have hn1 : a.n ≤ a.n * a.half := Nat.le_mul_of_pos_right _ hhalf
  have enh : nhS.eval E = BitVec.ofNat 64 (a.n * a.half) := by
    show BinOp.apply .mul .W64 ((Sym.load 10 0 8).eval E) ((Sym.load 9 0 8).eval E) = _
    rw [mul64, h10, h9, ← BitVec.ofNat_mul]
  refine ⟨h10, h9, ?_, ?_, ?_, ?_, enh, ?_⟩
  · show BinOp.apply .mul .W64 _ (BitVec.ofNat 64 8) = _
    rw [mul64, enh, ← BitVec.ofNat_mul, Nat.mul_comm]
  · show BinOp.apply .and .W64 _ (BitVec.ofNat 64 _) = _
    rw [and64, h10, BitVec.and_comm, and_mask_word (j := 60) (k := 4) (by omega) (by omega) (by decide)]
    rfl
  · show BinOp.apply .and .W64 _ (BitVec.ofNat 64 _) = _
    rw [and64, h10, BitVec.and_comm, and_mask_word (j := 62) (k := 2) (by omega) (by omega) (by decide)]
    rfl
  · show BinOp.apply .sub .W64 _ _ = _
    rw [sub64, h7, enh, ofNat_sub (by omega) (by omega)]
    congr 1
    omega
  · show BinOp.apply .mul .W64 _ (BitVec.ofNat 64 8) = _
    rw [mul64, h10, ← BitVec.ofNat_mul, Nat.mul_comm]

/-! ## The step -/

omit [Host] in
/-- The ghosts below `29`, kept by an edge that sets only ghosts from `29` on. -/
theorem gOf_low [Kraken.Labels] {E : Env} {j : Nat} (hj : j < 29) :
    ∀ {σ : List (Nat × Sym)}, (∀ q ∈ σ, 29 ≤ q.1) → gOf σ E j = E.vars j
  | [], _ => rfl
  | q :: σ, hσ => by
    have h1 := hσ q List.mem_cons_self
    have ih := gOf_low (E := E) hj (σ := σ) fun q' hq' => hσ q' (List.mem_cons_of_mem _ hq')
    unfold gOf sv at ih ⊢
    simp only [List.lookup, show (j == q.1) = false from beq_false_of_ne (by omega)]
    exact ih

/-- `b`, the block's index, in ghost `4` (RSI at the entry). -/
theorem g4_eq (h : LonePre S a m0) {fsz : Nat} {g : Nat → BitVec 64} (hf : Fixed m0 fsz g) :
    g 4 = BitVec.ofNat 64 a.b := by
  rw [show (4 : Nat) = Reg64.rsi.idx from rfl, hf.regs]
  exact BitVec.eq_of_toNat_eq (by
    rw [← (pre_parts h).2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (NativeRustcX64.reg m0 .rsi).isLt])

/-- No source when its pointer is zero. -/
theorem src_none (h : LonePre S a m0) (hw : (a.src.map (·.1)).getD 0 = 0) : a.src = none := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hs⟩ := h
  revert hs hw
  cases a.src with
  | none => intros; rfl
  | some q => intro hw hs; exact absurd hw hs.1

omit [Host] in
/-- A word is zero, in numbers. -/
theorem ofNat_eq_zero {x : Nat} (hx : x < 2 ^ 64) (h : (BitVec.ofNat 64 x == 0#64) = true) : x = 0 := by
  have := congrArg BitVec.toNat (beq_iff_eq.mp h)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
  exact this

/-- At `c45`, after the source's block is copied: the twiddle (`29`), the block's first word (`34`)
and the buffer's length (`35`); the block the input. -/
def P45 (S : Nat) (a : LoneArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  P11 S a m0 g d ∧ g 29 = a.tw.lane.toBitVec ∧ g 34 = BitVec.ofNat 64 a.start ∧
    g 35 = BitVec.ofNat 64 a.bufLen ∧ a.src ≠ none ∧ Rows a m0.dmem d.dmem 0 0

/-- The cuts `c22`'s walk reaches. -/
def After22 (k S : Nat) (a : LoneArgs) (m0 : MachineData) (st : MachineState) : Prop :=
  Fin S a m0 st ∨ (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c45 (P45 S a m0) g st) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c109 (P109 S a m0) g st) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c239 (P239 S a m0) g st)

set_option maxHeartbeats 1000000 in
/-- **From `c22`.** -/
theorem c22_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 400 ≤ S)
    (h : LonePre S a m0) (hS : 400 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) c22 (P22B S a m0) g st) :
    Eventually (step1 Host.exe) (After22 k S a m0) st := by
  obtain ⟨⟨⟨hb0, hG⟩, h29⟩, hclean⟩ := hA.p
  have hR := R_of rfl h hA hG
  obtain ⟨hbe, hbl, h8l, hbw⟩ := nums a h
  have hhw : a.half < 2 ^ 64 := (pre_nums h).2.2.2.2.2.1
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  let E := c22.envAt k g st.data
  have hlf := lim_frames (E := E) h hS (by show (c22.regions g)[0]? = _; rw [hR]; rfl)
    (by show (c22.regions g)[4]? = _; rw [hR]; rfl)
  have V := vals13 (B := c22.toCut) (ret := (Host.addrOf (k + c22.ret)).toBitVec) h hR hb0
  have V7 : (Sym.load 7 0 8).eval E = BitVec.ofNat 64 a.be := V.1
  have V9 : (Sym.load 9 0 8).eval E = BitVec.ofNat 64 a.half := V.2.1
  have V10 : (Sym.load 10 0 8).eval E = BitVec.ofNat 64 a.n := V.2.2.1
  have V8 : (Sym.load 8 0 8).eval E = (a.src.map (·.1)).getD 0 := V.2.2.2.1
  have V40 : (Sym.load 1 40 8).eval E = a.bufPtr := V.2.2.2.2.2.1
  have h4 := g4_eq h hA.fixed
  have eblk : blkS.eval E = a.blk := by
    show BinOp.apply .add .W64 ((Sym.load 1 40 8).eval E) (BinOp.apply .mul .W64
      (BinOp.apply .mul .W64 (g 4) ((Sym.load 7 0 8).eval E)) ((Sym.lit 8).eval E)) = a.blk
    rw [add64, mul64, mul64, V40, V7, h4, eval_lit, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul,
      LoneArgs.blk, LoneArgs.start, Nat.mul_comm _ 8]
  have hstop : ∀ {i ret : Nat} {cs : List (SBool × Bool)} {S' : SState} {l : Label},
      run code (jumpTable code) [] i (pcut i ret).S = some [⟨cs, S', .call l ret⟩] →
      l ∈ stopEntries → ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      st'.pc = Host.addrOf (k + i) → Sy.reg .rsp = some (.ptr 4 8) →
      Eventually (step1 Host.exe) (After22 k S a m0) st' := fun hw hl _ _ hm hpc hrsp =>
    (stop_fin hp hA hR hm hw hl hpc hrsp).mono fun _ h => .inl h
  have hrows : ∀ {st' : MachineState}, a.src = none →
      (∀ i < 8 * a.be, st'.data.dmem.get? (a.blk + BitVec.ofNat 64 i) =
        st.data.dmem.get? (a.blk + BitVec.ofNat 64 i)) → Rows a m0.dmem st'.data.dmem 0 0 :=
    fun hs hsame => Rows.init fun r hr l hl => by
      rw [inAt_none hs, blkAt_congr hsame hr hl, blkAt_congr hclean hr hl]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w22
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, rfl,
      trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => hstop wP345 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP345 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP355 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, _, hpc⟩ => hstop wP350 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP350 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP360 (by simp [stopEntries]) hm hpc (by decide),
    fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `half = 0`: the return
    have hc0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 9 0 8).eval E)
        ((Sym.load 9 0 8).eval E)) (BitVec.ofNat 64 0) = true := hc.1
    rw [eq64, and64, V9, BitVec.and_self] at hc0
    exact .done _ (.inl (ret_fin hA hb0 hm hpc x22_3 (hlf _ (by decide))
      (Rows.of_empty (.inl (ofNat_eq_zero hhw hc0)))))
  · -- `n = 0` on the add path: the return
    have hc0 : CmpOp.apply .eq .W64 ((Sym.load 10 0 8).eval E) (BitVec.ofNat 64 0) = true := hc.1
    rw [eq64, V10] at hc0
    exact .done _ (.inl (ret_fin hA hb0 hm hpc x22_4 (hlf _ (by decide))
      (Rows.of_empty (.inr (ofNat_eq_zero hnw hc0)))))
  · -- the add loop's head
    obtain ⟨hcn, hctw, hch, -, -, -, hcs, -⟩ := hc
    have hn0 : CmpOp.apply .eq .W64 ((Sym.load 10 0 8).eval E) (BitVec.ofNat 64 0) = false := hcn
    have htw0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.vars 29) (E.vars 29))
        (BitVec.ofNat 64 0) = true := hctw
    have hh0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 9 0 8).eval E)
        ((Sym.load 9 0 8).eval E)) (BitVec.ofNat 64 0) = false := hch
    have hs0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 8 0 8).eval E)
        ((Sym.load 8 0 8).eval E)) (BitVec.ofNat 64 0) = true := hcs
    rw [eq64, V10] at hn0
    rw [eq64, and64, BitVec.and_self] at htw0
    rw [eq64, and64, V9, BitVec.and_self] at hh0
    rw [eq64, and64, V8, BitVec.and_self] at hs0
    have hhalf : 0 < a.half := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hh0; exact absurd hh0 (by decide)
    have hn : 0 < a.n := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hn0; exact absurd hn0 (by decide)
    have hsrc := src_none h (beq_iff_eq.mp hs0)
    have htw : a.tw = 0 := tw_eq_zero (by
      rw [← h29]
      exact beq_iff_eq.mp htw0)
    refine .done _ (.inr (.inr (.inr (to_head h hS hA hR hb0 hG hm hpc e22_239 (by decide) c22_239 rfl
      rfl rfl (fun j hj => gOf_low hj (by decide)) fun hb' hsame => ?_))))
    refine ⟨⟨hb', G11_of hG fun j hj => gOf_low hj (by decide)⟩, addG_of h hhalf V7 V9 V10, htw, hn,
      0, hhalf, ⟨rfl, ?_, ?_⟩, hrows hsrc hsame⟩
    · show blkS.eval E = _
      rw [eblk, Nat.zero_mul, Nat.mul_zero]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 ((Sym.lit 96).eval E) (blkS.eval E) = blkS.eval E + 96#64
      rw [add64, BitVec.add_comm]
      rfl
  · -- the mul loop's head
    obtain ⟨hctw, hch, -, -, -, hcs, -⟩ := hc
    have htw0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.vars 29) (E.vars 29))
        (BitVec.ofNat 64 0) = false := hctw
    have hh0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 9 0 8).eval E)
        ((Sym.load 9 0 8).eval E)) (BitVec.ofNat 64 0) = false := hch
    have hs0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 8 0 8).eval E)
        ((Sym.load 8 0 8).eval E)) (BitVec.ofNat 64 0) = true := hcs
    rw [eq64, and64, BitVec.and_self] at htw0
    rw [eq64, and64, V9, BitVec.and_self] at hh0
    rw [eq64, and64, V8, BitVec.and_self] at hs0
    have hhalf : 0 < a.half := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hh0; exact absurd hh0 (by decide)
    have hsrc := src_none h (beq_iff_eq.mp hs0)
    have htw : a.tw ≠ 0 := fun h0 => by
      rw [show E.vars 29 = g 29 from rfl, h29, h0] at htw0
      exact absurd htw0 (by decide)
    refine .done _ (.inr (.inr (.inl (to_head h hS hA hR hb0 hG hm hpc e22_109 (by decide) c22_109 rfl
      rfl rfl (fun j hj => gOf_low hj (by decide)) fun hb' hsame => ?_))))
    refine ⟨⟨hb', G11_of hG fun j hj => gOf_low hj (by decide)⟩,
      mulG_of h hhalf V7 V9 V10 eblk h29, htw, 0, hhalf, ⟨rfl, ?_, ?_⟩, hrows hsrc hsame⟩
    · show blkS.eval E = _
      rw [eblk, Nat.zero_mul, Nat.mul_zero]
      exact (BitVec.add_zero _).symm
    · exact ((mulG_of h hhalf V7 V9 V10 eblk h29).2.2.2.2.2.2.2.2.2.2.2.2).trans (by
        rw [Nat.add_zero, Nat.mul_comm a.half])
  · -- the source's block copied
    obtain ⟨hcl, -, -, hcs, -⟩ := hc
    have hs0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 8 0 8).eval E)
        ((Sym.load 8 0 8).eval E)) (BitVec.ofNat 64 0) = false := hcs
    rw [eq64, and64, V8, BitVec.and_self] at hs0
    obtain ⟨p, len, hsrc⟩ : ∃ p len, a.src = some (p, len) := by
      cases hq : a.src with
      | none => rw [hq] at hs0; exact absurd hs0 (by decide)
      | some q => exact ⟨q.1, q.2, rfl⟩
    have hsp : (a.src.map (·.1)).getD 0 = p := by rw [hsrc]; rfl
    obtain ⟨-, -, hsm, hso, hsap⟩ := src_some h hsrc
    obtain ⟨hS0, hS1⟩ := stack_facts h
    obtain ⟨-, -, -, -, -, -, -, -, hbm, hbo⟩ := pre_parts h
    have hnwb := blk_nw h
    have hg := frame_geom 296 (m0 := m0) (by omega)
    rw [offStack_iff hS0] at hbo hso
    unfold Apart at hsap
    have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hb1 : LoneBase S a m0 st1.data := base_step (lim := [(4, 0, 8)]) hb0 rfl rfl hA.wf hm
      (by heavy_decide) fun x hx => .inr (scr_of_inLim h hS
        (by show (c22.regions g)[0]? = _; rw [hR]; rfl)
        (.inl (by show (c22.regions g)[4]? = _; rw [hR]; rfl)) (by decide) hx)
    have hrsp1 : rspOf st1.data = fBase 296 m0 := by
      rw [rspOf, hm.regs .rsp (.ptr 4 0) rfl]
      show E.base 4 + BitVec.ofInt 64 0 = _
      rw [show E.base 4 = fBase 296 m0 from (base_of hR 4).trans rfl]
      exact BitVec.add_zero _
    have hrdi1 : NativeRustcX64.reg st1.data .rdi = a.blk := by
      rw [NativeRustcX64.reg, hm.regs .rdi blkS rfl, eblk]
    have hsrcS : (BinOp.apply .add .W64 ((Sym.load 8 0 8).eval E) (BinOp.apply .mul .W64
        (BinOp.apply .mul .W64 (E.vars 4) ((Sym.load 7 0 8).eval E)) ((Sym.lit 8).eval E))) =
        p + BitVec.ofNat 64 (8 * a.start) := by
      rw [add64, mul64, mul64, V8, hsp, show E.vars 4 = g 4 from rfl, h4, V7, eval_lit,
        ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, LoneArgs.start, Nat.mul_comm _ 8]
    have hrsi1 : NativeRustcX64.reg st1.data .rsi = p + BitVec.ofNat 64 (8 * a.start) := by
      rw [NativeRustcX64.reg, hm.regs .rsi _ rfl]
      exact hsrcS
    have hrdx1 : (NativeRustcX64.reg st1.data .rdx).toNat = 8 * a.be := by
      rw [NativeRustcX64.reg, hm.regs .rdx (.bin .shl .W64 (.load 7 0 8) (.lit 3)) rfl]
      show (BinOp.apply .shl .W64 ((Sym.load 7 0 8).eval E) ((Sym.lit 3).eval E)).toNat = _
      rw [eval_lit, shl64 _ _ (by decide), V7, shl_word (by omega), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      rfl
    have hPc : MemcpyPre st1.data ∧ StackOk st1.data Sm ∧ st1.data.df = false := by
      refine ⟨?_, stackOk_call h hS hrsp1 hk1 (by omega), hb1.1⟩
      have hst := stackOk_call h hS hrsp1 hk1 (n := 0) (by omega)
      simp only [MemcpyPre, hrdi1, hrsi1, hrdx1, hrsp1]
      refine ⟨hst, fun i hi => hk1 _ (hbm i hi), fun i hi => hk1 _ (hsm i hi), hnwb, hso.1, ?_, ?_⟩ <;>
        unfold Apart <;> omega
    refine Eventually.mono (hA.call (B := c45) hm hpc hmc hPc rfl (σ := σ45) (res := []) (resM := [])
      (p := 13) (lim := [(4, 0, 8)]) (clim := []) (cp := [])
      (Rc := fun x => scratch st1.data Sm x ∨ InRange a.blk (8 * a.be) x) e22_45
      fun st2 hq => ?_) fun s hs => .inr (.inl ⟨_, hs⟩)
    obtain ⟨⟨⟨d, ⟨-, hby, hsa, hsv⟩, hsd⟩, hkept⟩, hdf2⟩ := hq
    dsimp only at hby hsa
    rw [hrdi1, hrsi1, hrdx1] at hby
    rw [hrdi1, hrdx1] at hsa
    let g2 := gC σ45 [] [] E st2.data
    have hlow2 : ∀ j < 29, g2 j = g j := fun j hj => gOf_low hj (by decide)
    have hG2 := G11_of hG hlow2
    have hR2 : c45.regions g2 = R13 a m0 :=
      rs13_R rfl ((hlow2 17 (by omega)).trans hA.fixed.base_eq)
        ((hlow2 5 (by omega)).trans ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1)) hG2
    have hout : ∀ x, scratch st1.data Sm x → Out 296 S m0 x := fun x hx =>
      scratch_out h hS hrsp1 (by omega) hx
    have hb2 : LoneBase S a m0 st2.data := ⟨hdf2, (hb1.2.trans (hsa.trans hsd)).mono fun x hx =>
      hx.elim id fun hx => hx.elim .inl fun hx => .inr (scratch_call h hS hrsp1 (by omega) hx)⟩
    have hnscr : ∀ j < 8 * a.be, ¬scratch st1.data Sm (a.blk + BitVec.ofNat 64 j) := fun j hj hx => by
      have := hout _ hx
      rw [out_iff hS0 hS, toNat_add_ofNat _ _ (by omega)] at this
      omega
    have hcopy : ∀ j < 8 * a.be, st2.data.dmem.get? (a.blk + BitVec.ofNat 64 j) =
        m0.dmem.get? (p + BitVec.ofNat 64 (8 * a.start) + BitVec.ofNat 64 j) := fun j hj => by
      have hx : (p + BitVec.ofNat 64 (8 * a.start) + BitVec.ofNat 64 j).toNat =
          (p + BitVec.ofNat 64 (8 * a.start)).toNat + j := toNat_add_ofNat _ _ (by omega)
      rw [hsd _ (hnscr j hj), hby j (by simp [NativeRustcX64.bytesOf]; omega)]
      simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
      have hsome := hk1 _ (hsm j hj)
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
      rw [hv, Option.getD_some, ← hv]
      exact hb1.2 _ fun hr => hr.elim (fun hr => by rw [inRange_iff hnwb] at hr; omega)
        fun hr => by rw [scratch_iff hS0] at hr; omega
    refine ⟨⟨(hsa.trans hsd).mono fun x hx => .inr (.inl hx.symm),
      fun x hx => hx.elim (fun h => .inl (.inl (hout x h))) (fun h => .inl (.inr h)),
      fun r b n hr i hi hx => R13_outB h hS (by rw [← hR]; exact hr) hi
        (hx.elim (fun h => .inl (hout _ h)) .inr), hkept, fun r hr => hsv.1 r hr⟩,
      (fun c hc => by cases hc), fresh2_none (by decide), ?_,
      bnds_ok h hS (base_of hR2 4) (base_of hR2 3),
      (fun x hx => hx.elim (fun hx => .inl (covered_all (gC_gok _ _ _ _ _) c22_45 hx))
        (fun hx => .inr (.inl hx))),
      ⟨hb2, hG2⟩, h29, ?_, V.2.2.2.2.2.2, (by rw [hsrc]; exact Option.some_ne_none _),
      Rows.init fun r hr l hl => ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact cellAl_ok h (fun r _ => by rw [hR2]) hb2 q hq
      · simp only [List.mem_singleton] at hq
        subst hq
        show (Sym.load 1 24 8).eval E = (c45.envAt k g2 st2.data).base 7 + BitVec.ofInt 64 0
        rw [show (Sym.load 1 24 8).eval E = a.pBe from V.2.2.2.2.1,
          show (c45.envAt k g2 st2.data).base 7 = a.pBe from (base_of hR2 7).trans rfl]
        exact (BitVec.add_zero _).symm
    · show BinOp.apply .mul .W64 (g 4) ((Sym.load 7 0 8).eval E) = _
      rw [mul64, h4, V7, ← BitVec.ofNat_mul]
      rfl
    · have hw := word_in a hr hl
      unfold blkAt inAt kAt LoneArgs.inPtr
      rw [hsrc, Option.map_some, Option.getD_some,
        wordOf_shift (d := m0.dmem) (p := p + BitVec.ofNat 64 (8 * a.start) +
          BitVec.ofNat 64 (8 * (r * a.n + l))) fun i hi => by
          rw [addr_add, hcopy _ (by omega)]; simp only [addr_add, Nat.add_assoc]]
      rw [addr_add, show 8 * a.start + 8 * (r * a.n + l) = 8 * (a.start + r * a.n + l) by omega]

end

end

end ProverAsm.Commit.X64.RunLayers.Lone
