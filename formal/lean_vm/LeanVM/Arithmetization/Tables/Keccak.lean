/-
  LeanVM.Arithmetization.Tables.Keccak

  The `KECCAK` table: one Clean component per row, sound and complete for the relation the row
  refines, its bindings to an image together with `execute` of the instruction it names, under
  the named assumption that the Keccak reduction proves the permutation on the row's lanes.
-/

module

public import LeanVM.Arithmetization.Tables.Basic
import LeanVM.Arithmetization.ReqLawful
public import LeanVM.Arithmetization.Bytecode
public import LeanVM.Semantics.KeccakCells
public import Statement.Prover.Witness
public import Clean.Circuit.Formal
public import Clean.Utils.Tactics.CircuitProofStart
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
public import LeanVM.Arithmetization.Channels
import LeanVM.GetElemDecide
import LeanVM.Parameters.Field

@[expose] public section

/-!
# The `KECCAK` table

At Clean pin `b41c196b`. The columns are `keccak_columns` (`crates/verifier/src/layout.rs`;
`crates/lean_vm_core/src/tables.rs`, `keccakt`) and the flushes `flushes_keccak` (`layout.rs`;
`tables.rs`), matching specification §7.6 (`doc/leanvm/body/07-instruction-tables.tex`). The
permutation is proved by the Keccak reduction (`verify_keccak`) on the input lanes committed to
`q_keccak` and the output words the table's claims hand it; the table's constraints make its
fourteen flags bits.

**The row** `KeccakRow` is the column list: `pc, fp`; the operands `o_m₀, …, o_m₃` (`om`),
`o_tail, o_b8, o_cap, o_out`; the fourteen flags, in the order of their bits in the bytecode
(`KeccakMode.flags`): the layouts `odd_in, odd_out`, the output flags `out_two, out_all`, place
mode `read_out`, the window flags `win_0 … win_14` (`win`), the padding flag `pad`; the read limb
holding no lane (`free`); the 25 input lanes (`lin`), the 25 output lanes (`lout`) and the 54
pieces of the output's six values (`pieces`); one memory count per cell, the thirteen read then the
thirteen written or cancelled (`cnt`); the bytecode count `r_bc`. A cell's limb holding lane `a`
in the even layout and `b` in the odd one is `a + flag·a + flag·b` (`layout_limb`, `layout.rs`):
`a` at `flag = 0`, `b` at `flag = 1`; a cell is exactly its two limbs.

**The flags.** The bytecode read carries them as one word, `Σ_k g^k f_k` (`KeccakRow.flagWord`),
and the constraints `f_k·(f_k + 1)` make each a bit; a word of bits is the number whose binary
digits they are (`flagSum_ofBits`), so the pulled entry's decoding, a mode's flag word
(`keccakMode?`), pins every flag to the mode's (`keccakFlags_of_word`).

**The modes.** In place mode (`read_out = 1`, the even layout) a read limb holding lane `e` adds
`read_out·(in_e + out_e)`: the cells read hold the output lanes. Under the window flag `win_{2k}`
(the even layout) written limb `t` of value `v`'s pair adds `win_{2k}·(out_e + w)`, `w` the
window's limb of the pieces and, under `pad`, the padding byte (`pieceCells`): the pairs written
hold the windows. The written limbs are one definition over the windows and pieces
(`writeLimbC`), the circuit's expressions and the row's values alike (`eval_writeLimbC`). What the
row binds the image's cells to in a mode is `KeccakRow.readCells` and `KeccakRow.writtenCells`
(`readCells_eq`, `writtenCells_eq`, from the circuit's limbs `readLo`, …, `writeHi`).

**The output cells.** Output cell `0` is a read (`memRead`); cell `1` is a read gated by
`out_two` and cells `2..13` reads gated by `out_all` (`memReadIf`, the Rust's `memory_coords_if`):
the push's counter is `count + flag·count·g + flag·count`, which is `g·count` at `flag = 1`, a
read, and the pull's own `count` at `flag = 0`, where the push and the pull are one tuple and the
pair cancels, touching no cell. A gated pull carries its guarantee at `flag = 1` only.

**The relation.** `KeccakBindings mem r mode` binds the row to an image: the thirteen cells read
hold `r.readCells mode`, the first `mode.cellCount` cells written `r.writtenCells mode`; nothing
binds a cell past them. `KeccakRefines mem r next` says the row's flags are a mode's, the row is
bound in it, and the machine executes `KECCAK` with the row's operands and that mode to `next`;
`KeccakRefines.bindings` reads the flags, the bindings and the successor `(g·pc, fp)` off it, and
`keccak_refines_of` is its converse given `KeccakRelation r` (the output lanes and pieces are those
of Keccak-f[1600] of the input lanes).

**The boundary.** `KeccakRelation r` is the table's `Assumptions` field: the component proves the
flags and the memory binding, and the Keccak reduction discharges the permutation for the composed
system.
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

/-! ## The row -/

/-- The `KECCAK` columns, in the order of `keccak_columns` (`layout.rs`). -/
structure KeccakRow (F : Type) where
  /-- The program counter. -/
  pc : F
  /-- The frame pointer. -/
  fp : F
  /-- The operands `o_m₀, …, o_m₃` of the four addressed cells. -/
  om : Vector F 4
  /-- The operand `o_tail`: four consecutive cells. -/
  otail : F
  /-- The operand `o_b8`. -/
  ob8 : F
  /-- The operand `o_cap`: the four capacity cells. -/
  ocap : F
  /-- The operand `o_out`: the output cells, of which the first one, two or thirteen are
  written. -/
  oout : F
  /-- The layout flag of the cells read (`odd_in`). -/
  oddIn : F
  /-- The layout flag of the cells written (`odd_out`). -/
  oddOut : F
  /-- Whether output cell `1` is written (`out_two`). -/
  outTwo : F
  /-- Whether output cells `2..13` are written (`out_all`). -/
  outAll : F
  /-- Place mode (`read_out`): the cells read hold the output. -/
  readOut : F
  /-- The window flags `win_0, win_2, …, win_14`: flag `k` writes the window at byte `2k`. -/
  win : Vector F 8
  /-- Whether the windows hold the padding byte (`pad`). -/
  pad : F
  /-- The read limb that holds no lane. -/
  free : F
  /-- The input state's lanes. -/
  lin : Vector F 25
  /-- The output state's lanes. -/
  lout : Vector F 25
  /-- The output's 54 pieces, sixteen bits each, nine to a value (`keccakPieceBit`). -/
  pieces : Vector F 54
  /-- The read counts: the thirteen cells read, then the thirteen output cells. -/
  cnt : Vector F 26
  /-- The read count of the bytecode entry at `pc`. -/
  rbc : F
  deriving ProvableStruct

/-- The input lanes of a row. -/
def KeccakRow.inLanes (r : KeccakRow K) : Fin 25 → K := fun l ↦ r.lin[l]

/-- The output lanes of a row. -/
def KeccakRow.outLanes (r : KeccakRow K) : Fin 25 → K := fun l ↦ r.lout[l]

/-- The output pieces of a row. -/
def KeccakRow.pieceWords (r : KeccakRow K) : Fin 54 → K := fun p ↦ r.pieces[p]

/-- The four addressed operands of a row. -/
def KeccakRow.oms (r : KeccakRow K) : Fin 4 → K := fun i ↦ r.om[i]

/-- The fourteen flags of a row, in the order of their bits in the bytecode. -/
def KeccakRow.flags (r : KeccakRow K) : Fin 14 → K :=
  ![r.oddIn, r.oddOut, r.outTwo, r.outAll, r.readOut, r.win[0], r.win[1], r.win[2], r.win[3],
    r.win[4], r.win[5], r.win[6], r.win[7], r.pad]

/-- The flag word of a row, `Σ_k g^k f_k`, as the bytecode read carries it. -/
def KeccakRow.flagWord (r : KeccakRow K) : K :=
  g ^ 0 * r.oddIn + g ^ 1 * r.oddOut + g ^ 2 * r.outTwo + g ^ 3 * r.outAll + g ^ 4 * r.readOut +
    g ^ 5 * r.win[0] + g ^ 6 * r.win[1] + g ^ 7 * r.win[2] + g ^ 8 * r.win[3] +
    g ^ 9 * r.win[4] + g ^ 10 * r.win[5] + g ^ 11 * r.win[6] + g ^ 12 * r.win[7] +
    g ^ 13 * r.pad

/-- The permutation on a row's lanes, as the Keccak reduction proves it: the output lanes and the
output pieces are those of Keccak-f[1600] of the input lanes. The named assumption of the
table. -/
def KeccakRelation (r : KeccakRow K) : Prop :=
  r.outLanes = stateLanes (keccakF1600 (laneState r.inLanes)) ∧
    r.pieceWords = statePieces (keccakF1600 (laneState r.inLanes))

/-! ## The relation -/

/-- The cells a row reads in the mode `mode`: its input lanes in the mode's layout, or in place
mode its output lanes in the even layout, the free limb the column `free`. -/
def KeccakRow.readCells (r : KeccakRow K) : KeccakMode → Fin 13 → E
  | .cells inOdd _ _ | .window inOdd _ _ => laneCells r.inLanes inOdd r.free
  | .place .. => laneCells r.outLanes false r.free

/-- The cells a row writes in the mode `mode`: its output lanes in the mode's layout, the free limb
zero, or the windows of its pieces, cell `8` its output lanes' in the even layout. -/
def KeccakRow.writtenCells (r : KeccakRow K) : KeccakMode → Fin 13 → E
  | .cells _ outOdd _ => laneCells r.outLanes outOdd 0
  | .window _ _ w | .place _ w => pieceCells r.pieceWords w (laneCells r.outLanes false 0 8)

/-- The row's bindings to an image in the mode `mode`: the cells read hold `readCells`, the first
`mode.cellCount` cells written `writtenCells`. -/
structure KeccakBindings {κ : ℕ} (mem : MemoryImage κ) (r : KeccakRow K) (mode : KeccakMode) :
    Prop where
  /-- Cell `c` read holds `r.readCells mode c`. -/
  in_eq : ∀ c : Fin 13, mem.read (r.fp * keccakInputCellOffset r.oms r.otail r.ob8 r.ocap c) =
    some (r.readCells mode c)
  /-- Cell `c` written, `c < mode.cellCount`, holds `r.writtenCells mode c`. -/
  out_eq : ∀ c : Fin 13, c.val < mode.cellCount → mem.read (r.fp * (g ^ c.val * r.oout)) =
    some (r.writtenCells mode c)

/-- The row's flags are the mode's. -/
def KeccakFlags (r : KeccakRow K) (mode : KeccakMode) : Prop :=
  ∀ k : Fin 14, r.flags k = layoutFlagWord (mode.flags.getD k false)

/-- The relation a `KECCAK` row refines: its flags are a mode's, it is bound to the image in that
mode, and from its registers the machine executes the instruction it names to `next`. -/
def KeccakRefines {κ : ℕ} (mem : MemoryImage κ) (r : KeccakRow K) (next : Registers K) : Prop :=
  ∃ mode, KeccakFlags r mode ∧ KeccakBindings mem r mode ∧
    execute mem ⟨r.pc, r.fp⟩ (.keccak r.oms r.otail r.ob8 r.ocap r.oout mode) = some next

/-- `KeccakRefines` gives the flags, the bindings and the successor `(g·pc, fp)`. Not the
permutation on the lanes: a row writing one or two cells binds only those, and the permutation is
the Keccak reduction's (`KeccakRelation`, the table's assumption). -/
theorem KeccakRefines.bindings {κ : ℕ} {mem : MemoryImage κ} {r : KeccakRow K}
    {next : Registers K} (h : KeccakRefines mem r next) :
    (∃ mode, KeccakFlags r mode ∧ KeccakBindings mem r mode) ∧
      next = Registers.next ⟨r.pc, r.fp⟩ := by
  obtain ⟨mode, hf, hb, hexec⟩ := h
  obtain ⟨-, -, -, -, -, hnext⟩ := (execute_keccak_eq_some_iff _ _ _ _ _ _ _ _ _).mp hexec
  exact ⟨⟨mode, hf, hb⟩, hnext⟩

/-- A row bound in a mode writing all thirteen output cells binds every output lane, so
`KeccakRefines` gives the permutation on its lanes; a row writing one or two cells does not, and
there the permutation is the Keccak reduction's alone. -/
theorem KeccakRefines.lanes_of_all {κ : ℕ} {mem : MemoryImage κ} {r : KeccakRow K}
    {next : Registers K} {inOdd outOdd : Bool} (hb : KeccakBindings mem r (.cells inOdd outOdd .all))
    (hexec : execute mem ⟨r.pc, r.fp⟩
      (.keccak r.oms r.otail r.ob8 r.ocap r.oout (.cells inOdd outOdd .all)) = some next) :
    r.outLanes = stateLanes (keccakF1600 (laneState r.inLanes)) := by
  obtain ⟨input, output, hin, hout, hcells, -⟩ :=
    (execute_keccak_eq_some_iff _ _ _ _ _ _ _ _ _).mp hexec
  have hinput : input = laneCells r.inLanes inOdd r.free := by
    funext c; exact Option.some.inj ((hin c).symm.trans (hb.in_eq c))
  have houtput : output = laneCells r.outLanes outOdd 0 := by
    funext c; exact Option.some.inj ((hout c c.isLt).symm.trans (hb.out_eq c c.isLt))
  have h3 : laneCells r.outLanes outOdd 0 =
      laneCells (stateLanes (keccakF1600 (laneState r.inLanes))) outOdd 0 := by
    funext c
    have := hcells c c.isLt
    rw [hinput, houtput] at this
    rw [this]
    simp only [keccakWrittenCells]
    rw [stateOfCells_laneCells, cellsOfState_eq_laneCells]
  exact laneCells_eq_iff.mp h3

/-- **A bound row whose lanes permute refines `KECCAK`**, to the successor `(g·pc, fp)`. -/
theorem keccak_refines_of {κ : ℕ} {mem : MemoryImage κ} {r : KeccakRow K}
    (hb : ∃ mode, KeccakFlags r mode ∧ KeccakBindings mem r mode) (hrel : KeccakRelation r) :
    KeccakRefines mem r (Registers.next ⟨r.pc, r.fp⟩) := by
  obtain ⟨mode, hf, hb⟩ := hb
  refine ⟨mode, hf, hb, (execute_keccak_eq_some_iff _ _ _ _ _ _ _ _ _).mpr
    ⟨r.readCells mode, r.writtenCells mode, hb.in_eq, hb.out_eq, fun c _ ↦ ?_, rfl⟩⟩
  obtain ⟨hl, hp⟩ := hrel
  have hS : laneState r.outLanes = keccakF1600 (laneState r.inLanes) := by
    rw [hl, laneState_stateLanes]
  cases mode with
  | cells inOdd outOdd outCells =>
    simp only [KeccakRow.readCells, KeccakRow.writtenCells, keccakWrittenCells]
    rw [stateOfCells_laneCells, cellsOfState_eq_laneCells, ← hl]
  | window inOdd wide w =>
    simp only [KeccakRow.readCells, KeccakRow.writtenCells, keccakWrittenCells]
    rw [stateOfCells_laneCells, windowCells_eq_pieceCells, ← hp, cellsOfState_eq_laneCells, ← hl]
  | place wide w =>
    simp only [KeccakRow.readCells, KeccakRow.writtenCells, keccakWrittenCells]
    rw [stateOfCells_laneCells, windowCells_eq_pieceCells, hS, ← hp, cellsOfState_eq_laneCells,
      ← hl]

/-! ## The adapter to the prover data -/

/-- The table's `Spec`: the row refines `KeccakRefines` over the image the prover data names. -/
def KeccakSpec (r : KeccakRow K) (next : Registers K) (data : ProverData K) : Prop :=
  KeccakRefines (imageOf data).2 r next

/-! ## The flags -/

/-- `Σ_{k < n} b_k·2^k`: the number whose binary digits are the bits `b`. -/
def bitsNat (b : ℕ → Bool) (n : ℕ) : ℕ := ((List.range n).map fun k ↦ (b k).toNat * 2 ^ k).sum

theorem bitsNat_succ (b : ℕ → Bool) (n : ℕ) :
    bitsNat b (n + 1) = bitsNat b n + 2 ^ n * (b n).toNat := by
  simp [bitsNat, List.range_succ, Nat.mul_comm]

theorem bitsNat_lt (b : ℕ → Bool) : ∀ n, bitsNat b n < 2 ^ n
  | 0 => by simp [bitsNat]
  | n + 1 => by
    rw [bitsNat_succ, pow_succ]
    have := bitsNat_lt b n
    have : (b n).toNat ≤ 1 := Bool.toNat_le _
    nlinarith

/-- Digit `j < n` of `bitsNat b n` is `b j`. -/
theorem testBit_bitsNat (b : ℕ → Bool) : ∀ n j, j < n → (bitsNat b n).testBit j = b j
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, j, h => by
    rw [bitsNat_succ, add_comm, two_pow_mul_add_eq_xor (bitsNat_lt b n), Nat.testBit_xor,
      Nat.testBit_two_pow_mul]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · rw [testBit_bitsNat b n j h]
      simp [show ¬ (n ≤ j) by omega]
    · rw [Nat.testBit_lt_two_pow (bitsNat_lt b j)]
      cases b j <;> simp

/-- **A sum of flags at the powers of `g` is the word of their bits**, below `x^64`. -/
theorem flagSum_ofBits (b : ℕ → Bool) : ∀ n, n ≤ 64 →
    ((List.range n).map fun k ↦ g ^ k * layoutFlagWord (b k)).sum = K.ofBits (bitsNat b n)
  | 0, _ => by simp [bitsNat, K.ofBits_zero]
  | n + 1, h => by
    have hb1 : (b n).toNat ≤ 1 := Bool.toNat_le _
    have hp : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hlt : 2 ^ n * (b n).toNat < 2 ^ 64 := by nlinarith
    rw [List.range_succ, List.map_append, List.sum_append, flagSum_ofBits b n (by omega),
      bitsNat_succ, ofBits_add_two_pow_mul (bitsNat_lt b n) hlt]
    cases hbn : b n <;> simp [hbn, layoutFlagWord, K.ofBits_zero, K.ofBits_one]

/-- A mode's flag word is the word of its flags' bits. -/
theorem keccakFlagWord_eq (m : KeccakMode) :
    keccakFlagWord m = K.ofBits (bitsNat (fun k ↦ m.flags.getD k false) 14) := by
  have h : ∀ m ∈ keccakModes, (m.flags.zipIdx.map fun (flag, k) ↦ flag.toNat * 2 ^ k).sum =
      bitsNat (fun k ↦ m.flags.getD k false) 14 := by decide +kernel
  rw [keccakFlagWord, h m (mem_keccakModes m)]

/-- A flag that is a bit, `f·(f + 1) = 0`, is `0` or `1`. -/
theorem eq_layoutFlagWord_of_bit {f : K} (h : f * f + f = 0) : f = layoutFlagWord (f = 1) := by
  have h' : f * (f + 1) = 0 := by rw [mul_add, mul_one]; exact h
  rcases mul_eq_zero.mp h' with h0 | h1
  · simp [layoutFlagWord, h0]
  · have : f = 1 := by
      have := congrArg (· + 1) h1
      simpa [add_assoc, CharTwo.add_self_eq_zero] using this
    simp [layoutFlagWord, this]

/-- A bit, `f·(f + 1) = 0`, is `0` or `1`. -/
theorem bit_cases {f : K} (h : f * f + f = 0) : f = 0 ∨ f = 1 := by
  rw [eq_layoutFlagWord_of_bit h]
  cases decide (f = 1) <;> simp [layoutFlagWord]

/-- The row's flag word, as the sum over its fourteen flags. -/
theorem KeccakRow.flagWord_eq_sum (r : KeccakRow K) :
    r.flagWord = ((List.range 14).map fun k ↦
      g ^ k * (if h : k < 14 then r.flags ⟨k, h⟩ else 0)).sum := by
  simp [KeccakRow.flagWord, KeccakRow.flags, List.range_succ, add_assoc]

/-- **The flag word pins bits**: fourteen bits whose word is a mode's flag word are its flags,
as `1, g, …, g^13` are independent over `GF(2)`. -/
theorem keccakFlags_of_word {r : KeccakRow K} (hb : ∀ k : Fin 14, r.flags k * r.flags k + r.flags k = 0)
    {mode : KeccakMode} (h : r.flagWord = keccakFlagWord mode) : KeccakFlags r mode := by
  let b : ℕ → Bool := fun k ↦ if h : k < 14 then decide (r.flags ⟨k, h⟩ = 1) else false
  have hf : ∀ k : Fin 14, r.flags k = layoutFlagWord (b k) := fun k ↦ by
    simp only [b, k.isLt, ↓reduceDIte]
    exact eq_layoutFlagWord_of_bit (hb k)
  have hsum : r.flagWord = K.ofBits (bitsNat b 14) := by
    rw [KeccakRow.flagWord_eq_sum, ← flagSum_ofBits b 14 (by norm_num)]
    refine congrArg List.sum (List.map_congr_left fun k hk ↦ ?_)
    have hk : k < 14 := List.mem_range.mp hk
    simp only [hk, ↓reduceDIte, hf ⟨k, hk⟩]
  rw [hsum, keccakFlagWord_eq] at h
  have hn := K.ofBits_injOn (lt_trans (bitsNat_lt b 14) (by norm_num))
    (lt_trans (bitsNat_lt _ 14) (by norm_num)) h
  intro k
  rw [hf k, ← testBit_bitsNat b 14 k k.isLt, hn, testBit_bitsNat _ 14 k k.isLt]

/-- The flags of a mode make its flag word, and are bits. -/
theorem KeccakFlags.flagWord {r : KeccakRow K} {mode : KeccakMode} (hf : KeccakFlags r mode) :
    r.flagWord = keccakFlagWord mode := by
  rw [KeccakRow.flagWord_eq_sum, keccakFlagWord_eq, ← flagSum_ofBits _ 14 (by norm_num)]
  refine congrArg List.sum (List.map_congr_left fun k hk ↦ ?_)
  have hk : k < 14 := List.mem_range.mp hk
  simp only [hk, ↓reduceDIte, hf ⟨k, hk⟩]

/-- The flags of a mode are bits. -/
theorem KeccakFlags.bits {r : KeccakRow K} {mode : KeccakMode} (hf : KeccakFlags r mode)
    (k : Fin 14) : r.flags k * r.flags k + r.flags k = 0 := by
  rw [hf k]
  cases mode.flags.getD k false <;> simp [layoutFlagWord, CharTwo.add_self_eq_zero]

/-- The flags of each mode, column by column. -/
theorem KeccakFlags.cols {r : KeccakRow K} {mode : KeccakMode} (hf : KeccakFlags r mode) :
    r.oddIn = layoutFlagWord (mode.flags.getD 0 false) ∧
      r.oddOut = layoutFlagWord (mode.flags.getD 1 false) ∧
      r.outTwo = layoutFlagWord (mode.flags.getD 2 false) ∧
      r.outAll = layoutFlagWord (mode.flags.getD 3 false) ∧
      r.readOut = layoutFlagWord (mode.flags.getD 4 false) ∧
      (∀ j : Fin 8, r.win[j] = layoutFlagWord (mode.flags.getD (5 + j) false)) ∧
      r.pad = layoutFlagWord (mode.flags.getD 13 false) := by
  refine ⟨hf 0, hf 1, hf 2, hf 3, hf 4, fun j ↦ ?_, hf 13⟩
  have := hf ⟨5 + j, by omega⟩
  fin_cases j <;> exact this

/-- The gated flags of a mode are bits. -/
theorem KeccakFlags.gates {r : KeccakRow K} {mode : KeccakMode} (hf : KeccakFlags r mode) :
    (r.outTwo = 0 ∨ r.outTwo = 1) ∧ (r.outAll = 0 ∨ r.outAll = 1) := by
  obtain ⟨-, -, h2, h3, -⟩ := hf.cols
  rw [h2, h3]
  constructor <;> cases mode.flags.getD _ false <;> simp [layoutFlagWord]

/-- Cell `1` is written in a mode exactly when its `out_two` is `1`. -/
theorem KeccakFlags.outTwo_iff {r : KeccakRow K} {mode : KeccakMode} (hf : KeccakFlags r mode) :
    r.outTwo = 1 ↔ 1 < mode.cellCount := by
  rw [hf.cols.2.2.1]
  rcases mode with ⟨_, _, _ | _ | _⟩ | ⟨_, _ | _, _⟩ | ⟨_ | _, _⟩ <;>
    simp [KeccakMode.flags, KeccakMode.cellCount, KeccakOutputCells.cellCount, layoutFlagWord]

/-- Cells `2..13` are written in a mode exactly when its `out_all` is `1`. -/
theorem KeccakFlags.outAll_iff {r : KeccakRow K} {mode : KeccakMode} (hf : KeccakFlags r mode)
    {c : ℕ} (hc2 : 2 ≤ c) (hc : c < 13) : r.outAll = 1 ↔ c < mode.cellCount := by
  rw [hf.cols.2.2.2.1]
  rcases mode with ⟨_, _, _ | _ | _⟩ | ⟨_, _ | _, _⟩ | ⟨_ | _, _⟩ <;>
    simp [KeccakMode.flags, KeccakMode.cellCount, KeccakOutputCells.cellCount, layoutFlagWord] <;>
    omega

/-! ## The cells, from the circuit's limbs -/

/-- The low limb of read cell `c`, as the circuit forms it. -/
def KeccakRow.readLo (r : KeccakRow K) : ℕ → K
  | 0 => r.lin[0] + r.oddIn * r.lin[0] + r.oddIn * r.free + r.readOut * r.lin[0] +
      r.readOut * r.lout[0]
  | 1 => r.lin[2] + r.oddIn * r.lin[2] + r.oddIn * r.lin[1] + r.readOut * r.lin[2] +
      r.readOut * r.lout[2]
  | 2 => r.lin[4] + r.oddIn * r.lin[4] + r.oddIn * r.lin[3] + r.readOut * r.lin[4] +
      r.readOut * r.lout[4]
  | 3 => r.lin[6] + r.oddIn * r.lin[6] + r.oddIn * r.lin[5] + r.readOut * r.lin[6] +
      r.readOut * r.lout[6]
  | 4 => r.lin[8] + r.oddIn * r.lin[8] + r.oddIn * r.lin[7] + r.readOut * r.lin[8] +
      r.readOut * r.lout[8]
  | 5 => r.lin[10] + r.oddIn * r.lin[10] + r.oddIn * r.lin[9] + r.readOut * r.lin[10] +
      r.readOut * r.lout[10]
  | 6 => r.lin[12] + r.oddIn * r.lin[12] + r.oddIn * r.lin[11] + r.readOut * r.lin[12] +
      r.readOut * r.lout[12]
  | 7 => r.lin[14] + r.oddIn * r.lin[14] + r.oddIn * r.lin[13] + r.readOut * r.lin[14] +
      r.readOut * r.lout[14]
  | 8 => r.lin[16] + r.oddIn * r.lin[16] + r.oddIn * r.lin[15] + r.readOut * r.lin[16] +
      r.readOut * r.lout[16]
  | 9 => r.lin[17] + r.readOut * r.lin[17] + r.readOut * r.lout[17]
  | 10 => r.lin[19] + r.readOut * r.lin[19] + r.readOut * r.lout[19]
  | 11 => r.lin[21] + r.readOut * r.lin[21] + r.readOut * r.lout[21]
  | 12 => r.lin[23] + r.readOut * r.lin[23] + r.readOut * r.lout[23]
  | _ => 0

/-- The high limb of read cell `c`, as the circuit forms it. -/
def KeccakRow.readHi (r : KeccakRow K) : ℕ → K
  | 0 => r.lin[1] + r.oddIn * r.lin[1] + r.oddIn * r.lin[0] + r.readOut * r.lin[1] +
      r.readOut * r.lout[1]
  | 1 => r.lin[3] + r.oddIn * r.lin[3] + r.oddIn * r.lin[2] + r.readOut * r.lin[3] +
      r.readOut * r.lout[3]
  | 2 => r.lin[5] + r.oddIn * r.lin[5] + r.oddIn * r.lin[4] + r.readOut * r.lin[5] +
      r.readOut * r.lout[5]
  | 3 => r.lin[7] + r.oddIn * r.lin[7] + r.oddIn * r.lin[6] + r.readOut * r.lin[7] +
      r.readOut * r.lout[7]
  | 4 => r.lin[9] + r.oddIn * r.lin[9] + r.oddIn * r.lin[8] + r.readOut * r.lin[9] +
      r.readOut * r.lout[9]
  | 5 => r.lin[11] + r.oddIn * r.lin[11] + r.oddIn * r.lin[10] + r.readOut * r.lin[11] +
      r.readOut * r.lout[11]
  | 6 => r.lin[13] + r.oddIn * r.lin[13] + r.oddIn * r.lin[12] + r.readOut * r.lin[13] +
      r.readOut * r.lout[13]
  | 7 => r.lin[15] + r.oddIn * r.lin[15] + r.oddIn * r.lin[14] + r.readOut * r.lin[15] +
      r.readOut * r.lout[15]
  | 8 => r.free + r.oddIn * r.free + r.oddIn * r.lin[16]
  | 9 => r.lin[18] + r.readOut * r.lin[18] + r.readOut * r.lout[18]
  | 10 => r.lin[20] + r.readOut * r.lin[20] + r.readOut * r.lout[20]
  | 11 => r.lin[22] + r.readOut * r.lin[22] + r.readOut * r.lout[22]
  | 12 => r.lin[24] + r.readOut * r.lin[24] + r.readOut * r.lout[24]
  | _ => 0

/-! ### The written limbs

One definition of the limbs the circuit forms of a written cell, over any type with `+`, `·` and
`0`: the circuit's expressions (the powers of `g` constants) and the row's values (`g`'s powers)
are the same function (`eval_writeLimbC`). Limb `h` of written cell `c` holds the layout's lane
(`layout_limb`, `outLayout`), and for a cell of value `v`'s pair (`keccakValueOfCell`) the window
terms of its limb `t`: `Σ_k win_k·(Σ x^(16m)·piece + out_e + pad·x^b)` (`windowTerm`, the pieces
`windowPieces`, the padding byte `padBit`). -/

section Limbs

variable {F : Type} [Add F] [Mul F] [Zero F]

/-- Entry `i` of a vector, zero past it. -/
def vget {n : ℕ} (v : Vector F n) (i : ℕ) : F := if h : i < n then v[i] else 0

/-- A written limb holding output lane `e` in the even layout and `o` in the odd one, as the
column `oddOut` selects (`layout_limb`): `a + oddOut·(a + b)`, a missing lane zero. -/
def outLayout (lout : Vector F 25) (oddOut : F) (e o : Option ℕ) : F :=
  if e = o then (e.map (vget lout)).getD 0
  else (e.map fun a ↦ vget lout a + oddOut * vget lout a).getD 0 +
    (o.map fun b ↦ oddOut * vget lout b).getD 0

/-- The terms window flag `k` multiplies in limb `t` of value `v`'s pair: its pieces at their bits,
the lane the even layout puts there, and the padding byte at its bit times `pad`. -/
def windowInner (gp : ℕ → F) (pieces : Vector F 54) (pad lane : F) (v t k : ℕ) : F :=
  ((windowPieces v t k).map fun pm ↦ gp (16 * pm.2) * vget pieces pm.1).sum + lane +
    ((padBit t k).map fun b ↦ gp b * pad).getD 0

/-- The window terms of limb `t` of value `v`'s pair: `Σ_k win_k · windowInner … k`. -/
def windowTerm (gp : ℕ → F) (win : Vector F 8) (pieces : Vector F 54) (pad lane : F) (v t : ℕ) :
    F :=
  ((List.range 8).map fun k ↦ vget win k * windowInner gp pieces pad lane v t k).sum

/-- **Limb `h` of written cell `c`**, as the circuit forms it: the layout's lane and, in a value's
pair, its window terms. -/
def writeLimbC (gp : ℕ → F) (lout : Vector F 25) (oddOut : F) (win : Vector F 8) (pad : F)
    (pieces : Vector F 54) (c h : ℕ) : F :=
  let e := if h = 0 then (cellLanes false c).1 else (cellLanes false c).2
  let o := if h = 0 then (cellLanes true c).1 else (cellLanes true c).2
  outLayout lout oddOut e o + match keccakValueOfCell c with
    | some (v, hh) => windowTerm gp win pieces pad ((e.map (vget lout)).getD 0) v (2 * hh + h)
    | none => 0

end Limbs

/-- The constants `g^e` of the circuit's expressions. -/
def gpE (e : ℕ) : Expression K := Expression.const (g ^ e)

section Eval

variable (env : Environment K)

private theorem eval_hadd (a b : Expression K) :
    Expression.eval env (a + b) = Expression.eval env a + Expression.eval env b := rfl

private theorem eval_hmul (a b : Expression K) :
    Expression.eval env (a * b) = Expression.eval env a * Expression.eval env b := rfl

private theorem eval_zero : Expression.eval env (0 : Expression K) = 0 := rfl

private theorem eval_vget {n : ℕ} (v : Vector (Expression K) n) (i : ℕ) :
    Expression.eval env (vget v i) = vget (v.map (Expression.eval env)) i := by
  unfold vget
  split <;> simp [eval_zero, Vector.getElem_map]

private theorem eval_listSum (l : List (Expression K)) :
    Expression.eval env l.sum = (l.map (Expression.eval env)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.sum_cons, eval_hadd, ih, List.map_cons, List.sum_cons]

private theorem eval_optGetD (o : Option ℕ) (f : ℕ → Expression K) :
    Expression.eval env ((o.map f).getD 0) = (o.map fun b ↦ Expression.eval env (f b)).getD 0 := by
  cases o <;> rfl

private theorem eval_outLayout (lout : Vector (Expression K) 25) (oddOut : Expression K)
    (e o : Option ℕ) :
    Expression.eval env (outLayout lout oddOut e o) =
      outLayout (lout.map (Expression.eval env)) (Expression.eval env oddOut) e o := by
  unfold outLayout
  split
  · rw [eval_optGetD]; simp only [eval_vget]
  · rw [eval_hadd, eval_optGetD, eval_optGetD]
    simp only [eval_hadd, eval_hmul, eval_vget]

private theorem eval_gpE (e : ℕ) : Expression.eval env (gpE e) = g ^ e := rfl

private theorem eval_windowInner (pieces : Vector (Expression K) 54) (pad lane : Expression K)
    (v t k : ℕ) :
    Expression.eval env (windowInner gpE pieces pad lane v t k) =
      windowInner (g ^ ·) (pieces.map (Expression.eval env)) (Expression.eval env pad)
        (Expression.eval env lane) v t k := by
  unfold windowInner
  rw [eval_hadd, eval_hadd, eval_listSum, eval_optGetD, List.map_map]
  have h1 : (windowPieces v t k).map (Expression.eval env ∘ fun pm ↦ gpE (16 * pm.2) *
      vget pieces pm.1) = (windowPieces v t k).map fun pm ↦
        g ^ (16 * pm.2) * vget (pieces.map (Expression.eval env)) pm.1 :=
    List.map_congr_left fun pm _ ↦ by rw [Function.comp_apply, eval_hmul, eval_vget, eval_gpE]
  have h2 : (fun b ↦ Expression.eval env (gpE b * pad)) = fun b ↦ g ^ b * Expression.eval env pad :=
    funext fun b ↦ by rw [eval_hmul, eval_gpE]
  rw [h1, h2]

private theorem eval_windowTerm (win : Vector (Expression K) 8) (pieces : Vector (Expression K) 54)
    (pad lane : Expression K) (v t : ℕ) :
    Expression.eval env (windowTerm gpE win pieces pad lane v t) =
      windowTerm (g ^ ·) (win.map (Expression.eval env)) (pieces.map (Expression.eval env))
        (Expression.eval env pad) (Expression.eval env lane) v t := by
  unfold windowTerm
  rw [eval_listSum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun k _ ↦ ?_)
  rw [Function.comp_apply, eval_hmul, eval_vget, eval_windowInner]

/-- **The circuit's written limbs evaluate to the row's.** -/
@[circuit_norm]
theorem eval_writeLimbC (lout : Vector (Expression K) 25) (oddOut : Expression K)
    (win : Vector (Expression K) 8) (pad : Expression K) (pieces : Vector (Expression K) 54)
    (c h : ℕ) :
    Expression.eval env (writeLimbC gpE lout oddOut win pad pieces c h) =
      writeLimbC (g ^ ·) (lout.map (Expression.eval env)) (Expression.eval env oddOut)
        (win.map (Expression.eval env)) (Expression.eval env pad)
        (pieces.map (Expression.eval env)) c h := by
  unfold writeLimbC
  dsimp only
  rw [eval_hadd, eval_outLayout]
  congr 1
  split
  · rw [eval_windowTerm, eval_optGetD]; simp only [eval_vget]
  · rfl

end Eval

/-- The low limb of written cell `c`, as the circuit forms it (`writeLimbC`). -/
def KeccakRow.writeLo (r : KeccakRow K) (c : ℕ) : K :=
  writeLimbC (g ^ ·) r.lout r.oddOut r.win r.pad r.pieces c 0

/-- The high limb of written cell `c`, as the circuit forms it (`writeLimbC`). -/
def KeccakRow.writeHi (r : KeccakRow K) (c : ℕ) : K :=
  writeLimbC (g ^ ·) r.lout r.oddOut r.win r.pad r.pieces c 1

/-- `x + x + y = y`, in characteristic two. -/
private theorem add_self_add (x y : K) : x + x + y = y := by
  rw [CharTwo.add_self_eq_zero, zero_add]

/-- The cells read in the layout `o`, or in place mode (`ro`, the even layout) the output lanes. -/
private theorem read_cells (r : KeccakRow K) (o ro : Bool) (ho : r.oddIn = layoutFlagWord o)
    (hro : r.readOut = layoutFlagWord ro) (h : ro = true → o = false) (c : Fin 13) :
    E.ofLimbs (r.readLo c) (r.readHi c) =
      if ro then laneCells r.outLanes false r.free c else laneCells r.inLanes o r.free c := by
  cases ro with
  | false =>
    cases o <;> fin_cases c <;>
      simp [KeccakRow.readLo, KeccakRow.readHi, laneCells, cellLanes, laneLimb, KeccakRow.inLanes,
        layoutFlagWord, ho, hro, CharTwo.add_self_eq_zero]
  | true =>
    obtain rfl := h rfl
    fin_cases c <;>
      simp [KeccakRow.readLo, KeccakRow.readHi, laneCells, cellLanes, laneLimb, KeccakRow.outLanes,
        layoutFlagWord, ho, hro, add_self_add]

/-- **The cells read, from the circuit's limbs**: in a mode, the limbs the circuit forms of read
cell `c` are `readCells`'s. -/
theorem readCells_eq {r : KeccakRow K} {mode : KeccakMode} (hf : KeccakFlags r mode)
    (c : Fin 13) : E.ofLimbs (r.readLo c) (r.readHi c) = r.readCells mode c := by
  obtain ⟨hi, -, -, -, hro, -⟩ := hf.cols
  rcases mode with ⟨inOdd, _, _⟩ | ⟨inOdd, _, _⟩ | _ <;> simp [KeccakMode.flags] at hi hro
  · simpa [KeccakRow.readCells] using read_cells r inOdd false hi hro (by simp) c
  · simpa [KeccakRow.readCells] using read_cells r inOdd false hi hro (by simp) c
  · simpa [KeccakRow.readCells] using read_cells r false true hi hro (fun _ ↦ rfl) c

/-- A layout limb under a flag that is a bit: the lane of the layout it names, zero where it
holds none. -/
private theorem outLayout_flag (lout : Vector K 25) (b : Bool) (e o : Option ℕ) :
    outLayout lout (layoutFlagWord b) e o = ((if b then o else e).map (vget lout)).getD 0 := by
  unfold outLayout
  split
  · next h => subst h; cases b <;> rfl
  · cases b <;> cases e <;> cases o <;>
      simp [layoutFlagWord, CharTwo.add_self_eq_zero]

/-- No window flag set: no window term. -/
private theorem windowTerm_zero (gp : ℕ → K) (win : Vector K 8) (hw : ∀ k < 8, vget win k = 0)
    (pieces : Vector K 54) (pad lane : K) (v t : ℕ) : windowTerm gp win pieces pad lane v t = 0 := by
  unfold windowTerm
  refine List.sum_eq_zero fun x hx ↦ ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  rw [hw k (List.mem_range.mp hk), zero_mul]

/-- The window flag `k₀` alone set: its window's terms. -/
private theorem windowTerm_one (gp : ℕ → K) (win : Vector K 8) (k₀ : ℕ) (hk₀ : k₀ < 8)
    (hw : ∀ k < 8, vget win k = layoutFlagWord (k == k₀)) (pieces : Vector K 54) (pad lane : K)
    (v t : ℕ) : windowTerm gp win pieces pad lane v t = windowInner gp pieces pad lane v t k₀ := by
  unfold windowTerm
  interval_cases k₀ <;> simp [List.range_succ, hw, layoutFlagWord]

/-- A lane of the row's output, as `laneLimb` reads it. -/
private theorem laneLimb_outLanes (r : KeccakRow K) (x : Option ℕ) :
    laneLimb r.outLanes 0 x = (x.map (vget r.lout)).getD 0 := by
  cases x with
  | none => rfl
  | some l => simp only [laneLimb, vget, KeccakRow.outLanes, Option.map_some, Option.getD_some]; rfl

/-- The window flags of a mode: flag `5 + k` of a window mode is `k = w.k`, of the cells mode
none. -/
private theorem mode_win_flag (mode : KeccakMode) (k : ℕ) (hk : k < 8) :
    mode.flags.getD (5 + k) false = match mode with
      | .cells .. => false
      | .window _ _ w | .place _ w => (k == w.k.val) := by
  rcases mode with ⟨_, _, _⟩ | ⟨_, _, w⟩ | ⟨_, w⟩ <;>
    interval_cases k <;> simp [KeccakMode.flags, KeccakWindow.flags, List.range_succ]

/-- A window's terms in a pair's limb, with the lane the limb's layout adds: the window's limb of
the row's pieces (`pieceLimb`), the padding byte under `pad`. -/
private theorem windowInner_eq (r : KeccakRow K) (w : KeccakWindow)
    (hp : r.pad = layoutFlagWord w.pad) (lane : K) (v t : ℕ) :
    lane + windowInner (g ^ ·) r.pieces r.pad lane v t w.k.val =
      pieceLimb r.pieceWords w.pad v w.k t := by
  have hv : vget r.pieces = pieceAt r.pieceWords := by funext p; rfl
  have key : ∀ a b x : K, a + (b + a + x) = b + x := fun a b x ↦ by
    rw [show a + (b + a + x) = (a + a) + (b + x) by ring, CharTwo.add_self_eq_zero, zero_add]
  unfold windowInner pieceLimb padTerm
  rw [key, hv, hp]
  congr 1
  cases w.pad <;> cases padBit t w.k <;> simp [layoutFlagWord]

/-- **The cells written, from the circuit's limbs**: in a mode, the limbs the circuit forms of a
written cell `c < mode.cellCount` are `writtenCells`'s. -/
theorem writtenCells_eq {r : KeccakRow K} {mode : KeccakMode} (hf : KeccakFlags r mode)
    (c : Fin 13) (_hc : c.val < mode.cellCount) :
    E.ofLimbs (r.writeLo c) (r.writeHi c) = r.writtenCells mode c := by
  obtain ⟨-, ho, -, -, -, hw, hp⟩ := hf.cols
  have hwin : ∀ k < 8, vget r.win k = layoutFlagWord (mode.flags.getD (5 + k) false) :=
    fun k hk ↦ by simp only [vget, hk, ↓reduceDIte]; exact hw ⟨k, hk⟩
  have hcl : ∀ (b : Bool) (h : ℕ),
      (if b then (if h = 0 then (cellLanes true c).1 else (cellLanes true c).2)
        else (if h = 0 then (cellLanes false c).1 else (cellLanes false c).2)) =
      (if h = 0 then (cellLanes b c).1 else (cellLanes b c).2) := fun b h ↦ by cases b <;> rfl
  rcases mode with ⟨inOdd, outOdd, oc⟩ | ⟨inOdd, wide, w⟩ | ⟨wide, w⟩
  · -- the layout: no window term
    have hw0 : ∀ k < 8, vget r.win k = 0 := fun k hk ↦ by
      rw [hwin k hk, mode_win_flag _ k hk]; rfl
    have ho' : r.oddOut = layoutFlagWord outOdd := ho
    simp only [KeccakRow.writeLo, KeccakRow.writeHi, writeLimbC, ho', outLayout_flag, hcl,
      windowTerm_zero _ _ hw0, KeccakRow.writtenCells, laneCells, laneLimb_outLanes]
    cases outOdd <;> cases keccakValueOfCell c.val <;> simp
  all_goals
    -- windows: each value's pair its window, cell `8` the even layout
    have hw1 := windowTerm_one (g ^ ·) r.win w.k.val w.k.isLt fun k hk ↦ by
      rw [hwin k hk, mode_win_flag _ k hk]
    have ho' : r.oddOut = layoutFlagWord false := ho
    have hp' : r.pad = layoutFlagWord w.pad := by
      rw [hp]; congr 1
    have hcases := keccakValueOfCell_cases c
    simp only [KeccakRow.writeLo, KeccakRow.writeHi, writeLimbC, ho', outLayout_flag,
      KeccakRow.writtenCells, pieceCells, Bool.false_eq_true, ↓reduceIte]
    rcases he : keccakValueOfCell c.val with _ | ⟨v, hh⟩ <;> rw [he] at hcases <;>
      dsimp only at hcases ⊢
    · obtain ⟨c, hc'⟩ := c
      simp only at hcases
      subst hcases
      simp [laneCells, laneLimb_outLanes, cellLanes]
    · simp only [hw1, windowInner_eq r w hp', Nat.add_zero, one_ne_zero, ↓reduceIte]

/-! ## Proof helpers -/

/-- The tuple of a `KECCAK` bytecode read, flat. -/
theorem keccak_tuple (c o0 o1 o2 o3 o4 o5 o6 o7 f z1 z2 z3 : K) :
    #v[c] ++ #v[o0, o1, o2, o3, o4, o5, o6, o7, f, z1, z2, z3] =
      #v[c, o0, o1, o2, o3, o4, o5, o6, o7, f, z1, z2, z3] :=
  Vector.toArray_inj.mp (List.append_toArray _ _)

/-- The bytecode tuple of a row, its operands spelled out, is `entry` of the instruction it names. -/
private theorem keccak_entry' (a0 a1 a2 a3 otail ob8 ocap oout : K) (mode : KeccakMode) :
    #v[Opcode.keccak.busCode] ++ #v[a0, a1, a2, a3, otail, ob8, ocap, oout, keccakFlagWord mode,
      0, 0, 0] = busEntry (.keccak ![a0, a1, a2, a3] otail ob8 ocap oout mode) :=
  Vector.toArray_inj.mp (List.append_toArray _ _)

/-- A decoding `KECCAK` tuple carries a mode's flag word. -/
theorem keccak_mode_of_decode {c o0 o1 o2 o3 o4 o5 o6 o7 f z1 z2 z3 : K}
    {ins : LeanIsaInstruction} (hc : c = Opcode.keccak.busCode)
    (h : decode #v[c, o0, o1, o2, o3, o4, o5, o6, o7, f, z1, z2, z3] = some ins) :
    ∃ mode, f = keccakFlagWord mode := by
  subst hc
  simp only [decode, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ, opcode?_code] at h
  rcases hm : keccakMode? f with _ | mode <;> simp only [hm, reduceCtorEq] at h
  exact ⟨mode, keccakMode?_eq_some_iff.mp hm⟩

/-- A row's bytecode tuple decodes to the `KECCAK` of its operands in a mode its flags are. -/
theorem keccak_decode_of_flags {r : KeccakRow K} {mode : KeccakMode} (hf : KeccakFlags r mode) :
    ∃ ins, decode (#v[Opcode.keccak.busCode] ++ #v[r.om[0], r.om[1], r.om[2], r.om[3], r.otail,
      r.ob8, r.ocap, r.oout, r.flagWord, 0, 0, 0]) = some ins :=
  ⟨_, by rw [hf.flagWord, keccak_entry']; exact decode_entry _⟩

/-- **What a row's messages give**, without the permutation: its constraints, its bytecode read
decoding and its memory reads (cell `1` at `out_two = 1`, cells `2..13` at `out_all = 1`) make its
flags a mode's, bind it in that mode, and make its gates bits. -/
theorem keccak_free_sound {κ : ℕ} {mem : MemoryImage κ} {r : KeccakRow K}
    (hb : ∀ k : Fin 14, r.flags k * r.flags k + r.flags k = 0)
    (hdec : ∃ ins, decode (#v[Opcode.keccak.busCode] ++ #v[r.om[0], r.om[1], r.om[2], r.om[3],
      r.otail, r.ob8, r.ocap, r.oout, r.flagWord, 0, 0, 0]) = some ins)
    (hin : ∀ c : Fin 13, mem.read (r.fp * keccakInputCellOffset r.oms r.otail r.ob8 r.ocap c) =
      some (E.ofLimbs (r.readLo c) (r.readHi c)))
    (h0 : mem.read (r.fp * (g ^ 0 * r.oout)) = some (E.ofLimbs (r.writeLo 0) (r.writeHi 0)))
    (h1 : r.outTwo = 1 →
      mem.read (r.fp * (g ^ 1 * r.oout)) = some (E.ofLimbs (r.writeLo 1) (r.writeHi 1)))
    (hall : r.outAll = 1 → ∀ c : Fin 13, 2 ≤ c.val →
      mem.read (r.fp * (g ^ c.val * r.oout)) = some (E.ofLimbs (r.writeLo c) (r.writeHi c))) :
    ((∃ mode, KeccakFlags r mode ∧ KeccakBindings mem r mode) ∧
        (⟨g * r.pc, r.fp⟩ : Registers K) = Registers.next ⟨r.pc, r.fp⟩) ∧
      (r.outTwo = 0 ∨ r.outTwo = 1) ∧ (r.outAll = 0 ∨ r.outAll = 1) := by
  obtain ⟨ins, hdec⟩ := hdec
  rw [keccak_tuple] at hdec
  obtain ⟨mode, hw⟩ := keccak_mode_of_decode rfl hdec
  have hf := keccakFlags_of_word hb hw
  refine ⟨⟨⟨mode, hf, fun c ↦ (hin c).trans (congrArg some (readCells_eq hf c)),
    fun c hc ↦ ?_⟩, rfl⟩, hf.gates⟩
  rw [← writtenCells_eq hf c hc]
  obtain ⟨c, hc'⟩ := c
  rcases c with _ | _ | c
  · exact h0
  · exact h1 (hf.outTwo_iff.mpr hc)
  · exact hall ((hf.outAll_iff (c := c + 2) (by omega) hc').mpr hc) ⟨c + 2, hc'⟩ (by simp)

/-- **What a bound row with a mode's flags sends** satisfies the row circuit's constraints and
the guarantees of its pulls: the flags are bits, the bytecode read decodes, and the cells read and
written hold the limbs the circuit forms, a gated cell at its gate `1`. -/
theorem keccak_free_complete {κ : ℕ} {mem : MemoryImage κ} {r : KeccakRow K} {mode : KeccakMode}
    (hf : KeccakFlags r mode) (hb : KeccakBindings mem r mode) :
    (∀ k : Fin 14, r.flags k * r.flags k + r.flags k = 0) ∧
      (∃ ins, decode (#v[Opcode.keccak.busCode] ++ #v[r.om[0], r.om[1], r.om[2], r.om[3],
        r.otail, r.ob8, r.ocap, r.oout, r.flagWord, 0, 0, 0]) = some ins) ∧
      (∀ c : Fin 13, mem.read (r.fp * keccakInputCellOffset r.oms r.otail r.ob8 r.ocap c) =
        some (E.ofLimbs (r.readLo c) (r.readHi c))) ∧
      mem.read (r.fp * (g ^ 0 * r.oout)) = some (E.ofLimbs (r.writeLo 0) (r.writeHi 0)) ∧
      (r.outTwo = 1 →
        mem.read (r.fp * (g ^ 1 * r.oout)) = some (E.ofLimbs (r.writeLo 1) (r.writeHi 1))) ∧
      (r.outAll = 1 → ∀ c : Fin 13, 2 ≤ c.val →
        mem.read (r.fp * (g ^ c.val * r.oout)) = some (E.ofLimbs (r.writeLo c) (r.writeHi c))) := by
  have hwr := fun c hc ↦ (hb.out_eq c hc).trans (congrArg some (writtenCells_eq hf c hc).symm)
  refine ⟨hf.bits, keccak_decode_of_flags hf,
    fun c ↦ (hb.in_eq c).trans (congrArg some (readCells_eq hf c).symm),
    hwr 0 (by rcases mode with ⟨_, _, _ | _ | _⟩ | ⟨_, _ | _, _⟩ | ⟨_ | _, _⟩ <;>
      simp [KeccakMode.cellCount, KeccakOutputCells.cellCount]),
    fun h ↦ hwr 1 (hf.outTwo_iff.mp h), fun h c hc ↦ hwr c ((hf.outAll_iff hc c.isLt).mp h)⟩

/-- Fix a layout: its flag is `0` or `1`, and each limb `a + flag·a + flag·b` a read carries
(`layout_limb`) is the lane `a` of the even layout or `b` of the odd one. -/
local macro "layout_limbs" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [layoutFlagWord, Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul,
    add_zero, zero_add, CharTwo.add_self_eq_zero] $[$loc]?)

/-! ## The table -/

set_option maxHeartbeats 16000000 in
/-- **The `KECCAK` table without its assumption** (`flushes_keccak`, `layout.rs`): the flags are
bits; state step, bytecode read of `(KECCAK, o_m₀, …, o_m₃, o_tail, o_b8, o_cap, o_out,
Σ_k g^k f_k, 0, 0, 0)`, the thirteen cells read, output cell `0` written, cell `1` written as
`out_two` says and cells `2..13` as `out_all` says (`memReadIf`), each as `(lo, hi)` with its
place-mode and window terms. Returns the pushed successor `(g·pc, fp)`; sound for the flags, the
bindings and the fall-through alone, whatever the output words hold (the reduction-blind reading
of a row). -/
def keccakTableFree : GeneralFormalCircuit K KeccakRow Registers where
  -- The table's name in leanVM (`TABLES`, `cpu/mod.rs`), unique in the ensemble (Clean keys
  -- the prover data by it).
  name := "KECCAK"
  main r := do
    let next : Var Registers K := ⟨Expression.const g * r.pc, r.fp⟩
    assertZero (r.oddIn * r.oddIn + r.oddIn)
    assertZero (r.oddOut * r.oddOut + r.oddOut)
    assertZero (r.outTwo * r.outTwo + r.outTwo)
    assertZero (r.outAll * r.outAll + r.outAll)
    assertZero (r.readOut * r.readOut + r.readOut)
    assertZero (r.win[0] * r.win[0] + r.win[0])
    assertZero (r.win[1] * r.win[1] + r.win[1])
    assertZero (r.win[2] * r.win[2] + r.win[2])
    assertZero (r.win[3] * r.win[3] + r.win[3])
    assertZero (r.win[4] * r.win[4] + r.win[4])
    assertZero (r.win[5] * r.win[5] + r.win[5])
    assertZero (r.win[6] * r.win[6] + r.win[6])
    assertZero (r.win[7] * r.win[7] + r.win[7])
    assertZero (r.pad * r.pad + r.pad)
    StatePull.pull ⟨r.pc, r.fp⟩
    StatePush.push next
    bytecodeRead r.pc r.rbc (Expression.const Opcode.keccak.busCode)
      #v[r.om[0], r.om[1], r.om[2], r.om[3], r.otail, r.ob8, r.ocap, r.oout,
        Expression.const (g ^ 0) * r.oddIn + Expression.const (g ^ 1) * r.oddOut +
          Expression.const (g ^ 2) * r.outTwo + Expression.const (g ^ 3) * r.outAll +
          Expression.const (g ^ 4) * r.readOut + Expression.const (g ^ 5) * r.win[0] +
          Expression.const (g ^ 6) * r.win[1] + Expression.const (g ^ 7) * r.win[2] +
          Expression.const (g ^ 8) * r.win[3] + Expression.const (g ^ 9) * r.win[4] +
          Expression.const (g ^ 10) * r.win[5] + Expression.const (g ^ 11) * r.win[6] +
          Expression.const (g ^ 12) * r.win[7] + Expression.const (g ^ 13) * r.pad, 0, 0, 0]
    memRead (r.fp * r.om[0]) r.cnt[0] #v[r.lin[0] + r.oddIn * r.lin[0] + r.oddIn * r.free +
      r.readOut * r.lin[0] + r.readOut * r.lout[0], r.lin[1] + r.oddIn * r.lin[1] +
      r.oddIn * r.lin[0] + r.readOut * r.lin[1] + r.readOut * r.lout[1]]
    memRead (r.fp * r.om[1]) r.cnt[1] #v[r.lin[2] + r.oddIn * r.lin[2] + r.oddIn * r.lin[1] +
      r.readOut * r.lin[2] + r.readOut * r.lout[2], r.lin[3] + r.oddIn * r.lin[3] +
      r.oddIn * r.lin[2] + r.readOut * r.lin[3] + r.readOut * r.lout[3]]
    memRead (r.fp * r.om[2]) r.cnt[2] #v[r.lin[4] + r.oddIn * r.lin[4] + r.oddIn * r.lin[3] +
      r.readOut * r.lin[4] + r.readOut * r.lout[4], r.lin[5] + r.oddIn * r.lin[5] +
      r.oddIn * r.lin[4] + r.readOut * r.lin[5] + r.readOut * r.lout[5]]
    memRead (r.fp * r.om[3]) r.cnt[3] #v[r.lin[6] + r.oddIn * r.lin[6] + r.oddIn * r.lin[5] +
      r.readOut * r.lin[6] + r.readOut * r.lout[6], r.lin[7] + r.oddIn * r.lin[7] +
      r.oddIn * r.lin[6] + r.readOut * r.lin[7] + r.readOut * r.lout[7]]
    memRead (r.fp * (Expression.const (g ^ 0) * r.otail)) r.cnt[4] #v[r.lin[8] + r.oddIn * r.lin[8]
      + r.oddIn * r.lin[7] + r.readOut * r.lin[8] + r.readOut * r.lout[8], r.lin[9] +
      r.oddIn * r.lin[9] + r.oddIn * r.lin[8] + r.readOut * r.lin[9] + r.readOut * r.lout[9]]
    memRead (r.fp * (Expression.const (g ^ 1) * r.otail)) r.cnt[5] #v[r.lin[10] +
      r.oddIn * r.lin[10] + r.oddIn * r.lin[9] + r.readOut * r.lin[10] + r.readOut * r.lout[10],
      r.lin[11] + r.oddIn * r.lin[11] + r.oddIn * r.lin[10] + r.readOut * r.lin[11] +
      r.readOut * r.lout[11]]
    memRead (r.fp * (Expression.const (g ^ 2) * r.otail)) r.cnt[6] #v[r.lin[12] +
      r.oddIn * r.lin[12] + r.oddIn * r.lin[11] + r.readOut * r.lin[12] + r.readOut * r.lout[12],
      r.lin[13] + r.oddIn * r.lin[13] + r.oddIn * r.lin[12] + r.readOut * r.lin[13] +
      r.readOut * r.lout[13]]
    memRead (r.fp * (Expression.const (g ^ 3) * r.otail)) r.cnt[7] #v[r.lin[14] +
      r.oddIn * r.lin[14] + r.oddIn * r.lin[13] + r.readOut * r.lin[14] + r.readOut * r.lout[14],
      r.lin[15] + r.oddIn * r.lin[15] + r.oddIn * r.lin[14] + r.readOut * r.lin[15] +
      r.readOut * r.lout[15]]
    memRead (r.fp * r.ob8) r.cnt[8] #v[r.lin[16] + r.oddIn * r.lin[16] + r.oddIn * r.lin[15] +
      r.readOut * r.lin[16] + r.readOut * r.lout[16], r.free + r.oddIn * r.free +
      r.oddIn * r.lin[16]]
    memRead (r.fp * (Expression.const (g ^ 0) * r.ocap)) r.cnt[9] #v[r.lin[17] +
      r.readOut * r.lin[17] + r.readOut * r.lout[17], r.lin[18] + r.readOut * r.lin[18] +
      r.readOut * r.lout[18]]
    memRead (r.fp * (Expression.const (g ^ 1) * r.ocap)) r.cnt[10] #v[r.lin[19] +
      r.readOut * r.lin[19] + r.readOut * r.lout[19], r.lin[20] + r.readOut * r.lin[20] +
      r.readOut * r.lout[20]]
    memRead (r.fp * (Expression.const (g ^ 2) * r.ocap)) r.cnt[11] #v[r.lin[21] +
      r.readOut * r.lin[21] + r.readOut * r.lout[21], r.lin[22] + r.readOut * r.lin[22] +
      r.readOut * r.lout[22]]
    memRead (r.fp * (Expression.const (g ^ 3) * r.ocap)) r.cnt[12] #v[r.lin[23] +
      r.readOut * r.lin[23] + r.readOut * r.lout[23], r.lin[24] + r.readOut * r.lin[24] +
      r.readOut * r.lout[24]]
    memRead (r.fp * (Expression.const (g ^ 0) * r.oout)) r.cnt[13]
      #v[writeLimbC gpE r.lout r.oddOut r.win r.pad r.pieces 0 0,
      writeLimbC gpE r.lout r.oddOut r.win r.pad r.pieces 0 1]
    memReadIf r.outTwo (r.fp * (Expression.const (g ^ 1) * r.oout)) r.cnt[14]
      #v[writeLimbC gpE r.lout r.oddOut r.win r.pad r.pieces 1 0,
      writeLimbC gpE r.lout r.oddOut r.win r.pad r.pieces 1 1]
    memReadIf r.outAll (r.fp * (Expression.const (g ^ 2) * r.oout)) r.cnt[15]
      #v[writeLimbC gpE r.lout r.oddOut r.win r.pad r.pieces 2 0,
      writeLimbC gpE r.lout r.oddOut r.win r.pad r.pieces 2 1]
    memReadIf r.outAll (r.fp * (Expression.const (g ^ 3) * r.oout)) r.cnt[16]
      #v[writeLimbC gpE r.lout r.oddOut r.win r.pad r.pieces 3 0,
      writeLimbC gpE r.lout r.oddOut r.win r.pad r.pieces 3 1]
    memReadIf r.outAll (r.fp * (Expression.const (g ^ 4) * r.oout)) r.cnt[17]
      #v[writeLimbC gpE r.lout r.oddOut r.win r.pad r.pieces 4 0,
      writeLimbC gpE r.lout r.oddOut r.win r.pad r.pieces 4 1]
    memReadIf r.outAll (r.fp * (Expression.const (g ^ 5) * r.oout)) r.cnt[18]
      #v[writeLimbC gpE r.lout r.oddOut r.win r.pad r.pieces 5 0,
      writeLimbC gpE r.lout r.oddOut r.win r.pad r.pieces 5 1]
    memReadIf r.outAll (r.fp * (Expression.const (g ^ 6) * r.oout)) r.cnt[19]
      #v[writeLimbC gpE r.lout r.oddOut r.win r.pad r.pieces 6 0,
      writeLimbC gpE r.lout r.oddOut r.win r.pad r.pieces 6 1]
    memReadIf r.outAll (r.fp * (Expression.const (g ^ 7) * r.oout)) r.cnt[20]
      #v[writeLimbC gpE r.lout r.oddOut r.win r.pad r.pieces 7 0,
      writeLimbC gpE r.lout r.oddOut r.win r.pad r.pieces 7 1]
    memReadIf r.outAll (r.fp * (Expression.const (g ^ 8) * r.oout)) r.cnt[21]
      #v[writeLimbC gpE r.lout r.oddOut r.win r.pad r.pieces 8 0,
      writeLimbC gpE r.lout r.oddOut r.win r.pad r.pieces 8 1]
    memReadIf r.outAll (r.fp * (Expression.const (g ^ 9) * r.oout)) r.cnt[22]
      #v[writeLimbC gpE r.lout r.oddOut r.win r.pad r.pieces 9 0,
      writeLimbC gpE r.lout r.oddOut r.win r.pad r.pieces 9 1]
    memReadIf r.outAll (r.fp * (Expression.const (g ^ 10) * r.oout)) r.cnt[23]
      #v[writeLimbC gpE r.lout r.oddOut r.win r.pad r.pieces 10 0,
      writeLimbC gpE r.lout r.oddOut r.win r.pad r.pieces 10 1]
    memReadIf r.outAll (r.fp * (Expression.const (g ^ 11) * r.oout)) r.cnt[24]
      #v[writeLimbC gpE r.lout r.oddOut r.win r.pad r.pieces 11 0,
      writeLimbC gpE r.lout r.oddOut r.win r.pad r.pieces 11 1]
    memReadIf r.outAll (r.fp * (Expression.const (g ^ 12) * r.oout)) r.cnt[25]
      #v[writeLimbC gpE r.lout r.oddOut r.win r.pad r.pieces 12 0,
      writeLimbC gpE r.lout r.oddOut r.win r.pad r.pieces 12 1]
    pure next
  -- The push channels: their requirements are vacuous, the obligation is `Spec`. And the memory
  -- pull: a gated pull of multiplicity `flag` requires the flag to be `0` or `1`, which the
  -- constraints give.
  channelsWithRequirements := [StatePush.toRaw, MemPush.toRaw, BytecodePush.toRaw, MemPull.toRaw]
  requirementsChannelsLawful input offset := by req_lawful offset
  -- No assumption: the flags, the bindings and the fall-through hold whatever the output words hold.
  Spec r next data := (∃ mode, KeccakFlags r mode ∧ KeccakBindings (imageOf data).2 r mode) ∧
    next = Registers.next ⟨r.pc, r.fp⟩
  -- The local premise: the flags are a mode's, and the cells read and written are bound.
  ProverAssumptions r data _ := ∃ mode, KeccakFlags r mode ∧ KeccakBindings (imageOf data).2 r mode
  soundness := by
    circuit_proof_start [StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
      memRead, memReadIf, bytecodeRead]
    obtain ⟨_, _, hom, _, _, _, _, _, _, _, _, _, hwin, _, _, hlin, hlout, hpieces, _, _⟩ := h_input
    have e : ∀ {n : ℕ} (v : Vector (Expression K) n) (w : Vector K n),
        Vector.map (Expression.eval env) v = w → ∀ i (h : i < n), Expression.eval env v[i] = w[i] :=
      fun v w hv i h ↦ by rw [← hv, Vector.getElem_map]
    simp only [e _ _ hom, e _ _ hwin, e _ _ hlin, e _ _ hlout] at h_holds
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, hdec, h0, h1, h2, h3, h4, h5,
      h6, h7, h8, h9, h10, h11, h12, h13, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := h_holds
    exact keccak_free_sound (fun k ↦ by fin_cases k; exacts [b0, b1, b2, b3, b4, b5, b6, b7, b8,
        b9, b10, b11, b12, b13]) hdec
      (fun c ↦ by fin_cases c; exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12])
      h13 g1 fun h c hc ↦ by
        fin_cases c <;> simp at hc
        exacts [g2 h, g3 h, g4 h, g5 h, g6 h, g7 h, g8 h, g9 h, g10 h, g11 h, g12 h]
  completeness := by
    circuit_proof_start [StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
      memRead, memReadIf, bytecodeRead]
    obtain ⟨_, _, hom, _, _, _, _, _, _, _, _, _, hwin, _, _, hlin, hlout, hpieces, _, _⟩ := h_input
    have e : ∀ {n : ℕ} (v : Vector (Expression K) n) (w : Vector K n),
        Vector.map (Expression.eval env.toEnvironment) v = w →
          ∀ i (h : i < n), Expression.eval env.toEnvironment v[i] = w[i] :=
      fun v w hv i h ↦ by rw [← hv, Vector.getElem_map]
    simp only [e _ _ hom, e _ _ hwin, e _ _ hlin, e _ _ hlout]
    obtain ⟨mode, hf, hb⟩ := h_assumptions
    obtain ⟨fb, hdec, hrd, hw0, hw1, hall⟩ := keccak_free_complete hf hb
    refine ⟨fb 0, fb 1, fb 2, fb 3, fb 4, fb 5, fb 6, fb 7, fb 8, fb 9, fb 10, fb 11, fb 12, fb 13,
      hdec, ?_⟩
    refine ⟨hrd 0, hrd 1, hrd 2, hrd 3, hrd 4, hrd 5, hrd 6, hrd 7, hrd 8, hrd 9, hrd 10, hrd 11,
      hrd 12, hw0, hw1, ?_⟩
    exact ⟨fun h ↦ hall h 2 (by decide), fun h ↦ hall h 3 (by decide),
      fun h ↦ hall h 4 (by decide), fun h ↦ hall h 5 (by decide), fun h ↦ hall h 6 (by decide),
      fun h ↦ hall h 7 (by decide), fun h ↦ hall h 8 (by decide), fun h ↦ hall h 9 (by decide),
      fun h ↦ hall h 10 (by decide), fun h ↦ hall h 11 (by decide), fun h ↦ hall h 12 (by decide)⟩

/-- The `KECCAK` table: `keccakTableFree` sound under `KeccakRelation`, the Keccak reduction's
proof of the permutation on the row's lanes, for `KeccakSpec`. -/
def keccakTable : GeneralFormalCircuit K KeccakRow Registers :=
  { keccakTableFree with
    Assumptions r _ := KeccakRelation r
    Spec := KeccakSpec
    soundness := by
      intro offset env input_var input h_input h_assumptions h_holds
      obtain ⟨⟨hb, hnext⟩, hreq⟩ :=
        keccakTableFree.soundness offset env input_var input h_input trivial h_holds
      refine ⟨?_, hreq⟩
      rw [hnext]
      exact keccak_refines_of hb h_assumptions }

/-- The row's fourteen flags are bits, flag by flag. -/
def KeccakRow.FlagBits (r : KeccakRow K) : Prop :=
  r.oddIn * r.oddIn + r.oddIn = 0 ∧ r.oddOut * r.oddOut + r.oddOut = 0 ∧
    r.outTwo * r.outTwo + r.outTwo = 0 ∧ r.outAll * r.outAll + r.outAll = 0 ∧
    r.readOut * r.readOut + r.readOut = 0 ∧ r.win[0] * r.win[0] + r.win[0] = 0 ∧
    r.win[1] * r.win[1] + r.win[1] = 0 ∧ r.win[2] * r.win[2] + r.win[2] = 0 ∧
    r.win[3] * r.win[3] + r.win[3] = 0 ∧ r.win[4] * r.win[4] + r.win[4] = 0 ∧
    r.win[5] * r.win[5] + r.win[5] = 0 ∧ r.win[6] * r.win[6] + r.win[6] = 0 ∧
    r.win[7] * r.win[7] + r.win[7] = 0 ∧ r.pad * r.pad + r.pad = 0

/-- `FlagBits` is every flag a bit. -/
theorem KeccakRow.flagBits_iff (r : KeccakRow K) :
    r.FlagBits ↔ ∀ k : Fin 14, r.flags k * r.flags k + r.flags k = 0 := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ k
    fin_cases k
    exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9, h 10, h 11, h 12, h 13⟩

/-- The constraints of the `KECCAK` row circuit hold exactly when the row's flags are bits. -/
theorem keccak_constraints_iff (x : Var KeccakRow K) (env : Environment K) (n : ℕ)
    (r : KeccakRow K) (hx : eval env x = r) :
    ((keccakTable.main x).operations n).ConstraintsHold env ↔ r.FlagBits := by
  subst hx
  obtain ⟨pc, fp, om, otail, ob8, ocap, oout, oddIn, oddOut, outTwo, outAll, readOut, win, pad,
    free, lin, lout, pieces, cnt, rbc⟩ := x
  dsimp only [keccakTable, keccakTableFree]
  simp only [circuit_norm, memRead, memReadIf, bytecodeRead, -BitVec.reduceNeg]
  simp only [forall_eq_or_imp, forall_eq, Expression.eval, KeccakRow.FlagBits, Vector.getElem_map]

/-! ## Rows from executions -/

/-- The cells a `KECCAK` with these operands reads at `fp` over the image, the zero word where a
read fails. -/
noncomputable def keccakInputCells {κ : ℕ} (mem : MemoryImage κ) (fp : K) (om : Fin 4 → K)
    (otail ob8 ocap : K) (c : Fin 13) : E :=
  (mem.read (fp * keccakInputCellOffset om otail ob8 ocap c)).getD 0

/-- The row of an execution of `KECCAK om o_tail o_b8 o_cap o_out mode` from `(pc, fp)` over the
image `mem`, the honest prover's (`rowIn`): the registers, the operands, the mode's flags, the
state the cells read hold (`LeanVM.Prover.keccakInOdd`) and their free limb, the step's input
and output from it (`LeanVM.Prover.keccakInputOutput`: in place mode the preimage of the cells
read and those), the output's pieces, and the counts as parameters. Noncomputable: it reads the
image. -/
noncomputable def keccakRowOf {κ : ℕ} (mem : MemoryImage κ) (pc fp : K) (om : Fin 4 → K)
    (otail ob8 ocap oout : K) (mode : KeccakMode) (cnt : Vector K 26) (rbc : K) : KeccakRow K :=
  let input := keccakInputCells mem fp om otail ob8 ocap
  let inOdd := LeanVM.Prover.keccakInOdd mode
  let io := LeanVM.Prover.keccakInputOutput mode (stateOfCells input inOdd)
  let flag := fun k ↦ layoutFlagWord (mode.flags.getD k false)
  ⟨pc, fp, #v[om 0, om 1, om 2, om 3], otail, ob8, ocap, oout, flag 0, flag 1, flag 2, flag 3,
    flag 4, Vector.ofFn fun j : Fin 8 ↦ flag (5 + j), flag 13, freeLimb input inOdd,
    Vector.ofFn (stateLanes io.1), Vector.ofFn (stateLanes io.2), Vector.ofFn (statePieces io.2),
    cnt, rbc⟩

/-- The operands of `keccakRowOf` are the instruction's. -/
theorem keccakRowOf_oms {κ : ℕ} (mem : MemoryImage κ) (pc fp : K) (om : Fin 4 → K)
    (otail ob8 ocap oout : K) (mode : KeccakMode) (cnt : Vector K 26) (rbc : K) :
    (keccakRowOf mem pc fp om otail ob8 ocap oout mode cnt rbc).oms = om := by
  funext i; fin_cases i <;> rfl

/-- The flags of `keccakRowOf` are the mode's. -/
theorem keccakRowOf_flags {κ : ℕ} (mem : MemoryImage κ) (pc fp : K) (om : Fin 4 → K)
    (otail ob8 ocap oout : K) (mode : KeccakMode) (cnt : Vector K 26) (rbc : K) :
    KeccakFlags (keccakRowOf mem pc fp om otail ob8 ocap oout mode cnt rbc) mode := by
  intro k; fin_cases k <;> rfl

section RowOf

variable {κ : ℕ} (mem : MemoryImage κ) (pc fp : K) (om : Fin 4 → K) (otail ob8 ocap oout : K)
  (mode : KeccakMode) (cnt : Vector K 26) (rbc : K)

/-- The step's input and output `keccakRowOf` reads its lanes from. -/
noncomputable def keccakIO : KeccakState × KeccakState :=
  LeanVM.Prover.keccakInputOutput mode
    (stateOfCells (keccakInputCells mem fp om otail ob8 ocap) (LeanVM.Prover.keccakInOdd mode))

theorem keccakRowOf_inLanes :
    (keccakRowOf mem pc fp om otail ob8 ocap oout mode cnt rbc).inLanes =
      stateLanes (keccakIO mem fp om otail ob8 ocap mode).1 := by
  funext l; simp [keccakRowOf, keccakIO, KeccakRow.inLanes]

theorem keccakRowOf_outLanes :
    (keccakRowOf mem pc fp om otail ob8 ocap oout mode cnt rbc).outLanes =
      stateLanes (keccakIO mem fp om otail ob8 ocap mode).2 := by
  funext l; simp [keccakRowOf, keccakIO, KeccakRow.outLanes]

theorem keccakRowOf_pieceWords :
    (keccakRowOf mem pc fp om otail ob8 ocap oout mode cnt rbc).pieceWords =
      statePieces (keccakIO mem fp om otail ob8 ocap mode).2 := by
  funext p; simp [keccakRowOf, keccakIO, KeccakRow.pieceWords]

theorem keccakRowOf_free :
    (keccakRowOf mem pc fp om otail ob8 ocap oout mode cnt rbc).free =
      freeLimb (keccakInputCells mem fp om otail ob8 ocap) (LeanVM.Prover.keccakInOdd mode) := rfl

/-- In place mode the step's output is the state the cells read hold, and otherwise its input. -/
theorem keccakIO_read :
    (if mode.flags.getD 4 false then (keccakIO mem fp om otail ob8 ocap mode).2
      else (keccakIO mem fp om otail ob8 ocap mode).1) =
      stateOfCells (keccakInputCells mem fp om otail ob8 ocap) (LeanVM.Prover.keccakInOdd mode) := by
  cases mode <;> simp [keccakIO, LeanVM.Prover.keccakInputOutput, KeccakMode.flags]

/-- The lanes of `keccakRowOf` permute: its output lanes and pieces are those of Keccak-f[1600] of
its input lanes, given that the inverse permutation inverts it (place mode's input is the preimage
of the cells read). -/
theorem keccakRowOf_relation (hinv : ∀ S, keccakF1600 (LeanVM.Prover.keccakF1600Inv S) = S) :
    KeccakRelation (keccakRowOf mem pc fp om otail ob8 ocap oout mode cnt rbc) := by
  have hio : (keccakIO mem fp om otail ob8 ocap mode).2 =
      keccakF1600 (keccakIO mem fp om otail ob8 ocap mode).1 := by
    cases mode <;> simp [keccakIO, LeanVM.Prover.keccakInputOutput, hinv]
  rw [KeccakRelation, keccakRowOf_inLanes, keccakRowOf_outLanes, keccakRowOf_pieceWords,
    laneState_stateLanes, ← hio]
  exact ⟨rfl, rfl⟩

/-- A valid execution of `KECCAK` binds `keccakRowOf`, with any counts: its input cells are the
cells of the lanes they hold, and its written output cells are those its mode writes. -/
theorem keccakRowOf_bindings {next : Registers K}
    (hexec : execute mem ⟨pc, fp⟩ (.keccak om otail ob8 ocap oout mode) = some next) :
    KeccakBindings mem (keccakRowOf mem pc fp om otail ob8 ocap oout mode cnt rbc) mode := by
  obtain ⟨input, output, hin, hout, hcells, -⟩ :=
    (execute_keccak_eq_some_iff _ _ _ _ _ _ _ _ _).mp hexec
  dsimp only at hin hout
  have hinput : keccakInputCells mem fp om otail ob8 ocap = input := by
    funext c; simp [keccakInputCells, hin c]
  have hread := keccakIO_read mem fp om otail ob8 ocap mode
  rw [hinput] at hread
  refine ⟨fun c ↦ ?_, fun c hc ↦ ?_⟩
  · change mem.read (fp * keccakInputCellOffset
      (keccakRowOf mem pc fp om otail ob8 ocap oout mode cnt rbc).oms otail ob8 ocap c) = _
    rw [keccakRowOf_oms, hin c]
    congr 1
    rw [← laneCells_stateOfCells input (LeanVM.Prover.keccakInOdd mode)]
    cases mode <;>
      simp only [KeccakMode.flags, List.getD_cons_succ, List.getD_cons_zero, List.cons_append,
        Bool.false_eq_true, ↓reduceIte] at hread <;>
      simp only [KeccakRow.readCells, keccakRowOf_inLanes, keccakRowOf_outLanes, keccakRowOf_free,
        hinput, hread] <;>
      rfl
  · change mem.read (fp * (g ^ c.val * oout)) = _
    rw [hout c hc, hcells c hc]
    cases mode with
    | cells inOdd outOdd outCells =>
      simp only [KeccakMode.flags, List.getD_cons_succ, List.getD_cons_zero, List.cons_append,
        Bool.false_eq_true, ↓reduceIte] at hread
      simp only [keccakWrittenCells, KeccakRow.writtenCells, keccakRowOf_outLanes,
        cellsOfState_eq_laneCells, keccakIO, LeanVM.Prover.keccakInputOutput, hinput]
      rfl
    | window inOdd wide w =>
      simp only [keccakWrittenCells, KeccakRow.writtenCells, keccakRowOf_pieceWords,
        keccakRowOf_outLanes, windowCells_eq_pieceCells, cellsOfState_eq_laneCells, keccakIO,
        LeanVM.Prover.keccakInputOutput, hinput]
      rfl
    | place wide w =>
      simp only [keccakWrittenCells, KeccakRow.writtenCells, keccakRowOf_pieceWords,
        keccakRowOf_outLanes, windowCells_eq_pieceCells, cellsOfState_eq_laneCells, keccakIO,
        LeanVM.Prover.keccakInputOutput, hinput]
      rfl

end RowOf

/-- A valid execution of `KECCAK` is represented by `keccakRowOf`, with any counts
(`keccakRowOf_bindings`); its flags are the instruction's mode's. -/
theorem keccakRowOf_refines {κ : ℕ} {mem : MemoryImage κ} {pc fp : K} {om : Fin 4 → K}
    {otail ob8 ocap oout : K} {mode : KeccakMode} {next : Registers K}
    (hexec : execute mem ⟨pc, fp⟩ (.keccak om otail ob8 ocap oout mode) = some next)
    (cnt : Vector K 26) (rbc : K) :
    KeccakRefines mem (keccakRowOf mem pc fp om otail ob8 ocap oout mode cnt rbc) next :=
  ⟨mode, keccakRowOf_flags mem pc fp om otail ob8 ocap oout mode cnt rbc,
    keccakRowOf_bindings _ _ _ _ _ _ _ _ _ cnt rbc hexec, by
    rw [keccakRowOf_oms]; exact hexec⟩

/-- Every valid `KECCAK` execution has a satisfying row, from the execution alone. -/
theorem keccak_exec_complete {data : ProverData K} {pc fp : K} {om : Fin 4 → K}
    {otail ob8 ocap oout : K} {mode : KeccakMode} {next : Registers K}
    (hexec : execute (imageOf data).2 ⟨pc, fp⟩ (.keccak om otail ob8 ocap oout mode) = some next)
    (cnt : Vector K 26) (rbc : K) :
    ConstraintsHold.Completeness (rowEnv data)
      ((keccakTable.main (const (keccakRowOf (imageOf data).2 pc fp om otail ob8 ocap oout mode
        cnt rbc))).operations 0) := by
  obtain ⟨m, hf, hb, -⟩ := keccakRowOf_refines hexec cnt rbc
  exact (keccakTable.completeness 0 (rowEnv data) (const _)
    (by simp only [circuit_norm, keccakTable, keccakTableFree, memRead, memReadIf, bytecodeRead,
      -BitVec.reduceNeg])
    _ ProvableType.eval_const_prover ⟨m, hf, hb⟩).1

end LeanVM.Arithmetization
