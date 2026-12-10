/-
  LeanVM.Arithmetization.Tables.Keccak

  The `KECCAK` table: one Clean component per row, sound and complete for the row's bindings to an
  image under the flags its bytecode entry names; the permutation and the input and output words
  are the table's validity, which the verifier establishes outside the bus.
-/

module

public import LeanVM.Arithmetization.Tables.Basic
import LeanVM.Arithmetization.ReqLawful
public import LeanVM.Semantics.KeccakCells
public import Clean.Circuit.Formal
public import Clean.Utils.Tactics.CircuitProofStart
import Mathlib.Algebra.CharP.Two
public import LeanVM.Arithmetization.Channels
import LeanVM.GetElemDecide
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Abel



@[expose] public section

/-!
# The `KECCAK` table

The columns are `keccakColumns` (`Statement/Verifier/Layout.lean`, `keccak_columns` in
`crates/verifier/src/layout.rs`), the flushes `flushesKeccak`; the table has no constraints.

**The row** `KeccakRow` is the column list: `pc, fp`, the flag word `F` (`fword`), the fill limb
`fill1`; the operands `o_m₀, …, o_m₅` (`om`), `o_run`, `o_b8`, `o_cap`, `o_out`; the immediate; the
fill limb `fill0`; the 25 input lanes (`lin`), the 35 output words (`out`), the 41 input words
(`inw`: the flags, bits of `F`, then words of the lanes and of `fill1`); a memory count per cell
(`cnt`: the nine message cells, the four capacity cells, then the thirteen cells written) and the
bytecode count `rbc`.

**The flushes** are `flushesKeccak`'s: the state step, the bytecode read, the nine message cells
(cells `0` and `3` unless their gates, `memReadIf` on `1 + gate`), the four capacity cells, and the
thirteen gated writes (`memReadIf` on `w0 + st`, `w1 + st`, then `st`).

**The relation.** `KeccakBound mem r` binds the row to an image under the flags its flag word is
(`KeccakBindings`), given the row's input and output words (`KeccakRowValid`, the component's
assumption). The permutation is a fact about the table, the statement's `KeccakTableValid`.
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

/-! ## The row -/

/-- The `KECCAK` columns, in the order of `keccakColumns`. -/
structure KeccakRow (α : Type) where
  /-- The program counter. -/
  pc : α
  /-- The frame pointer. -/
  fp : α
  /-- The flag word `F`. -/
  fword : α
  /-- The fill limb `fill1`. -/
  fill1 : α
  /-- The operands `o_m₀, …, o_m₅` of the six addressed cells. -/
  om : Vector α 6
  /-- The operand `o_run`: two consecutive cells. -/
  orun : α
  /-- The operand `o_b8`. -/
  ob8 : α
  /-- The operand `o_cap`: the four capacity cells. -/
  ocap : α
  /-- The operand `o_out`: the cells written. -/
  oout : α
  /-- The immediate, added to cell `2`'s high limb. -/
  imm : α
  /-- The fill limb `fill0`. -/
  fill0 : α
  /-- The input state's lanes. -/
  lin : Vector α 25
  /-- The output words (`outputWords`). -/
  out : Vector α 35
  /-- The input words (`inputWords`). -/
  inw : Vector α 41
  /-- The read counts: the nine message cells, the four capacity cells, then the thirteen
  writes. -/
  cnt : Vector α 26
  /-- The read count of the bytecode entry at `pc`. -/
  rbc : α
  deriving ProvableStruct

/-- The input state of a row. -/
def KeccakRow.lanes (r : KeccakRow K) : KeccakState := Vector.ofFn fun l ↦ r.lin[l].lane

/-- Input word `v`, zero past them. -/
def KeccakRow.inwCol (r : KeccakRow K) (v : ℕ) : K := if h : v < 41 then r.inw[v] else 0

/-- Output word `w`, zero past them. -/
def KeccakRow.outCol (r : KeccakRow K) (w : ℕ) : K := if h : w < 35 then r.out[w] else 0

/-- **A row's words are its lanes'**: its output words are those of Keccak-f[1600] of its input
lanes, its input words those of its lanes, flag word and fill limb (the Keccak reduction). -/
def KeccakRowValid (r : KeccakRow K) : Prop :=
  (∀ w : Fin 35, r.out[w] = outputWordK (keccakF1600 r.lanes) w) ∧
    ∀ v : Fin 41, r.inw[v] = inputWordK r.lanes r.fword r.fill1 v

theorem laneK_lanes (r : KeccakRow K) {l : ℕ} (hl : l < 25) : laneK r.lanes l = r.lin[l] := by
  simp [laneK, KeccakRow.lanes, lane_ofFn _ hl]

/-! ## The flags -/

/-- A bit as a word. -/
def bitK (b : Bool) : K := if b then 1 else 0

theorem bitK_mul (b : Bool) (x : K) : bitK b * x = if b then x else 0 := by
  cases b <;> simp [bitK]

theorem mul_bitK (x : K) (b : Bool) : x * bitK b = if b then x else 0 := by
  cases b <;> simp [bitK]

theorem bitK_bit (b : Bool) : bitK b = 0 ∨ bitK b = 1 := by
  cases b <;> simp [bitK]

theorem eq_true_of_bitK {b : Bool} (h : bitK b = 1) : b = true := by
  cases b
  · exact absurd h (by simp [bitK])
  · rfl

/-- A flag word's flags as words: input word `k < 29` of a row whose flag word is the combination
`f`'s is `f`'s bit `k`. -/
theorem inputWordK_flag (L : KeccakState) (f : KeccakFlags) (fill1 : K) {k : ℕ} (hk : k < 29) :
    inputWordK L (keccakFlagWord f) fill1 k = bitK (keccakFlagBit f.toKeccakFlagBits k) := by
  rw [inputWordK_eq L _ fill1 (by omega), ← wordBit_keccakFlagWord f hk]
  have hw : inputWordWindows k = [⟨flagSlot, k, 1, 0⟩] := by
    simp [inputWordWindows, keccakFlagCount, hk]
  rw [hw]
  generalize (keccakFlagWord f).lane = x
  apply K.ext_lane
  simp only [wordOf, List.foldl_cons, List.foldl_nil, ↓reduceIte]
  have hk64 : (k.toUInt64).toNat = k := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
  have hb : (x >>> k.toUInt64 &&& 1).toNat = x.toNat / 2 ^ k % 2 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hk64, Nat.mod_eq_of_lt (by omega),
      Nat.shiftRight_eq_div_pow, UInt64.toNat_one, Nat.and_one_is_mod]
  unfold bitK wordBit
  apply UInt64.toNat_inj.mp
  rcases Nat.mod_two_eq_zero_or_one (x.toNat / 2 ^ k) with h | h <;> simp_all

/-- What valid flags say of the cells written: a stream write and a truncated second cell are in
the even layout with no state written, and the state written excludes the digest's cells. -/
theorem KeccakFlagBits.write_facts {f : KeccakFlagBits} (h : f.valid = true) :
    (f.sw.isSome = true → f.trunc = false ∧ f.outOdd = false ∧ f.st = false) ∧
      (f.trunc = true → f.outOdd = false ∧ f.st = false) ∧
      (f.st = true → f.w0 = false ∧ f.w1 = false) := by
  obtain ⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩ := f
  revert h
  cases w0 <;> cases w1 <;> cases trunc <;> cases st <;> cases outOdd <;> rcases sw with _ | s <;>
    simp [KeccakFlagBits.valid]

/-! ## The relation -/

/-- The row's bindings to an image under the flags `f`. -/
structure KeccakBindings {κ : ℕ} (mem : MemoryImage κ) (r : KeccakRow K) (f : KeccakFlags) :
    Prop where
  /-- Each cell the flags read holds the row's cell (`rowCells`). -/
  cells : ∀ c : Fin 13, f.unread c = false →
    mem.read (r.fp * keccakCellOffset r.om r.orun r.ob8 r.ocap c) =
      some (rowCells f.toKeccakFlagBits r.lanes r.inwCol r.fill0 r.imm c)
  /-- Each cell the flags write holds the row's written cell (`writeCell`). -/
  writes : ∀ c : Fin 13, f.writes c = true →
    mem.read (r.fp * (g ^ c.val * r.oout)) =
      some (writeCell f.toKeccakFlagBits r.outCol r.inwCol r.fill0 r.fill1 c)

/-- The row's flag word is a combination's and the row is bound to the image under it. -/
def KeccakBound {κ : ℕ} (mem : MemoryImage κ) (r : KeccakRow K) : Prop :=
  ∃ f : KeccakFlags, r.fword = keccakFlagWord f ∧ KeccakBindings mem r f

/-- The table's `Spec`: the row is bound over the image the prover data names, and it pushes the
successor `(g·pc, fp)`. -/
def KeccakSpec (r : KeccakRow K) (next : Registers K) (data : ProverData K) : Prop :=
  KeccakBound (imageOf data).2 r ∧ next = Registers.next ⟨r.pc, r.fp⟩

/-! ## Proof helpers -/

/-- The tuple of a `KECCAK` bytecode read, flat. -/
theorem keccak_tuple (c o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 : K) :
    #v[c] ++ #v[o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11] =
      #v[c, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11] :=
  Vector.toArray_inj.mp (List.append_toArray _ _)

/-- A decoding `KECCAK` tuple's flag word is a combination's. -/
theorem keccak_flags_of_decode {o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 w i : K} {ins : LeanIsaInstruction}
    (h : decode #v[Opcode.keccak.busCode, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, w, i] =
      some ins) : ∃ f, w = keccakFlagWord f := by
  simp only [decode, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ, opcode?_code] at h
  rcases hf : keccakFlags? w with _ | f <;> simp only [hf, reduceCtorEq] at h
  exact ⟨f, keccakFlags?_eq_some_iff.mp hf⟩

/-- The bytecode tuple of a row is `busEntry` of its instruction. -/
theorem keccak_entry (om : Vector K 6) (orun ob8 ocap oout imm : K) (f : KeccakFlags) :
    #v[Opcode.keccak.busCode] ++ #v[om[0], om[1], om[2], om[3], om[4], om[5], orun, ob8, ocap,
      oout, keccakFlagWord f, imm] = busEntry (.keccak om orun ob8 ocap oout imm f) :=
  Vector.toArray_inj.mp (List.append_toArray _ _)

/-- The thirteen cells the circuit reads, of the lanes `L` and the input words `W`
(`flushesKeccak`). -/
def keccakCells (L : Vector K 25) (W : Vector K 41) (fill0 imm : K) : Fin 13 → E
  | 0 => ⟨L[0] + W[0] * L[0] + W[0] * fill0 + W[20] * fill0 + W[21] * fill0 + W[22] * fill0 + W[23] * fill0 + W[24] * fill0 + W[25] * fill0 + W[26] * fill0 + W[27] * fill0,
    L[1] + W[0] * L[1] + W[0] * L[0]⟩
  | 1 => ⟨L[2] + W[0] * L[2] + W[0] * L[1] + W[19] * W[29],
    L[3] + W[0] * L[3] + W[0] * L[2]⟩
  | 2 => ⟨L[4] + W[0] * L[4] + W[0] * L[3] + W[6] * L[3] + W[6] * W[32],
    L[5] + W[0] * L[5] + W[0] * L[4] + imm + W[11] * L[4] + (g ^ 8) * (W[11] * W[33]) + W[12] * L[4] + (g ^ 7) * (W[12] * W[33]) + W[13] * L[4] + (g ^ 6) * (W[13] * W[33]) + W[14] * L[4] + (g ^ 5) * (W[14] * W[33]) + W[15] * L[4] + (g ^ 4) * (W[15] * W[33]) + W[16] * L[4] + (g ^ 3) * (W[16] * W[33]) + W[17] * L[4] + (g ^ 2) * (W[17] * W[33]) + W[18] * L[4] + (g ^ 1) * (W[18] * W[33])⟩
  | 3 => ⟨L[6] + W[0] * L[6] + W[0] * L[5] + W[10] * L[5] + W[10] * W[38],
    L[7] + W[0] * L[7] + W[0] * L[6] + W[10] * L[6] + W[10] * W[39]⟩
  | 4 => ⟨L[8] + W[0] * L[8] + W[0] * L[7] + W[7] * W[30] + (g ^ 16) * W[8] + W[28] * W[37] + (g ^ 48) * W[28] + W[9] * L[7] + W[9] * W[30] + W[10] * L[7] + W[10] * W[40],
    L[9] + W[0] * L[9] + W[0] * L[8] + W[9] * L[8] + W[10] * L[8]⟩
  | 5 => ⟨L[10] + W[0] * L[10] + W[0] * L[9] + W[9] * W[31] + W[10] * W[31],
    L[11] + W[0] * L[11] + W[0] * L[10]⟩
  | 6 => ⟨L[12] + W[0] * L[12] + W[0] * L[11],
    L[13] + W[0] * L[13] + W[0] * L[12]⟩
  | 7 => ⟨L[14] + W[0] * L[14] + W[0] * L[13],
    L[15] + W[0] * L[15] + W[0] * L[14]⟩
  | 8 => ⟨L[16] + W[0] * L[16] + W[0] * L[15],
    fill0 + W[0] * fill0 + W[0] * L[16]⟩
  | 9 => ⟨L[17],
    L[18]⟩
  | 10 => ⟨L[19],
    L[20]⟩
  | 11 => ⟨L[21],
    L[22]⟩
  | 12 => ⟨L[23],
    L[24]⟩

/-- The thirteen cells the circuit writes from `[o_out]` (`flushesKeccak`). -/
def keccakWrites (O : Vector K 35) (W : Vector K 41) (fill0 fill1 : K) : Fin 13 → E
  | 0 => ⟨O[0] + W[5] * O[0] + W[20] * (O[0] + O[0]) + W[21] * (O[28] + W[34] + O[0]) + W[22] * (O[27] + W[35] + O[0]) + W[23] * (O[26] + W[36] + O[0]) + W[24] * (fill0 + O[0]) + W[25] * (fill0 + O[0]) + W[26] * (fill0 + O[0]) + W[27] * (fill0 + O[0]),
    O[1] + W[5] * O[1] + W[5] * O[0] + W[20] * (O[1] + O[1]) + W[21] * (O[31] + O[1]) + W[22] * (O[30] + O[1]) + W[23] * (O[29] + O[1]) + W[24] * (O[0] + O[1]) + W[25] * (O[28] + W[34] + O[1]) + W[26] * (O[27] + W[35] + O[1]) + W[27] * (O[26] + W[36] + O[1])⟩
  | 1 => ⟨O[2] + W[5] * O[2] + W[5] * O[1] + W[3] * O[2] + W[3] * O[25] + W[20] * (O[25] + fill1 + W[34] + O[2]) + W[21] * (O[34] + fill1 + W[35] + O[2]) + W[22] * (O[33] + fill1 + W[36] + O[2]) + W[23] * (O[32] + O[2]) + W[24] * (O[1] + O[2]) + W[25] * (O[31] + O[2]) + W[26] * (O[30] + O[2]) + W[27] * (O[29] + O[2]),
    O[3] + W[5] * O[3] + W[5] * O[2] + W[3] * O[3] + W[20] * (fill0 + O[3]) + W[21] * (fill0 + O[3]) + W[22] * (fill0 + O[3]) + W[23] * (fill0 + O[3]) + W[24] * (O[25] + fill1 + W[34] + O[3]) + W[25] * (O[34] + fill1 + W[35] + O[3]) + W[26] * (O[33] + fill1 + W[36] + O[3]) + W[27] * (O[32] + O[3])⟩
  | 2 => ⟨O[4] + W[5] * O[4] + W[5] * O[3],
    O[5] + W[5] * O[5] + W[5] * O[4]⟩
  | 3 => ⟨O[6] + W[5] * O[6] + W[5] * O[5],
    O[7] + W[5] * O[7] + W[5] * O[6]⟩
  | 4 => ⟨O[8] + W[5] * O[8] + W[5] * O[7],
    O[9] + W[5] * O[9] + W[5] * O[8]⟩
  | 5 => ⟨O[10] + W[5] * O[10] + W[5] * O[9],
    O[11] + W[5] * O[11] + W[5] * O[10]⟩
  | 6 => ⟨O[12] + W[5] * O[12] + W[5] * O[11],
    O[13] + W[5] * O[13] + W[5] * O[12]⟩
  | 7 => ⟨O[14] + W[5] * O[14] + W[5] * O[13],
    O[15] + W[5] * O[15] + W[5] * O[14]⟩
  | 8 => ⟨O[16] + W[5] * O[16] + W[5] * O[15],
    W[5] * O[16]⟩
  | 9 => ⟨O[17],
    O[18]⟩
  | 10 => ⟨O[19],
    O[20]⟩
  | 11 => ⟨O[21],
    O[22]⟩
  | 12 => ⟨O[23],
    O[24]⟩

/-- A column vector read as a function, zero past it. -/
def colOf {n : ℕ} (V : Vector K n) (i : ℕ) : K := if h : i < n then V[i] else 0

private theorem ofLane_lane' (a : K) : K.ofLane a.lane = a := rfl

set_option hygiene false in
/-- Rewrites a cell's flag columns by the flags `h` and unfolds `rowCells`. -/
local macro "cell_simp" : tactic => `(tactic| simp (disch := omega) [keccakCells, rowCells,
  cellLanes, rowLimb, cellExtra, laneK, lane_ofFn, colOf, h, bitK_mul, mul_bitK, iwLo16In2,
  iwUswIn3, iwVswIn4, iwLo16In7, iwLo32In9, iwMidIn7, iwR58, keccakFlagCount,
  CharTwo.add_self_eq_zero, ofLane_lane'] <;> (try split_ifs) <;>
  first | trivial | exact ⟨trivial, trivial⟩ | (constructor <;> abel) | abel)

set_option hygiene false in
/-- Rewrites the writes' flag columns by the flags `h` and unfolds `writeCell`. -/
local macro "write_simp" : tactic => `(tactic| (simp (disch := omega) [keccakWrites, writeCell,
  streamLimbs, outLimb, cellLanes, colOf, h, bitK_mul, iwFillLo, keccakFlagCount] <;>
  simp only [add_assoc, add_comm, add_left_comm, CharTwo.add_self_eq_zero, CharTwo.add_cancel_left,
    add_zero, zero_add, and_self]))

private theorem keccakCells_eq_0_false (f : KeccakFlags) (L : Vector K 25) (W : Vector K 41) (fill0 imm : K)
    (hW : ∀ k (hk : k < 29), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k))
    (ho : f.odd = false) :
    keccakCells L W fill0 imm 0 =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf W) fill0 imm 0 := by
  have h := fun k (hk : k < 29) ↦ hW k hk
  obtain ⟨⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  subst ho
  simp only [keccakFlagBit] at h
  rcases sw with _ | ⟨u, hu⟩ <;> try interval_cases u
  all_goals cell_simp

private theorem keccakCells_eq_0_true (f : KeccakFlags) (L : Vector K 25) (W : Vector K 41) (fill0 imm : K)
    (hW : ∀ k (hk : k < 29), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k))
    (ho : f.odd = true) :
    keccakCells L W fill0 imm 0 =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf W) fill0 imm 0 := by
  have h := fun k (hk : k < 29) ↦ hW k hk
  obtain ⟨⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  subst ho
  simp only [keccakFlagBit] at h
  rcases sw with _ | ⟨u, hu⟩ <;> try interval_cases u
  all_goals cell_simp

private theorem keccakCells_eq_1 (f : KeccakFlags) (L : Vector K 25) (W : Vector K 41) (fill0 imm : K)
    (hW : ∀ k (hk : k < 29), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) :
    keccakCells L W fill0 imm 1 =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf W) fill0 imm 1 := by
  have h := fun k (hk : k < 29) ↦ hW k hk
  obtain ⟨⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [keccakFlagBit] at h
  cases odd <;> cell_simp

private theorem keccakCells_eq_2_false (f : KeccakFlags) (L : Vector K 25) (W : Vector K 41) (fill0 imm : K)
    (hW : ∀ k (hk : k < 29), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k))
    (ho : f.odd = false) :
    keccakCells L W fill0 imm 2 =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf W) fill0 imm 2 := by
  have h := fun k (hk : k < 29) ↦ hW k hk
  obtain ⟨⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  subst ho
  simp only [keccakFlagBit] at h
  rcases shift with _ | ⟨t, ht⟩ <;> try interval_cases t
  all_goals cell_simp

private theorem keccakCells_eq_2_true (f : KeccakFlags) (L : Vector K 25) (W : Vector K 41) (fill0 imm : K)
    (hW : ∀ k (hk : k < 29), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k))
    (ho : f.odd = true) :
    keccakCells L W fill0 imm 2 =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf W) fill0 imm 2 := by
  have h := fun k (hk : k < 29) ↦ hW k hk
  obtain ⟨⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  subst ho
  simp only [keccakFlagBit] at h
  rcases shift with _ | ⟨t, ht⟩ <;> try interval_cases t
  all_goals cell_simp

private theorem keccakCells_eq_3 (f : KeccakFlags) (L : Vector K 25) (W : Vector K 41) (fill0 imm : K)
    (hW : ∀ k (hk : k < 29), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) :
    keccakCells L W fill0 imm 3 =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf W) fill0 imm 3 := by
  have h := fun k (hk : k < 29) ↦ hW k hk
  obtain ⟨⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [keccakFlagBit] at h
  cases odd <;> cell_simp

private theorem keccakCells_eq_4 (f : KeccakFlags) (L : Vector K 25) (W : Vector K 41) (fill0 imm : K)
    (hW : ∀ k (hk : k < 29), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) :
    keccakCells L W fill0 imm 4 =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf W) fill0 imm 4 := by
  have h := fun k (hk : k < 29) ↦ hW k hk
  obtain ⟨⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [keccakFlagBit] at h
  cases odd <;> cell_simp

private theorem keccakCells_eq_5 (f : KeccakFlags) (L : Vector K 25) (W : Vector K 41) (fill0 imm : K)
    (hW : ∀ k (hk : k < 29), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) :
    keccakCells L W fill0 imm 5 =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf W) fill0 imm 5 := by
  have h := fun k (hk : k < 29) ↦ hW k hk
  obtain ⟨⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [keccakFlagBit] at h
  cases odd <;> cell_simp

private theorem keccakCells_eq_6 (f : KeccakFlags) (L : Vector K 25) (W : Vector K 41) (fill0 imm : K)
    (hW : ∀ k (hk : k < 29), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) :
    keccakCells L W fill0 imm 6 =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf W) fill0 imm 6 := by
  have h := fun k (hk : k < 29) ↦ hW k hk
  obtain ⟨⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [keccakFlagBit] at h
  cases odd <;> cell_simp

private theorem keccakCells_eq_7 (f : KeccakFlags) (L : Vector K 25) (W : Vector K 41) (fill0 imm : K)
    (hW : ∀ k (hk : k < 29), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) :
    keccakCells L W fill0 imm 7 =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf W) fill0 imm 7 := by
  have h := fun k (hk : k < 29) ↦ hW k hk
  obtain ⟨⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [keccakFlagBit] at h
  cases odd <;> cell_simp

private theorem keccakCells_eq_8 (f : KeccakFlags) (L : Vector K 25) (W : Vector K 41) (fill0 imm : K)
    (hW : ∀ k (hk : k < 29), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) :
    keccakCells L W fill0 imm 8 =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf W) fill0 imm 8 := by
  have h := fun k (hk : k < 29) ↦ hW k hk
  obtain ⟨⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [keccakFlagBit] at h
  cases odd <;> cell_simp

private theorem keccakCells_eq_9 (f : KeccakFlags) (L : Vector K 25) (W : Vector K 41) (fill0 imm : K)
    (hW : ∀ k (hk : k < 29), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) :
    keccakCells L W fill0 imm 9 =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf W) fill0 imm 9 := by
  have h := fun k (hk : k < 29) ↦ hW k hk
  obtain ⟨⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [keccakFlagBit] at h
  cases odd <;> cell_simp

private theorem keccakCells_eq_10 (f : KeccakFlags) (L : Vector K 25) (W : Vector K 41) (fill0 imm : K)
    (hW : ∀ k (hk : k < 29), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) :
    keccakCells L W fill0 imm 10 =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf W) fill0 imm 10 := by
  have h := fun k (hk : k < 29) ↦ hW k hk
  obtain ⟨⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [keccakFlagBit] at h
  cases odd <;> cell_simp

private theorem keccakCells_eq_11 (f : KeccakFlags) (L : Vector K 25) (W : Vector K 41) (fill0 imm : K)
    (hW : ∀ k (hk : k < 29), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) :
    keccakCells L W fill0 imm 11 =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf W) fill0 imm 11 := by
  have h := fun k (hk : k < 29) ↦ hW k hk
  obtain ⟨⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [keccakFlagBit] at h
  cases odd <;> cell_simp

private theorem keccakCells_eq_12 (f : KeccakFlags) (L : Vector K 25) (W : Vector K 41) (fill0 imm : K)
    (hW : ∀ k (hk : k < 29), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) :
    keccakCells L W fill0 imm 12 =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf W) fill0 imm 12 := by
  have h := fun k (hk : k < 29) ↦ hW k hk
  obtain ⟨⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [keccakFlagBit] at h
  cases odd <;> cell_simp

/-- **The circuit's cells are the row's** (`rowCells`), under flags that are a combination's
bits. -/
theorem keccakCells_eq (f : KeccakFlags) (L : Vector K 25) (W : Vector K 41) (fill0 imm : K)
    (hW : ∀ k (hk : k < 29), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) (c : Fin 13) :
    keccakCells L W fill0 imm c =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf W) fill0 imm c := by
  cases ho : f.odd <;> fin_cases c
  exacts [keccakCells_eq_0_false f L W fill0 imm hW ho,
    keccakCells_eq_1 f L W fill0 imm hW,
    keccakCells_eq_2_false f L W fill0 imm hW ho,
    keccakCells_eq_3 f L W fill0 imm hW,
    keccakCells_eq_4 f L W fill0 imm hW,
    keccakCells_eq_5 f L W fill0 imm hW,
    keccakCells_eq_6 f L W fill0 imm hW,
    keccakCells_eq_7 f L W fill0 imm hW,
    keccakCells_eq_8 f L W fill0 imm hW,
    keccakCells_eq_9 f L W fill0 imm hW,
    keccakCells_eq_10 f L W fill0 imm hW,
    keccakCells_eq_11 f L W fill0 imm hW,
    keccakCells_eq_12 f L W fill0 imm hW,
    keccakCells_eq_0_true f L W fill0 imm hW ho,
    keccakCells_eq_1 f L W fill0 imm hW,
    keccakCells_eq_2_true f L W fill0 imm hW ho,
    keccakCells_eq_3 f L W fill0 imm hW,
    keccakCells_eq_4 f L W fill0 imm hW,
    keccakCells_eq_5 f L W fill0 imm hW,
    keccakCells_eq_6 f L W fill0 imm hW,
    keccakCells_eq_7 f L W fill0 imm hW,
    keccakCells_eq_8 f L W fill0 imm hW,
    keccakCells_eq_9 f L W fill0 imm hW,
    keccakCells_eq_10 f L W fill0 imm hW,
    keccakCells_eq_11 f L W fill0 imm hW,
    keccakCells_eq_12 f L W fill0 imm hW]

private theorem keccakWrites_eq_0 (f : KeccakFlags) (O : Vector K 35) (W : Vector K 41)
    (fill0 fill1 : K) (hW : ∀ k (hk : k < 29), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) :
    keccakWrites O W fill0 fill1 0 = writeCell f.toKeccakFlagBits (colOf O) (colOf W) fill0 fill1 0 := by
  have h := fun k (hk : k < 29) ↦ hW k hk
  have hf := KeccakFlagBits.write_facts f.valid
  obtain ⟨⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [keccakFlagBit] at h
  rcases sw with _ | ⟨u, hu⟩
  · cases outOdd <;> write_simp
  · obtain ⟨rfl, rfl, -⟩ := hf.1 rfl
    interval_cases u <;> write_simp

private theorem keccakWrites_eq_1 (f : KeccakFlags) (O : Vector K 35) (W : Vector K 41)
    (fill0 fill1 : K) (hW : ∀ k (hk : k < 29), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) :
    keccakWrites O W fill0 fill1 1 = writeCell f.toKeccakFlagBits (colOf O) (colOf W) fill0 fill1 1 := by
  have h := fun k (hk : k < 29) ↦ hW k hk
  have hf := KeccakFlagBits.write_facts f.valid
  obtain ⟨⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [keccakFlagBit] at h
  rcases sw with _ | ⟨u, hu⟩
  · cases trunc
    · cases outOdd <;> write_simp
    · obtain ⟨rfl, -⟩ := hf.2.1 rfl
      write_simp
  · obtain ⟨rfl, rfl, -⟩ := hf.1 rfl
    interval_cases u <;> write_simp

private theorem keccakWrites_eq_rest (f : KeccakFlags) (O : Vector K 35) (W : Vector K 41)
    (fill0 fill1 : K) (hW : ∀ k (hk : k < 29), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k))
    (c : Fin 13) (hc : 2 ≤ c.val) :
    keccakWrites O W fill0 fill1 c = writeCell f.toKeccakFlagBits (colOf O) (colOf W) fill0 fill1 c := by
  have h := fun k (hk : k < 29) ↦ hW k hk
  obtain ⟨⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [keccakFlagBit] at h
  fin_cases c
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  all_goals rcases sw with _ | s <;> cases outOdd <;> write_simp

/-- **The circuit's writes are the row's** (`writeCell`), under flags that are a combination's
bits. -/
theorem keccakWrites_eq (f : KeccakFlags) (O : Vector K 35) (W : Vector K 41) (fill0 fill1 : K)
    (hW : ∀ k (hk : k < 29), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) (c : Fin 13) :
    keccakWrites O W fill0 fill1 c = writeCell f.toKeccakFlagBits (colOf O) (colOf W) fill0 fill1 c := by
  rcases c with ⟨_ | _ | c, hc⟩
  · exact keccakWrites_eq_0 f O W fill0 fill1 hW
  · exact keccakWrites_eq_1 f O W fill0 fill1 hW
  · exact keccakWrites_eq_rest f O W fill0 fill1 hW _ (by simp)

/-- The read gates, `1 + dig` and `1 + start`, and the write gates, `w0 + st`, `w1 + st` and `st`,
are bits: whether the cell is read, and whether it is written. -/
theorem keccak_gates (f : KeccakFlags) (W : Vector K 41)
    (hW : ∀ k (hk : k < 29), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) :
    1 + W[19] = bitK !f.dig ∧ 1 + W[7] = bitK !f.start ∧ W[1] + W[4] = bitK (f.writes 0) ∧
      W[2] + W[4] = bitK (f.writes 1) ∧ W[4] = bitK f.st := by
  rw [hW 19 (by decide), hW 7 (by decide), hW 1 (by decide), hW 2 (by decide), hW 4 (by decide)]
  have hf := (KeccakFlagBits.write_facts f.valid).2.2
  obtain ⟨⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [keccakFlagBit, KeccakFlagBits.writes]
  cases dig <;> cases start <;> cases st <;> cases w0 <;> cases w1 <;>
    simp_all [bitK, CharTwo.add_self_eq_zero]

/-- **A row's bindings, from what its circuit checks**: under its words (`KeccakRowValid`), the
decoded bytecode entry and the reads its gates make give the flags and the bindings, and its gates
are bits. -/
theorem keccak_bound_of {κ : ℕ} {mem : MemoryImage κ} {pc fp F fill1 orun ob8 ocap oout imm fill0 rbc : K}
    {om : Vector K 6} {L : Vector K 25} {O : Vector K 35} {W : Vector K 41} {cnt : Vector K 26}
    (hv : KeccakRowValid ⟨pc, fp, F, fill1, om, orun, ob8, ocap, oout, imm, fill0, L, O, W, cnt, rbc⟩)
    {ins : LeanIsaInstruction}
    (hdec : decode (#v[Opcode.keccak.busCode] ++ #v[om[0], om[1], om[2], om[3], om[4], om[5], orun,
      ob8, ocap, oout, F, imm]) = some ins)
    (h0 : 1 + W[19] = 1 → mem.read (fp * om[0]) = some ⟨L[0] + W[0] * L[0] + W[0] * fill0 + W[20] * fill0 + W[21] * fill0 + W[22] * fill0 + W[23] * fill0 + W[24] * fill0 + W[25] * fill0 + W[26] * fill0 + W[27] * fill0,
      L[1] + W[0] * L[1] + W[0] * L[0]⟩)
    (h1 : mem.read (fp * om[1]) = some ⟨L[2] + W[0] * L[2] + W[0] * L[1] + W[19] * W[29],
      L[3] + W[0] * L[3] + W[0] * L[2]⟩)
    (h2 : mem.read (fp * om[2]) = some ⟨L[4] + W[0] * L[4] + W[0] * L[3] + W[6] * L[3] + W[6] * W[32],
      L[5] + W[0] * L[5] + W[0] * L[4] + imm + W[11] * L[4] + (g ^ 8) * (W[11] * W[33]) + W[12] * L[4] + (g ^ 7) * (W[12] * W[33]) + W[13] * L[4] + (g ^ 6) * (W[13] * W[33]) + W[14] * L[4] + (g ^ 5) * (W[14] * W[33]) + W[15] * L[4] + (g ^ 4) * (W[15] * W[33]) + W[16] * L[4] + (g ^ 3) * (W[16] * W[33]) + W[17] * L[4] + (g ^ 2) * (W[17] * W[33]) + W[18] * L[4] + (g ^ 1) * (W[18] * W[33])⟩)
    (h3 : 1 + W[7] = 1 → mem.read (fp * om[3]) = some ⟨L[6] + W[0] * L[6] + W[0] * L[5] + W[10] * L[5] + W[10] * W[38],
      L[7] + W[0] * L[7] + W[0] * L[6] + W[10] * L[6] + W[10] * W[39]⟩)
    (h4 : mem.read (fp * om[4]) = some ⟨L[8] + W[0] * L[8] + W[0] * L[7] + W[7] * W[30] + (g ^ 16) * W[8] + W[28] * W[37] + (g ^ 48) * W[28] + W[9] * L[7] + W[9] * W[30] + W[10] * L[7] + W[10] * W[40],
      L[9] + W[0] * L[9] + W[0] * L[8] + W[9] * L[8] + W[10] * L[8]⟩)
    (h5 : mem.read (fp * om[5]) = some ⟨L[10] + W[0] * L[10] + W[0] * L[9] + W[9] * W[31] + W[10] * W[31],
      L[11] + W[0] * L[11] + W[0] * L[10]⟩)
    (h6 : mem.read (fp * ((g ^ 0) * orun)) = some ⟨L[12] + W[0] * L[12] + W[0] * L[11],
      L[13] + W[0] * L[13] + W[0] * L[12]⟩)
    (h7 : mem.read (fp * ((g ^ 1) * orun)) = some ⟨L[14] + W[0] * L[14] + W[0] * L[13],
      L[15] + W[0] * L[15] + W[0] * L[14]⟩)
    (h8 : mem.read (fp * ob8) = some ⟨L[16] + W[0] * L[16] + W[0] * L[15],
      fill0 + W[0] * fill0 + W[0] * L[16]⟩)
    (h9 : mem.read (fp * ((g ^ 0) * ocap)) = some ⟨L[17],
      L[18]⟩)
    (h10 : mem.read (fp * ((g ^ 1) * ocap)) = some ⟨L[19],
      L[20]⟩)
    (h11 : mem.read (fp * ((g ^ 2) * ocap)) = some ⟨L[21],
      L[22]⟩)
    (h12 : mem.read (fp * ((g ^ 3) * ocap)) = some ⟨L[23],
      L[24]⟩)
    (w0 : W[1] + W[4] = 1 → mem.read (fp * ((g ^ 0) * oout)) = some ⟨O[0] + W[5] * O[0] + W[20] * (O[0] + O[0]) + W[21] * (O[28] + W[34] + O[0]) + W[22] * (O[27] + W[35] + O[0]) + W[23] * (O[26] + W[36] + O[0]) + W[24] * (fill0 + O[0]) + W[25] * (fill0 + O[0]) + W[26] * (fill0 + O[0]) + W[27] * (fill0 + O[0]),
      O[1] + W[5] * O[1] + W[5] * O[0] + W[20] * (O[1] + O[1]) + W[21] * (O[31] + O[1]) + W[22] * (O[30] + O[1]) + W[23] * (O[29] + O[1]) + W[24] * (O[0] + O[1]) + W[25] * (O[28] + W[34] + O[1]) + W[26] * (O[27] + W[35] + O[1]) + W[27] * (O[26] + W[36] + O[1])⟩)
    (w1 : W[2] + W[4] = 1 → mem.read (fp * ((g ^ 1) * oout)) = some ⟨O[2] + W[5] * O[2] + W[5] * O[1] + W[3] * O[2] + W[3] * O[25] + W[20] * (O[25] + fill1 + W[34] + O[2]) + W[21] * (O[34] + fill1 + W[35] + O[2]) + W[22] * (O[33] + fill1 + W[36] + O[2]) + W[23] * (O[32] + O[2]) + W[24] * (O[1] + O[2]) + W[25] * (O[31] + O[2]) + W[26] * (O[30] + O[2]) + W[27] * (O[29] + O[2]),
      O[3] + W[5] * O[3] + W[5] * O[2] + W[3] * O[3] + W[20] * (fill0 + O[3]) + W[21] * (fill0 + O[3]) + W[22] * (fill0 + O[3]) + W[23] * (fill0 + O[3]) + W[24] * (O[25] + fill1 + W[34] + O[3]) + W[25] * (O[34] + fill1 + W[35] + O[3]) + W[26] * (O[33] + fill1 + W[36] + O[3]) + W[27] * (O[32] + O[3])⟩)
    (w2 : W[4] = 1 → mem.read (fp * ((g ^ 2) * oout)) = some ⟨O[4] + W[5] * O[4] + W[5] * O[3],
      O[5] + W[5] * O[5] + W[5] * O[4]⟩)
    (w3 : W[4] = 1 → mem.read (fp * ((g ^ 3) * oout)) = some ⟨O[6] + W[5] * O[6] + W[5] * O[5],
      O[7] + W[5] * O[7] + W[5] * O[6]⟩)
    (w4 : W[4] = 1 → mem.read (fp * ((g ^ 4) * oout)) = some ⟨O[8] + W[5] * O[8] + W[5] * O[7],
      O[9] + W[5] * O[9] + W[5] * O[8]⟩)
    (w5 : W[4] = 1 → mem.read (fp * ((g ^ 5) * oout)) = some ⟨O[10] + W[5] * O[10] + W[5] * O[9],
      O[11] + W[5] * O[11] + W[5] * O[10]⟩)
    (w6 : W[4] = 1 → mem.read (fp * ((g ^ 6) * oout)) = some ⟨O[12] + W[5] * O[12] + W[5] * O[11],
      O[13] + W[5] * O[13] + W[5] * O[12]⟩)
    (w7 : W[4] = 1 → mem.read (fp * ((g ^ 7) * oout)) = some ⟨O[14] + W[5] * O[14] + W[5] * O[13],
      O[15] + W[5] * O[15] + W[5] * O[14]⟩)
    (w8 : W[4] = 1 → mem.read (fp * ((g ^ 8) * oout)) = some ⟨O[16] + W[5] * O[16] + W[5] * O[15],
      W[5] * O[16]⟩)
    (w9 : W[4] = 1 → mem.read (fp * ((g ^ 9) * oout)) = some ⟨O[17],
      O[18]⟩)
    (w10 : W[4] = 1 → mem.read (fp * ((g ^ 10) * oout)) = some ⟨O[19],
      O[20]⟩)
    (w11 : W[4] = 1 → mem.read (fp * ((g ^ 11) * oout)) = some ⟨O[21],
      O[22]⟩)
    (w12 : W[4] = 1 → mem.read (fp * ((g ^ 12) * oout)) = some ⟨O[23],
      O[24]⟩) :
    KeccakBound mem ⟨pc, fp, F, fill1, om, orun, ob8, ocap, oout, imm, fill0, L, O, W, cnt, rbc⟩ ∧
      (1 + W[19] = 0 ∨ 1 + W[19] = 1) ∧ (1 + W[7] = 0 ∨ 1 + W[7] = 1) ∧
      (W[1] + W[4] = 0 ∨ W[1] + W[4] = 1) ∧ (W[2] + W[4] = 0 ∨ W[2] + W[4] = 1) ∧
      (W[4] = 0 ∨ W[4] = 1) := by
  obtain ⟨-, hinw⟩ := hv
  rw [keccak_tuple] at hdec
  obtain ⟨f, rfl⟩ := keccak_flags_of_decode hdec
  have hW : ∀ k (hk : k < 29), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k) := fun k hk ↦
    (hinw ⟨k, by omega⟩).trans (inputWordK_flag _ f _ hk)
  have hc := keccakCells_eq f L W fill0 imm hW
  have hwr := keccakWrites_eq f O W fill0 fill1 hW
  obtain ⟨g0, g3, gw0, gw1, gw⟩ := keccak_gates f W hW
  refine ⟨⟨f, rfl, fun c hcs ↦ ?_, fun c hcw ↦ ?_⟩, ?_⟩
  · refine Eq.trans ?_ (congrArg some (hc c))
    fin_cases c
    · exact h0 (by simp [KeccakFlagBits.unread] at hcs; rw [g0]; simp [hcs, bitK])
    · exact h1
    · exact h2
    · exact h3 (by simp [KeccakFlagBits.unread] at hcs; rw [g3]; simp [hcs, bitK])
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10
    · exact h11
    · exact h12
  · refine Eq.trans ?_ (congrArg some (hwr c))
    fin_cases c
    · exact w0 (gw0.trans ((congrArg bitK hcw).trans rfl))
    · exact w1 (gw1.trans ((congrArg bitK hcw).trans rfl))
    · exact w2 (by rw [gw]; simp [KeccakFlagBits.writes] at hcw; simp [hcw, bitK])
    · exact w3 (by rw [gw]; simp [KeccakFlagBits.writes] at hcw; simp [hcw, bitK])
    · exact w4 (by rw [gw]; simp [KeccakFlagBits.writes] at hcw; simp [hcw, bitK])
    · exact w5 (by rw [gw]; simp [KeccakFlagBits.writes] at hcw; simp [hcw, bitK])
    · exact w6 (by rw [gw]; simp [KeccakFlagBits.writes] at hcw; simp [hcw, bitK])
    · exact w7 (by rw [gw]; simp [KeccakFlagBits.writes] at hcw; simp [hcw, bitK])
    · exact w8 (by rw [gw]; simp [KeccakFlagBits.writes] at hcw; simp [hcw, bitK])
    · exact w9 (by rw [gw]; simp [KeccakFlagBits.writes] at hcw; simp [hcw, bitK])
    · exact w10 (by rw [gw]; simp [KeccakFlagBits.writes] at hcw; simp [hcw, bitK])
    · exact w11 (by rw [gw]; simp [KeccakFlagBits.writes] at hcw; simp [hcw, bitK])
    · exact w12 (by rw [gw]; simp [KeccakFlagBits.writes] at hcw; simp [hcw, bitK])
  · rw [g0, g3, gw0, gw1, gw]
    exact ⟨bitK_bit _, bitK_bit _, bitK_bit _, bitK_bit _, bitK_bit _⟩

/-- **What a bound row's circuit checks**: the decoded bytecode entry and the reads its gates
make, from its words and its bindings. -/
theorem keccak_holds_of {κ : ℕ} {mem : MemoryImage κ} {pc fp F fill1 orun ob8 ocap oout imm fill0 rbc : K}
    {om : Vector K 6} {L : Vector K 25} {O : Vector K 35} {W : Vector K 41} {cnt : Vector K 26}
    (hv : KeccakRowValid ⟨pc, fp, F, fill1, om, orun, ob8, ocap, oout, imm, fill0, L, O, W, cnt, rbc⟩)
    (h : KeccakBound mem ⟨pc, fp, F, fill1, om, orun, ob8, ocap, oout, imm, fill0, L, O, W, cnt, rbc⟩) :
    (∃ ins, decode (#v[Opcode.keccak.busCode] ++ #v[om[0], om[1], om[2], om[3], om[4], om[5],
        orun, ob8, ocap, oout, F, imm]) = some ins) ∧
      (1 + W[19] = 1 → mem.read (fp * om[0]) = some ⟨L[0] + W[0] * L[0] + W[0] * fill0 + W[20] * fill0 + W[21] * fill0 + W[22] * fill0 + W[23] * fill0 + W[24] * fill0 + W[25] * fill0 + W[26] * fill0 + W[27] * fill0,
      L[1] + W[0] * L[1] + W[0] * L[0]⟩) ∧
      (mem.read (fp * om[1]) = some ⟨L[2] + W[0] * L[2] + W[0] * L[1] + W[19] * W[29],
      L[3] + W[0] * L[3] + W[0] * L[2]⟩) ∧
      (mem.read (fp * om[2]) = some ⟨L[4] + W[0] * L[4] + W[0] * L[3] + W[6] * L[3] + W[6] * W[32],
      L[5] + W[0] * L[5] + W[0] * L[4] + imm + W[11] * L[4] + (g ^ 8) * (W[11] * W[33]) + W[12] * L[4] + (g ^ 7) * (W[12] * W[33]) + W[13] * L[4] + (g ^ 6) * (W[13] * W[33]) + W[14] * L[4] + (g ^ 5) * (W[14] * W[33]) + W[15] * L[4] + (g ^ 4) * (W[15] * W[33]) + W[16] * L[4] + (g ^ 3) * (W[16] * W[33]) + W[17] * L[4] + (g ^ 2) * (W[17] * W[33]) + W[18] * L[4] + (g ^ 1) * (W[18] * W[33])⟩) ∧
      (1 + W[7] = 1 → mem.read (fp * om[3]) = some ⟨L[6] + W[0] * L[6] + W[0] * L[5] + W[10] * L[5] + W[10] * W[38],
      L[7] + W[0] * L[7] + W[0] * L[6] + W[10] * L[6] + W[10] * W[39]⟩) ∧
      (mem.read (fp * om[4]) = some ⟨L[8] + W[0] * L[8] + W[0] * L[7] + W[7] * W[30] + (g ^ 16) * W[8] + W[28] * W[37] + (g ^ 48) * W[28] + W[9] * L[7] + W[9] * W[30] + W[10] * L[7] + W[10] * W[40],
      L[9] + W[0] * L[9] + W[0] * L[8] + W[9] * L[8] + W[10] * L[8]⟩) ∧
      (mem.read (fp * om[5]) = some ⟨L[10] + W[0] * L[10] + W[0] * L[9] + W[9] * W[31] + W[10] * W[31],
      L[11] + W[0] * L[11] + W[0] * L[10]⟩) ∧
      (mem.read (fp * ((g ^ 0) * orun)) = some ⟨L[12] + W[0] * L[12] + W[0] * L[11],
      L[13] + W[0] * L[13] + W[0] * L[12]⟩) ∧
      (mem.read (fp * ((g ^ 1) * orun)) = some ⟨L[14] + W[0] * L[14] + W[0] * L[13],
      L[15] + W[0] * L[15] + W[0] * L[14]⟩) ∧
      (mem.read (fp * ob8) = some ⟨L[16] + W[0] * L[16] + W[0] * L[15],
      fill0 + W[0] * fill0 + W[0] * L[16]⟩) ∧
      (mem.read (fp * ((g ^ 0) * ocap)) = some ⟨L[17],
      L[18]⟩) ∧
      (mem.read (fp * ((g ^ 1) * ocap)) = some ⟨L[19],
      L[20]⟩) ∧
      (mem.read (fp * ((g ^ 2) * ocap)) = some ⟨L[21],
      L[22]⟩) ∧
      (mem.read (fp * ((g ^ 3) * ocap)) = some ⟨L[23],
      L[24]⟩) ∧
      (W[1] + W[4] = 1 → mem.read (fp * ((g ^ 0) * oout)) = some ⟨O[0] + W[5] * O[0] + W[20] * (O[0] + O[0]) + W[21] * (O[28] + W[34] + O[0]) + W[22] * (O[27] + W[35] + O[0]) + W[23] * (O[26] + W[36] + O[0]) + W[24] * (fill0 + O[0]) + W[25] * (fill0 + O[0]) + W[26] * (fill0 + O[0]) + W[27] * (fill0 + O[0]),
      O[1] + W[5] * O[1] + W[5] * O[0] + W[20] * (O[1] + O[1]) + W[21] * (O[31] + O[1]) + W[22] * (O[30] + O[1]) + W[23] * (O[29] + O[1]) + W[24] * (O[0] + O[1]) + W[25] * (O[28] + W[34] + O[1]) + W[26] * (O[27] + W[35] + O[1]) + W[27] * (O[26] + W[36] + O[1])⟩) ∧
      (W[2] + W[4] = 1 → mem.read (fp * ((g ^ 1) * oout)) = some ⟨O[2] + W[5] * O[2] + W[5] * O[1] + W[3] * O[2] + W[3] * O[25] + W[20] * (O[25] + fill1 + W[34] + O[2]) + W[21] * (O[34] + fill1 + W[35] + O[2]) + W[22] * (O[33] + fill1 + W[36] + O[2]) + W[23] * (O[32] + O[2]) + W[24] * (O[1] + O[2]) + W[25] * (O[31] + O[2]) + W[26] * (O[30] + O[2]) + W[27] * (O[29] + O[2]),
      O[3] + W[5] * O[3] + W[5] * O[2] + W[3] * O[3] + W[20] * (fill0 + O[3]) + W[21] * (fill0 + O[3]) + W[22] * (fill0 + O[3]) + W[23] * (fill0 + O[3]) + W[24] * (O[25] + fill1 + W[34] + O[3]) + W[25] * (O[34] + fill1 + W[35] + O[3]) + W[26] * (O[33] + fill1 + W[36] + O[3]) + W[27] * (O[32] + O[3])⟩) ∧
      (W[4] = 1 → mem.read (fp * ((g ^ 2) * oout)) = some ⟨O[4] + W[5] * O[4] + W[5] * O[3],
      O[5] + W[5] * O[5] + W[5] * O[4]⟩) ∧
      (W[4] = 1 → mem.read (fp * ((g ^ 3) * oout)) = some ⟨O[6] + W[5] * O[6] + W[5] * O[5],
      O[7] + W[5] * O[7] + W[5] * O[6]⟩) ∧
      (W[4] = 1 → mem.read (fp * ((g ^ 4) * oout)) = some ⟨O[8] + W[5] * O[8] + W[5] * O[7],
      O[9] + W[5] * O[9] + W[5] * O[8]⟩) ∧
      (W[4] = 1 → mem.read (fp * ((g ^ 5) * oout)) = some ⟨O[10] + W[5] * O[10] + W[5] * O[9],
      O[11] + W[5] * O[11] + W[5] * O[10]⟩) ∧
      (W[4] = 1 → mem.read (fp * ((g ^ 6) * oout)) = some ⟨O[12] + W[5] * O[12] + W[5] * O[11],
      O[13] + W[5] * O[13] + W[5] * O[12]⟩) ∧
      (W[4] = 1 → mem.read (fp * ((g ^ 7) * oout)) = some ⟨O[14] + W[5] * O[14] + W[5] * O[13],
      O[15] + W[5] * O[15] + W[5] * O[14]⟩) ∧
      (W[4] = 1 → mem.read (fp * ((g ^ 8) * oout)) = some ⟨O[16] + W[5] * O[16] + W[5] * O[15],
      W[5] * O[16]⟩) ∧
      (W[4] = 1 → mem.read (fp * ((g ^ 9) * oout)) = some ⟨O[17],
      O[18]⟩) ∧
      (W[4] = 1 → mem.read (fp * ((g ^ 10) * oout)) = some ⟨O[19],
      O[20]⟩) ∧
      (W[4] = 1 → mem.read (fp * ((g ^ 11) * oout)) = some ⟨O[21],
      O[22]⟩) ∧
      (W[4] = 1 → mem.read (fp * ((g ^ 12) * oout)) = some ⟨O[23],
      O[24]⟩) := by
  obtain ⟨-, hinw⟩ := hv
  obtain ⟨f, rfl, hb⟩ := h
  have hW : ∀ k (hk : k < 29), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k) := fun k hk ↦
    (hinw ⟨k, by omega⟩).trans (inputWordK_flag _ f _ hk)
  have hc := keccakCells_eq f L W fill0 imm hW
  have hwr := keccakWrites_eq f O W fill0 fill1 hW
  obtain ⟨g0, g3, gw0, gw1, gw⟩ := keccak_gates f W hW
  refine ⟨⟨_, by rw [keccak_entry]; exact decode_entry _⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hg
    rw [g0] at hg
    have hd := eq_true_of_bitK hg
    simp only [Bool.not_eq_true'] at hd
    exact (hb.cells 0 (by simp [KeccakFlagBits.unread, hd])).trans (congrArg some (hc 0).symm)
  · exact (hb.cells 1 (by simp [KeccakFlagBits.unread])).trans (congrArg some (hc 1).symm)
  · exact (hb.cells 2 (by simp [KeccakFlagBits.unread])).trans (congrArg some (hc 2).symm)
  · intro hg
    rw [g3] at hg
    have hd := eq_true_of_bitK hg
    simp only [Bool.not_eq_true'] at hd
    exact (hb.cells 3 (by simp [KeccakFlagBits.unread, hd])).trans (congrArg some (hc 3).symm)
  · exact (hb.cells 4 (by simp [KeccakFlagBits.unread])).trans (congrArg some (hc 4).symm)
  · exact (hb.cells 5 (by simp [KeccakFlagBits.unread])).trans (congrArg some (hc 5).symm)
  · exact (hb.cells 6 (by simp [KeccakFlagBits.unread])).trans (congrArg some (hc 6).symm)
  · exact (hb.cells 7 (by simp [KeccakFlagBits.unread])).trans (congrArg some (hc 7).symm)
  · exact (hb.cells 8 (by simp [KeccakFlagBits.unread])).trans (congrArg some (hc 8).symm)
  · exact (hb.cells 9 (by simp [KeccakFlagBits.unread])).trans (congrArg some (hc 9).symm)
  · exact (hb.cells 10 (by simp [KeccakFlagBits.unread])).trans (congrArg some (hc 10).symm)
  · exact (hb.cells 11 (by simp [KeccakFlagBits.unread])).trans (congrArg some (hc 11).symm)
  · exact (hb.cells 12 (by simp [KeccakFlagBits.unread])).trans (congrArg some (hc 12).symm)
  · intro hg
    rw [gw0] at hg
    exact (hb.writes 0 (eq_true_of_bitK hg)).trans (congrArg some (hwr 0).symm)
  · intro hg
    rw [gw1] at hg
    exact (hb.writes 1 (eq_true_of_bitK hg)).trans (congrArg some (hwr 1).symm)
  · intro hg
    rw [gw] at hg
    exact (hb.writes 2 (by simp [KeccakFlagBits.writes, eq_true_of_bitK hg])).trans
      (congrArg some (hwr 2).symm)
  · intro hg
    rw [gw] at hg
    exact (hb.writes 3 (by simp [KeccakFlagBits.writes, eq_true_of_bitK hg])).trans
      (congrArg some (hwr 3).symm)
  · intro hg
    rw [gw] at hg
    exact (hb.writes 4 (by simp [KeccakFlagBits.writes, eq_true_of_bitK hg])).trans
      (congrArg some (hwr 4).symm)
  · intro hg
    rw [gw] at hg
    exact (hb.writes 5 (by simp [KeccakFlagBits.writes, eq_true_of_bitK hg])).trans
      (congrArg some (hwr 5).symm)
  · intro hg
    rw [gw] at hg
    exact (hb.writes 6 (by simp [KeccakFlagBits.writes, eq_true_of_bitK hg])).trans
      (congrArg some (hwr 6).symm)
  · intro hg
    rw [gw] at hg
    exact (hb.writes 7 (by simp [KeccakFlagBits.writes, eq_true_of_bitK hg])).trans
      (congrArg some (hwr 7).symm)
  · intro hg
    rw [gw] at hg
    exact (hb.writes 8 (by simp [KeccakFlagBits.writes, eq_true_of_bitK hg])).trans
      (congrArg some (hwr 8).symm)
  · intro hg
    rw [gw] at hg
    exact (hb.writes 9 (by simp [KeccakFlagBits.writes, eq_true_of_bitK hg])).trans
      (congrArg some (hwr 9).symm)
  · intro hg
    rw [gw] at hg
    exact (hb.writes 10 (by simp [KeccakFlagBits.writes, eq_true_of_bitK hg])).trans
      (congrArg some (hwr 10).symm)
  · intro hg
    rw [gw] at hg
    exact (hb.writes 11 (by simp [KeccakFlagBits.writes, eq_true_of_bitK hg])).trans
      (congrArg some (hwr 11).symm)
  · intro hg
    rw [gw] at hg
    exact (hb.writes 12 (by simp [KeccakFlagBits.writes, eq_true_of_bitK hg])).trans
      (congrArg some (hwr 12).symm)

/-! ## The table -/

set_option maxHeartbeats 400000 in
/-- **The `KECCAK` table** (`flushesKeccak`): the state step, the bytecode read, the nine message
cells (two of them gated off), the four capacity cells and the thirteen gated writes. Returns the
pushed successor `(g·pc, fp)`. -/
def keccakTable : GeneralFormalCircuit K KeccakRow Registers where
  name := "KECCAK"
  main r := do
    let next : Var Registers K := ⟨Expression.const g * r.pc, r.fp⟩
    StatePull.pull ⟨r.pc, r.fp⟩
    StatePush.push next
    bytecodeRead r.pc r.rbc (Expression.const Opcode.keccak.busCode)
      #v[r.om[0], r.om[1], r.om[2], r.om[3], r.om[4], r.om[5], r.orun, r.ob8, r.ocap, r.oout,
        r.fword, r.imm]
    memReadIf (Expression.const (1 : K) + r.inw[19]) (r.fp * r.om[0]) r.cnt[0]
      #v[r.lin[0] + r.inw[0] * r.lin[0] + r.inw[0] * r.fill0 + r.inw[20] * r.fill0 + r.inw[21] * r.fill0 + r.inw[22] * r.fill0 + r.inw[23] * r.fill0 + r.inw[24] * r.fill0 + r.inw[25] * r.fill0 + r.inw[26] * r.fill0 + r.inw[27] * r.fill0,
        r.lin[1] + r.inw[0] * r.lin[1] + r.inw[0] * r.lin[0]]
    memRead (r.fp * r.om[1]) r.cnt[1]
      #v[r.lin[2] + r.inw[0] * r.lin[2] + r.inw[0] * r.lin[1] + r.inw[19] * r.inw[29],
        r.lin[3] + r.inw[0] * r.lin[3] + r.inw[0] * r.lin[2]]
    memRead (r.fp * r.om[2]) r.cnt[2]
      #v[r.lin[4] + r.inw[0] * r.lin[4] + r.inw[0] * r.lin[3] + r.inw[6] * r.lin[3] + r.inw[6] * r.inw[32],
        r.lin[5] + r.inw[0] * r.lin[5] + r.inw[0] * r.lin[4] + r.imm + r.inw[11] * r.lin[4] + Expression.const (g ^ 8) * (r.inw[11] * r.inw[33]) + r.inw[12] * r.lin[4] + Expression.const (g ^ 7) * (r.inw[12] * r.inw[33]) + r.inw[13] * r.lin[4] + Expression.const (g ^ 6) * (r.inw[13] * r.inw[33]) + r.inw[14] * r.lin[4] + Expression.const (g ^ 5) * (r.inw[14] * r.inw[33]) + r.inw[15] * r.lin[4] + Expression.const (g ^ 4) * (r.inw[15] * r.inw[33]) + r.inw[16] * r.lin[4] + Expression.const (g ^ 3) * (r.inw[16] * r.inw[33]) + r.inw[17] * r.lin[4] + Expression.const (g ^ 2) * (r.inw[17] * r.inw[33]) + r.inw[18] * r.lin[4] + Expression.const (g ^ 1) * (r.inw[18] * r.inw[33])]
    memReadIf (Expression.const (1 : K) + r.inw[7]) (r.fp * r.om[3]) r.cnt[3]
      #v[r.lin[6] + r.inw[0] * r.lin[6] + r.inw[0] * r.lin[5] + r.inw[10] * r.lin[5] + r.inw[10] * r.inw[38],
        r.lin[7] + r.inw[0] * r.lin[7] + r.inw[0] * r.lin[6] + r.inw[10] * r.lin[6] + r.inw[10] * r.inw[39]]
    memRead (r.fp * r.om[4]) r.cnt[4]
      #v[r.lin[8] + r.inw[0] * r.lin[8] + r.inw[0] * r.lin[7] + r.inw[7] * r.inw[30] + Expression.const (g ^ 16) * r.inw[8] + r.inw[28] * r.inw[37] + Expression.const (g ^ 48) * r.inw[28] + r.inw[9] * r.lin[7] + r.inw[9] * r.inw[30] + r.inw[10] * r.lin[7] + r.inw[10] * r.inw[40],
        r.lin[9] + r.inw[0] * r.lin[9] + r.inw[0] * r.lin[8] + r.inw[9] * r.lin[8] + r.inw[10] * r.lin[8]]
    memRead (r.fp * r.om[5]) r.cnt[5]
      #v[r.lin[10] + r.inw[0] * r.lin[10] + r.inw[0] * r.lin[9] + r.inw[9] * r.inw[31] + r.inw[10] * r.inw[31],
        r.lin[11] + r.inw[0] * r.lin[11] + r.inw[0] * r.lin[10]]
    memRead (r.fp * (Expression.const (g ^ 0) * r.orun)) r.cnt[6]
      #v[r.lin[12] + r.inw[0] * r.lin[12] + r.inw[0] * r.lin[11],
        r.lin[13] + r.inw[0] * r.lin[13] + r.inw[0] * r.lin[12]]
    memRead (r.fp * (Expression.const (g ^ 1) * r.orun)) r.cnt[7]
      #v[r.lin[14] + r.inw[0] * r.lin[14] + r.inw[0] * r.lin[13],
        r.lin[15] + r.inw[0] * r.lin[15] + r.inw[0] * r.lin[14]]
    memRead (r.fp * r.ob8) r.cnt[8]
      #v[r.lin[16] + r.inw[0] * r.lin[16] + r.inw[0] * r.lin[15],
        r.fill0 + r.inw[0] * r.fill0 + r.inw[0] * r.lin[16]]
    memRead (r.fp * (Expression.const (g ^ 0) * r.ocap)) r.cnt[9]
      #v[r.lin[17],
        r.lin[18]]
    memRead (r.fp * (Expression.const (g ^ 1) * r.ocap)) r.cnt[10]
      #v[r.lin[19],
        r.lin[20]]
    memRead (r.fp * (Expression.const (g ^ 2) * r.ocap)) r.cnt[11]
      #v[r.lin[21],
        r.lin[22]]
    memRead (r.fp * (Expression.const (g ^ 3) * r.ocap)) r.cnt[12]
      #v[r.lin[23],
        r.lin[24]]
    memReadIf (r.inw[1] + r.inw[4]) (r.fp * (Expression.const (g ^ 0) * r.oout)) r.cnt[13]
      #v[r.out[0] + r.inw[5] * r.out[0] + r.inw[20] * (r.out[0] + r.out[0]) + r.inw[21] * (r.out[28] + r.inw[34] + r.out[0]) + r.inw[22] * (r.out[27] + r.inw[35] + r.out[0]) + r.inw[23] * (r.out[26] + r.inw[36] + r.out[0]) + r.inw[24] * (r.fill0 + r.out[0]) + r.inw[25] * (r.fill0 + r.out[0]) + r.inw[26] * (r.fill0 + r.out[0]) + r.inw[27] * (r.fill0 + r.out[0]),
        r.out[1] + r.inw[5] * r.out[1] + r.inw[5] * r.out[0] + r.inw[20] * (r.out[1] + r.out[1]) + r.inw[21] * (r.out[31] + r.out[1]) + r.inw[22] * (r.out[30] + r.out[1]) + r.inw[23] * (r.out[29] + r.out[1]) + r.inw[24] * (r.out[0] + r.out[1]) + r.inw[25] * (r.out[28] + r.inw[34] + r.out[1]) + r.inw[26] * (r.out[27] + r.inw[35] + r.out[1]) + r.inw[27] * (r.out[26] + r.inw[36] + r.out[1])]
    memReadIf (r.inw[2] + r.inw[4]) (r.fp * (Expression.const (g ^ 1) * r.oout)) r.cnt[14]
      #v[r.out[2] + r.inw[5] * r.out[2] + r.inw[5] * r.out[1] + r.inw[3] * r.out[2] + r.inw[3] * r.out[25] + r.inw[20] * (r.out[25] + r.fill1 + r.inw[34] + r.out[2]) + r.inw[21] * (r.out[34] + r.fill1 + r.inw[35] + r.out[2]) + r.inw[22] * (r.out[33] + r.fill1 + r.inw[36] + r.out[2]) + r.inw[23] * (r.out[32] + r.out[2]) + r.inw[24] * (r.out[1] + r.out[2]) + r.inw[25] * (r.out[31] + r.out[2]) + r.inw[26] * (r.out[30] + r.out[2]) + r.inw[27] * (r.out[29] + r.out[2]),
        r.out[3] + r.inw[5] * r.out[3] + r.inw[5] * r.out[2] + r.inw[3] * r.out[3] + r.inw[20] * (r.fill0 + r.out[3]) + r.inw[21] * (r.fill0 + r.out[3]) + r.inw[22] * (r.fill0 + r.out[3]) + r.inw[23] * (r.fill0 + r.out[3]) + r.inw[24] * (r.out[25] + r.fill1 + r.inw[34] + r.out[3]) + r.inw[25] * (r.out[34] + r.fill1 + r.inw[35] + r.out[3]) + r.inw[26] * (r.out[33] + r.fill1 + r.inw[36] + r.out[3]) + r.inw[27] * (r.out[32] + r.out[3])]
    memReadIf (r.inw[4]) (r.fp * (Expression.const (g ^ 2) * r.oout)) r.cnt[15]
      #v[r.out[4] + r.inw[5] * r.out[4] + r.inw[5] * r.out[3],
        r.out[5] + r.inw[5] * r.out[5] + r.inw[5] * r.out[4]]
    memReadIf (r.inw[4]) (r.fp * (Expression.const (g ^ 3) * r.oout)) r.cnt[16]
      #v[r.out[6] + r.inw[5] * r.out[6] + r.inw[5] * r.out[5],
        r.out[7] + r.inw[5] * r.out[7] + r.inw[5] * r.out[6]]
    memReadIf (r.inw[4]) (r.fp * (Expression.const (g ^ 4) * r.oout)) r.cnt[17]
      #v[r.out[8] + r.inw[5] * r.out[8] + r.inw[5] * r.out[7],
        r.out[9] + r.inw[5] * r.out[9] + r.inw[5] * r.out[8]]
    memReadIf (r.inw[4]) (r.fp * (Expression.const (g ^ 5) * r.oout)) r.cnt[18]
      #v[r.out[10] + r.inw[5] * r.out[10] + r.inw[5] * r.out[9],
        r.out[11] + r.inw[5] * r.out[11] + r.inw[5] * r.out[10]]
    memReadIf (r.inw[4]) (r.fp * (Expression.const (g ^ 6) * r.oout)) r.cnt[19]
      #v[r.out[12] + r.inw[5] * r.out[12] + r.inw[5] * r.out[11],
        r.out[13] + r.inw[5] * r.out[13] + r.inw[5] * r.out[12]]
    memReadIf (r.inw[4]) (r.fp * (Expression.const (g ^ 7) * r.oout)) r.cnt[20]
      #v[r.out[14] + r.inw[5] * r.out[14] + r.inw[5] * r.out[13],
        r.out[15] + r.inw[5] * r.out[15] + r.inw[5] * r.out[14]]
    memReadIf (r.inw[4]) (r.fp * (Expression.const (g ^ 8) * r.oout)) r.cnt[21]
      #v[r.out[16] + r.inw[5] * r.out[16] + r.inw[5] * r.out[15],
        r.inw[5] * r.out[16]]
    memReadIf (r.inw[4]) (r.fp * (Expression.const (g ^ 9) * r.oout)) r.cnt[22]
      #v[r.out[17],
        r.out[18]]
    memReadIf (r.inw[4]) (r.fp * (Expression.const (g ^ 10) * r.oout)) r.cnt[23]
      #v[r.out[19],
        r.out[20]]
    memReadIf (r.inw[4]) (r.fp * (Expression.const (g ^ 11) * r.oout)) r.cnt[24]
      #v[r.out[21],
        r.out[22]]
    memReadIf (r.inw[4]) (r.fp * (Expression.const (g ^ 12) * r.oout)) r.cnt[25]
      #v[r.out[23],
        r.out[24]]
    pure next
  channelsWithRequirements := [StatePush.toRaw, MemPush.toRaw, BytecodePush.toRaw, MemPull.toRaw]
  requirementsChannelsLawful input offset := by req_lawful offset
  Assumptions r _ := KeccakRowValid r
  Spec := KeccakSpec
  ProverAssumptions r data _ := KeccakRowValid r ∧ KeccakBound (imageOf data).2 r
  soundness := by
    circuit_proof_start [StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
      memRead, memReadIf, bytecodeRead]
    obtain ⟨_, _, _, _, hom, _, _, _, _, _, _, hlin, hout, hinw, _, _⟩ := h_input
    simp only [← Vector.getElem_map (Expression.eval env), hom, hlin, hout, hinw] at h_holds
    obtain ⟨⟨ins, hdec⟩, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12⟩ := h_holds
    have hb := keccak_bound_of (pc := input_pc) (cnt := input_cnt) (rbc := input_rbc)
      h_assumptions hdec h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12
    refine ⟨⟨hb.1, rfl⟩, ?_⟩
    simp only [← Vector.getElem_map (Expression.eval env), hinw]
    exact hb.2
  completeness := by
    circuit_proof_start [StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
      memRead, memReadIf, bytecodeRead]
    obtain ⟨_, _, _, _, hom, _, _, _, _, _, _, hlin, hout, hinw, _, _⟩ := h_input
    simp only [← Vector.getElem_map (Expression.eval env.toEnvironment), hom, hlin, hout, hinw]
    exact keccak_holds_of h_assumptions.1 h_assumptions.2

end LeanVM.Arithmetization
