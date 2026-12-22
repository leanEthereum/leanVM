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

The columns are `keccakColumns` (`Spec/Verifier/Layout.lean`), the flushes `flushesKeccak`;
the table has no constraints.

**The row** `KeccakRow` is the column list: `pc, fp`, the flag word `F` (`fword`), a placed write's
partial fills `part_b` and `part_a`; the operands `o_m₀, …, o_m₃` (`om`), `o_tail`, `o_b8`, `o_cap`,
`o_out`, `o_x₀`, `o_x₁` (`ox`); the read limb's fill `fill` and a placed write's whole fills
`fill_b` and `fill_a`; the 25 input lanes (`lin`), the 36 output words (`out`), the 27 input words
(`inw`: the flags, bits of `F`, then words of the lanes and of the partial fills); a memory count
per cell (`cnt`: the thirteen state cells and the four value-slot cells read, then the thirteen
cells written) and the bytecode count `rbc`.

**The flushes** are `flushesKeccak`'s: the state step, the bytecode read, the seventeen cells read
and the thirteen writes (the first two always, then the gates `state + place₇` and `state`).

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
  /-- A placed write's partial fill `part_b`, the bytes below its value. -/
  partB : α
  /-- A placed write's partial fill `part_a`, the bytes past its value. -/
  partA : α
  /-- The operands `o_m₀, …, o_m₃` of the four addressed message cells. -/
  om : Vector α 4
  /-- The operand `o_tail`: the message cells `4` to `7`. -/
  otail : α
  /-- The operand `o_b8`. -/
  ob8 : α
  /-- The operand `o_cap`: the four capacity cells. -/
  ocap : α
  /-- The operand `o_out`: the cells written. -/
  oout : α
  /-- The operands `o_x₀`, `o_x₁`: the two value slots. -/
  ox : Vector α 2
  /-- The fill `fill` of a read limb holding no lane. -/
  fill : α
  /-- A placed write's whole fill `fill_b`, a limb below its value. -/
  fillB : α
  /-- A placed write's whole fill `fill_a`, a limb past its value. -/
  fillA : α
  /-- The input state's lanes. -/
  lin : Vector α 25
  /-- The output words (`outputWords`). -/
  out : Vector α 36
  /-- The input words (`inputWords`). -/
  inw : Vector α 27
  /-- The read counts: the seventeen cells read, then the thirteen writes. -/
  cnt : Vector α 30
  /-- The read count of the bytecode entry at `pc`. -/
  rbc : α
  deriving ProvableStruct

/-- The input state of a row. -/
def KeccakRow.lanes (r : KeccakRow K) : KeccakState := Vector.ofFn fun l ↦ r.lin[l].lane

/-- Input word `v`, zero past them. -/
def KeccakRow.inwCol (r : KeccakRow K) (v : ℕ) : K := if h : v < 27 then r.inw[v] else 0

/-- Output word `w`, zero past them. -/
def KeccakRow.outCol (r : KeccakRow K) (w : ℕ) : K := if h : w < 36 then r.out[w] else 0

/-- **A row's words are its lanes'**: its output words are those of Keccak-f[1600] of its input
lanes, its input words those of its lanes, flag word and partial fills (the Keccak reduction). -/
def KeccakRowValid (r : KeccakRow K) : Prop :=
  (∀ w : Fin 36, r.out[w] = outputWordK (keccakF1600 r.lanes) w) ∧
    ∀ v : Fin 27, r.inw[v] = inputWordK r.lanes r.fword r.partB r.partA v

/-- Output word `w` past the output words is `0`. -/
theorem outputWordK_of_le (S : KeccakState) {w : ℕ} (hw : 36 ≤ w) : outputWordK S w = 0 := by
  unfold outputWordK outputWords
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [keccakOutputWords, windowOffsets]; omega)]
  rfl

/-- Input word `v` past the input words is `0`. -/
theorem inputWordK_of_le (L : KeccakState) (F pb pa : K) {v : ℕ} (hv : 27 ≤ v) :
    inputWordK L F pb pa v = 0 := by
  unfold inputWordK inputWords
  have hn : keccakInputWords = 27 := by native_decide
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hn]; omega)]
  rfl

/-- **A valid row's input words** are its lanes', flag word and partial fills' (`inputWordK`), in
every column, zero past the last. -/
theorem KeccakRowValid.inwCol_eq {r : KeccakRow K} (hv : KeccakRowValid r) :
    r.inwCol = inputWordK r.lanes r.fword r.partB r.partA := by
  funext v
  by_cases h : v < 27
  · simp only [KeccakRow.inwCol, h, ↓reduceDIte]
    exact hv.2 ⟨v, h⟩
  · simp only [KeccakRow.inwCol, h, ↓reduceDIte]
    exact (inputWordK_of_le _ _ _ _ (by omega)).symm

/-- **A valid row's output words** are its permutation's, in every column. -/
theorem KeccakRowValid.outCol_eq {r : KeccakRow K} (hv : KeccakRowValid r) :
    r.outCol = outputWordK (keccakF1600 r.lanes) := by
  funext w
  by_cases h : w < 36
  · simp only [KeccakRow.outCol, h, ↓reduceDIte]
    exact hv.1 ⟨w, h⟩
  · simp only [KeccakRow.outCol, h, ↓reduceDIte]
    exact (outputWordK_of_le _ (by omega)).symm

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

/-- A flag word's flags as words: input word `k < 13` of a row whose flag word is the combination
`f`'s is `f`'s bit `k`. -/
theorem inputWordK_flag (L : KeccakState) (f : KeccakFlags) (pb pa : K) {k : ℕ} (hk : k < 13) :
    inputWordK L (keccakFlagWord f) pb pa k = bitK (keccakFlagBit f.toKeccakFlagBits k) := by
  have hn : keccakInputWords = 27 := by native_decide
  rw [inputWordK_eq L _ pb pa (by omega), ← wordBit_keccakFlagWord f hk]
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

/-! ## The relation -/

/-- The row's bindings to an image under the flags `f`. -/
structure KeccakBindings {κ : ℕ} (mem : MemoryImage κ) (r : KeccakRow K) (f : KeccakFlags) :
    Prop where
  /-- Each cell read holds the row's cell (`rowCells`). -/
  cells : ∀ c : Fin 17,
    mem.read (r.fp * keccakInputCellOffset r.om.get r.otail r.ob8 r.ocap r.ox.get c) =
      some (rowCells f.toKeccakFlagBits r.lanes r.inwCol r.fill c)
  /-- Each cell the flags write holds the row's written cell (`writeCell`). -/
  writes : ∀ c : Fin 13, f.writes c = true →
    mem.read (r.fp * (g ^ c.val * r.oout)) =
      some (writeCell f.toKeccakFlagBits r.outCol r.inwCol r.fillB r.fillA r.partA c)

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
theorem keccak_flags_of_decode {o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 w z : K} {ins : LeanIsaInstruction}
    (h : decode #v[Opcode.keccak.busCode, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, w, z] =
      some ins) : ∃ f, w = keccakFlagWord f := by
  simp only [decode, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ, opcode?_code] at h
  rcases hf : keccakFlags? w with _ | f <;> simp only [hf, reduceCtorEq] at h
  exact ⟨f, keccakFlags?_eq_some_iff.mp hf⟩

/-- The bytecode tuple of a row is `busEntry` of its instruction. -/
theorem keccak_entry (om : Vector K 4) (otail ob8 ocap oout : K) (ox : Vector K 2)
    (f : KeccakFlags) :
    #v[Opcode.keccak.busCode] ++ #v[om[0], om[1], om[2], om[3], otail, ob8, ocap, oout, ox[0],
      ox[1], keccakFlagWord f, 0] = busEntry (.keccak om.get otail ob8 ocap oout ox.get f) :=
  Vector.toArray_inj.mp (List.append_toArray _ _)

/-- The seventeen cells the circuit reads, of the lanes `L`, the input words `W` and the fill
`fill` (`flushesKeccak`). -/
def keccakCells (L : Vector K 25) (W : Vector K 27) (fill : K) (c : Fin 17) : E :=
  match c.val with
  | 0 => ⟨L[0] + W[0] * L[0] + W[0] * fill,
    L[1] + W[0] * L[1] + W[0] * L[0], 0⟩
  | 1 => ⟨L[2] + W[0] * L[2] + W[0] * L[1],
    L[3] + W[0] * L[3] + W[0] * L[2], 0⟩
  | 2 => ⟨L[4] + W[0] * L[4] + W[0] * L[3],
    L[5] + W[0] * L[5] + W[0] * L[4] + W[2] * W[13], 0⟩
  | 3 => ⟨L[6] + W[0] * L[6] + W[0] * L[5] + W[2] * L[6],
    L[7] + W[0] * L[7] + W[0] * L[6] + W[2] * L[7], 0⟩
  | 4 => ⟨L[8] + W[0] * L[8] + W[0] * L[7] + W[2] * L[8],
    L[9] + W[0] * L[9] + W[0] * L[8] + W[2] * L[9], 0⟩
  | 5 => ⟨L[10] + W[0] * L[10] + W[0] * L[9] + W[2] * W[14],
    L[11] + W[0] * L[11] + W[0] * L[10], 0⟩
  | 6 => ⟨L[12] + W[0] * L[12] + W[0] * L[11],
    L[13] + W[0] * L[13] + W[0] * L[12], 0⟩
  | 7 => ⟨L[14] + W[0] * L[14] + W[0] * L[13],
    L[15] + W[0] * L[15] + W[0] * L[14], 0⟩
  | 8 => ⟨L[16] + W[0] * L[16] + W[0] * L[15],
    fill + W[0] * fill + W[0] * L[16], 0⟩
  | 9 => ⟨L[17],
    L[18], 0⟩
  | 10 => ⟨L[19],
    L[20], 0⟩
  | 11 => ⟨L[21],
    L[22], 0⟩
  | 12 => ⟨L[23],
    L[24], 0⟩
  | 13 => ⟨W[2] * W[15],
    W[2] * W[16], 0⟩
  | 14 => ⟨W[2] * W[17],
    0, 0⟩
  | 15 => ⟨W[2] * W[18],
    W[2] * W[19], 0⟩
  | 16 => ⟨W[2] * W[20],
    0, 0⟩
  | _ => 0

/-- The thirteen cells the circuit writes from `[o_out]` (`flushesKeccak`), of the output words
`O`, the input words `W` and the fills `fb` (`fill_b`), `fa` (`fill_a`) and `pa` (`part_a`). -/
def keccakWrites (O : Vector K 36) (W : Vector K 27) (fb fa pa : K) : Fin 13 → E
  | 0 => ⟨O[0] + W[1] * O[0] + W[5] * (O[0] + O[0]) + W[6] * (O[0] + O[28] + W[21]) + W[7] * (O[0] + O[27] + W[22]) + W[8] * (O[0] + O[26] + W[23]) + W[9] * (O[0] + fb) + W[10] * (O[0] + fb) + W[11] * (O[0] + fb) + W[12] * (O[0] + fb),
    O[1] + W[1] * O[1] + W[1] * O[0] + W[5] * (O[1] + O[1]) + W[6] * (O[1] + O[31]) + W[7] * (O[1] + O[30]) + W[8] * (O[1] + O[29]) + W[9] * (O[1] + O[0]) + W[10] * (O[1] + O[28] + W[21]) + W[11] * (O[1] + O[27] + W[22]) + W[12] * (O[1] + O[26] + W[23]), 0⟩
  | 1 => ⟨O[2] + W[1] * O[2] + W[1] * O[1] + W[5] * (O[2] + O[25] + pa + W[25]) + W[6] * (O[2] + O[34] + pa + W[26]) + W[7] * (O[2] + O[33]) + W[8] * (O[2] + O[32]) + W[9] * (O[2] + O[1]) + W[10] * (O[2] + O[31]) + W[11] * (O[2] + O[30]) + W[12] * (O[2] + O[29]),
    O[3] + W[1] * O[3] + W[1] * O[2] + W[5] * (O[3] + fa) + W[6] * (O[3] + fa) + W[7] * (O[3] + fa) + W[8] * (O[3] + O[35] + pa + W[24]) + W[9] * (O[3] + O[25] + pa + W[25]) + W[10] * (O[3] + O[34] + pa + W[26]) + W[11] * (O[3] + O[33]) + W[12] * (O[3] + O[32]), 0⟩
  | 2 => ⟨O[4] + W[1] * O[4] + W[1] * O[3] + W[12] * (O[4] + O[35] + pa + W[24]),
    O[5] + W[1] * O[5] + W[1] * O[4] + W[12] * (O[5] + fa), 0⟩
  | 3 => ⟨O[6] + W[1] * O[6] + W[1] * O[5],
    O[7] + W[1] * O[7] + W[1] * O[6], 0⟩
  | 4 => ⟨O[8] + W[1] * O[8] + W[1] * O[7],
    O[9] + W[1] * O[9] + W[1] * O[8], 0⟩
  | 5 => ⟨O[10] + W[1] * O[10] + W[1] * O[9],
    O[11] + W[1] * O[11] + W[1] * O[10], 0⟩
  | 6 => ⟨O[12] + W[1] * O[12] + W[1] * O[11],
    O[13] + W[1] * O[13] + W[1] * O[12], 0⟩
  | 7 => ⟨O[14] + W[1] * O[14] + W[1] * O[13],
    O[15] + W[1] * O[15] + W[1] * O[14], 0⟩
  | 8 => ⟨O[16] + W[1] * O[16] + W[1] * O[15],
    W[1] * O[16], 0⟩
  | 9 => ⟨O[17],
    O[18], 0⟩
  | 10 => ⟨O[19],
    O[20], 0⟩
  | 11 => ⟨O[21],
    O[22], 0⟩
  | 12 => ⟨O[23],
    O[24], 0⟩

/-- A column vector read as a function, zero past it. -/
def colOf {n : ℕ} (V : Vector K n) (i : ℕ) : K := if h : i < n then V[i] else 0

private theorem ofLane_lane' (a : K) : K.ofLane a.lane = a := rfl

set_option hygiene false in
/-- Rewrites a cell's flag columns by the flags and unfolds `rowCells`. -/
local macro "cell_simp" : tactic => `(tactic| simp (disch := omega) [keccakCells, rowCells,
  cellLanes, rowLimb, cellExtra, slotValue, laneK, lane_ofFn, colOf, h0, h2, bitK_mul, mul_bitK,
  keccakFlagCount, CharTwo.add_self_eq_zero, ofLane_lane'] <;> (try split_ifs) <;>
  first | trivial | exact ⟨trivial, trivial⟩ | (constructor <;> abel) | abel)

/-- **The circuit's cells are the row's** (`rowCells`), under flags that are a combination's
bits. -/
theorem keccakCells_eq (f : KeccakFlags) (L : Vector K 25) (W : Vector K 27) (fill : K)
    (hW : ∀ k (hk : k < 13), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) (c : Fin 17) :
    keccakCells L W fill c =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf W) fill c := by
  have h0 := hW 0 (by native_decide)
  have h2 := hW 2 (by native_decide)
  obtain ⟨⟨odd, outOdd, val, state, two, place⟩, hv⟩ := f
  simp only [keccakFlagBit] at h0 h2
  cases odd <;> cases val <;> fin_cases c <;> cell_simp

/-- The output words' windows, as the words they are: the window words' numbers. -/
theorem windowWord_table :
    windowWord (-6) = 26 ∧ windowWord (-4) = 27 ∧ windowWord (-2) = 28 ∧ windowWord 0 = 0 ∧
    windowWord 2 = 29 ∧ windowWord 4 = 30 ∧ windowWord 6 = 31 ∧ windowWord 8 = 1 ∧
    windowWord 10 = 32 ∧ windowWord 12 = 33 ∧ windowWord 14 = 34 ∧ windowWord 16 = 25 ∧
    windowWord 18 = 35 := by
  native_decide

theorem iwPartLo_eq : iwPartLo = 21 := by native_decide

set_option hygiene false in
/-- Rewrites the writes' flag columns by the flags and unfolds `writeCell`. -/
local macro "write_simp" : tactic => `(tactic| (
  obtain ⟨w6, w4, w2, w0, w2', w4', w6', w8, w10, w12, w14, w16, w18⟩ := windowWord_table
  simp (disch := omega) [keccakWrites, writeCell, placeLimb, outLimb, cellLanes, colOf, h,
    bitK_mul, keccakFlagCount, placedCells, placedCellsAt, keccakValueBytes, iwPartLo_eq, w6, w4, w2, w0, w2',
    w4', w6', w8, w10, w12, w14, w16, w18] <;>
  simp only [add_assoc, CharTwo.add_cancel_left, CharTwo.add_self_eq_zero, zero_add, add_zero,
    and_self, and_true, true_and]))

/-- Cell 0 the circuit writes is the row's. -/
private theorem keccakWrites_eq_cell0 (f : KeccakFlags) (O : Vector K 36) (W : Vector K 27)
    (fb fa pa : K) (hW : ∀ k (hk : k < 13), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k))
    (c : Fin 13) (hc : c.val = 0) :
    keccakWrites O W fb fa pa c =
      writeCell f.toKeccakFlagBits (colOf O) (colOf W) fb fa pa c := by
  have h := fun k (hk : k < 13) ↦ hW k hk
  have hp := fun {j : Fin 8} ↦ KeccakFlagBits.place_facts (c := j) f.valid
  obtain ⟨⟨odd, outOdd, val, state, two, place⟩, hv⟩ := f
  simp only [keccakFlagBit] at h hp
  obtain ⟨c, hc'⟩ := c
  simp only at hc
  subst hc
  rcases place with _ | ⟨u, hu⟩
  · cases outOdd <;> write_simp
  · obtain ⟨-, -, rfl⟩ := hp rfl
    interval_cases u <;> write_simp

/-- Cell 1 the circuit writes is the row's. -/
private theorem keccakWrites_eq_cell1 (f : KeccakFlags) (O : Vector K 36) (W : Vector K 27)
    (fb fa pa : K) (hW : ∀ k (hk : k < 13), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k))
    (c : Fin 13) (hc : c.val = 1) :
    keccakWrites O W fb fa pa c =
      writeCell f.toKeccakFlagBits (colOf O) (colOf W) fb fa pa c := by
  have h := fun k (hk : k < 13) ↦ hW k hk
  have hp := fun {j : Fin 8} ↦ KeccakFlagBits.place_facts (c := j) f.valid
  obtain ⟨⟨odd, outOdd, val, state, two, place⟩, hv⟩ := f
  simp only [keccakFlagBit] at h hp
  obtain ⟨c, hc'⟩ := c
  simp only at hc
  subst hc
  rcases place with _ | ⟨u, hu⟩
  · cases outOdd <;> write_simp
  · obtain ⟨-, -, rfl⟩ := hp rfl
    interval_cases u <;> write_simp

/-- Cell 2 the circuit writes is the row's. -/
private theorem keccakWrites_eq_cell2 (f : KeccakFlags) (O : Vector K 36) (W : Vector K 27)
    (fb fa pa : K) (hW : ∀ k (hk : k < 13), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k))
    (c : Fin 13) (hc : c.val = 2) :
    keccakWrites O W fb fa pa c =
      writeCell f.toKeccakFlagBits (colOf O) (colOf W) fb fa pa c := by
  have h := fun k (hk : k < 13) ↦ hW k hk
  have hp := fun {j : Fin 8} ↦ KeccakFlagBits.place_facts (c := j) f.valid
  obtain ⟨⟨odd, outOdd, val, state, two, place⟩, hv⟩ := f
  simp only [keccakFlagBit] at h hp
  obtain ⟨c, hc'⟩ := c
  simp only at hc
  subst hc
  rcases place with _ | ⟨u, hu⟩
  · cases outOdd <;> write_simp
  · obtain ⟨-, -, rfl⟩ := hp rfl
    interval_cases u <;> write_simp

/-- The cells past the third the circuit writes are the row's. -/
private theorem keccakWrites_eq_rest (f : KeccakFlags) (O : Vector K 36) (W : Vector K 27)
    (fb fa pa : K) (hW : ∀ k (hk : k < 13), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k))
    (c : Fin 13) (hc : 3 ≤ c.val) :
    keccakWrites O W fb fa pa c =
      writeCell f.toKeccakFlagBits (colOf O) (colOf W) fb fa pa c := by
  have h := fun k (hk : k < 13) ↦ hW k hk
  rw [writeCell_default _ _ _ _ _ _ hc]
  obtain ⟨⟨odd, outOdd, val, state, two, place⟩, hv⟩ := f
  simp only [keccakFlagBit] at h
  cases outOdd <;> fin_cases c
  all_goals try exact absurd hc (by native_decide)
  all_goals simp (disch := omega) [keccakWrites, outLimb, cellLanes, colOf, h, bitK_mul,
    CharTwo.add_self_eq_zero]

/-- **The circuit's writes are the row's** (`writeCell`), under flags that are a combination's
bits. -/
theorem keccakWrites_eq (f : KeccakFlags) (O : Vector K 36) (W : Vector K 27) (fb fa pa : K)
    (hW : ∀ k (hk : k < 13), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) (c : Fin 13) :
    keccakWrites O W fb fa pa c =
      writeCell f.toKeccakFlagBits (colOf O) (colOf W) fb fa pa c := by
  rcases Nat.lt_or_ge c.val 3 with hc | hc
  · obtain h | h | h : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
    · exact keccakWrites_eq_cell0 f O W fb fa pa hW c h
    · exact keccakWrites_eq_cell1 f O W fb fa pa hW c h
    · exact keccakWrites_eq_cell2 f O W fb fa pa hW c h
  · exact keccakWrites_eq_rest f O W fb fa pa hW c hc

/-- The write gates, `state + place₇` and `state`, are bits: whether the cell is written. -/
theorem keccak_gates (f : KeccakFlags) (W : Vector K 27)
    (hW : ∀ k (hk : k < 13), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) :
    W[3] + W[12] = bitK (f.writes 2) ∧ ∀ c : Fin 13, 3 ≤ c.val → W[3] = bitK (f.writes c) := by
  rw [hW 3 (by native_decide), hW 12 (by native_decide)]
  obtain ⟨⟨odd, outOdd, val, state, two, place⟩, hv⟩ := f
  simp only [keccakFlagBit, KeccakFlagBits.writes]
  refine ⟨?_, fun c hc ↦ ?_⟩
  · simp only [KeccakFlagBits.valid, Bool.and_eq_true, Bool.not_eq_true'] at hv
    rcases place with _ | p <;> cases state <;> simp_all [bitK, CharTwo.add_self_eq_zero]
    simp [Fin.ext_iff]
  · have h0 : (c.val < 2) = false := by simp; omega
    have h1 : (c.val == 2) = false := by simp; omega
    simp [h0, h1]

/-- **A row's bindings, from what its circuit checks**: under its words (`KeccakRowValid`), the
decoded bytecode entry and the reads its gates make give the flags and the bindings, and its gates
are bits. -/
theorem keccak_bound_of {κ : ℕ} {mem : MemoryImage κ}
    {pc fp F pb pa otail ob8 ocap oout fill fb fa rbc : K} {om : Vector K 4} {ox : Vector K 2}
    {L : Vector K 25} {O : Vector K 36} {W : Vector K 27} {cnt : Vector K 30}
    (hv : KeccakRowValid
      ⟨pc, fp, F, pb, pa, om, otail, ob8, ocap, oout, ox, fill, fb, fa, L, O, W, cnt, rbc⟩)
    {ins : LeanIsaInstruction}
    (hdec : decode (#v[Opcode.keccak.busCode] ++ #v[om[0], om[1], om[2], om[3], otail, ob8, ocap,
      oout, ox[0], ox[1], F, 0]) = some ins)
    (h0 : mem.read (fp * om[0]) = some (keccakCells L W fill 0))
    (h1 : mem.read (fp * om[1]) = some (keccakCells L W fill 1))
    (h2 : mem.read (fp * om[2]) = some (keccakCells L W fill 2))
    (h3 : mem.read (fp * om[3]) = some (keccakCells L W fill 3))
    (h4 : mem.read (fp * ((g ^ 0) * otail)) = some (keccakCells L W fill 4))
    (h5 : mem.read (fp * ((g ^ 1) * otail)) = some (keccakCells L W fill 5))
    (h6 : mem.read (fp * ((g ^ 2) * otail)) = some (keccakCells L W fill 6))
    (h7 : mem.read (fp * ((g ^ 3) * otail)) = some (keccakCells L W fill 7))
    (h8 : mem.read (fp * ob8) = some (keccakCells L W fill 8))
    (h9 : mem.read (fp * ((g ^ 0) * ocap)) = some (keccakCells L W fill 9))
    (h10 : mem.read (fp * ((g ^ 1) * ocap)) = some (keccakCells L W fill 10))
    (h11 : mem.read (fp * ((g ^ 2) * ocap)) = some (keccakCells L W fill 11))
    (h12 : mem.read (fp * ((g ^ 3) * ocap)) = some (keccakCells L W fill 12))
    (h13 : mem.read (fp * ((g ^ 0) * ox[0])) = some (keccakCells L W fill 13))
    (h14 : mem.read (fp * ((g ^ 1) * ox[0])) = some (keccakCells L W fill 14))
    (h15 : mem.read (fp * ((g ^ 0) * ox[1])) = some (keccakCells L W fill 15))
    (h16 : mem.read (fp * ((g ^ 1) * ox[1])) = some (keccakCells L W fill 16))
    (w0 : mem.read (fp * ((g ^ 0) * oout)) = some (keccakWrites O W fb fa pa 0))
    (w1 : mem.read (fp * ((g ^ 1) * oout)) = some (keccakWrites O W fb fa pa 1))
    (w2 : W[3] + W[12] = 1 → mem.read (fp * ((g ^ 2) * oout)) = some (keccakWrites O W fb fa pa 2))
    (w3 : W[3] = 1 → mem.read (fp * ((g ^ 3) * oout)) = some (keccakWrites O W fb fa pa 3))
    (w4 : W[3] = 1 → mem.read (fp * ((g ^ 4) * oout)) = some (keccakWrites O W fb fa pa 4))
    (w5 : W[3] = 1 → mem.read (fp * ((g ^ 5) * oout)) = some (keccakWrites O W fb fa pa 5))
    (w6 : W[3] = 1 → mem.read (fp * ((g ^ 6) * oout)) = some (keccakWrites O W fb fa pa 6))
    (w7 : W[3] = 1 → mem.read (fp * ((g ^ 7) * oout)) = some (keccakWrites O W fb fa pa 7))
    (w8 : W[3] = 1 → mem.read (fp * ((g ^ 8) * oout)) = some (keccakWrites O W fb fa pa 8))
    (w9 : W[3] = 1 → mem.read (fp * ((g ^ 9) * oout)) = some (keccakWrites O W fb fa pa 9))
    (w10 : W[3] = 1 → mem.read (fp * ((g ^ 10) * oout)) = some (keccakWrites O W fb fa pa 10))
    (w11 : W[3] = 1 → mem.read (fp * ((g ^ 11) * oout)) = some (keccakWrites O W fb fa pa 11))
    (w12 : W[3] = 1 → mem.read (fp * ((g ^ 12) * oout)) = some (keccakWrites O W fb fa pa 12)) :
    KeccakBound mem ⟨pc, fp, F, pb, pa, om, otail, ob8, ocap, oout, ox, fill, fb, fa, L, O, W, cnt,
        rbc⟩ ∧
      (W[3] + W[12] = 0 ∨ W[3] + W[12] = 1) ∧ (W[3] = 0 ∨ W[3] = 1) := by
  obtain ⟨-, hinw⟩ := hv
  rw [keccak_tuple] at hdec
  obtain ⟨f, rfl⟩ := keccak_flags_of_decode hdec
  have hW : ∀ k (hk : k < 13), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k) := fun k hk ↦
    (hinw ⟨k, by omega⟩).trans (inputWordK_flag _ f _ _ hk)
  have hc := keccakCells_eq f L W fill hW
  have hwr := keccakWrites_eq f O W fb fa pa hW
  obtain ⟨gw2, gw⟩ := keccak_gates f W hW
  refine ⟨⟨f, rfl, fun c ↦ ?_, fun c hcw ↦ ?_⟩, ?_⟩
  · refine Eq.trans ?_ (congrArg some (hc c))
    fin_cases c
    exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  · refine Eq.trans ?_ (congrArg some (hwr c))
    fin_cases c
    · exact w0
    · exact w1
    · exact w2 (gw2.trans ((congrArg bitK hcw).trans rfl))
    · exact w3 ((gw _ (by native_decide)).trans ((congrArg bitK hcw).trans rfl))
    · exact w4 ((gw _ (by native_decide)).trans ((congrArg bitK hcw).trans rfl))
    · exact w5 ((gw _ (by native_decide)).trans ((congrArg bitK hcw).trans rfl))
    · exact w6 ((gw _ (by native_decide)).trans ((congrArg bitK hcw).trans rfl))
    · exact w7 ((gw _ (by native_decide)).trans ((congrArg bitK hcw).trans rfl))
    · exact w8 ((gw _ (by native_decide)).trans ((congrArg bitK hcw).trans rfl))
    · exact w9 ((gw _ (by native_decide)).trans ((congrArg bitK hcw).trans rfl))
    · exact w10 ((gw _ (by native_decide)).trans ((congrArg bitK hcw).trans rfl))
    · exact w11 ((gw _ (by native_decide)).trans ((congrArg bitK hcw).trans rfl))
    · exact w12 ((gw _ (by native_decide)).trans ((congrArg bitK hcw).trans rfl))
  · rw [gw2, gw 3 (by native_decide)]
    exact ⟨bitK_bit _, bitK_bit _⟩

/-- **What a bound row's circuit checks**: the decoded bytecode entry and the reads its gates
make, from its words and its bindings. -/
theorem keccak_holds_of {κ : ℕ} {mem : MemoryImage κ}
    {pc fp F pb pa otail ob8 ocap oout fill fb fa rbc : K} {om : Vector K 4} {ox : Vector K 2}
    {L : Vector K 25} {O : Vector K 36} {W : Vector K 27} {cnt : Vector K 30}
    (hv : KeccakRowValid
      ⟨pc, fp, F, pb, pa, om, otail, ob8, ocap, oout, ox, fill, fb, fa, L, O, W, cnt, rbc⟩)
    (h : KeccakBound mem
      ⟨pc, fp, F, pb, pa, om, otail, ob8, ocap, oout, ox, fill, fb, fa, L, O, W, cnt, rbc⟩) :
    (∃ ins, decode (#v[Opcode.keccak.busCode] ++ #v[om[0], om[1], om[2], om[3], otail, ob8, ocap,
        oout, ox[0], ox[1], F, 0]) = some ins) ∧
      (mem.read (fp * om[0]) = some (keccakCells L W fill 0)) ∧
      (mem.read (fp * om[1]) = some (keccakCells L W fill 1)) ∧
      (mem.read (fp * om[2]) = some (keccakCells L W fill 2)) ∧
      (mem.read (fp * om[3]) = some (keccakCells L W fill 3)) ∧
      (mem.read (fp * ((g ^ 0) * otail)) = some (keccakCells L W fill 4)) ∧
      (mem.read (fp * ((g ^ 1) * otail)) = some (keccakCells L W fill 5)) ∧
      (mem.read (fp * ((g ^ 2) * otail)) = some (keccakCells L W fill 6)) ∧
      (mem.read (fp * ((g ^ 3) * otail)) = some (keccakCells L W fill 7)) ∧
      (mem.read (fp * ob8) = some (keccakCells L W fill 8)) ∧
      (mem.read (fp * ((g ^ 0) * ocap)) = some (keccakCells L W fill 9)) ∧
      (mem.read (fp * ((g ^ 1) * ocap)) = some (keccakCells L W fill 10)) ∧
      (mem.read (fp * ((g ^ 2) * ocap)) = some (keccakCells L W fill 11)) ∧
      (mem.read (fp * ((g ^ 3) * ocap)) = some (keccakCells L W fill 12)) ∧
      (mem.read (fp * ((g ^ 0) * ox[0])) = some (keccakCells L W fill 13)) ∧
      (mem.read (fp * ((g ^ 1) * ox[0])) = some (keccakCells L W fill 14)) ∧
      (mem.read (fp * ((g ^ 0) * ox[1])) = some (keccakCells L W fill 15)) ∧
      (mem.read (fp * ((g ^ 1) * ox[1])) = some (keccakCells L W fill 16)) ∧
      (mem.read (fp * ((g ^ 0) * oout)) = some (keccakWrites O W fb fa pa 0)) ∧
      (mem.read (fp * ((g ^ 1) * oout)) = some (keccakWrites O W fb fa pa 1)) ∧
      (W[3] + W[12] = 1 → mem.read (fp * ((g ^ 2) * oout)) = some (keccakWrites O W fb fa pa 2)) ∧
      (W[3] = 1 → mem.read (fp * ((g ^ 3) * oout)) = some (keccakWrites O W fb fa pa 3)) ∧
      (W[3] = 1 → mem.read (fp * ((g ^ 4) * oout)) = some (keccakWrites O W fb fa pa 4)) ∧
      (W[3] = 1 → mem.read (fp * ((g ^ 5) * oout)) = some (keccakWrites O W fb fa pa 5)) ∧
      (W[3] = 1 → mem.read (fp * ((g ^ 6) * oout)) = some (keccakWrites O W fb fa pa 6)) ∧
      (W[3] = 1 → mem.read (fp * ((g ^ 7) * oout)) = some (keccakWrites O W fb fa pa 7)) ∧
      (W[3] = 1 → mem.read (fp * ((g ^ 8) * oout)) = some (keccakWrites O W fb fa pa 8)) ∧
      (W[3] = 1 → mem.read (fp * ((g ^ 9) * oout)) = some (keccakWrites O W fb fa pa 9)) ∧
      (W[3] = 1 → mem.read (fp * ((g ^ 10) * oout)) = some (keccakWrites O W fb fa pa 10)) ∧
      (W[3] = 1 → mem.read (fp * ((g ^ 11) * oout)) = some (keccakWrites O W fb fa pa 11)) ∧
      (W[3] = 1 → mem.read (fp * ((g ^ 12) * oout)) = some (keccakWrites O W fb fa pa 12)) := by
  obtain ⟨-, hinw⟩ := hv
  obtain ⟨f, rfl, hb⟩ := h
  have hW : ∀ k (hk : k < 13), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k) := fun k hk ↦
    (hinw ⟨k, by omega⟩).trans (inputWordK_flag _ f _ _ hk)
  have hc := keccakCells_eq f L W fill hW
  have hwr := keccakWrites_eq f O W fb fa pa hW
  obtain ⟨gw2, gw⟩ := keccak_gates f W hW
  have hr := fun c ↦ (hb.cells c).trans (congrArg some (hc c).symm)
  have hw := fun c hcw ↦ (hb.writes c hcw).trans (congrArg some (hwr c).symm)
  have hg := fun (c : Fin 13) (hc : 3 ≤ c.val) (hg : W[3] = 1) ↦
    hw c (eq_true_of_bitK ((gw c hc).symm.trans hg))
  refine ⟨⟨_, by rw [keccak_entry]; exact decode_entry _⟩, hr 0, hr 1, hr 2, hr 3, hr 4, hr 5,
    hr 6, hr 7, hr 8, hr 9, hr 10, hr 11, hr 12, hr 13, hr 14, hr 15, hr 16,
    hw 0 (by simp [KeccakFlagBits.writes]), hw 1 (by simp [KeccakFlagBits.writes]),
    fun h2 ↦ hw 2 (eq_true_of_bitK (gw2.symm.trans h2)),
    hg 3 (by native_decide), hg 4 (by native_decide), hg 5 (by native_decide), hg 6 (by native_decide),
    hg 7 (by native_decide), hg 8 (by native_decide), hg 9 (by native_decide), hg 10 (by native_decide), hg 11 (by native_decide),
    hg 12 (by native_decide)⟩

/-! ## The table -/

set_option maxHeartbeats 400000 in
/-- **The `KECCAK` table** (`flushesKeccak`): the state step, the bytecode read, the seventeen
cells read and the thirteen writes, the first two always, the others gated. Returns the pushed
successor `(g·pc, fp)`. -/
def keccakTable : GeneralFormalCircuit K KeccakRow Registers where
  name := "KECCAK"
  main r := do
    let next : Var Registers K := ⟨Expression.const g * r.pc, r.fp⟩
    StatePull.pull ⟨r.pc, r.fp⟩
    StatePush.push next
    bytecodeRead r.pc r.rbc (Expression.const Opcode.keccak.busCode)
      #v[r.om[0], r.om[1], r.om[2], r.om[3], r.otail, r.ob8, r.ocap, r.oout, r.ox[0], r.ox[1],
        r.fword, 0]
    memRead (r.fp * r.om[0]) r.cnt[0]
      #v[r.lin[0] + r.inw[0] * r.lin[0] + r.inw[0] * r.fill,
        r.lin[1] + r.inw[0] * r.lin[1] + r.inw[0] * r.lin[0], 0]
    memRead (r.fp * r.om[1]) r.cnt[1]
      #v[r.lin[2] + r.inw[0] * r.lin[2] + r.inw[0] * r.lin[1],
        r.lin[3] + r.inw[0] * r.lin[3] + r.inw[0] * r.lin[2], 0]
    memRead (r.fp * r.om[2]) r.cnt[2]
      #v[r.lin[4] + r.inw[0] * r.lin[4] + r.inw[0] * r.lin[3],
        r.lin[5] + r.inw[0] * r.lin[5] + r.inw[0] * r.lin[4] + r.inw[2] * r.inw[13], 0]
    memRead (r.fp * r.om[3]) r.cnt[3]
      #v[r.lin[6] + r.inw[0] * r.lin[6] + r.inw[0] * r.lin[5] + r.inw[2] * r.lin[6],
        r.lin[7] + r.inw[0] * r.lin[7] + r.inw[0] * r.lin[6] + r.inw[2] * r.lin[7], 0]
    memRead (r.fp * (Expression.const (g ^ 0) * r.otail)) r.cnt[4]
      #v[r.lin[8] + r.inw[0] * r.lin[8] + r.inw[0] * r.lin[7] + r.inw[2] * r.lin[8],
        r.lin[9] + r.inw[0] * r.lin[9] + r.inw[0] * r.lin[8] + r.inw[2] * r.lin[9], 0]
    memRead (r.fp * (Expression.const (g ^ 1) * r.otail)) r.cnt[5]
      #v[r.lin[10] + r.inw[0] * r.lin[10] + r.inw[0] * r.lin[9] + r.inw[2] * r.inw[14],
        r.lin[11] + r.inw[0] * r.lin[11] + r.inw[0] * r.lin[10], 0]
    memRead (r.fp * (Expression.const (g ^ 2) * r.otail)) r.cnt[6]
      #v[r.lin[12] + r.inw[0] * r.lin[12] + r.inw[0] * r.lin[11],
        r.lin[13] + r.inw[0] * r.lin[13] + r.inw[0] * r.lin[12], 0]
    memRead (r.fp * (Expression.const (g ^ 3) * r.otail)) r.cnt[7]
      #v[r.lin[14] + r.inw[0] * r.lin[14] + r.inw[0] * r.lin[13],
        r.lin[15] + r.inw[0] * r.lin[15] + r.inw[0] * r.lin[14], 0]
    memRead (r.fp * r.ob8) r.cnt[8]
      #v[r.lin[16] + r.inw[0] * r.lin[16] + r.inw[0] * r.lin[15],
        r.fill + r.inw[0] * r.fill + r.inw[0] * r.lin[16], 0]
    memRead (r.fp * (Expression.const (g ^ 0) * r.ocap)) r.cnt[9]
      #v[r.lin[17],
        r.lin[18], 0]
    memRead (r.fp * (Expression.const (g ^ 1) * r.ocap)) r.cnt[10]
      #v[r.lin[19],
        r.lin[20], 0]
    memRead (r.fp * (Expression.const (g ^ 2) * r.ocap)) r.cnt[11]
      #v[r.lin[21],
        r.lin[22], 0]
    memRead (r.fp * (Expression.const (g ^ 3) * r.ocap)) r.cnt[12]
      #v[r.lin[23],
        r.lin[24], 0]
    memRead (r.fp * (Expression.const (g ^ 0) * r.ox[0])) r.cnt[13]
      #v[r.inw[2] * r.inw[15],
        r.inw[2] * r.inw[16], 0]
    memRead (r.fp * (Expression.const (g ^ 1) * r.ox[0])) r.cnt[14]
      #v[r.inw[2] * r.inw[17],
        0, 0]
    memRead (r.fp * (Expression.const (g ^ 0) * r.ox[1])) r.cnt[15]
      #v[r.inw[2] * r.inw[18],
        r.inw[2] * r.inw[19], 0]
    memRead (r.fp * (Expression.const (g ^ 1) * r.ox[1])) r.cnt[16]
      #v[r.inw[2] * r.inw[20],
        0, 0]
    memRead (r.fp * (Expression.const (g ^ 0) * r.oout)) r.cnt[17]
      #v[r.out[0] + r.inw[1] * r.out[0] + r.inw[5] * (r.out[0] + r.out[0]) + r.inw[6] * (r.out[0] + r.out[28] + r.inw[21]) + r.inw[7] * (r.out[0] + r.out[27] + r.inw[22]) + r.inw[8] * (r.out[0] + r.out[26] + r.inw[23]) + r.inw[9] * (r.out[0] + r.fillB) + r.inw[10] * (r.out[0] + r.fillB) + r.inw[11] * (r.out[0] + r.fillB) + r.inw[12] * (r.out[0] + r.fillB),
        r.out[1] + r.inw[1] * r.out[1] + r.inw[1] * r.out[0] + r.inw[5] * (r.out[1] + r.out[1]) + r.inw[6] * (r.out[1] + r.out[31]) + r.inw[7] * (r.out[1] + r.out[30]) + r.inw[8] * (r.out[1] + r.out[29]) + r.inw[9] * (r.out[1] + r.out[0]) + r.inw[10] * (r.out[1] + r.out[28] + r.inw[21]) + r.inw[11] * (r.out[1] + r.out[27] + r.inw[22]) + r.inw[12] * (r.out[1] + r.out[26] + r.inw[23]), 0]
    memRead (r.fp * (Expression.const (g ^ 1) * r.oout)) r.cnt[18]
      #v[r.out[2] + r.inw[1] * r.out[2] + r.inw[1] * r.out[1] + r.inw[5] * (r.out[2] + r.out[25] + r.partA + r.inw[25]) + r.inw[6] * (r.out[2] + r.out[34] + r.partA + r.inw[26]) + r.inw[7] * (r.out[2] + r.out[33]) + r.inw[8] * (r.out[2] + r.out[32]) + r.inw[9] * (r.out[2] + r.out[1]) + r.inw[10] * (r.out[2] + r.out[31]) + r.inw[11] * (r.out[2] + r.out[30]) + r.inw[12] * (r.out[2] + r.out[29]),
        r.out[3] + r.inw[1] * r.out[3] + r.inw[1] * r.out[2] + r.inw[5] * (r.out[3] + r.fillA) + r.inw[6] * (r.out[3] + r.fillA) + r.inw[7] * (r.out[3] + r.fillA) + r.inw[8] * (r.out[3] + r.out[35] + r.partA + r.inw[24]) + r.inw[9] * (r.out[3] + r.out[25] + r.partA + r.inw[25]) + r.inw[10] * (r.out[3] + r.out[34] + r.partA + r.inw[26]) + r.inw[11] * (r.out[3] + r.out[33]) + r.inw[12] * (r.out[3] + r.out[32]), 0]
    memReadIf (r.inw[3] + r.inw[12]) (r.fp * (Expression.const (g ^ 2) * r.oout)) r.cnt[19]
      #v[r.out[4] + r.inw[1] * r.out[4] + r.inw[1] * r.out[3] + r.inw[12] * (r.out[4] + r.out[35] + r.partA + r.inw[24]),
        r.out[5] + r.inw[1] * r.out[5] + r.inw[1] * r.out[4] + r.inw[12] * (r.out[5] + r.fillA), 0]
    memReadIf (r.inw[3]) (r.fp * (Expression.const (g ^ 3) * r.oout)) r.cnt[20]
      #v[r.out[6] + r.inw[1] * r.out[6] + r.inw[1] * r.out[5],
        r.out[7] + r.inw[1] * r.out[7] + r.inw[1] * r.out[6], 0]
    memReadIf (r.inw[3]) (r.fp * (Expression.const (g ^ 4) * r.oout)) r.cnt[21]
      #v[r.out[8] + r.inw[1] * r.out[8] + r.inw[1] * r.out[7],
        r.out[9] + r.inw[1] * r.out[9] + r.inw[1] * r.out[8], 0]
    memReadIf (r.inw[3]) (r.fp * (Expression.const (g ^ 5) * r.oout)) r.cnt[22]
      #v[r.out[10] + r.inw[1] * r.out[10] + r.inw[1] * r.out[9],
        r.out[11] + r.inw[1] * r.out[11] + r.inw[1] * r.out[10], 0]
    memReadIf (r.inw[3]) (r.fp * (Expression.const (g ^ 6) * r.oout)) r.cnt[23]
      #v[r.out[12] + r.inw[1] * r.out[12] + r.inw[1] * r.out[11],
        r.out[13] + r.inw[1] * r.out[13] + r.inw[1] * r.out[12], 0]
    memReadIf (r.inw[3]) (r.fp * (Expression.const (g ^ 7) * r.oout)) r.cnt[24]
      #v[r.out[14] + r.inw[1] * r.out[14] + r.inw[1] * r.out[13],
        r.out[15] + r.inw[1] * r.out[15] + r.inw[1] * r.out[14], 0]
    memReadIf (r.inw[3]) (r.fp * (Expression.const (g ^ 8) * r.oout)) r.cnt[25]
      #v[r.out[16] + r.inw[1] * r.out[16] + r.inw[1] * r.out[15],
        r.inw[1] * r.out[16], 0]
    memReadIf (r.inw[3]) (r.fp * (Expression.const (g ^ 9) * r.oout)) r.cnt[26]
      #v[r.out[17],
        r.out[18], 0]
    memReadIf (r.inw[3]) (r.fp * (Expression.const (g ^ 10) * r.oout)) r.cnt[27]
      #v[r.out[19],
        r.out[20], 0]
    memReadIf (r.inw[3]) (r.fp * (Expression.const (g ^ 11) * r.oout)) r.cnt[28]
      #v[r.out[21],
        r.out[22], 0]
    memReadIf (r.inw[3]) (r.fp * (Expression.const (g ^ 12) * r.oout)) r.cnt[29]
      #v[r.out[23],
        r.out[24], 0]
    pure next
  channelsWithRequirements := [StatePush.toRaw, MemPush.toRaw, BytecodePush.toRaw, MemPull.toRaw]
  requirementsChannelsLawful input offset := by req_lawful offset
  Assumptions r _ := KeccakRowValid r
  Spec := KeccakSpec
  ProverAssumptions r data _ := KeccakRowValid r ∧ KeccakBound (imageOf data).2 r
  soundness := by
    circuit_proof_start [StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
      memRead, memReadIf, bytecodeRead]
    obtain ⟨_, _, _, _, _, hom, _, _, _, _, hox, _, _, _, hlin, hout, hinw, _, _⟩ := h_input
    simp only [← Vector.getElem_map (Expression.eval env), hom, hox, hlin, hout, hinw] at h_holds
    obtain ⟨⟨ins, hdec⟩, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
      w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12⟩ := h_holds
    have hb := keccak_bound_of (pc := input_pc) (cnt := input_cnt) (rbc := input_rbc)
      h_assumptions hdec h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 w0 w1 w2 w3 w4
      w5 w6 w7 w8 w9 w10 w11 w12
    refine ⟨⟨hb.1, rfl⟩, ?_⟩
    simp only [← Vector.getElem_map (Expression.eval env), hinw]
    exact hb.2
  completeness := by
    circuit_proof_start [StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
      memRead, memReadIf, bytecodeRead]
    obtain ⟨_, _, _, _, _, hom, _, _, _, _, hox, _, _, _, hlin, hout, hinw, _, _⟩ := h_input
    simp only [← Vector.getElem_map (Expression.eval env.toEnvironment), hom, hox, hlin, hout,
      hinw]
    exact keccak_holds_of h_assumptions.1 h_assumptions.2

end LeanVM.Arithmetization
