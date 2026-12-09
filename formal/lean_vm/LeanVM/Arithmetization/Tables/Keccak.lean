/-
  LeanVM.Arithmetization.Tables.Keccak

  The `KECCAK` table: one Clean component per row, sound and complete for the row's bindings to an
  image under the flags its bytecode entry names; the permutation, the input and output words, the
  previous row's words and the row index are the table's validity, which the verifier establishes
  outside the bus.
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
`crates/verifier/src/layout.rs`), the flushes `flushesKeccak` and the constraints
`keccakConstraints`.

**The row** `KeccakRow` is the column list: `pc, fp`, the flag word `F` (`fword`), the fill limb
`fill1`; the operands `o_m₀, …, o_m₅` (`om`), `o_run`, `o_b8`, `o_tok`, `o_out`; the immediate; the
fill limb `fill0`; the 25 input lanes (`lin`), the 35 output words (`out`), the previous row's 29
words (`prev`), the row index (`idx`), the 39 input words (`inw`: the flags, bits of `F`, then
words of the lanes and of `fill1`); a memory count per cell (`cnt`: the nine message cells, the
token, the three writes) and the bytecode count `rbc`.

**The constraints.** Each capacity lane of the input is the previous row's times the link
(`in_l + (cont_e + cont_o)·prev_l`, `l ≥ 17`), and a left node's lane `7` carries the previous
piece (`nodeL·(lo16(in_7) + prev_piece)`).

**The flushes** are `flushesKeccak`'s: the state step, the bytecode read, the nine message cells
(cells `0`, `3`, `4` unless their gates, `memReadIf` on `1 + Σ gate`), the token under a link, and
the three gated writes.

**The relation.** `KeccakBound mem r` binds the row to an image under the flags its flag word is
(`KeccakBindings`), given the row's input and output words (`KeccakRowValid`, the component's
assumption). The permutation, the previous row's words and the index are facts about the table,
the statement's `KeccakTableValid`.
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
  /-- The operand `o_tok`: the token a linked row reads. -/
  otok : α
  /-- The operand `o_out`: the first output cell, the second after it, a token after them. -/
  oout : α
  /-- The immediate, added to cell `2`'s high limb. -/
  imm : α
  /-- The fill limb `fill0`. -/
  fill0 : α
  /-- The input state's lanes. -/
  lin : Vector α 25
  /-- The output words (`outputWords`). -/
  out : Vector α 35
  /-- The previous row's words (`keccakPrevWords`). -/
  prev : Vector α 29
  /-- The row's index, `g^row`. -/
  idx : α
  /-- The input words (`inputWords`). -/
  inw : Vector α 39
  /-- The read counts: the nine message cells, the token, then the three writes. -/
  cnt : Vector α 13
  /-- The read count of the bytecode entry at `pc`. -/
  rbc : α
  deriving ProvableStruct

/-- The input state of a row. -/
def KeccakRow.lanes (r : KeccakRow K) : KeccakState := Vector.ofFn fun l ↦ r.lin[l].lane

/-- The previous row's word `j`, zero past them. -/
def KeccakRow.prevCol (r : KeccakRow K) (j : ℕ) : K := if h : j < 29 then r.prev[j] else 0

/-- Input word `v`, zero past them. -/
def KeccakRow.inwCol (r : KeccakRow K) (v : ℕ) : K := if h : v < 39 then r.inw[v] else 0

/-- Output word `w`, zero past them. -/
def KeccakRow.outCol (r : KeccakRow K) (w : ℕ) : K := if h : w < 35 then r.out[w] else 0

/-- **A row's words are its lanes'**: its output words are those of Keccak-f[1600] of its input
lanes (the Keccak reduction), its input words those of its lanes, flag word and fill limb (the
shift sumcheck). -/
def KeccakRowValid (r : KeccakRow K) : Prop :=
  (∀ w : Fin 35, r.out[w] = outputWordK (keccakF1600 r.lanes) w) ∧
    ∀ v : Fin 39, r.inw[v] = inputWordK r.lanes r.fword r.fill1 v

theorem laneK_lanes (r : KeccakRow K) {l : ℕ} (hl : l < 25) : laneK r.lanes l = r.lin[l] := by
  simp [laneK, KeccakRow.lanes, lane_ofFn _ hl]

/-! ## The flags -/

/-- A bit as a word. -/
def bitK (b : Bool) : K := if b then 1 else 0

theorem bitK_mul (b : Bool) (x : K) : bitK b * x = if b then x else 0 := by
  cases b <;> simp [bitK]

theorem bitK_bit (b : Bool) : bitK b = 0 ∨ bitK b = 1 := by
  cases b <;> simp [bitK]

theorem eq_true_of_bitK {b : Bool} (h : bitK b = 1) : b = true := by
  cases b
  · exact absurd h (by simp [bitK])
  · rfl

/-- A flag word's flags as words: input word `k < 30` of a row whose flag word is the combination
`f`'s is `f`'s bit `k`. -/
theorem inputWordK_flag (L : KeccakState) (f : KeccakFlags) (fill1 : K) {k : ℕ} (hk : k < 30) :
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

/-! ## The relation -/

/-- The four limbs a stream write at byte `2·sc` writes to `[o_out]` and `[g · o_out]`, from the
output words `O`, the input words `W` (`fill1`'s low bytes) and the fill limbs. -/
def streamLimbs (O W : ℕ → K) (fill0 fill1 : K) : ℕ → Vector K 4
  | 0 => #v[O 0, O 1, O 25 + fill1 + W 35, fill0]
  | 1 => #v[O 28 + W 35, O 31, O 34 + fill1 + W 36, fill0]
  | 2 => #v[O 27 + W 36, O 30, O 33 + fill1 + W 37, fill0]
  | 3 => #v[O 26 + W 37, O 29, O 32, fill0]
  | 4 => #v[fill0, O 0, O 1, O 25 + fill1 + W 35]
  | 5 => #v[fill0, O 28 + W 35, O 31, O 34 + fill1 + W 36]
  | 6 => #v[fill0, O 27 + W 36, O 30, O 33 + fill1 + W 37]
  | 7 => #v[fill0, O 26 + W 37, O 29, O 32]
  | _ => #v[0, 0, 0, 0]

/-- The four limbs a row writes to `[o_out]` and `[g · o_out]` under the flags `f`: a stream
write's, or the output's lanes `0…3`, under `trunc` the piece then zero. -/
def writeLimbs (f : KeccakFlagBits) (O W : ℕ → K) (fill0 fill1 : K) : Vector K 4 :=
  match f.sw with
  | some sc => streamLimbs O W fill0 fill1 sc
  | none => #v[O 0, O 1, if f.trunc then O 25 else O 2, if f.trunc then 0 else O 3]

/-- The row's bindings to an image under the flags `f`. -/
structure KeccakBindings {κ : ℕ} (mem : MemoryImage κ) (r : KeccakRow K) (f : KeccakFlags) :
    Prop where
  /-- Each message cell the flags read holds the row's cell (`rowCells`). -/
  cells : ∀ c : Fin 9, f.skips c = false → mem.read (r.fp * keccakMessageOffset r.om r.orun r.ob8 c) =
    some (rowCells f.toKeccakFlagBits r.lanes r.prevCol r.inwCol r.fill0 r.imm c)
  /-- The capacity lanes are the previous row's in a sponge block, zero otherwise. -/
  capacity : ∀ l (hl : l < 25), 17 ≤ l → r.lin[l] = if f.cont then r.prevCol l else 0
  /-- A left node's lane `7` carries the previous piece. -/
  nodeL : f.nodeL = true → r.inwCol iwLo16In7 = r.prevCol 25
  /-- A linked row reads the token `idx`. -/
  token : f.linked = true → mem.read (r.fp * r.otok) = some (E.ofLimbs r.idx 0)
  /-- Under `w0`, the first output cell. -/
  first : f.w0 = true → mem.read (r.fp * r.oout) = some (E.ofLimbs
    (writeLimbs f.toKeccakFlagBits r.outCol r.inwCol r.fill0 r.fill1)[0]
    (writeLimbs f.toKeccakFlagBits r.outCol r.inwCol r.fill0 r.fill1)[1])
  /-- Under `w1`, the second output cell. -/
  second : f.w1 = true → mem.read (r.fp * (g * r.oout)) = some (E.ofLimbs
    (writeLimbs f.toKeccakFlagBits r.outCol r.inwCol r.fill0 r.fill1)[2]
    (writeLimbs f.toKeccakFlagBits r.outCol r.inwCol r.fill0 r.fill1)[3])
  /-- Under `more`, the token `g·idx`. -/
  more : f.more = true → mem.read (r.fp * (g ^ 2 * r.oout)) = some (E.ofLimbs (g * r.idx) 0)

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
theorem keccak_entry (om : Vector K 6) (orun ob8 otok oout imm : K) (f : KeccakFlags) :
    #v[Opcode.keccak.busCode] ++ #v[om[0], om[1], om[2], om[3], om[4], om[5], orun, ob8, otok,
      oout, keccakFlagWord f, imm] = busEntry (.keccak om orun ob8 otok oout imm f) :=
  Vector.toArray_inj.mp (List.append_toArray _ _)

/-- The nine cells the circuit reads, of the lanes `L`, the previous words `P` and the input words
`W` (`flushesKeccak`). -/
def keccakCells (L : Vector K 25) (P : Vector K 29) (W : Vector K 39) (fill0 imm : K) :
    Fin 9 → E
  | 0 => ⟨L[0] + W[0] * L[0] + W[0] * fill0 + W[5] * P[0] + W[21] * fill0 + W[22] * fill0 + W[23] * fill0 + W[24] * fill0 + W[25] * fill0 + W[26] * fill0 + W[27] * fill0 + W[28] * fill0,
    L[1] + W[0] * L[1] + W[0] * L[0] + W[5] * P[1] + W[6] * P[0]⟩
  | 1 => ⟨L[2] + W[0] * L[2] + W[0] * L[1] + W[5] * P[2] + W[6] * P[1] + W[20] * W[30],
    L[3] + W[0] * L[3] + W[0] * L[2] + W[5] * P[3] + W[6] * P[2]⟩
  | 2 => ⟨L[4] + W[0] * L[4] + W[0] * L[3] + W[5] * P[4] + W[6] * P[3] + W[7] * L[3] + W[7] * W[33],
    L[5] + W[0] * L[5] + W[0] * L[4] + W[5] * P[5] + W[6] * P[4] + imm + W[12] * L[4] + (g ^ 8) * (W[12] * W[34]) + W[13] * L[4] + (g ^ 7) * (W[13] * W[34]) + W[14] * L[4] + (g ^ 6) * (W[14] * W[34]) + W[15] * L[4] + (g ^ 5) * (W[15] * W[34]) + W[16] * L[4] + (g ^ 4) * (W[16] * W[34]) + W[17] * L[4] + (g ^ 3) * (W[17] * W[34]) + W[18] * L[4] + (g ^ 2) * (W[18] * W[34]) + W[19] * L[4] + (g ^ 1) * (W[19] * W[34])⟩
  | 3 => ⟨L[6] + W[0] * L[6] + W[0] * L[5] + W[5] * P[6] + W[6] * P[5] + W[9] * P[0] + W[10] * P[0],
    L[7] + W[0] * L[7] + W[0] * L[6] + W[5] * P[7] + W[6] * P[6] + W[9] * P[1] + W[10] * P[1]⟩
  | 4 => ⟨L[8] + W[0] * L[8] + W[0] * L[7] + W[5] * P[8] + W[6] * P[7] + W[8] * W[31] + W[9] * P[25] + W[11] * W[31] + W[11] * P[26] + W[29] * W[38],
    L[9] + W[0] * L[9] + W[0] * L[8] + W[5] * P[9] + W[6] * P[8] + W[11] * P[27]⟩
  | 5 => ⟨L[10] + W[0] * L[10] + W[0] * L[9] + W[5] * P[10] + W[6] * P[9] + W[10] * W[32] + W[11] * P[28],
    L[11] + W[0] * L[11] + W[0] * L[10] + W[5] * P[11] + W[6] * P[10]⟩
  | 6 => ⟨L[12] + W[0] * L[12] + W[0] * L[11] + W[5] * P[12] + W[6] * P[11],
    L[13] + W[0] * L[13] + W[0] * L[12] + W[5] * P[13] + W[6] * P[12]⟩
  | 7 => ⟨L[14] + W[0] * L[14] + W[0] * L[13] + W[5] * P[14] + W[6] * P[13],
    L[15] + W[0] * L[15] + W[0] * L[14] + W[5] * P[15] + W[6] * P[14]⟩
  | 8 => ⟨L[16] + W[0] * L[16] + W[0] * L[15] + W[5] * P[16] + W[6] * P[15],
    fill0 + W[0] * fill0 + W[0] * L[16] + W[6] * P[16]⟩

/-- The four limbs the circuit writes to `[o_out]` and `[g · o_out]` (`flushesKeccak`). -/
def keccakWrites (O : Vector K 35) (W : Vector K 39) (fill0 fill1 : K) : Vector K 4 :=
  #v[O[0] + W[21] * (O[0] + O[0]) + W[22] * (O[28] + W[35] + O[0]) + W[23] * (O[27] + W[36] + O[0]) + W[24] * (O[26] + W[37] + O[0]) + W[25] * (fill0 + O[0]) + W[26] * (fill0 + O[0]) + W[27] * (fill0 + O[0]) + W[28] * (fill0 + O[0]),
    O[1] + W[21] * (O[1] + O[1]) + W[22] * (O[31] + O[1]) + W[23] * (O[30] + O[1]) + W[24] * (O[29] + O[1]) + W[25] * (O[0] + O[1]) + W[26] * (O[28] + W[35] + O[1]) + W[27] * (O[27] + W[36] + O[1]) + W[28] * (O[26] + W[37] + O[1]),
    O[2] + W[3] * O[2] + W[3] * O[25] + W[21] * (O[25] + fill1 + W[35] + O[2]) + W[22] * (O[34] + fill1 + W[36] + O[2]) + W[23] * (O[33] + fill1 + W[37] + O[2]) + W[24] * (O[32] + O[2]) + W[25] * (O[1] + O[2]) + W[26] * (O[31] + O[2]) + W[27] * (O[30] + O[2]) + W[28] * (O[29] + O[2]),
    O[3] + W[3] * O[3] + W[21] * (fill0 + O[3]) + W[22] * (fill0 + O[3]) + W[23] * (fill0 + O[3]) + W[24] * (fill0 + O[3]) + W[25] * (O[25] + fill1 + W[35] + O[3]) + W[26] * (O[34] + fill1 + W[36] + O[3]) + W[27] * (O[33] + fill1 + W[37] + O[3]) + W[28] * (O[32] + O[3])]

/-- A column vector read as a function, zero past it. -/
def colOf {n : ℕ} (V : Vector K n) (i : ℕ) : K := if h : i < n then V[i] else 0

private theorem ofLane_lane' (a : K) : K.ofLane a.lane = a := rfl

set_option hygiene false in
/-- Rewrites the writes' flag columns by the flags `h` and unfolds `writeLimbs`. -/
local macro "write_simp" : tactic => `(tactic| (simp (disch := omega) [keccakWrites, writeLimbs,
  streamLimbs, colOf, h, bitK_mul, CharTwo.add_self_eq_zero] <;>
  (try abel_nf) <;> simp [two_nsmul, CharTwo.add_self_eq_zero, CharTwo.two_eq_zero]))

set_option hygiene false in
/-- Rewrites a cell's flag columns by the flags `h` and unfolds `rowCells`. -/
local macro "cell_simp" : tactic => `(tactic| simp (disch := omega) [keccakCells, rowCells,
  cellLanes, rowLimb, cellExtra, laneK, lane_ofFn, colOf, h, bitK_mul, iwLo16In2, iwUswIn3,
  iwVswIn4, iwLo16In7, iwLo32In9, iwMidIn7, keccakFlagCount, CharTwo.add_self_eq_zero,
  ofLane_lane'] <;> (try split_ifs) <;>
  first | trivial | exact ⟨trivial, trivial⟩ | (constructor <;> abel) | abel)

private theorem keccakCells_eq_0_false (f : KeccakFlags) (L : Vector K 25) (P : Vector K 29)
    (W : Vector K 39) (fill0 imm : K)
    (hW : ∀ k (hk : k < 30), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k))
    (ho : f.odd = false) :
    keccakCells L P W fill0 imm 0 =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf P) (colOf W)
        fill0 imm 0 := by
  have h := fun k (hk : k < 30) ↦ hW k hk
  obtain ⟨⟨odd, w0, w1, trunc, more, cont, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  subst ho
  simp only [keccakFlagBit] at h
  rcases sw with _ | ⟨u, hu⟩ <;> try interval_cases u
  all_goals cell_simp

private theorem keccakCells_eq_0_true (f : KeccakFlags) (L : Vector K 25) (P : Vector K 29)
    (W : Vector K 39) (fill0 imm : K)
    (hW : ∀ k (hk : k < 30), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k))
    (ho : f.odd = true) :
    keccakCells L P W fill0 imm 0 =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf P) (colOf W)
        fill0 imm 0 := by
  have h := fun k (hk : k < 30) ↦ hW k hk
  obtain ⟨⟨odd, w0, w1, trunc, more, cont, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  subst ho
  simp only [keccakFlagBit] at h
  rcases sw with _ | ⟨u, hu⟩ <;> try interval_cases u
  all_goals cell_simp

private theorem keccakCells_eq_1 (f : KeccakFlags) (L : Vector K 25) (P : Vector K 29)
    (W : Vector K 39) (fill0 imm : K)
    (hW : ∀ k (hk : k < 30), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) :
    keccakCells L P W fill0 imm 1 =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf P) (colOf W)
        fill0 imm 1 := by
  have h := fun k (hk : k < 30) ↦ hW k hk
  obtain ⟨⟨odd, w0, w1, trunc, more, cont, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [keccakFlagBit] at h
  cases odd <;> cell_simp

private theorem keccakCells_eq_2_false (f : KeccakFlags) (L : Vector K 25) (P : Vector K 29)
    (W : Vector K 39) (fill0 imm : K)
    (hW : ∀ k (hk : k < 30), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k))
    (ho : f.odd = false) :
    keccakCells L P W fill0 imm 2 =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf P) (colOf W)
        fill0 imm 2 := by
  have h := fun k (hk : k < 30) ↦ hW k hk
  obtain ⟨⟨odd, w0, w1, trunc, more, cont, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  subst ho
  simp only [keccakFlagBit] at h
  rcases shift with _ | ⟨t, ht⟩ <;> try interval_cases t
  all_goals cell_simp

private theorem keccakCells_eq_2_true (f : KeccakFlags) (L : Vector K 25) (P : Vector K 29)
    (W : Vector K 39) (fill0 imm : K)
    (hW : ∀ k (hk : k < 30), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k))
    (ho : f.odd = true) :
    keccakCells L P W fill0 imm 2 =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf P) (colOf W)
        fill0 imm 2 := by
  have h := fun k (hk : k < 30) ↦ hW k hk
  obtain ⟨⟨odd, w0, w1, trunc, more, cont, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  subst ho
  simp only [keccakFlagBit] at h
  rcases shift with _ | ⟨t, ht⟩ <;> try interval_cases t
  all_goals cell_simp

private theorem keccakCells_eq_3 (f : KeccakFlags) (L : Vector K 25) (P : Vector K 29)
    (W : Vector K 39) (fill0 imm : K)
    (hW : ∀ k (hk : k < 30), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) :
    keccakCells L P W fill0 imm 3 =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf P) (colOf W)
        fill0 imm 3 := by
  have h := fun k (hk : k < 30) ↦ hW k hk
  obtain ⟨⟨odd, w0, w1, trunc, more, cont, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [keccakFlagBit] at h
  cases odd <;> cell_simp

private theorem keccakCells_eq_4 (f : KeccakFlags) (L : Vector K 25) (P : Vector K 29)
    (W : Vector K 39) (fill0 imm : K)
    (hW : ∀ k (hk : k < 30), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) :
    keccakCells L P W fill0 imm 4 =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf P) (colOf W)
        fill0 imm 4 := by
  have h := fun k (hk : k < 30) ↦ hW k hk
  obtain ⟨⟨odd, w0, w1, trunc, more, cont, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [keccakFlagBit] at h
  cases odd <;> cell_simp

private theorem keccakCells_eq_5 (f : KeccakFlags) (L : Vector K 25) (P : Vector K 29)
    (W : Vector K 39) (fill0 imm : K)
    (hW : ∀ k (hk : k < 30), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) :
    keccakCells L P W fill0 imm 5 =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf P) (colOf W)
        fill0 imm 5 := by
  have h := fun k (hk : k < 30) ↦ hW k hk
  obtain ⟨⟨odd, w0, w1, trunc, more, cont, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [keccakFlagBit] at h
  cases odd <;> cell_simp

private theorem keccakCells_eq_6 (f : KeccakFlags) (L : Vector K 25) (P : Vector K 29)
    (W : Vector K 39) (fill0 imm : K)
    (hW : ∀ k (hk : k < 30), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) :
    keccakCells L P W fill0 imm 6 =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf P) (colOf W)
        fill0 imm 6 := by
  have h := fun k (hk : k < 30) ↦ hW k hk
  obtain ⟨⟨odd, w0, w1, trunc, more, cont, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [keccakFlagBit] at h
  cases odd <;> cell_simp

private theorem keccakCells_eq_7 (f : KeccakFlags) (L : Vector K 25) (P : Vector K 29)
    (W : Vector K 39) (fill0 imm : K)
    (hW : ∀ k (hk : k < 30), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) :
    keccakCells L P W fill0 imm 7 =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf P) (colOf W)
        fill0 imm 7 := by
  have h := fun k (hk : k < 30) ↦ hW k hk
  obtain ⟨⟨odd, w0, w1, trunc, more, cont, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [keccakFlagBit] at h
  cases odd <;> cell_simp

private theorem keccakCells_eq_8 (f : KeccakFlags) (L : Vector K 25) (P : Vector K 29)
    (W : Vector K 39) (fill0 imm : K)
    (hW : ∀ k (hk : k < 30), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) :
    keccakCells L P W fill0 imm 8 =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf P) (colOf W)
        fill0 imm 8 := by
  have h := fun k (hk : k < 30) ↦ hW k hk
  obtain ⟨⟨odd, w0, w1, trunc, more, cont, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [keccakFlagBit] at h
  cases odd <;> cell_simp

/-- **The circuit's cells are the row's** (`rowCells`), under flags that are a combination's
bits. -/
theorem keccakCells_eq (f : KeccakFlags) (L : Vector K 25) (P : Vector K 29) (W : Vector K 39)
    (fill0 imm : K) (hW : ∀ k (hk : k < 30), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k))
    (c : Fin 9) :
    keccakCells L P W fill0 imm c =
      rowCells f.toKeccakFlagBits (Vector.ofFn fun l : Fin 25 ↦ L[l].lane) (colOf P) (colOf W)
        fill0 imm c := by
  cases ho : f.odd <;> fin_cases c
  exacts [keccakCells_eq_0_false f L P W fill0 imm hW ho,
    keccakCells_eq_1 f L P W fill0 imm hW,
    keccakCells_eq_2_false f L P W fill0 imm hW ho,
    keccakCells_eq_3 f L P W fill0 imm hW,
    keccakCells_eq_4 f L P W fill0 imm hW,
    keccakCells_eq_5 f L P W fill0 imm hW,
    keccakCells_eq_6 f L P W fill0 imm hW,
    keccakCells_eq_7 f L P W fill0 imm hW,
    keccakCells_eq_8 f L P W fill0 imm hW,
    keccakCells_eq_0_true f L P W fill0 imm hW ho,
    keccakCells_eq_1 f L P W fill0 imm hW,
    keccakCells_eq_2_true f L P W fill0 imm hW ho,
    keccakCells_eq_3 f L P W fill0 imm hW,
    keccakCells_eq_4 f L P W fill0 imm hW,
    keccakCells_eq_5 f L P W fill0 imm hW,
    keccakCells_eq_6 f L P W fill0 imm hW,
    keccakCells_eq_7 f L P W fill0 imm hW,
    keccakCells_eq_8 f L P W fill0 imm hW]

/-- **The circuit's writes are the row's** (`writeLimbs`), under flags that are a combination's
bits. -/
theorem keccakWrites_eq (f : KeccakFlags) (O : Vector K 35) (W : Vector K 39) (fill0 fill1 : K)
    (hW : ∀ k (hk : k < 30), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) :
    keccakWrites O W fill0 fill1 = writeLimbs f.toKeccakFlagBits (colOf O) (colOf W) fill0 fill1 := by
  have h := fun k (hk : k < 30) ↦ hW k hk
  have htr := KeccakFlagBits.sw_trunc f.valid
  obtain ⟨⟨odd, w0, w1, trunc, more, cont, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [keccakFlagBit] at h
  rcases sw with _ | ⟨u, hu⟩
  · cases trunc <;> write_simp
  · simp only [Option.isSome_some, forall_const] at htr
    subst htr
    interval_cases u <;> write_simp

private theorem source_of_valid {f : KeccakFlagBits} (h : f.valid = true) :
    (decide ([f.start, f.chain, f.nodeL, f.nodeR].count true ≤ 1) &&
      ([f.start, f.chain, f.nodeL, f.nodeR].count true == 0 || (f.odd && !f.cont))) = true := by
  simp only [KeccakFlagBits.valid, Bool.and_eq_true] at h ⊢
  exact ⟨h.1.1.1.1.1.1.2, h.1.1.1.1.1.2⟩

/-- The link, the sum of the five link flags, is a bit: whether the flags are linked. -/
theorem keccak_link (f : KeccakFlags) (W : Vector K 39)
    (hW : ∀ k (hk : k < 30), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) :
    W[5] + W[6] + W[9] + W[10] + W[11] = bitK f.linked := by
  rw [hW 5 (by decide), hW 6 (by decide), hW 9 (by decide), hW 10 (by decide), hW 11 (by decide)]
  obtain ⟨⟨odd, w0, w1, trunc, more, cont, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  have hs := source_of_valid hv
  simp only [keccakFlagBit, KeccakFlagBits.linked]
  cases odd <;> cases cont <;> cases chain <;> cases nodeL <;> cases nodeR <;> cases start <;>
    first | (simp [bitK, CharTwo.add_self_eq_zero]; done) | (exfalso; simp at hs)

/-- Cell `3`'s gate, `1 + start + nodeR`, is a bit: whether the cell is read. -/
theorem keccak_gate3 (f : KeccakFlags) (W : Vector K 39)
    (hW : ∀ k (hk : k < 30), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k)) :
    1 + W[8] + W[11] = bitK !(f.start || f.nodeR) := by
  rw [hW 8 (by decide), hW 11 (by decide)]
  obtain ⟨⟨odd, w0, w1, trunc, more, cont, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  have hs := source_of_valid hv
  simp only [keccakFlagBit]
  cases nodeR <;> cases start <;> cases chain <;> cases nodeL <;>
    first | (simp [bitK, CharTwo.add_self_eq_zero]; done) | (exfalso; simp at hs)

/-- In characteristic two, `a + b = 0` is `a = b`. -/
theorem eq_of_add_eq_zero' {a b : K} (h : a + b = 0) : a = b := by
  rw [← add_zero a, ← h, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- A capacity lane from its constraint: the previous lane in a sponge block, zero otherwise. -/
theorem capacity_of {b : Bool} {w5 w6 x p : K} (hcont : w5 + w6 = bitK b) (h : x + (w5 + w6) * p = 0) :
    x = if b then p else 0 := by
  rw [eq_of_add_eq_zero' h, hcont, bitK_mul]

/-- A capacity lane's constraint, from the lane. -/
theorem capacity_holds {b : Bool} {w5 w6 x p : K} (h : x = if b then p else 0)
    (hcont : w5 + w6 = bitK b) : x + (w5 + w6) * p = 0 := by
  rw [h, hcont, bitK_mul]
  split <;> simp [CharTwo.add_self_eq_zero]

/-- **A row's bindings, from what its circuit checks**: under its words (`KeccakRowValid`), the
nine constraints, the decoded bytecode entry and the reads its gates make give the flags and the
bindings, and its gates are bits. -/
theorem keccak_bound_of {κ : ℕ} {mem : MemoryImage κ} {pc fp F fill1 orun ob8 otok oout imm fill0 idx rbc : K}
    {om : Vector K 6} {L : Vector K 25} {O : Vector K 35} {P : Vector K 29} {W : Vector K 39}
    {cnt : Vector K 13}
    (hv : KeccakRowValid ⟨pc, fp, F, fill1, om, orun, ob8, otok, oout, imm, fill0, L, O, P, idx, W, cnt, rbc⟩)
    (c17 : L[17] + (W[5] + W[6]) * P[17] = 0)
    (c18 : L[18] + (W[5] + W[6]) * P[18] = 0)
    (c19 : L[19] + (W[5] + W[6]) * P[19] = 0)
    (c20 : L[20] + (W[5] + W[6]) * P[20] = 0)
    (c21 : L[21] + (W[5] + W[6]) * P[21] = 0)
    (c22 : L[22] + (W[5] + W[6]) * P[22] = 0)
    (c23 : L[23] + (W[5] + W[6]) * P[23] = 0)
    (c24 : L[24] + (W[5] + W[6]) * P[24] = 0)
    (cnl : W[10] * (W[31] + P[25]) = 0)
    (h0 : 1 + W[20] = 1 → mem.read (fp * om[0]) = some ⟨L[0] + W[0] * L[0] + W[0] * fill0 + W[5] * P[0] + W[21] * fill0 + W[22] * fill0 + W[23] * fill0 + W[24] * fill0 + W[25] * fill0 + W[26] * fill0 + W[27] * fill0 + W[28] * fill0,
      L[1] + W[0] * L[1] + W[0] * L[0] + W[5] * P[1] + W[6] * P[0]⟩)
    (h1 : mem.read (fp * om[1]) = some ⟨L[2] + W[0] * L[2] + W[0] * L[1] + W[5] * P[2] + W[6] * P[1] + W[20] * W[30],
      L[3] + W[0] * L[3] + W[0] * L[2] + W[5] * P[3] + W[6] * P[2]⟩)
    (h2 : mem.read (fp * om[2]) = some ⟨L[4] + W[0] * L[4] + W[0] * L[3] + W[5] * P[4] + W[6] * P[3] + W[7] * L[3] + W[7] * W[33],
      L[5] + W[0] * L[5] + W[0] * L[4] + W[5] * P[5] + W[6] * P[4] + imm + W[12] * L[4] + (g ^ 8) * (W[12] * W[34]) + W[13] * L[4] + (g ^ 7) * (W[13] * W[34]) + W[14] * L[4] + (g ^ 6) * (W[14] * W[34]) + W[15] * L[4] + (g ^ 5) * (W[15] * W[34]) + W[16] * L[4] + (g ^ 4) * (W[16] * W[34]) + W[17] * L[4] + (g ^ 3) * (W[17] * W[34]) + W[18] * L[4] + (g ^ 2) * (W[18] * W[34]) + W[19] * L[4] + (g ^ 1) * (W[19] * W[34])⟩)
    (h3 : 1 + W[8] + W[11] = 1 → mem.read (fp * om[3]) = some ⟨L[6] + W[0] * L[6] + W[0] * L[5] + W[5] * P[6] + W[6] * P[5] + W[9] * P[0] + W[10] * P[0],
      L[7] + W[0] * L[7] + W[0] * L[6] + W[5] * P[7] + W[6] * P[6] + W[9] * P[1] + W[10] * P[1]⟩)
    (h4 : 1 + W[10] = 1 → mem.read (fp * om[4]) = some ⟨L[8] + W[0] * L[8] + W[0] * L[7] + W[5] * P[8] + W[6] * P[7] + W[8] * W[31] + W[9] * P[25] + W[11] * W[31] + W[11] * P[26] + W[29] * W[38],
      L[9] + W[0] * L[9] + W[0] * L[8] + W[5] * P[9] + W[6] * P[8] + W[11] * P[27]⟩)
    (h5 : mem.read (fp * om[5]) = some ⟨L[10] + W[0] * L[10] + W[0] * L[9] + W[5] * P[10] + W[6] * P[9] + W[10] * W[32] + W[11] * P[28],
      L[11] + W[0] * L[11] + W[0] * L[10] + W[5] * P[11] + W[6] * P[10]⟩)
    (h6 : mem.read (fp * (g ^ 0 * orun)) = some ⟨L[12] + W[0] * L[12] + W[0] * L[11] + W[5] * P[12] + W[6] * P[11],
      L[13] + W[0] * L[13] + W[0] * L[12] + W[5] * P[13] + W[6] * P[12]⟩)
    (h7 : mem.read (fp * (g ^ 1 * orun)) = some ⟨L[14] + W[0] * L[14] + W[0] * L[13] + W[5] * P[14] + W[6] * P[13],
      L[15] + W[0] * L[15] + W[0] * L[14] + W[5] * P[15] + W[6] * P[14]⟩)
    (h8 : mem.read (fp * ob8) = some ⟨L[16] + W[0] * L[16] + W[0] * L[15] + W[5] * P[16] + W[6] * P[15],
      fill0 + W[0] * fill0 + W[0] * L[16] + W[6] * P[16]⟩)
    (htok : W[5] + W[6] + W[9] + W[10] + W[11] = 1 → mem.read (fp * otok) = some ⟨W[5] * idx + W[6] * idx + W[9] * idx + W[10] * idx + W[11] * idx, 0⟩)
    (hw0 : W[1] = 1 → mem.read (fp * oout) = some ⟨O[0] + W[21] * (O[0] + O[0]) + W[22] * (O[28] + W[35] + O[0]) + W[23] * (O[27] + W[36] + O[0]) + W[24] * (O[26] + W[37] + O[0]) + W[25] * (fill0 + O[0]) + W[26] * (fill0 + O[0]) + W[27] * (fill0 + O[0]) + W[28] * (fill0 + O[0]),
      O[1] + W[21] * (O[1] + O[1]) + W[22] * (O[31] + O[1]) + W[23] * (O[30] + O[1]) + W[24] * (O[29] + O[1]) + W[25] * (O[0] + O[1]) + W[26] * (O[28] + W[35] + O[1]) + W[27] * (O[27] + W[36] + O[1]) + W[28] * (O[26] + W[37] + O[1])⟩)
    (hw1 : W[2] = 1 → mem.read (fp * (g * oout)) = some ⟨O[2] + W[3] * O[2] + W[3] * O[25] + W[21] * (O[25] + fill1 + W[35] + O[2]) + W[22] * (O[34] + fill1 + W[36] + O[2]) + W[23] * (O[33] + fill1 + W[37] + O[2]) + W[24] * (O[32] + O[2]) + W[25] * (O[1] + O[2]) + W[26] * (O[31] + O[2]) + W[27] * (O[30] + O[2]) + W[28] * (O[29] + O[2]),
      O[3] + W[3] * O[3] + W[21] * (fill0 + O[3]) + W[22] * (fill0 + O[3]) + W[23] * (fill0 + O[3]) + W[24] * (fill0 + O[3]) + W[25] * (O[25] + fill1 + W[35] + O[3]) + W[26] * (O[34] + fill1 + W[36] + O[3]) + W[27] * (O[33] + fill1 + W[37] + O[3]) + W[28] * (O[32] + O[3])⟩)
    (hmore : W[4] = 1 → mem.read (fp * (g ^ 2 * oout)) = some ⟨g * (W[4] * idx), 0⟩)
    {ins : LeanIsaInstruction}
    (hdec : decode (#v[Opcode.keccak.busCode] ++ #v[om[0], om[1], om[2], om[3], om[4], om[5], orun,
      ob8, otok, oout, F, imm]) = some ins) :
    KeccakBound mem ⟨pc, fp, F, fill1, om, orun, ob8, otok, oout, imm, fill0, L, O, P, idx, W, cnt, rbc⟩ ∧
      (1 + W[20] = 0 ∨ 1 + W[20] = 1) ∧ (1 + W[8] + W[11] = 0 ∨ 1 + W[8] + W[11] = 1) ∧
      (1 + W[10] = 0 ∨ 1 + W[10] = 1) ∧
      (W[5] + W[6] + W[9] + W[10] + W[11] = 0 ∨ W[5] + W[6] + W[9] + W[10] + W[11] = 1) ∧
      (W[1] = 0 ∨ W[1] = 1) ∧ (W[2] = 0 ∨ W[2] = 1) ∧ (W[4] = 0 ∨ W[4] = 1) := by
  obtain ⟨-, hinw⟩ := hv
  rw [keccak_tuple] at hdec
  obtain ⟨f, rfl⟩ := keccak_flags_of_decode hdec
  have hW : ∀ k (hk : k < 30), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k) := fun k hk ↦
    (hinw ⟨k, by omega⟩).trans (inputWordK_flag _ f _ hk)
  have hc := keccakCells_eq f L P W fill0 imm hW
  have hwr := keccakWrites_eq f O W fill0 fill1 hW
  have hl := keccak_link f W hW
  have hg3 := keccak_gate3 f W hW
  have g0 : 1 + W[20] = bitK !f.dig := by
    rw [hW 20 (by decide)]; simp only [keccakFlagBit]
    cases f.dig <;> simp [bitK, CharTwo.add_self_eq_zero]
  have g4 : 1 + W[10] = bitK !f.nodeL := by
    rw [hW 10 (by decide)]; simp only [keccakFlagBit]
    cases f.nodeL <;> simp [bitK, CharTwo.add_self_eq_zero]
  have hcont : W[5] + W[6] = bitK f.cont := by
    rw [hW 5 (by decide), hW 6 (by decide)]
    simp only [keccakFlagBit]
    cases f.odd <;> cases f.cont <;> simp [bitK]
  have hb := fun k (hk : k < 30) ↦ (hW k hk).symm ▸ bitK_bit (keccakFlagBit f.toKeccakFlagBits k)
  refine ⟨⟨f, rfl, fun c hcs ↦ ?_, fun l hl' h17 ↦ ?_, fun hn ↦ ?_, fun hlk ↦ ?_, fun h1 ↦ ?_,
    fun h1 ↦ ?_, fun h1 ↦ ?_⟩, ?_⟩
  · refine Eq.trans ?_ (congrArg some (hc c))
    fin_cases c
    · exact h0 (by simp [KeccakFlagBits.skips] at hcs; rw [g0]; simp [hcs, bitK])
    · exact h1
    · exact h2
    · exact h3 (by simp [KeccakFlagBits.skips] at hcs; rw [hg3]; simp [hcs, bitK])
    · exact h4 (by simp [KeccakFlagBits.skips] at hcs; rw [g4]; simp [hcs, bitK])
    · exact h5
    · exact h6
    · exact h7
    · exact h8
  · show L[l] = if f.cont then (if h : l < 29 then P[l] else 0) else 0
    have hl29 : l < 29 := by omega
    simp only [hl29, ↓reduceDIte]
    interval_cases l
    · exact capacity_of hcont c17
    · exact capacity_of hcont c18
    · exact capacity_of hcont c19
    · exact capacity_of hcont c20
    · exact capacity_of hcont c21
    · exact capacity_of hcont c22
    · exact capacity_of hcont c23
    · exact capacity_of hcont c24
  · have h10 : W[10] = 1 := by rw [hW 10 (by decide)]; simp [keccakFlagBit, hn, bitK]
    rw [h10, one_mul] at cnl
    exact eq_of_add_eq_zero' cnl
  · refine (htok (by rw [hl, hlk]; simp [bitK])).trans ?_
    have e : W[5] * idx + W[6] * idx + W[9] * idx + W[10] * idx + W[11] * idx = idx := by
      rw [← add_mul, ← add_mul, ← add_mul, ← add_mul, hl, hlk]
      simp [bitK]
    rw [e]
  · have h1' : W[1] = 1 := by rw [hW 1 (by decide)]; simp [keccakFlagBit, h1, bitK]
    exact (hw0 h1').trans (congrArg (fun v : Vector K 4 ↦ some (E.ofLimbs v[0] v[1])) hwr)
  · have h1' : W[2] = 1 := by rw [hW 2 (by decide)]; simp [keccakFlagBit, h1, bitK]
    exact (hw1 h1').trans (congrArg (fun v : Vector K 4 ↦ some (E.ofLimbs v[2] v[3])) hwr)
  · have h1' : W[4] = 1 := by rw [hW 4 (by decide)]; simp [keccakFlagBit, h1, bitK]
    have e := hmore h1'
    rw [h1', one_mul] at e
    exact e
  · rw [g0, hg3, g4, hl]
    exact ⟨bitK_bit _, bitK_bit _, bitK_bit _, bitK_bit _, hb 1 (by decide), hb 2 (by decide),
      hb 4 (by decide)⟩

/-- **What a bound row's circuit checks**: the nine constraints, the decoded bytecode entry and
the reads its gates make, from its words and its bindings. -/
theorem keccak_holds_of {κ : ℕ} {mem : MemoryImage κ} {pc fp F fill1 orun ob8 otok oout imm fill0 idx rbc : K}
    {om : Vector K 6} {L : Vector K 25} {O : Vector K 35} {P : Vector K 29} {W : Vector K 39}
    {cnt : Vector K 13}
    (hv : KeccakRowValid ⟨pc, fp, F, fill1, om, orun, ob8, otok, oout, imm, fill0, L, O, P, idx, W, cnt, rbc⟩)
    (h : KeccakBound mem ⟨pc, fp, F, fill1, om, orun, ob8, otok, oout, imm, fill0, L, O, P, idx, W, cnt, rbc⟩) :
    (L[17] + (W[5] + W[6]) * P[17] = 0) ∧
      (L[18] + (W[5] + W[6]) * P[18] = 0) ∧
      (L[19] + (W[5] + W[6]) * P[19] = 0) ∧
      (L[20] + (W[5] + W[6]) * P[20] = 0) ∧
      (L[21] + (W[5] + W[6]) * P[21] = 0) ∧
      (L[22] + (W[5] + W[6]) * P[22] = 0) ∧
      (L[23] + (W[5] + W[6]) * P[23] = 0) ∧
      (L[24] + (W[5] + W[6]) * P[24] = 0) ∧
      (W[10] * (W[31] + P[25]) = 0) ∧
      (∃ ins, decode (#v[Opcode.keccak.busCode] ++ #v[om[0], om[1], om[2], om[3], om[4], om[5],
        orun, ob8, otok, oout, F, imm]) = some ins) ∧
      (1 + W[20] = 1 → mem.read (fp * om[0]) = some ⟨L[0] + W[0] * L[0] + W[0] * fill0 + W[5] * P[0] + W[21] * fill0 + W[22] * fill0 + W[23] * fill0 + W[24] * fill0 + W[25] * fill0 + W[26] * fill0 + W[27] * fill0 + W[28] * fill0,
      L[1] + W[0] * L[1] + W[0] * L[0] + W[5] * P[1] + W[6] * P[0]⟩) ∧
      (mem.read (fp * om[1]) = some ⟨L[2] + W[0] * L[2] + W[0] * L[1] + W[5] * P[2] + W[6] * P[1] + W[20] * W[30],
      L[3] + W[0] * L[3] + W[0] * L[2] + W[5] * P[3] + W[6] * P[2]⟩) ∧
      (mem.read (fp * om[2]) = some ⟨L[4] + W[0] * L[4] + W[0] * L[3] + W[5] * P[4] + W[6] * P[3] + W[7] * L[3] + W[7] * W[33],
      L[5] + W[0] * L[5] + W[0] * L[4] + W[5] * P[5] + W[6] * P[4] + imm + W[12] * L[4] + (g ^ 8) * (W[12] * W[34]) + W[13] * L[4] + (g ^ 7) * (W[13] * W[34]) + W[14] * L[4] + (g ^ 6) * (W[14] * W[34]) + W[15] * L[4] + (g ^ 5) * (W[15] * W[34]) + W[16] * L[4] + (g ^ 4) * (W[16] * W[34]) + W[17] * L[4] + (g ^ 3) * (W[17] * W[34]) + W[18] * L[4] + (g ^ 2) * (W[18] * W[34]) + W[19] * L[4] + (g ^ 1) * (W[19] * W[34])⟩) ∧
      (1 + W[8] + W[11] = 1 → mem.read (fp * om[3]) = some ⟨L[6] + W[0] * L[6] + W[0] * L[5] + W[5] * P[6] + W[6] * P[5] + W[9] * P[0] + W[10] * P[0],
      L[7] + W[0] * L[7] + W[0] * L[6] + W[5] * P[7] + W[6] * P[6] + W[9] * P[1] + W[10] * P[1]⟩) ∧
      (1 + W[10] = 1 → mem.read (fp * om[4]) = some ⟨L[8] + W[0] * L[8] + W[0] * L[7] + W[5] * P[8] + W[6] * P[7] + W[8] * W[31] + W[9] * P[25] + W[11] * W[31] + W[11] * P[26] + W[29] * W[38],
      L[9] + W[0] * L[9] + W[0] * L[8] + W[5] * P[9] + W[6] * P[8] + W[11] * P[27]⟩) ∧
      (mem.read (fp * om[5]) = some ⟨L[10] + W[0] * L[10] + W[0] * L[9] + W[5] * P[10] + W[6] * P[9] + W[10] * W[32] + W[11] * P[28],
      L[11] + W[0] * L[11] + W[0] * L[10] + W[5] * P[11] + W[6] * P[10]⟩) ∧
      (mem.read (fp * (g ^ 0 * orun)) = some ⟨L[12] + W[0] * L[12] + W[0] * L[11] + W[5] * P[12] + W[6] * P[11],
      L[13] + W[0] * L[13] + W[0] * L[12] + W[5] * P[13] + W[6] * P[12]⟩) ∧
      (mem.read (fp * (g ^ 1 * orun)) = some ⟨L[14] + W[0] * L[14] + W[0] * L[13] + W[5] * P[14] + W[6] * P[13],
      L[15] + W[0] * L[15] + W[0] * L[14] + W[5] * P[15] + W[6] * P[14]⟩) ∧
      (mem.read (fp * ob8) = some ⟨L[16] + W[0] * L[16] + W[0] * L[15] + W[5] * P[16] + W[6] * P[15],
      fill0 + W[0] * fill0 + W[0] * L[16] + W[6] * P[16]⟩) ∧
      (W[5] + W[6] + W[9] + W[10] + W[11] = 1 → mem.read (fp * otok) = some ⟨W[5] * idx + W[6] * idx + W[9] * idx + W[10] * idx + W[11] * idx, 0⟩) ∧
      (W[1] = 1 → mem.read (fp * oout) = some ⟨O[0] + W[21] * (O[0] + O[0]) + W[22] * (O[28] + W[35] + O[0]) + W[23] * (O[27] + W[36] + O[0]) + W[24] * (O[26] + W[37] + O[0]) + W[25] * (fill0 + O[0]) + W[26] * (fill0 + O[0]) + W[27] * (fill0 + O[0]) + W[28] * (fill0 + O[0]),
      O[1] + W[21] * (O[1] + O[1]) + W[22] * (O[31] + O[1]) + W[23] * (O[30] + O[1]) + W[24] * (O[29] + O[1]) + W[25] * (O[0] + O[1]) + W[26] * (O[28] + W[35] + O[1]) + W[27] * (O[27] + W[36] + O[1]) + W[28] * (O[26] + W[37] + O[1])⟩) ∧
      (W[2] = 1 → mem.read (fp * (g * oout)) = some ⟨O[2] + W[3] * O[2] + W[3] * O[25] + W[21] * (O[25] + fill1 + W[35] + O[2]) + W[22] * (O[34] + fill1 + W[36] + O[2]) + W[23] * (O[33] + fill1 + W[37] + O[2]) + W[24] * (O[32] + O[2]) + W[25] * (O[1] + O[2]) + W[26] * (O[31] + O[2]) + W[27] * (O[30] + O[2]) + W[28] * (O[29] + O[2]),
      O[3] + W[3] * O[3] + W[21] * (fill0 + O[3]) + W[22] * (fill0 + O[3]) + W[23] * (fill0 + O[3]) + W[24] * (fill0 + O[3]) + W[25] * (O[25] + fill1 + W[35] + O[3]) + W[26] * (O[34] + fill1 + W[36] + O[3]) + W[27] * (O[33] + fill1 + W[37] + O[3]) + W[28] * (O[32] + O[3])⟩) ∧
      (W[4] = 1 → mem.read (fp * (g ^ 2 * oout)) = some ⟨g * (W[4] * idx), 0⟩) := by
  obtain ⟨-, hinw⟩ := hv
  obtain ⟨f, rfl, hb⟩ := h
  have hW : ∀ k (hk : k < 30), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k) := fun k hk ↦
    (hinw ⟨k, by omega⟩).trans (inputWordK_flag _ f _ hk)
  have hc := keccakCells_eq f L P W fill0 imm hW
  have hwr := keccakWrites_eq f O W fill0 fill1 hW
  have hl := keccak_link f W hW
  have hg3 := keccak_gate3 f W hW
  have g0 : 1 + W[20] = bitK !f.dig := by
    rw [hW 20 (by decide)]; simp only [keccakFlagBit]
    cases f.dig <;> simp [bitK, CharTwo.add_self_eq_zero]
  have g4 : 1 + W[10] = bitK !f.nodeL := by
    rw [hW 10 (by decide)]; simp only [keccakFlagBit]
    cases f.nodeL <;> simp [bitK, CharTwo.add_self_eq_zero]
  have hcont : W[5] + W[6] = bitK f.cont := by
    rw [hW 5 (by decide), hW 6 (by decide)]
    simp only [keccakFlagBit]
    cases f.odd <;> cases f.cont <;> simp [bitK]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · exact capacity_holds (hb.capacity 17 (by decide) (by decide)) hcont
  · exact capacity_holds (hb.capacity 18 (by decide) (by decide)) hcont
  · exact capacity_holds (hb.capacity 19 (by decide) (by decide)) hcont
  · exact capacity_holds (hb.capacity 20 (by decide) (by decide)) hcont
  · exact capacity_holds (hb.capacity 21 (by decide) (by decide)) hcont
  · exact capacity_holds (hb.capacity 22 (by decide) (by decide)) hcont
  · exact capacity_holds (hb.capacity 23 (by decide) (by decide)) hcont
  · exact capacity_holds (hb.capacity 24 (by decide) (by decide)) hcont
  · have h10 := hW 10 (by decide)
    simp only [keccakFlagBit] at h10
    by_cases hn : f.nodeL = true
    · have e : W[31] = P[25] := by
        simpa [KeccakRow.inwCol, KeccakRow.prevCol, iwLo16In7, keccakFlagCount] using hb.nodeL hn
      rw [e, CharTwo.add_self_eq_zero, mul_zero]
    · rw [h10]
      simp [bitK, hn]
  · exact ⟨_, by rw [keccak_entry]; exact decode_entry _⟩
  · intro hg
    rw [g0] at hg
    have hd := eq_true_of_bitK hg
    simp only [Bool.not_eq_true'] at hd
    exact (hb.cells 0 (by simp [KeccakFlagBits.skips, hd])).trans (congrArg some (hc 0).symm)
  · exact (hb.cells 1 (by simp [KeccakFlagBits.skips])).trans (congrArg some (hc 1).symm)
  · exact (hb.cells 2 (by simp [KeccakFlagBits.skips])).trans (congrArg some (hc 2).symm)
  · intro hg
    rw [hg3] at hg
    have hd := eq_true_of_bitK hg
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hd
    exact (hb.cells 3 (by simp [KeccakFlagBits.skips, hd])).trans (congrArg some (hc 3).symm)
  · intro hg
    rw [g4] at hg
    have hd := eq_true_of_bitK hg
    simp only [Bool.not_eq_true'] at hd
    exact (hb.cells 4 (by simp [KeccakFlagBits.skips, hd])).trans (congrArg some (hc 4).symm)
  · exact (hb.cells 5 (by simp [KeccakFlagBits.skips])).trans (congrArg some (hc 5).symm)
  · exact (hb.cells 6 (by simp [KeccakFlagBits.skips])).trans (congrArg some (hc 6).symm)
  · exact (hb.cells 7 (by simp [KeccakFlagBits.skips])).trans (congrArg some (hc 7).symm)
  · exact (hb.cells 8 (by simp [KeccakFlagBits.skips])).trans (congrArg some (hc 8).symm)
  · intro hg
    rw [hl] at hg
    refine (hb.token (eq_true_of_bitK hg)).trans ?_
    have e : W[5] * idx + W[6] * idx + W[9] * idx + W[10] * idx + W[11] * idx = idx := by
      rw [← add_mul, ← add_mul, ← add_mul, ← add_mul, hl, hg, one_mul]
    rw [e]
  · intro h1
    rw [hW 1 (by decide)] at h1
    exact (hb.first (eq_true_of_bitK h1)).trans
      (congrArg (fun v : Vector K 4 ↦ some (E.ofLimbs v[0] v[1])) hwr.symm)
  · intro h1
    rw [hW 2 (by decide)] at h1
    exact (hb.second (eq_true_of_bitK h1)).trans
      (congrArg (fun v : Vector K 4 ↦ some (E.ofLimbs v[2] v[3])) hwr.symm)
  · intro h1
    have e := hb.more (by rw [hW 4 (by decide)] at h1; exact eq_true_of_bitK h1)
    rw [h1, one_mul]
    exact e

/-! ## The table -/

set_option maxHeartbeats 400000 in
/-- **The `KECCAK` table** (`flushesKeccak`, `keccakConstraints`): the nine constraints, the state
step, the bytecode read, the nine message cells (three of them gated off), the token read and the
three writes. Returns the pushed successor `(g·pc, fp)`. -/
def keccakTable : GeneralFormalCircuit K KeccakRow Registers where
  name := "KECCAK"
  main r := do
    assertZero (r.lin[17] + (r.inw[5] + r.inw[6]) * r.prev[17])
    assertZero (r.lin[18] + (r.inw[5] + r.inw[6]) * r.prev[18])
    assertZero (r.lin[19] + (r.inw[5] + r.inw[6]) * r.prev[19])
    assertZero (r.lin[20] + (r.inw[5] + r.inw[6]) * r.prev[20])
    assertZero (r.lin[21] + (r.inw[5] + r.inw[6]) * r.prev[21])
    assertZero (r.lin[22] + (r.inw[5] + r.inw[6]) * r.prev[22])
    assertZero (r.lin[23] + (r.inw[5] + r.inw[6]) * r.prev[23])
    assertZero (r.lin[24] + (r.inw[5] + r.inw[6]) * r.prev[24])
    assertZero (r.inw[10] * (r.inw[31] + r.prev[25]))
    let next : Var Registers K := ⟨Expression.const g * r.pc, r.fp⟩
    StatePull.pull ⟨r.pc, r.fp⟩
    StatePush.push next
    bytecodeRead r.pc r.rbc (Expression.const Opcode.keccak.busCode)
      #v[r.om[0], r.om[1], r.om[2], r.om[3], r.om[4], r.om[5], r.orun, r.ob8, r.otok, r.oout,
        r.fword, r.imm]
    memReadIf (Expression.const (1 : K) + r.inw[20]) (r.fp * r.om[0]) r.cnt[0]
      #v[r.lin[0] + r.inw[0] * r.lin[0] + r.inw[0] * r.fill0 + r.inw[5] * r.prev[0] + r.inw[21] * r.fill0 + r.inw[22] * r.fill0 + r.inw[23] * r.fill0 + r.inw[24] * r.fill0 + r.inw[25] * r.fill0 + r.inw[26] * r.fill0 + r.inw[27] * r.fill0 + r.inw[28] * r.fill0,
        r.lin[1] + r.inw[0] * r.lin[1] + r.inw[0] * r.lin[0] + r.inw[5] * r.prev[1] + r.inw[6] * r.prev[0]]
    memRead (r.fp * r.om[1]) r.cnt[1]
      #v[r.lin[2] + r.inw[0] * r.lin[2] + r.inw[0] * r.lin[1] + r.inw[5] * r.prev[2] + r.inw[6] * r.prev[1] + r.inw[20] * r.inw[30],
        r.lin[3] + r.inw[0] * r.lin[3] + r.inw[0] * r.lin[2] + r.inw[5] * r.prev[3] + r.inw[6] * r.prev[2]]
    memRead (r.fp * r.om[2]) r.cnt[2]
      #v[r.lin[4] + r.inw[0] * r.lin[4] + r.inw[0] * r.lin[3] + r.inw[5] * r.prev[4] + r.inw[6] * r.prev[3] + r.inw[7] * r.lin[3] + r.inw[7] * r.inw[33],
        r.lin[5] + r.inw[0] * r.lin[5] + r.inw[0] * r.lin[4] + r.inw[5] * r.prev[5] + r.inw[6] * r.prev[4] + r.imm + r.inw[12] * r.lin[4] + Expression.const (g ^ 8) * (r.inw[12] * r.inw[34]) + r.inw[13] * r.lin[4] + Expression.const (g ^ 7) * (r.inw[13] * r.inw[34]) + r.inw[14] * r.lin[4] + Expression.const (g ^ 6) * (r.inw[14] * r.inw[34]) + r.inw[15] * r.lin[4] + Expression.const (g ^ 5) * (r.inw[15] * r.inw[34]) + r.inw[16] * r.lin[4] + Expression.const (g ^ 4) * (r.inw[16] * r.inw[34]) + r.inw[17] * r.lin[4] + Expression.const (g ^ 3) * (r.inw[17] * r.inw[34]) + r.inw[18] * r.lin[4] + Expression.const (g ^ 2) * (r.inw[18] * r.inw[34]) + r.inw[19] * r.lin[4] + Expression.const (g ^ 1) * (r.inw[19] * r.inw[34])]
    memReadIf (Expression.const (1 : K) + r.inw[8] + r.inw[11]) (r.fp * r.om[3]) r.cnt[3]
      #v[r.lin[6] + r.inw[0] * r.lin[6] + r.inw[0] * r.lin[5] + r.inw[5] * r.prev[6] + r.inw[6] * r.prev[5] + r.inw[9] * r.prev[0] + r.inw[10] * r.prev[0],
        r.lin[7] + r.inw[0] * r.lin[7] + r.inw[0] * r.lin[6] + r.inw[5] * r.prev[7] + r.inw[6] * r.prev[6] + r.inw[9] * r.prev[1] + r.inw[10] * r.prev[1]]
    memReadIf (Expression.const (1 : K) + r.inw[10]) (r.fp * r.om[4]) r.cnt[4]
      #v[r.lin[8] + r.inw[0] * r.lin[8] + r.inw[0] * r.lin[7] + r.inw[5] * r.prev[8] + r.inw[6] * r.prev[7] + r.inw[8] * r.inw[31] + r.inw[9] * r.prev[25] + r.inw[11] * r.inw[31] + r.inw[11] * r.prev[26] + r.inw[29] * r.inw[38],
        r.lin[9] + r.inw[0] * r.lin[9] + r.inw[0] * r.lin[8] + r.inw[5] * r.prev[9] + r.inw[6] * r.prev[8] + r.inw[11] * r.prev[27]]
    memRead (r.fp * r.om[5]) r.cnt[5]
      #v[r.lin[10] + r.inw[0] * r.lin[10] + r.inw[0] * r.lin[9] + r.inw[5] * r.prev[10] + r.inw[6] * r.prev[9] + r.inw[10] * r.inw[32] + r.inw[11] * r.prev[28],
        r.lin[11] + r.inw[0] * r.lin[11] + r.inw[0] * r.lin[10] + r.inw[5] * r.prev[11] + r.inw[6] * r.prev[10]]
    memRead (r.fp * (Expression.const (g ^ 0) * r.orun)) r.cnt[6]
      #v[r.lin[12] + r.inw[0] * r.lin[12] + r.inw[0] * r.lin[11] + r.inw[5] * r.prev[12] + r.inw[6] * r.prev[11],
        r.lin[13] + r.inw[0] * r.lin[13] + r.inw[0] * r.lin[12] + r.inw[5] * r.prev[13] + r.inw[6] * r.prev[12]]
    memRead (r.fp * (Expression.const (g ^ 1) * r.orun)) r.cnt[7]
      #v[r.lin[14] + r.inw[0] * r.lin[14] + r.inw[0] * r.lin[13] + r.inw[5] * r.prev[14] + r.inw[6] * r.prev[13],
        r.lin[15] + r.inw[0] * r.lin[15] + r.inw[0] * r.lin[14] + r.inw[5] * r.prev[15] + r.inw[6] * r.prev[14]]
    memRead (r.fp * r.ob8) r.cnt[8]
      #v[r.lin[16] + r.inw[0] * r.lin[16] + r.inw[0] * r.lin[15] + r.inw[5] * r.prev[16] + r.inw[6] * r.prev[15],
        r.fill0 + r.inw[0] * r.fill0 + r.inw[0] * r.lin[16] + r.inw[6] * r.prev[16]]
    memReadIf (r.inw[5] + r.inw[6] + r.inw[9] + r.inw[10] + r.inw[11]) (r.fp * r.otok) r.cnt[9]
      #v[r.inw[5] * r.idx + r.inw[6] * r.idx + r.inw[9] * r.idx + r.inw[10] * r.idx + r.inw[11] * r.idx, 0]
    memReadIf r.inw[1] (r.fp * r.oout) r.cnt[10]
      #v[r.out[0] + r.inw[21] * (r.out[0] + r.out[0]) + r.inw[22] * (r.out[28] + r.inw[35] + r.out[0]) + r.inw[23] * (r.out[27] + r.inw[36] + r.out[0]) + r.inw[24] * (r.out[26] + r.inw[37] + r.out[0]) + r.inw[25] * (r.fill0 + r.out[0]) + r.inw[26] * (r.fill0 + r.out[0]) + r.inw[27] * (r.fill0 + r.out[0]) + r.inw[28] * (r.fill0 + r.out[0]),
        r.out[1] + r.inw[21] * (r.out[1] + r.out[1]) + r.inw[22] * (r.out[31] + r.out[1]) + r.inw[23] * (r.out[30] + r.out[1]) + r.inw[24] * (r.out[29] + r.out[1]) + r.inw[25] * (r.out[0] + r.out[1]) + r.inw[26] * (r.out[28] + r.inw[35] + r.out[1]) + r.inw[27] * (r.out[27] + r.inw[36] + r.out[1]) + r.inw[28] * (r.out[26] + r.inw[37] + r.out[1])]
    memReadIf r.inw[2] (r.fp * (Expression.const g * r.oout)) r.cnt[11]
      #v[r.out[2] + r.inw[3] * r.out[2] + r.inw[3] * r.out[25] + r.inw[21] * (r.out[25] + r.fill1 + r.inw[35] + r.out[2]) + r.inw[22] * (r.out[34] + r.fill1 + r.inw[36] + r.out[2]) + r.inw[23] * (r.out[33] + r.fill1 + r.inw[37] + r.out[2]) + r.inw[24] * (r.out[32] + r.out[2]) + r.inw[25] * (r.out[1] + r.out[2]) + r.inw[26] * (r.out[31] + r.out[2]) + r.inw[27] * (r.out[30] + r.out[2]) + r.inw[28] * (r.out[29] + r.out[2]),
        r.out[3] + r.inw[3] * r.out[3] + r.inw[21] * (r.fill0 + r.out[3]) + r.inw[22] * (r.fill0 + r.out[3]) + r.inw[23] * (r.fill0 + r.out[3]) + r.inw[24] * (r.fill0 + r.out[3]) + r.inw[25] * (r.out[25] + r.fill1 + r.inw[35] + r.out[3]) + r.inw[26] * (r.out[34] + r.fill1 + r.inw[36] + r.out[3]) + r.inw[27] * (r.out[33] + r.fill1 + r.inw[37] + r.out[3]) + r.inw[28] * (r.out[32] + r.out[3])]
    memReadIf r.inw[4] (r.fp * (Expression.const (g ^ 2) * r.oout)) r.cnt[12]
      #v[Expression.const g * (r.inw[4] * r.idx), 0]
    pure next
  channelsWithRequirements := [StatePush.toRaw, MemPush.toRaw, BytecodePush.toRaw, MemPull.toRaw]
  requirementsChannelsLawful input offset := by req_lawful offset
  Assumptions r _ := KeccakRowValid r
  Spec := KeccakSpec
  ProverAssumptions r data _ := KeccakRowValid r ∧ KeccakBound (imageOf data).2 r
  soundness := by
    circuit_proof_start [StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
      memRead, memReadIf, bytecodeRead]
    obtain ⟨_, _, _, _, hom, _, _, _, _, _, _, hlin, hout, hprev, _, hinw, _, _⟩ := h_input
    simp only [← Vector.getElem_map (Expression.eval env), hom, hlin, hout, hprev, hinw]
      at h_holds
    obtain ⟨c17, c18, c19, c20, c21, c22, c23, c24, cnl, ⟨ins, hdec⟩, h0, h1, h2, h3, h4, h5, h6,
      h7, h8, htok, hw0, hw1, hmore⟩ := h_holds
    have hb := keccak_bound_of (pc := input_pc) (cnt := input_cnt) (rbc := input_rbc)
      h_assumptions c17 c18 c19 c20 c21 c22 c23 c24 cnl h0 h1 h2 h3 h4 h5 h6 h7 h8 htok hw0 hw1
      hmore hdec
    refine ⟨⟨hb.1, rfl⟩, ?_⟩
    simp only [← Vector.getElem_map (Expression.eval env), hinw]
    exact hb.2
  completeness := by
    circuit_proof_start [StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
      memRead, memReadIf, bytecodeRead]
    obtain ⟨_, _, _, _, hom, _, _, _, _, _, _, hlin, hout, hprev, _, hinw, _, _⟩ := h_input
    simp only [← Vector.getElem_map (Expression.eval env.toEnvironment), hom, hlin, hout, hprev,
      hinw]
    exact keccak_holds_of h_assumptions.1 h_assumptions.2

end LeanVM.Arithmetization
