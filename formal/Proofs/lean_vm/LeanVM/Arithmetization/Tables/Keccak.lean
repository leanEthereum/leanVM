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
public import LeanVM.Guest.LitRef
import LeanVM.GetElemDecide
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The `KECCAK` table

The columns are `keccakColumns` (`Spec/Verifier/Layout.lean`), the flushes `flushesKeccak`;
the table has no constraints.

**The row** `KeccakRow` is the column list: the output words (`out`), the run words (`inw`:
the flags, bits of `F`, then the runs of the input's bytes), the 25 input lanes (`lin`); `pc,
fp`, the flag word `F` (`fword`); the offsets `o_0, …, o_8` (`om`), `o_9` and `o_out`; a memory count
per word (`cnt`: the thirteen words read, then the thirteen words
written) and the bytecode count `rbc`. The input lanes and the head's first fourteen columns are
input words too, each a whole slot of `q_keccak`: they equal themselves.

**The flushes** are `flushesKeccak`'s: the state step, the bytecode read, and twenty-six gated reads
(`keccakRead`), the words read at gate `1` and then the words written, word `k` gated by the flags
of the output layouts that write it (`keccakGate`), at `1` for word `0`. A limb is a sum over the input
layouts, or over the output layouts, of a flag times the limb under it (`keccakLimb`), which is a sum
of columns (`limbColumns`). Each of these is one definition for a row of expressions and
a row of values (`embed` the constants), which evaluation carries over (`eval_keccakLimb`).

**The relation.** `KeccakBound mem r` binds the row to an image under the flags its flag word is
(`KeccakBindings`), given the row's input and output words (`KeccakRowValid`, the component's
assumption). A flag word sets one input layout's flag and one output layout's, so that each limb is its
layout's (`keccakSum_select`, `keccakLimb_eq`) and the gates are `1` on the words
written (`keccakGate_eq`). The permutation is a fact about the table, the statement's
`KeccakTableValid`.
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

/-! ## The row -/

/-- The `KECCAK` columns, in the order of `keccakColumns`. -/
structure KeccakRow (α : Type) where
  /-- The output words (`outputWords`). -/
  out : Vector α (lit% keccakOutputWords)
  /-- The run words (`runWords`). -/
  inw : Vector α (lit% keccakRunWords)
  /-- The input state's lanes. -/
  lin : Vector α 25
  /-- The program counter. -/
  pc : α
  /-- The frame pointer. -/
  fp : α
  /-- The flag word `F`. -/
  fword : α
  /-- The operands `o_0, …, o_8`, of words `0` to `8`. -/
  om : Vector α 9
  /-- The operand `o_9`, of words `9` to `12`. -/
  o9 : α
  /-- The operand `o_out`: the words written. -/
  oout : α
  /-- The read counts: the thirteen words read, then the thirteen writes. -/
  cnt : Vector α 26
  /-- The read count of the bytecode entry at `pc`. -/
  rbc : α
  deriving ProvableStruct

/-- The input state of a row. -/
def KeccakRow.lanes (r : KeccakRow K) : KeccakState := Vector.ofFn fun l ↦ r.lin[l].lane

/-- **A row's words are its lanes'**: its output words are those of Keccak-f[1600] of its input
lanes, its run words those of its lanes and flag word (the Keccak reduction). -/
def KeccakRowValid (r : KeccakRow K) : Prop :=
  (∀ w : Fin (lit% keccakOutputWords), r.out[w] = outputWordK (keccakF1600 r.lanes) w) ∧
    ∀ v : Fin (lit% keccakRunWords), r.inw[v] = runWordK r.lanes r.fword v

/-! ## The flushes, over expressions and over values -/

section Flush

variable {α : Type}

/-- Column `i` of a row, one that a limb or a gate reads: an output word, a run word or an input lane,
no column past them being read. -/
def KeccakRow.col (r : KeccakRow α) (i : ℕ) : α :=
  if h : i < lit% keccakOutputWords then r.out[i]
  else if h : i - lit% keccakOutputWords < lit% keccakRunWords then r.inw[i - lit% keccakOutputWords]
  else r.lin[(i - lit% keccakIn) % 25]

variable [Add α] [Mul α] (embed : K → α) (r : KeccakRow α)

/-- `Σ flag · limb` over pairs of a flag's column and the columns of the limb under it. -/
def keccakSum (limbs : List (ℕ × List (ℕ × ℕ))) : α :=
  (limbs.flatMap fun x ↦ x.2.map fun y ↦ r.col x.1 * (embed (g ^ y.2) * r.col y.1)).foldr (· + ·)
    (embed 0)

/-- Limb `i` of word `9 + k`, its two lanes, the lanes' columns starting at `lanesAt`. -/
def keccakLastLimb (lanesAt k i : ℕ) : α :=
  if i = 0 then r.col (lanesAt + 17 + 2 * k) else if i = 1 then r.col (lanesAt + 18 + 2 * k)
  else embed 0

/-- Limb `i` of word `j < 26` of a row's: the thirteen words read, then the thirteen written. -/
def keccakLimb (j i : ℕ) : α :=
  if j < 9 then
    keccakSum embed r (KeccakInputLayout.all.map fun l ↦
      (keccakInw + l.val,
        limbColumns (keccakInw + keccakFlagCount) inputRuns (l.range j) i))
  else if j < 13 then keccakLastLimb embed r keccakIn (j - 9) i
  else if j < 22 then
    keccakSum embed r ((KeccakOutputLayout.all.filter (j - 13 < ·.ranges.length)).map fun m ↦
      (keccakInw + (8 + m.val),
        limbColumns keccakOut outputRuns (m.ranges.getD (j - 13) (0, 0)) i))
  else keccakLastLimb embed r keccakOut (j - 22) i

/-- The gate of word `j < 26`: `1` for the words read and word `0` written, the sum of the flags of
the output layouts that write it for another word written. -/
def keccakGate (j : ℕ) : α :=
  if j < 14 then embed 1
  else ((KeccakOutputLayout.all.filter (j - 13 < ·.ranges.length)).map fun m ↦
    r.col (keccakInw + (8 + m.val))).foldr (· + ·) (embed 0)

/-- The address of word `j < 26`: `fp · o_j` for `j < 9`, then `fp · g^k · o_9`, then
`fp · g^k · o_out`. -/
def keccakAddr (j : ℕ) : α :=
  if h : j < 9 then r.fp * r.om[j]
  else if j < 13 then r.fp * (embed (g ^ (j - 9)) * r.o9)
  else r.fp * (embed (g ^ (j - 13)) * r.oout)

end Flush

section Eval

variable (env : Environment K) (x : Var KeccakRow K)

private theorem eval_pc : Expression.eval env x.pc = KeccakRow.pc (α := K) (eval env x) := by
  cases x; simp [circuit_norm]

private theorem eval_fp : Expression.eval env x.fp = KeccakRow.fp (α := K) (eval env x) := by
  cases x; simp [circuit_norm]

private theorem eval_fword : Expression.eval env x.fword = KeccakRow.fword (α := K) (eval env x) := by
  cases x; simp [circuit_norm]

private theorem eval_o9 : Expression.eval env x.o9 = KeccakRow.o9 (α := K) (eval env x) := by
  cases x; simp [circuit_norm]

private theorem eval_oout : Expression.eval env x.oout = KeccakRow.oout (α := K) (eval env x) := by
  cases x; simp [circuit_norm]

theorem eval_keccakCol (i : ℕ) :
    Expression.eval env (x.col i) = KeccakRow.col (α := K) (eval env x) i := by
  obtain ⟨out, inw, lin, pc, fp, fword, om, o9, oout, cnt, rbc⟩ := x
  unfold KeccakRow.col
  split_ifs <;> simp [circuit_norm]

private theorem eval_foldr_add (l : List (Expression K)) :
    Expression.eval env (l.foldr (· + ·) (.const 0)) =
      (l.map (Expression.eval env)).foldr (· + ·) 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [circuit_norm, ih]

theorem eval_keccakSum (limbs : List (ℕ × List (ℕ × ℕ))) :
    Expression.eval env (keccakSum .const x limbs) = keccakSum id (eval env x) limbs := by
  rw [keccakSum, eval_foldr_add, List.map_flatMap, keccakSum]
  simp only [List.map_map]
  refine congrArg (List.foldr _ _) ?_
  refine List.flatMap_congr fun y _ ↦ List.map_congr_left fun z _ ↦ ?_
  simp [circuit_norm, eval_keccakCol]

theorem eval_keccakLimb (j i : ℕ) :
    Expression.eval env (keccakLimb .const x j i) = keccakLimb id (eval env x) j i := by
  unfold keccakLimb keccakLastLimb
  split_ifs <;> first | exact eval_keccakSum env x _ | exact eval_keccakCol env x _ | rfl

theorem eval_keccakGate (j : ℕ) :
    Expression.eval env (keccakGate .const x j) = keccakGate id (eval env x) j := by
  unfold keccakGate
  split_ifs
  · rfl
  · rw [eval_foldr_add, List.map_map]
    exact congrArg (List.foldr _ _) (List.map_congr_left fun m _ ↦ eval_keccakCol env x _)

theorem eval_keccakAddr (j : ℕ) :
    Expression.eval env (keccakAddr .const x j) = keccakAddr id (eval env x) j := by
  obtain ⟨out, inw, lin, pc, fp, fword, om, o9, oout, cnt, rbc⟩ := x
  unfold keccakAddr
  split_ifs <;> simp [circuit_norm]

end Eval

/-! ## The flags -/

/-- A bit as a word. -/
def bitK (b : Bool) : K := if b then 1 else 0

theorem bitK_bit (b : Bool) : bitK b = 0 ∨ bitK b = 1 := by
  cases b <;> simp [bitK]

theorem bitK_eq_one {b : Bool} : bitK b = 1 ↔ b = true := by
  cases b <;> simp [bitK]

/-- A flag word's flags as words: run word `k`, a flag, of a row whose flag word is the flags `f`'s is
its bit `k`. -/
theorem runWordK_flag (L : KeccakState) (f : KeccakFlags) {k : ℕ} (hk : k < lit% keccakFlagCount) :
    runWordK L (keccakFlagWord f) k = bitK (keccakFlagBit f k) := by
  have hn : keccakRunWords = lit% keccakRunWords := by decide
  have hc : keccakFlagCount = lit% keccakFlagCount := by decide
  rw [runWordK_eq L _ (by omega), ← wordBit_keccakFlagWord f, inputWordWindows,
    ite_eq_left (by omega)]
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
  /-- Each word read is the row's (`stateWord`). -/
  cells : ∀ c : Fin 13, mem.read (r.fp * keccakInputCellOffset r.om r.o9 c) =
    some (stateWord f.input r.lanes c)
  /-- Each word the output layout writes is the output's (`keccakWritten`). -/
  writes : ∀ k < f.output.ranges.length, mem.read (r.fp * (g ^ k * r.oout)) =
    some ((keccakWritten f.output (keccakF1600 r.lanes)).getD k 0)

/-- The row's flag word is some flags' and the row is bound to the image under them. -/
def KeccakBound {κ : ℕ} (mem : MemoryImage κ) (r : KeccakRow K) : Prop :=
  ∃ f : KeccakFlags, r.fword = keccakFlagWord f ∧ KeccakBindings mem r f

/-- The table's `Spec`: the row is bound over the image the prover data names, and it pushes the
successor `(g·pc, fp)`. -/
def KeccakSpec (r : KeccakRow K) (next : Registers K) (data : ProverData K) : Prop :=
  KeccakBound (imageOf data).2 r ∧ next = Registers.next ⟨r.pc, r.fp⟩

/-! ## A row's words under its flags -/

theorem keccakOutput_length_le (m : KeccakOutputLayout) : m.ranges.length ≤ 13 := by
  revert m; decide

theorem keccakOutput_length_pos (m : KeccakOutputLayout) : 0 < m.ranges.length := by
  revert m; decide

private theorem keccakInputs_nodup : KeccakInputLayout.all.Nodup := List.nodup_finRange _

private theorem keccakOutputs_nodup : KeccakOutputLayout.all.Nodup := List.nodup_finRange _

/-- A sum of terms each zero but `a`'s is that term. -/
private theorem foldr_flatMap_select {ι : Type} [DecidableEq ι] {xs : List ι} (hn : xs.Nodup)
    {a : ι} (ha : a ∈ xs) (F : ι → List K) (hF : ∀ x ∈ xs, x ≠ a → (F x).sum = 0) :
    (xs.flatMap F).foldr (· + ·) 0 = (F a).sum := by
  rw [show (xs.flatMap F).foldr (· + ·) 0 = (xs.flatMap F).sum from rfl]
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.flatMap_cons, List.sum_append]
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
    by_cases hxa : x = a
    · subst hxa
      have h0 : (xs.flatMap F).sum = 0 := by
        rw [List.flatMap_def, List.sum_flatten]
        refine List.sum_eq_zero fun y hy ↦ ?_
        obtain ⟨_, hl, rfl⟩ := List.mem_map.mp hy
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hl
        exact hF z (List.mem_cons_of_mem _ hz) fun h ↦ hx (h ▸ hz)
      rw [h0, add_zero]
    · rw [hF x List.mem_cons_self hxa, zero_add]
      exact ih hn ((List.mem_cons.mp ha).resolve_left (Ne.symm hxa)) fun y hy ↦
        hF y (List.mem_cons_of_mem _ hy)

/-- **The flag set selects its limb**: when of the columns `flag x` only `flag a` is `1`, the others
`0`, `Σ flag · limb` is `a`'s limb. -/
private theorem keccakSum_select {ι : Type} [DecidableEq ι] (r : KeccakRow K) {xs : List ι}
    (hn : xs.Nodup) {a : ι} (ha : a ∈ xs) (flag : ι → ℕ) (cols : ι → List (ℕ × ℕ))
    (hflag : ∀ x ∈ xs, r.col (flag x) = bitK (decide (x = a))) :
    keccakSum id r (xs.map fun x ↦ (flag x, cols x)) =
      ((cols a).map fun y ↦ g ^ y.2 * r.col y.1).sum := by
  rw [keccakSum, List.flatMap_map]
  refine (foldr_flatMap_select hn ha _ fun x hx hxa ↦ ?_).trans ?_
  · refine List.sum_eq_zero fun z hz ↦ ?_
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hz
    simp [hflag x hx, hxa, bitK]
  · refine congrArg List.sum (List.map_congr_left fun y _ ↦ ?_)
    simp [hflag a ha, bitK]

section Words

variable {r : KeccakRow K} (hv : KeccakRowValid r)

include hv

private theorem col_out {w : ℕ} (hw : w < lit% keccakOutputWords) : r.col w = outputWordK (keccakF1600 r.lanes) w := by
  rw [KeccakRow.col, dite_eq_left hw]
  exact hv.1 ⟨w, hw⟩

private theorem col_inw {v : ℕ} (h : v < lit% keccakRunWords) :
    r.col (lit% keccakOutputWords + v) = runWordK r.lanes r.fword v := by
  rw [KeccakRow.col, dite_eq_right (by omega), dite_eq_left (by omega)]
  simp only [Nat.add_sub_cancel_left]
  exact hv.2 ⟨v, h⟩

omit hv in
private theorem col_lin {l : ℕ} (hl : l < 25) : r.col (lit% keccakIn + l) = laneK r.lanes l := by
  rw [KeccakRow.col, dite_eq_right (by omega), dite_eq_right (by omega)]
  simp only [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt hl]
  rw [laneK, KeccakRow.lanes, lane_ofFn _ hl]
  rfl

private theorem col_flag {f : KeccakFlags} (hF : r.fword = keccakFlagWord f) {k : ℕ}
    (hk : k < lit% keccakFlagCount) : r.col (keccakInw + k) = bitK (keccakFlagBit f k) := by
  rw [show keccakInw = lit% keccakOutputWords by decide, col_inw hv (by omega), hF, runWordK_flag _ _ hk]

/-- **The gates of a row** under the flags `f`: `1` on the words read and on those that the write
mode writes, `0` on the others. -/
theorem keccakGate_eq {f : KeccakFlags} (hF : r.fword = keccakFlagWord f) (j : ℕ) :
    keccakGate id r j = bitK (decide (j < 13 + f.output.ranges.length)) := by
  have hpos := keccakOutput_length_pos f.output
  unfold keccakGate
  split_ifs with h
  · rw [decide_eq_true (by omega)]
    rfl
  have hcol : ∀ m, r.col (keccakInw + (8 + m.val)) = bitK (decide (m = f.output)) := fun m ↦ by
    rw [col_flag hv hF (by have := m.isLt; omega), keccakFlagBit_output]
  have hmap : ∀ ms : List KeccakOutputLayout, ms.map (fun m ↦ r.col (keccakInw + (8 + m.val))) =
      ms.flatMap fun m ↦ [bitK (decide (m = f.output))] := fun ms ↦ by
    induction ms with
    | nil => rfl
    | cons m ms ih => rw [List.map_cons, ih, hcol]; rfl
  rw [hmap]
  by_cases hm : j - 13 < f.output.ranges.length
  · rw [id_eq, foldr_flatMap_select (keccakOutputs_nodup.filter _)
      (List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hm⟩) _ fun m _ hne ↦ by
        simp [hne, bitK]]
    simp [show j < 13 + f.output.ranges.length by omega]
  · rw [decide_eq_false (by omega)]
    refine List.sum_eq_zero (l := List.flatMap _ _) fun z hz ↦ ?_
    obtain ⟨m, hmem, hz⟩ := List.mem_flatMap.mp hz
    obtain rfl := List.mem_singleton.mp hz
    have hne : m ≠ f.output := by
      rintro rfl
      exact hm (of_decide_eq_true (List.mem_filter.mp hmem).2)
    simp [hne, bitK]

/-- **A row's limbs** under the flags `f`: those of the word read in the input layout (`stateWord`), then
those of the word its output layout writes (`keccakWritten`). -/
theorem keccakLimb_eq {f : KeccakFlags} (hF : r.fword = keccakFlagWord f) {j : ℕ}
    (hj : j < 13 + f.output.ranges.length) (i : Fin 3) :
    keccakLimb id r j i =
      (if j < 13 then stateWord f.input r.lanes j
        else (keccakWritten f.output (keccakF1600 r.lanes)).getD (j - 13) 0).limb i := by
  have hle := keccakOutput_length_le f.output
  have hin : ∀ l < 25, r.col (keccakIn + l) = laneK r.lanes l := fun l ↦ col_lin
  have hout : ∀ w < lit% keccakOutputWords, r.col (keccakOut + w) = outputWordK (keccakF1600 r.lanes) w := fun w hw ↦ by
    rw [show keccakOut = 0 from rfl, Nat.zero_add, col_out hv hw]
  have houtl : ∀ l < 25, r.col (keccakOut + l) = laneK (keccakF1600 r.lanes) l := fun l hl ↦ by
    rw [hout _ (by omega), outputWordK_lane _ hl]
  unfold keccakLimb
  by_cases h9 : j < 9
  · rw [ite_eq_left h9, ite_eq_left (by omega),
      ← stateWord_limb r.lanes r.col hin (fun x hx ↦ ?_) _ h9 i]
    · refine keccakSum_select r keccakInputs_nodup (List.mem_finRange _) _ _ fun l _ ↦ ?_
      rw [col_flag hv hF (by have := l.isLt; omega), keccakFlagBit_input]
    · have hi := List.idxOf_lt_length_of_mem hx
      have hlen : keccakRuns.length = lit% keccakRuns.length := by decide
      rw [show keccakInw + keccakFlagCount = lit% keccakOutputWords + keccakFlagCount by decide, Nat.add_assoc,
        col_inw hv (by rw [show keccakFlagCount = lit% keccakFlagCount by decide]; omega), runWordK_run _ _ hx]
  rw [ite_eq_right h9]
  by_cases h13 : j < 13
  · rw [ite_eq_left h13, ite_eq_left h13, stateWord_last _ _ (by omega) h13, keccakLastLimb,
      Nat.add_assoc, Nat.add_assoc, hin _ (by omega), hin _ (by omega)]
    rfl
  rw [ite_eq_right h13, ite_eq_right h13]
  have hkm : j - 13 < f.output.ranges.length := by omega
  have hkw : j - 13 < f.output.words := f.output.length_ranges ▸ hkm
  by_cases h22 : j < 22
  · rw [ite_eq_left h22, ← keccakWritten_limb (keccakF1600 r.lanes) r.col (fun x hx ↦ ?_)
      f.output (by omega) hkw i]
    · refine keccakSum_select r (keccakOutputs_nodup.filter _)
        (List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hkm⟩) _ _ fun m _ ↦ ?_
      rw [col_flag hv hF (by have := m.isLt; omega), keccakFlagBit_output]
    · have hi := List.idxOf_lt_length_of_mem hx
      have hlen : outputRuns.length = lit% outputRuns.length := by decide
      rw [hout _ (by omega), outputWordK_run _ hx]
  · rw [ite_eq_right h22, keccakWritten_last _ _ (by omega) hkw, keccakLastLimb,
      Nat.add_assoc, Nat.add_assoc, houtl _ (by omega), houtl _ (by omega),
      show j - 13 - 9 = j - 22 by omega]
    rfl

end Words

/-- The tuple of a `KECCAK` bytecode read, flat. -/
theorem keccak_tuple (c o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 : K) :
    #v[c] ++ #v[o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11] =
      #v[c, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11] :=
  Vector.toArray_inj.mp (List.append_toArray _ _)

/-- What holds of the twenty-six reads, read by read. -/
theorem forall_lt_26 (p : ℕ → Prop) :
    (∀ j < 26, p j) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 ∧ p 6 ∧ p 7 ∧ p 8 ∧ p 9 ∧ p 10 ∧ p 11 ∧
      p 12 ∧ p 13 ∧ p 14 ∧ p 15 ∧ p 16 ∧ p 17 ∧ p 18 ∧ p 19 ∧ p 20 ∧ p 21 ∧ p 22 ∧ p 23 ∧ p 24 ∧
      p 25 := by
  simp only [Nat.forall_lt_succ_right', Nat.not_lt_zero, false_imp_iff, implies_true, true_and,
    and_assoc]

/-- The address of a word read. -/
theorem keccakAddr_read (r : KeccakRow K) (c : Fin 13) :
    keccakAddr id r c = r.fp * keccakInputCellOffset r.om r.o9 c := by
  unfold keccakAddr keccakInputCellOffset
  split_ifs with h h'
  · rfl
  · rfl
  · exact absurd c.isLt h'

/-- The address of a word written. -/
theorem keccakAddr_write (r : KeccakRow K) (k : ℕ) :
    keccakAddr id r (13 + k) = r.fp * (g ^ k * r.oout) := by
  rw [keccakAddr, dite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
  rfl

/-! ## The bytecode entry -/

/-- A decoding `KECCAK` tuple's flag word is some flags'. -/
theorem keccak_flags_of_decode {o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 w : K} {ins : LeanIsaInstruction}
    (h : decode #v[Opcode.keccak.busCode, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, w] =
      some ins) : ∃ f, w = keccakFlagWord f := by
  simp only [decode, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ, opcode?_code] at h
  obtain ⟨f, hf, -⟩ := Option.map_eq_some_iff.mp h
  exact ⟨f, keccakFlags?_eq_some_iff.mp hf⟩

/-- The bytecode coordinates of a row: the opcode, the eleven offsets and the flag word. -/
def KeccakRow.entry (r : KeccakRow K) : Vector K 13 :=
  #v[Opcode.keccak.busCode, r.om[0], r.om[1], r.om[2], r.om[3], r.om[4], r.om[5], r.om[6],
    r.om[7], r.om[8], r.o9, r.oout, r.fword]

/-- The bytecode tuple of a row is its instruction's entry. -/
theorem KeccakRow.entry_eq {r : KeccakRow K} {f : KeccakFlags} (hF : r.fword = keccakFlagWord f) :
    r.entry = busEntry (.keccak r.om r.o9 r.oout f) := by
  rw [KeccakRow.entry, hF]
  rfl

/-! ## The row's reads -/

/-- The word a row's read `j < 26` carries. -/
def keccakWord (r : KeccakRow K) (j : ℕ) : E :=
  E.ofLimbs (keccakLimb id r j 0) (keccakLimb id r j 1) (keccakLimb id r j 2)

/-- **A row's bindings, from what its circuit checks**: under its words (`KeccakRowValid`), the
decoded bytecode entry and the reads its gates make give the flags and the bindings, and its gates
are bits. -/
theorem keccak_bound_of {κ : ℕ} {mem : MemoryImage κ} {r : KeccakRow K} (hv : KeccakRowValid r)
    {ins : LeanIsaInstruction} (hdec : decode r.entry = some ins)
    (h : ∀ j < 26, keccakGate id r j = 1 → mem.read (keccakAddr id r j) = some (keccakWord r j)) :
    KeccakBound mem r ∧ ∀ j, keccakGate id r j = 0 ∨ keccakGate id r j = 1 := by
  obtain ⟨f, hF⟩ := keccak_flags_of_decode hdec
  have hle := keccakOutput_length_le f.output
  have hr : ∀ j < 13 + f.output.ranges.length, mem.read (keccakAddr id r j) =
      some (if j < 13 then stateWord f.input r.lanes j
        else (keccakWritten f.output (keccakF1600 r.lanes)).getD (j - 13) 0) := fun j hj ↦ by
    rw [h j (by omega) (by rw [keccakGate_eq hv hF, bitK_eq_one]; exact decide_eq_true hj),
      keccakWord, Option.some.injEq]
    exact E.ext_limbs (keccakLimb_eq hv hF hj 0) (keccakLimb_eq hv hF hj 1)
      (keccakLimb_eq hv hF hj 2)
  refine ⟨⟨f, hF, fun c ↦ ?_, fun k hk ↦ ?_⟩, fun j ↦ ?_⟩
  · rw [← keccakAddr_read, hr c (by omega), ite_eq_left c.isLt]
  · rw [← keccakAddr_write, hr _ (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
  · rw [keccakGate_eq hv hF]
    exact bitK_bit _

/-- **What a bound row's circuit checks**: the decoded bytecode entry and the reads its gates
make, from its words and its bindings. -/
theorem keccak_holds_of {κ : ℕ} {mem : MemoryImage κ} {r : KeccakRow K} (hv : KeccakRowValid r)
    (hb : KeccakBound mem r) :
    (∃ ins, decode r.entry = some ins) ∧
      ∀ j, keccakGate id r j = 1 → mem.read (keccakAddr id r j) = some (keccakWord r j) := by
  obtain ⟨f, hF, hc, hw⟩ := hb
  refine ⟨⟨_, by rw [KeccakRow.entry_eq hF]; exact decode_entry _⟩, fun j hg ↦ ?_⟩
  rw [keccakGate_eq hv hF, bitK_eq_one, decide_eq_true_eq] at hg
  have hword : keccakWord r j = if j < 13 then stateWord f.input r.lanes j
      else (keccakWritten f.output (keccakF1600 r.lanes)).getD (j - 13) 0 :=
    E.ext_limbs (keccakLimb_eq hv hF hg 0) (keccakLimb_eq hv hF hg 1) (keccakLimb_eq hv hF hg 2)
  rw [hword]
  split_ifs with h
  · exact (congrArg mem.read (keccakAddr_read r ⟨j, h⟩)).trans (hc _)
  · obtain ⟨k, rfl⟩ : ∃ k, j = 13 + k := ⟨j - 13, by omega⟩
    rw [keccakAddr_write, Nat.add_sub_cancel_left]
    exact hw k (by omega)

/-! ## The table -/

/-- Read `j < 26` of a row: a gated read (`memReadIf`), the words read and the first word written at
gate `1`. -/
def keccakRead (r : Var KeccakRow K) (j : ℕ) (hj : j < 26 := by decide) : Circuit K Unit :=
  memReadIf (keccakGate .const r j) (keccakAddr .const r j) r.cnt[j]
    #v[keccakLimb .const r j 0, keccakLimb .const r j 1, keccakLimb .const r j 2]

set_option maxHeartbeats 400000 in
attribute [local irreducible] keccakGate keccakAddr keccakLimb decode in
/-- **The `KECCAK` table** (`flushesKeccak`): the state step, the bytecode read, the thirteen words
read and the thirteen writes. Returns the pushed successor `(g·pc, fp)`. -/
def keccakTable : GeneralFormalCircuit K KeccakRow Registers where
  name := "KECCAK"
  main r := do
    let next : Var Registers K := ⟨Expression.const g * r.pc, r.fp⟩
    StatePull.pull ⟨r.pc, r.fp⟩
    StatePush.push next
    bytecodeRead r.pc r.rbc (Expression.const Opcode.keccak.busCode)
      #v[r.om[0], r.om[1], r.om[2], r.om[3], r.om[4], r.om[5], r.om[6], r.om[7], r.om[8], r.o9,
        r.oout, r.fword]
    keccakRead r 0
    keccakRead r 1
    keccakRead r 2
    keccakRead r 3
    keccakRead r 4
    keccakRead r 5
    keccakRead r 6
    keccakRead r 7
    keccakRead r 8
    keccakRead r 9
    keccakRead r 10
    keccakRead r 11
    keccakRead r 12
    keccakRead r 13
    keccakRead r 14
    keccakRead r 15
    keccakRead r 16
    keccakRead r 17
    keccakRead r 18
    keccakRead r 19
    keccakRead r 20
    keccakRead r 21
    keccakRead r 22
    keccakRead r 23
    keccakRead r 24
    keccakRead r 25
    pure next
  channelsWithRequirements := [StatePush.toRaw, MemPush.toRaw, BytecodePush.toRaw, MemPull.toRaw]
  requirementsChannelsLawful input offset := by unfold keccakRead; req_lawful offset
  Assumptions r _ := KeccakRowValid r
  Spec := KeccakSpec
  ProverAssumptions r data _ := KeccakRowValid r ∧ KeccakBound (imageOf data).2 r
  soundness := by
    intro offset env x r hx ha h
    simp only [circuit_norm, StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
      keccakRead, memReadIf, bytecodeRead, eval_keccakGate, eval_keccakAddr, eval_keccakLimb,
      eval_fword, eval_o9, eval_oout, keccak_tuple] at hx h
    simp only [hx] at h
    obtain ⟨⟨ins, hdec⟩, h⟩ := h
    have hb := keccak_bound_of ha (ins := ins) hdec
      ((forall_lt_26 fun j ↦ keccakGate id r j = 1 → (imageOf env.data).2.read (keccakAddr id r j) =
        some (keccakWord r j)).mpr h)
    refine ⟨⟨hb.1, ?_⟩, ?_⟩
    · show eval env (⟨Expression.const g * x.pc, x.fp⟩ : Var Registers K) = _
      simp only [circuit_norm, eval_pc, eval_fp, hx, Registers.next]
    · simp only [circuit_norm, StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
        keccakRead, memReadIf, bytecodeRead, eval_keccakGate, hx]
      exact (forall_lt_26 fun j ↦ keccakGate id r j = 0 ∨ keccakGate id r j = 1).mp
        fun j _ ↦ hb.2 j
  completeness := by
    intro offset env x _ r hx ha
    obtain ⟨hdec, h⟩ := keccak_holds_of ha.1 ha.2
    simp only [circuit_norm, StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
      keccakRead, memReadIf, bytecodeRead, eval_keccakGate, eval_keccakAddr, eval_keccakLimb,
      eval_fword, eval_o9, eval_oout, keccak_tuple] at hx ⊢
    simp only [hx]
    exact ⟨hdec, (forall_lt_26 fun j ↦ keccakGate id r j = 1 →
      (imageOf env.data).2.read (keccakAddr id r j) = some (keccakWord r j)).mp fun j _ ↦ h j⟩

end LeanVM.Arithmetization
