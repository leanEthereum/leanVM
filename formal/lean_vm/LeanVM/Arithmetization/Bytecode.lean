/-
  LeanVM.Arithmetization.Bytecode

  The sixteen-slot bytecode encoding of an instruction, its thirteen-coordinate bus entry, and the
  decoder for canonical thirteen-coordinate entries.
-/

module

public import Statement.LeanIsa
import LeanVM.Parameters.Isa
import LeanVM.Parameters.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The bytecode encoding

Transcribed from:

* specification §8.1 (`doc/leanvm/body/08-end-to-end-protocol.tex`): instruction `z` is sixteen
  `K` slots, the opcode in slot 3, the operands, immediate lanes and flags after it, zero
  elsewhere;
* `crates/isa/src/program.rs` (`encode`): the thirteen public program columns, the opcode then
  twelve operand slots (`BYTECODE_OPERANDS = 12`), offsets as g-powers, a `SET` immediate as its
  two limbs, the `DEREF` store-mode flags as `0` or `1`, `KECCAK`'s flag word and immediate,
  unused slots zero; `Program::from` stacks them at slots `3..16` (`OPCODE_SLOT = 3`);
* `crates/isa/src/lib.rs`: the `DEREF` store mode as the flag pair
  `(f_pc, f_fp)`, `cell = (0, 0)`, `pc = (1, 0)`, `fp = (0, 1)`;
* `crates/isa/src/lib.rs` (`KeccakFlags::word`): `KECCAK`'s flags as the bits of one word
  (`keccakFlagWord`), then its immediate.

`entry i` is the bus entry of an instruction, the row `encode` gives; `instructionSlots i` is
its sixteen-slot row, the entry at slots 3 to 15. Both are defined in `Statement.LeanIsa`, since
the verifier receives a program through them; `decode`, here, consumes a thirteen-coordinate
entry. It is exact: `decode v = some i ↔ v = entry i` (`decode_eq_some_iff`); on a `DEREF`
tuple with free flags it names the mode whose flags they are (`decode_deref_eq_some_iff`).
Unknown opcodes, invalid `DEREF` flag pairs, `KECCAK` flag words that are no valid combination's
(`keccakFlags?`), and nonzero spare entry coordinates decode to `none`. These results establish the canonical entry
boundary.

`Program` already contains typed `LeanIsaInstruction` values, and `LeanIsaProgram.fetch` looks them
up by address; it does not invoke this decoder. `instructionSlots` constructs sixteen-slot vectors,
but this module does not decode arbitrary sixteen-slot vectors or prove a raw-bytecode-to-`Program`
loading/correspondence theorem. Those interfaces require separate coverage or rejection proofs.

## Wrong readings excluded

* `SET_CONSTANT`'s two limbs ride slots 5 and 6, coordinates 2 and 3 of the entry; coordinate 4,
  the slot `DEREF` uses for `f_pc`, is a spare zero; `KECCAK`'s twelve operands ride slots 4 to 15
  (`decode_entry` on every constructor).
* The flag pair `(1, 1)` decodes to nothing, and so does every pair that is not one of the
  three.
* A `KECCAK` flag word is a valid combination's word: a word with a bit past the thirtieth, two
  shifts, two stream writes, or flags that are no valid combination decode to nothing
  (`keccakFlags?`).
* A nonzero spare entry coordinate is not ignored. Each opcode table's bytecode tuple carries
  literal zeros in its spare coordinates (`flushes_*`, `crates/verifier/src/layout.rs`),
  and `decode` rejects a tuple that violates that opcode's canonical entry shape. This is a
  thirteen-coordinate entry claim, not rejection by the typed program's address lookup.
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-! ## The store-mode flags -/

/-- The store mode of a flag pair, if it is one of the three. -/
def derefMode? (fpc ffp : K) : Option DerefMode :=
  if fpc = 0 ∧ ffp = 0 then some .cell
  else if fpc = 1 ∧ ffp = 0 then some .pc
  else if fpc = 0 ∧ ffp = 1 then some .fp
  else none

/-! ## The decoder -/

/-- The opcode of a code, if it is one of the six. -/
def opcode? (a : K) : Option Opcode :=
  if a = Opcode.xor.busCode then some .xor
  else if a = Opcode.mulNative.busCode then some .mulNative
  else if a = Opcode.setConstant.busCode then some .setConstant
  else if a = Opcode.deref.busCode then some .deref
  else if a = Opcode.jump.busCode then some .jump
  else if a = Opcode.keccak.busCode then some .keccak
  else none

/-- A flag word's bits: bit `k` of the word's number `n`. -/
def wordBit (n k : ℕ) : Bool := n / 2 ^ k % 2 = 1

/-- One of eight bits from bit `k` of `n`: `none` if none is set, `some (some s)` if bit `k + s`
alone is. -/
def oneOf? (n k : ℕ) : Option (Option (Fin 8)) :=
  let b := n / 2 ^ k % 256
  if b = 0 then some none else ((List.finRange 8).find? fun s ↦ b = 2 ^ s.val).map some

/-- The flags a word's bits name (`keccakFlagWord`'s bit order), if each one-of-eight field has at
most one bit set. -/
def flagBitsOf? (w : K) : Option KeccakFlagBits := do
  let n := w.lane.toNat
  let shift ← oneOf? n 12
  let sw ← oneOf? n 21
  pure ⟨wordBit n 0, wordBit n 1, wordBit n 2, wordBit n 3, wordBit n 4, wordBit n 5 || wordBit n 6,
    wordBit n 7, wordBit n 8, wordBit n 9, wordBit n 10, wordBit n 11, shift, wordBit n 20, sw,
    wordBit n 29⟩

/-- The `KECCAK` flags whose word `w` is, if any (`keccakFlagWord`): the flags its bits name, if
they are a valid combination whose word is `w`. -/
def keccakFlags? (w : K) : Option KeccakFlags := do
  let bits ← flagBitsOf? w
  if h : bits.valid = true then
    if keccakFlagWord ⟨bits, h⟩ = w then some ⟨bits, h⟩ else none
  else none

/-- The spare coordinates `5..12` of an entry are zero. -/
def Spare5 (v : Vector K 13) : Prop :=
  v[5] = 0 ∧ v[6] = 0 ∧ v[7] = 0 ∧ v[8] = 0 ∧ v[9] = 0 ∧ v[10] = 0 ∧ v[11] = 0 ∧ v[12] = 0

instance (v : Vector K 13) : Decidable (Spare5 v) := by unfold Spare5; infer_instance

/-- Read an entry back as an instruction: the exact inverse of `entry` (`decode_eq_some_iff`);
`none` on an unknown opcode, on a flag pair that is no mode, on a flag word that is no valid
combination's word, or on a nonzero spare slot. -/
def decode (v : Vector K 13) : Option LeanIsaInstruction :=
  match opcode? v[0] with
  | some .xor => if v[4] = 0 ∧ Spare5 v then some (.xor v[1] v[2] v[3]) else none
  | some .mulNative => if v[4] = 0 ∧ Spare5 v then some (.mulNative v[1] v[2] v[3]) else none
  | some .setConstant =>
      if v[4] = 0 ∧ Spare5 v then some (.setConstant v[1] (E.ofLimbs v[2] v[3])) else none
  | some .deref =>
      match derefMode? v[4] v[5] with
      | some mode =>
        if v[6] = 0 ∧ v[7] = 0 ∧ v[8] = 0 ∧ v[9] = 0 ∧ v[10] = 0 ∧ v[11] = 0 ∧ v[12] = 0 then
          some (.deref v[1] v[2] v[3] mode)
        else none
      | none => none
  | some .jump => if v[4] = 0 ∧ Spare5 v then some (.jump v[1] v[2] v[3]) else none
  | some .keccak =>
      match keccakFlags? v[11] with
      | some flags => some (.keccak #v[v[1], v[2], v[3], v[4], v[5], v[6]] v[7] v[8] v[9] v[10] v[12]
          flags)
      | none => none
  | none => none

/-! ## Proof helpers -/

/-- A six-vector is its six entries. -/
private theorem vec6_self (v : Vector K 6) : #v[v[0], v[1], v[2], v[3], v[4], v[5]] = v := by
  obtain ⟨⟨l⟩, hl⟩ := v
  match l, hl with
  | [_, _, _, _, _, _], _ => rfl

/-! ## Load-bearing lemmas -/

/-- The flags of a mode decode to that mode. -/
theorem derefMode?_flags (m : DerefMode) :
    derefMode? (derefFlags m).1 (derefFlags m).2 = some m := by
  cases m <;> simp [derefMode?, derefFlags]

/-- A flag pair decodes to a mode exactly when it is that mode's flags. -/
theorem derefMode?_eq_some_iff {fpc ffp : K} {m : DerefMode} :
    derefMode? fpc ffp = some m ↔ (fpc, ffp) = derefFlags m := by
  constructor
  · intro h
    unfold derefMode? at h
    split_ifs at h with h1 h2 h3 <;> cases h
    · exact Prod.ext h1.1 h1.2
    · exact Prod.ext h2.1 h2.2
    · exact Prod.ext h3.1 h3.2
  · intro h
    cases m <;> simp only [derefFlags, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      simp [derefMode?]

/-- The code of an opcode decodes to that opcode. -/
theorem opcode?_code (o : Opcode) : opcode? o.busCode = some o := by
  cases o <;> simp [opcode?, Opcode.code_injective.eq_iff]

/-- A word decodes to an opcode exactly when it is that opcode's code. -/
theorem opcode?_eq_some_iff {a : K} {o : Opcode} : opcode? a = some o ↔ a = o.busCode := by
  constructor
  · intro h
    unfold opcode? at h
    split_ifs at h <;> cases h <;> assumption
  · rintro rfl
    exact opcode?_code o

/-- Slot 3 is the opcode. -/
theorem entry_getElem_zero (i : LeanIsaInstruction) : (busEntry i)[0] = i.opcode.busCode := by
  cases i <;> rfl

/-- A bit as a number. -/
def bitNat (b : Bool) : ℕ := if b then 1 else 0

/-- One of eight bits as a number. -/
def oneNat : Option (Fin 8) → ℕ
  | some s => 2 ^ s.val
  | none => 0

private theorem bitNat_le (b : Bool) : bitNat b ≤ 1 := by cases b <;> decide

private theorem oneNat_lt (o : Option (Fin 8)) : oneNat o < 256 := by
  rcases o with _ | s
  · decide
  · exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) s.isLt) (by decide)

private theorem term_bit (b : Bool) (k : ℕ) : (if b then 2 ^ k else 0) = 2 ^ k * bitNat b := by
  cases b <;> simp [bitNat]

private theorem term_one (o : Option (Fin 8)) (k : ℕ) :
    (match o with | some s => 2 ^ (k + s.val) | none => 0) = 2 ^ k * oneNat o := by
  rcases o with _ | s <;> simp [oneNat, pow_add]

private theorem wordBit_of {n k : ℕ} {b : Bool} (h : n / 2 ^ k % 2 = bitNat b) : wordBit n k = b := by
  cases b <;> simp [wordBit, bitNat] at h ⊢ <;> omega

private theorem oneOf?_oneNat (o : Option (Fin 8)) {n k : ℕ} (h : n / 2 ^ k % 256 = oneNat o) :
    oneOf? n k = some o := by
  unfold oneOf?
  rw [h]
  rcases o with _ | s
  · rfl
  · fin_cases s <;> rfl

/-- The number a combination's flag word is (`keccakFlagWord`). -/
def flagNat (f : KeccakFlagBits) : ℕ :=
  2 ^ 0 * bitNat f.odd + 2 ^ 1 * bitNat f.w0 + 2 ^ 2 * bitNat f.w1 + 2 ^ 3 * bitNat f.trunc +
    2 ^ 4 * bitNat f.more + 2 ^ 5 * bitNat (f.cont && !f.odd) + 2 ^ 6 * bitNat (f.cont && f.odd) +
    2 ^ 7 * bitNat f.kp + 2 ^ 8 * bitNat f.start + 2 ^ 9 * bitNat f.chain +
    2 ^ 10 * bitNat f.nodeL + 2 ^ 11 * bitNat f.nodeR + 2 ^ 12 * oneNat f.shift +
    2 ^ 20 * bitNat f.dig + 2 ^ 21 * oneNat f.sw + 2 ^ 29 * bitNat f.enc

theorem keccakFlagWord_toNat (f : KeccakFlags) : (keccakFlagWord f).lane.toNat = flagNat f.toKeccakFlagBits := by
  obtain ⟨⟨odd, w0, w1, trunc, more, cont, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩, -⟩ := f
  have := bitNat_le odd; have := bitNat_le w0; have := bitNat_le w1; have := bitNat_le trunc
  have := bitNat_le more; have := bitNat_le (cont && !odd); have := bitNat_le (cont && odd)
  have := bitNat_le kp; have := bitNat_le start; have := bitNat_le chain; have := bitNat_le nodeL
  have := bitNat_le nodeR; have := bitNat_le dig; have := bitNat_le enc
  have h1 := oneNat_lt shift; have h2 := oneNat_lt sw
  rcases shift with _ | s <;> rcases sw with _ | s' <;>
  · simp only [oneNat] at h1 h2
    simp only [keccakFlagWord, flagNat, K.ofBits, term_bit, oneNat, pow_add]
    refine (UInt64.toNat_ofNat_of_lt' (lt_of_lt_of_le (b := 2 ^ 30) ?_ (by decide))).trans ?_ <;>
      omega

/-- **A combination's word names its bits.** -/
theorem flagBitsOf?_word (f : KeccakFlags) : flagBitsOf? (keccakFlagWord f) = some f.toKeccakFlagBits := by
  have hn := keccakFlagWord_toNat f
  obtain ⟨⟨odd, w0, w1, trunc, more, cont, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩, hv⟩ := f
  simp only [flagNat] at hn
  have := bitNat_le odd; have := bitNat_le w0; have := bitNat_le w1; have := bitNat_le trunc
  have := bitNat_le more; have := bitNat_le (cont && !odd); have := bitNat_le (cont && odd)
  have := bitNat_le kp; have := bitNat_le start; have := bitNat_le chain; have := bitNat_le nodeL
  have := bitNat_le nodeR; have := oneNat_lt shift; have := bitNat_le dig; have := oneNat_lt sw
  have := bitNat_le enc
  simp only [flagBitsOf?, hn]
  rw [oneOf?_oneNat shift (by omega), oneOf?_oneNat sw (by omega)]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
  rw [wordBit_of (b := odd) (by omega), wordBit_of (b := w0) (by omega),
    wordBit_of (b := w1) (by omega), wordBit_of (b := trunc) (by omega),
    wordBit_of (b := more) (by omega), wordBit_of (b := cont && !odd) (by omega),
    wordBit_of (b := cont && odd) (by omega), wordBit_of (b := kp) (by omega),
    wordBit_of (b := start) (by omega), wordBit_of (b := chain) (by omega),
    wordBit_of (b := nodeL) (by omega), wordBit_of (b := nodeR) (by omega),
    wordBit_of (b := dig) (by omega), wordBit_of (b := enc) (by omega)]
  cases cont <;> cases odd <;> rfl

/-- Bit `k` of a combination's flag word (`keccakFlagWord`): `0` `odd`, `1` `w0`, `2` `w1`, `3`
`trunc`, `4` `more`, `5` `cont` in the even layout, `6` in the odd one, `7` `kp`, `8` `start`, `9`
`chain`, `10` `nodeL`, `11` `nodeR`, `12 + s` the shift `s`, `20` `dig`, `21 + c` the stream write
at `c`, `29` `enc`. -/
def keccakFlagBit (f : KeccakFlagBits) : ℕ → Bool
  | 0 => f.odd
  | 1 => f.w0
  | 2 => f.w1
  | 3 => f.trunc
  | 4 => f.more
  | 5 => f.cont && !f.odd
  | 6 => f.cont && f.odd
  | 7 => f.kp
  | 8 => f.start
  | 9 => f.chain
  | 10 => f.nodeL
  | 11 => f.nodeR
  | 20 => f.dig
  | 29 => f.enc
  | k => if 12 ≤ k ∧ k < 20 then f.shift.any (·.val = k - 12)
    else if 21 ≤ k ∧ k < 29 then f.sw.any (·.val = k - 21) else false

/-- A combination's flag word's thirty bits, bit `k` at `k`. -/
def flagBitList (f : KeccakFlagBits) : List Bool :=
  [f.odd, f.w0, f.w1, f.trunc, f.more, f.cont && !f.odd, f.cont && f.odd, f.kp, f.start, f.chain,
    f.nodeL, f.nodeR] ++ (List.range 8).map (fun j ↦ f.shift.any (·.val = j)) ++ [f.dig] ++
    (List.range 8).map (fun j ↦ f.sw.any (·.val = j)) ++ [f.enc]

/-- The number of a list of bits, the first the lowest. -/
def bitsNat : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * bitsNat bs

private theorem bitsNat_div (bs : List Bool) (k : ℕ) :
    bitsNat bs / 2 ^ k % 2 = (bs.getD k false).toNat := by
  induction bs generalizing k with
  | nil => simp [bitsNat]
  | cons b bs ih =>
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    cases k with
    | zero => simp [bitsNat]; omega
    | succ k =>
      rw [List.getD_cons_succ, ← ih k, pow_succ', ← Nat.div_div_eq_div_mul, bitsNat,
        show (b.toNat + 2 * bitsNat bs) / 2 = bitsNat bs by omega]

private theorem oneNat_eq : ∀ o : Option (Fin 8),
    oneNat o = bitsNat ((List.range 8).map fun j ↦ o.any (·.val = j)) := by
  intro o
  rcases o with _ | s
  · rfl
  · fin_cases s <;> rfl

private theorem bitNat_eq (b : Bool) : bitNat b = b.toNat := by cases b <;> rfl

private theorem bitsNat_append (a b : List Bool) :
    bitsNat (a ++ b) = bitsNat a + 2 ^ a.length * bitsNat b := by
  induction a with
  | nil => simp [bitsNat]
  | cons x xs ih => simp only [List.cons_append, bitsNat, ih, List.length_cons, pow_succ]; ring

theorem flagNat_eq (f : KeccakFlagBits) : flagNat f = bitsNat (flagBitList f) := by
  simp only [flagNat, flagBitList, bitsNat_append, ← oneNat_eq, bitNat_eq, List.length_append,
    List.length_cons, List.length_map, List.length_range, List.length_nil]
  simp only [bitsNat]
  ring

/-- **The bits of a combination's flag word** are its flags. -/
theorem wordBit_keccakFlagWord (f : KeccakFlags) {k : ℕ} (hk : k < 30) :
    wordBit (keccakFlagWord f).lane.toNat k = keccakFlagBit f.toKeccakFlagBits k := by
  have e : ∀ b : Bool, decide (b.toNat = 1) = b := by decide
  rw [keccakFlagWord_toNat, flagNat_eq, wordBit, bitsNat_div, e]
  interval_cases k <;> rfl

/-- A combination's word decodes to it. -/
theorem keccakFlags?_word (f : KeccakFlags) : keccakFlags? (keccakFlagWord f) = some f := by
  unfold keccakFlags?
  rw [flagBitsOf?_word]
  simp only [Option.bind_eq_bind, Option.bind_some, f.valid, ↓reduceDIte, ↓reduceIte]

/-- A word decodes to flags exactly when it is their word. -/
theorem keccakFlags?_eq_some_iff {w : K} {f : KeccakFlags} :
    keccakFlags? w = some f ↔ w = keccakFlagWord f := by
  constructor
  · intro h
    simp only [keccakFlags?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨bits, -, h⟩ := h
    split_ifs at h with hv hw
    cases h
    exact hw.symm
  · rintro rfl
    exact keccakFlags?_word f

/-- Every instruction's entry decodes to it. -/
theorem decode_entry (i : LeanIsaInstruction) : decode (busEntry i) = some i := by
  cases i with
  | keccak om orun ob8 otok oout imm flags =>
    simp [decode, busEntry, opcode?_code, vec6_self, keccakFlags?_word]
  | _ => simp [decode, busEntry, opcode?_code, derefMode?_flags, ofLimbs_limb, Spare5]

/-- `decode` is the exact inverse of `entry`: a vector decodes to an instruction only when it is
that instruction's entry. -/
theorem decode_eq_some_iff {v : Vector K 13} {i : LeanIsaInstruction} : decode v = some i ↔ v =
    busEntry i := by
  constructor
  · intro h
    unfold decode at h
    rcases hop : opcode? v[0] with _ | op
    · rw [hop] at h
      cases h
    · rw [hop] at h
      rw [opcode?_eq_some_iff] at hop
      cases op <;> dsimp only at h
      case deref =>
        rcases hm : derefMode? v[4] v[5] with _ | mode
        · rw [hm] at h
          cases h
        · rw [hm] at h
          dsimp only at h
          rw [derefMode?_eq_some_iff, Prod.mk.injEq] at hm
          split_ifs at h with hz
          cases h
          obtain ⟨z6, z7, z8, z9, z10, z11, z12⟩ := hz
          refine Vector.ext fun j hj ↦ ?_
          interval_cases j <;> simp [busEntry, hop, hm.1, hm.2, z6, z7, z8, z9, z10, z11, z12]
      case keccak =>
        rcases h11 : keccakFlags? v[11] with _ | flags <;> rw [h11] at h <;> cases h
        rw [keccakFlags?_eq_some_iff] at h11
        refine Vector.ext fun j hj ↦ ?_
        interval_cases j <;> simp [busEntry, hop, h11]
      all_goals
        split_ifs at h with hz
        cases h
        simp only [Spare5] at hz
        refine Vector.ext fun j hj ↦ ?_
        interval_cases j <;> simp [busEntry, hop, hz]
  · rintro rfl
    exact decode_entry i

/-- A vector decodes to nothing exactly when it is no instruction's entry. -/
theorem decode_eq_none_iff {v : Vector K 13} : decode v = none ↔ ∀ i, v ≠ busEntry i := by
  simp only [Option.eq_none_iff_forall_ne_some, ne_eq, decode_eq_some_iff]

/-- A `DEREF` tuple with free flags decodes exactly to the `DEREF` with its operands and the store
mode whose flags it carries; a pair that is no mode's decodes to nothing. -/
theorem decode_deref_eq_some_iff {o1 o2 o3 fpc ffp : K} {i : LeanIsaInstruction} :
    decode #v[Opcode.deref.busCode, o1, o2, o3, fpc, ffp, 0, 0, 0, 0, 0, 0, 0] = some i ↔
      ∃ mode, i = .deref o1 o2 o3 mode ∧ (fpc, ffp) = derefFlags mode := by
  simp only [decode, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ, opcode?_code, and_self, ite_true]
  constructor
  · intro h
    rcases hm : derefMode? fpc ffp with _ | mode
    · rw [hm] at h
      cases h
    · rw [hm, Option.some.injEq] at h
      exact ⟨mode, h.symm, derefMode?_eq_some_iff.mp hm⟩
  · rintro ⟨mode, rfl, hf⟩
    rw [derefMode?_eq_some_iff.mpr hf]

/-- Distinct instructions have distinct entries. -/
theorem entry_injective : Function.Injective busEntry := by
  intro i j h
  have hi := decode_entry i
  rw [h, decode_entry] at hi
  exact (Option.some.inj hi).symm

/-- The sixteen slots: the entry at slots 3 to 15, zero elsewhere (specification §8.1). -/
theorem encodeSlots_getElem (i : LeanIsaInstruction) (j : ℕ) (hj : j < 16) :
    (instructionSlots i)[j] = if h : 3 ≤ j ∧ j < 16 then (busEntry i)[j - 3] else 0 := by
  interval_cases j <;> simp [instructionSlots]

end
end LeanVM.Arithmetization
