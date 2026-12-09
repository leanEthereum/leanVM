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

/-!
# The bytecode encoding

Transcribed from:

* specification §8.1 (`doc/leanvm/body/08-end-to-end-protocol.tex`): instruction `z` is sixteen
  `K` slots, the opcode in slot 3, the operands, immediate lanes and flags after it, zero
  elsewhere;
* `crates/isa/src/program.rs` (`encode`): the thirteen public program columns, the opcode then
  twelve operand slots (`BYTECODE_OPERANDS = 12`), offsets as g-powers, a `SET` immediate as its
  two limbs, the `DEREF` store-mode flags as `0` or `1`, `KECCAK`'s fourteen flags in one slot as
  the word whose bit `k` is flag `k` (`keccakFlagWord`), unused slots zero; `Program::from` stacks
  them at slots `3..16` (`OPCODE_SLOT = 3`);
* `crates/isa/src/lib.rs`: the `DEREF` store mode as the flag pair
  `(f_pc, f_fp)`, `cell = (0, 0)`, `pc = (1, 0)`, `fp = (0, 1)`;
* `crates/verifier/src/bytecode.rs` (`keccak_flags_are_valid`): a `KECCAK` flag word is a mode's
  (`KeccakMode`), the hundred and two valid combinations.

`entry i` is the bus entry of an instruction, the row `encode` gives; `instructionSlots i` is
its sixteen-slot row, the entry at slots 3 to 15. Both are defined in `Statement.LeanIsa`, since
the verifier receives a program through them; `decode`, here, consumes a thirteen-coordinate
entry. It is exact: `decode v = some i ↔ v = entry i` (`decode_eq_some_iff`); on a `DEREF`
tuple with free flags it names the mode whose flags they are (`decode_deref_eq_some_iff`).
Unknown opcodes, invalid `DEREF` flag pairs, `KECCAK` flag words that are no mode's (`keccakMode?`),
and nonzero spare entry coordinates decode to `none`. These results establish the canonical entry
boundary.

`Program` already contains typed `LeanIsaInstruction` values, and `LeanIsaProgram.fetch` looks them
up by address; it does not invoke this decoder. `instructionSlots` constructs sixteen-slot vectors,
but this module does not decode arbitrary sixteen-slot vectors or prove a raw-bytecode-to-`Program`
loading/correspondence theorem. Those interfaces require separate coverage or rejection proofs.

## Wrong readings excluded

* `SET_CONSTANT`'s two limbs ride slots 5 and 6, coordinates 2 and 3 of the entry; coordinate 4,
  the slot `DEREF` uses for `f_pc`, is a spare zero; `KECCAK`'s eight offsets and its flag word
  ride slots 4 to 12, slots 13 to 15 zero (`decode_entry` on every constructor).
* The flag pair `(1, 1)` decodes to nothing, and so does every pair that is not one of the
  three. Likewise a `KECCAK` flag word that is no mode's: `out_all` without `out_two`, two
  windows, a window in the odd layout or writing all cells, place mode without a window or reading
  the odd layout.
* The flag word does not make the row's flag columns bits: the table's constraints do, and then
  the word pins them (`Tables.Keccak`).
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

/-- The fifteen `KECCAK` windows: at byte `2k`, `k < 8`, or padded at byte `2k`, `k < 7`. -/
def keccakWindows : List KeccakWindow :=
  (List.finRange 8).map .plain ++ (List.finRange 7).map .padded

/-- The `102` `KECCAK` modes. -/
def keccakModes : List KeccakMode :=
  ([false, true].flatMap fun i ↦ [false, true].flatMap fun o ↦
      [KeccakOutputCells.one, .two, .all].map (.cells i o)) ++
    ([false, true].flatMap fun i ↦ [false, true].flatMap fun wide ↦
      keccakWindows.map (.window i wide)) ++
    [false, true].flatMap fun wide ↦ keccakWindows.map (.place wide)

/-- Every window is one of the fifteen. -/
theorem mem_keccakWindows (w : KeccakWindow) : w ∈ keccakWindows := by
  rcases w with k | k <;> simp [keccakWindows]

/-- Every mode is one of the `102`. -/
theorem mem_keccakModes (m : KeccakMode) : m ∈ keccakModes := by
  have hw := mem_keccakWindows
  rcases m with ⟨i, o, c⟩ | ⟨i, wide, w⟩ | ⟨wide, w⟩
  · cases i <;> cases o <;> cases c <;> decide
  · cases i <;> cases wide <;> simp [keccakModes, hw]
  · cases wide <;> simp [keccakModes, hw]

/-- A mode's flags as a number, bit `k` flag `k`. -/
private def keccakFlagNat (m : KeccakMode) : ℕ :=
  (m.flags.zipIdx.map fun (flag, k) ↦ flag.toNat * 2 ^ k).sum

/-- The `102` modes have distinct flag numbers. -/
private theorem keccakFlagNat_nodup : (keccakModes.map keccakFlagNat).Nodup := by
  decide +kernel

/-- A mode's flag number is below `2^14`. -/
private theorem keccakFlagNat_lt : ∀ m ∈ keccakModes, keccakFlagNat m < 2 ^ 14 := by
  decide +kernel

/-- **A mode is its flag word.** -/
theorem keccakFlagWord_injective : Function.Injective keccakFlagWord := by
  intro a b h
  have hn : keccakFlagNat a = keccakFlagNat b :=
    K.ofBits_injOn (lt_trans (keccakFlagNat_lt a (mem_keccakModes a)) (by norm_num))
      (lt_trans (keccakFlagNat_lt b (mem_keccakModes b)) (by norm_num)) h
  exact List.inj_on_of_nodup_map keccakFlagNat_nodup (mem_keccakModes a) (mem_keccakModes b) hn

/-- The `KECCAK` mode whose flag word is `w`, if any. -/
def keccakMode? (w : K) : Option KeccakMode := keccakModes.find? (keccakFlagWord · = w)

/-- A word decodes to a mode exactly when it is that mode's flag word. -/
theorem keccakMode?_eq_some_iff {w : K} {m : KeccakMode} :
    keccakMode? w = some m ↔ w = keccakFlagWord m := by
  unfold keccakMode?
  constructor
  · intro h
    have := List.find?_some h
    simp only [decide_eq_true_eq] at this
    exact this.symm
  · rintro rfl
    obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (p := fun x ↦ decide (keccakFlagWord x = keccakFlagWord m))).mpr
        ⟨m, mem_keccakModes m, decide_eq_true rfl⟩)
    have h' : keccakFlagWord m' = keccakFlagWord m := by
      have := List.find?_some hm'
      simpa using this
    rw [hm', keccakFlagWord_injective h']

/-- The spare coordinates `5..12` of an entry are zero. -/
def Spare5 (v : Vector K 13) : Prop :=
  v[5] = 0 ∧ v[6] = 0 ∧ v[7] = 0 ∧ v[8] = 0 ∧ v[9] = 0 ∧ v[10] = 0 ∧ v[11] = 0 ∧ v[12] = 0

instance (v : Vector K 13) : Decidable (Spare5 v) := by unfold Spare5; infer_instance

/-- Read an entry back as an instruction: the exact inverse of `entry` (`decode_eq_some_iff`);
`none` on an unknown opcode, on a flag pair that is no mode, on a layout flag that is neither `0`
nor `1`, on an output flag pair that is none of the three, or on a nonzero spare slot. -/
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
      match keccakMode? v[9] with
      | some mode =>
        if v[10] = 0 ∧ v[11] = 0 ∧ v[12] = 0 then
          some (.keccak (quad v[1] v[2] v[3] v[4]) v[5] v[6] v[7] v[8] mode)
        else none
      | none => none
  | none => none

/-! ## Proof helpers -/

/-- A four-vector is its four entries. -/
private theorem quad_self (om : Fin 4 → K) : quad (om 0) (om 1) (om 2) (om 3) = om := by
  funext i
  fin_cases i <;> rfl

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

/-- Every instruction's entry decodes to it. -/
theorem decode_entry (i : LeanIsaInstruction) : decode (busEntry i) = some i := by
  cases i with
  | keccak om otail ob8 ocap oout mode =>
    have h := quad_self om
    simp [decode, busEntry, opcode?_code, h, keccakMode?_eq_some_iff.mpr rfl]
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
        rcases h9 : keccakMode? v[9] with _ | mode <;> rw [h9] at h
        · cases h
        dsimp only at h
        split_ifs at h with hz
        cases h
        obtain ⟨z10, z11, z12⟩ := hz
        rw [keccakMode?_eq_some_iff] at h9
        refine Vector.ext fun j hj ↦ ?_
        interval_cases j <;> simp [busEntry, hop, h9, z10, z11, z12, quad]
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
