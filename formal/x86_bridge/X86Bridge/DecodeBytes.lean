module

public import X86Bridge.DecodeFill
public import X86Bridge.DecodeProgram
public import Statement.Prover.Execute

/-!
# `Program::from_bytes` reads back `Program::to_bytes`

A Rust-shaped model of `isa::Program::from_bytes` (`crates/isa/src/bytes.rs`): three words (`main_frame`, the
instruction count `n`, the hint count), `n` instruction records of twelve words (`opOf`, `op`), then each hint's
record of eleven words, its pc first (`hintW`, `Reader::hint`, with an `AllocArm`'s sizes and a name's ASCII bytes
after it), each joining the last group when its pc is that group's (`pushHint`); `None` for a pc below the last or
past the code, bytes left over, or `n` not a power of two at most `2^MAX_LOG_BYTECODE` (`fromBytesW`). Instructions
are `formal/`'s `OffsetInstruction`, hints `formal/`'s executor `Hint` or `Print`, the one the executor has not.

`toBytesW` is `Program::to_bytes`, a name's bytes its characters (`into_bytes` of an ASCII name). On a program whose
fields fit their words, whose hint groups are nonempty with increasing pcs inside the code, and whose names are ASCII
(`ProgOk`), `fromBytesW (toBytesW c) = some c` (`fromBytesW_toBytesW`).
-/

@[expose] public section

namespace X86Bridge.Decode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Prover.Exec

/-! ## The model -/

/-- A hint (`RHint`): one of the executor's, or `Print`. -/
inductive HintW where
  | hint (h : Hint)
  | print (cell : ℕ) (label : String)

/-- A compiled program as the bytes carry it (`CompiledProgram`, without function ranges or source lines). -/
structure CompiledW where
  mainFrame : ℕ
  prog : List OffsetInstruction
  hints : List (ℕ × List HintW)

/-- `u64_at`: two words, the low one first. -/
def u64At (w : List ℕ) (i : ℕ) : ℕ := w.getD i 0 + 2 ^ 32 * w.getD (i + 1) 0

/-- `flag`. -/
def flagOf (x : ℕ) : Option Bool := if x < 2 then some (x == 1) else none

/-- `[DerefMode::Cell, Pc, Fp].get(x)`. -/
def derefModeOf (x : ℕ) : Option DerefMode := [DerefMode.cell, .pc, .fp][x]?

/-- `[OutCells::One, Two, All].get(x)`. -/
def outCellsOf (x : ℕ) : Option KeccakOutputCells := [KeccakOutputCells.one, .two, .all][x]?

/-- `dest`. -/
def destOf (tag offset : ℕ) : Option BitsDest :=
  match tag with
  | 0 => some (.stack offset)
  | 1 => some (.heap offset)
  | _ => none

/-- **`op`**: an instruction record's twelve words. -/
def opOf (w : List ℕ) : Option OffsetInstruction :=
  let ws := fun i ↦ w.getD i 0
  match ws 0 with
  | 0 => some (.xor (ws 1) (ws 2) (ws 3))
  | 1 => some (.mul (ws 1) (ws 2) (ws 3))
  | 2 => some (.set (ws 1) (u64At w 2) (u64At w 4))
  | 3 => (derefModeOf (ws 4)).map (.deref (ws 1) (ws 2) (ws 3))
  | 4 => some (.jump (ws 1) (ws 2) (ws 3))
  | 5 => do
    let inOdd ← flagOf (ws 9)
    let outOdd ← flagOf (ws 10)
    let outCells ← outCellsOf (ws 11)
    some (.keccak (ws 1) (ws 2) (ws 3) (ws 4) (ws 5) (ws 6) (ws 7) (ws 8) inOdd outOdd outCells)
  | _ => none

/-- **`string(n)`**: `n` bytes, each ASCII, each a `char`. -/
def stringW (n : ℕ) : RdW String := do
  let bs ← takeW n
  if bs.all (·.toNat < 128) then return String.ofList (bs.map fun b ↦ Char.ofNat b.toNat) else failure

/-- A `BitsDest` field, or `None`. -/
def destHint (tag offset : ℕ) (k : BitsDest → Hint) : RdW HintW :=
  match destOf tag offset with
  | some d => pure (.hint (k d))
  | none => failure

/-- **`hint`**: a hint record's words after its pc, and its list or name. -/
def hintW (w : List ℕ) : RdW HintW :=
  let ws := fun i ↦ w.getD i 0
  match ws 0 with
  | 0 => pure (.hint (.frameAddress (ws 1)))
  | 1 => pure (.hint (.allocFrames (ws 1) (ws 2) (ws 3) (toK (BitVec.ofNat 64 (u64At w 4))) (ws 6)))
  | 2 => pure (.hint (.alloc (ws 1) (ws 2)))
  | 3 => pure (.hint (.allocDyn (ws 1) (ws 2)))
  | 4 => do
    let sizes ← loopW (do return (← wordsW 1).getD 0 0) (ws 3) []
    pure (.hint (.allocArm (ws 1) (ws 2) sizes))
  | 5 => pure (.hint (.cellAddress (ws 1) (ws 2)))
  | 6 => do
    let name ← stringW (ws 3)
    pure (.hint (.witnessStack name (ws 1) (ws 2)))
  | 7 => do
    let name ← stringW (ws 4)
    pure (.hint (.witnessHeap name (ws 1) (ws 2) (ws 3)))
  | 8 => destHint (ws 1) (ws 2) fun d ↦ .log2Ceil d (ws 3) (ws 4) (ws 5)
  | 9 => destHint (ws 2) (ws 3) fun d ↦ .bitDecompose (ws 1) d (ws 4)
  | 10 => destHint (ws 2) (ws 3) fun d ↦ .bitDecomposeExp (ws 1) d (ws 4)
  | 11 =>
    match flagOf (ws 8) with
    | some b => destHint (ws 2) (ws 3) fun d ↦
        .digitDecomposeExp (ws 1) d (ws 4) (ws 5) (ws 6) (ws 7) (if b then some (ws 9) else none)
    | none => failure
  | 12 => destHint (ws 2) (ws 3) fun d ↦ .windowsExp (ws 1) d (ws 4) (ws 5) (ws 6) (ws 7)
  | 13 => pure (.hint (.fieldLimbs (ws 1) (ws 2) (ws 3)))
  | 14 => pure (.hint (.inverse (ws 1) (ws 2)))
  | 15 => do
    let label ← stringW (ws 2)
    pure (.print (ws 1) label)
  | _ => failure

/-- `hints.last_mut()`: the hint joins the last group if its pc is that group's, else starts one. -/
def pushHint (hs : List (ℕ × List HintW)) (pc : ℕ) (h : HintW) : List (ℕ × List HintW) :=
  match hs.getLast? with
  | some (p, l) => if p = pc then hs.dropLast ++ [(p, l ++ [h])] else hs ++ [(pc, [h])]
  | none => hs ++ [(pc, [h])]

/-- The hint records: `count` more, the last pc `last`, the groups so far `hs`. -/
def hintsW (n : ℕ) : ℕ → ℕ → List (ℕ × List HintW) → RdW (List (ℕ × List HintW))
  | 0, _, hs => pure hs
  | k + 1, last, hs => do
    let words ← wordsW 11
    let pc := words.getD 0 0
    if pc < last ∨ n ≤ pc then failure
    else
      let h ← hintW (words.drop 1)
      hintsW n k pc (pushHint hs pc h)

/-- An instruction record. -/
def opRecordW : RdW OffsetInstruction := do
  let some op := opOf (← wordsW 12) | failure
  return op

/-- The reads of `from_bytes`. -/
def programW : RdW CompiledW := do
  let ws ← wordsW 3
  let prog ← loopW opRecordW (ws.getD 1 0) []
  let hints ← hintsW (ws.getD 1 0) (ws.getD 2 0) 0 []
  return ⟨ws.getD 0 0, prog, hints⟩

/-- `n.is_power_of_two() && n <= 1 << MAX_LOG_BYTECODE`. -/
def sizeOkW (n : ℕ) : Bool := (List.range 31).any fun k ↦ n == 2 ^ k

/-- **`Program::from_bytes`**, before `Program::from`. -/
def fromBytesW (bytes : List UInt8) : Option CompiledW :=
  match programW.run bytes with
  | some (c, []) => if sizeOkW c.prog.length then some c else none
  | _ => none

/-! ## `to_bytes` -/

/-- `x.to_le_bytes()` of a `u32`. -/
def u32B (x : ℕ) : List UInt8 := Nat.toBytes 4 x

/-- `record`: the words, zero to `size`. -/
def recordB (size : ℕ) (ws : List ℕ) : List UInt8 := (ws ++ List.replicate (size - ws.length) 0).flatMap u32B

/-- `u64_words`. -/
def u64Words (x : ℕ) : List ℕ := [x % 2 ^ 32, x / 2 ^ 32]

/-- `dest_words`. -/
def destWords : BitsDest → List ℕ
  | .stack o => [0, o]
  | .heap o => [1, o]

/-- The index of a `DerefMode`. -/
def derefIdx : DerefMode → ℕ
  | .cell => 0
  | .pc => 1
  | .fp => 2

/-- The index of an `OutCells`. -/
def outIdx : KeccakOutputCells → ℕ
  | .one => 0
  | .two => 1
  | .all => 2

/-- `op_words`. -/
def opWords : OffsetInstruction → List ℕ
  | .xor a b c => [0, a, b, c]
  | .mul a b c => [1, a, b, c]
  | .set o k0 k1 => [2, o] ++ u64Words k0 ++ u64Words k1
  | .deref o1 o2 o3 mode => [3, o1, o2, o3, derefIdx mode]
  | .jump oc od of => [4, oc, od, of]
  | .keccak m0 m1 m2 m3 tail b8 cap out inOdd outOdd outCells =>
    [5, m0, m1, m2, m3, tail, b8, cap, out, inOdd.toNat, outOdd.toNat, outIdx outCells]

/-- A name's bytes (`into_bytes` of an ASCII name). -/
def nameB (s : String) : List UInt8 := s.toList.map fun c ↦ c.toNat.toUInt8

/-- `hint_words`: a hint's tag and fields, and its list or name. -/
def hintWords : HintW → List ℕ × List UInt8
  | .hint (.frameAddress o) => ([0, o], [])
  | .hint (.allocFrames ptr size stop si tail) => ([1, ptr, size, stop] ++ u64Words si.toBitVec.toNat ++ [tail], [])
  | .hint (.alloc ptr size) => ([2, ptr, size], [])
  | .hint (.allocDyn ptr size) => ([3, ptr, size], [])
  | .hint (.allocArm ptr sel sizes) => ([4, ptr, sel, sizes.length], sizes.flatMap u32B)
  | .hint (.cellAddress ptr cell) => ([5, ptr, cell], [])
  | .hint (.witnessStack name base len) => ([6, base, len, name.length], nameB name)
  | .hint (.witnessHeap name ptr lo len) => ([7, ptr, lo, len, name.length], nameB name)
  | .hint (.log2Ceil bits dst nbits floor) => ([8] ++ destWords bits ++ [dst, nbits, floor], [])
  | .hint (.bitDecompose value bits nbits) => ([9, value] ++ destWords bits ++ [nbits], [])
  | .hint (.bitDecomposeExp value bits nbits) => ([10, value] ++ destWords bits ++ [nbits], [])
  | .hint (.digitDecomposeExp value dst nbits ndigits digitBits start startCell) =>
    ([11, value] ++ destWords dst ++ [nbits, ndigits, digitBits, start, (startCell.isSome).toNat, startCell.getD 0],
      [])
  | .hint (.windowsExp value dest pos start width count) =>
    ([12, value] ++ destWords dest ++ [pos, start, width, count], [])
  | .hint (.fieldLimbs value base len) => ([13, value, base, len], [])
  | .hint (.inverse value dst) => ([14, value, dst], [])
  | .print cell label => ([15, cell, label.length], nameB label)

/-- A hint's record and tail. -/
def hintB (pc : ℕ) (h : HintW) : List UInt8 := recordB 11 (pc :: (hintWords h).1) ++ (hintWords h).2

/-- The hint records of the groups. -/
def hintsB (hs : List (ℕ × List HintW)) : List UInt8 := hs.flatMap fun g ↦ g.2.flatMap (hintB g.1)

/-- The number of hints. -/
def hintCount (hs : List (ℕ × List HintW)) : ℕ := (hs.map fun g ↦ g.2.length).sum

/-- **`Program::to_bytes`**. -/
def toBytesW (c : CompiledW) : List UInt8 :=
  [c.mainFrame, c.prog.length, hintCount c.hints].flatMap u32B ++ c.prog.flatMap (fun op ↦ recordB 12 (opWords op)) ++
    hintsB c.hints

/-! ## Encodable programs -/

/-- Words below `2^32`. -/
def WordsOk (ws : List ℕ) : Prop := ∀ x ∈ ws, x < 2 ^ 32

/-- A name of fewer than `2^32` ASCII characters. -/
def NameOk (s : String) : Prop := s.length < 2 ^ 32 ∧ ∀ c ∈ s.toList, c.toNat < 128

/-- An instruction whose fields fit their words. -/
def OpWordsOk (op : OffsetInstruction) : Prop :=
  WordsOk (opWords op) ∧
    match op with
    | .set _ k0 k1 => k0 < 2 ^ 64 ∧ k1 < 2 ^ 64
    | _ => True

/-- A hint whose fields fit their words, its sizes `u32`s, its name ASCII. -/
def HintOk (h : HintW) : Prop :=
  WordsOk (hintWords h).1 ∧
    match h with
    | .hint (.allocArm _ _ sizes) => WordsOk sizes
    | .hint (.witnessStack name _ _) => NameOk name
    | .hint (.witnessHeap name _ _ _) => NameOk name
    | .print _ label => NameOk label
    | _ => True

/-- Hint groups: each nonempty, at a pc below `n`, the pcs increasing, every hint encodable. -/
def GroupsOk (n : ℕ) : List (ℕ × List HintW) → Prop
  | [] => True
  | g :: gs => g.1 < n ∧ g.2 ≠ [] ∧ (∀ h ∈ g.2, HintOk h) ∧ (∀ g' ∈ gs, g.1 < g'.1) ∧ GroupsOk n gs

/-- **An encodable program**: `to_bytes` writes it (`u32` words and counts) and `from_bytes` accepts it. -/
structure ProgOk (c : CompiledW) : Prop where
  mainFrame : c.mainFrame < 2 ^ 32
  size : sizeOkW c.prog.length = true
  count : hintCount c.hints < 2 ^ 32
  ops : ∀ op ∈ c.prog, OpWordsOk op
  groups : GroupsOk c.prog.length c.hints

/-! ## Words -/

theorem ofBytes_toBytes : ∀ (n x : ℕ), Nat.ofBytes (Nat.toBytes n x) = x % 256 ^ n
  | 0, x => by simp [Nat.toBytes, Nat.ofBytes, Nat.mod_one]
  | n + 1, x => by
    show Nat.ofBytes (Nat.toBytes n (x / 256)) * 256 + ((x % 2 ^ 8).toUInt8).toNat = x % 256 ^ (n + 1)
    have hb : ((x % 2 ^ 8).toUInt8).toNat = x % 256 := by simp
    rw [ofBytes_toBytes n, hb, show 256 ^ (n + 1) = 256 * 256 ^ n by ring, Nat.mod_mul]
    omega

theorem u32B_length (x : ℕ) : (u32B x).length = 4 := Nat.toBytes_length 4 x

theorem lenW_u32B (x : ℕ) (hx : x < 2 ^ 32) (rest : List UInt8) : lenW.run (u32B x ++ rest) = some (x, rest) := by
  rw [lenW_run, takeW_eq, take_run]
  simp only [List.length_append, u32B_length, Nat.le_add_right, ↓reduceIte, Option.map_some]
  rw [List.take_left' (u32B_length x), List.drop_left' (u32B_length x), u32B, ofBytes_toBytes,
    Nat.mod_eq_of_lt (by simpa using hx)]

theorem loopW_lenW (ws : List ℕ) (hws : WordsOk ws) :
    ∀ (acc : List ℕ) (rest : List UInt8), (loopW lenW ws.length acc).run (ws.flatMap u32B ++ rest) =
      some (acc ++ ws, rest) := by
  induction ws with
  | nil => intro acc rest; simp [loopW]
  | cons x xs ih =>
    intro acc rest
    simp only [List.length_cons, loopW, StateT.run_bind, List.flatMap_cons, List.append_assoc,
      lenW_u32B x (hws x (by simp)) _, Option.bind_eq_bind, Option.bind_some]
    rw [ih (fun y hy ↦ hws y (by simp [hy])) (acc ++ [x]) rest]
    simp

/-- **`words::<N>`** reads back `N` words. -/
theorem wordsW_u32B (ws : List ℕ) (hws : WordsOk ws) (rest : List UInt8) :
    (wordsW ws.length).run (ws.flatMap u32B ++ rest) = some (ws, rest) := by
  unfold wordsW
  rw [loopW_lenW ws hws [] rest, List.nil_append]

theorem wordsOk_pad {ws : List ℕ} (h : WordsOk ws) (k : ℕ) : WordsOk (ws ++ List.replicate k 0) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · rw [(List.mem_replicate.mp hx).2]
    decide

/-- A record reads back as its words, zero to `size`. -/
theorem wordsW_record (size : ℕ) (ws : List ℕ) (hws : WordsOk ws) (hle : ws.length ≤ size) (rest : List UInt8) :
    (wordsW size).run (recordB size ws ++ rest) = some (ws ++ List.replicate (size - ws.length) 0, rest) := by
  have hl : (ws ++ List.replicate (size - ws.length) 0).length = size := by simp; omega
  rw [recordB, ← wordsW_u32B _ (wordsOk_pad hws _) rest, hl]

/-! ## Instructions -/

theorem opOf_words (op : OffsetInstruction) (h : OpWordsOk op) (k : ℕ) :
    opOf (opWords op ++ List.replicate k 0) = some op := by
  cases op with
  | set o k0 k1 =>
    obtain ⟨-, h0, h1⟩ := h
    simp only [opOf, opWords, u64Words, u64At, List.cons_append, List.nil_append, List.getD_cons_zero,
      List.getD_cons_succ]
    rw [Nat.mod_add_div, Nat.mod_add_div]
  | deref o1 o2 o3 mode => cases mode <;> rfl
  | keccak m0 m1 m2 m3 tail b8 cap out inOdd outOdd outCells =>
    cases inOdd <;> cases outOdd <;> cases outCells <;> rfl
  | _ => rfl

theorem opWords_length (op : OffsetInstruction) : (opWords op).length ≤ 12 := by
  cases op <;> simp [opWords, u64Words]

theorem opRecordW_run (op : OffsetInstruction) (h : OpWordsOk op) (rest : List UInt8) :
    opRecordW.run (recordB 12 (opWords op) ++ rest) = some (op, rest) := by
  simp only [opRecordW, StateT.run_bind, wordsW_record 12 _ h.1 (opWords_length op), Option.bind_eq_bind,
    Option.bind_some, opOf_words op h]
  rfl

theorem loopW_ops (prog : List OffsetInstruction) (hok : ∀ op ∈ prog, OpWordsOk op) :
    ∀ (acc : List OffsetInstruction) (rest : List UInt8),
      (loopW opRecordW prog.length acc).run (prog.flatMap (fun op ↦ recordB 12 (opWords op)) ++ rest) =
        some (acc ++ prog, rest) := by
  induction prog with
  | nil => intro acc rest; simp [loopW]
  | cons op ops ih =>
    intro acc rest
    simp only [List.length_cons, loopW, StateT.run_bind, List.flatMap_cons, List.append_assoc,
      opRecordW_run op (hok op (by simp)) _, Option.bind_eq_bind, Option.bind_some]
    rw [ih (fun o ho ↦ hok o (by simp [ho])) (acc ++ [op]) rest]
    simp

/-! ## Hints -/

theorem stringW_run (s : String) (hs : NameOk s) (rest : List UInt8) :
    (stringW s.length).run (nameB s ++ rest) = some (s, rest) := by
  have hl : (nameB s).length = s.length := by simp [nameB, String.length_toList]
  have hc : ∀ c ∈ s.toList, c.toNat.toUInt8.toNat = c.toNat := fun c hc ↦ by
    have := hs.2 c hc
    simp
    omega
  have hall : (nameB s).all (·.toNat < 128) = true := by
    simp only [nameB, List.all_map, List.all_eq_true, Function.comp_apply, decide_eq_true_eq]
    intro c hcs
    rw [hc c hcs]
    exact hs.2 c hcs
  have hm : (nameB s).map (fun b ↦ Char.ofNat b.toNat) = s.toList := by
    rw [nameB, List.map_map]
    conv_rhs => rw [← List.map_id s.toList]
    refine List.map_congr_left fun c hcs ↦ ?_
    simp only [Function.comp_apply, hc c hcs, Char.ofNat_toNat, id]
  simp only [stringW, StateT.run_bind, takeW_eq, take_run, List.length_append, hl, Nat.le_add_right, ↓reduceIte,
    List.take_left' hl, List.drop_left' hl, Option.bind_eq_bind, Option.bind_some, hall, hm, String.ofList_toList,
    StateT.run_pure]
  rfl

theorem loopW_sizes (sizes : List ℕ) (hok : WordsOk sizes) :
    ∀ (acc : List ℕ) (rest : List UInt8),
      (loopW (do return (← wordsW 1).getD 0 0) sizes.length acc).run (sizes.flatMap u32B ++ rest) =
        some (acc ++ sizes, rest) := by
  induction sizes with
  | nil => intro acc rest; simp [loopW]
  | cons x xs ih =>
    intro acc rest
    have hx : (wordsW 1).run (u32B x ++ (xs.flatMap u32B ++ rest)) = some ([x], xs.flatMap u32B ++ rest) := by
      have := wordsW_u32B [x] (fun y hy ↦ by simp at hy; rw [hy]; exact hok x (by simp)) (xs.flatMap u32B ++ rest)
      simpa using this
    simp only [List.length_cons, loopW, StateT.run_bind, List.flatMap_cons, List.append_assoc, hx,
      Option.bind_eq_bind, Option.bind_some, StateT.run_pure, Option.pure_def, List.getD_cons_zero]
    rw [ih (fun y hy ↦ hok y (by simp [hy])) (acc ++ [x]) rest]
    simp

theorem destOf_words (d : BitsDest) : destOf (destWords d).head! (destWords d)[1]! = some d := by
  cases d <;> rfl

theorem hintW_words (h : HintW) (hh : HintOk h) (k : ℕ) (rest : List UInt8) :
    (hintW ((hintWords h).1 ++ List.replicate k 0)).run ((hintWords h).2 ++ rest) = some (h, rest) := by
  cases h with
  | print cell label =>
    simp only [hintW, hintWords, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, StateT.run_bind,
      stringW_run label hh.2 rest, Option.bind_eq_bind, Option.bind_some]
    rfl
  | hint h =>
    cases h with
    | allocFrames ptr size stop si tail =>
      simp only [hintW, hintWords, u64Words, u64At, List.cons_append, List.nil_append, List.getD_cons_zero,
        List.getD_cons_succ, Nat.mod_add_div, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rfl
    | allocArm ptr sel sizes =>
      simp only [hintW, hintWords, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, StateT.run_bind,
        loopW_sizes sizes hh.2 [] rest, Option.bind_eq_bind, Option.bind_some, List.nil_append]
      rfl
    | witnessStack name base len =>
      simp only [hintW, hintWords, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, StateT.run_bind,
        stringW_run name hh.2 rest, Option.bind_eq_bind, Option.bind_some]
      rfl
    | witnessHeap name ptr lo len =>
      simp only [hintW, hintWords, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, StateT.run_bind,
        stringW_run name hh.2 rest, Option.bind_eq_bind, Option.bind_some]
      rfl
    | log2Ceil bits dst nbits floor => cases bits <;> rfl
    | bitDecompose value bits nbits => cases bits <;> rfl
    | bitDecomposeExp value bits nbits => cases bits <;> rfl
    | digitDecomposeExp value dst nbits ndigits digitBits start startCell =>
      cases dst <;> cases startCell <;> rfl
    | windowsExp value dest pos start width count => cases dest <;> rfl
    | _ => rfl

theorem destWords_length (d : BitsDest) : (destWords d).length = 2 := by
  cases d <;> rfl

theorem hintWords_length (h : HintW) : (hintWords h).1.length ≤ 10 := by
  cases h with
  | print => simp [hintWords]
  | hint h => cases h <;> simp [hintWords, destWords_length, u64Words]

theorem pushHint_last (hs : List (ℕ × List HintW)) (pc : ℕ) (acc : List HintW) (h : HintW) :
    pushHint (hs ++ [(pc, acc)]) pc h = hs ++ [(pc, acc ++ [h])] := by
  simp [pushHint]

theorem pushHint_new (hs : List (ℕ × List HintW)) (pc : ℕ) (h : HintW)
    (hlt : ∀ p ∈ hs.getLast?.map (·.1), p < pc) : pushHint hs pc h = hs ++ [(pc, [h])] := by
  unfold pushHint
  cases hl : hs.getLast? with
  | none => rfl
  | some q =>
    have : q.1 < pc := hlt q.1 (by simp [hl])
    simp only
    rw [ite_eq_right (by omega)]

/-- One hint record. -/
theorem hintsW_step (n k last pc : ℕ) (hs : List (ℕ × List HintW)) (h : HintW) (rest : List UInt8)
    (hlast : last ≤ pc) (hn : pc < n) (hn32 : n ≤ 2 ^ 32) (hh : HintOk h) :
    (hintsW n (k + 1) last hs).run (hintB pc h ++ rest) = (hintsW n k pc (pushHint hs pc h)).run rest := by
  have hw : WordsOk (pc :: (hintWords h).1) := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact hh.1 x hx
  have hl : (pc :: (hintWords h).1).length ≤ 11 := by
    have := hintWords_length h
    simp only [List.length_cons]
    omega
  simp only [hintsW, hintB, StateT.run_bind, List.append_assoc, wordsW_record 11 _ hw hl, Option.bind_eq_bind,
    Option.bind_some, List.cons_append, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero]
  rw [ite_eq_right (by omega), StateT.run_bind, hintW_words h hh _ rest]
  rfl

/-- The rest of a group's hints join its group. -/
theorem hintsW_group (n pc : ℕ) (hn : pc < n) (hn32 : n ≤ 2 ^ 32) :
    ∀ (l : List HintW) (k : ℕ) (hs : List (ℕ × List HintW)) (acc : List HintW) (rest : List UInt8),
      (∀ h ∈ l, HintOk h) →
      (hintsW n (l.length + k) pc (hs ++ [(pc, acc)])).run (l.flatMap (hintB pc) ++ rest) =
        (hintsW n k pc (hs ++ [(pc, acc ++ l)])).run rest
  | [], k, hs, acc, rest, _ => by simp
  | h :: l, k, hs, acc, rest, hok => by
    rw [List.length_cons, show l.length + 1 + k = (l.length + k) + 1 by omega, List.flatMap_cons,
      List.append_assoc, hintsW_step n _ pc pc _ h _ (Nat.le_refl pc) hn hn32 (hok h (by simp)), pushHint_last,
      hintsW_group n pc hn hn32 l k hs (acc ++ [h]) rest (fun x hx ↦ hok x (by simp [hx]))]
    simp

/-- **The hint records read back as their groups.** -/
theorem hintsW_groups (n : ℕ) (hn32 : n ≤ 2 ^ 32) :
    ∀ (G : List (ℕ × List HintW)) (last : ℕ) (hs : List (ℕ × List HintW)) (rest : List UInt8),
      GroupsOk n G → (∀ g ∈ G, last ≤ g.1) → (∀ g ∈ G, ∀ p ∈ hs.getLast?.map (·.1), p < g.1) →
      (hintsW n (hintCount G) last hs).run (hintsB G ++ rest) = some (hs ++ G, rest)
  | [], last, hs, rest, _, _, _ => by simp [hintCount, hintsB, hintsW]
  | (pc, []) :: G, _, _, _, hG, _, _ => absurd rfl hG.2.1
  | (pc, h :: l) :: G, last, hs, rest, hG, hlast, hprev => by
    obtain ⟨hn, -, hok, hinc, hG'⟩ := hG
    have hcount : hintCount ((pc, h :: l) :: G) = (l.length + hintCount G) + 1 := by
      simp only [hintCount, List.map_cons, List.sum_cons, List.length_cons]
      omega
    rw [hcount, show hintsB ((pc, h :: l) :: G) = hintB pc h ++ (l.flatMap (hintB pc) ++ hintsB G) by
        simp [hintsB], List.append_assoc, List.append_assoc,
      hintsW_step n _ last pc hs h _ (hlast (pc, h :: l) (by simp)) hn hn32 (hok h (by simp)),
      pushHint_new hs pc h (hprev (pc, h :: l) (by simp)),
      hintsW_group n pc hn hn32 l _ hs [h] _ (fun x hx ↦ hok x (by simp [hx])),
      hintsW_groups n hn32 G pc _ rest hG' (fun g hg ↦ Nat.le_of_lt (hinc g hg))
        (fun g hg p hp ↦ by simp at hp; rw [← hp]; exact hinc g hg)]
    simp

/-! ## The program -/

theorem sizeOkW_le {n : ℕ} (h : sizeOkW n = true) : n ≤ 2 ^ 30 := by
  simp only [sizeOkW, List.any_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨k, hk, rfl⟩ := h
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- **`Program::from_bytes` reads back `Program::to_bytes`** on an encodable program. -/
theorem fromBytesW_toBytesW (c : CompiledW) (hc : ProgOk c) : fromBytesW (toBytesW c) = some c := by
  have hn := sizeOkW_le hc.size
  have h3 : WordsOk [c.mainFrame, c.prog.length, hintCount c.hints] := by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hc.mainFrame
    · omega
    · exact hc.count
  unfold fromBytesW programW toBytesW
  simp only [StateT.run_bind, List.append_assoc]
  rw [show (3 : ℕ) = [c.mainFrame, c.prog.length, hintCount c.hints].length from rfl, wordsW_u32B _ h3]
  simp only [Option.bind_eq_bind, Option.bind_some, List.getD_cons_zero, List.getD_cons_succ]
  rw [loopW_ops c.prog hc.ops [] _, Option.bind_some, List.nil_append, ← List.append_nil (hintsB c.hints),
    hintsW_groups c.prog.length (by omega) c.hints 0 [] [] hc.groups (fun _ _ ↦ Nat.zero_le _) (by simp)]
  simp [hc.size]

end X86Bridge.Decode

end
