import LeanVM.Semantics.Lemmas

/-!
# Tests: steps, runs, and valid executions

A plain file: each fixture is a proof that peels `run` one step at a time and decides the
step's relation on literal words in the kernel, which needs `E` arithmetic and `DecidableEq E`
to reduce there; they do from a plain file and not from a `module`.
Nothing here evaluates `addressIndex?`: every fetch and read is `LeanIsaProgram.fetch_gpow` or
`MemoryImage.read_gpow` at a literal index, or one of the failure lemmas.

Fixtures, from leanVM's executor tests: `mul_128bit_word` (leanVM `ba214b81de`, the operands the
test's and the product as its executor's `F128` arithmetic computes it, checked against
`crates/primitives/src/field/gf2_64x2.rs`'s reference) as a `ValidExecution`, with
no hinted values; `halts_in_the_final_state` (`crates/lean_vm_core/src/cpu/mod.rs`):
the machine halts in the final state `(g^(N_prog - 1), 1)`, so a `JUMP` in the last slot, reached
in another frame, is a step of a valid execution, and a `SET_CONSTANT` there leaves no valid
execution, whatever the memory and the hinted values. Also a taken `JUMP`; a `DEREF` in `pc` mode;
the rejections of failed reads, a step from the final state, the last slot reached with a wrong
frame pointer, an out-of-range `DEREF` cell, a `JUMP` destination outside `K`. The `KECCAK` step
has its own tests, `Semantics/Keccak.lean`.
-/

namespace LeanVMTests.Semantics.Execution

open LeanVM.Parameters LeanVM.Semantics

/-! ## Helpers: fetch and read at a literal index -/

/-- `LeanIsaProgram.fetch_gpow` at a literal exponent. -/
theorem fetch_lit (prog : LeanIsaProgram) (j : ℕ) (hj : j < 2 ^ prog.logSize := by decide) :
    prog.fetch (addressOfIndex j) = some (prog.instructions ⟨j, hj⟩) :=
  prog.fetch_gpow ⟨j, hj⟩

/-- `LeanIsaProgram.fetch` at the counter `1 = g^0`. -/
theorem fetch_one (prog : LeanIsaProgram) : prog.fetch 1 = some (prog.instructions ⟨0,
    Nat.two_pow_pos _⟩) := by
  simpa using prog.fetch_gpow ⟨0, Nat.two_pow_pos _⟩

/-- `MemoryImage.read_gpow` at a literal exponent. -/
theorem read_lit {κ : ℕ} (L : MemoryImage κ) (j : ℕ) (hκ : κ < 64 := by decide)
    (hj : j < 2 ^ κ := by decide) : L.read (addressOfIndex j) = some (L ⟨j, hj⟩) :=
  MemoryImage.read_gpow hκ L ⟨j, hj⟩

/-- `MemoryImage.read` at the address `1 = g^0`. -/
theorem read_one {κ : ℕ} (L : MemoryImage κ) (hκ : κ < 64 := by decide) :
    L.read 1 = some (L ⟨0, Nat.two_pow_pos _⟩) := by
  simpa using MemoryImage.read_gpow hκ L ⟨0, Nat.two_pow_pos _⟩

/-- `MemoryImage.read` at the address `g = g^1`. -/
theorem read_g {κ : ℕ} (L : MemoryImage κ) (hκ : κ < 64 := by decide)
    (h1 : 1 < 2 ^ κ := by decide) : L.read g = some (L ⟨1, h1⟩) := by
  simpa using MemoryImage.read_gpow hκ L ⟨1, h1⟩

/-- `MemoryImage.read` one past the end of a sixteen-cell memory. -/
theorem read_sixteen (L : MemoryImage 4) : L.read (addressOfIndex 16) = none := by
  rw [MemoryImage.read, gLog?_gpow_eq_none (by decide) (by decide), Option.map_none]

/-- `g · g^i = g^(i+1)`, oriented for `simp`. -/
theorem g_mul_gpow (i : ℕ) : g * addressOfIndex i = addressOfIndex (i + 1) := (gpow_succ i).symm

/-! ## The successor -/

/-- The fall-through successor multiplies by `g`. -/
example : Registers.next ⟨1, 1⟩ = ⟨g, 1⟩ := by simp [Registers.next]

/-- `pc + 1` would not even be injective on a run: `1 + 1 = 0` in `K`. -/
example : (1: K) + 1 = 0 := by decide

/-- Register equality decides in the kernel on a product against a power. -/
example : Registers.next ⟨1, 1⟩ = ⟨addressOfIndex 1, 1⟩ := by decide +kernel

/-! ## Valid executions without `KECCAK` -/

/-- Without `KECCAK`, a run reads no hinted value. -/
theorem run_free_irrel {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ}
    (hk : ∀ i, (prog.instructions i).opcode ≠ .keccak)
    (free free' : Registers K → Vector UInt8 18) : ∀ n r, run prog L free n r = run prog L free' n r
  | 0, _ => rfl
  | n + 1, r => by
    rw [run_succ, run_succ]
    split_ifs
    · rfl
    · have hs : step prog L free r = step prog L free' r := by
        cases hf : prog.fetch r.pc with
        | none => rw [step_eq_none_of_fetch_eq_none hf, step_eq_none_of_fetch_eq_none hf]
        | some ins =>
          rw [step_of_fetch_eq_some hf, step_of_fetch_eq_some hf]
          unfold LeanIsaProgram.fetch at hf
          obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.mp hf
          exact executeWith_free_irrel _ _ _ _ (hk i)
      rw [hs]
      exact bind_congr fun r' ↦ run_free_irrel hk free free' n r'

/-- An execution of a program without `KECCAK` is valid when it holds the public input, its run
with no hinted values reaches the final state, and its hinted values are at most `2^30` entries,
whatever they are: no step reads them. -/
theorem valid_of_noKeccak {prog : LeanIsaProgram} {input : PublicInput} {e : Execution prog}
    (hk : ∀ i, (prog.instructions i).opcode ≠ .keccak) (hb : HoldsPublicInput input e)
    (hr : run prog e.memory noHint e.stepCount Registers.initial = some (Registers.final prog))
    (hl : e.keccakFree.length ≤ 2 ^ 30) : ValidExecution prog input e :=
  ⟨hb, (run_free_irrel hk _ _ _ _).trans hr, hl⟩

/-! ## `mul_128bit_word` (leanVM `ba214b81de`) -/

-- The operands and product of the executor test `mul_128bit_word`.
def mulX : E := E.ofLimbs (K.ofBits 0x0123456789abcdef) (K.ofBits 0xfeedfacedeadbeef)
def mulY : E := E.ofLimbs (K.ofBits 0x9999aaaabbbbcccc) (K.ofBits 0x13579bdf2468ace0)
def mulXY : E := E.ofLimbs (K.ofBits 0x1b4ac62c35ac2ecc) (K.ofBits 0x421e3037aaa197d0)

/-- CompPoly's product of the two words is the executor's. -/
example : mulX * mulY = mulXY := by decide +kernel

/-- The bytecode: two `SET_CONSTANT`s, the `MUL_NATIVE`, and the never-executed last slot. -/
def mulProg : LeanIsaProgram :=
  ⟨2, by decide, ![.setConstant (addressOfIndex 2) mulX, .setConstant (addressOfIndex 3) mulY,
    .mulNative (addressOfIndex 2) (addressOfIndex 3) (addressOfIndex 4), .xor 1 1 1]⟩

/-- The public input `[w(1), w(2)]`. -/
def mulInput : PublicInput := ⟨![1, 0, K.ofBits 2, 0]⟩

/-- The image the executor commits, at the smallest size: the public words, the operands, the
product, and zero elsewhere. -/
def mulImage : MemoryImage 16 := fun i ↦
  match (i : ℕ) with
  | 0 => mulInput.word0
  | 1 => mulInput.word1
  | 2 => mulX
  | 3 => mulY
  | 4 => mulXY
  | _ => 0

/-- Three instructions execute before the final state. -/
def mulTrace : Execution mulProg := ⟨16, mulImage, 3, []⟩

theorem mul_step0 : step mulProg mulImage noHint ⟨1, 1⟩ = some ⟨addressOfIndex 1, 1⟩ := by
  rw [step_of_fetch_eq_some (r := ⟨1, 1⟩) (fetch_one mulProg)]
  show execute mulImage noHint ⟨1, 1⟩ (.setConstant (addressOfIndex 2) mulX) = _
  simp only [execute, executeWith, one_mul, read_lit mulImage 2]
  decide +kernel

theorem mul_step1 : step mulProg mulImage noHint ⟨addressOfIndex 1, 1⟩ = some ⟨addressOfIndex 2, 1⟩ := by
  rw [step_of_fetch_eq_some (r := ⟨addressOfIndex 1, 1⟩) (fetch_lit mulProg 1)]
  show execute mulImage noHint ⟨addressOfIndex 1, 1⟩ (.setConstant (addressOfIndex 3) mulY) = _
  simp only [execute, executeWith, one_mul, read_lit mulImage 3]
  decide +kernel

theorem mul_step2 : step mulProg mulImage noHint ⟨addressOfIndex 2, 1⟩ = some ⟨addressOfIndex 3, 1⟩ := by
  rw [step_of_fetch_eq_some (r := ⟨addressOfIndex 2, 1⟩) (fetch_lit mulProg 2)]
  show execute mulImage noHint ⟨addressOfIndex 2, 1⟩ (.mulNative (addressOfIndex 2) (addressOfIndex 3)
      (addressOfIndex 4)) = _
  simp only [execute, executeWith, one_mul, read_lit mulImage 2, read_lit mulImage 3, read_lit mulImage 4]
  decide +kernel

/-- The run: three steps from `(1, 1)`, halting in the final state `(g^3, 1)`. -/
theorem mul_run : run mulProg mulImage noHint 3 Registers.initial = some (Registers.final mulProg) := by
  show run mulProg mulImage noHint 3 ⟨1, 1⟩ = some ⟨addressOfIndex 3, 1⟩
  simp (disch := decide +kernel) only [run_succ_of_ne, mul_step0, mul_step1, mul_step2,
    Option.bind_eq_bind, Option.bind_some, run_zero]

/-- The two public words are in place, whatever the program and the step count. -/
theorem mulImage_boundary {prog : LeanIsaProgram} (steps : ℕ) :
    HoldsPublicInput mulInput (⟨16, mulImage, steps, []⟩ : Execution prog) := by
  refine ⟨(by decide : minLogMem ≤ 16), (by decide : 16 ≤ maxLogMem), ?_, ?_⟩
  · show mulImage.read (addressOfIndex 0) = some (mulImage ⟨0, by decide⟩)
    exact read_lit mulImage 0
  · show mulImage.read (addressOfIndex 1) = some (mulImage ⟨1, by decide⟩)
    exact read_lit mulImage 1

/-- `mul_128bit_word` is a valid execution. -/
example : ValidExecution mulProg mulInput mulTrace :=
  valid_of_noKeccak (by decide) (mulImage_boundary 3) mul_run (Nat.zero_le _)

/-- Its register sequence has four states. -/
example : mulTrace.regs.length = 4 :=
  Execution.regs_length ((run_free_irrel (by decide) _ _ _ _).trans mul_run)

/-- A fourth step is refused: the machine halts in the final state. -/
example : run mulProg mulImage noHint 4 Registers.initial = none := by
  rw [show 4 = 3 + 1 by rfl, run_add, mul_run, Option.bind_eq_bind, Option.bind_some]
  exact run_succ_of_eq (r := Registers.final mulProg) rfl 0

/-! ## `N_prog = 1`: the empty execution -/

/-- One slot, the last. -/
def oneProg : LeanIsaProgram := ⟨0, by decide, ![.xor 1 1 1]⟩

/-- Zero steps from `(1, 1)` reach `(g^0, 1)`, so the program has a valid execution... -/
example : ValidExecution oneProg mulInput ⟨16, mulImage, 0, []⟩ :=
  valid_of_noKeccak (by decide) (mulImage_boundary 0) (by rw [run_zero]; decide +kernel)
    (Nat.zero_le _)

/-- ...and its one slot is not executed, whatever it holds: the initial state is the final one. -/
example : run oneProg mulImage noHint 1 Registers.initial = none := run_succ_of_eq (by decide +kernel) 0

/-- The same with a `JUMP` in that slot. -/
def oneJumpProg : LeanIsaProgram := ⟨0, by decide, ![.jump 0 0 0]⟩

example : ValidExecution oneJumpProg mulInput ⟨16, mulImage, 0, []⟩ :=
  valid_of_noKeccak (by decide) (mulImage_boundary 0) (by rw [run_zero]; decide +kernel)
    (Nat.zero_le _)
example : run oneJumpProg mulImage noHint 1 Registers.initial = none :=
  run_succ_of_eq (by decide +kernel) 0

/-! ## Control flow: `JUMP` and `DEREF` on a sixteen-cell image -/

/-- Sixteen cells. `JUMP` reads `c, d, f` at `2, 3, 4` (all in `K`), or `c = 0` at `12` and
`d = y ∉ K` at `13`; `DEREF` reads the pointer `g^7` at `5`, its local cell at `6`, and the
target `g² · pc` at `7`; the `JUMP` to the last slot reads `g` at `14`. -/
def ctlImage : MemoryImage 4 := fun i ↦
  match (i : ℕ) with
  | 2 => E.ofLimbs 1 0
  | 3 => E.ofLimbs (addressOfIndex 3) 0
  | 4 => E.ofLimbs (addressOfIndex 5) 0
  | 5 => E.ofLimbs (addressOfIndex 7) 0
  | 6 => E.ofLimbs (K.ofBits 9) (K.ofBits 9)
  | 7 => E.ofLimbs (addressOfIndex 2) 0
  | 13 => E.ofLimbs 0 1
  | 14 => E.ofLimbs g 0
  | _ => 0

/-- A two-slot program: the instruction under test, then the last slot. -/
def oneStep (i : LeanIsaInstruction) : LeanIsaProgram := ⟨1, by decide, ![i, .xor 1 1 1]⟩

/-- A taken `JUMP`: `c = 1 ≠ 0`, so the registers become `(d, f) = (g^3, g^5)`. -/
example : step (oneStep (.jump (addressOfIndex 2) (addressOfIndex 3) (addressOfIndex 4))) ctlImage noHint
    ⟨1, 1⟩ =
    some ⟨addressOfIndex 3, addressOfIndex 5⟩ := by
  rw [step_of_fetch_eq_some (r := ⟨1, 1⟩) (fetch_one _)]
  show execute ctlImage noHint ⟨1, 1⟩ (.jump (addressOfIndex 2) (addressOfIndex 3) (addressOfIndex 4)) = _
  simp only [execute, executeWith, one_mul, read_lit ctlImage 2, read_lit ctlImage 3, read_lit ctlImage 4]
  decide +kernel

/-- A `JUMP` not taken: `c = 0`, so it falls through to `(g, 1)`. -/
example : step (oneStep (.jump (addressOfIndex 12) (addressOfIndex 3) (addressOfIndex 4))) ctlImage noHint
    ⟨1, 1⟩ = some ⟨g, 1⟩ := by
  rw [step_of_fetch_eq_some (r := ⟨1, 1⟩) (fetch_one _)]
  show execute ctlImage noHint ⟨1, 1⟩ (.jump (addressOfIndex 12) (addressOfIndex 3) (addressOfIndex 4)) = _
  simp only [execute, executeWith, one_mul, read_lit ctlImage 12, read_lit ctlImage 3, read_lit ctlImage 4]
  decide +kernel

/-- The same `JUMP` with `d = y ∉ K` is invalid although it is not taken. -/
example : step (oneStep (.jump (addressOfIndex 12) (addressOfIndex 13) (addressOfIndex 4))) ctlImage noHint
    ⟨1, 1⟩ = none := by
  rw [step_of_fetch_eq_some (r := ⟨1, 1⟩) (fetch_one _)]
  show execute ctlImage noHint ⟨1, 1⟩ (.jump (addressOfIndex 12) (addressOfIndex 13) (addressOfIndex
      4)) = _
  simp only [execute, executeWith, one_mul, read_lit ctlImage 12, read_lit ctlImage 13, read_lit ctlImage 4]
  decide +kernel

/-- A taken branch also rejects a destination outside `K`. -/
example : step (oneStep (.jump (addressOfIndex 2) (addressOfIndex 13) (addressOfIndex 4))) ctlImage noHint
    ⟨1, 1⟩ = none := by
  rw [step_of_fetch_eq_some (r := ⟨1, 1⟩) (fetch_one _)]
  show execute ctlImage noHint ⟨1, 1⟩ (.jump (addressOfIndex 2) (addressOfIndex 13) (addressOfIndex 4)) = _
  simp only [execute, executeWith, one_mul, read_lit ctlImage 2, read_lit ctlImage 13, read_lit ctlImage 4]
  decide +kernel

/-- The pointer cell holds the address `g^7`. -/
theorem ctl_pointer : (ctlImage ⟨5, by decide⟩).limb 0 = addressOfIndex 7 := by decide +kernel

/-- A `DEREF` in `pc` mode at `pc = 1`: the pointer `g^7` is in `K`, the local cell is read,
and `mem[g^7 · 1] = g² · 1`. The kernel decides an `E` equality only against a word in
`E.ofLimbs` form, so the `DEREF` source is put in that form first
(`ofK_eq_ofLimbs`). -/
example : step (oneStep (.deref (addressOfIndex 5) 1 (addressOfIndex 6) .pc)) ctlImage noHint ⟨1, 1⟩ = some
    ⟨g, 1⟩ := by
  rw [step_of_fetch_eq_some (r := ⟨1, 1⟩) (fetch_one _)]
  show execute ctlImage noHint ⟨1, 1⟩ (.deref (addressOfIndex 5) 1 (addressOfIndex 6) .pc) = _
  simp only [execute, executeWith, one_mul, mul_one, read_lit ctlImage 5, Option.bind_eq_bind,
    Option.bind_some, ctl_pointer, read_lit ctlImage 6, read_lit ctlImage 7, derefSource,
    ofK_eq_ofLimbs]
  decide +kernel

/-- Change only the target cell so the same pointer and local reads exercise `cell` mode. -/
def derefCellImage : MemoryImage 4 := fun i ↦
  if i.val = 7 then ctlImage ⟨6, by decide⟩ else ctlImage i

theorem derefCell_pointer : (derefCellImage ⟨5, by decide⟩).limb 0 = addressOfIndex 7 :=
  by decide +kernel

/-- `cell` mode copies the local cell value to the pointed-to target. -/
example : step (oneStep (.deref (addressOfIndex 5) 1 (addressOfIndex 6) .cell)) derefCellImage noHint
    ⟨1, 1⟩ =
    some ⟨g, 1⟩ := by
  rw [step_of_fetch_eq_some (r := ⟨1, 1⟩) (fetch_one _)]
  show execute derefCellImage noHint ⟨1, 1⟩ (.deref (addressOfIndex 5) 1 (addressOfIndex 6) .cell) = _
  simp only [execute, executeWith, one_mul, mul_one, read_lit derefCellImage 5,
    Option.bind_eq_bind, Option.bind_some, derefCell_pointer, read_lit derefCellImage 6,
    read_lit derefCellImage 7, derefSource]
  decide +kernel

/-- Change the target to the frame pointer embedded in `E`; the local cell is still read. -/
def derefFpImage : MemoryImage 4 := fun i ↦
  if i.val = 7 then E.ofLimbs 1 0 else ctlImage i

theorem derefFp_pointer : (derefFpImage ⟨5, by decide⟩).limb 0 = addressOfIndex 7 :=
  by decide +kernel

/-- `fp` mode stores the current frame pointer at the target. -/
example : step (oneStep (.deref (addressOfIndex 5) 1 (addressOfIndex 6) .fp)) derefFpImage noHint ⟨1, 1⟩ =
    some ⟨g, 1⟩ := by
  rw [step_of_fetch_eq_some (r := ⟨1, 1⟩) (fetch_one _)]
  show execute derefFpImage noHint ⟨1, 1⟩ (.deref (addressOfIndex 5) 1 (addressOfIndex 6) .fp) = _
  simp only [execute, executeWith, one_mul, mul_one, read_lit derefFpImage 5,
    Option.bind_eq_bind, Option.bind_some, derefFp_pointer, read_lit derefFpImage 6,
    read_lit derefFpImage 7, derefSource, ofK_eq_ofLimbs]
  decide +kernel

/-- The same image cannot satisfy `cell` mode: its target differs from the local cell. -/
example : step (oneStep (.deref (addressOfIndex 5) 1 (addressOfIndex 6) .cell)) ctlImage noHint ⟨1, 1⟩ =
    none := by
  rw [step_of_fetch_eq_some (r := ⟨1, 1⟩) (fetch_one _)]
  show execute ctlImage noHint ⟨1, 1⟩ (.deref (addressOfIndex 5) 1 (addressOfIndex 6) .cell) = none
  simp only [execute, executeWith, one_mul, mul_one, read_lit ctlImage 5, Option.bind_eq_bind,
    Option.bind_some, ctl_pointer, read_lit ctlImage 6, read_lit ctlImage 7, derefSource]
  decide +kernel

/-- The same target also differs from the frame pointer required by `fp` mode. -/
example : step (oneStep (.deref (addressOfIndex 5) 1 (addressOfIndex 6) .fp)) ctlImage noHint ⟨1, 1⟩ =
    none := by
  rw [step_of_fetch_eq_some (r := ⟨1, 1⟩) (fetch_one _)]
  show execute ctlImage noHint ⟨1, 1⟩ (.deref (addressOfIndex 5) 1 (addressOfIndex 6) .fp) = none
  simp only [execute, executeWith, one_mul, mul_one, read_lit ctlImage 5, Option.bind_eq_bind,
    Option.bind_some, ctl_pointer, read_lit ctlImage 6, read_lit ctlImage 7,
    derefSource, ofK_eq_ofLimbs]
  decide +kernel

/-- Every mode rejects a pointer whose upper limbs are nonzero, before using it as an address. -/
def nonKPointerImage : MemoryImage 4 := fun i ↦
  if i.val = 5 then E.ofLimbs (addressOfIndex 7) 1 else ctlImage i

example : step (oneStep (.deref (addressOfIndex 5) 1 (addressOfIndex 6) .cell)) nonKPointerImage noHint
    ⟨1, 1⟩ =
    none := by
  rw [step_of_fetch_eq_some (r := ⟨1, 1⟩) (fetch_one _)]
  show execute nonKPointerImage noHint ⟨1, 1⟩ (.deref (addressOfIndex 5) 1 (addressOfIndex 6) .cell) = none
  simp only [execute, executeWith, one_mul, read_lit nonKPointerImage 5, Option.bind_eq_bind,
    Option.bind_some]
  decide +kernel

/-- The same `DEREF` with its local cell `g^16` out of range is invalid, although `pc` mode
ignores the cell's value. -/
example : step (oneStep (.deref (addressOfIndex 5) 1 (addressOfIndex 16) .pc)) ctlImage noHint ⟨1, 1⟩ =
    none := by
  rw [step_of_fetch_eq_some (r := ⟨1, 1⟩) (fetch_one _)]
  show execute ctlImage noHint ⟨1, 1⟩ (.deref (addressOfIndex 5) 1 (addressOfIndex 16) .pc) = _
  simp only [execute, executeWith, one_mul, mul_one, read_lit ctlImage 5, Option.bind_eq_bind,
    Option.bind_some, Option.bind_none, read_sixteen]
  decide +kernel

/-! ## Failed reads -/

/-- An operand past the end of memory reads nothing. -/
example : step (oneStep (.xor (addressOfIndex 16) (addressOfIndex 2) (addressOfIndex 3))) ctlImage noHint
    ⟨1, 1⟩ = none := by
  rw [step_of_fetch_eq_some (r := ⟨1, 1⟩) (fetch_one _)]
  show execute ctlImage noHint ⟨1, 1⟩ (.xor (addressOfIndex 16) (addressOfIndex 2) (addressOfIndex 3)) = _
  simp only [execute, executeWith, one_mul, read_sixteen, Option.bind_eq_bind, Option.bind_none]

/-- The operand `0` names no cell. -/
example : step (oneStep (.xor 0 (addressOfIndex 2) (addressOfIndex 3))) ctlImage noHint ⟨1, 1⟩ = none := by
  rw [step_of_fetch_eq_some (r := ⟨1, 1⟩) (fetch_one _)]
  show execute ctlImage noHint ⟨1, 1⟩ (.xor 0 (addressOfIndex 2) (addressOfIndex 3)) = _
  simp only [execute, executeWith, mul_zero, MemoryImage.read_zero, Option.bind_eq_bind, Option.bind_none]

/-- A counter past the bytecode fetches nothing. -/
example : step (oneStep (.xor 1 1 1)) ctlImage noHint ⟨addressOfIndex 2, 1⟩ = none :=
  step_eq_none_of_fetch_eq_none (by
    show (oneStep (.xor 1 1 1)).fetch (addressOfIndex 2) = none
    rw [LeanIsaProgram.fetch, gLog?_gpow_eq_none (by decide) (by decide), Option.map_none])

/-! ## The final frame pointer -/

/-- A `JUMP` to the last slot `g` with `fp ← g`. -/
def haltProg : LeanIsaProgram := oneStep (.jump (addressOfIndex 2) (addressOfIndex 14)
    (addressOfIndex 14))

theorem halt_step : step haltProg ctlImage noHint Registers.initial = some ⟨g, g⟩ := by
  rw [step_of_fetch_eq_some (r := Registers.initial) (fetch_one _)]
  show execute ctlImage noHint ⟨1, 1⟩ (.jump (addressOfIndex 2) (addressOfIndex 14) (addressOfIndex
      14)) = _
  simp only [execute, executeWith, one_mul, read_lit ctlImage 2, read_lit ctlImage 14]
  decide +kernel

/-- The last slot in the frame `g` is not the final state `(g, 1)`. -/
theorem halt_ne_final : (⟨g, g⟩ : Registers K) ≠ Registers.final haltProg := by decide +kernel

/-- There the `XOR` executes (cell `g`, the word `0`, is `0 + 0`) and falls through to `g^2`. -/
theorem halt_last : step haltProg ctlImage noHint ⟨g, g⟩ = some ⟨addressOfIndex 2, g⟩ := by
  have hf := haltProg.fetch_gpow ⟨1, by decide⟩
  simp only [addressOfIndex, pow_one] at hf
  rw [step_of_fetch_eq_some (r := ⟨g, g⟩) hf]
  show execute ctlImage noHint ⟨g, g⟩ (.xor 1 1 1) = _
  simp only [execute, executeWith, mul_one, read_g ctlImage]
  decide +kernel

/-- `g^2` is no slot of a two-slot program: the run fails there. -/
theorem halt_past : step haltProg ctlImage noHint ⟨addressOfIndex 2, g⟩ = none :=
  step_eq_none_of_fetch_eq_none (by
    show haltProg.fetch (addressOfIndex 2) = none
    rw [LeanIsaProgram.fetch, gLog?_gpow_eq_none (by decide) (by decide), Option.map_none])

/-- The run reaches the last slot after one step with `fp = g`, which is not the final state;
it steps on to `(g^2, g)` and fails there, so no number of steps reaches `(g, 1)`: no trace over
this image is a valid execution. -/
example : ∀ n, run haltProg ctlImage noHint n Registers.initial ≠ some (Registers.final haltProg) := by
  intro n
  match n with
  | 0 => rw [run_zero]; decide +kernel
  | 1 =>
    rw [run_succ_of_ne (prog := haltProg) (r := Registers.initial) (by decide +kernel) 0, halt_step]
    decide +kernel
  | 2 =>
    rw [show (2 : ℕ) = 1 + 1 from rfl, run_succ_of_ne (prog := haltProg) (r := Registers.initial) (by decide +kernel) 1, halt_step,
      Option.bind_eq_bind, Option.bind_some, run_succ_of_ne_final halt_ne_final 0, halt_last,
      Option.bind_eq_bind, Option.bind_some, run_zero]
    decide +kernel
  | n + 3 =>
    rw [show n + 3 = n + 2 + 1 from rfl, run_succ_of_ne (prog := haltProg) (r := Registers.initial) (by decide +kernel) (n + 2),
      halt_step, Option.bind_eq_bind, Option.bind_some, run_succ_of_ne_final halt_ne_final (n + 1),
      halt_last, Option.bind_eq_bind, Option.bind_some,
      run_succ_of_ne (prog := haltProg) (r := ⟨addressOfIndex 2, g⟩)
          (by decide +kernel) n, halt_past]
    exact fun h ↦ Option.some_ne_none _ h.symm

/-! ## `halts_in_the_final_state` (`cpu/mod.rs`)

The machine halts in the final state `(g^7, 1)`, not at the last slot: leanVM's eight-slot program
sets cell `2` to `1`, cell `3` to `g^7` and cell `4` to `g`, jumps to `(g^7, g)`, the last slot in
the frame `g`, and executes the instruction there like any other. With a `JUMP` there (reading
cells `2`, `3`, `2` in that frame) it lands in the final state: a valid execution of five steps,
three `SET_CONSTANT`s and two `JUMP`s (leanVM's row counts), which leanVM proves and its verifier
accepts. With a
`SET_CONSTANT` there it falls through to `g^8`, no slot: no valid execution, whatever the
memory and whatever the hinted values. -/

/-- The words `1`, `g^7` (the last slot's counter) and `g` (a frame pointer other than
`main`'s). -/
def wOne : E := E.ofLimbs 1 0
def wLast : E := E.ofLimbs (addressOfIndex 7) 0
def wFp : E := E.ofLimbs g 0

/-- leanVM's program with `last` in its last slot. -/
def finalProg (last : LeanIsaInstruction) : LeanIsaProgram :=
  ⟨3, by decide, ![.setConstant (addressOfIndex 2) wOne, .setConstant (addressOfIndex 3) wLast,
    .setConstant (addressOfIndex 4) wFp, .jump (addressOfIndex 2) (addressOfIndex 3) (addressOfIndex
        4), .xor 1 1 1, .xor 1 1 1,
    .xor 1 1 1, last]⟩

/-- The last slot a `JUMP`: in the frame `g` it reads cells `2`, `3`, `2`. -/
abbrev jumpLast : LeanIsaProgram := finalProg (.jump (addressOfIndex 1) (addressOfIndex 2)
    (addressOfIndex 1))

/-- The last slot a `SET_CONSTANT` of cell `5` of its frame. -/
abbrev setLast : LeanIsaProgram := finalProg (.setConstant (addressOfIndex 5) wOne)

/-- The public input `[w(7), w(11)]`. -/
def finalInput : PublicInput := ⟨![K.ofBits 7, 0, K.ofBits 11, 0]⟩

/-- The memory leanVM's executor writes: the public words and the three cells set. -/
def finalImage : MemoryImage 16 := fun i ↦
  match (i : ℕ) with
  | 0 => finalInput.word0
  | 1 => finalInput.word1
  | 2 => wOne
  | 3 => wLast
  | 4 => wFp
  | _ => 0

theorem final_step0 (last : LeanIsaInstruction) :
    step (finalProg last) finalImage noHint Registers.initial = some ⟨addressOfIndex 1, 1⟩ := by
  rw [step_of_fetch_eq_some (r := Registers.initial) (fetch_one _)]
  show execute finalImage noHint ⟨1, 1⟩ (.setConstant (addressOfIndex 2) wOne) = _
  simp only [execute, executeWith, one_mul, read_lit finalImage 2]
  decide +kernel

theorem final_step1 (last : LeanIsaInstruction) :
    step (finalProg last) finalImage noHint ⟨addressOfIndex 1, 1⟩ = some ⟨addressOfIndex 2, 1⟩ := by
  rw [step_of_fetch_eq_some (r := ⟨addressOfIndex 1, 1⟩) (fetch_lit (finalProg last) 1 (show _ < 2 ^ 3 by decide))]
  show execute finalImage noHint ⟨addressOfIndex 1, 1⟩ (.setConstant (addressOfIndex 3) wLast) = _
  simp only [execute, executeWith, one_mul, read_lit finalImage 3]
  decide +kernel

theorem final_step2 (last : LeanIsaInstruction) :
    step (finalProg last) finalImage noHint ⟨addressOfIndex 2, 1⟩ = some ⟨addressOfIndex 3, 1⟩ := by
  rw [step_of_fetch_eq_some (r := ⟨addressOfIndex 2, 1⟩) (fetch_lit (finalProg last) 2 (show _ < 2 ^ 3 by decide))]
  show execute finalImage noHint ⟨addressOfIndex 2, 1⟩ (.setConstant (addressOfIndex 4) wFp) = _
  simp only [execute, executeWith, one_mul, read_lit finalImage 4]
  decide +kernel

/-- The `JUMP` to the last slot in the frame `g`. -/
theorem final_step3 (last : LeanIsaInstruction) :
    step (finalProg last) finalImage noHint ⟨addressOfIndex 3, 1⟩ = some ⟨addressOfIndex 7, g⟩ := by
  rw [step_of_fetch_eq_some (r := ⟨addressOfIndex 3, 1⟩) (fetch_lit (finalProg last) 3 (show _ < 2 ^ 3 by decide))]
  show execute finalImage noHint ⟨addressOfIndex 3, 1⟩ (.jump (addressOfIndex 2) (addressOfIndex 3)
      (addressOfIndex 4)) = _
  simp only [execute, executeWith, one_mul, read_lit finalImage 2, read_lit finalImage 3,
    read_lit finalImage 4]
  decide +kernel

/-- The `JUMP` in the last slot, in the frame `g`, lands in the final state. -/
theorem jumpLast_step4 : step jumpLast finalImage noHint ⟨addressOfIndex 7, g⟩ = some (Registers.final jumpLast) := by
  rw [step_of_fetch_eq_some (r := ⟨addressOfIndex 7, g⟩) (fetch_lit jumpLast 7)]
  show execute finalImage noHint ⟨addressOfIndex 7, g⟩ (.jump (addressOfIndex 1) (addressOfIndex 2)
      (addressOfIndex 1)) = some ⟨addressOfIndex 7, 1⟩
  simp only [execute, executeWith, g_mul_gpow, read_lit finalImage 2, read_lit finalImage 3]
  decide +kernel

/-- The final state of the program is `(g^7, 1)`. -/
theorem final_eq (last : LeanIsaInstruction) : Registers.final (finalProg last) = ⟨addressOfIndex 7,
    1⟩ := rfl

/-- The last slot in the frame `g` is not the final state. -/
theorem lastInG_ne_final (last : LeanIsaInstruction) : (⟨addressOfIndex 7, g⟩ : Registers K) ≠ Registers.final (finalProg last) := by
  rw [final_eq]
  decide +kernel

/-- Nor is the initial state. -/
theorem initial_ne_final (last : LeanIsaInstruction) : Registers.initial ≠ Registers.final
    (finalProg last) := by
  rw [final_eq]
  decide +kernel

/-- Nor is any state of `main`'s frame before the last slot. -/
theorem main_ne_final (last : LeanIsaInstruction) (j : ℕ) (hj : j < 7) :
    (⟨addressOfIndex j, 1⟩ : Registers K) ≠ Registers.final (finalProg last) := by
  rw [final_eq]
  interval_cases j <;> decide +kernel

/-- **The run halts in the final state after five steps**, the last slot's `JUMP` among them. -/
theorem jumpLast_run : run jumpLast finalImage noHint 5 Registers.initial = some (Registers.final jumpLast) := by
  simp (disch := decide +kernel) only [run_succ_of_ne, final_step0, final_step1, final_step2,
    final_step3, Option.bind_eq_bind, Option.bind_some]
  rw [run_succ_of_ne_final (lastInG_ne_final (.jump (addressOfIndex 1) (addressOfIndex 2) (addressOfIndex 1))), jumpLast_step4, Option.bind_eq_bind,
    Option.bind_some, run_zero]

/-- **`halts_in_the_final_state` is a valid execution.** -/
theorem jumpLast_valid : ValidExecution jumpLast finalInput ⟨16, finalImage, 5, []⟩ := by
  refine valid_of_noKeccak (by decide)
    ⟨(by decide : minLogMem ≤ 16), (by decide : 16 ≤ maxLogMem), ?_, ?_⟩ jumpLast_run
    (Nat.zero_le _)
  · show finalImage.read (addressOfIndex 0) = some (finalImage ⟨0, by decide⟩)
    exact read_lit finalImage 0
  · show finalImage.read (addressOfIndex 1) = some (finalImage ⟨1, by decide⟩)
    exact read_lit finalImage 1

/-! The `SET_CONSTANT` in the last slot: no valid execution, whatever the memory. -/

/-- A step through a `SET_CONSTANT` that succeeds falls through, and the cell holds the
constant. -/
theorem set_step {κ : ℕ} {L : MemoryImage κ} {free : Registers K → Vector UInt8 18}
    {r r' : Registers K} {o : K} {k : E} (h : execute L free r (.setConstant o k) = some r') : L.read (r.fp * o) = some k ∧ r' = r.next := by
  simp only [execute, executeWith, Option.bind_eq_bind] at h
  cases hv : L.read (r.fp * o) with
  | none => rw [hv] at h; cases h
  | some v =>
    rw [hv] at h
    by_cases hk : v = k
    · subst hk
      refine ⟨rfl, ?_⟩
      simpa [guard, eq_comm] using h
    · simp [guard, hk] at h

/-- From the last slot in the frame `g`, the `SET_CONSTANT` falls through to `g^8`, no slot: no
number of steps reaches the final state, whatever the memory and the hinted values. -/
theorem setLast_from_last {κ : ℕ} (L : MemoryImage κ) (free : Registers K → Vector UInt8 18) :
    ∀ n, run setLast L free n ⟨addressOfIndex 7, g⟩ ≠ some (Registers.final setLast)
  | 0 => by
    rw [run_zero]
    exact fun h ↦ lastInG_ne_final (.setConstant (addressOfIndex 5) wOne) (Option.some.inj h)
  | n + 1 => by
    intro h
    rw [run_succ_of_ne_final (lastInG_ne_final (.setConstant (addressOfIndex 5) wOne)),
      step_of_fetch_eq_some (r := ⟨addressOfIndex 7, g⟩) (fetch_lit setLast 7)] at h
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨-, rfl⟩ := set_step (r := ⟨addressOfIndex 7, g⟩) hr
    have h8 : Registers.next ⟨addressOfIndex 7, g⟩ = ⟨addressOfIndex 8, g⟩ := by decide +kernel
    rw [h8] at h
    cases n with
    | zero =>
      rw [run_zero] at h
      exact absurd (Option.some.inj h) (by rw [final_eq]; decide +kernel)
    | succ n =>
      rw [run_succ_of_ne (prog := setLast) (r := ⟨addressOfIndex 8, g⟩)
          (by show addressOfIndex 8 ≠ addressOfIndex 7; decide +kernel),
        step_eq_none_of_fetch_eq_none (by
          show setLast.fetch (addressOfIndex 8) = none
          rw [LeanIsaProgram.fetch, gLog?_gpow_eq_none
              (by decide) (by decide), Option.map_none])] at h
      cases h

/-- **With a `SET_CONSTANT` in the last slot there is no valid execution**, on any memory and with
any hinted values: the
first three steps fix cells `2`, `3`, `4`, the `JUMP` then goes to the last slot in the frame `g`,
and from there no run reaches the final state; no state before it is the final state. -/
theorem setLast_no_run {κ : ℕ} (L : MemoryImage κ) (free : Registers K → Vector UInt8 18) (n : ℕ) :
    run setLast L free n Registers.initial ≠ some (Registers.final setLast) := by
  intro h
  have hne := main_ne_final (.setConstant (addressOfIndex 5) wOne)
  -- step 0
  rcases n with _ | n
  · exact initial_ne_final _ (Option.some.inj h)
  rw [run_succ_of_ne_final (initial_ne_final (.setConstant (addressOfIndex 5) wOne)),
    step_of_fetch_eq_some (r := Registers.initial) (fetch_one setLast)] at h
  obtain ⟨r1, he, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨h2, rfl⟩ := set_step (r := Registers.initial) he
  have e1 : Registers.next Registers.initial = ⟨addressOfIndex 1, 1⟩ := by decide +kernel
  rw [e1] at h
  -- step 1
  rcases n with _ | n
  · exact hne 1 (by decide) (Option.some.inj h)
  rw [run_succ_of_ne_final (hne 1 (by decide)),
    step_of_fetch_eq_some (r := ⟨addressOfIndex 1, 1⟩) (fetch_lit setLast 1)] at h
  obtain ⟨r2, he, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨h3, rfl⟩ := set_step (r := ⟨addressOfIndex 1, 1⟩) he
  have e2 : Registers.next ⟨addressOfIndex 1, 1⟩ = ⟨addressOfIndex 2, 1⟩ := by decide +kernel
  rw [e2] at h
  -- step 2
  rcases n with _ | n
  · exact hne 2 (by decide) (Option.some.inj h)
  rw [run_succ_of_ne_final (hne 2 (by decide)),
    step_of_fetch_eq_some (r := ⟨addressOfIndex 2, 1⟩) (fetch_lit setLast 2)] at h
  obtain ⟨r3, he, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨h4, rfl⟩ := set_step (r := ⟨addressOfIndex 2, 1⟩) he
  have e3 : Registers.next ⟨addressOfIndex 2, 1⟩ = ⟨addressOfIndex 3, 1⟩ := by decide +kernel
  rw [e3] at h
  -- step 3, the `JUMP`, on the cells the `SET_CONSTANT`s fixed
  rcases n with _ | n
  · exact hne 3 (by decide) (Option.some.inj h)
  rw [run_succ_of_ne_final (hne 3 (by decide)),
    step_of_fetch_eq_some (r := ⟨addressOfIndex 3, 1⟩) (fetch_lit setLast 3)] at h
  obtain ⟨r4, he, h⟩ := Option.bind_eq_some_iff.mp h
  have hj : execute L free ⟨addressOfIndex 3, 1⟩ (.jump (addressOfIndex 2) (addressOfIndex 3)
      (addressOfIndex 4)) = some ⟨addressOfIndex 7, g⟩ := by
    simp only [Registers.initial, one_mul] at h2 h3 h4
    simp only [execute, executeWith, one_mul, h2, h3, h4]
    decide +kernel
  change execute L free ⟨addressOfIndex 3, 1⟩ (.jump (addressOfIndex 2) (addressOfIndex 3)
      (addressOfIndex 4)) = some r4 at he
  rw [hj] at he
  obtain rfl := Option.some.inj he
  exact setLast_from_last L free n h

end LeanVMTests.Semantics.Execution
