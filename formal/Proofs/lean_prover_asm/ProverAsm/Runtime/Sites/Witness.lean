module

public import ProverAsm.Runtime.Sites.Common
public import ProverAsm.Model.Witness.Tables.Model
public import ProverAsm.Model.Witness.Tables.Runs

/-!
# The dispatch sites of the witness build (C7)

The dispatches of `lean_vm_core`'s `tables`, `witness` and `cpu::layout`
(`crates/prover/lean_vm_core/src/{tables,witness,cpu/layout}.rs`), which `cpu::prove_execution`
runs through `layout::build`, at the model level (`ProverAsm/Runtime/Sites-A-sites-c7.md`):

- `FillCtx::runs` (five trampolines: `Arith`'s, shared by `XOR` and `MUL`, `SET`'s, `DEREF`'s,
  `JUMP`'s and `KECCAK`'s): `for_each_chunk` over the table's blocks of `RUN = 32` rows, block `b`
  writing rows `32 b` to `32 b + 31` of every window, from a buffer of its own. On the Tables model
  (`ProverAsm.Model.Witness.Tables`) every order of the blocks gives `runs`
  (`runs_deterministic`), so every table's fill (`tableFill_deterministic`).
- `layout::build`'s memory image: `for_each_chunk` over the image's blocks of `1024` cells, block
  `b` writing its cells of the four image columns (`memoryImage_deterministic`).
- `layout::build`'s bytecode counters: `parallel::fill`, that is `chunks_mut` in chunks of
  `recommended_chunk_size` slots (`recommendedChunkSize`), slot `i` written as
  `g^{bytecode_count[i]}` (`bytecodeCounters_deterministic`).
- `witness::split_stack`'s pad tail: `chunks_mut` in chunks of `FILL_CHUNK = 2^16` slots, each
  zeroed (`padTail_deterministic`).
-/

namespace ProverAsm.Runtime

open ProverAsm.Model.Witness.Tables LeanVM.Parameters

public section

/-! ## `FillCtx::runs` -/

theorem writeWindow_isEmpty (w : Array K) (start len : Nat) (col : Vector K runRows) :
    (writeWindow w start len col).isEmpty = w.isEmpty := by
  rw [Bool.eq_iff_iff, Array.isEmpty_iff_size_eq_zero, Array.isEmpty_iff_size_eq_zero,
    writeWindow_size]

/-- Two writes of a window at rows that do not overlap commute. -/
theorem writeWindow_comm (w : Array K) {s l s' l' : Nat} (col col' : Vector K runRows)
    (h : s + l ≤ s' ∨ s' + l' ≤ s) :
    writeWindow (writeWindow w s' l' col') s l col =
      writeWindow (writeWindow w s l col) s' l' col' := by
  apply Array.ext_getElem?
  intro x
  simp only [writeWindow_getElem?, writeWindow_size]
  by_cases h1 : s ≤ x ∧ x < s + l ∧ x < w.size <;>
    by_cases h2 : s' ≤ x ∧ x < s' + l' ∧ x < w.size
  · omega
  · simp only [ite_eq_left h1, ite_eq_right h2]
  · simp only [ite_eq_right h1, ite_eq_left h2]
  · simp only [ite_eq_right h1, ite_eq_right h2]

/-- Two different blocks' rows do not overlap. -/
theorem blocks_apart (n : Nat) {b b' : Nat} (h : b ≠ b') :
    b * runRows + min runRows (n - b * runRows) ≤ b' * runRows ∨
      b' * runRows + min runRows (n - b' * runRows) ≤ b * runRows := by
  unfold runRows
  omega

/-- **Two blocks of `runs` commute**: each writes its own rows of every window, from a buffer that
does not read the windows. -/
theorem fillBlock_comm {N : Nat} (padding : Buf N) (n nRows : Nat)
    (f : Nat → Nat → Buf N → Buf N) (out : Array (Array K)) {b b' : Nat} (h : b ≠ b') :
    fillBlock padding n nRows f (fillBlock padding n nRows f out b') b =
      fillBlock padding n nRows f (fillBlock padding n nRows f out b) b' := by
  apply Array.ext
  · simp [fillBlock]
  · intro c h₁ h₂
    have hc : c < out.size := by simpa [fillBlock] using h₁
    simp only [fillBlock, Array.getElem_mapFinIdx]
    cases he : out[c].isEmpty
    · simp only [he, writeWindow_isEmpty, Bool.false_eq_true, ↓reduceIte]
      exact writeWindow_comm _ _ _ (blocks_apart n h)
    · simp only [he, ↓reduceIte]

/-- `runs`' padding buffer: the padding row repeated over a block. -/
def padBuf (ctx : FillCtx) (N : Nat) : Buf N :=
  Vector.ofFn fun c ↦ Vector.replicate runRows (ctx.padding.getD c 0)

/-- **`FillCtx::runs` is deterministic**: every tiling of the table's `⌈height / 32⌉` blocks among
`T` workers, in every order that keeps each worker's claims in order, gives `runs`, the blocks in
order. -/
theorem runs_deterministic (ctx : FillCtx) (N nRows : Nat) (f : Nat → Nat → Buf N → Buf N)
    {T : Nat} {cs π : List Claim} (ht : Tiles T 0 ((ctx.height + runRows - 1) / runRows) cs)
    (hr : Reorder cs π) (out : Array (Array K)) :
    runClaims (loopEff fun b out ↦ fillBlock (padBuf ctx N) ctx.height nRows f out b) π out =
      ctx.runs N nRows f out := by
  rw [forEach_deterministic _ (fun _ _ h _ ↦ fillBlock_comm _ _ _ _ _ h) ht hr]
  rfl

/-- One block of a table's fill: `Table::fill`'s closure in `runs`' block. -/
def tableBlock (t : TableKind) (ctx : FillCtx) (b : Nat) (out : Array (Array K)) :
    Array (Array K) :=
  match t with
  | .arith isXor =>
    let rows := if isXor then ctx.trace.xor else ctx.trace.mul
    fillBlock (padBuf ctx 15) ctx.height rows.size
      (colsBlock fun x ↦ arithRow ctx (rows.getD x default)) out b
  | .set =>
    fillBlock (padBuf ctx 8) ctx.height ctx.trace.set.size
      (colsBlock fun x ↦ setRowOf ctx (ctx.trace.set.getD x default)) out b
  | .deref =>
    fillBlock (padBuf ctx 15) ctx.height ctx.trace.deref.size
      (colsBlock fun x ↦ derefRow ctx (ctx.trace.deref.getD x default)) out b
  | .jump => fillBlock (padBuf ctx 14) ctx.height ctx.trace.jump.size (jumpBlock ctx) out b
  | .keccak =>
    fillBlock (padBuf ctx keccakN) ctx.height ctx.trace.keccak.size (keccakBlock ctx) out b

/-- **Every table's fill is deterministic** (`runs`' five trampolines): every tiling of its blocks,
in every order that keeps each worker's claims in order, gives `Table::fill`. -/
theorem tableFill_deterministic (t : TableKind) (ctx : FillCtx) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((ctx.height + runRows - 1) / runRows) cs) (hr : Reorder cs π)
    (out : Array (Array K)) :
    runClaims (loopEff (tableBlock t ctx)) π out = t.fill ctx out := by
  cases t <;> exact runs_deterministic ctx _ _ _ ht hr out

/-! ## `layout::build`'s shared columns -/

/-- `layout::build`'s `values`: cell `i`'s three limbs and `g` to its final count (`gpow[count]`),
the cell's entries of `MEMORY_0`, `MEMORY_1`, `MEMORY_2` and `MEMORY_FINAL_COUNTERS`. -/
def imageCell (mem : Nat → E) (count : Nat → Nat) (gpow : Array K) (i : Nat) : Vector K 4 :=
  #v[(mem i).limb 0, (mem i).limb 1, (mem i).limb 2, gpow.getD (count i) 0]

/-- **`layout::build`'s memory image is deterministic**: every tiling of the `cells / 1024`
blocks, in every order that keeps each worker's claims in order, writes every cell of the four
image columns as `imageCell`. `cells` is a power of two at least `1024` (the `else` branch), so a
whole number of blocks. -/
theorem memoryImage_deterministic (mem : Nat → E) (count : Nat → Nat) (gpow : Array K)
    {cells T : Nat} (hc : cells % 1024 = 0) {cs π : List Claim} (ht : Tiles T 0 (cells / 1024) cs)
    (hr : Reorder cs π) (v : Nat → Vector K 4) :
    runClaims (loopEff (mapRange (chunkLo 1024) (chunkHi 1024 cells)
        (fun i _ ↦ imageCell mem count gpow i))) π v =
      fun i ↦ if i < cells then imageCell mem count gpow i else v i :=
  chunks_deterministic (by decide) _ (by rwa [show (cells + 1024 - 1) / 1024 = cells / 1024 by omega])
    hr v

/-- `parallel::recommended_chunk_size(n)` for `threads` workers:
`⌈n / (32·threads)⌉`, at least `64`, at most `max n 1`. -/
def recommendedChunkSize (threads n : Nat) : Nat :=
  min (max ((n + threads * 32 - 1) / (threads * 32)) 64) (max n 1)

theorem recommendedChunkSize_pos (threads n : Nat) : 0 < recommendedChunkSize threads n := by
  unfold recommendedChunkSize
  omega

/-- **`layout::build`'s bytecode counters are deterministic** (`parallel::fill` of
`BYTECODE_FINAL_COUNTERS`, chunks of `recommended_chunk_size`): every tiling of the chunks writes
pc `i`'s slot as `gpow[bytecode_count[i]]`. -/
theorem bytecodeCounters_deterministic (gpow : Array K) (count : Nat → Nat) {len threads T : Nat}
    {cs π : List Claim}
    (ht : Tiles T 0 ((len + recommendedChunkSize threads len - 1) /
      recommendedChunkSize threads len) cs) (hr : Reorder cs π) (v : Nat → K) :
    runClaims (loopEff (mapRange (chunkLo (recommendedChunkSize threads len))
        (chunkHi (recommendedChunkSize threads len) len) (fun i _ ↦ gpow.getD (count i) 0))) π v =
      fun i ↦ if i < len then gpow.getD (count i) 0 else v i :=
  chunks_deterministic (recommendedChunkSize_pos threads len) _ ht hr v

/-! ## `witness::split_stack` -/

/-- **`split_stack`'s pad tail is deterministic**: every tiling of its chunks of `2^16` slots
zeroes every slot of the tail. -/
theorem padTail_deterministic {len T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((len + 2 ^ 16 - 1) / 2 ^ 16) cs) (hr : Reorder cs π) (v : Nat → K) :
    runClaims (loopEff (mapRange (chunkLo (2 ^ 16)) (chunkHi (2 ^ 16) len) (fun _ _ ↦ 0))) π v =
      fun i ↦ if i < len then 0 else v i :=
  chunks_deterministic (by decide) _ ht hr v

end

end ProverAsm.Runtime
