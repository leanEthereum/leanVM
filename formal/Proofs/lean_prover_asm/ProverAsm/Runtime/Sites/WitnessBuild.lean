module

public import ProverAsm.Runtime.Sites.Common
public import ProverAsm.Model.Witness.Columns.Equiv
import Mathlib.Tactic.SplitIfs

/-!
# The dispatch sites of `layout::build`, on the witness build model (C7)

`layout::build`'s shared columns and `witness::split_stack`'s pad tail
(`crates/prover/lean_vm_core/src/{cpu/layout,witness}.rs`), on the model of
`ProverAsm.Model.Witness.Columns`, each concluding about `build`'s result:

- the memory image: `for_each_chunk` over the image's blocks of `1024` cells, block `b` writing
  cell `i`'s values `cellValues gpow page i` (the model's `fillBlock`) to the four image columns.
  Every tiling and order gives cell `i` the four columns' words of `build`'s `Witness::columns`
  (`memoryImage_deterministic`);
- the bytecode counters: `parallel::fill` in chunks of `recommended_chunk_size` slots, slot `i`
  written as `gpow[bytecode_count[i]]` (the model's `fillBytecode`). Every tiling gives
  `BYTECODE_FINAL_COUNTERS`'s words (`bytecodeCounters_deterministic`);
- the pad tail: `chunks_mut` in chunks of `FILL_CHUNK` slots, chunk `c` zeroing slots
  `[c·FILL_CHUNK, min((c + 1)·FILL_CHUNK, n))` past the placed columns (the model's `zeroChunk`,
  `zeroChunk_get`). Every tiling gives the committed words past the placed columns
  (`padTail_deterministic`).
-/

namespace ProverAsm.Runtime

open ProverAsm.Model.Witness.Columns LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier LeanVM.Prover

public section

/-- A run of `build`'s columns at the layout of the rows' sizes is `colsOf`. -/
theorem build_columns {κ : Nat} {img : MemoryImage κ} {acc : Rows} {bytecode : List K} {L : Protocol.Verifier.Layout}
    (hL : buildLayout bytecode κ (acc.tabs.toList.map (·.size)) = some L)
    (hmem : acc.mem.size = 2 ^ κ) (hbc : acc.bc.size = 2 ^ L.logBytecode)
    {r : Run} (hr : RunAgrees img acc r) {fill : Nat → Nat → Array K}
    (hfill : ∀ t < 6, ∀ i < tableWidths.getD t 0, fill t i = tableCol acc L.tableLogHeights t i)
    {chunk : Nat} (hchunk : 0 < chunk) {w : StackWitness}
    (hw : build chunk fill r (StackLayout.ofLayout L) = some w) :
    w.columns (StackLayout.ofLayout L) = colsOf img acc L.tableLogHeights ∧
      stackArray L (colsOf img acc L.tableLogHeights) =
        w.q ++ Array.replicate (2 ^ L.stackLog - w.q.size) 0 := by
  obtain ⟨w', hb, hc, hs, -⟩ := build_eq img acc bytecode L hL hmem hbc r hr fill hfill chunk hchunk
  rw [hw] at hb
  cases hb
  exact ⟨hc, hs⟩

/-! ## The memory image -/

/-- **`layout::build`'s memory image is deterministic**: every tiling of the `2^κ / 1024` blocks,
in every order that keeps each worker's claims in order, writes cell `i`'s values
`cellValues gpow page i` (its page `i >>> pageLog`), which are the cell's words of the four image
columns of `build`'s `Witness::columns`. `2^κ` is a whole number of blocks on the dispatch's
branch (`cells ≥ 1024`). -/
theorem memoryImage_deterministic {κ : Nat} {img : MemoryImage κ} {acc : Rows} {bytecode : List K}
    {L : Protocol.Verifier.Layout} (hL : buildLayout bytecode κ (acc.tabs.toList.map (·.size)) = some L)
    (hmem : acc.mem.size = 2 ^ κ) (hbc : acc.bc.size = 2 ^ L.logBytecode)
    {r : Run} (hr : RunAgrees img acc r) {fill : Nat → Nat → Array K}
    (hfill : ∀ t < 6, ∀ i < tableWidths.getD t 0, fill t i = tableCol acc L.tableLogHeights t i)
    {chunk : Nat} (hchunk : 0 < chunk) {w : StackWitness}
    (hw : build chunk fill r (StackLayout.ofLayout L) = some w)
    (hcells : 2 ^ κ % 1024 = 0) {T : Nat} {cs π : List Claim} (ht : Tiles T 0 (2 ^ κ / 1024) cs)
    (hro : Reorder cs π) (v : Nat → Vector K 4) :
    runClaims (loopEff (mapRange (chunkLo 1024) (chunkHi 1024 (2 ^ κ))
        (fun i _ ↦ cellValues (gPowers r.span) (r.mem.page (i >>> pageLog)) i))) π v =
      fun i ↦ if i < 2 ^ κ then
        Vector.ofFn fun c : Fin 4 ↦ ((w.columns (StackLayout.ofLayout L)).getD c #[]).getD i 0
      else v i := by
  rw [chunks_deterministic (by decide) _
    (by rwa [show (2 ^ κ + 1024 - 1) / 1024 = 2 ^ κ / 1024 by omega]) hro v]
  funext i
  split_ifs with hi
  · rw [(build_columns hL hmem hbc hr hfill hchunk hw).1]
    apply Vector.ext
    intro c hc
    rw [Vector.getElem_ofFn]
    exact cellValues_eq img acc r hr _ hi hc
  · rfl

/-! ## The bytecode counters -/

/-- `parallel::recommended_chunk_size(n)` for `threads` workers:
`⌈n / (32·threads)⌉`, at least `64`, at most `max n 1`. -/
def recommendedChunkSize (threads n : Nat) : Nat :=
  min (max ((n + threads * 32 - 1) / (threads * 32)) 64) (max n 1)

theorem recommendedChunkSize_pos (threads n : Nat) : 0 < recommendedChunkSize threads n := by
  unfold recommendedChunkSize
  omega

/-- **`layout::build`'s bytecode counters are deterministic** (`parallel::fill` of
`BYTECODE_FINAL_COUNTERS`, chunks of `recommended_chunk_size`): every tiling of the chunks writes
pc `i`'s slot as `gpow[bytecode_count[i]]` (`fillBytecode`'s window value), which is
`BYTECODE_FINAL_COUNTERS`'s word `i` of `build`'s `Witness::columns`. -/
theorem bytecodeCounters_deterministic {κ : Nat} {img : MemoryImage κ} {acc : Rows}
    {bytecode : List K} {L : Protocol.Verifier.Layout}
    (hL : buildLayout bytecode κ (acc.tabs.toList.map (·.size)) = some L)
    (hmem : acc.mem.size = 2 ^ κ) (hbc : acc.bc.size = 2 ^ L.logBytecode)
    {r : Run} (hr : RunAgrees img acc r) {fill : Nat → Nat → Array K}
    (hfill : ∀ t < 6, ∀ i < tableWidths.getD t 0, fill t i = tableCol acc L.tableLogHeights t i)
    {chunk : Nat} (hchunk : 0 < chunk) {w : StackWitness}
    (hw : build chunk fill r (StackLayout.ofLayout L) = some w) {threads T : Nat}
    {cs π : List Claim}
    (ht : Tiles T 0 ((2 ^ L.logBytecode + recommendedChunkSize threads (2 ^ L.logBytecode) - 1) /
      recommendedChunkSize threads (2 ^ L.logBytecode)) cs) (hro : Reorder cs π) (v : Nat → K) :
    runClaims (loopEff (mapRange (chunkLo (recommendedChunkSize threads (2 ^ L.logBytecode)))
        (chunkHi (recommendedChunkSize threads (2 ^ L.logBytecode)) (2 ^ L.logBytecode))
        (fun i _ ↦ (gPowers r.span).getD (r.bytecodeCount.getD i 0) 0))) π v =
      fun i ↦ if i < 2 ^ L.logBytecode then
        ((w.columns (StackLayout.ofLayout L)).getD 4 #[]).getD i 0 else v i := by
  rw [chunks_deterministic (recommendedChunkSize_pos _ _) _ ht hro v]
  funext i
  split_ifs with hi
  · rw [(build_columns hL hmem hbc hr hfill hchunk hw).1]
    obtain ⟨hlt, hg⟩ := hr.bcCount i (by rw [hbc]; exact hi)
    rw [getD_gPowers hlt, hg, colsOf_getD img acc _ (by decide)]
    rfl
  · rfl

/-! ## `witness::split_stack`'s pad tail -/

/-- **`split_stack`'s chunk `c`** (`zeroChunk`) zeroes the tail's slots of the site's chunk
`[chunkLo FILL_CHUNK c, chunkHi FILL_CHUNK n c)`, those in the stack, and no other. -/
theorem zeroChunk_get (start n c : Nat) (b : Bufs) (p : Nat) :
    (zeroChunk start n c b).get .stack (start + p) =
      if chunkLo fillChunk c ≤ p ∧ p < chunkHi fillChunk n c ∧ start + p < b.q.size then some 0
      else b.get .stack (start + p) := by
  unfold zeroChunk
  rw [Bufs.get_writeRun]
  have hf : fillChunk = 65536 := rfl
  split_ifs with h1 h2 h2
  · rfl
  · obtain ⟨-, a1, a2, a3⟩ := h1
    simp only [Bufs.len, hf] at a1 a2 a3
    exact absurd ⟨show c * fillChunk ≤ p by rw [hf]; omega,
      show p < min ((c + 1) * fillChunk) n by rw [hf]; omega, a3⟩ h2
  · obtain ⟨a1, a2, a3⟩ := h2
    simp only [chunkLo, chunkHi, hf] at a1 a2
    exact absurd ⟨rfl, show start + c * fillChunk ≤ start + p by rw [hf]; omega,
      show start + p < start + c * fillChunk + min fillChunk (n - c * fillChunk) by rw [hf]; omega,
      a3⟩ h1
  · rfl

/-- **`split_stack`'s pad tail is deterministic**: every tiling of its chunks of `FILL_CHUNK` slots
zeroes every slot of the tail past the placed columns, to the committed words' end, which are those
words of `build`'s stack. -/
theorem padTail_deterministic {κ : Nat} {img : MemoryImage κ} {acc : Rows} {bytecode : List K}
    {L : Protocol.Verifier.Layout} (hL : buildLayout bytecode κ (acc.tabs.toList.map (·.size)) = some L)
    (hmem : acc.mem.size = 2 ^ κ) (hbc : acc.bc.size = 2 ^ L.logBytecode)
    {r : Run} (hr : RunAgrees img acc r) {fill : Nat → Nat → Array K}
    (hfill : ∀ t < 6, ∀ i < tableWidths.getD t 0, fill t i = tableCol acc L.tableLogHeights t i)
    {chunk : Nat} (hchunk : 0 < chunk) {w : StackWitness}
    (hw : build chunk fill r (StackLayout.ofLayout L) = some w) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((w.q.size - placedTotal (kappasOf L) + fillChunk - 1) / fillChunk) cs)
    (hro : Reorder cs π) (v : Nat → K) :
    runClaims (loopEff (mapRange (chunkLo fillChunk)
        (chunkHi fillChunk (w.q.size - placedTotal (kappasOf L))) (fun _ _ ↦ 0))) π v =
      fun i ↦ if i < w.q.size - placedTotal (kappasOf L) then
        w.q.getD (placedTotal (kappasOf L) + i) 0 else v i := by
  rw [chunks_deterministic (by decide) _ ht hro v]
  funext i
  split_ifs with hi
  · obtain ⟨hκ, -, -, -, hpl, hlog, -, -, -⟩ := layout_facts hL
    subst hκ
    have hs := (build_columns hL hmem hbc hr hfill hchunk hw).2
    have hz := (stackArray_colsOf acc L hpl hlog hmem hbc img).2.2 (placedTotal (kappasOf L) + i)
      (by omega)
    rw [hs, Array.getD_eq_getD_getElem?, Array.getElem?_append_left (by omega)] at hz
    rw [Array.getD_eq_getD_getElem?, hz]
  · rfl

end

end ProverAsm.Runtime
