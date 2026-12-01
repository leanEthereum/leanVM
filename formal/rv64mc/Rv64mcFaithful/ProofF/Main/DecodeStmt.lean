/-
  Rv64mcFaithful.ProofF.Main.DecodeStmt

  The statement of `main`'s decoding contract on the faithful image (`guest/src/main.rs`, lifted as
  `Rv64mc.GenF.Main`), which fixes the stop shape of phase P: a total contract whose stop is the disjunction of the
  heap framework's `HeapStop` and an input stop. The contract is stated, not proved; its link to `BoolVerdict` is
  proved.

  **What `main` allocates.** Nothing is freed while `main` decodes, and every `collect` it makes is over a
  `Range<u64>` or a slice map, both `TrustedLen`, so each `Vec` is one exact allocation made when its count is read,
  before the items it holds (the stream's `(0..n).map(..).collect()` asks `16 n` bytes before reading a scalar). In
  `linked_list_allocator` each allocation of `s > 0` bytes costs `alignSize s` (`vecBytes`), and an empty `Vec`
  allocates nothing. Per count: `16` bytes a stream scalar (`E`, two words), `24` a phase (a `Vec<MerklePath>`),
  `56` a path (`MerklePath`: `leaf_index` and two `Vec`s), `8` a leaf word (`K`), `32` a sibling (`[u8; 32]`).
  `decodeAllocs` is their sum. `Bytecode::new` comes first, on the fresh heap; it allocates nothing on a bytecode
  whose length is not `16 * 2^k` (its validity check runs first, and `main` then returns `REJECT`), and otherwise is
  charged `newShare k`: the outer `blocks` vector and the blocks (`outerBound k + newBound k`, `Heap/Budget.lean`),
  and the sort loop's room `16 L + 2144` once (`roomBound`'s term). `verify_execution` (inlined in `main`, which
  calls `verifier::walk`) is charged `verifyBound`.
  `mainPeak` is the sum, in `Nat`, so a count whose bytes exceed `isize::MAX` (`RawVec`'s `capacity_overflow`, an
  `ABORT` through the panic handler) has no `Room` either.

  **The peak as a function of the input** (`decodeP`). On an input that decodes (`decodeInput words = some v`),
  `mainPeak` of `v`'s counts: the bytecode's length, the stream's, and each phase's paths' leaf and sibling counts,
  exactly the counts `main` reads before the data they size. On an input that does not decode, `0`: there the input
  stop covers every abort, whichever of an allocation or a read fails first, so the peak is never consulted.

  **The stops.** `HeapStop env.alloc env.alloc.bottom (decodeP words)`: `a0 = 2` only without room for the peak above
  the fresh heap's top (`Heap::init` leaves one hole from `HEAP_START`, so the top is `alloc.bottom`). `InputStop`:
  `a0 = 2` only where `Input::word` or `Input::words` runs out (`Exhausted`: `readInput` fails, since `main` reads in
  `readInput`'s order) or words are left over (`LeftOver`); the two are exactly `decodeInput words = none`
  (`exhausted_or_leftOver_iff`). Both are over the input words, which the precondition puts in memory at
  `inputBase = 0x10000000` with their number in `a0`. A proof of `main` meets them with `Model/Extra/MainDecode.lean`'s
  invariant `Tracks` (`Tracks.abort` at each `halt(ABORT)` of `Input`, `Tracks.done_cons` at the leftover check), and
  at each allocation splits on `decodeInput words`: `none` is `InputStop`; under `some v`, `Tracks.agrees` makes the
  counts read so far `v`'s, so a callee's `HeapStop` at its own top and peak gives `main`'s.

  **The precondition** (`MainPreH`) asks nothing of the allocator's static: `main` first runs `Heap::init` (inlined),
  which writes every field `AllocAt` reads (`used`, `first`, `bottom`, `top`, `pending_extend`) and the one hole
  header at `HEAP_START`, and reads none. The contract assumes `env.alloc = AllocEnv.image`, since `main` writes the
  static at its linked address and the heap's ends are constants of the code. The write set is `HeapW env [] []` with
  no `Out`: `main`'s stack, the static and the whole heap (no block is in use at entry).

  **Into `BoolVerdict`.** `BoolVerdict`'s verdict clause is `v = 0 ∨ v = 1 ∨ (v = 2 ∧ decodeInput words = none)`,
  which the legacy proof reaches from `MainSpecB`'s stop `a0 = 2 ∧ decodeInput words = none` (`MainStopB`,
  `Final/MainSpecB.lean`) by `rv64_halts_with`. On a decodable input of fewer than `2^24` words, `room_decodeP` gives
  the room (`Budget.room_le_heap` at the bytecode's `k ≤ 19`, decodability bounding the counts by the input's length,
  `decodeAllocs_le`), so `HeapStop` is excluded (`not_heapStop`), and `InputStop` is excluded by definition
  (`not_inputStop`). `MainDecodeSpecT.stopB` puts the two together: `MainDecodeSpecT` gives `main`'s contract with
  `MainStopB`'s stop, over `HoldsTH`. Since `maxInputWords = 2^16 < 2^24`, it covers every input `BoolVerdict` asks
  about; what is still owed for the headline is `rv64_halts_with`'s analogue over `EnvH` and `HoldsTH` (the
  `_start` wrapper and the loader's `Static`), which this module does not state.

  ## Main definitions

  * `vecBytes`, `decodeAllocs`, `newK`, `newShare`, `mainPeak`, `decodeP`
  * `Exhausted`, `LeftOver`, `InputStop`, `MainPreH`, `MainPostH`, `MainStopH`, `MainDecodeSpecT`

  ## Main results

  * `exhausted_or_leftOver_iff`: the input stop is `decodeInput words = none`
  * `decodeAllocs_le`: on a decodable input, decoding costs at most `24` bytes a word after the bytecode
  * `room_new`: room for `Bytecode::new` on any valid bytecode below `2^24` words
  * `room_decodeP`, `not_heapStop`, `not_inputStop`: on a decodable input below `2^24` words neither stop fires
  * `MainDecodeSpecT.stopB`: `main`'s contract with `MainSpecB`'s stop
-/

import Rv64mc.CoreH.Contract
import Rv64mc.Heap.Budget
import Rv64mc.Model.Extra.MainDecode

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.Budget Rv64mc.MainDecode
  LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## The peak -/

/-- The inputs the contract covers: fewer than `2^24` words, where `Budget.room_le_heap` fits. -/
def maxDecodeWords : Nat := 2 ^ 24

/-- **One exact `Vec` allocation** of `n` elements of `size` bytes: nothing when empty, else `alignSize`. -/
def vecBytes (n size : Nat) : Nat := if n = 0 then 0 else alignSize (size * n)

/-- A path's two allocations: its leaf (`l` words of 8 bytes) and its siblings (`h` digests of 32 bytes). -/
def pathBytes (l h : Nat) : Nat := vecBytes l 8 + vecBytes h 32

/-- A phase's allocations: its `Vec<MerklePath>` (56 bytes a path) and its paths', by `(leaf, siblings)` counts. -/
def phaseBytes (paths : List (Nat × Nat)) : Nat :=
  vecBytes paths.length 56 + (paths.map fun q => pathBytes q.1 q.2).sum

/-- **What `main`'s decoding allocates** after `Bytecode::new`, from the counts it reads: the stream (`ns` scalars of
16 bytes), the outer openings vector (24 bytes a phase), and each phase's. -/
def decodeAllocs (ns : Nat) (phases : List (List (Nat × Nat))) : Nat :=
  vecBytes ns 16 + vecBytes phases.length 24 + (phases.map phaseBytes).sum

/-- The `k` of a bytecode of `nb = 16 * 2^k` words. -/
def newK (nb : Nat) : Nat := Nat.log2 (nb / 16)

/-- **`Bytecode::new`'s share** at `2^k` instructions: the `blocks` vector, the blocks, and the sort loop's room
above the last block (`roomBound`'s `16 L + 2144`). -/
def newShare (k : Nat) : Nat := outerBound k + newBound k + 16 * blockLen k + 2144

/-- **`main`'s peak above the fresh heap**, from the announced counts: `Bytecode::new`'s share, decoding and
`verify_execution`'s allowance where the bytecode's length is `16 * 2^k`, and nothing where it is not (then
`Bytecode::new` allocates nothing and `main` returns `REJECT`). -/
def mainPeak (nb ns : Nat) (phases : List (List (Nat × Nat))) : Nat :=
  if nb = 16 * 2 ^ newK nb then newShare (newK nb) + decodeAllocs ns phases + verifyBound else 0

/-- The counts of the openings: per phase, per path, the leaf's words and the siblings. -/
def openingCounts (os : List (List Opening)) : List (List (Nat × Nat)) :=
  os.map (·.map fun o => (o.leaf.length, o.path.length))

/-- **The peak `main` asks for on the input `words`**: `mainPeak` of the decoded counts, `0` where the input does not
decode (`InputStop` covers those inputs). -/
def decodeP (words : List Word) : Nat :=
  match decodeInput words with
  | some (bc, _, proof) => mainPeak bc.length proof.stream.length (openingCounts proof.openings)
  | none => 0

/-! ## The stops -/

/-- **The input runs out**: `readInput` fails, which is where `main`'s `Input::word` or `Input::words` halts. -/
def Exhausted (words : List Word) : Prop := readInput.run words = none

/-- **Words are left over** after the openings: `main`'s last check halts. -/
def LeftOver (words : List Word) : Prop := ∃ v w ws, readInput.run words = some (v, w :: ws)

/-- **The input stop**: `a0 = 2` only where the input runs out or words are left over. -/
def InputStop (words : List Word) (_regs : Reg → Word) (_m : MachineState) (r' : Reg → Word) (_m' : MachineState) :
    Prop :=
  r' .x10 = 2 ∧ (Exhausted words ∨ LeftOver words)

/-- **`main`'s stop**: an abort without room for the peak above the fresh heap's top, or on a malformed input. -/
def MainStopH (env : EnvH) (words : List Word) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  HeapStop env.alloc env.alloc.bottom (decodeP words) regs m r' m' ∨ InputStop words regs m r' m'

/-- `main`'s precondition on the input `words`: their number in `a0`, no more than fit below the heap, each at its
place from `inputBase`. Nothing of the allocator's static (`main` initializes it). -/
def MainPreH (words : List Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  regs .x10 = BitVec.ofNat 64 words.length ∧ words.length ≤ inputCapacity ∧
    ∀ i (h : i < words.length), m.getMem (inputBase + BitVec.ofNat 64 (8 * i)) = words[i]

/-- `main`'s postcondition: it returns `0` (accept) or `1` (reject), as `MainPostT`. -/
def MainPostH (_regs : Reg → Word) (_m : MachineState) (r' : Reg → Word) (_m' : MachineState) : Prop :=
  r' .x10 = 0 ∨ r' .x10 = 1

/-- **`main`'s decoding contract on the faithful image**, for the image's allocator and every input of fewer than
`2^24` words: function `i` of `p` with `need` bytes of stack returns `0` or `1`, writing only its stack, the
allocator's static and the heap, or halts with `a0 = 2` under `MainStopH`. Stated, not proved (phase P). -/
def MainDecodeSpecT (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  env.alloc = AllocEnv.image → ∀ words : List Word, words.length < maxDecodeWords →
    HoldsTH env p i need (MainPreH words) MainPostH (HeapW env [] [] fun _ _ _ => False) (Stop := MainStopH env words)

/-! ## The input stop is `decodeInput words = none` -/

theorem decodeInput_some {words : List Word} {v : List K × Digest × Proof} (h : decodeInput words = some v) :
    readInput.run words = some (v, []) := by
  unfold decodeInput at h
  split at h
  · rename_i v' e; cases h; exact e
  · cases h

theorem exhausted_or_leftOver_iff (words : List Word) :
    Exhausted words ∨ LeftOver words ↔ decodeInput words = none := by
  unfold Exhausted LeftOver decodeInput
  rcases e : readInput.run words with _ | ⟨v, _ | ⟨w, ws⟩⟩ <;> simp

theorem not_inputStop {words : List Word} {v : List K × Digest × Proof} (h : decodeInput words = some v)
    {regs : Reg → Word} {m : MachineState} {r' : Reg → Word} {m' : MachineState} :
    ¬ InputStop words regs m r' m' := fun ⟨_, hs⟩ => by
  rw [(exhausted_or_leftOver_iff words).1 hs] at h; cases h

/-! ## A decodable input pays for its decoding -/

/-- `item` takes at least `f a` words when it reads `a`. -/
def EatsV {α : Type} (f : α → Nat) (item : Reader α) : Prop :=
  ∀ ws a ws', item.run ws = some (a, ws') → ws'.length + f a ≤ ws.length

theorem eatsV_const {α : Type} {c : Nat} {item : Reader α} (h : Eats c item) : EatsV (fun _ => c) item := h

theorem eatsV_readMany {α : Type} {f : α → Nat} {item : Reader α} (h : EatsV f item) :
    ∀ n, EatsV (fun xs => (xs.map f).sum) (readMany item n)
  | 0, ws, xs, ws', e => by
    rw [readMany_zero'] at e
    obtain ⟨rfl, rfl⟩ := pure_run_inv e
    simp
  | n + 1, ws, xs, ws', e => by
    rw [readMany_succ] at e
    obtain ⟨x, ws1, h1, e⟩ := bind_run_inv e
    obtain ⟨ys, ws2, h2, e⟩ := bind_run_inv e
    obtain ⟨rfl, rfl⟩ := pure_run_inv e
    have := h _ _ _ h1
    have h2' := eatsV_readMany h n _ _ _ h2
    simp only at h2'
    simp only [List.map_cons, List.sum_cons]
    omega

theorem eatsV_readList {α : Type} {f : α → Nat} {item : Reader α} (h : EatsV f item) :
    EatsV (fun xs => 1 + (xs.map f).sum) (readList item) := by
  intro ws xs ws' e
  rw [readList_eq] at e
  obtain ⟨n, ws1, h1, h2⟩ := bind_run_inv e
  have := eats_readCount _ _ _ h1
  have := eatsV_readMany h n _ _ _ h2
  simp only at this ⊢
  omega

theorem sum_map_const {α : Type} (c : Nat) (xs : List α) : (xs.map fun _ => c).sum = c * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

/-- An opening takes `3` words, its leaf's and four a sibling. -/
theorem eatsV_readOpening : EatsV (fun o : Opening => 3 + o.leaf.length + 4 * o.path.length) readOpening := by
  intro ws o ws' e
  unfold readOpening at e
  obtain ⟨_, ws1, h1, e⟩ := bind_run_inv e
  obtain ⟨leaf, ws2, h2, e⟩ := bind_run_inv e
  obtain ⟨path, ws3, h3, e⟩ := bind_run_inv e
  obtain ⟨rfl, rfl⟩ := pure_run_inv e
  have := eats_readCount _ _ _ h1
  have := eatsV_readList (eatsV_const eats_readK) _ _ _ h2
  have := eatsV_readList (eatsV_const eats_readDigest) _ _ _ h3
  simp only [sum_map_const] at *
  omega

/-- The words a phase's openings take. -/
def phaseWords (ph : List Opening) : Nat := 1 + (ph.map fun o => 3 + o.leaf.length + 4 * o.path.length).sum

/-- **A decodable input's length** is at least what its parts take. -/
theorem length_of_decode {words : List Word} {bc : List K} {pi : Digest} {proof : Proof}
    (h : decodeInput words = some (bc, pi, proof)) :
    7 + bc.length + 2 * proof.stream.length + (proof.openings.map phaseWords).sum ≤ words.length := by
  have e := decodeInput_some h
  unfold readInput at e
  obtain ⟨bc', ws1, h1, e⟩ := bind_run_inv e
  obtain ⟨_, ws2, h2, e⟩ := bind_run_inv e
  obtain ⟨st, ws3, h3, e⟩ := bind_run_inv e
  obtain ⟨os, ws4, h4, e⟩ := bind_run_inv e
  obtain ⟨he, rfl⟩ := pure_run_inv e
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -, rfl⟩ := he
  have := eatsV_readList (eatsV_const eats_readK) _ _ _ h1
  have := eats_readDigest _ _ _ h2
  have := eatsV_readList (eatsV_const eats_readScalar) _ _ _ h3
  have := eatsV_readList (eatsV_readList eatsV_readOpening) _ _ _ h4
  simp only [sum_map_const, List.length_nil] at *
  unfold phaseWords
  omega

/-! ## Arithmetic of the allocations -/

theorem alignSize_of {x : Nat} (h16 : 16 ≤ x) (h8 : x % 8 = 0) : alignSize x = x := by
  unfold alignSize alignUp minSize
  rw [Nat.max_eq_left h16]
  omega

theorem vecBytes_le {n s : Nat} (h16 : 16 ≤ s) (h8 : s % 8 = 0) : vecBytes n s ≤ s * n := by
  unfold vecBytes
  split
  · omega
  · have hn : s ≤ s * n := Nat.le_mul_of_pos_right s (by omega)
    rw [alignSize_of (by omega) (by rw [Nat.mul_mod, h8, Nat.zero_mul, Nat.zero_mod])]

theorem vecBytes_eight (n : Nat) : vecBytes n 8 ≤ 16 * n := by
  unfold vecBytes alignSize alignUp minSize
  split
  · omega
  · rw [Nat.max_def]; split <;> omega

theorem pathBytes_le (l h : Nat) : pathBytes l h + 56 ≤ 24 * (3 + l + 4 * h) := by
  have := vecBytes_eight l
  have := vecBytes_le (n := h) (s := 32) (by omega) (by omega)
  unfold pathBytes; omega

theorem phaseBytes_le (ph : List Opening) :
    24 + phaseBytes (ph.map fun o => (o.leaf.length, o.path.length)) ≤ 24 * phaseWords ph := by
  have hv := vecBytes_le (n := ph.length) (s := 56) (by omega) (by omega)
  unfold phaseBytes phaseWords
  simp only [List.length_map, List.map_map]
  suffices hs : 56 * ph.length + (ph.map ((fun q : Nat × Nat => pathBytes q.1 q.2) ∘
      fun o => (o.leaf.length, o.path.length))).sum ≤ 24 * (ph.map fun o => 3 + o.leaf.length + 4 * o.path.length).sum
    by omega
  clear hv
  induction ph with
  | nil => simp
  | cons o ph ih =>
    have := pathBytes_le o.leaf.length o.path.length
    simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp] at ih ⊢
    omega

/-- **Decoding costs at most 24 bytes a word** of the stream and the openings. -/
theorem decodeAllocs_le (ns : Nat) (os : List (List Opening)) :
    decodeAllocs ns (openingCounts os) ≤ 48 * ns + 24 * (os.map phaseWords).sum := by
  have hs := vecBytes_le (n := ns) (s := 16) (by omega) (by omega)
  have ho := vecBytes_le (n := os.length) (s := 24) (by omega) (by omega)
  unfold decodeAllocs openingCounts
  simp only [List.length_map, List.map_map]
  suffices h : 24 * os.length + (os.map (phaseBytes ∘ fun ph => ph.map fun o => (o.leaf.length, o.path.length))).sum
      ≤ 24 * (os.map phaseWords).sum by omega
  clear ho
  induction os with
  | nil => simp
  | cons ph os ih =>
    have := phaseBytes_le ph
    simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp] at ih ⊢
    omega

/-! ## The link -/

theorem k_lt {nb len : Nat} (hnb : nb = 16 * 2 ^ newK nb) (hl : nb < len) (hlen : len < maxDecodeWords) :
    newK nb < 20 := by
  have h : 2 ^ newK nb < 2 ^ 20 := by unfold maxDecodeWords at hlen; omega
  exact (Nat.pow_lt_pow_iff_right (by omega)).1 h

/-- The budget step over variables: the peak with decoding paid by the words left fits in `roomBound k`. -/
theorem peak_le_room {k x nb ns S len A : Nat} (hnb : nb = 16 * x) (hx : x = 2 ^ k)
    (hlen : 7 + nb + 2 * ns + S ≤ len) (hl : len < 16777216) (hA : A ≤ 48 * ns + 24 * S) :
    newShare k + A + verifyBound + minSize ≤ roomBound k := by
  unfold roomBound totalBound newShare decodeBound minSize
  rw [← hx, show (2 : Nat) ^ 24 = 16777216 from rfl]
  omega

/-- **On a decodable input of fewer than `2^24` words there is room for `main`'s peak** above the fresh heap. -/
theorem room_decodeP {ae : AllocEnv} (hg : AllocEnv.Guest ae) {words : List Word} {v : List K × Digest × Proof}
    (hd : decodeInput words = some v) (hlen : words.length < maxDecodeWords) :
    Room ae ae.bottom (decodeP words) := by
  obtain ⟨bc, pi, proof⟩ := v
  obtain ⟨hb, ht⟩ := hg
  have hw := length_of_decode hd
  unfold Room decodeP
  rw [hd]
  dsimp only
  unfold mainPeak
  split
  · rename_i hnb
    have hk := k_lt hnb (by omega) hlen
    have hA := decodeAllocs_le proof.stream.length proof.openings
    have hp := peak_le_room hnb rfl hw (by unfold maxDecodeWords at hlen; omega) hA
    have hr := (room_le_heap.2 _ hk)
    unfold heapSize at hr
    omega
  · unfold minSize; omega

/-- **There is room for `Bytecode::new`** on the fresh heap whenever `main` calls it on a valid bytecode length below
`2^24` words, whether or not the rest of the input decodes (`ContractH`'s `Room`, review F1 R2-4). -/
theorem room_new {ae : AllocEnv} (hg : AllocEnv.Guest ae) {nb : Nat} (hnb : nb = 16 * 2 ^ newK nb)
    (hlen : nb < maxDecodeWords) : Room ae ae.bottom (newShare (newK nb)) := by
  obtain ⟨hb, ht⟩ := hg
  have h20 : 2 ^ newK nb < 2 ^ 20 := by unfold maxDecodeWords at hlen; omega
  have hk := (Nat.pow_lt_pow_iff_right (by omega)).1 h20
  have hp := peak_le_room (k := newK nb) (ns := 0) (S := 0) (len := 7 + nb) (A := 0) hnb rfl (by omega)
    (by omega) (by omega)
  have hr := room_le_heap.2 _ hk
  unfold heapSize at hr
  unfold Room
  omega

theorem not_heapStop {ae : AllocEnv} (hg : AllocEnv.Guest ae) {words : List Word} {v : List K × Digest × Proof}
    (hd : decodeInput words = some v) (hlen : words.length < maxDecodeWords) {regs : Reg → Word} {m : MachineState}
    {r' : Reg → Word} {m' : MachineState} : ¬ HeapStop ae ae.bottom (decodeP words) regs m r' m' :=
  fun ⟨_, hr⟩ => hr (room_decodeP hg hd hlen)

/-- **`main`'s stop on an input below `2^24` words is `MainSpecB`'s**: `a0 = 2` and the input does not decode. -/
theorem mainStopH_stopB {env : EnvH} (hg : AllocEnv.Guest env.alloc) {words : List Word}
    (hlen : words.length < maxDecodeWords) {regs : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState} (h : MainStopH env words regs m r' m') : r' .x10 = 2 ∧ decodeInput words = none := by
  rcases h with ⟨h2, hr⟩ | ⟨h2, hs⟩
  · refine ⟨h2, ?_⟩
    cases e : decodeInput words with
    | none => rfl
    | some v => exact absurd (room_decodeP hg e hlen) hr
  · exact ⟨h2, (exhausted_or_leftOver_iff words).1 hs⟩

/-- **`MainDecodeSpecT` gives `main`'s contract with `MainSpecB`'s stop** (`MainStopB`: `a0 = 2` and
`decodeInput words = none`), the shape `BoolVerdict`'s abort clause is proved from. -/
theorem MainDecodeSpecT.stopB {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : MainDecodeSpecT env p i need)
    (he : env.alloc = AllocEnv.image) (words : List Word) (hlen : words.length < maxDecodeWords) :
    HoldsTH env p i need (MainPreH words) MainPostH (HeapW env [] [] fun _ _ _ => False)
      (Stop := fun _ _ r' _ => r' .x10 = 2 ∧ decodeInput words = none) :=
  (h he words hlen).mono_stop fun _ _ _ _ _ hs => mainStopH_stopB (he ▸ AllocEnv.image_guest) hlen hs

/-- The inputs `BoolVerdict` asks about are covered. -/
theorem maxInputWords_lt : maxInputWords < maxDecodeWords := by decide

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Main.exhausted_or_leftOver_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exhausted_or_leftOver_iff

/-- info: 'Rv64mc.ProofF.Main.decodeAllocs_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms decodeAllocs_le

/-- info: 'Rv64mc.ProofF.Main.room_decodeP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms room_decodeP

/-- info: 'Rv64mc.ProofF.Main.room_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms room_new

/-- info: 'Rv64mc.ProofF.Main.MainDecodeSpecT.stopB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MainDecodeSpecT.stopB

end Rv64mc.ProofF.Main
