/-
  LeanVM.Compiler.HintFor

  A placed hint is its core hint (`hintForB`): the cells it names are those of the core hint's
  values, its sizes and parameters the core hint's. Decidable, so that a back-end check can ask it
  of the hints placement emitted, which nothing else ties to the core hints.
-/

module

public import LeanVM.Compiler.Place

/-!
# A placed hint and its core hint

Placement (`placeHint`) turns each core hint into a resolved hint on frame cells. The executor's
completeness needs, at each such hint, what the core hint says of the valuation, read off the
cells: a witness's destination run is the cells of its values, a computed hint's input is the cell
of its value, a heap destination is reached through the pointer value's cell. `hintForB locs ch
rh` says that `rh` is `ch` placed at `locs`, every cell it names the cell of the corresponding
value (a heap pointer of a witness may be a frame address kept shifted, `slotIs`).
-/

namespace LeanVM.Compiler

open LeanVM.Core

@[expose] public section

/-- Value `v` is in cell `n`. -/
def cellIs (locs : VMap Loc) (v : V) (n : Cell) : Bool :=
  match locs[v]? with
  | some (.cell m) => m == n
  | _ => false

/-- The values `vs` are in the cells from `base` on, one after another. -/
def runIs (locs : VMap Loc) (vs : List V) (base : Cell) : Bool :=
  vs.zipIdx.all fun q => cellIs locs q.1 (base + q.2)

/-- The heap slot `p · g^off` is the pointer cell `ptr` at offset `lo`: `p` in `ptr`, or `p` the
word of `ptr` times `g^ex` (`lo` then counts `ex` too). -/
def slotIs (locs : VMap Loc) (p : V) (off : Nat) (ptr lo : Cell) : Bool :=
  match locs[p]? with
  | some (.cell n) => n == ptr && lo == off
  | some (.shifted n ex) => n == ptr && lo == ex + off
  | none => false

/-- A core destination of `len` words is the placed one: frame cells from `base`, or the heap from
the pointer in cell `ptr`, at offset `0`. -/
def destIs (locs : VMap Loc) : Dest → BitsDest → Nat → Bool
  | .stack vs, .stack base, len => vs.length == len && runIs locs vs base
  | .heap p off len', .heap ptr, len => off == 0 && len' == len && cellIs locs p ptr
  | _, _, _ => false

/-- **The placed hint `rh` is the core hint `ch`** at the places `locs`. -/
def hintForB (locs : VMap Loc) : Core.Hint → RHint → Bool
  | .witness s (.stack vs), .witnessStack s' base len =>
      s == s' && len == vs.length && 0 < len && runIs locs vs base
  | .witness s (.heap p off len), .witnessHeap s' ptr lo len' =>
      s == s' && len == len' && 0 < len && slotIs locs p off ptr lo
  | .bits v start nbits d, .bitDecompose c b nbits' =>
      start == 0 && nbits == nbits' && 0 < nbits && cellIs locs v c && destIs locs d b nbits
  | .bitsExp v nbits d, .bitDecomposeExp c b nbits' =>
      nbits == nbits' && 0 < nbits && nbits ≤ 62 && cellIs locs v c && destIs locs d b nbits
  | .digitsExp v nbits nd db st sc d, .digitDecomposeExp c b nbits' nd' db' st' sc' =>
      nbits == nbits' && nd == nd' && db == db' && st == st' && 0 < nd && nbits ≤ 62 &&
        cellIs locs v c &&
        (match sc, sc' with
          | none, none => true
          | some x, some y => cellIs locs x y
          | _, _ => false) &&
        destIs locs d b nd
  | .windowsExp v start width count d, .windowsExp c b skip start' width' count' =>
      start == start' && width == width' && count == count' && 0 < count && cellIs locs v c &&
        (match d, b with
          | .stack vs, .stack base => vs.length == count && runIs locs vs (base + skip)
          | .heap p off len, .heap ptr => off == skip && len == count && cellIs locs p ptr
          | _, _ => false)
  | .limbs v ds, .fieldLimbs c base len =>
      len == ds.length && 0 < len && cellIs locs v c && runIs locs ds base
  | .log2Ceil bits nbits floor dst, .log2Ceil b c nbits' floor' =>
      nbits == nbits' && floor == floor' && 0 < nbits && cellIs locs dst c && destIs locs bits b nbits
  | .inverse x dst, .inverse c d => cellIs locs x c && cellIs locs dst d
  | .alloc d size, .alloc c size' => size == size' && cellIs locs d c
  | .allocDyn d s, .allocDyn c cs => cellIs locs d c && cellIs locs s cs
  | _, _ => false

/-- A `HeapBuf` hint (`alloc`, `allocDyn`): placed as a reservation, not checked by its words. -/
def isHeapBufB : Core.Hint → Bool
  | .alloc .. => true
  | .allocDyn .. => true
  | _ => false

/-- A `HeapBuf` hint's pointer. -/
def bufDst : Core.Hint → V
  | .alloc d _ => d
  | .allocDyn d _ => d
  | _ => default

/-- **A placed `HeapBuf` hint is its core `HeapBuf` atom**: as `hintForB` says, or a dynamic size
the hoisting pass folded into the constant `k` (`sizedBy`), the size's cell `n` holding `g^k` by
`pw n k`. -/
def bufForB (locs : VMap Loc) (pw : Cell → Nat → Bool) : Core.Hint → RHint → Bool
  | .allocDyn d s, .alloc c k =>
      cellIs locs d c && decide (k < u32Bound) &&
        (match locs[s]? with
          | some (.cell n) => pw n k
          | _ => false)
  | ch, rh => hintForB locs ch rh

theorem bufForB_of_hintForB {locs : VMap Loc} {pw : Cell → Nat → Bool} {ch : Core.Hint} {rh : RHint}
    (h : hintForB locs ch rh = true) : bufForB locs pw ch rh = true := by
  cases ch <;> cases rh <;> simp only [bufForB] <;> first | exact h | simp [hintForB] at h

/-- A `HeapBuf` pairing of `bufForB`: as `hintForB`, or the folded constant size. -/
theorem bufForB_cases {locs : VMap Loc} {pw : Cell → Nat → Bool} {ch : Core.Hint} {rh : RHint}
    (h : bufForB locs pw ch rh = true) :
    hintForB locs ch rh = true ∨ ∃ d s c k n, ch = .allocDyn d s ∧ rh = .alloc c k ∧
      cellIs locs d c = true ∧ k < u32Bound ∧ locs[s]? = some (.cell n) ∧ pw n k = true := by
  cases ch <;> cases rh <;> simp only [bufForB] at h <;> try exact Or.inl h
  rename_i d s c k
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hk⟩, hs⟩ := h
  split at hs
  · next n hn => exact Or.inr ⟨d, s, c, k, n, rfl, rfl, hc, hk, hn, hs⟩
  · cases hs

theorem bufForB_mono {locs : VMap Loc} {pw pw' : Cell → Nat → Bool} {ch : Core.Hint} {rh : RHint}
    (h : bufForB locs pw ch rh = true) (hp : ∀ n k, k < u32Bound → pw n k = true → pw' n k = true) :
    bufForB locs pw' ch rh = true := by
  rcases bufForB_cases h with h | ⟨d, s, c, k, n, rfl, rfl, hc, hk, hn, hp'⟩
  · exact bufForB_of_hintForB h
  · simp only [bufForB, hc, hn, Bool.true_and, hk]
    exact hp n k hk hp'

end
end LeanVM.Compiler
