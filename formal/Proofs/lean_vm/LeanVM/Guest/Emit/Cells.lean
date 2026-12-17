/-
  LeanVM.Guest.Emit.Cells

  The value cells a pack's check reads, as lanes in chunks, checked against the certificate's cells in one pass.
-/

module

public import LeanVM.Guest.Emit.EmitK
public import LeanVM.Guest.Packed.Lanes
import Mathlib.Tactic.NormNum

/-!
# The value cells, as lanes

The emitter reads each value's cell through the trie `mkT` builds from the certificate's cells (`cellOf`). A pack's
check reads them through a function `cl` instead, and a test `ck` that it reads them right (`CellsOk`). The generator
writes the cells as lanes of 16 bits in chunks of 1024 (`cellC Ls`): value `v`'s cell is lane `v.idx % 1024` of chunk
`v.idx / 1024`, a few operations the kernel computes natively on literals, where a trie costs a step a level. The
chunks bound the size of the numbers a read shifts, and the cells of one chunk read it once (`cellAt`). `lanesOk Ls l` checks the chunks against the list `l` in one pass
(`chunksOk`, `lanesTake`), and `cellsOk_lanes` gives `CellsOk`.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Core LeanVM.Guest.Exec LeanVM.Guest.Check

@[expose] public section

/-- **`cl` reads the cells `l`** as their trie does (`mkT`), `l` within `2 ^ indexDepth` entries and its cells
below `2 ^ indexDepth`. -/
def CellsOk (cl : Core.V → ℕ) (l : List ℕ) : Prop :=
  l.length < 2 ^ indexDepth ∧ (∀ c ∈ l, c + 1 < 2 ^ indexDepth) ∧ cl = cellOf (mkT indexDepth l)

theorem CellsOk.cell {cl : Core.V → ℕ} {l : List ℕ} (h : CellsOk cl l) (v : Core.V) : cl v = l.getD v.idx 0 := by
  rw [h.2.2, cellOf, getF_eq, get_mkT _ _ h.1, List.getD_eq_getElem?_getD]

/-! ## Reading a cell -/

/-- `l` past its first `k` entries, a step a count: the drop at `k + 1` is the tail of the drop at `k`, so the kernel
computes each once for every chunk read. -/
def dropK (l : List ℕ) (k : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ ↦ List ℕ) l (fun _ r ↦ List.casesOn (motive := fun _ ↦ List ℕ) r [] fun _ t ↦ t) k

/-- Chunk `k` of `Ls`, `0` past its end. -/
def chunkOf (Ls : List ℕ) (k : ℕ) : ℕ := List.casesOn (motive := fun _ ↦ ℕ) (dropK Ls k) 0 fun L _ ↦ L

/-- Cell `i`: lane `i % 1024` of chunk `i / 1024` of `Ls`, in lanes of 16 bits. The chunk's index is a literal
before the chunk is read, so that the cells of one chunk read it once. -/
def cellAt (Ls : List ℕ) (i : ℕ) : ℕ := nseqK (Nat.div i 1024) fun k ↦ Packed.lane (chunkOf Ls k) 16 (Nat.mod i 1024)

/-- **Value `v`'s cell**, cell `v.idx` of `Ls` (`cellAt`). -/
def cellC (Ls : List ℕ) (v : Core.V) : ℕ := cellAt Ls v.idx

theorem dropK_eq (l : List ℕ) : ∀ k, dropK l k = l.drop k
  | 0 => rfl
  | k + 1 => by
    show List.casesOn (motive := fun _ ↦ List ℕ) (dropK l k) [] (fun _ t ↦ t) = _
    rw [dropK_eq l k, ← List.tail_drop]
    cases l.drop k <;> rfl

theorem chunkOf_eq (Ls : List ℕ) (k : ℕ) : chunkOf Ls k = Ls.getD k 0 := by
  unfold chunkOf
  rw [dropK_eq, List.getD_eq_getElem?_getD, ← List.head?_drop]
  cases Ls.drop k <;> rfl

/-! ## The check -/

/-- `a && b` through a constant: the kernel unfolds it in its outer loop, so a walk whose step ends in it does not
nest a call per element. -/
def andK (a b : Bool) : Bool := Bool.rec false b a

theorem andK_eq (a b : Bool) : andK a b = (a && b) := by cases a <;> rfl

/-- The next `k` entries of `cs` (all of them, if fewer) are the first lanes of `L`, and its lanes after them `0`,
each entry counted against `n`; then `r` on the entries after them and what is left of `n`. -/
def lanesTake (r : List ℕ → ℕ → Bool) (cs : List ℕ) : ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → Bool) (fun _ n L ↦ andK (Nat.beq L 0) (r [] n))
    (fun c cs ih k n L ↦ Bool.rec
      (andK (Nat.blt 0 n) (andK (Nat.beq (Nat.mod L 65536) c) (ih (Nat.sub k 1) (Nat.sub n 1) (Nat.div L 65536))))
      (andK (Nat.beq L 0) (r (c :: cs) n)) (Nat.beq k 0)) cs

/-- The chunks `Ls` hold the cells `cs`, 1024 a chunk, and `cs` has fewer than `n` entries. The count `n` is
evaluated at each chunk (`nseqK`): a term, it would nest one subtraction deeper at each of the cells. -/
def chunksOk (Ls : List ℕ) : List ℕ → ℕ → Bool :=
  List.rec (motive := fun _ ↦ List ℕ → ℕ → Bool) (fun cs n ↦ andK (Nat.blt 0 n) cs.isEmpty)
    (fun L _ ih cs n ↦ nseqK n fun n ↦ lanesTake ih cs 1024 n L) Ls

/-- **The chunks `Ls` hold the cells `l`**, within `2 ^ indexDepth` entries. -/
def lanesOk (Ls l : List ℕ) : Bool := chunksOk Ls l 1048576

/-! ## Soundness -/

theorem lane16_lt (L i : ℕ) : Packed.lane L 16 i < 65536 := by
  rw [Packed.lane_eq]; exact Nat.mod_lt _ (by norm_num)

theorem lanesTake_spec {r : List ℕ → ℕ → Bool} : ∀ {cs : List ℕ} {k n L : ℕ}, lanesTake r cs k n L = true →
    (∀ i < k, cs.getD i 0 = Packed.lane L 16 i) ∧ min k cs.length ≤ n ∧
      r (cs.drop k) (n - min k cs.length) = true
  | [], k, n, L, h => by
    change andK (Nat.beq L 0) (r [] n) = true at h
    simp only [andK_eq, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨rfl, h⟩ := h
    refine ⟨fun i _ ↦ by simp, by simp, by simpa using h⟩
  | c :: cs, k, n, L, h => by
    change Bool.rec (andK (Nat.blt 0 n) (andK (Nat.beq (Nat.mod L 65536) c)
      (lanesTake r cs (Nat.sub k 1) (Nat.sub n 1) (Nat.div L 65536)))) (andK (Nat.beq L 0) (r (c :: cs) n))
      (Nat.beq k 0) = true at h
    cases hk : Nat.beq k 0 with
    | true =>
      rw [hk] at h
      simp only [andK_eq, Bool.and_eq_true] at h
      obtain rfl := Nat.eq_of_beq_eq_true hk
      exact ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero i), by simp, by simpa using h.2⟩
    | false =>
      rw [hk] at h
      simp only [andK_eq, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
      obtain ⟨hn, hc, hr⟩ := h
      obtain ⟨hg, hm, hr⟩ := lanesTake_spec hr
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := Nat.ne_of_beq_eq_false hk; omega⟩
      change ∀ i < k, cs.getD i 0 = Packed.lane (L / 65536) 16 i at hg
      change min k cs.length ≤ n - 1 at hm
      change r (cs.drop k) (n - 1 - min k cs.length) = true at hr
      refine ⟨fun i hi ↦ ?_, by simp only [List.length_cons]; omega, ?_⟩
      · cases i with
        | zero => rw [Packed.lane_zero_right, List.getD_cons_zero]; exact hc.symm
        | succ i => rw [Packed.lane_succ, List.getD_cons_succ]; exact hg i (by omega)
      · rw [List.drop_succ_cons, List.length_cons, show n - min (k + 1) (cs.length + 1) = n - 1 - min k cs.length by
          omega]
        exact hr

theorem chunksOk_spec : ∀ {Ls cs : List ℕ} {n : ℕ}, chunksOk Ls cs n = true →
    cs.length < n ∧ ∀ i, cs.getD i 0 = Packed.lane (Ls.getD (i / 1024) 0) 16 (i % 1024)
  | [], cs, n, h => by
    change andK (Nat.blt 0 n) cs.isEmpty = true at h
    simp only [andK_eq, Bool.and_eq_true, Nat.blt_eq, List.isEmpty_iff] at h
    obtain ⟨hn, rfl⟩ := h
    exact ⟨hn, fun i ↦ by simp⟩
  | L :: Ls, cs, n, h => by
    change nseqK n (fun n ↦ lanesTake (chunksOk Ls) cs 1024 n L) = true at h
    rw [nseqK_eq] at h
    obtain ⟨hg, hm, hr⟩ := lanesTake_spec (r := chunksOk Ls) h
    obtain ⟨hl, hg'⟩ := chunksOk_spec hr
    refine ⟨by rw [List.length_drop] at hl; omega, fun i ↦ ?_⟩
    by_cases hi : i < 1024
    · rw [hg i hi, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
      rfl
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1024 := ⟨i - 1024, by omega⟩
      rw [Nat.add_div_right _ (by norm_num), Nat.add_mod_right, List.getD_cons_succ, ← hg' j,
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm 1024 j]

/-- **Lanes read the cells**: `lanesOk Ls l` gives `CellsOk (cellC Ls) l`. -/
theorem cellsOk_lanes {Ls l : List ℕ} (h : lanesOk Ls l = true) : CellsOk (cellC Ls) l := by
  obtain ⟨hn, hg⟩ := chunksOk_spec h
  have hlen : l.length < 2 ^ indexDepth := by unfold indexDepth; exact hn
  refine ⟨hlen, fun c hc ↦ ?_, funext fun v ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have := hg i
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
    have := lane16_lt (Ls.getD (i / 1024) 0) (i % 1024)
    unfold indexDepth
    omega
  · rw [cellC, cellAt, nseqK_eq]
    show Packed.lane (chunkOf Ls (v.idx / 1024)) 16 (v.idx % 1024) = _
    rw [chunkOf_eq, ← hg, cellOf, getF_eq, get_mkT _ _ hlen, List.getD_eq_getElem?_getD]

end
end LeanVM.Guest.Emit
