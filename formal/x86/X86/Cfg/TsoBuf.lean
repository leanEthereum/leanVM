module

public import X86.Cfg.TsoState

/-!
# Store buffers: what a thread sees, and what a flush changes

The algebra of `TsoState`'s buffers, independent of the instructions:

* a view is memory under the newest buffered byte (`getElem?_bufMem`);
* **a thread's own flush is invisible to it** (`bufMem_flush_atomic`, `bufMem_flush_byte`, `bufMem_flush_empty`):
  its view is the same before and after, whatever part of its oldest entry reached memory;
* **a flush is invisible to every other thread outside the flushed bytes** (`getElem?_bufMem_congr` with
  `getElem?_union_of_not_mem`, `getElem?_insert_ne`): so a flush commutes with any step that does not touch them;
* **an instruction's entry makes its view Kraken's outcome** (`bufMem_push_entryOf`): appending what the
  instruction wrote to the buffer gives the thread exactly the memory Kraken's step computed.
-/

namespace X86.Conc

open Std

@[expose] public section

/-- The newest buffered byte at `p`. -/
def bufGet : List Entry → BitVec 64 → Option UInt8
  | [], _ => none
  | e :: es, p => (bufGet es p).or e.bytes[p]?

/-- A buffer's size: one more than each entry's byte count, which every flush decreases. -/
def bufSize : List Entry → Nat
  | [] => 0
  | e :: es => e.bytes.size + 1 + bufSize es

theorem getElem?_bufMem (es : List Entry) (m : DataMem) (p : BitVec 64) :
    (bufMem es m)[p]? = (bufGet es p).or m[p]? := by
  induction es generalizing m with
  | nil => rfl
  | cons e es ih =>
    simp only [bufMem, bufGet, ih, ExtHashMap.getElem?_union, Option.or_assoc]

theorem bufMem_append (es : List Entry) (e : Entry) (m : DataMem) : bufMem (es ++ [e]) m = bufMem es m ∪ e.bytes := by
  induction es generalizing m with
  | nil => rfl
  | cons f es ih => exact ih _

theorem getElem?_bufMem_push (b : List Entry) (e : Entry) (m : DataMem) (p : BitVec 64) :
    (bufMem (pushEntry b e) m)[p]? = e.bytes[p]?.or (bufMem b m)[p]? := by
  unfold pushEntry
  split
  · rename_i h
    rw [ExtHashMap.isEmpty_iff.mp h, ExtHashMap.getElem?_empty, Option.none_or]
  · rw [bufMem_append, ExtHashMap.getElem?_union]

/-- Memories agreeing at `p` agree at `p` under any buffer. -/
theorem getElem?_bufMem_congr (es : List Entry) {m m' : DataMem} {p : BitVec 64} (h : m[p]? = m'[p]?) :
    (bufMem es m)[p]? = (bufMem es m')[p]? := by
  rw [getElem?_bufMem, getElem?_bufMem, h]

theorem getElem?_union_of_not_mem {m e : DataMem} {p : BitVec 64} (h : p ∉ e) : (m ∪ e)[p]? = m[p]? := by
  rw [ExtHashMap.getElem?_union, ExtHashMap.getElem?_eq_none h, Option.none_or]

theorem getElem?_insert_ne {m : DataMem} {p q : BitVec 64} {b : UInt8} (h : p ≠ q) : (m.insert p b)[q]? = m[q]? := by
  rw [ExtHashMap.getElem?_insert]
  simp [h]

/-! ## A thread's own flush -/

/-- An atomic flush leaves the thread's view as it was. -/
theorem bufMem_flush_atomic (e : Entry) (es : List Entry) (m : DataMem) :
    bufMem es (m ∪ e.bytes) = bufMem (e :: es) m := rfl

/-- Dropping an empty entry leaves the view as it was. -/
theorem bufMem_flush_empty {e : Entry} (h : e.bytes.isEmpty = true) (es : List Entry) (m : DataMem) :
    bufMem es m = bufMem (e :: es) m := by
  apply ExtHashMap.ext_getElem?
  intro q
  rw [getElem?_bufMem, getElem?_bufMem, bufGet, ExtHashMap.isEmpty_iff.mp h, ExtHashMap.getElem?_empty,
    Option.or_none]

/-- The rest of an entry after its byte at `p` reached memory. -/
def restAfter (e : Entry) (es : List Entry) (p : BitVec 64) : List Entry :=
  if (e.bytes.erase p).isEmpty then es else { e with bytes := e.bytes.erase p } :: es

/-- A byte's flush leaves the thread's view as it was. -/
theorem bufMem_flush_byte {e : Entry} {p : BitVec 64} {b : UInt8} (h : e.bytes[p]? = some b) (es : List Entry)
    (m : DataMem) : bufMem (restAfter e es p) (m.insert p b) = bufMem (e :: es) m := by
  apply ExtHashMap.ext_getElem?
  intro q
  have hi : (m.insert p b)[q]? = if p = q then some b else m[q]? := by
    rw [ExtHashMap.getElem?_insert]
    simp
  unfold restAfter
  split
  · rename_i he
    have hq : ∀ q, q ≠ p → e.bytes[q]? = none := fun q hq ↦ by
      have := congrArg (·[q]?) (ExtHashMap.isEmpty_iff.mp he)
      simp only [ExtHashMap.getElem?_erase, ExtHashMap.getElem?_empty] at this
      simpa [Ne.symm hq] using this
    rw [getElem?_bufMem, getElem?_bufMem, bufGet, Option.or_assoc, hi]
    congr 1
    by_cases hpq : p = q
    · subst hpq
      rw [h]
      simp
    · rw [hq q (Ne.symm hpq), Option.none_or]
      simp [hpq]
  · rw [getElem?_bufMem, getElem?_bufMem, bufGet, bufGet, Option.or_assoc, Option.or_assoc, hi,
      ExtHashMap.getElem?_erase]
    congr 1
    by_cases hpq : p = q
    · subst hpq
      rw [h]
      simp
    · simp [hpq]

/-- A byte's flush shrinks the buffer. -/
theorem bufSize_restAfter {e : Entry} {p : BitVec 64} {b : UInt8} (h : e.bytes[p]? = some b) (es : List Entry) :
    bufSize (restAfter e es p) < bufSize (e :: es) := by
  have hm : p ∈ e.bytes := ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h]; rfl)
  have hs : (e.bytes.erase p).size + 1 = e.bytes.size := by
    simp only [ExtHashMap.size_erase, hm, ↓reduceIte]
    have : e.bytes.size ≠ 0 := fun h0 ↦ by
      rw [← ExtHashMap.eq_empty_iff_size_eq_zero] at h0
      rw [h0] at hm
      exact ExtHashMap.not_mem_empty hm
    omega
  unfold restAfter
  split <;> simp only [bufSize] <;> omega

/-! ## An instruction's entry -/

/-- **Appending what an instruction wrote gives the thread Kraken's outcome**: from the view `V = bufMem b m`, if
Kraken's step reached memory `D` keeping every byte of `V`, the view after appending `entryOf t V D` is `D`. -/
theorem bufMem_push_entryOf [Host] (t : Thread) {b : List Entry} {m D : DataMem} (hk : Kept (bufMem b m) D) :
    bufMem (pushEntry b (entryOf t (bufMem b m) D)) m = D := by
  apply ExtHashMap.ext_getElem?
  intro p
  rw [getElem?_bufMem_push]
  simp only [entryOf, ExtHashMap.getElem?_filter']
  cases hw : written t (bufMem b m) D p
  · simp only [written, Bool.or_eq_false_iff, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at hw
    rw [hw.2]
    cases (bufMem b m)[p]? <;> simp
  · cases hd : D[p]? with
    | some v => rfl
    | none =>
      simp only [Option.filter_none, Option.none_or]
      cases hv : (bufMem b m)[p]? with
      | none => rfl
      | some v =>
        have := hk p (by simp [hv])
        simp [hd] at this

end

end X86.Conc
