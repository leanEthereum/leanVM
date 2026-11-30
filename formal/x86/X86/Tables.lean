module

public import Kraken.X64.Syntax

/-!
# The program's computed tables

Data `lake exe ingest` writes as a Lean computation rather than as its bytes: `isa::g_pow`'s two tables of `2^16`
powers in `K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)`, `G_LOW[i] = x^i` and `G_HIGH[i] = x^(2^16 i)`, each a
little-endian `u64` per entry. `print-code` prints these bytes, which `link_check.py` compares with the binary's.
-/

namespace X86.Tables

@[expose] public section

/-- `x * v` in `K`. -/
def timesX (v : UInt64) : UInt64 := (v <<< 1) ^^^ (if v >>> 63 == 1 then 0x1B else 0)

/-- `a * b` in `K`, by shift and add. -/
def mul (a b : UInt64) : UInt64 :=
  ((List.range 64).foldl (fun (acc, a) i => (if (b >>> i.toUInt64) &&& 1 == 1 then acc ^^^ a else acc, timesX a))
    (0, a)).1

/-- `step^i` for `i < 2^16`. -/
def powers (step : UInt64) : Array UInt64 :=
  (List.range (2 ^ 16 - 1)).foldl (fun t _ => t.push (mul t.back! step)) #[1]

/-- The little-endian bytes of the words. -/
def bytes (ws : Array UInt64) : ByteArray :=
  ⟨ws.flatMap fun w => (List.range 8).toArray.map fun k => (w >>> (8 * k).toUInt64).toUInt8⟩

/-- `G_LOW`: `x^i` for `i < 2^16`. -/
def gLow : ByteArray := bytes (powers 2)

/-- `G_HIGH`: `x^(2^16 i)` for `i < 2^16`. -/
def gHigh : ByteArray := bytes (powers (timesX ((powers 2).back!)))

theorem powers_size (step : UInt64) : (powers step).size = 2 ^ 16 := by
  have h : ∀ (l : List Nat) (t : Array UInt64),
      (l.foldl (fun t _ => t.push (mul t.back! step)) t).size = t.size + l.length := by
    intro l
    induction l with
    | nil => simp
    | cons _ l ih => intro t; simp only [List.foldl_cons, ih, Array.size_push, List.length_cons]; omega
  simp [powers, h]

theorem bytes_size (ws : Array UInt64) : (bytes ws).size = 8 * ws.size := by
  rcases ws with ⟨l⟩
  simp only [bytes, ByteArray.size, List.size_toArray]
  rw [← Array.length_toList, Array.toList_flatMap]
  have hr : ∀ n, (List.replicate n 8).sum = 8 * n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.sum_cons, ih]; omega
  simp only [List.length_flatMap, Array.toList_map, List.length_map, List.length_range, List.map_const', hr]

theorem gLow_size : gLow.size = 524288 := by rw [gLow, bytes_size, powers_size]

theorem gHigh_size : gHigh.size = 524288 := by rw [gHigh, bytes_size, powers_size]

end

end X86.Tables
