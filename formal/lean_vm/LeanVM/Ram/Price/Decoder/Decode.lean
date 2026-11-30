module

public import LeanVM.Ram.Price.Decoder.Replay
public import LeanVM.Guest.DecodeR.Decode2

/-!
# The fast decoder's prices

**`decodeR2.priceModel_le`**: the fast decoder (`Guest/DecodeR/Decode2.lean`) on the RAM, from a
dictionary whose two tables are empty, its readers' price `R` and the powers table's (`genPows`,
built once) `Gp` parameters, `Dl` the price of the fallback logarithm `dl₀`:

  `decodeR2.priceModel ≤ (180422 + 8·Dl)·S + 700·2^κ + 700·2^ℓ + 13847·nFns + 176089 + 8·Dl
    + Gp + R`,

`S` the steps, `2^κ` the memory's words, `ℓ` the program's log-size, at most `2^63` powers. The
terms:

* `700` a power of `g` in the lane table (`powTableD`, its size `2^max(κ, ℓ) ≤ 2^κ + 2^ℓ`),
  `13847` a function in the pc table (`fillPcs`);
* per step at most `180422 + 8·Dl` (`replayR.priceModel_le`): the step `4913`, the state filed
  `175104 + 8·Dl`, which is the pc table's read and at most one function entered at the pc: its
  key read and packed off the frame `141029` (`66` words, `1695 + 6s` a word onto `s` digits, of
  which `896` the read), the map's read and write `878`, the precondition `31669 + 8·Dl`.

The readers reach frames through the entry map (`frR`): a lookup of a key of `w` words costs at
most `8w² + 1380w + 2057` (`frR.priceModel_le`).
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Ram LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Located

@[expose] public section

/-- **`tablesR d κ prog`**: the lane table's size `2^max(κ, ℓ)` (`1 <<< m`, `m < 64`), its fill,
the pc table's fill. -/
def tablesR.priceModel (d : Dict) (κ : ℕ) (prog : LeanIsaProgram) : ℕ :=
  Price.field + 2 * Glue.wide + Price.call 5 + powTableD.priceModel (2 ^ max κ prog.logSize) +
    Price.call 3 +
    fillPcs.priceModel (powTableD tagLanes d (2 ^ max κ prog.logSize) 0 1) 0 nFns + Price.body

/-- **`decodeR2 d dl₀ prog L S`**, its readers' price `R`, the powers table's `Gp`: the tables,
the replay of `S` steps from the initial state, the readers, the decoding's record. -/
noncomputable def decodeR2.priceModel (Dl Gp R : ℕ) (d : Dict) (dl₀ : K → Option ℕ)
    (prog : LeanIsaProgram) {κ : ℕ} (L : MemoryImage κ) (S : ℕ) : ℕ :=
  Gp + Price.call 3 + tablesR.priceModel d κ prog + Price.ctor 2 + Price.call 7 +
    replayR.priceModel Dl dl₀ prog L Fast.genPows S (tablesR d κ prog) Registers.initial +
    Price.letIn + R + Price.ctor 3 + Price.body

theorem pow_max_le (a b : ℕ) : 2 ^ max a b ≤ 2 ^ a + 2 ^ b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact Nat.le_add_left _ _
  · rw [max_eq_left h]; exact Nat.le_add_right _ _

/-- **The tables: `700` a power, `13847` a function.** -/
theorem tablesR.priceModel_le (d : Dict) (κ : ℕ) (prog : LeanIsaProgram) :
    tablesR.priceModel d κ prog ≤ 700 * 2 ^ κ + 700 * 2 ^ prog.logSize + 13847 * nFns + 493 := by
  have h1 := fillPcs.priceModel_le nFns 0 (powTableD tagLanes d (2 ^ max κ prog.logSize) 0 1)
  have h2 := pow_max_le κ prog.logSize
  simp only [tablesR.priceModel, powTableD.priceModel_eq, Glue.values]
  omega

/-- **The fast decoder's price**: `180422 + 8·Dl` a step, `700` a word of memory and of code,
`13847` a function, `176089 + 8·Dl` once, the powers table's and the readers'. -/
theorem decodeR2.priceModel_le (Dl Gp R : ℕ) {d : Dict} (hl : Fresh d tagLanes)
    (he : Fresh d tagEntries) (dl₀ : K → Option ℕ) (prog : LeanIsaProgram) {κ : ℕ}
    (L : MemoryImage κ) (S : ℕ) (hm : max κ prog.logSize < 64) :
    decodeR2.priceModel Dl Gp R d dl₀ prog L S ≤
      (180422 + 8 * Dl) * S + 700 * 2 ^ κ + 700 * 2 ^ prog.logSize + 13847 * nFns +
        (176089 + 8 * Dl) + Gp + R := by
  have hN : 2 ^ max κ prog.logSize ≤ 2 ^ 64 - 1 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show max κ prog.logSize ≤ 63 by omega)
    omega
  have h1 := replayR.priceModel_le Dl dl₀ prog L Fast.genPows S Registers.initial
    (tablesR_ok hl he hN).2.1
  have h2 := tablesR.priceModel_le d κ prog
  simp only [decodeR2.priceModel, Glue.values]
  omega

end

end LeanVM.Guest.DecodeR
