module

public import X86.Pilot.LayoutOfIface

/-!
# `cpu::layout::layout_of`: one table's turn, its steps

The turn (block 5 at table `t` to block 5 at `t + 1`, or block 42) as a chain of cuts, each step a hypothesis to
prove apart (`Parts`), joined by `turnOk_of` with the turn's three loops. The cuts, by the directive they sit at:

- `p55`: back from `Table::padding` (from the head, `s50`);
- `hd i` (94, `.L43`): flush `i`'s head (from `p55`, `s55`: the bases, the flush array, the two empty
  `Vec<Vec<Coord>>`s); `mc i` (101): back from `memcpy` of its 16 `C`s;
- `pl i j` (107, `.L44`): the pull loop's head at entry `j < 2` (from `mc i`, `s101`);
- `r1 i` (141): back from the push side's `from_iter`; `g1 i` (145): back from its `grow_one`;
- `r2 i` (169): back from the pulled side's `from_iter`; `g2 i` (174): back from its `grow_one`;
- `al` (227): back from `__rust_alloc` of the count columns' `Vec<Vec<Coord>>` (after the last flush);
- `cl j` (242, `.L59`): the count columns' head at column `j`; `cm j` (245): back from its `malloc(32)`;
- `b1`, `b2`, `b3` (280, 289, 298): back from the three `table_blocks`; `fr` (302): back from `free` of the padding
  row; then the next head or block 42 (`out`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym

@[expose] public section

section
variable [AllocModel] [XHost]

/-- Past the turn: the next table's head, or block 42 after the last. -/
def TOut (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop :=
  (t + 1 < 6 ∧ AtL3 k m (t + 1) st) ∨ (t + 1 = 6 ∧ At42 k m st)

/-- **The turn's cuts and steps** at table `t`: `nF` flushes, `nC` count columns, a predicate per cut, a step per
edge. -/
structure Parts (k : Nat) (m : MachineData) (t : Nat) where
  nF : Nat
  nC : Nat
  p55 : MachineState → Prop
  hd : Nat → MachineState → Prop
  mc : Nat → MachineState → Prop
  pl : Nat → Nat → MachineState → Prop
  r1 : Nat → MachineState → Prop
  g1 : Nat → MachineState → Prop
  r2 : Nat → MachineState → Prop
  g2 : Nat → MachineState → Prop
  al : MachineState → Prop
  cl : Nat → MachineState → Prop
  cm : Nat → MachineState → Prop
  b1 : MachineState → Prop
  b2 : MachineState → Prop
  b3 : MachineState → Prop
  fr : MachineState → Prop
  nF0 : 0 < nF
  nC0 : 0 < nC
  s50 : ∀ st, AtL3 k m t st → Eventually stepX p55 st
  s55 : ∀ st, p55 st → Eventually stepX (hd 0) st
  s94 : ∀ i st, i < nF → hd i st → Eventually stepX (mc i) st
  s101 : ∀ i st, i < nF → mc i st → Eventually stepX (pl i 0) st
  s107 : ∀ i j st, i < nF → j < 2 → pl i j st →
    Eventually stepX (fun s => (j + 1 < 2 ∧ pl i (j + 1) s) ∨ r1 i s) st
  s141 : ∀ i st, i < nF → r1 i st → Eventually stepX (fun s => g1 i s ∨ r2 i s) st
  s145 : ∀ i st, i < nF → g1 i st → Eventually stepX (r2 i) st
  s169 : ∀ i st, i < nF → r2 i st →
    Eventually stepX (fun s => g2 i s ∨ (i + 1 < nF ∧ hd (i + 1) s) ∨ (i + 1 = nF ∧ al s)) st
  s174 : ∀ i st, i < nF → g2 i st →
    Eventually stepX (fun s => (i + 1 < nF ∧ hd (i + 1) s) ∨ (i + 1 = nF ∧ al s)) st
  s227 : ∀ st, al st → Eventually stepX (cl 0) st
  s242 : ∀ j st, j < nC → cl j st → Eventually stepX (cm j) st
  s245 : ∀ j st, j < nC → cm j st →
    Eventually stepX (fun s => (j + 1 < nC ∧ cl (j + 1) s) ∨ (j + 1 = nC ∧ b1 s)) st
  s280 : ∀ st, b1 st → Eventually stepX b2 st
  s289 : ∀ st, b2 st → Eventually stepX b3 st
  s298 : ∀ st, b3 st → Eventually stepX (fun s => fr s ∨ TOut k m t s) st
  s302 : ∀ st, fr st → Eventually stepX (TOut k m t) st

namespace Parts

variable {k : Nat} {m : MachineData} {t : Nat} (P : Parts k m t)

/-- The pull loop: from entry `j` to back from the push side's `from_iter`. -/
theorem pull {i : Nat} (hi : i < P.nF) :
    ∀ n j st, j + n = 2 → j < 2 → P.pl i j st → Eventually stepX (P.r1 i) st
  | 0, _, _, hn, hj, _ => absurd hj (by omega)
  | n + 1, j, st, hn, hj, h => (P.s107 i j st hi hj h).bind fun s h' => by
    rcases h' with ⟨h1, h'⟩ | h'
    · exact pull hi n (j + 1) s (by omega) h1 h'
    · exact .done _ h'

/-- One flush: from its head to the next head, or to back from `__rust_alloc` after the last. -/
theorem flush {i : Nat} (hi : i < P.nF) (st : MachineState) (h : P.hd i st) :
    Eventually stepX (fun s => (i + 1 < P.nF ∧ P.hd (i + 1) s) ∨ (i + 1 = P.nF ∧ P.al s)) st :=
  (P.s94 i st hi h).bind fun s1 h1 => (P.s101 i s1 hi h1).bind fun s2 h2 =>
    (P.pull hi 2 0 s2 rfl (by decide) h2).bind fun s3 h3 => (P.s141 i s3 hi h3).bind fun s4 h4 => by
      have hr2 : Eventually stepX (P.r2 i) s4 := by
        rcases h4 with h4 | h4
        · exact P.s145 i s4 hi h4
        · exact .done _ h4
      refine hr2.bind fun s5 h5 => (P.s169 i s5 hi h5).bind fun s6 h6 => ?_
      rcases h6 with h6 | h6
      · exact P.s174 i s6 hi h6
      · exact .done _ h6

/-- The flushes: from flush `i`'s head, `n` left, to back from `__rust_alloc`. -/
theorem flushes : ∀ n i st, i + n = P.nF → i < P.nF → P.hd i st → Eventually stepX P.al st
  | 0, i, _, hn, hi, _ => absurd hi (by omega)
  | n + 1, i, st, hn, hi, h => (P.flush hi st h).bind fun s h' => by
    rcases h' with ⟨h1, h'⟩ | ⟨_, h'⟩
    · exact flushes n (i + 1) s (by omega) h1 h'
    · exact .done _ h'

/-- The count columns: from column `j`'s head, `n` left, to back from the first `table_blocks`. -/
theorem cols : ∀ n j st, j + n = P.nC → j < P.nC → P.cl j st → Eventually stepX P.b1 st
  | 0, j, _, hn, hj, _ => absurd hj (by omega)
  | n + 1, j, st, hn, hj, h => (P.s242 j st hj h).bind fun s1 h1 => (P.s245 j s1 hj h1).bind fun s h' => by
    rcases h' with ⟨h2, h'⟩ | ⟨_, h'⟩
    · exact cols n (j + 1) s (by omega) h2 h'
    · exact .done _ h'

include P in
/-- **The turn** from its parts. -/
theorem turn (st : MachineState) (h : AtL3 k m t st) : Eventually stepX (TOut k m t) st :=
  (P.s50 st h).bind fun s1 h1 => (P.s55 s1 h1).bind fun s2 h2 =>
    (P.flushes P.nF 0 s2 (Nat.zero_add _) P.nF0 h2).bind fun s3 h3 => (P.s227 s3 h3).bind fun s4 h4 =>
      (P.cols P.nC 0 s4 (Nat.zero_add _) P.nC0 h4).bind fun s5 h5 => (P.s280 s5 h5).bind fun s6 h6 =>
        (P.s289 s6 h6).bind fun s7 h7 => (P.s298 s7 h7).bind fun s8 h8 => by
          rcases h8 with h8 | h8
          · exact P.s302 s8 h8
          · exact .done _ h8

end Parts

/-- **`TurnOk` from each table's parts.** -/
theorem turnOk_of {k : Nat} (hP : ∀ m, Pre m → ∀ t, t < 6 → Nonempty (Parts k m t)) : TurnOk k :=
  fun m hpre t st h => (hP m hpre t h.t6).elim fun P => P.turn st h

end

end

end X86.Pilot.LayoutOf
