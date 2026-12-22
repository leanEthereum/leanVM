module

public import ProverAsm.Bus.X64.Sort.InsUU.Cuts
public import ProverAsm.Bus.X64.Sort.Kit
public import ProverAsm.Model.Sort.Insert

/-!
# `insertion_sort_shift_left<(usize, usize)>`: the facts its cuts carry

Over the slice `v` (RDI at the entry) of the `n` pairs `xs`. At step `i` (`Outer`) the slice holds `L`: its first `i`
a permutation of `xs`' first `i`, sorted by `LexLe`, the rest `xs`'; ghost 20 is `v + 16 i`, RAX (21) `16 i`, RSI (18)
the slice's end. The step takes `tmp = L[i]` (RDX and R8, ghosts 22 and 23, `Tmp`) out; the inner loop (`Inner`) moves
the hole left (`holeAt`), every element it passed above `tmp`. The code's compare is `lessF`, `<` on pairs as a byte.
-/

namespace ProverAsm.Bus.X64.Sort.InsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort

set_option Elab.async false

@[expose] public section

/-- `insertion_sort_shift_left<(usize, usize)>`'s precondition (`InsertionUUSpec`'s). -/
abbrev Pre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (xs : List (Nat × Nat)) (m : MachineData) : Prop :=
  SortPre rt S σ PairAt 16 2 xs m

/-- The outer memory and the heap part. -/
abbrev Out (S : Nat) (m0 : MachineData) := Sort.Out S 0 m0
abbrev Hs (m0 : MachineData) (n : Nat) := Sort.Hs m0 16 n

/-- The one area whose bytes are regions: the slice. -/
def areas (xs : List (Nat × Nat)) (m0 : MachineData) : List (BitVec 64 × Nat) := [(reg m0 .rdi, 16 * xs.length)]

/-- `tmp = L[i]`'s words at ghosts 22 and 23. -/
def Tmp (i : Nat) (L : List (Nat × Nat)) (g : Nat → BitVec 64) : Prop :=
  (g 22).toNat = (L.getD i default).1 ∧ (g 23).toNat = (L.getD i default).2

section
variable (rt : Runtime) (σ : RtState) (xs : List (Nat × Nat)) (m0 : MachineData)

/-- What every cut keeps: the direction flag, the runtime's invariant, the slice's end. -/
def Base (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ rt.Inv σ d.dmem ∧ g 18 = reg m0 .rdi + BitVec.ofNat 64 (16 * xs.length)

/-- Step `i` of the outer loop over `L`. -/
def Outer (i : Nat) (L : List (Nat × Nat)) (g : Nat → BitVec 64) : Prop :=
  1 ≤ i ∧ i < xs.length ∧ g 20 = reg m0 .rdi + BitVec.ofNat 64 (16 * i) ∧ g 21 = BitVec.ofNat 64 (16 * i) ∧
    L.length = xs.length ∧ L.drop i = xs.drop i ∧ (L.take i).Perm (xs.take i) ∧ (L.take i).Pairwise LexLe

/-- The inner loop down to `p`: `tmp`, below every element from `p - 1` to `i`. -/
def Inner (i : Nat) (L : List (Nat × Nat)) (p : Nat) (g : Nat → BitVec 64) : Prop :=
  Outer xs m0 i L g ∧ 1 ≤ p ∧ p ≤ i ∧ Tmp i L g ∧
    ∀ r, p - 1 ≤ r → r < i → LexLe (L.getD i default) (L.getD r default)

/-- The outer loop's head: `L[i - 1]` at ghost 19. -/
def PH (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ xs m0 g d ∧ ∃ i L, Outer xs m0 i L g ∧ g 19 = reg m0 .rdi + BitVec.ofNat 64 (16 * (i - 1)) ∧
    ElemsAt PairAt 16 d.dmem (reg m0 .rdi) L

/-- The inner copy of `L[p - 1]` (at ghost 25) to the hole at `p` (ghost 24 `16 p`). -/
def PI (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ xs m0 g d ∧ ∃ i L p y, Inner xs m0 i L p g ∧ g 24 = BitVec.ofNat 64 (16 * p) ∧
    g 25 = reg m0 .rdi + BitVec.ofNat 64 (16 * (p - 1)) ∧
    ElemsAt PairAt 16 d.dmem (reg m0 .rdi) (holeAt L p i y)

/-- The inner compare: the hole at `h ≥ 1`, `L[h - 1]` at ghost 27. -/
def PK (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ xs m0 g d ∧ ∃ i L h, Inner xs m0 i L (h + 1) g ∧ 1 ≤ h ∧ g 24 = BitVec.ofNat 64 (16 * (h + 1)) ∧
    g 27 = reg m0 .rdi + BitVec.ofNat 64 (16 * (h - 1)) ∧
    ElemsAt PairAt 16 d.dmem (reg m0 .rdi) (holeAt L h i (L.getD h default))

/-- The insert: the hole at `h` (ghost 26), `L[h - 1]` not above `tmp`, `L[h..i)` above. -/
def PT (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ xs m0 g d ∧ ∃ i L h y, Outer xs m0 i L g ∧ h ≤ i ∧ Tmp i L g ∧
    g 26 = reg m0 .rdi + BitVec.ofNat 64 (16 * h) ∧ ElemsAt PairAt 16 d.dmem (reg m0 .rdi) (holeAt L h i y) ∧
    (0 < h → LexLe (L.getD (h - 1) default) (L.getD i default)) ∧
    ∀ r, h ≤ r → r < i → LexLe (L.getD i default) (L.getD r default)

end

/-! ## The compare -/

instance : DecidableRel LexLe := fun x y => inferInstanceAs (Decidable (x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 ≤ y.2))

/-- `is_less(a, b)` on pairs as the code computes it: the byte `1` or `0`. -/
def lessF (a0 a1 b0 b1 : Sym) : Sym :=
  .ite (.cmp .eq .W64 a0 b0)
    (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 a1 b1) (.lit 1) (.lit 0))))
    (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 a0 b0) (.lit 1) (.lit 0))))

theorem flag_val (p : Bool) :
    UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
      (if p = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) =
      if p = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0 := by
  cases p <;> decide

theorem beq_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h]
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact h this

section
variable [Kraken.Labels] {env : Env} {a0 a1 b0 b1 : Sym} {x y : Nat × Nat}

/-- **The compare's byte**: `0` when `y ≤ x`, else `1`. -/
theorem lessF_eval (hx : x.1 < 2 ^ 64 ∧ x.2 < 2 ^ 64) (hy : y.1 < 2 ^ 64 ∧ y.2 < 2 ^ 64)
    (ha0 : a0.eval env = BitVec.ofNat 64 x.1) (ha1 : a1.eval env = BitVec.ofNat 64 x.2)
    (hb0 : b0.eval env = BitVec.ofNat 64 y.1) (hb1 : b1.eval env = BitVec.ofNat 64 y.2) :
    (lessF a0 a1 b0 b1).eval env = if LexLe y x then BitVec.ofNat 64 0 else BitVec.ofNat 64 1 := by
  simp only [lessF, Sym.eval, SBool.eval, ha0, ha1, hb0, hb1, Coarsen.eq64, Coarsen.ult64, flag_val,
    beq_ofNat hx.1 hy.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hx.2,
    Nat.mod_eq_of_lt hy.1, Nat.mod_eq_of_lt hy.2]
  rcases Nat.lt_trichotomy x.1 y.1 with h | h | h
  · rw [ite_eq_right (show ¬LexLe y x by unfold LexLe; omega)]
    simp [show x.1 ≠ y.1 by omega, h]
  · by_cases h' : x.2 < y.2
    · rw [ite_eq_right (show ¬LexLe y x by unfold LexLe; omega)]
      simp [h, h']
    · rw [ite_eq_left (show LexLe y x by unfold LexLe; omega)]
      simp [h, h']
  · rw [ite_eq_left (show LexLe y x by unfold LexLe; omega)]
    simp [show x.1 ≠ y.1 by omega, show ¬x.1 < y.1 by omega]

/-- The outer compare's branch, `jne` on the byte against `1`: `tmp` not below. -/
theorem condH (hx : x.1 < 2 ^ 64 ∧ x.2 < 2 ^ 64) (hy : y.1 < 2 ^ 64 ∧ y.2 < 2 ^ 64)
    (ha0 : a0.eval env = BitVec.ofNat 64 x.1) (ha1 : a1.eval env = BitVec.ofNat 64 x.2)
    (hb0 : b0.eval env = BitVec.ofNat 64 y.1) (hb1 : b1.eval env = BitVec.ofNat 64 y.2) :
    (SBool.not (SBool.cmp .eq .W8 (lessF a0 a1 b0 b1) (.lit 1))).eval env = decide (LexLe y x) := by
  simp only [SBool.eval, Sym.eval]
  rw [lessF_eval hx hy ha0 ha1 hb0 hb1]
  by_cases h : LexLe y x
  · rw [ite_eq_left h, decide_eq_true h]; rfl
  · rw [ite_eq_right h, decide_eq_false h]; rfl

/-- The inner compare's branch, `jne` on the byte tested: `tmp` below. -/
theorem condK (hx : x.1 < 2 ^ 64 ∧ x.2 < 2 ^ 64) (hy : y.1 < 2 ^ 64 ∧ y.2 < 2 ^ 64)
    (ha0 : a0.eval env = BitVec.ofNat 64 x.1) (ha1 : a1.eval env = BitVec.ofNat 64 x.2)
    (hb0 : b0.eval env = BitVec.ofNat 64 y.1) (hb1 : b1.eval env = BitVec.ofNat 64 y.2) :
    (SBool.not (SBool.cmp .eq .W8 (.bin .and .W8 (lessF a0 a1 b0 b1) (lessF a0 a1 b0 b1)) (.lit 0))).eval env =
      !decide (LexLe y x) := by
  simp only [SBool.eval, Sym.eval]
  rw [lessF_eval hx hy ha0 ha1 hb0 hb1]
  by_cases h : LexLe y x
  · rw [ite_eq_left h, decide_eq_true h]; rfl
  · rw [ite_eq_right h, decide_eq_false h]; rfl

end

/-! ## The slice's pairs -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {xs : List (Nat × Nat)} {m0 : MachineData}

/-- The areas: off the stack, data memory at the entry. -/
theorem areas_ok (hpre : Pre rt S σ xs m0) :
    ∀ x ∈ areas xs m0, OffStack m0 S x.1 x.2 ∧ Mapped m0.dmem x.1 x.2 := by
  intro x hx
  simp only [areas, List.mem_singleton] at hx
  subst hx
  refine ⟨(slice_facts hpre).1, fun i hi => ?_⟩
  have := hpre.2.1 (i / 16) (by omega)
  by_cases h : i % 16 < 8
  · have hb := bytes_of_usizeAt this.1 (i % 16) h
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * (i / 16) + i % 16 = i by omega] at hb
    rw [hb]; rfl
  · have hb := bytes_of_usizeAt this.2 (i % 16 - 8) (by omega)
    rw [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      show 16 * (i / 16) + (8 + (i % 16 - 8)) = i by omega] at hb
    rw [hb]; rfl

variable {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **A pair read** through region 1 at element `p0`: element `p0 + j`'s words at `16 j` and `16 j + 8`. -/
theorem pair_loads {L : List (Nat × Nat)} {p0 j n : Nat}
    (hb : (c.envAt k g st.data).regions[1]? = some (reg m0 .rdi + BitVec.ofNat 64 (16 * p0), n))
    (hv : ElemsAt PairAt 16 st.data.dmem (reg m0 .rdi) L) (hj : p0 + j < L.length) :
    (c.envAt k g st.data).load 1 (16 * j) 8 = BitVec.ofNat 64 (L.getD (p0 + j) default).1 ∧
      (c.envAt k g st.data).load 1 (16 * j + 8) 8 = BitVec.ofNat 64 (L.getD (p0 + j) default).2 := by
  have h := hv (p0 + j) hj
  rw [← getD_eq hj] at h
  obtain ⟨h1, h2⟩ := h
  simp only [off] at h1 h2
  rw [addr_add] at h2
  refine ⟨Coarsen.load_usize hb ?_, Coarsen.load_usize hb ?_⟩
  · show UsizeAt st.data.dmem _ _
    rw [addr_add, ← Nat.mul_add]; exact h1
  · show UsizeAt st.data.dmem _ _
    rw [addr_add, ← Nat.add_assoc, ← Nat.mul_add]; exact h2

omit [Host] in
/-- A pair's words are below `2^64`. -/
theorem pair_lt {d : DataMem} {L : List (Nat × Nat)} (hv : ElemsAt PairAt 16 d (reg m0 .rdi) L) {r : Nat}
    (hr : r < L.length) : (L.getD r default).1 < 2 ^ 64 ∧ (L.getD r default).2 < 2 ^ 64 := by
  rw [getD_eq hr]
  exact ⟨(hv r hr).1.1, (hv r hr).2.1⟩

/-- **A pair stored** in the slice's element `q` by a leaf whose only writes are its 16 bytes, at `o` in region 1. -/
theorem pair_store (hpre : Pre rt S σ xs m0)
    (hA : At2 k m0 0 (Out S m0) (Hs m0 xs.length) c P g st) {q o p0 n1 : Nat} {L : List (Nat × Nat)}
    (hb1 : (c.envAt k g st.data).regions[1]? = some (reg m0 .rdi + BitVec.ofNat 64 (16 * p0), n1))
    (hq : 16 * p0 + o = 16 * q) (hon : o + 16 ≤ n1) (hp : q < L.length) (hL : L.length = xs.length)
    {st' : MachineState} {Sy : SState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy [(1, o, o + 16)] = true) {v1 v2 : Sym}
    (hw1 : ∀ t < 8, findWrite 1 (o + t) Sy.mem = some (v1, t))
    (hw2 : ∀ t < 8, findWrite 1 (o + 8 + t) Sy.mem = some (v2, t))
    (hinv : rt.Inv σ st.data.dmem) (hv : ElemsAt PairAt 16 st.data.dmem (reg m0 .rdi) L) :
    rt.Inv σ st'.data.dmem ∧ ElemsAt PairAt 16 st'.data.dmem (reg m0 .rdi)
      (L.set q ((v1.eval (c.envAt k g st.data)).toNat, (v2.eval (c.envAt k g st.data)).toNat)) := by
  have hend := slice_end hpre
  have hql : 16 * q + 16 ≤ 16 * xs.length := by omega
  refine leaf_elem hpre pairAt_local hA hp hL hm hw (fun a ⟨r, hr, b, n, hb, h1, h2⟩ => ?_) hinv hv ⟨?_, ?_⟩
  · rw [List.mem_singleton] at hr
    subst hr
    rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    refine ⟨a.toNat - ((reg m0 .rdi).toNat + 16 * q), by omega, BitVec.eq_of_toNat_eq ?_⟩
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · show UsizeAt _ (reg m0 .rdi + BitVec.ofNat 64 (16 * q)) _
    have := Coarsen.usize_leaf (off := o) hm hb1 (by omega) hw1
    rwa [addr_add, hq] at this
  · show UsizeAt _ (reg m0 .rdi + BitVec.ofNat 64 (16 * q) + BitVec.ofNat 64 8) _
    rw [addr_add]
    have := Coarsen.usize_leaf (off := o + 8) hm hb1 (by omega) hw2
    rwa [addr_add, ← Nat.add_assoc, hq] at this

omit [Host] in
/-- `L`'s elements are `xs`'. -/
theorem perm_of_outer {L : List (Nat × Nat)} {i : Nat} (hdrop : L.drop i = xs.drop i)
    (hperm : (L.take i).Perm (xs.take i)) : L.Perm xs := by
  rw [← List.take_append_drop i L, ← List.take_append_drop i xs, hdrop]
  exact hperm.append_right _

omit [Host] in
/-- **The step's end**: `tmp` in the hole, the outer loop one further. -/
theorem outer_next {L : List (Nat × Nat)} {i h : Nat} (hlen : L.length = xs.length) (hi : i < L.length)
    (hdrop : L.drop i = xs.drop i) (hperm : (L.take i).Perm (xs.take i)) (hs : (L.take i).Pairwise LexLe)
    (hh : h ≤ i) (hlo : 0 < h → LexLe (L.getD (h - 1) default) (L.getD i default))
    (hhi : ∀ r, h ≤ r → r < i → LexLe (L.getD i default) (L.getD r default)) :
    (holeAt L h i (L.getD i default)).length = xs.length ∧
      (holeAt L h i (L.getD i default)).drop (i + 1) = xs.drop (i + 1) ∧
      ((holeAt L h i (L.getD i default)).take (i + 1)).Perm (xs.take (i + 1)) ∧
      ((holeAt L h i (L.getD i default)).take (i + 1)).Pairwise LexLe := by
  obtain ⟨h1, h2, h3⟩ := holeAt_next hlen hi hdrop hperm hh
  exact ⟨h3, h1, h2, holeAt_sorted lexLe_trans hh hi hs hlo hhi⟩

omit [Host] in
/-- The last step: a permutation of `xs`, sorted. -/
theorem outer_last {L : List (Nat × Nat)} (hlen : L.length = xs.length)
    (hp : (L.take xs.length).Perm (xs.take xs.length)) (hs : (L.take xs.length).Pairwise LexLe) :
    L.Perm xs ∧ L.Pairwise LexLe := by
  rw [List.take_of_length_le (by omega), List.take_of_length_le le_rfl] at hp
  rw [List.take_of_length_le (by omega)] at hs
  exact ⟨hp, hs⟩

end

end

end ProverAsm.Bus.X64.Sort.InsUU
