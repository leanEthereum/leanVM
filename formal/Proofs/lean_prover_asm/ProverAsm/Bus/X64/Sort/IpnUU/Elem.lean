module

public import ProverAsm.Bus.X64.Sort.IpnUU.Cuts
public import ProverAsm.Bus.X64.Sort.IpnKey.Facts
public import ProverAsm.Bus.X64.Sort.InsUU.Facts

/-!
# `ipnsort<(usize, usize)>`'s compare

The scan compares pairs lexicographically, `is_less` as the code computes it (`InsUU.lessF`), a byte:
- `c0`: RAX the first two elements' byte, `1` when the second is below the first (ghost 18, `dirB`);
- the scan at `i`: the element before `i` (RCX, RDX; ghosts 19, 21), R9 at `i`'s second word (ghost 23);
- `fin`: the run is non-descending when the byte is `0`.
-/

namespace ProverAsm.Bus.X64.Sort.IpnUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey ProverAsm.Bus.X64.Sort.InsUU

set_option Elab.async false

@[expose] public section

/-- `is_less(a, b)` of the pairs at `a`, `b` in region `1`, as the code computes it. -/
abbrev lessAt (oa ob : Nat) : Sym :=
  lessF (.load 1 oa 8) (.load 1 (oa + 8) 8) (.load 1 ob 8) (.load 1 (ob + 8) 8)

/-- `is_less(v[i], v[i - 1])`, `v[i]` region 1 and `v[i - 1]` ghosts 19, 21. -/
abbrev lessS : Sym := lessF (.load 1 0 8) (.load 1 8 8) (.var 19) (.var 21)

/-- `jne` on the byte tested: `is_less`. -/
def isLess (b : Sym) : SBool := (SBool.cmp .eq .W8 (.bin .and .W8 b b) (.lit 0)).not

/-- The first comparison: `v[1]` not below `v[0]`. -/
def c0C : SBool := SBool.cmp .eq .W8 (.bin .and .W8 (lessAt 16 0) (lessAt 16 0)) (.lit 0)

/-- The scan's break: `v[i]` not below `v[i - 1]` for a strictly descending run, below for a non-descending one. -/
def brkC : Bool → SBool
  | true => (SBool.cmp .eq .W8 lessS (.lit 1)).not
  | false => isLess lessS

/-- From `c0` to the scan at `2`: the direction, element `1`, `i = 2`, element `2`'s address. -/
def σ0 : List (Nat × Sym) :=
  [(18, lessAt 16 0), (19, .load 1 16 8), (21, .load 1 24 8), (20, .lit 2), (22, .bin .add .W64 (.var 5) (.lit 32)),
    (23, .bin .add .W64 (.var 5) (.lit 40))]

/-- The scan's next step: element `i` read, `i + 1`, the next element's address. -/
def σ1 : List (Nat × Sym) :=
  [(19, .load 1 0 8), (21, .load 1 8 8), (20, .bin .add .W64 (.var 20) (.lit 1)), (22, .ptr 1 16),
    (23, .bin .add .W64 (.lit 16) (.var 23))]

/-- The direction byte: `1` when the second element is below the first. -/
def dirB (xs : List (Nat × Nat)) : BitVec 64 :=
  if LexLe (xs.getD 0 (0, 0)) (xs.getD 1 (0, 0)) then BitVec.ofNat 64 0 else BitVec.ofNat 64 1

/-- The scan's ghosts at `i`: the direction, the element before `i`, R9 `8` past `i`'s address. -/
def G (g : Nat → BitVec 64) (xs : List (Nat × Nat)) (i : Nat) : Prop :=
  g 18 = dirB xs ∧ g 19 = BitVec.ofNat 64 (xs.getD (i - 1) (0, 0)).1 ∧
    g 21 = BitVec.ofNat 64 (xs.getD (i - 1) (0, 0)).2 ∧ g 23 = g 22 + BitVec.ofNat 64 8

section
variable [Kraken.Labels] {E : Env} {xs : List (Nat × Nat)}

/-- **A pair's loads**: element `i`'s words, through a region at `o` bytes below it. -/
theorem pair_load {r nr o i : Nat} {b v : BitVec 64} (hb : E.regions[r]? = some (b, nr))
    (hv : ElemsAt PairAt 16 E.mem0 v xs) (hi : i < xs.length)
    (ho : b + BitVec.ofNat 64 o = v + BitVec.ofNat 64 (16 * i)) :
    (Sym.load r o 8).eval E = BitVec.ofNat 64 (xs.getD i (0, 0)).1 ∧
      (Sym.load r (o + 8) 8).eval E = BitVec.ofNat 64 (xs.getD i (0, 0)).2 := by
  have h := hv i hi
  rw [← getD_eq hi] at h
  obtain ⟨h1, h2⟩ := h
  simp only [off] at h1 h2
  refine ⟨Coarsen.load_usize hb ?_, Coarsen.load_usize hb ?_⟩
  · rw [ho]; exact h1
  · rw [← addr_add, ho]; exact h2

omit [Kraken.Labels] in
/-- A pair's words are below `2^64`. -/
theorem pair_lt' {d : DataMem} {v : BitVec 64} (hv : ElemsAt PairAt 16 d v xs) {i : Nat} (hi : i < xs.length) :
    (xs.getD i (0, 0)).1 < 2 ^ 64 ∧ (xs.getD i (0, 0)).2 < 2 ^ 64 := by
  have h := hv i hi
  rw [← getD_eq hi] at h
  exact ⟨h.1.1, h.2.1⟩

omit [Kraken.Labels] in
theorem byte_test (p : Prop) [Decidable p] :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (if p then BitVec.ofNat 64 0 else BitVec.ofNat 64 1)
      (if p then BitVec.ofNat 64 0 else BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = decide p := by
  by_cases h : p <;> simp only [h, ↓reduceIte, decide_true, decide_false] <;> decide

theorem uu_c0 (hn : 2 ≤ xs.length) (hr : E.regions[1]? = some (E.vars 5, 2 * 16))
    (hv : ElemsAt PairAt 16 E.mem0 (E.vars 5) xs) :
    (c0C.eval E = true ↔ LexLe (xs.getD 0 (0, 0)) (xs.getD 1 (0, 0))) ∧ G (gOf σ0 E) xs 2 ∧
      gOf σ0 E 17 = E.vars 17 ∧ gOf σ0 E 20 = BitVec.ofNat 64 2 ∧
      gOf σ0 E 22 = E.vars 5 + BitVec.ofNat 64 (2 * 16 + 0) := by
  obtain ⟨a0, a1⟩ := pair_load (o := 0) (i := 0) hr hv (by omega) rfl
  obtain ⟨b0, b1⟩ := pair_load (o := 16) (i := 1) hr hv (by omega) rfl
  have hl := lessF_eval (env := E) (pair_lt' hv (i := 1) (by omega)) (pair_lt' hv (i := 0) (by omega)) b0 b1 a0 a1
  have e22 : gOf σ0 E 22 = E.vars 5 + BitVec.ofNat 64 32 := by
    show BinOp.apply .add .W64 (E.vars 5) (BitVec.ofNat 64 32) = _
    simp only [BinOp.apply, low_W64, ext_W64]
  refine ⟨?_, ⟨hl, b0, b1, ?_⟩, rfl, rfl, e22⟩
  · show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 ((lessAt 16 0).eval E) ((lessAt 16 0).eval E))
      (BitVec.ofNat 64 0) = true ↔ _
    rw [hl, byte_test, decide_eq_true_iff]
  · show BinOp.apply .add .W64 (E.vars 5) (BitVec.ofNat 64 40) = gOf σ0 E 22 + _
    rw [e22, addr_add]
    simp only [BinOp.apply, low_W64, ext_W64]

theorem uu_scan {v : BitVec 64} {i : Nat} (hi2 : 2 ≤ i) (hi : i < xs.length) (hG : G E.vars xs i)
    (h22 : E.vars 22 = v + BitVec.ofNat 64 (16 * i + 0)) (hr : E.regions[1]? = some (E.vars 22, 16))
    (hv : ElemsAt PairAt 16 E.mem0 v xs) :
    (∀ down, (brkC down).eval E = true ↔
      (LexLe (xs.getD (i - 1) (0, 0)) (xs.getD i (0, 0)) ↔ down = true)) ∧ G (gOf σ1 E) xs (i + 1) := by
  obtain ⟨h18, h19, h21, h23⟩ := hG
  obtain ⟨c0, c1⟩ := pair_load (o := 0) hr hv hi
    (by rw [h22, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero])
  have c1' : (Sym.load 1 8 8).eval E = BitVec.ofNat 64 (xs.getD i (0, 0)).2 := c1
  have hx := pair_lt' hv hi
  have hy := pair_lt' hv (i := i - 1) (by omega)
  refine ⟨fun down => ?_, h18, ?_, ?_, ?_⟩
  · cases down
    · show (isLess lessS).eval E = true ↔ _
      rw [isLess, condK (b0 := .var 19) (b1 := .var 21) hx hy c0 c1' h19 h21]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.false_eq_true, iff_false]
    · show (SBool.cmp .eq .W8 lessS (.lit 1)).not.eval E = true ↔ _
      rw [condH (b0 := .var 19) (b1 := .var 21) hx hy c0 c1' h19 h21, decide_eq_true_iff]
      simp only [iff_true]
  · show (Sym.load 1 0 8).eval E = _
    rw [c0, Nat.add_sub_cancel]
  · show (Sym.load 1 8 8).eval E = _
    rw [c1', Nat.add_sub_cancel]
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (E.vars 23) = E.base 1 + BitVec.ofInt 64 16 + _
    rw [Env.base_eq hr, h23, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm (BitVec.ofNat 64 16), BitVec.add_assoc, BitVec.add_assoc,
      BitVec.add_comm (BitVec.ofNat 64 8)]

theorem uu_fin (hG : E.vars 18 = dirB xs) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.var 18) (.var 18)) (.lit 0)).eval E = true ↔
      LexLe (xs.getD 0 (0, 0)) (xs.getD 1 (0, 0)) := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (E.vars 18) (E.vars 18)) (BitVec.ofNat 64 0) = true ↔ _
  rw [hG, dirB, byte_test, decide_eq_true_iff]

end

/-- **The scan's compare**: pairs, lexicographically. -/
def elem : ScanElem (Nat × Nat) 16 where
  dflt := (0, 0)
  At := PairAt
  moves := pairAt_moves
  mapped := pairAt_mapped
  Le := LexLe
  le_trans _ _ _ := lexLe_trans
  hsz := by decide
  H := shape
  ko := 0
  hko := by decide
  hrsz := by decide
  c0C := c0C
  brk := brkC
  finC := SBool.cmp .eq .W8 (.bin .and .W8 (.var 18) (.var 18)) (.lit 0)
  σ0 := σ0
  σ1 := σ1
  G := G
  GF g xs := g 18 = dirB xs
  c0_ok _ _ hn hr hv := uu_c0 hn hr hv
  scan_ok _ _ _ _ hi2 hi hG h22 hr hv := uu_scan hi2 hi hG h22 hr hv
  σ1_eq E := ⟨rfl, by show BinOp.apply .add .W64 (E.vars 20) (BitVec.ofNat 64 1) = _; simp only [BinOp.apply,
    low_W64, ext_W64], rfl⟩
  al_ok E _ _ hG hr q hq := by
    simp only [shape, List.mem_singleton] at hq
    subst hq
    show E.vars 23 = _
    rw [hG.2.2.2, Env.base_eq hr, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl]
  fin_G _ _ _ h := h.1
  fin_ok _ _ _ _ hG _ := uu_fin hG

end

end ProverAsm.Bus.X64.Sort.IpnUU
