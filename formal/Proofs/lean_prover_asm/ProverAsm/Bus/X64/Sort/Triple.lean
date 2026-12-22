module

public import ProverAsm.Bus.X64.Sort.Move

/-!
# `(usize, Placement)` elements

The 24-byte elements of `split_stack`'s `order.sort_unstable_by_key(|(_, p)| p.index)` (`TripleAt`), ordered by
their key `index`, the word at `16` (`Le`): element `i`'s key `kw xs i`, as the code reads it `kb xs i`
(`load_key`); and the evaluation of the symbolic values the sorts' walks compare and add (`ev_...`).
-/

namespace ProverAsm.Bus.X64.Sort

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Statement.Commit ProverAsm.Contract.Sort

@[expose] public section

/-- An element: `(usize, (variables, index))`. -/
abbrev T := Nat × Nat × Nat

/-- Element `i`'s key. -/
def kw (xs : List T) (i : Nat) : Nat := (xs.getD i (0, 0, 0)).2.2

/-- Element `i`'s key, as the code reads it. -/
def kb (xs : List T) (i : Nat) : BitVec 64 := BitVec.ofNat 64 (kw xs i)

/-- The order: by `index`. -/
abbrev Le (x y : T) : Prop := x.2.2 ≤ y.2.2

/-! ## Keys -/

theorem kw_eq {xs : List T} {i : Nat} (hi : i < xs.length) : kw xs i = xs[i].2.2 := by
  rw [kw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-- A key is a `usize`. -/
theorem kw_lt {d : DataMem} {v : BitVec 64} {xs : List T} (hv : ElemsAt TripleAt 24 d v xs) {i : Nat}
    (hi : i < xs.length) : kw xs i < 2 ^ 64 := by
  rw [kw_eq hi]; exact (hv i hi).2.2.1

theorem kb_toNat {d : DataMem} {v : BitVec 64} {xs : List T} (hv : ElemsAt TripleAt 24 d v xs) {i : Nat}
    (hi : i < xs.length) : (kb xs i).toNat = kw xs i := by
  rw [kb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (kw_lt hv hi)]

/-- **A key's load**: from a region at it, the slice in the environment's memory. -/
theorem load_key [Kraken.Labels] {env : Env} {r nr o : Nat} {b v : BitVec 64} {xs : List T}
    (hb : env.regions[r]? = some (b, nr)) (hv : ElemsAt TripleAt 24 env.mem0 v xs) {i : Nat}
    (hi : i < xs.length) (ho : b + BitVec.ofNat 64 o = v + BitVec.ofNat 64 (24 * i + 16)) :
    env.load r o 8 = kb xs i := by
  rw [kb, kw_eq hi]
  refine Coarsen.load_usize hb ?_
  rw [ho]
  have := (hv i hi).2.2
  simp only [off, addr_add] at this
  exact this

/-- The slice's bytes are data memory. -/
theorem elems_mapped {d : DataMem} {v : BitVec 64} {xs : List T} (hv : ElemsAt TripleAt 24 d v xs) :
    Mapped d v (24 * xs.length) := ElemsAt.mapped tripleAt_mapped hv

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · rintro rfl; rfl

/-! ## Evaluation -/

section
variable [Kraken.Labels] {E : Env}

theorem ev_ult (a b : Sym) :
    (SBool.cmp .ult .W64 a b).eval E = decide ((a.eval E).toNat < (b.eval E).toNat) := by
  show CmpOp.apply .ult .W64 (a.eval E) (b.eval E) = _
  simp only [CmpOp.apply, low_W64, BitVec.ult]

theorem ev_eq (a b : Sym) : (SBool.cmp .eq .W64 a b).eval E = decide (a.eval E = b.eval E) := by
  show CmpOp.apply .eq .W64 (a.eval E) (b.eval E) = _
  simp only [CmpOp.apply, low_W64]
  by_cases h : a.eval E = b.eval E <;> simp [h]

@[simp] theorem ev_not (b : SBool) : (SBool.not b).eval E = !b.eval E := rfl
@[simp] theorem ev_load (r o n : Nat) : (Sym.load r o n).eval E = E.load r o n := rfl
@[simp] theorem ev_var (j : Nat) : (Sym.var j).eval E = E.vars j := rfl
@[simp] theorem ev_lit (n : Nat) : (Sym.lit n).eval E = BitVec.ofNat 64 n := rfl

theorem ev_add (a b : Sym) : (Sym.bin .add .W64 a b).eval E = a.eval E + b.eval E := by
  show BinOp.apply .add .W64 (a.eval E) (b.eval E) = _
  simp only [BinOp.apply, low_W64, ext_W64]

end

end

end ProverAsm.Bus.X64.Sort
