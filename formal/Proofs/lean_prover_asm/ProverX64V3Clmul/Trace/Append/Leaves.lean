module

public import ProverX64V3Clmul.Trace.Common

/-!
# A table's leaves, from the `SET` table's

The tables' dispatches (`Seg.lean`) run the same code but for a few constants. A step's proof is
stated once, for a table `T`, about the leaves of the `SET` table's walk (`SetLeaves.lean`) adapted
to `T`: `Leaf.withAl`, `Leaf.withReg`, `Leaf.withStop`. Each table's module checks, by `sym_walk`,
that its walks give those leaves. `leaf_decide` checks an adapted leaf's writes on the `SET` table's
leaf.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- `lf` with its state's aliases `al`. -/
def _root_.NativeRustcX64.Sym.Leaf.withAl (lf : Leaf) (al : List (Sym × Nat × Int)) : Leaf := { lf with S := { lf.S with aliases := al } }

/-- `lf` with its state's register `r` the value `v`. -/
def _root_.NativeRustcX64.Sym.Leaf.withReg (lf : Leaf) (r : Reg64) (v : Sym) : Leaf :=
  { lf with S := { lf.S with regs := lf.S.regs.set r.idx (some v) } }

/-- `lf` at the stop `s`. -/
def _root_.NativeRustcX64.Sym.Leaf.withStop (lf : Leaf) (s : Stop) : Leaf := { lf with stop := s }

theorem _root_.NativeRustcX64.Sym.Leaf.withAl_mem (lf : Leaf) (al : List (Sym × Nat × Int)) :
    (lf.withAl al).S.mem = lf.S.mem := rfl

theorem _root_.NativeRustcX64.Sym.Leaf.withReg_mem (lf : Leaf) (r : Reg64) (v : Sym) :
    (lf.withReg r v).S.mem = lf.S.mem := rfl

theorem _root_.NativeRustcX64.Sym.Leaf.withStop_S (lf : Leaf) (s : Stop) : (lf.withStop s).S = lf.S := rfl

theorem writesIn_withAl (rs : List Nat) (lf : Leaf) (al : List (Sym × Nat × Int)) :
    writesIn rs (lf.withAl al).S = writesIn rs lf.S := rfl

theorem writesIn_withReg (rs : List Nat) (lf : Leaf) (r : Reg64) (v : Sym) :
    writesIn rs (lf.withReg r v).S = writesIn rs lf.S := rfl

end

/-- A check of an adapted leaf's writes: back to the `SET` table's leaf, then `decide`. -/
macro "leaf_decide" : tactic => `(tactic| ((try simp only [Leaf.withAl_mem, Leaf.withReg_mem,
  Leaf.withStop_S, writesIn_withAl, writesIn_withReg]); decide))

end ProverX64V3Clmul.Trace.Append
