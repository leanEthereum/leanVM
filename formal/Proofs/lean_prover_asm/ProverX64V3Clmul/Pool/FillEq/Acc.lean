module

public import ProverX64V3Clmul.Pool.FillEq.Exec
public import ProverX64V3Clmul.Pool.GPowers.Fill
public import ProverX64V3Clmul.Pool.GPowers.Acc
public import ProverAsm.Runtime.Sites.FillEqTableModel
public import ProverAsm.Runtime.RegsIn
public import Elf.X64.Sym.StripAcc

/-! # What `fill_eq_table`'s trampoline accesses

`FillR`: the bytes it reads but its output and its stack. -/

namespace ProverX64V3Clmul.Pool.FillEq

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime (FillLayout addrOf fillConst)

@[expose] public section

/-- The bytes the trampoline reads: the tables `high` and `low`, the environment's words and the constant. -/
def FillR [Kraken.Labels] (y : FillLayout) (p : BitVec 64) : Prop :=
  y.Reads p ∨ (∃ w ∈ y.words, InRange w.1 8 p) ∨ InRange (addrOf fillConst) 32 p

end

public section

variable {P : BitVec 64 → Prop}

/-- A word of the environment. -/
theorem word_in [Kraken.Labels] {y : FillLayout} (hR : ∀ q, FillR y q → P q) {a : BitVec 64} {x : Nat}
    (hm : (a, x) ∈ y.words) : ∀ i < 8, P (a + BitVec.ofNat 64 i) :=
  fun _ hi ↦ hR _ (.inr (.inl ⟨_, hm, ProverAsm.Runtime.inRange_ofNat hi (by decide)⟩))

end

end ProverX64V3Clmul.Pool.FillEq
