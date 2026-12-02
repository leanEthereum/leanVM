module

public import X86.Pilot.LeafBalanceModel
public import X86.Pilot.PSumModel

/-!
# `leaf::prove_balance` with its callee: the bus phase's model

`LeafBalanceModel.proveBalance` is `prove_balance` with `product_sumcheck` a parameter (`Callees`); here it is fixed to
`PSum.prodSumM`, the model `product_sumcheck`'s contract states, at `prove_bytecode_share`'s arguments
`(ps, alpha.to_vec(), slots, 1, F128::ONE)`, its result's second vector the folded slots.

`balance trees cols` is `prove_balance([push, pull, count], &cols, ps)` (`cpu/mod.rs`): `trees` the three sides'
blocks (`Layout::push`, `pull`, `count`), `cols` the committed columns by global number (`Witness::columns`,
virtual ones empty) then the stacked bytecode's `2^BUS_BITS` slot columns.
-/

namespace X86.Model.LeanVmCore.Bus

open X86.Model X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel

@[expose] public section

/-- `product_sumcheck(ps, p, w, 1, ONE)`'s moves and its folded `w`. -/
def productSumcheck (p w : List V) : Mv (List V) :=
  (X86.Pilot.PSum.prodSumM (p.map X86.Pilot.PSum.ofV) (w.map X86.Pilot.PSum.ofV) 1 (X86.Pilot.PSum.ofV oneE)).bind
    fun r => .ret (r.2.1.map X86.Pilot.PSum.toV)

/-- `prove_balance`'s callee. -/
def callees : X86.Pilot.LeafBalanceModel.Callees := ⟨productSumcheck⟩

/-- **`leaf::prove_balance(blocks, columns, ps)`**. -/
def balance (trees : List (List Blk)) (cols : List (List (BitVec 64))) : Mv Out :=
  proveBalance callees ⟨trees, cols⟩

end

end X86.Model.LeanVmCore.Bus
