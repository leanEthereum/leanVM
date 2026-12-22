module

public import ProverAsm.Bus.X64.Products.E.Cuts

/-!
# `gkr::prove_products_with`'s cuts: `Q`, the quaternary layer's setup

`Q` runs from the quaternary branch of the layers' loop (`.LBB384_242`, directive 2039, the layer
even) to the round loop's head (`RL`, directive 5159), over directives 2039 to 2688, 2773 to 2810
and 3098 to 5158 (the rest of 2689 to 3191 is `CH`'s, the children):

- the three `QuaternaryLayerState::new` (`gkr.rs:886`): each takes `layers[t][layer - 2]` and pads
  its values with ones to a multiple of four;
- the three `coarsen(ones, layer)` (`gkr.rs:889`), inlined, and `Vec::with_capacity(round_count)`;
- `SplitEq::new` and its `eq_table`s (`gkr.rs:899`), and the first message of each tree
  (`round_message`), through `vertical::message`'s or `round_message_scalar`'s dispatch.

Ghosts 200 to 279. At `qs`: 200 the point's length (RBX), 201 the layer (R14).
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- **The quaternary layer's start** (`.LBB384_242`, directive 2039), `Q`'s entry: RBX the point's
length (200), R14 the layer (201). -/
def qs : Cut2 := cut2 2039 [(.rbx, .var 200), (.r14, .var 201)] []

end

end ProverAsm.Bus.X64.Products
