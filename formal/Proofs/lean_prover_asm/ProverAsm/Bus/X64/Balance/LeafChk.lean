module

public import ProverAsm.Bus.X64.Balance.Auto
public import ProverAsm.Bus.X64.Balance.Cuts
public import Elf.X64.Sym.Walk

/-!
# `prove_balance`'s part B: what each walk's leaves are

Each walk of part B (1584 to 3466) ends its leaves at a cut, a panic block or a call. `walkB A es lv` says what
each leaf `lv[i]` of the walk from `A` is (`es[i]`, `LeafB`), and checks it (`leafOk`):

- `.edge B p`: at `B`, `edgeOk2` with the ghosts `sigmaOf` and the leaf's writes `limOf`, `B`'s regions from `p`
  on new, and every range `A` or the leaf may have dirtied in a region of `A` that is not born covered by `B`'s
  dirty ranges (a born region's bytes are outer memory or were not data memory at the entry, the heap part);
- `.stop`: at a panic block, RSP 8 into the frame (`stop_leaf`);
- `.call`: a call, direct or through a value, which the callee's contract continues.

Each walk module states `walkB` of its walks, by `heavy_decide` on the walk's leaves.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- What a leaf is: an edge to `B` (its new regions from `p`), a panic, a call. -/
inductive LeafB
  | edge (B : Cut2) (p : Nat)
  | stop
  | call

/-- **An edge** from `A` to `B` at the leaf `S`, `B`'s regions from `p` new. -/
def edgeB (A B : Cut2) (p : Nat) (S : SState) : Bool :=
  let σ := sigmaOf A B S
  edgeOk2 σ A B p S (limOf S) &&
    ((A.dirty ++ limOf S).filter fun q => !A.born.contains q.1).all (covered σ [] A B)

/-- The leaf `lf` of a walk from `A` is `e`. -/
def leafOk (A : Cut2) : LeafB → Leaf → Bool
  | .edge B p, lf => lf.stop == .at B.i && edgeB A B p lf.S
  | .stop, lf => (match lf.stop with | .at j => panics.contains j | _ => false) &&
      lf.S.reg .rsp == some (.ptr 0 8)
  | .call, lf => match lf.stop with
    | .call _ _ => true
    | .callAt _ _ => true
    | _ => false

/-- **The leaves `lv` of a walk from `A`** are `es`, one by one. -/
def walkB (A : Cut2) (es : List LeafB) (lv : List Leaf) : Bool :=
  es.length == lv.length && (es.zip lv).all fun q => leafOk A q.1 q.2

end

end ProverAsm.Bus.X64.Balance
