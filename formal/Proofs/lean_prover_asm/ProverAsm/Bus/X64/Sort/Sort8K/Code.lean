module

public import ProverAsm.Bus.X64.Sort.Sort8K.Cuts
public import Elf.X64.Sym.Cfg.EdgeFast

/-!
# A `sort8_stable` monomorph's code, by its walks

`Walks s`: a monomorph of shape `s`, its code, jump table and label, the ghosts each edge gives (`σA g`, `σB g`,
`σM1`, `σM12`, `σM23`), and its walks from the shared cuts (`Sort8K.Cuts`) with their checks, which each monomorph's
module decides on its walks. Each walk from a cut has one leaf, at the next cut, but the last: from `cm 3` it
returns or reaches the panic block.
-/

namespace ProverAsm.Bus.X64.Sort.Sort8K

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame's 40 bytes below the return address. -/
def frW : List (Nat × Nat × Nat) := [(0, 0, 40)]

/-- A walk from `A` with one leaf, at `B`, under `σ`, its first `p` regions `A`'s, its writes in `frW ++ lim`. -/
def Edge (code : List Directive) (jt : List (Nat × Nat)) (cs : List Nat) (σ : List (Nat × Sym)) (A B : Cut2)
    (p : Nat) (lim : List (Nat × Nat × Nat)) (S0 : SState) : Prop :=
  run code jt cs A.i A.S = some [⟨[], S0, .at B.i⟩] ∧ edgeOkF 18 σ A B p S0 (frW ++ lim) = true

/-- A leaf of the last walk: the return, writing the frame and `dst`'s two middle elements, or the panic block. -/
def lastOk (s : Shape) (lf : Leaf) : Bool :=
  (decide (lf.stop = .ret (.var 16)) &&
    exitOk 40 (cm s 3).toCut lf.S (.var 16) (frW ++ [(1, 48, 80)])) || decide (lf.stop = .at s.panic)

/-- **A monomorph of `sort8_stable`** of shape `s`: its code, jump table and label, the edges' ghosts, and its walks
with their checks. -/
structure Walks (s : Shape) where
  code : List Directive
  jt : List (Nat × Nat)
  l : Label
  σA : Nat → List (Nat × Sym)
  σB : Nat → List (Nat × Sym)
  σM1 : List (Nat × Sym)
  σM12 : List (Nat × Sym)
  σM23 : List (Nat × Sym)
  sE : SState
  sA1 : SState
  sB1 : SState
  sA2 : SState
  sB2 : SState
  sM1 : SState
  sM2 : SState
  wE : Edge code jt (cuts s) (σA 0) entry (a1 s) 4 [] sE
  wA1 : Edge code jt (cuts s) (σB 0) (a1 s) (b1 s) 4 [] sA1
  wB1 : Edge code jt (cuts s) (σA 64) (b1 s) (a2 s) 4 [(3, 0, 64)] sB1
  wA2 : Edge code jt (cuts s) (σB 64) (a2 s) (b2 s) 4 [] sA2
  wB2 : Edge code jt (cuts s) σM1 (b2 s) (cm s 1) 3 [(3, 64, 128), (2, 0, 16), (2, 112, 128)] sB2
  wM1 : Edge code jt (cuts s) σM12 (cm s 1) (cm s 2) 3 [(1, 16, 32), (1, 96, 112)] sM1
  wM2 : Edge code jt (cuts s) σM23 (cm s 2) (cm s 3) 3 [(1, 32, 48), (1, 80, 96)] sM2
  wM3 : ∃ lv, run code jt (cuts s) (cm s 3).i (cm s 3).S = some lv ∧ lv.all (lastOk s) = true

end

end ProverAsm.Bus.X64.Sort.Sort8K
