module

public import ProverAsm.Model.Bus.Leaves.Build

/-!
# The bus sides `prove_balance` hands `build_leaves`

The framework blocks of `cpu::layout::layout_of` (the boundary state, the memory, the bytecode,
each side's), the stacked bytecode's columns (`public`: `chunks_exact` of `2^logBc` words), the
count tree's weights (`count_weights`) and `sides`: push and pull at the fingerprint `(w, β)`,
count at `count_weights` and `β = 0`, its layout's `mu` the push side's.

The tables' blocks are inputs: `layout_of` builds them from `tables::flushes()`, which the layout
model relates to the specification's `busBlocks`.
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Leaves

open LeanVM.Parameters LeanVM.Protocol.Verifier

/-- `tables::SEP_STATE`, `SEP_MEM`, `SEP_BYTECODE`: the separators' `c0` limbs. -/
def sepStateK : K := 1
def sepMemK : K := K.ofBits 2
def sepBytecodeK : K := K.ofBits 4

/-- The boundary state's block: `(SEP_STATE, pc, 1)`. -/
def stateBlock (pc : K) : Block := ⟨0, 1, [.const sepStateK, .const pc, .const 1]⟩

/-- The memory's block: `(SEP_MEM, g^z, count, m0, m1, m2)`. -/
def memBlock (logMem : Nat) (count : Coord) : Block :=
  ⟨logMem, 2 ^ logMem, [.const sepMemK, .index, count, .col memory0, .col memory1, .col memory2]⟩

/-- The bytecode's block: `(SEP_BYTECODE, g^z, count)`, then the stacked bytecode's columns
`3 ..< 16`. -/
def bytecodeBlock (logBc : Nat) (count : Coord) : Block :=
  ⟨logBc, 2 ^ logBc,
    [.const sepBytecodeK, .index, count] ++ (List.range (2 ^ busBits - 3)).map fun s ↦ .publicCol (s + 3)⟩

/-- The push side's framework blocks (counts one). -/
def pushFramework (logMem logBc : Nat) : List Block :=
  [stateBlock 1, memBlock logMem (.const 1), bytecodeBlock logBc (.const 1)]

/-- The pull side's framework blocks: the final pc `g^(2^logBc - 1)`, the final counts. -/
def pullFramework (logMem logBc : Nat) : List Block :=
  [stateBlock (g ^ (2 ^ logBc - 1)), memBlock logMem (.col memoryFinalCounters),
    bytecodeBlock logBc (.col bytecodeFinalCounters)]

/-- `public`: the stacked bytecode cut into its `2^busBits` columns. -/
def publicCols (bc : Array K) : Array (Array K) :=
  let n := bc.size / 2 ^ busBits
  Array.ofFn (n := 2 ^ busBits) fun s ↦ bc.extract (s.1 * n) ((s.1 + 1) * n)

/-- `count_weights()`: one in slot `0`, zeros up to `2^busBits`. -/
def countWeights : Array E := Array.ofFn (n := 2 ^ busBits) fun i ↦ if i.1 = 0 then 1 else 0

/-- `sides(blocks, lays, w, count_w, β)`, with the count layout's `mu` raised to push's. -/
def busSides (push pull count : List Block) (w : Array E) (beta : E) : List Side :=
  let pushLay := layout push
  [(push, pushLay, w, beta), (pull, layout pull, w, beta),
    (count, { layout count with mu := pushLay.mu }, countWeights, 0)]

end ProverAsm.Model.Bus.Leaves

end
