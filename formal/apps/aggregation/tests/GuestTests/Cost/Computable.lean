import Zkvm.Cost.End.ExtractorFacts
import Guest.Cost.End.DecoderFacts
import Cost.Compile
import Zkvm.Cost.Price.Extractor.LinkKit
import Guest.Cost.Price.Decoder.LinkKit
import Executable.Prover.Fast.Arith

/-!
# Tests: the cost machine and the computable programs

The parts, in order:

* The two programs are computable
* The statement's cost machine
* The constants the precompiled elaborators name
-/

/-!
## The two programs are computable

Lean compiles the statement's extractor and decoder programs: a definition reading either fails
to compile otherwise.
-/

namespace CostTests.Ram.Computable

def extractorLength : ℕ := LeanVM.CostMachine.knowledgeExtractorProgram.length

def decoderLength : ℕ := LeanVM.CostMachine.guestWitnessDecoderProgram.length

end CostTests.Ram.Computable

/-!
## The statement's cost machine

The machine is trusted (`Security/CostMachine.lean`), so its prices are pinned on sample values:

* each operation's result and price, in 64-bit limbs;
* programs: the input preceded by its length, `load`/`store` priced by the address, a loop,
  a run that never stops, a jump past the end stopping it, a program's size, `output` at its
  price and one below, and at the size bound and one above;
* a compiled program (`Ram.compile`) run end to end.
-/

namespace CostTests.Machine

open LeanVM.CostMachine LeanVM.Ram Cost.Ram LeanVM.Ram.Lang Cost.Ram.Lang Cost.Machine

/-! ### Limbs and operations -/

#guard limbs 0 == 1
#guard limbs (2 ^ 64 - 1) == 1
#guard limbs (2 ^ 64) == 2
#guard limbs (2 ^ 128) == 3

#guard (Op.add.eval (2 ^ 64 - 1) 1, Op.add.price (2 ^ 64 - 1) 1) == (2 ^ 64, 2)
#guard (Op.sub.eval 3 5, Op.sub.price 3 5) == (0, 1)
#guard (Op.mul.eval (2 ^ 64) (2 ^ 128), Op.mul.price (2 ^ 64) (2 ^ 128)) == (2 ^ 192, 6)
#guard (Op.div.eval 17 5, Op.div.price 17 5) == (3, 1)
#guard Op.div.eval 5 0 == 0
#guard (Op.and.eval 12 10, Op.xor.eval 12 10) == (8, 6)
#guard (Op.shiftLeft.eval 1 128, Op.shiftLeft.price 1 128) == (2 ^ 128, 3)
#guard (Op.shiftRight.eval (2 ^ 128) 127, Op.shiftRight.price (2 ^ 128) 127) == (2, 3)
-- The carry-less product: `(x + 1)·(x + 1) = x^2 + 1`.
#guard (Op.carrylessMultiply.eval 3 3, Op.carrylessMultiply.price 3 3) == (5, 1)
#guard Op.carrylessMultiply.price (2 ^ 63) 2 == 2
-- A comparison pays its shorter operand's limbs.
#guard (Op.lessThan.eval 9 8, Op.lessThan.price (2 ^ 128) 1) == (0, 1)

/-! ### Programs -/

-- Size `3`, price `2`.
#guard Program.size [.const 5 7, .output 5] == 3
#guard output [.const 5 7, .output 5] 2 [] == some [7]
#guard output [.const 5 7, .output 5] 1 [] == none

-- The input's length first, then `0` once it is exhausted.
#guard output [.input 1, .input 2, .input 3, .output 1, .output 2, .output 3] 100 [9] ==
  some [1, 9, 0]

-- At address `2^64`, a `store` and a `load` cost `2` each: price `7`, size `10`.
def memory : Program := [.const 0 (2 ^ 64), .const 1 5, .store 0 1, .load 2 0, .output 2]
#guard memory.size == 10
#guard output memory 7 [] == some [5]
#guard output memory 6 [] == none

-- `m[0]` counts down from `3`, jumping back to `pc = m[2] = 3`: price `10`, size `12`.
def countdown : Program :=
  [.const 0 3, .const 1 1, .const 2 3, .op .sub 0 0 1, .jumpIf 0 2, .output 0]
#guard countdown.size == 12
#guard output countdown 10 [] == some [0]
#guard output countdown 9 [] == none

-- A jump back to `pc = m[1] = 0` forever outputs nothing.
#guard output [.const 0 1, .jumpIf 0 1] 1000 [] == none

-- A jump past the last instruction stops the run.
#guard output [.const 0 1, .const 1 100, .jumpIf 0 1, .output 0] 3 [] == some []

-- A constant of `2^20 - 1` limbs: size `2^20`, the bound, runs; one more limb, none.
#guard output [.const 0 (2 ^ (64 * (2 ^ 20 - 2)))] 1 [] == some []
#guard output [.const 0 (2 ^ (64 * (2 ^ 20 - 1)))] 1 [] == none

/-! ### A compiled program -/

open Cost.Ram Cost.Ram.Lang in
/-- Function `0` returns the list `[7, 8]`: size `137`, price `88` on a two-number input. -/
def compiled : Program := compile (MachineProgram.ofList [(0, .literal (encodeValue [7, 8]))])

#guard compiled.size == 137
#guard output compiled 88 [4, 5] == some [7, 8]
#guard output compiled 87 [4, 5] == none

end CostTests.Machine

/-!
## The constants the precompiled elaborators name

`Prover/Fast/Copy.lean` and `Cost/Price/Tactic.lean` import only Lean and name the constants they build terms
from by literal (`` `LeanVM.… ``), which nothing checks until a tactic runs: each one resolves here.
-/

namespace LeanVMTests.Ram.NameRefs

-- `Prover/Fast/Copy.lean`
example := @Common.Parameters.E
example := @LeanVM.Prover.Fast.mulE
example := @LeanVM.Prover.Fast.powE

-- `Cost/Price/Tactic.lean`
example := @LeanVM.Ram.Price.Ext.kit_atoms
example := @Cost.Ram.Price.op
example := @Cost.Ram.Price.word
example := @LeanVM.Ram.Price.Ext.op_le_word
example := @LeanVM.Ram.Price.Ext.op_shl_one_le_word
example := @LeanVM.Ram.Price.Ext.op_shl_le_word
example := @LeanVM.Ram.Price.Ext.op_shiftLeft_le_word
example := @LeanVM.Ram.Price.Ext.op_lt_le_word
example := @LeanVM.Ram.Price.Ext.op_lt_le_word_left
example := @Cost.Ram.Glue.op_le_wide
example := @Cost.Ram.Glue.wide
example := @LeanVM.Ram.Price.Dec.op_shl_one_le_wide
example := @LeanVM.Ram.Price.Dec.op_eqsub_le_wide
example := @Cost.Ram.Lang.PrimitiveOperation.shiftLeft
example := @Cost.Ram.Lang.PrimitiveOperation.multiply
example := @Cost.Ram.Lang.PrimitiveOperation.carrylessMultiply
example := @Cost.Ram.Lang.PrimitiveOperation.equal
example := @Cost.Ram.Lang.PrimitiveOperation.truncatedSubtract

end LeanVMTests.Ram.NameRefs
