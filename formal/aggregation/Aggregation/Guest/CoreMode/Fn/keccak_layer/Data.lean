/-
  Aggregation.Guest.CoreMode.Fn.keccak_layer.Data

  `keccak_layer`'s own routing data (`CoreMode/FnReg.lean`): its loops' reads of the proof stream, its callers.
-/

module

public meta import Aggregation.Guest.CoreRef
public import Aggregation.Guest.Data.NameStrings
public import Aggregation.Guest.Renumber
import Aggregation.Guest.ValRef
import Aggregation.Guest.Data.ValNames.«keccak_layer__L»
import Aggregation.Guest.Data.ValNames.«keccak_layer__L_loop0»
import Aggregation.Guest.Data.ValNames.«keccak_layer__L_loop1»

namespace LeanVM.Guest.CoreMode.Own.keccak_layer

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **Its loops read the proof stream past their cursors** (`CoreMode.stLoops`): the stream their caller's cell (`2 +`
the value `stream`), each loop's cursor its value `cur_i`, `16` words an iteration of the eight-round loop, `2` of the
remainder loop. -/
def stLoops : List (FnId × ℕ × ℕ × ℕ) :=
  [(fn_idx% «keccak_layer__L0_loop0», 2 + valf% «keccak_layer» "stream", valf% «keccak_layer» «_loop0» "cur_i", 16),
    (fn_idx% «keccak_layer__L1_loop0», 2 + valf% «keccak_layer» "stream", valf% «keccak_layer» «_loop0» "cur_i", 16),
    (fn_idx% «keccak_layer__L0_loop1», 2 + valf% «keccak_layer» "stream", valf% «keccak_layer» «_loop1» "cur_i", 2),
    (fn_idx% «keccak_layer__L1_loop1», 2 + valf% «keccak_layer» "stream", valf% «keccak_layer» «_loop1» "cur_i", 2)]

/-- **Its callers and its loops'** (`Res.callersG`): `verify_keccak`, and itself. -/
def stCallers : List (FnId × FnId) :=
  [(fn_idx% «keccak_layer__L0», fn_idx% «verify_keccak»), (fn_idx% «keccak_layer__L1», fn_idx% «verify_keccak»),
    (fn_idx% «keccak_layer__L0_loop0», fn_idx% «keccak_layer__L0»),
    (fn_idx% «keccak_layer__L0_loop1», fn_idx% «keccak_layer__L0»),
    (fn_idx% «keccak_layer__L1_loop0», fn_idx% «keccak_layer__L1»),
    (fn_idx% «keccak_layer__L1_loop1», fn_idx% «keccak_layer__L1»)]

end

end LeanVM.Guest.CoreMode.Own.keccak_layer
