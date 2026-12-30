module

public import Bridge.NativeVm.Model.Program.Prepare
public import Bridge.NativeVm.Model.Field.ScaledParams

/-!
# The Rust entry's fixed memory sizes

The sizes of the context and the working area. `verify.rs`'s `Work`, `#[repr(C)]`, uses the
regions in declaration order. The remaining words are reserved by the working area's ABI.
-/

@[expose] public section

namespace NativeVm.Entry

open NativeVm.Model

/-- `CTX_WORDS`: the context words read by `leanvm_verify`. -/
def ctxWords : Nat := 10

/-- `Work.low`: `2^blockLog` cubic field elements. -/
def workLowWords : Nat := 3 * 2 ^ blockLog

/-- `Work.scaled`: a set of `scaledWindows` tables for each of the three limbs. -/
def workScaledWords : Nat := (3 * scaledWindows) * 2 ^ scaledWindow * 3

/-- The words of `Work`'s regions in declaration order: `layout`, `ood`, `bus`, `evals`, `claims`,
`keccak`, `ring`, `scales`, `whir`, `scratch`, `low`, `scaled`, then the reserved words. -/
def workRegionWords : List Nat :=
  let used :=
    [640, 100, 19195, 3018, 18081, 301, 195, 487, 4728, 20925, workLowWords, workScaledWords]
  used ++ [100196 - used.sum]

/-- `WORK_WORDS` in `Bridge/rustc_vm/vm/src/lib.rs`: the working area's ABI size in words. -/
def workWords : Nat := workRegionWords.sum

end NativeVm.Entry
