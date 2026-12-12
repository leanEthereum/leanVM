module

public import NativeVm.Model.Program.Prepare
public import NativeVm.Model.Field.ScaledParams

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

/-- `Work.low`: `2^blockLog` elements of two words. -/
def workLowWords : Nat := 2 * 2 ^ blockLog

/-- `Work.scaled`: `2·scaledWindows` tables of `2^scaledWindow` elements of two words. -/
def workScaledWords : Nat := 2 * scaledWindows * 2 ^ scaledWindow * 2

/-- The words of `Work`'s regions in declaration order: `layout`, `ood`, `bus`, `evals`, `claims`,
`keccak`, `ring`, `scales`, `whir`, `scratch`, `low`, `scaled`, then the reserved words. -/
def workRegionWords : List Nat :=
  let used :=
    [598, 63, 13302, 1908, 12161, 201, 130, 325, 10430, 18048, workLowWords, workScaledWords]
  used ++ [100196 - used.sum]

/-- `WORK_WORDS` in `rustc/vm/src/lib.rs`: the working area's ABI size in words. -/
def workWords : Nat := workRegionWords.sum

end NativeVm.Entry
