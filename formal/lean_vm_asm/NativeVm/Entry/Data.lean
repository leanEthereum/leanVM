module

public import NativeVm.Transcript.Layout
public import NativeVm.Model.Verify

/-!
# The Rust entry's fixed memory sizes

The context's words (`CTX_WORDS`) and the working area's (`WORK_WORDS`, `lib.rs`): `verify.rs`'s
`Work`, `#[repr(C)]`, its regions in declaration order. The phases' regions are the sizes rustc
gives their types; the last two are the model's: the equality weights of a block's low
coordinates (`Program.evaluate`) and `Scaled`'s tables.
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
`keccak`, `ring`, `scales`, `whir`, `scratch`, `low`, `scaled`. -/
def workRegionWords : List Nat :=
  [490, 63, 13608, 1476, 12161, 201, 130, 325, 10430, 25728, workLowWords, workScaledWords]

/-- `WORK_WORDS` in `rustc/vm/src/lib.rs`: the working area's words. -/
def workWords : Nat := workRegionWords.sum

/-- `native_vm::WORK_WORDS`, as the Rust computes it (`size_of::<Work>().div_ceil(8)`). -/
theorem workWords_val : workWords = 100196 := rfl

end NativeVm.Entry
