module

public import NativeRustcX64.InlineTh.Model
public import NativeRustc.Sphincs.Model

/-!
# `th` of a short input

The tweakable hash `th` of an input shorter than one rate block, as the inlined hash calls in
`sphincs_verify` compute it: one `keccak_f` of the padded input in the zero state (`th_short`).
-/

namespace NativeRustcX64.InlineTh

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs LeanVM.Protocol.KeccakHash Native.Keccak

public section

/-- **`th` of a short input**: the first 16 bytes of `keccak_f` of the padded input XORed into
the zero state. -/
theorem th_short {seed adrs m : List UInt8} (h : (seed ++ adrs ++ m).length < 136) :
    th seed adrs m =
      (keccakF (xorBlock (List.replicate 200 0) (finalBlock (seed ++ adrs ++ m)))).take 16 := by
  rw [th, hashBytes_short h, List.take_take]
  rfl

end

end NativeRustcX64.InlineTh
