module

public import NativeRustc.Sphincs.SigMem

/-!
# The parsed signature in rustc's layout

`sphincs_verify` parses its raw signature into rustc's `LeanSphincsSignature` in the frame
(`sigImage`, 6772 bytes, the layout of `NativeRustc.Sphincs.sigMem`): the three paths (600 bytes),
the randomizer, the 17 FORS openings (the 10 path nodes, then the secret, 220 bytes each) and the
three layers (the 40 chain values, then the counter as a little-endian `u32`, 804 bytes each).
-/

namespace NativeRustcX64.SphincsVerifyProof

open NativeRustc.Sphincs

@[expose] public section

/-- **The parsed signature in memory**: the openings, the paths, the layers, the randomizer. -/
abbrev sigImage (s : Signature) : List UInt8 := sigMem s

end

end NativeRustcX64.SphincsVerifyProof
