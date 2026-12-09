module

public import NativeRustc.Sphincs.Model

/-!
# The parsed signature in rustc's layout

`sphincs_verify` parses its raw signature into rustc's `LeanSphincsSignature` in the frame
(`sigImage`, 9930 bytes): the 28 FORS openings (`openingImage`: the 10 path nodes, then the
secret, 198 bytes each), the three layers (`layerImage`: the 72 chain values, then the counter as
a little-endian `u32`, 1300 bytes each), the three paths (468 bytes) and the randomizer.
-/

namespace NativeRustcX64.SphincsVerifyProof

open NativeRustc.Sphincs LeanVM.Protocol.KeccakHash

@[expose] public section

/-- A `u32` in memory. -/
def leWord32 (x : UInt32) : List UInt8 := (be32 x).reverse

/-- A FORS opening in memory: its path, then its secret. -/
def openingImage (o : ForsTreeOpening) : List UInt8 := o.path.flatten ++ o.secret

/-- A layer's signature in memory: its chain values, then its counter. -/
def layerImage (s : LayerSignature) : List UInt8 := s.wots.flatten ++ leWord32 s.counter

/-- **The parsed signature in memory**: the openings, the layers, the paths, the randomizer. -/
def sigImage (s : Signature) : List UInt8 :=
  (s.fors.map openingImage).flatten ++ ((s.layers.map layerImage).flatten ++
    (s.paths.flatten ++ s.randomizer))

end

end NativeRustcX64.SphincsVerifyProof
