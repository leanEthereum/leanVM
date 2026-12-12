module

public import NativeRustcX64.SphincsVerify.ForsLoop.Spec
public import NativeRustcX64.SphincsVerify.Fors.TreeEnd

/-!
# Region 3, the FORS recovery: `fors_spec`

`ForsSpec` from the tree loop's step (`tree_spec`) and the FORS key.
-/

namespace NativeRustcX64.SphincsVerifyProof

public section

/-- **Region 3, the FORS recovery**. -/
public theorem fors_spec [Host] : ForsSpec := fors_spec_of tree_spec

end

end NativeRustcX64.SphincsVerifyProof
