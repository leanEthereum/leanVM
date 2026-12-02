module

public import NativeRustcX64.WotsLeaf.Epilogue
public meta import NativeRustcX64.WotsLeaf.Epilogue
public meta import NativeRustcX64.Code.Xmss.WotsLeaf

/-!
# The leaf's blocks, run by the symbolic executor

`b51` (`memcpy` of the 58 ends from `1664` to `704`, R13 `memcpy`, RBX the copy), `b52` (the
leaf's address at `1664`, `memset` of the leaf's hasher at `2944`), `b53 .. b55` (its `update`s,
R14 the hasher, in `b55` RBX the ends' copy), `b56` (`finalize` into `1632`), `b57` (the digits
and the leaf's first 16 bytes copied to `1664 .. 1738`, `memcpy` to `out + 1`, R13 `memcpy`),
`b58` (the tag 1 at `out`, `out` as region 4, RBX its base).
-/

namespace NativeRustcX64.WotsLeafProof.Leaf

open NativeRustcX64.Sym NativeRustcX64.Xmss.WotsLeaf

set_option Elab.async false

sym_block run_b51 := exec b51 (frameS [(.r13, .label "memcpy")])
sym_block run_b52 := exec b52 (frameS [])
sym_block run_b53 := exec b53 (frameS [(.r14, .ptr 0 2944)])
sym_block run_b54 := exec b54 (frameS [(.r14, .ptr 0 2944)])
sym_block run_b55 := exec b55 (frameS [(.r14, .ptr 0 2944), (.rbx, .ptr 0 704)])
sym_block run_b56 := exec b56 (frameS [(.r14, .ptr 0 2944)])
sym_block run_b57 := exec b57 (frameS [(.r13, .label "memcpy")])
sym_block run_b58 := exec b58 (outS [(.rbx, .ptr 4 0)])

end NativeRustcX64.WotsLeafProof.Leaf
