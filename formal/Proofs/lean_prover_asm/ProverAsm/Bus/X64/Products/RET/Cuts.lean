module

public import ProverAsm.Bus.X64.Products.R.Cuts

/-!
# `gkr::prove_products_with`'s cuts: `RET`, the result

From `res` (`.LBB384_169`, directive 1358; from `LH` with one layer, `BIN`'s `.LBB384_178` at the
last layer, `CH`'s exit at layer 0) the code stores the point `Vec` (RAX its cap, R15 its pointer,
`80(%rsp)` its length) at 488 and in the result (`2912(%rsp)`, own region 0, ghost 5, 96 bytes: the
point, then the values from 2944), drops the layers (`drop_glue` of the three layers' `Vec`s at
2624, back at `RET.dg`), frees the three clones of the `ones` (`1208` and `1720`, `1200` and
`480`, `2304` and `632`: back at `RET.f1`, `RET.f2`, `RET.f3`) and returns.

Ghosts: 150, 151 the point's cap and pointer.
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- **`RET`'s entry** (`.LBB384_169`, directive 1358): RAX the point's cap (ghost 150), R15 its
pointer (151); the result (own region 0, at `2912(%rsp)`). -/
def res : Cut2 :=
  cut2 1358 [(.rax, .var 150), (.r15, .var 151)] [] (rs := [(5, 96)]) (al := [(.load 8 2912 8, own 0, 0)])
    (ret := 1378)

namespace RET

/-- After `drop_glue` (1378), and after each clone's `free` (1382, 1387, 1392). -/
def dg : Cut2 := cut2 1378 [] [] (ret := 1382)
def f1 : Cut2 := cut2 1382 [] [] (ret := 1387)
def f2 : Cut2 := cut2 1387 [] [] (ret := 1392)
def f3 : Cut2 := cut2 1392 [] []

/-- `RET`'s walks' stops. -/
def stops : List Nat := [1378, 1382, 1387, 1392]

end RET

end

end ProverAsm.Bus.X64.Products
