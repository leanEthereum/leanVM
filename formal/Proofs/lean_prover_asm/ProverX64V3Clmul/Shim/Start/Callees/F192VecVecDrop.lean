module

public import ProverX64V3Clmul.Shim.Start.Callees
public import ProverX64V3Clmul.DropGlue.VecVec.Spec
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192Vec

/-!
# `drop_glue::<Vec<Vec<F192>>>`, the pin's copy

The pin's `drop_glue::<Vec<Vec<F192>>>` (`Field.Gf264x3F192Vec`, `.Lfunc_begin8`) is
`drop_glue::<Vec<Vec<MaybeUninit<F64>>>>`'s code (`Field.Gf264F64Vec`) up to its labels: the drop of
one `Vec<Vec<T>>`, the value in R14 and the chunks' buffer in RBX (`VecVec.Sh`, `swap`).
`f192VecVecDrop_spec` is `F192VecVecDropSpec`, by `VecVec.drop_spec_one`.
-/

namespace ProverX64V3Clmul.Shim.Start.F192VecVecDrop

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.DropGlue.VecVec

@[expose] public section

/-- The pin's `drop_glue::<Vec<Vec<F192>>>` (`.LBB8_2`, `_4`, `_5`, `_6`). -/
def vvPin : Sh where
  K := 1
  size := 24
  code := ProverX64V3Clmul.Field.Gf264x3F192Vec.code
  entry := ProverX64V3Clmul.Field.Gf264x3F192Vec.entryLabel
  labs _ := open ProverX64V3Clmul.Field.Gf264x3F192Vec in (label_2, label_4, label_5, label_6)
  swap := true

theorem vvPin_row0 : vvPin.RowChk 0 := by and_intros <;> decide +kernel
theorem vvPin_ends : vvPin.EndChk := by and_intros <;> decide +kernel

theorem vvPin_ok : vvPin.Ok where
  pos := by decide
  fits := by decide
  rows | 0, _ => vvPin_row0 | _ + 1, h => by change _ < 1 at h; omega
  outers _ h := by change _ < 1 at h; omega
  ends := vvPin_ends

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat}

/-- **The pin's `drop_glue::<Vec<Vec<F192>>>` meets `F192VecVecDropSpec`**, placed at `k`, using
`free`'s contract with `Sf ≤ S - 48` bytes of stack. -/
theorem f192VecVecDrop_spec (hp : Placed ProverX64V3Clmul.Field.Gf264x3F192Vec.code k)
    (hdk : DfKept) (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : F192VecVecDropSpec rt S :=
  drop_spec_one (sh := vvPin) vvPin_ok rfl hp hdk hfree hS

end

#guard_axioms f192VecVecDrop_spec

end ProverX64V3Clmul.Shim.Start.F192VecVecDrop
