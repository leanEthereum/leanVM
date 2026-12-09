/-
  LeanVM.Guest.B1.Main.MainKNode

  `main`'s node at every re-choice of its token values and temporaries (`KNode`).
-/

module

public import LeanVM.Guest.B1.Common.KNodeKeep
public import LeanVM.Guest.B1.Main.MainKeccak
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«main»

/-!
# `main`, `KNode`

`main`'s `KECCAK` (`main_keccakExact`) reads, besides its path, the branch value and the pair hash's six cells
(`mainKeep`): kept by a re-choice of the tokens and temporaries when none of them is one (`main_knode`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec

@[expose] public section

/-- The values `main`'s `KECCAK` reads: the branch value, the root's cells, the challenge, the zero, the digest. -/
def mainKeep : List V :=
  [.n (val% «main» "s48#1"), .n (val% «main» "root_0"), .n (val% «main» "root_1"), .n (val% «main» "z"),
    .n (val% «main» "s48.t.s1#1[1]"), .n (val% «main» "s48.t.s1#0"), .n (val% «main» "s48.t.s1#0[1]")]

/-- `main`'s data fact on `mainKeep`'s values: in the branch that verifies blobs, the pair hash's digest. -/
def MainKD : List E → Prop
  | [c, r0, r1, z, o, d0, d1] => c = 0 → HashesPair r0 r1 z o d0 d1
  | _ => False

theorem main_not_free : fn_idx% «main» ∉ freeFns := by decide

/-- **`main` is `KNode`**, on any decoration, when its pair hash's values are neither tokens nor temporaries. -/
theorem main_knode {tk : FnId → V → Bool} {σ : Val} {sp : V → KeccakState}
    (hk : ∀ v ∈ mainKeep, tk fn_idx% «main» v = false ∧ v ∉ coreProgram.temps fn_idx% «main»)
    (hD : MainKD (mainKeep.map σ)) : KNode coreProgram tk fn_idx% «main» σ sp [] :=
  KNode.of_keep main_not_free mainKeep hk MainKD hD fun σ' _ _ fn _ _ hf hw hes hd _ => by
    rw [find_main] at hf
    cases hf
    exact main_keccakExact hw hes hd

end
end LeanVM.Guest.B1.Main
