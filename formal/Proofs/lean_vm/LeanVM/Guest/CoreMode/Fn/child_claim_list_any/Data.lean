/-
  LeanVM.Guest.CoreMode.Fn.child_claim_list_any.Data

  `child_claim_list_any`'s own routing data (`CoreMode/FnReg.lean`): its callees' reads of its claim table, their
  callers, and its count of slots' exponent bound.
-/

module

public import LeanVM.Guest.CoreMode.Fam.ParamRef
import LeanVM.Guest.Program.AggregationNode
public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.CoreMode.Fam.CmReads
public import LeanVM.Guest.B1.Digest.ChildListDefs
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.child_claim_list_any_loop0
import LeanVM.Guest.Data.ValNames.child_claim_list_any_loop1
import LeanVM.Guest.Data.ValNames.«child_claim_list_last__L16»
public import LeanVM.Core

namespace LeanVM.Guest.CoreMode.Own.child_claim_list_any

open LeanVM.Core LeanVM.Guest

@[expose] public section

/-- **Its frame loops' reads**: in the slots at the `CLAIM_BIG`, the `CLAIM_GROUP` offsets a frame hints, the first
claim's value, the second's, then at a stride. -/
def loops : List (FnId × CmReads × List ℕ) :=
  [(fn_idx% «child_claim_list_any_loop0», .idx (val% «child_claim_list_any_loop0» "entries_ptr")
      ([val% «child_claim_list_any_loop0» "off_hint@1"] ++ (List.range (guest_const% CLAIM_BIG - 1)).map fun i ↦
        val% «child_claim_list_any_loop0» "off_hint@2" +
          (val% «child_claim_list_any_loop0» "off_hint@3" - val% «child_claim_list_any_loop0» "off_hint@2") * i),
      [2, 4]),
    (fn_idx% «child_claim_list_any_loop1», .idx (val% «child_claim_list_any_loop1» "entries_ptr")
      ([val% «child_claim_list_any_loop1» "off_hint@1"] ++ (List.range (guest_const% CLAIM_GROUP - 1)).map fun i ↦
        val% «child_claim_list_any_loop1» "off_hint@2" +
          (val% «child_claim_list_any_loop1» "off_hint@3" - val% «child_claim_list_any_loop1» "off_hint@2") * i),
      [2, 4])]

/-- The last claims' reads: their table parameter, the values of the first offset hinted and of the second, the others'
stride. -/
def lastShape : ℕ × ℕ × ℕ × ℕ :=
  (param% child_claim_list_last "entries_ptr", val% «child_claim_list_last__L16» "off_hint@1",
    val% «child_claim_list_last__L16» "off_hint@2",
    val% «child_claim_list_last__L16» "off_hint@3" - val% «child_claim_list_last__L16» "off_hint@2")

/-- The last claims' offsets, `j + 1` of them. -/
def lastOffs (j : ℕ) : List ℕ :=
  [lastShape.2.1] ++ (List.range j).map fun i ↦ lastShape.2.2.1 + lastShape.2.2.2 * i

/-- **Its callees over its table** (`CoreMode.cmK`): its loops and its last claims `child_claim_list_last__L{k}`,
`1 ≤ k < 17`, its frame's cells `2` (the entries) and `4` (`limit`) their two ghost slots. -/
def cmLoops : List (FnId × CmReads × List ℕ) :=
  loops ++ (List.range 16).map fun j ↦ (B1.Digest.cclNames.getD (j + 1) 0, .idx lastShape.1 (lastOffs j), [2, 4])

/-- **Its callees' callers** (`Res.termCallers`): it alone. -/
def stCallers : List (FnId × FnId) :=
  ([fn_idx% «child_claim_list_any_loop0», fn_idx% «child_claim_list_any_loop1»] ++ B1.Digest.cclNames).map
    (·, fn_idx% «child_claim_list_any»)

/-- **Its count of slots' exponent bound**, carried from `main`'s product of two addresses. -/
def expCarry : List (FnId × ℕ × ℕ × ℕ) :=
  [(fn_idx% «child_claim_list_any», param% child_claim_list_any "limit_g", 0, 8589934592)]

end

end LeanVM.Guest.CoreMode.Own.child_claim_list_any
