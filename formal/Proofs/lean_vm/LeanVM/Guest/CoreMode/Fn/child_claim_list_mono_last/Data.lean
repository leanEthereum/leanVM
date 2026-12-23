/-
  LeanVM.Guest.CoreMode.Fn.child_claim_list_mono_last.Data

  `child_claim_list_mono_last`'s own routing data (`CoreMode/FnReg.lean`): its nonzero divisor, its
  ghost family's specializations, at each entry size.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Renumber
public import LeanVM.Guest.B1.Digest.ListFns
public import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono_last__L»
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono_last__L1_L5»
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono_last__L16_L5»
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono_last__L1_L3»
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono_last__L16_L3»

namespace LeanVM.Guest.CoreMode.Own.child_claim_list_mono_last

open LeanVM.Guest LeanVM.Guest.Core
open LeanVM.Guest.B1.Digest (listFns5 listFns3)

@[expose] public section

/-- **Its divisor, nonzero** (`CoreMode.coreNzs`): the parameter `region` of the specializations
with no entry left. -/
def nzs : List (FnId × V) :=
  [(fn_idx% «child_claim_list_mono_last__L0_L5», .n (valf% «child_claim_list_mono_last» "region")),
    (fn_idx% «child_claim_list_mono_last__L0_L3», .n (valf% «child_claim_list_mono_last» "region"))]

/-- The walk's table entry of a specialization with entries, read from its record
(`rec[g^(KECCAK_STATE + 1)]`), at every entry size. -/
def mlEnt : ℕ := val% «child_claim_list_mono_last__L1_L5» «child_claim_list_mono_last__L16_L5»
  «child_claim_list_mono_last__L1_L3» «child_claim_list_mono_last__L16_L3» "s1.e.s2#1"

/-- The first gap value of a specialization with entries (every one's, named in `L1` and `L16` of
each entry size). -/
def mlGap : ℕ := val% «child_claim_list_mono_last__L1_L5» «child_claim_list_mono_last__L16_L5»
  «child_claim_list_mono_last__L1_L3» «child_claim_list_mono_last__L16_L3»
  "s1.e.s2.i2:child_claims_mono.s0.u0.s0#0"

/-- The gaps' stride at `CLAIM_CELLS` cells an entry: entry `i`'s gap is value
`mlGap + mlStride5·i`. -/
def mlStride5 : ℕ := val% «child_claim_list_mono_last__L16_L5» "gap@2" - mlGap

/-- The gaps' stride at `PCS_CELLS` cells an entry. -/
def mlStride3 : ℕ := val% «child_claim_list_mono_last__L16_L3» "gap@2" - mlGap

/-- The gaps' stride at `nc` cells an entry, a compiled size. -/
def mlStride (nc : ℕ) : ℕ := bif nc == guest_const% PCS_CELLS then mlStride3 else mlStride5

/-- Its links (`CoreMode.mlGl`): its caller's cell `2` (the entries) its one ghost slot, after its
four parameters, cell `5` its parameter `limit_g`. -/
def mlLinks : List (ℕ × ℕ × ℕ) := [(2, 4, 0), (5, valf% «child_claim_list_mono_last» "limit_g", 0)]

/-- **Its ghost family's reads** (`CoreMode.mlSub`) at `CLAIM_CELLS` cells an entry `C`: entry
`jj`'s cells from `[mlEnt]·Π_{i ≤ jj}[mlGap + mlStride5·i]^C`, below the exponent of `limit_g`; and
its links. -/
def mlShape5 : ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ) :=
  (guest_const% CLAIM_CELLS, mlEnt, mlGap, mlStride5,
      valf% «child_claim_list_mono_last» "limit_g", mlLinks)

/-- Its ghost family's reads at `PCS_CELLS` cells an entry, and its links. -/
def mlShape3 : ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ) :=
  (guest_const% PCS_CELLS, mlEnt, mlGap, mlStride3,
      valf% «child_claim_list_mono_last» "limit_g", mlLinks)

/-- Its ghost family's reads and links, each headed by its entry size. -/
def mlShapes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [mlShape5, mlShape3]

/-- **Its ghost family's specializations** (`CoreMode.mlK`): at each entry size,
`child_claim_list_mono_last__L{k}_L{cells}`, `1 ≤ k < 17`, at `k` of the size's `monoLast`. -/
def mlLoops : List (FnId × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (List.range 16).map (fun j ↦ (listFns5.monoLast.getD (j + 1) 0, j + 1, mlShape5)) ++
    (List.range 16).map (fun j ↦ (listFns3.monoLast.getD (j + 1) 0, j + 1, mlShape3))

end

end LeanVM.Guest.CoreMode.Own.child_claim_list_mono_last
