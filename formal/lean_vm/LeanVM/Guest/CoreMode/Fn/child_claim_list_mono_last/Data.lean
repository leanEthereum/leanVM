/-
  LeanVM.Guest.CoreMode.Fn.child_claim_list_mono_last.Data

  `child_claim_list_mono_last`'s own routing data (`CoreMode/FnReg.lean`): its nonzero divisor, its ghost family's
  specializations.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Renumber
public import LeanVM.Guest.B1.Digest.MonoDefs
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono_last__L»
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono_last__L1»
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono_last__L16»

namespace LeanVM.Guest.CoreMode.Own.child_claim_list_mono_last

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **Its divisor, nonzero** (`CoreMode.coreNzs`): `child_claim_list_mono_last__L0`'s parameter `region`. -/
def nzs : List (FnId × V) :=
  [(fn_idx% «child_claim_list_mono_last__L0», .n (valf% «child_claim_list_mono_last» "region"))]

/-- The walk's table entry of a specialization with claims, read from its record (`rec[g^(KECCAK_STATE + 1)]`). -/
def mlEnt : ℕ := val% «child_claim_list_mono_last__L1» «child_claim_list_mono_last__L16» "s1.e.s2#1"

/-- The first gap value of a specialization with claims (every one's, named in `L1` and `L16`). -/
def mlGap : ℕ := val% «child_claim_list_mono_last__L1» «child_claim_list_mono_last__L16»
  "s1.e.s2.i2:child_claims_mono.s0.u0.s0#0"

/-- The gaps' stride: claim `i`'s gap is value `mlGap + mlStride·i`. -/
def mlStride : ℕ := val% «child_claim_list_mono_last__L16» "gap@2" - mlGap

/-- **Its ghost family's reads** (`CoreMode.mlSub`): claim `jj`'s entry
`[ent]·Π_{i ≤ jj}[mlGap + mlStride·i]^CLAIM_CELLS`, below the exponent of `limit_g`; and its links (`CoreMode.mlGl`):
its caller's cell `2` (the entries) its one ghost slot, after its four parameters, cell `5` its parameter `limit_g`. -/
def mlShape : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ) :=
  (mlEnt, mlGap, mlStride, valf% «child_claim_list_mono_last» "limit_g",
    [(2, 4, 0), (5, valf% «child_claim_list_mono_last» "limit_g", 0)])

/-- **Its ghost family's specializations** (`CoreMode.mlK`): `child_claim_list_mono_last__L{k}`, `1 ≤ k < 17`, at
`k` of `mlNames`. -/
def mlLoops : List (FnId × ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (List.range 16).map (fun j ↦ (B1.Digest.mlNames.getD (j + 1) 0, j + 1, mlShape))

end

end LeanVM.Guest.CoreMode.Own.child_claim_list_mono_last
