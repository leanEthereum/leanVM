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
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono_last__L1_L0»
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono_last__L1_L1»

namespace LeanVM.Guest.CoreMode.Own.child_claim_list_mono_last

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **Its divisor, nonzero** (`CoreMode.coreNzs`): `child_claim_list_mono_last__L0_L{f}`'s parameter `region`. -/
def nzs : List (FnId × V) :=
  [(fn_idx% «child_claim_list_mono_last__L0_L0», .n (valf% «child_claim_list_mono_last» "region")),
    (fn_idx% «child_claim_list_mono_last__L0_L1», .n (valf% «child_claim_list_mono_last» "region"))]

/-- The parameter `ent` of a specialization with claims (its name is rebound by the walk). -/
def mlEnt : ℕ := val% «child_claim_list_mono_last__L1_L0» «child_claim_list_mono_last__L1_L1» "#0[2]"

/-- The first gap value of a specialization with claims (every one's, named in `L1_L0` and `L1_L1`). -/
def mlGap : ℕ := val% «child_claim_list_mono_last__L1_L0» «child_claim_list_mono_last__L1_L1»
  "s1.e.s2.i0:child_claims_mono.s0.u0.s0#0"

/-- **Its ghost family's reads** (`CoreMode.mlSub`): claim `jj`'s entry `[ent]·Π_{i ≤ jj}[mlGap + 7i]^CLAIM_CELLS`,
below the exponent of `limit_g`; and its links (`CoreMode.mlGl`): its caller's cell `2` (the entries) its one ghost
slot, after its six parameters, cell `5` its parameter `limit_g`. -/
def mlShape : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ) :=
  (mlEnt, mlGap, 7, valf% «child_claim_list_mono_last» "limit_g",
    [(2, 6, 0), (5, valf% «child_claim_list_mono_last» "limit_g", 0)])

/-- **Its ghost family's specializations** (`CoreMode.mlK`): `child_claim_list_mono_last__L{k}_L{f}`,
`1 ≤ k < 17`, at `17 f + k` of `mlNames`. -/
def mlLoops : List (FnId × ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (List.range 16).map (fun j ↦ (B1.Digest.mlNames.getD (j + 1) 0, j + 1, mlShape)) ++
    (List.range 16).map (fun j ↦ (B1.Digest.mlNames.getD (17 + j + 1) 0, j + 1, mlShape))

end

end LeanVM.Guest.CoreMode.Own.child_claim_list_mono_last
