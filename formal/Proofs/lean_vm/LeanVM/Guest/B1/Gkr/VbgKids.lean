/-
  LeanVM.Guest.B1.Gkr.VbgKids

  `verify_bus_gkr`'s point copy `verify_bus_gkr_loop0` complete and placed.
-/

module

public import LeanVM.Guest.B1.Gkr.VbgCpl
public import LeanVM.Guest.B1.Common.Demands
public import LeanVM.Guest.Budget.Bounded
public import LeanVM.Core.Memory.LoopPre
public import LeanVM.Core.Memory.SizeTotal
import LeanVM.Guest.B1.Fwd.PureIn
import LeanVM.Core.Memory.Straight

/-!
# `verify_bus_gkr`'s point copy, placed

`verify_bus_gkr_loop0` from `1` below `g^m` loads the `m` words of the point at `row` and at
`zeta` and returns nothing: a pure loop, complete by its relation on every memory holding both
(`vbgLoop_complete`), within its words (`TotalLeOn … LoopPre`).

* `vbgLoop_completeAt`: complete, placed, within `m · K8 + fs` words;
* `vbgLoop_completeAtDem`: the same with no demand.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

theorem vbgLoop_pure : coreProgram.PureIn [vbgLoopName] := pureIn_of_pureInB (by decide +kernel)

/-- **`verify_bus_gkr_loop0` complete, placed, within its words**: from `1` below `g^m`,
`0 < m`, on a memory holding the `m` words `pt` at `row` and at `zeta`. -/
theorem vbgLoop_completeAt {m : ℕ} (hm0 : 0 < m) (hm : m < 2 ^ 64 - 1) {pt : List E} (hl : pt.length = m)
    (rowE zE : ℕ) {K8 : ℕ}
    (hT : TotalLeOn coreProgram fs vbgLoopName LoopPre fun a ↦ logG (a.getD 1 0) * K8 + fs vbgLoopName)
    (κ : ℕ) :
    CompleteAtDTB fs cert κ vbgLoopName [(rowE, pt), (zE, pt)]
      [1, gen ^ m, ofK (addressOfIndex zE), ofK (addressOfIndex rowE)] (Returns []) (fun _ => True)
      (m * K8 + fs vbgLoopName) := by
  refine (completeAt_of_rel_pureBat vbgLoop_pure (List.mem_singleton_self _) (fun rd hL ↦ ?_) κ
    fun rd t hname hv hb ↦ ?_).toDTB
  · exact vbgLoop_complete hm0 hl (hL _ List.mem_cons_self) (hL _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · have h := hT rd t _ _ hname (loopPre_gen hm0 hm _) hv hb
    simpa [logG_gen_pow hm] using h

/-- **`verify_bus_gkr_loop0` complete, placed, with no demand.** -/
theorem vbgLoop_completeAtDem {m : ℕ} (hm0 : 0 < m) (hm : m < 2 ^ 64 - 1) {pt : List E}
    (hl : pt.length = m) (rowE zE : ℕ) {K8 : ℕ}
    (hT : TotalLeOn coreProgram fs vbgLoopName LoopPre fun a ↦ logG (a.getD 1 0) * K8 + fs vbgLoopName)
    (κ : ℕ) :
    CompleteAtDem fs cert κ vbgLoopName (fun _ => [(rowE, pt), (zE, pt)])
      [1, gen ^ m, ofK (addressOfIndex zE), ofK (addressOfIndex rowE)]
      (fun _ rets Lout Ldem => Returns [] rets Lout ∧ Ldem = []) (fun _ _ => True)
      (m * K8 + fs vbgLoopName) :=
  CompleteAtDem.ofFBT (Out := fun _ => Returns []) (T := fun _ _ => True)
    (vbgLoop_completeAt hm0 hm hl rowE zE hT κ)

end
end LeanVM.Guest.B1.Tables
