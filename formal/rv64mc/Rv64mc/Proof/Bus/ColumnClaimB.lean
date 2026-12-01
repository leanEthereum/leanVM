/-
  Rv64mc.Proof.Bus.ColumnClaimB

  `verify_bus_balance`'s closure `|column, point, value| ColumnClaim { column, point: point.to_vec(), value }` never
  aborts where the heap at entry holds the point's copy and `alloc`'s rounding (`ClaimSpecB`): `alloc` is called
  under `Fits` (`AllocB`), so it returns a block and `handle_error` is not called. The proof is `ColumnClaimT`'s,
  with `alloc` through `AllocSpecB`.

  ## Main definitions

  * `claimBudget`, `ClaimPreB`, `ClaimSpecB`

  ## Main results

  * `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Bus.ColumnClaimT
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Runtime.WinB
import Rv64mc.Proof.Multilinear.OwnSliceB

namespace Rv64mc.Proof.Bus.ColumnClaimB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Proof.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT VecT)
open Rv64mc.Proof.Runtime.AllocB (AllocSpecB allocBudget)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Runtime.CloneT (next_setMem_win next_setMem_win0)
open Rv64mc.Proof.Bus.ColumnClaimT (ClaimPreT ClaimPostT)

/-- The closure's budget: the point's copy, `len` (`a3`) elements of `16` bytes, and `alloc`'s rounding. -/
def claimBudget (regs : Reg → Word) (_m : MachineState) : Nat := (regs .x13).toNat * 16 + 7

/-- The closure's precondition with no abort: `ClaimPreT` and `Fits`. -/
def ClaimPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  ClaimPreT env regs m ∧ Fits env claimBudget regs m

/-- **`verify_bus_balance::{closure#0}` with no abort.** -/
def ClaimSpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (ClaimPreB env) (ClaimPostT env)
    (fun regs _ => InRange (regs .x10) Layouts.ColumnClaim.byteSize)

set_option rv_sym.heap true in
/-- **`verify_bus_balance::{closure#0}` never aborts** under `ClaimPreB`, with 80 bytes of stack beyond its
    callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Gen.Verifier.Bus.VerifyBusBalance.Closure0.Link)
    (hp : p[i]? = some (Gen.Verifier.Bus.VerifyBusBalance.Closure0.tmpl L)) (hL : L.WF p)
    {need needA needM needH : Nat} (hnA : 80 + needA ≤ need) (hnM : 80 + needM ≤ need) (hnH : 80 + needH ≤ need)
    (hal : AllocSpecB env p L.alloc.idx needA) (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (hhe : Aborts env p L.handleError.idx needH) : ClaimSpecB env p i need := by
  rv_autoT hp with [hL] using [hal, hcp, hhe]
  -- `alloc`'s `Fits`: the nine stack saves keep `NEXT`; the shift does not wrap, the budget fits
  all_goals try (show (env.next _).toNat + allocBudget _ _ ≤ env.heapEnd.toNat
                 have h11 := hpre_11
                 unfold claimBudget at h11
                 have hlt := env.heapEnd.isLt
                 have hsh : (regs .x13 <<< 4).toNat = (regs .x13).toNat * 16 := by
                   rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
                 simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hsh]
                 omega)
  all_goals simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr,
    Layouts.ColumnClaim.byteSize, Layouts.ColumnClaim.value, Nat.reduceAdd] at *
  all_goals try rv_closeT
  all_goals
    have hl := env.layout
    have hEnd := hpre_13.heapEnd_le
    have hge := hpre_13.next_ge
    have hn0 : (regs .x13).toNat ≠ 0 := fun h => by
      first | exact hc_1 (BitVec.eq_of_toNat_eq h) | exact hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨hq1, hq2, hq3⟩ := hpre_10.resolve_left hn0
    unfold Env.Live at hq2
    have hsh : (regs .x13 <<< 4).toNat = (regs .x13).toNat * 16 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by have := env.heapEnd.isLt; omega)]
    try rw [hsh] at hret1_18
    try rw [hsh]
  · omega
  · omega
  · intro _ b h1 h2
    unfold InRange at h1 h2
    omega
  · have hn2 := hret1_14.2.1
    exact .inr ⟨.inl ⟨by omega, by omega⟩, by unfold OffStack; omega, inWindow_iff.2 (.inl ⟨by omega, by omega⟩),
      by unfold OffStack; omega⟩
  all_goals
    have hW : InWin env (regs .x10) 48 := hpre_8
    try unfold Env.Live
    try unfold Env.Fresh
    rw [next_setMem_win hW (o := 40) (by decide), next_setMem_win hW (o := 32) (by decide),
      next_setMem_win hW (o := 24) (by decide), next_setMem_win hW (o := 16) (by decide),
      next_setMem_win hW (o := 8) (by decide), next_setMem_win0 hW (by decide)]
    have hn3 := hret3_14.1
  · exact .inr ⟨by omega, by omega, hret1_17⟩
  · exact .inr ⟨by omega, by omega⟩

/-- `ClaimPreB` at the heap end `hE = NEXT + claimBudget`: the result's slot `Owned`, so `Placed`; the point's
    `BufT` reads `NEXT` only. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (ClaimPreB env) ret top regs m)
    (hle : (env.next m).toNat + claimBudget regs m = hE.toNat) : ClaimPreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨ho, hw, ha, hb⟩, hf⟩, -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  unfold Fits at hf
  refine ⟨⟨ho, Rv64mc.Proof.Multilinear.OwnSliceB.inWin_lower hw ho hlim hn (by omega), ha, hb⟩, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd (by omega)]
  exact Nat.le_of_eq hle

/-- **The closure's heap use**: `NEXT` at most `claimBudget` higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : ClaimSpecB env p i need)
    (hl : ∀ hE, ClaimSpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (ClaimPreB env)
      (fun regs m r' m' => ClaimPostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + claimBudget regs m)
      (fun regs _ => InRange (regs .x10) Layouts.ColumnClaim.byteSize) :=
  HoldsT.within (Pre := ClaimPreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Bus.ColumnClaimB

/-- info: 'Rv64mc.Proof.Bus.ColumnClaimB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.ColumnClaimB.total
