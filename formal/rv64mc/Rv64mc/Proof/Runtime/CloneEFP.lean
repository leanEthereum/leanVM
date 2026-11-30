/-
  Rv64mc.Proof.Runtime.CloneEFP

  A second functional contract of `<Vec<E> as Clone>::clone` (function 55), beside `CloneEF.CloneSpecF`: its
  postcondition adds the result's pointer for an empty source (`Ptr0`): the dangling `8`, below `NEXT`, so the empty
  buffer is `Live` (as `ColumnClaimAt` asks of a point). The proof is a run to `Ptr0` alone (`ptr0_total`), combined
  with `CloneEF.e_totalF` by `HoldsT.and_post`.

  ## Main definitions

  * `Ptr0`, `ClonePostP`, `CloneSpecP`, `specWP`

  ## Main results

  * `ptr0_total`, `e_totalP`, `ofP`
-/

import Rv64mc.Proof.Runtime.CloneEF
import Rv64mc.Core.HoldsTComb

namespace Rv64mc.Proof.Runtime.CloneEFP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Runtime.CloneT
open Rv64mc.Proof.Runtime.CloneEF

/-- An empty source: the result's pointer the dangling `8`, below `NEXT` (sealed for the executor). -/
@[irreducible] def Ptr0 (env : Env) (regs : Reg → Word) (m' : MachineState) : Prop :=
  (regs .x12).toNat = 0 → vecPtr m' (regs .x10) = 8#64 ∧ env.Live m' (vecPtr m' (regs .x10)) 0

theorem ptr0_elim {env : Env} {regs : Reg → Word} {m' : MachineState} (h : Ptr0 env regs m')
    (h0 : (regs .x12).toNat = 0) : vecPtr m' (regs .x10) = 8#64 ∧ env.Live m' (vecPtr m' (regs .x10)) 0 := by
  unfold Ptr0 at h; exact h h0

set_option rv_sym.heap true in
/-- **An empty source's result points at the dangling `8`**, `clone`'s run to `Ptr0` alone. -/
theorem ptr0_total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Gen.Alloc.Vec.VecE.AsClone.Clone.Link)
    (hp : p[i]? = some (Gen.Alloc.Vec.VecE.AsClone.Clone.tmpl L)) (hL : L.WF p)
    {need needA needM needH : Nat} (hnA : 48 + needA ≤ need) (hnM : 48 + needM ≤ need) (hnH : 48 + needH ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA) (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (hhe : Aborts env p L.handleError.idx needH) (es : List (Word × Word)) :
    HoldsT env p i need (ClonePreF env es) (fun regs _ _ m' => Ptr0 env regs m') SretVecOut AbortStop := by
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp with [hL] using [hal', hcp, hhe]
  -- the empty source: the header's three stores, the pointer the dangling `8`
  · beta_reduce
    unfold Ptr0
    intro _
    have hW : InWin env (regs .x10) 24 := hpre_8
    have ho : (regs .x10).toNat + 24 < 2 ^ 64 := hpre_7
    have hge := hpre_13.next_ge
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have h8 : ((((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
        (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64)
        (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem (regs .x10) 0#64).setMem
        (regs .x10 + 8#64) 8#64).setMem (regs .x10 + 16#64) 0#64).getMem (regs .x10 + 8#64) = 8#64 := by
      rw [MachineState.getMem_setMem_ne (FinishGrow.ne816 ho), MachineState.getMem_setMem_eq]
    unfold vecPtr
    simp only [Layouts.Vec.ptr]
    refine ⟨h8, ?_⟩
    unfold Env.Live
    rw [h8, next_setMem_win hW (o := 16) (by decide), next_setMem_win hW (o := 8) (by decide),
      next_setMem_win0 hW (by decide)]
    have hl := env.layout
    have hs := hpre_3
    have t8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := toNat_add_neg rfl (by omega)
    have t16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := toNat_add_neg rfl (by omega)
    have t24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := toNat_add_neg rfl (by omega)
    have t32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := toNat_add_neg rfl (by omega)
    have t40 : (top + 18446744073709551576#64).toNat = top.toNat - 40 := toNat_add_neg rfl (by omega)
    rw [Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega),
      Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega)]
    simp only [show (8#64 : Word).toNat = 8 from rfl]
    omega
  all_goals
    obtain ⟨hsh, hle⟩ := shl_ok (s := 4) (by decide) hc_1
    simp only [show (9223372036854775800#64 : Word).toNat = 9223372036854775800 from rfl, Nat.reducePow] at hsh hle
    have hl := env.layout
    have hEnd := hpre_13.heapEnd_le
  -- `len * size = 0` with `len ≠ 0`: not reached, `len` is below `2 ^ 61`
  all_goals try
    have h0 : (regs .x12 <<< 4).toNat = 0 := by rw [hc_2]; rfl
    exact absurd (BitVec.eq_of_toNat_eq (by rw [show (0#64 : Word).toNat = 0 from rfl]; omega)) hc
  all_goals
    have hn0 : (regs .x12).toNat ≠ 0 := by
      intro h
      have h3 : regs .x12 <<< 4 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hsh, h]; rfl)
      first | exact hc_2 h3 | exact hc h3
  -- a nonempty source: `Ptr0` holds vacuously
  all_goals try (unfold Ptr0; exact fun h => absurd h hn0)
  all_goals
    obtain ⟨hq1, hq2, hq3⟩ := hpre_10.resolve_left hn0
    unfold Env.Live at hq2
    have ho : (regs .x10).toNat + 24 < 2 ^ 64 := hpre_7
  · omega
  · omega
  · intro _ b h1 h2
    unfold InRange at h1 h2
    omega
  · have hn2 := hret2_14.2.1
    rw [hsh]
    exact .inr ⟨.inl ⟨by omega, by omega⟩, by unfold OffStack; omega, inWindow_iff.2 (.inl ⟨by omega, by omega⟩),
      by unfold OffStack; omega⟩

/-- The postcondition: `CloneEF.ClonePostF` and `Ptr0`. -/
def ClonePostP (env : Env) (es : List (Word × Word)) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  ClonePostF env es regs m r' m' ∧ Ptr0 env regs m'

/-- **The second functional total contract of `<Vec<E> as Clone>::clone`**: `CloneSpecF`'s with `Ptr0`. -/
def CloneSpecP (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ es, HoldsT env p i need (ClonePreF env es) (ClonePostP env es) SretVecOut AbortStop

/-- **Its windowed partial contract.** -/
def specWP (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ es, HoldsW env p i need (ClonePreF env es) (ClonePostP env es) SretVecOut

theorem ofP {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : CloneSpecP env p i need) : specWP env p i need :=
  fun es => (h es).holds_abort_code

/-- **`<Vec<E> as Clone>::clone` copies its source's elements, and an empty one's result points at `8`.** -/
theorem e_totalP (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Gen.Alloc.Vec.VecE.AsClone.Clone.Link)
    (hp : p[i]? = some (Gen.Alloc.Vec.VecE.AsClone.Clone.tmpl L)) (hL : L.WF p)
    {need needA needM needH : Nat} (hnA : 48 + needA ≤ need) (hnM : 48 + needM ≤ need) (hnH : 48 + needH ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA) (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (hhe : Aborts env p L.handleError.idx needH) : CloneSpecP env p i need := fun es =>
  (e_totalF env p i L hp hL hnA hnM hnH hal hcp hhe es).and_post (ptr0_total env p i L hp hL hnA hnM hnH hal hcp hhe es)

end Rv64mc.Proof.Runtime.CloneEFP

/-- info: 'Rv64mc.Proof.Runtime.CloneEFP.e_totalP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.CloneEFP.e_totalP
