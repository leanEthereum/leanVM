/-
  Rv64mc.Proof.Runtime.TryAllocateIn

  `RawVecInner::try_allocate_in` meets its partial contracts, both instances: the guest crate's (`TryAllocRv64Spec`)
  and the verifier's (`TryAllocSpec`, the zeroed bytes included). The total proofs (`TryAllocateInT`,
  `TryAllocateInZT`) replayed against `alloc`'s and `memset`'s partial contracts (`AllocSpec`, `MemsetSpecO`),
  without the windows: the result's three stores keep `NEXT` because its slot is the caller's (`Env.Owned`), in
  place of the total proofs' `SretWin`.

  ## Main results

  * `rv64_ok`, `ok`
-/

import Rv64mc.Proof.Runtime.TryAllocateInZT
import Rv64mc.Spec.Runtime.MemsetOwned
import Rv64mc.Tactic.Sym
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Runtime.TryAllocateIn

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.TryAllocateInT (res3_cap res3_ptr TryAllocSafePost)
open Rv64mc.Proof.Runtime.TryAllocateInZT (ZeroPost tryAllocPost_of getByte_setMem_apart)

/-- The words of a caller's slot are not `NEXT`'s. -/
theorem slot_ne_next {env : Env} {m : MachineState} {top o : Word} (h : env.Owned m top o 24)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat) :
    ∀ k, k < 24 → o + BitVec.ofNat 64 k ≠ env.nextAddr := fun k hk => by
  have ho := h.2
  exact h.not_next hnx hlim ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩

/-- The result's three stores keep `NEXT`, its slot apart from it. -/
theorem res3_next {env : Env} {M : MachineState} {o a b t : Word}
    (hne : ∀ k, k < 24 → o + BitVec.ofNat 64 k ≠ env.nextAddr) :
    env.next (((M.setMem (o + 8#64) a).setMem (o + 16#64) b).setMem o t) = env.next M := by
  unfold Env.next
  rw [MachineState.getMem_setMem_ne (Ne.symm (by simpa using hne 0 (by decide))),
    MachineState.getMem_setMem_ne (Ne.symm (hne 16 (by decide))),
    MachineState.getMem_setMem_ne (Ne.symm (hne 8 (by decide)))]

set_option rv_sym.heap true in
/-- **The guest crate's `try_allocate_in` meets `TryAllocRv64Spec`**, with 48 bytes of stack beyond `alloc`'s. -/
theorem rv64_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat)
    (L : Gen.Alloc.RawVec.RawVecInner.TryAllocateInInVerifierRv64.Link)
    (hp : p[i]? = some (Gen.Alloc.RawVec.RawVecInner.TryAllocateInInVerifierRv64.tmpl L)) (hL : L.WF p)
    {need needA : Nat} (hn : 48 + needA ≤ need) (hal : AllocSpec env p L.alloc.idx needA) :
    TryAllocRv64Spec env p i need := by
  rv_auto hp with [hL] using [hal]
  all_goals try (rv_sym hp with [hL] using [hal])
  all_goals
    have ho : (regs .x10).toNat + 24 < 2 ^ 64 := hpre_7
    have hne := slot_ne_next (env := env) (top := top) ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩ hpre_5 (by omega)
  -- `Ok` with no bytes: capacity `0`, the alignment as the pointer
  · intro _
    have hb := FinishGrow.bytes_ok hc_1 hpre_8 (by omega)
    rw [res3_cap ho, res3_ptr ho]
    refine ⟨by rw [Nat.mul_comm, ← hb.1]; exact hb.2, .inl ⟨?_, rfl, rfl⟩⟩
    rw [Nat.mul_comm, ← hb.1, hc]; rfl
  -- `alloc`'s argument
  · exact (FinishGrow.bytes_ok hc_1 hpre_8 (by omega)).2
  -- `Ok` with the block `alloc` returned, or `Err`
  all_goals first
    | (intro h
       simp only [taTagAt, MachineState.getMem_setMem_eq] at h
       exact absurd h (by decide))
    | (intro _
       have hb := FinishGrow.bytes_ok hc_1 hpre_8 (by omega)
       rw [res3_cap ho, res3_ptr ho]
       rw [hb.1, Nat.mul_comm] at hret1_18
       refine ⟨by rw [Nat.mul_comm, ← hb.1]; exact hb.2,
         .inr ⟨?_, rfl, ⟨hret1_16, by rw [res3_next hne]; omega⟩, hret1_17⟩⟩
       intro h0
       rw [Nat.mul_comm, ← hb.1] at h0
       exact hc_2 (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)))

set_option rv_sym.heap true in
/-- **The verifier's `try_allocate_in` meets `TryAllocSpec`**, with 48 bytes of stack beyond `alloc`'s and
    `memset`'s. -/
theorem ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat)
    (L : Gen.Alloc.RawVec.RawVecInner.TryAllocateInInVerifier.Link)
    (hp : p[i]? = some (Gen.Alloc.RawVec.RawVecInner.TryAllocateInInVerifier.tmpl L)) (hL : L.WF p)
    {need needA needM : Nat} (hnA : 48 + needA ≤ need) (hnM : 48 + needM ≤ need)
    (hal : AllocSpec env p L.alloc.idx needA) (hms : MemsetSpecO env p L.memset.idx needM) :
    TryAllocSpec env p i need := by
  suffices h : Holds env p i need (TryAllocPre env)
      (fun regs m r' m' => TryAllocSafePost env regs m r' m' ∧ ZeroPost regs m r' m') TryAllocOut from
    Holds.mono h (fun _ _ h => h) (fun _ _ _ _ _ ⟨h1, h2⟩ => tryAllocPost_of h1 h2) fun _ _ _ _ h => h
  rv_auto hp with [hL] using [hal, hms]
  all_goals try (rv_sym hp with [hL] using [hal, hms])
  all_goals
    have ho : (regs .x10).toNat + 24 < 2 ^ 64 := hpre_7
    have hne := slot_ne_next (env := env) (top := top) ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩ hpre_5 (by omega)
  -- `Ok` with no bytes: capacity `0`
  · intro _
    have hb := FinishGrow.bytes_ok hc_1 hpre_8 hpre_9
    rw [res3_cap ho]
    refine ⟨by rw [Nat.mul_comm, ← hb.1]; exact hb.2, .inl ⟨?_, rfl⟩⟩
    rw [Nat.mul_comm, ← hb.1, hc]; rfl
  · intro _ hn
    have hb := FinishGrow.bytes_ok hc_1 hpre_8 hpre_9
    exact absurd (by rw [Nat.mul_comm, ← hb.1, hc]; rfl) hn
  -- `alloc`'s argument
  · exact (FinishGrow.bytes_ok hc_1 hpre_8 hpre_9).2
  -- `Ok` with the block `alloc` returned, zeroed by `memset` or not, or `Err`
  all_goals try
    have hb := FinishGrow.bytes_ok hc_1 hpre_8 hpre_9
    rw [hb.1, Nat.mul_comm] at hret1_18
  all_goals try have hn2 : (env.next m1).toNat ≤ (env.next m2).toNat := hret2_14.1
  all_goals first
    | (intro h
       simp only [taTagAt, MachineState.getMem_setMem_eq] at h
       exact absurd h (by decide))
    | (intro _
       rw [res3_cap ho, res3_ptr ho]
       refine ⟨by rw [Nat.mul_comm, ← hb.1]; exact hb.2,
         .inr ⟨?_, rfl, ⟨hret1_16, by rw [res3_next hne]; omega⟩, hret1_17⟩⟩
       intro h0
       rw [Nat.mul_comm, ← hb.1] at h0
       exact hc_2 (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)))
    | (intro _ _ h; exact absurd ‹regs .x12 = 0#64› h)
    | (intro _ _ _ k hk
       have hl := env.layout
       have hn1 := hret1_14.2.1
       have := env.stackLimit.isLt
       have := top.isLt
       have h6 : (regs .x10).toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x10).toNat := by
         rw [← hpre_2]; exact hpre_6
       rw [res3_ptr ho]
       have hx : (r1 .x10 + BitVec.ofNat 64 k).toNat = (r1 .x10).toNat + k := toNat_add_ofNat (by omega)
       have h8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
       have h16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
       rw [getByte_setMem_apart (by omega), getByte_setMem_apart (by omega), getByte_setMem_apart (by omega),
         hret2_17 k (by rw [hb.1, Nat.mul_comm]; exact hk)]
       rfl)

end Rv64mc.Proof.Runtime.TryAllocateIn

/-- info: 'Rv64mc.Proof.Runtime.TryAllocateIn.rv64_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.TryAllocateIn.rv64_ok

/-- info: 'Rv64mc.Proof.Runtime.TryAllocateIn.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.TryAllocateIn.ok
