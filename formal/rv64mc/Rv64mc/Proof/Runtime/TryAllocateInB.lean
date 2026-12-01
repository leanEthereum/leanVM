/-
  Rv64mc.Proof.Runtime.TryAllocateInB

  `RawVecInner::try_allocate_in` never aborts and returns `Ok`, both instances, where the bytes asked for and the
  alignment fit below `2^63` (no `CapacityOverflow`) and the heap at entry holds the block and `alloc`'s rounding:
  the guest crate's (`TryAllocRv64SpecB`, over `TryAllocateInT.rv64_total`'s proof) and the verifier's
  (`TryAllocSpecZB`, over `TryAllocateInZT.total`'s, the zeroed bytes included). `alloc` is called under `Fits`
  (`AllocB`), so its block is not null; the overflow check passes by the precondition. The result `Ok` is what the
  callers need to rule out their `handle_error`.

  ## Main definitions

  * `taBudgetRv64`, `TryAllocRv64PreB`, `TryAllocRv64SpecB`, `taBudget`, `TryAllocPreB`, `TryAllocSpecZB`

  ## Main results

  * `rv64_total`, `total`, `rv64_preB_lower`, `preB_lower`, `rv64_within`, `within`
-/

import Rv64mc.Proof.Runtime.TryAllocateInZT
import Rv64mc.Proof.Runtime.FinishGrowB

namespace Rv64mc.Proof.Runtime.TryAllocateInB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.MemsetBytesT (MemsetSpecT)
open Rv64mc.Proof.Runtime.TryAllocateInT (SretWin OkBuf TryAllocSafePost res3_cap res3_ptr res3_next)
open Rv64mc.Proof.Runtime.TryAllocateInZT (ZeroPost tryAllocPost_of getByte_setMem_apart)
open Rv64mc.Proof.Runtime.AllocB (AllocSpecB allocBudget)
open Rv64mc.Proof.Runtime.FinishGrowB (no_overflow)
open Rv64mc.Proof.Runtime.WinB (Placed)

/-! ## The guest crate's instance -/

/-- The guest crate's budget: `count * size` bytes (`a1 * a3`) and `alloc`'s rounding. -/
def taBudgetRv64 (regs : Reg → Word) (_m : MachineState) : Nat := (regs .x11).toNat * (regs .x13).toNat + 7

/-- The guest crate's precondition with no abort: the total one, the bytes and the alignment (`a2`) at most `2^63`,
    `Fits`. -/
def TryAllocRv64PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  (TryAllocRv64Pre env regs m ∧ SretWin env regs m) ∧
    (regs .x11).toNat * (regs .x13).toNat + (regs .x12).toNat ≤ 2 ^ 63 ∧ Fits env taBudgetRv64 regs m

/-- **The guest crate's `try_allocate_in` with no abort**: `TryAllocRv64SpecT`'s postcondition, and `Ok`. -/
def TryAllocRv64SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (TryAllocRv64PreB env)
    (fun regs m r' m' => (TryAllocRv64Post env regs m r' m' ∧ OkBuf env (regs .x13).toNat regs m') ∧
      m'.getMem (taTagAt (regs .x10)) = 0#64) TryAllocOut

set_option rv_sym.heap true in
/-- **The guest crate's `try_allocate_in` with no abort and `Ok`**, with 48 bytes of stack beyond `alloc`'s. -/
theorem rv64_total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat)
    (L : Gen.Alloc.RawVec.RawVecInner.TryAllocateInInVerifierRv64.Link)
    (hp : p[i]? = some (Gen.Alloc.RawVec.RawVecInner.TryAllocateInInVerifierRv64.tmpl L)) (hL : L.WF p)
    {need needA : Nat} (hn : 48 + needA ≤ need) (hal : AllocSpecB env p L.alloc.idx needA) :
    TryAllocRv64SpecB env p i need := by
  rv_autoT hp with [hL] using [hal]
  all_goals try (rv_symT hp with [hL] using [hal])
  all_goals
    have ho : (regs .x10).toNat + 24 < 2 ^ 64 := hpre_7
    have hW : InWin env (regs .x10) 24 := hpre_12
    have hge := hpre_17.next_ge
  -- the result's tag `Ok` at the returns; the overflow not reached, the precondition leaves room
  all_goals try (rw [TryAllocateInT.res3_tag]; done)
  all_goals try (exfalso; exact hc (no_overflow (by rw [Nat.mul_comm]; exact hpre_14) hpre_8))
  -- `Ok` with no bytes: capacity `0`, the alignment as the pointer
  · intro _
    have hb := FinishGrow.bytes_ok hc_1 hpre_8 (by omega)
    rw [res3_cap ho, res3_ptr ho]
    refine ⟨by rw [Nat.mul_comm, ← hb.1]; exact hb.2, .inl ⟨?_, rfl, rfl⟩⟩
    rw [Nat.mul_comm, ← hb.1, hc]; rfl
  · intro _; rw [res3_cap ho]; exact .inl rfl
  -- `alloc`'s argument and `Fits`
  · exact (FinishGrow.bytes_ok hc_1 hpre_8 (by omega)).2
  · have hb := FinishGrow.bytes_ok hc_1 hpre_8 (by omega)
    have h15 := hpre_15
    unfold Fits taBudgetRv64 at h15
    simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [hb.1, Nat.mul_comm]
    exact h15
  -- `Ok` with the block `alloc` returned
  · intro _
    have hb := FinishGrow.bytes_ok hc_1 hpre_8 (by omega)
    rw [res3_cap ho, res3_ptr ho]
    rw [hb.1, Nat.mul_comm] at hret1_18
    refine ⟨by rw [Nat.mul_comm, ← hb.1]; exact hb.2,
      .inr ⟨?_, rfl, ⟨hret1_16, by rw [res3_next hW]; omega⟩, hret1_17⟩⟩
    intro h0
    rw [Nat.mul_comm, ← hb.1] at h0
    exact hc_2 (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
  · intro _
    have hb := FinishGrow.bytes_ok hc_1 hpre_8 (by omega)
    rw [res3_cap ho, res3_ptr ho]
    rw [hb.1, Nat.mul_comm] at hret1_18
    refine .inr ⟨by omega, ?_, hret1_17⟩
    unfold Env.Live
    rw [res3_next hW]
    omega


/-- `TryAllocRv64PreB` at the heap end `hE = NEXT + taBudgetRv64`: the result's slot `Owned` (below `NEXT` or above the
    stack pointer), so `Placed`. -/
theorem rv64_preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (TryAllocRv64PreB env) ret top regs m)
    (hle : (env.next m).toNat + taBudgetRv64 regs m = hE.toNat) :
    TryAllocRv64PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hp, hw, ha⟩, hb, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨hp, Runtime.WinB.InWin.lower hw ?_ hn hge, ha⟩, hb, ?_⟩
  · rcases hp.1.1 with h1 | h1
    · exact .inl h1
    · rw [ht] at h1
      exact .inr (show env.stackLimit.toNat ≤ (regs .x10).toNat by omega)
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **The guest crate's `try_allocate_in`'s heap use**: `NEXT` at most `taBudgetRv64` higher (`HoldsT.within`). -/
theorem rv64_within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : TryAllocRv64SpecB env p i need)
    (hl : ∀ hE, TryAllocRv64SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (TryAllocRv64PreB env)
      (fun regs m r' m' => ((TryAllocRv64Post env regs m r' m' ∧ OkBuf env (regs .x13).toNat regs m') ∧
        m'.getMem (taTagAt (regs .x10)) = 0#64) ∧
        (env.next m').toNat ≤ (env.next m).toNat + taBudgetRv64 regs m) TryAllocOut :=
  HoldsT.within (Pre := TryAllocRv64PreB) h hl fun _ _ _ _ _ h hE => rv64_preB_lower h hE

/-! ## The verifier's instance -/

/-- The verifier's budget: `count * size` bytes (`a1 * a4`) and `alloc`'s rounding. -/
def taBudget (regs : Reg → Word) (_m : MachineState) : Nat := (regs .x11).toNat * (regs .x14).toNat + 7

/-- The verifier's precondition with no abort: the total one, the bytes and the alignment (`a3`) at most `2^63`,
    `Fits`. -/
def TryAllocPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  (TryAllocPre env regs m ∧ SretWin env regs m) ∧
    (regs .x11).toNat * (regs .x14).toNat + (regs .x13).toNat ≤ 2 ^ 63 ∧ Fits env taBudget regs m

/-- **The verifier's `try_allocate_in` with no abort**: `TryAllocSpecZT`'s postcondition, and `Ok`. -/
def TryAllocSpecZB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (TryAllocPreB env)
    (fun regs m r' m' => (TryAllocPost env regs m r' m' ∧ TryAllocSafePost env regs m r' m' ∧
      OkBuf env (regs .x14).toNat regs m') ∧ m'.getMem (taTagAt (regs .x10)) = 0#64) TryAllocOut

set_option rv_sym.heap true in
/-- **The verifier's `try_allocate_in` with no abort and `Ok`**, with 48 bytes of stack beyond `alloc`'s and
    `memset`'s. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat)
    (L : Gen.Alloc.RawVec.RawVecInner.TryAllocateInInVerifier.Link)
    (hp : p[i]? = some (Gen.Alloc.RawVec.RawVecInner.TryAllocateInInVerifier.tmpl L)) (hL : L.WF p)
    {need needA needM : Nat} (hnA : 48 + needA ≤ need) (hnM : 48 + needM ≤ need)
    (hal : AllocSpecB env p L.alloc.idx needA) (hms : MemsetSpecT env p L.memset.idx needM) :
    TryAllocSpecZB env p i need := by
  suffices h : HoldsT env p i need (TryAllocPreB env)
      (fun regs m r' m' => ((TryAllocSafePost env regs m r' m' ∧ OkBuf env (regs .x14).toNat regs m') ∧
        ZeroPost regs m r' m') ∧ m'.getMem (taTagAt (regs .x10)) = 0#64) TryAllocOut from
    Isa.TContract.mono h (fun _ _ _ _ hp => hp)
      (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, ⟨⟨hp1, hp2⟩, hz⟩, ht⟩, hc⟩ =>
        ⟨⟨ha, hf, hs, ⟨tryAllocPost_of hp1 hz, hp1, hp2⟩, ht⟩, hc⟩)
      fun _ _ _ _ _ _ _ hs => hs
  rv_autoT hp with [hL] using [hal, hms]
  all_goals try (rv_symT hp with [hL] using [hal, hms])
  all_goals
    have ho : (regs .x10).toNat + 24 < 2 ^ 64 := hpre_7
    have hW : InWin env (regs .x10) 24 := hpre_10
    have hge := hpre_15.next_ge
  -- the result's tag `Ok` at the returns; the overflow not reached, the precondition leaves room
  all_goals try (rw [TryAllocateInT.res3_tag]; done)
  all_goals try (exfalso; exact hc (no_overflow (by rw [Nat.mul_comm]; exact hpre_12) hpre_8))
  -- `Ok` with no bytes: capacity `0`
  · intro _
    have hb := FinishGrow.bytes_ok hc_1 hpre_8 hpre_9
    rw [res3_cap ho]
    refine ⟨by rw [Nat.mul_comm, ← hb.1]; exact hb.2, .inl ⟨?_, rfl⟩⟩
    rw [Nat.mul_comm, ← hb.1, hc]; rfl
  · intro _; rw [res3_cap ho]; exact .inl rfl
  · intro _ hn
    have hb := FinishGrow.bytes_ok hc_1 hpre_8 hpre_9
    exact absurd (by rw [Nat.mul_comm, ← hb.1, hc]; rfl) hn
  -- `alloc`'s argument and `Fits`
  · exact (FinishGrow.bytes_ok hc_1 hpre_8 hpre_9).2
  · have hb := FinishGrow.bytes_ok hc_1 hpre_8 hpre_9
    have h13 := hpre_13
    unfold Fits taBudget at h13
    simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [hb.1, Nat.mul_comm]
    exact h13
  -- `Ok` with the block `alloc` returned, zeroed by `memset` or not
  all_goals
    have hb := FinishGrow.bytes_ok hc_1 hpre_8 hpre_9
    rw [hb.1, Nat.mul_comm] at hret1_18
  all_goals try have hn2 : (env.next m1).toNat ≤ (env.next m2).toNat := hret2_14.1
  all_goals first
    | (intro _
       rw [res3_cap ho, res3_ptr ho]
       refine ⟨by rw [Nat.mul_comm, ← hb.1]; exact hb.2,
         .inr ⟨?_, rfl, ⟨hret1_16, by rw [res3_next hW]; omega⟩, hret1_17⟩⟩
       intro h0
       rw [Nat.mul_comm, ← hb.1] at h0
       exact hc_2 (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)))
    | (intro _
       rw [res3_cap ho, res3_ptr ho]
       refine .inr ⟨by omega, ?_, hret1_17⟩
       unfold Env.Live
       rw [res3_next hW]
       omega)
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

/-- `TryAllocPreB` at the heap end `hE = NEXT + taBudget`: the result's slot `Owned` (below `NEXT` or above the
    stack pointer), so `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (TryAllocPreB env) ret top regs m)
    (hle : (env.next m).toNat + taBudget regs m = hE.toNat) :
    TryAllocPreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hp, hw, ha⟩, hb, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨hp, Runtime.WinB.InWin.lower hw ?_ hn hge, ha⟩, hb, ?_⟩
  · rcases hp.1.1 with h1 | h1
    · exact .inl h1
    · rw [ht] at h1
      exact .inr (show env.stackLimit.toNat ≤ (regs .x10).toNat by omega)
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **The verifier's `try_allocate_in`'s heap use**: `NEXT` at most `taBudget` higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : TryAllocSpecZB env p i need)
    (hl : ∀ hE, TryAllocSpecZB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (TryAllocPreB env)
      (fun regs m r' m' => ((TryAllocPost env regs m r' m' ∧ TryAllocSafePost env regs m r' m' ∧
        OkBuf env (regs .x14).toNat regs m') ∧ m'.getMem (taTagAt (regs .x10)) = 0#64) ∧
        (env.next m').toNat ≤ (env.next m).toNat + taBudget regs m) TryAllocOut :=
  HoldsT.within (Pre := TryAllocPreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Runtime.TryAllocateInB

/-- info: 'Rv64mc.Proof.Runtime.TryAllocateInB.rv64_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.TryAllocateInB.rv64_total

/-- info: 'Rv64mc.Proof.Runtime.TryAllocateInB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.TryAllocateInB.total
