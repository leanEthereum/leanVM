/-
  Rv64mc.Proof.Layout.FlushesKeccakStepB

  The end of `flushes_keccak`'s (187) inner loop body with no abort: `FlushesKeccakStepF`'s `pMIF` and `pMF` re-run
  with `prod`'s, `memory_if`'s and `memory`'s no-abort contracts at the cell's values (`MIPreB`, `MIPostB`, `MPreB`,
  `MPostB`). The step's budget is `miRest k` or `memRest j k` and `pair`'s at `self`, at most `pb` of the heap used
  before it (`imem_pair`), so the cell ends at most `passT U j (k + 1)` above the entry's (`NContB`).

  ## Main definitions

  * `MPreB`, `MPostB`, `MIPreB`, `MIPostB`, `NContB`

  ## Main results

  * `imem_pair`, `m_preB_of`, `m_postB`, `mi_preB_of`, `mi_postB`, `pMIB`, `pMB`
-/

import Rv64mc.Proof.Layout.FlushesKeccakBodyB
import Rv64mc.Proof.Layout.FlushesKeccakStepF

namespace Rv64mc.Proof.Layout.FlushesKeccakStepB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Layout.FlushesKeccakBaseT
open Rv64mc.Proof.Layout.FlushesKeccakBcT
open Rv64mc.Proof.Layout.FlushesKeccakBodyT
open Rv64mc.Proof.Layout.FlushesKeccakStepT
open Rv64mc.Proof.Layout.FlushesKeccakVals
open Rv64mc.Proof.Layout.FlushesKeccakBodyF
open Rv64mc.Proof.Layout.FlushesKeccakStepF
open Rv64mc.Proof.Layout.FlushesKeccakBudB
open Rv64mc.Proof.Layout.FlushesKeccakBodyB
open Rv64mc.Proof.Layout.FlushesSetB (ProdAB)
open Rv64mc.Gen.Verifier.Layout.FlushesKeccak (Link tmpl)

variable {env : Env}

/-- `memory`'s no-abort precondition at cell `k` of pass `j`, sealed so that the executor leaves it as one goal. -/
@[irreducible] def MPreB (env : Env) (j k : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  MemoryB.PreB env (flC j k) (addrF j k) (65 + 13 * j + k) (limbs j k) regs m

/-- `memory`'s functional postcondition and heap use at cell `k` of pass `j`, sealed for the executor. -/
@[irreducible] def MPostB (env : Env) (j k : Nat) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  MemoryF.PostF env (flC j k) (addrF j k) (limbs j k) regs m r' m' ∧
    (env.next m').toNat ≤ (env.next m).toNat + MemoryB.memBudget (addrF j k) (65 + 13 * j + k) (limbs j k) regs m

/-- `memory_if`'s no-abort precondition at cell `k` of the second pass, sealed for the executor. -/
@[irreducible] def MIPreB (env : Env) (k : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  MemoryIfB.PreB env (flC 1 k) (if k = 1 then 12 else 13) (Model.prodRust 1 9 k) (78 + k) (limbs 1 k) regs m

/-- `memory_if`'s functional postcondition and heap use at cell `k` of the second pass, sealed for the executor. -/
@[irreducible] def MIPostB (env : Env) (k : Nat) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  MemoryIfF.PostF env (flC 1 k) (Model.prodRust 1 9 k) (limbs 1 k) regs m r' m' ∧
    (env.next m').toNat ≤ (env.next m).toNat +
      MemoryIfB.miBudget (if k = 1 then 12 else 13) (Model.prodRust 1 9 k) (78 + k) (limbs 1 k) regs m

/-- **`pair`'s budget at `self`** in the inner loop. -/
theorem imem_pair {m M : MachineState} {top ret D : Word} {regs R : Reg → Word} {j k : Nat}
    (hI : IMemF env top ret regs m D j k M) (r10 : R .x10 = top + 18446744073709550416#64) :
    PairB.pairBudget R M + 6 * (env.next m).toNat ≤ 6 * (env.next M).toNat + 446 := by
  obtain ⟨N, hK⟩ := hI.1.1.1.2
  exact pair_leK hK hI.1.1.1.1.1.1 r10

theorem m_preB_of {j k : Nat} {R : Reg → Word} {M : MachineState} (h : MPre env j k R M)
    (hf : (env.next M).toNat + (memRest j k + PairB.pairBudget R M) ≤ env.heapEnd.toNat) : MPreB env j k R M := by
  unfold MPre at h; unfold MPreB MemoryB.PreB Fits; rw [mem_eq]; exact ⟨h, hf⟩

theorem m_postB {j k : Nat} {R r1 : Reg → Word} {M M1 : MachineState} (h : MPostB env j k R M r1 M1) :
    MPost env j k R M r1 M1 ∧ (env.next M1).toNat ≤ (env.next M).toNat + (memRest j k + PairB.pairBudget R M) := by
  unfold MPostB at h; unfold MPost; rw [← mem_eq]; exact h

theorem mi_preB_of {k : Nat} {R : Reg → Word} {M : MachineState} (h : MIPre env k R M)
    (hf : (env.next M).toNat + (miRest k + PairB.pairBudget R M) ≤ env.heapEnd.toNat) : MIPreB env k R M := by
  unfold MIPre at h; unfold MIPreB MemoryIfB.PreB Fits; rw [mi_eq]; exact ⟨h, hf⟩

theorem mi_postB {k : Nat} {R r1 : Reg → Word} {M M1 : MachineState} (h : MIPostB env k R M r1 M1) :
    MIPost env k R M r1 M1 ∧ (env.next M1).toNat ≤ (env.next M).toNat + (miRest k + PairB.pairBudget R M) := by
  unfold MIPostB at h; unfold MIPost; rw [← mi_eq]; exact h

/-- **What follows the body of cell `k`, with values and its heap use**: the head at cell `k + 1` unless it was
    the last, and the outer test after the last. -/
def NContB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (D : Word) (j k U : Nat) : Prop :=
  (k + 1 < 13 → ∀ R M, IRegsF top D j (k + 1) R → R .x22 = 13#64 → IMemF env top ret regs m D j (k + 1) M →
    (env.next M).toNat ≤ (env.next m).toNat + passT U j (k + 1) →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 517, ret, top⟩ :: rest, R, M⟩) ∧
  (∀ R M, R .x2 = top + 18446744073709550368#64 → R .x22 = 13#64 → R .x27 = top + 18446744073709551416#64 →
    IMemF env top ret regs m D j 13 M → (env.next M).toNat ≤ (env.next m).toNat + passT U j 13 →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 429, ret, top⟩ :: rest, R, M⟩)

set_option rv_sym.heap true in
/-- **`prod` and `memory_if`** (labels 239 to 257) with no abort: `FlushesKeccakStepF.pMIF`, charging `70`, then
    `miRest k` and `pair`'s. -/
theorem pMIB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needP needI : Nat} (hnP : 1248 + needP ≤ need) (hnI : 1248 + needI ≤ need)
    (hprod : ProdAB env p L.prod.idx needP)
    (hmi : ∀ k, HoldsT env p L.memoryIf.idx needI (MIPreB env k) (MIPostB env k) PairT.OutT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {D : Word} {j k : Nat} (hk13 : k < 13)
    (hj : j ≤ 1) {U : Nat} (hfit : (env.next m).toNat + passT U 1 13 ≤ env.heapEnd.toNat)
    (hk : NContB env p i Q ret top rest regs m D j k U) :
    MContB env p i Q ret top rest regs m D j k U 479 fun R =>
      j = 1 ∧ k ≠ 0 ∧ R .x22 = if k = 1 then 12#64 else 13#64 := by
  intro R M hR hE r21 hI hV hN
  obtain ⟨rfl, hk0, r22⟩ := hE
  have hmi' := hmi k
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hI.1.1.1.1.2.1 hI.1.1.1.1.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨⟨r2, r9, r23, r27, r8, r25⟩, r24, r18, r1920, t19, r26⟩ := hR
  have f22 : (R .x22).toNat = if k = 1 then 12 else 13 := by rw [r22]; split <;> rfl
  have hc : cellT' (passT U 1 k) (llA 1 k) (llB 1 k) (miRest k) ≤ passT U 1 13 := by
    have h := passT_le (D := U) (j := 1) (k := k + 1) (by omega) (by omega)
    rw [passT_succ] at h; unfold cellT at h; rwa [mR_mi hk0] at h
  have e1 : passT U 1 (k + 1) = cellT' (passT U 1 k) (llA 1 k) (llB 1 k) (miRest k) := by
    rw [passT_succ]; unfold cellT; rw [mR_mi hk0]
  have hFP : (env.next M).toNat + 70 ≤ env.heapEnd.toNat := fP hN hc hfit
  replace hc : True → cellT' (passT U 1 k) (llA 1 k) (llB 1 k) (miRest k) ≤ passT U 1 13 := fun _ => hc
  replace hfit : True → (env.next m).toNat + passT U 1 13 ≤ env.heapEnd.toNat := fun _ => hfit
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + (passT U 1 k + llA 1 k + llB 1 k) := fun _ => hN
  replace e1 : True → passT U 1 (k + 1) = cellT' (passT U 1 k) (llA 1 k) (llB 1 k) (miRest k) := fun _ => e1
  replace hI : True → IMemF env top ret regs m D 1 k M := fun _ => hI
  replace hV : True → VMemF env top 1 k M := fun _ => hV
  have hR' := And.intro r2 (And.intro r9 (And.intro r23 r27))
  rv_introT hR'
  rv_symT hp stop [517, 429] through * with [hL, hnP, hnI] using [hprod, hmi']
  all_goals try exact (hI trivial).1.1.1.1.2.2.1
  all_goals
    obtain ⟨I1, V1, F1, A1⟩ := prod_okF hW hlim h16 (hI trivial) (hV trivial) hret1_14 hret1_16
      ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20
    have N3 := bP (hN trivial) hret1_19
  · exact mi_preB_of (mi_preF hW hlim h16 I1 V1 F1 (by rw [← prodk hk13]; exact A1) rfl rfl f22 rfl
      (r21.trans (by omega)) rfl) (fM N3 (imem_pair I1 rfl) (hc trivial) (hfit trivial))
  all_goals
    obtain ⟨hv0, N4⟩ := mi_postB hret2_16
    have NB : (env.next m2).toNat ≤ (env.next m).toNat + passT U 1 (k + 1) := by
      rw [e1 trivial]; exact bM N3 (imem_pair I1 rfl) N4
    have hv := hv0
    unfold MIPost MemoryIfF.PostF at hv
    obtain ⟨hp1, hp2⟩ := hv
    have I2 := IMemF.flush hW hlim h16 I1 rfl hret2_14 hret2_15 hp1 hret2_17 (by
      rw [flC_succ, cellF_mi _ hk0]; exact mi_res hp2 rfl f22 (r21.trans (by omega)))
    obtain ⟨n9, n23, n8, n25⟩ := next_regs (D := D) hk13 htl (by omega) r8 r25
  · rw [last_k hk13 hc] at I2 NB
    exact hk.2 _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x22]) (by rw [Tactic.rf_get_x27]) I2 NB
  · refine hk.1 ?_ _ _ ⟨⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x9]; exact n9,
      by rw [Tactic.rf_get_x23]; exact n23, by rw [Tactic.rf_get_x27], by rw [Tactic.rf_get_x8]; exact n8,
      by rw [Tactic.rf_get_x25]; exact n25⟩, by rw [Tactic.rf_get_x24]; exact r24,
      by rw [Tactic.rf_get_x18]; exact r18, by rw [Tactic.rf_get_x19, Tactic.rf_get_x20]; exact r1920,
      by rw [Tactic.rf_get_x19]; exact t19, by rw [Tactic.rf_get_x26]; exact r26⟩
      (by rw [Tactic.rf_get_x22]) I2 NB
    rw [n9] at hc
    by_contra h
    exact hc (by congr 1; omega)

set_option rv_sym.heap true in
/-- **`prod` and `memory`** (labels 312 to 320, then 253 to 257) with no abort: `FlushesKeccakStepF.pMF`,
    charging `70`, then `memRest j k` and `pair`'s. -/
theorem pMB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needP needM : Nat} (hnP : 1248 + needP ≤ need) (hnM : 1248 + needM ≤ need)
    (hprod : ProdAB env p L.prod.idx needP)
    (hm : ∀ j k, HoldsT env p L.memory.idx needM (MPreB env j k) (MPostB env j k) PairT.OutT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {D : Word} {j k : Nat} (hk13 : k < 13)
    (hj : j ≤ 1) {U : Nat} (hfit : (env.next m).toNat + passT U 1 13 ≤ env.heapEnd.toNat)
    (hk : NContB env p i Q ret top rest regs m D j k U) :
    MContB env p i Q ret top rest regs m D j k U 625 fun R =>
      R .x22 = 13#64 ∧ R .x10 = top + 18446744073709551464#64 ∧ R .x11 = 1#64 ∧
        Model.prodRust 1 (R .x12).toNat (R .x13).toNat = addrF j k ∧ (j = 0 ∨ (j = 1 ∧ k = 0)) := by
  intro R M hR hE r21 hI hV hN
  obtain ⟨r22, r10, r11, hA, hj'⟩ := hE
  have hm' := hm j k
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hI.1.1.1.1.2.1 hI.1.1.1.1.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨⟨r2, r9, r23, r27, r8, r25⟩, r24, r18, r1920, t19, r26⟩ := hR
  have hc : cellT' (passT U j k) (llA j k) (llB j k) (memRest j k) ≤ passT U 1 13 := by
    have h := passT_le (D := U) (j := j) (k := k + 1) hj (by omega)
    rw [passT_succ] at h; unfold cellT at h; rwa [mR_mem hj'] at h
  have e1 : passT U j (k + 1) = cellT' (passT U j k) (llA j k) (llB j k) (memRest j k) := by
    rw [passT_succ]; unfold cellT; rw [mR_mem hj']
  have hFP : (env.next M).toNat + 70 ≤ env.heapEnd.toNat := fP hN hc hfit
  replace hc : True → cellT' (passT U j k) (llA j k) (llB j k) (memRest j k) ≤ passT U 1 13 := fun _ => hc
  replace hfit : True → (env.next m).toNat + passT U 1 13 ≤ env.heapEnd.toNat := fun _ => hfit
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + (passT U j k + llA j k + llB j k) := fun _ => hN
  replace e1 : True → passT U j (k + 1) = cellT' (passT U j k) (llA j k) (llB j k) (memRest j k) := fun _ => e1
  replace hI : True → IMemF env top ret regs m D j k M := fun _ => hI
  replace hV : True → VMemF env top j k M := fun _ => hV
  have hR' := And.intro r2 (And.intro r9 (And.intro r23 (And.intro r27 (And.intro r22 (And.intro r10 r11)))))
  rv_introT hR'
  rv_symT hp stop [517, 429] through * with [hL, hnP, hnM] using [hprod, hm']
  all_goals try exact (hI trivial).1.1.1.1.2.2.1
  all_goals
    obtain ⟨I1, V1, F1, A1⟩ := prod_okF (f := addrF j k) hW hlim h16 (hI trivial) (hV trivial) hret1_14
      (by rw [← hA]; exact hret1_16) ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20
    have N3 := bP (hN trivial) hret1_19
  · exact m_preB_of (m_preF hW hlim h16 I1 V1 F1 A1 rfl rfl rfl r21 rfl)
      (fM N3 (imem_pair I1 rfl) (hc trivial) (hfit trivial))
  all_goals
    obtain ⟨hv0, N4⟩ := m_postB hret2_16
    have NB : (env.next m2).toNat ≤ (env.next m).toNat + passT U j (k + 1) := by
      rw [e1 trivial]; exact bM N3 (imem_pair I1 rfl) N4
    have hv := hv0
    unfold MPost MemoryF.PostF at hv
    obtain ⟨hp1, hp2⟩ := hv
    have I2 := IMemF.flush hW hlim h16 I1 rfl hret2_14 hret2_15 hp1 hret2_17 (by
      rw [flC_succ, cellF_mem _ hj']; exact m_res hp2 rfl r21)
    obtain ⟨n9, n23, n8, n25⟩ := next_regs (D := D) hk13 htl (by omega) r8 r25
  · rw [last_k hk13 hc] at I2 NB
    exact hk.2 _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x22]) (by rw [Tactic.rf_get_x27]) I2 NB
  · refine hk.1 ?_ _ _ ⟨⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x9]; exact n9,
      by rw [Tactic.rf_get_x23]; exact n23, by rw [Tactic.rf_get_x27], by rw [Tactic.rf_get_x8]; exact n8,
      by rw [Tactic.rf_get_x25]; exact n25⟩, by rw [Tactic.rf_get_x24]; exact r24,
      by rw [Tactic.rf_get_x18]; exact r18, by rw [Tactic.rf_get_x19, Tactic.rf_get_x20]; exact r1920,
      by rw [Tactic.rf_get_x19]; exact t19, by rw [Tactic.rf_get_x26]; exact r26⟩
      (by rw [Tactic.rf_get_x22]) I2 NB
    rw [n9] at hc
    by_contra h
    exact hc (by congr 1; omega)

end Rv64mc.Proof.Layout.FlushesKeccakStepB
