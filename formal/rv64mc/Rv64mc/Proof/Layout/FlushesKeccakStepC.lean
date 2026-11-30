/-
  Rv64mc.Proof.Layout.FlushesKeccakStepC

  The end of `flushes_keccak`'s (187) inner loop body with no abort, carrying `CapOk`: `FlushesKeccakStepB`'s `pMIB`
  and `pMB` re-run with `memory_if`'s and `memory`'s no-abort contracts with their capacity steps
  (`MemoryIfCapB.PostIC`, `MemoryCapB.PostMC`, sealed as `MIPostC`, `MPostC`). `pair`'s charge at the cell is at most
  `pc C j k` (`pair_leC`, from `CapOk` after the `prod`), and the push keeps `CapOk` (`capOk_step`), so the cell ends
  at most `passC C U j (k + 1)` above the entry's (`NContC`).

  ## Main definitions

  * `MPostC`, `MIPostC`, `NContC`

  ## Main results

  * `m_postC`, `mi_postC`, `pMIC`, `pMC`
-/

import Rv64mc.Proof.Layout.FlushesKeccakStepB
import Rv64mc.Proof.Layout.FlushesKeccakBodyC
import Rv64mc.Proof.Layout.MemoryIfCapB

namespace Rv64mc.Proof.Layout.FlushesKeccakStepC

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
open Rv64mc.Proof.Layout.FlushesKeccakStepB
open Rv64mc.Proof.Layout.FlushesKeccakBudC
open Rv64mc.Proof.Layout.FlushesKeccakBodyC
open Rv64mc.Proof.Layout.CountedCapB (CapSteps)
open Rv64mc.Proof.Layout.FlushesSetB (ProdAB)
open Rv64mc.Gen.Verifier.Layout.FlushesKeccak (Link tmpl)

variable {env : Env}

/-- `memory`'s functional postcondition, `self`'s capacity steps and its heap use at cell `k` of pass `j`, sealed. -/
@[irreducible] def MPostC (env : Env) (j k : Nat) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  MemoryCapB.PostMC env (flC j k) (addrF j k) (limbs j k) regs m r' m' ∧
    (env.next m').toNat ≤ (env.next m).toNat + MemoryB.memBudget (addrF j k) (65 + 13 * j + k) (limbs j k) regs m

/-- `memory_if`'s functional postcondition, `self`'s capacity steps and its heap use at cell `k` of the second
    pass, sealed. -/
@[irreducible] def MIPostC (env : Env) (k : Nat) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  MemoryIfCapB.PostIC env (flC 1 k) (Model.prodRust 1 9 k) (limbs 1 k) regs m r' m' ∧
    (env.next m').toNat ≤ (env.next m).toNat +
      MemoryIfB.miBudget (if k = 1 then 12 else 13) (Model.prodRust 1 9 k) (78 + k) (limbs 1 k) regs m

theorem m_postC {j k : Nat} {R r1 : Reg → Word} {M M1 : MachineState} {a : Word} (h : MPostC env j k R M r1 M1)
    (r10 : R .x10 = a) :
    MPost env j k R M r1 M1 ∧ (env.next M1).toNat ≤ (env.next M).toNat + (memRest j k + PairB.pairBudget R M) ∧
      CapSteps M M1 a := by
  unfold MPostC MemoryCapB.PostMC at h; unfold MPost; rw [← mem_eq, ← r10]; exact ⟨h.1.1, h.2, h.1.2⟩

theorem mi_postC {k : Nat} {R r1 : Reg → Word} {M M1 : MachineState} {a : Word} (h : MIPostC env k R M r1 M1)
    (r10 : R .x10 = a) :
    MIPost env k R M r1 M1 ∧ (env.next M1).toNat ≤ (env.next M).toNat + (miRest k + PairB.pairBudget R M) ∧
      CapSteps M M1 a := by
  unfold MIPostC MemoryIfCapB.PostIC at h; unfold MIPost; rw [← mi_eq, ← r10]; exact ⟨h.1.1, h.2, h.1.2⟩

/-- **What follows the body of cell `k`, with values and its heap use**: the head at cell `k + 1` unless it was
    the last, and the outer test after the last. -/
def NContC (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (D : Word) (j k U C : Nat) : Prop :=
  (k + 1 < 13 → ∀ R M, IRegsF top D j (k + 1) R → R .x22 = 13#64 → IMemF env top ret regs m D j (k + 1) M →
    CapOk top C M → (env.next M).toNat ≤ (env.next m).toNat + passC C U j (k + 1) →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 517, ret, top⟩ :: rest, R, M⟩) ∧
  (∀ R M, R .x2 = top + 18446744073709550368#64 → R .x22 = 13#64 → R .x27 = top + 18446744073709551416#64 →
    IMemF env top ret regs m D j 13 M → CapOk top C M → (env.next M).toNat ≤ (env.next m).toNat + passC C U j 13 →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 429, ret, top⟩ :: rest, R, M⟩)

set_option rv_sym.heap true in
/-- **`prod` and `memory_if`** (labels 239 to 257) with no abort: `FlushesKeccakStepF.pMIF`, charging `70`, then
    `miRest k` and `pair`'s. -/
theorem pMIC {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needP needI : Nat} (hnP : 1248 + needP ≤ need) (hnI : 1248 + needI ≤ need)
    (hprod : ProdAB env p L.prod.idx needP)
    (hmi : ∀ k, HoldsT env p L.memoryIf.idx needI (MIPreB env k) (MIPostC env k) PairT.OutT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {D : Word} {j k C : Nat} (hk13 : k < 13)
    (hj : j ≤ 1) {U : Nat} (hfit : (env.next m).toNat + passC C U 1 13 ≤ env.heapEnd.toNat)
    (hk : NContC env p i Q ret top rest regs m D j k U C) :
    MContC env p i Q ret top rest regs m D j k U C 479 fun R =>
      j = 1 ∧ k ≠ 0 ∧ R .x22 = if k = 1 then 12#64 else 13#64 := by
  intro R M hR hE r21 hI hC hV hN
  obtain ⟨rfl, hk0, r22⟩ := hE
  have hmi' := hmi k
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hI.1.1.1.1.2.1 hI.1.1.1.1.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨⟨r2, r9, r23, r27, r8, r25⟩, r24, r18, r1920, t19, r26⟩ := hR
  have f22 : (R .x22).toNat = if k = 1 then 12 else 13 := by rw [r22]; split <;> rfl
  have hc : cellC' (passC C U 1 k) (llA 1 k) (llB 1 k) (miRest k) (pc C 1 k) ≤ passC C U 1 13 := by
    have h := passC_le (C := C) (D := U) (j := 1) (k := k + 1) (by omega) (by omega)
    rw [passC_succ] at h; unfold cellC at h; rwa [mR_mi hk0] at h
  have e1 : passC C U 1 (k + 1) = cellC' (passC C U 1 k) (llA 1 k) (llB 1 k) (miRest k) (pc C 1 k) := by
    rw [passC_succ]; unfold cellC; rw [mR_mi hk0]
  have hFP : (env.next M).toNat + 70 ≤ env.heapEnd.toNat := fP' hN hc hfit
  replace hc : True → cellC' (passC C U 1 k) (llA 1 k) (llB 1 k) (miRest k) (pc C 1 k) ≤ passC C U 1 13 :=
    fun _ => hc
  replace hfit : True → (env.next m).toNat + passC C U 1 13 ≤ env.heapEnd.toNat := fun _ => hfit
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + (passC C U 1 k + llA 1 k + llB 1 k) :=
    fun _ => hN
  replace e1 : True → passC C U 1 (k + 1) = cellC' (passC C U 1 k) (llA 1 k) (llB 1 k) (miRest k) (pc C 1 k) :=
    fun _ => e1
  replace hC : True → CapOk top C M := fun _ => hC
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
    have a152 := top_sub (top := top) (c := 18446744073709551464#64) (k := 152) rfl (by omega)
    have C1 := capOk_call hW hlim h16 (hI trivial) hret1_14
      (fun x hx => by have := prod_out (a := top + 18446744073709551464#64) rfl hx; omega) hret1_15 hret1_20
      (hC trivial)
  · exact mi_preB_of (mi_preF hW hlim h16 I1 V1 F1 (by rw [← prodk hk13]; exact A1) rfl rfl f22 rfl
      (r21.trans (by omega)) rfl) (fM' N3 (pair_leC hj C1 I1.2.2.1.get rfl) (hc trivial) (hfit trivial))
  all_goals
    obtain ⟨hv0, N4, CS⟩ := mi_postC hret2_16 rfl
    have NB : (env.next m2).toNat ≤ (env.next m).toNat + passC C U 1 (k + 1) := by
      rw [e1 trivial]; exact bM' N3 (pair_leC hj C1 I1.2.2.1.get rfl) N4
    have hv := hv0
    unfold MIPost MemoryIfF.PostF at hv
    obtain ⟨hp1, hp2⟩ := hv
    have I2 := IMemF.flush hW hlim h16 I1 rfl hret2_14 hret2_15 hp1 hret2_17 (by
      rw [flC_succ, cellF_mi _ hk0]; exact mi_res hp2 rfl f22 (r21.trans (by omega)))
    have C2 := capOk_step C1 CS I1.2.2.1.get I2.2.2.1.get (by rw [flC_succ]; exact (cellF_len _ _ _).1)
      (by rw [flC_succ]; exact (cellF_len _ _ _).2)
    obtain ⟨n9, n23, n8, n25⟩ := next_regs (D := D) hk13 htl (by omega) r8 r25
  · rw [last_k hk13 hc] at I2 NB
    exact hk.2 _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x22]) (by rw [Tactic.rf_get_x27]) I2 C2 NB
  · refine hk.1 ?_ _ _ ⟨⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x9]; exact n9,
      by rw [Tactic.rf_get_x23]; exact n23, by rw [Tactic.rf_get_x27], by rw [Tactic.rf_get_x8]; exact n8,
      by rw [Tactic.rf_get_x25]; exact n25⟩, by rw [Tactic.rf_get_x24]; exact r24,
      by rw [Tactic.rf_get_x18]; exact r18, by rw [Tactic.rf_get_x19, Tactic.rf_get_x20]; exact r1920,
      by rw [Tactic.rf_get_x19]; exact t19, by rw [Tactic.rf_get_x26]; exact r26⟩
      (by rw [Tactic.rf_get_x22]) I2 C2 NB
    clear C2 CS C1 a152
    rw [n9] at hc
    by_contra h
    exact hc (by congr 1; omega)

set_option rv_sym.heap true in
/-- **`prod` and `memory`** (labels 312 to 320, then 253 to 257) with no abort: `FlushesKeccakStepF.pMF`,
    charging `70`, then `memRest j k` and `pair`'s. -/
theorem pMC {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needP needM : Nat} (hnP : 1248 + needP ≤ need) (hnM : 1248 + needM ≤ need)
    (hprod : ProdAB env p L.prod.idx needP)
    (hm : ∀ j k, HoldsT env p L.memory.idx needM (MPreB env j k) (MPostC env j k) PairT.OutT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {D : Word} {j k C : Nat} (hk13 : k < 13)
    (hj : j ≤ 1) {U : Nat} (hfit : (env.next m).toNat + passC C U 1 13 ≤ env.heapEnd.toNat)
    (hk : NContC env p i Q ret top rest regs m D j k U C) :
    MContC env p i Q ret top rest regs m D j k U C 625 fun R =>
      R .x22 = 13#64 ∧ R .x10 = top + 18446744073709551464#64 ∧ R .x11 = 1#64 ∧
        Model.prodRust 1 (R .x12).toNat (R .x13).toNat = addrF j k ∧ (j = 0 ∨ (j = 1 ∧ k = 0)) := by
  intro R M hR hE r21 hI hC hV hN
  obtain ⟨r22, r10, r11, hA, hj'⟩ := hE
  have hm' := hm j k
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hI.1.1.1.1.2.1 hI.1.1.1.1.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨⟨r2, r9, r23, r27, r8, r25⟩, r24, r18, r1920, t19, r26⟩ := hR
  have hc : cellC' (passC C U j k) (llA j k) (llB j k) (memRest j k) (pc C j k) ≤ passC C U 1 13 := by
    have h := passC_le (C := C) (D := U) (j := j) (k := k + 1) hj (by omega)
    rw [passC_succ] at h; unfold cellC at h; rwa [mR_mem hj'] at h
  have e1 : passC C U j (k + 1) = cellC' (passC C U j k) (llA j k) (llB j k) (memRest j k) (pc C j k) := by
    rw [passC_succ]; unfold cellC; rw [mR_mem hj']
  have hFP : (env.next M).toNat + 70 ≤ env.heapEnd.toNat := fP' hN hc hfit
  replace hc : True → cellC' (passC C U j k) (llA j k) (llB j k) (memRest j k) (pc C j k) ≤ passC C U 1 13 :=
    fun _ => hc
  replace hfit : True → (env.next m).toNat + passC C U 1 13 ≤ env.heapEnd.toNat := fun _ => hfit
  replace hN : True → (env.next M).toNat ≤ (env.next m).toNat + (passC C U j k + llA j k + llB j k) :=
    fun _ => hN
  replace e1 : True → passC C U j (k + 1) = cellC' (passC C U j k) (llA j k) (llB j k) (memRest j k) (pc C j k) :=
    fun _ => e1
  replace hC : True → CapOk top C M := fun _ => hC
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
    have a152 := top_sub (top := top) (c := 18446744073709551464#64) (k := 152) rfl (by omega)
    have C1 := capOk_call hW hlim h16 (hI trivial) hret1_14
      (fun x hx => by have := prod_out (a := top + 18446744073709551464#64) rfl hx; omega) hret1_15 hret1_20
      (hC trivial)
  · exact m_preB_of (m_preF hW hlim h16 I1 V1 F1 A1 rfl rfl rfl r21 rfl)
      (fM' N3 (pair_leC hj C1 I1.2.2.1.get rfl) (hc trivial) (hfit trivial))
  all_goals
    obtain ⟨hv0, N4, CS⟩ := m_postC hret2_16 rfl
    have NB : (env.next m2).toNat ≤ (env.next m).toNat + passC C U j (k + 1) := by
      rw [e1 trivial]; exact bM' N3 (pair_leC hj C1 I1.2.2.1.get rfl) N4
    have hv := hv0
    unfold MPost MemoryF.PostF at hv
    obtain ⟨hp1, hp2⟩ := hv
    have I2 := IMemF.flush hW hlim h16 I1 rfl hret2_14 hret2_15 hp1 hret2_17 (by
      rw [flC_succ, cellF_mem _ hj']; exact m_res hp2 rfl r21)
    have C2 := capOk_step C1 CS I1.2.2.1.get I2.2.2.1.get (by rw [flC_succ]; exact (cellF_len _ _ _).1)
      (by rw [flC_succ]; exact (cellF_len _ _ _).2)
    obtain ⟨n9, n23, n8, n25⟩ := next_regs (D := D) hk13 htl (by omega) r8 r25
  · rw [last_k hk13 hc] at I2 NB
    exact hk.2 _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x22]) (by rw [Tactic.rf_get_x27]) I2 C2 NB
  · refine hk.1 ?_ _ _ ⟨⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x9]; exact n9,
      by rw [Tactic.rf_get_x23]; exact n23, by rw [Tactic.rf_get_x27], by rw [Tactic.rf_get_x8]; exact n8,
      by rw [Tactic.rf_get_x25]; exact n25⟩, by rw [Tactic.rf_get_x24]; exact r24,
      by rw [Tactic.rf_get_x18]; exact r18, by rw [Tactic.rf_get_x19, Tactic.rf_get_x20]; exact r1920,
      by rw [Tactic.rf_get_x19]; exact t19, by rw [Tactic.rf_get_x26]; exact r26⟩
      (by rw [Tactic.rf_get_x22]) I2 C2 NB
    clear C2 CS C1 a152
    rw [n9] at hc
    by_contra h
    exact hc (by congr 1; omega)

end Rv64mc.Proof.Layout.FlushesKeccakStepC
