/-
  Rv64mc.Proof.Layout.PairB

  `Flushes::pair` (200) never aborts where the heap at entry holds `pairBudget`: one `grow_one` of each vector at its
  capacity at entry (`GrowOneB.growOneBudget` of 24-byte elements, twice). Its total contract (`PairT.SpecT`) with no
  stopping set, under `PreB`. The proof is `PairT.total`'s, with both `grow_one`s through their no-abort contract with
  its heap use (`GrowVW`). The parts after the first `grow_one` (`midB`, `storesB`, `callB`) are `PairT`'s `mid`,
  `stores` and `call` with the bound for the second `grow_one`, `NEXT + growOneBudget ≤ heapEnd` at the current memory,
  carried as a hypothesis: `mid` and `stores` keep `NEXT`, the first `grow_one` raises it by at most its budget. The
  part from instruction 86 is `PairT.fin` unchanged.

  ## Main definitions

  * `pairBudget`, `GrowVW`, `PreB`, `SpecB`

  ## Main results

  * `callB`, `storesB`, `midB`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.PairT
import Rv64mc.Proof.Runtime.GrowOneB
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Layout.PairB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.GrowOneB (GrowOnePreB GrowOnePostB growOneBudget)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.PairT
open Rv64mc.Gen.Verifier.Layout.Flushes.Pair (Link tmpl)

/-- The heap of one `grow_one` of a vector of 24-byte elements of capacity `c`. -/
def g24 (c : Word) : Nat := (3 * c.toNat + 9) * 24 + 7

/-- **`pair`'s heap**: one `grow_one` of each vector at its capacity at entry. -/
def pairBudget (regs : Reg → Word) (m : MachineState) : Nat :=
  g24 (m.getMem (regs .x10)) + g24 (m.getMem (regs .x10 + 24#64))

/-- `RawVec<Vec<Form>>::grow_one` with no abort and its heap use. -/
def GrowVW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (GrowOnePreB env Layouts.Vec.byteAlign Layouts.Vec.byteSize)
    (fun regs m r' m' => GrowOnePostB env Layouts.Vec.byteSize regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + growOneBudget Layouts.Vec.byteSize regs m) GrowOut

/-- `pair`'s precondition with no abort: `PreT`, and the heap at entry holds `pairBudget`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env pairBudget regs m

/-- **`Flushes::pair` with no abort.** -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) OutT

set_option rv_sym.heap true in
/-- **From instruction 60 to 86**, `grow_one(self.pull)` with no abort when the heap holds its budget. -/
theorem callB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hn : 48 ≤ need) (hnG : 48 + needG ≤ need)
    (hg : GrowVW env p L.growOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {Post : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    (hk : ∀ r' m', HoldsT.post env Post OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (ha : top.toNat ≤ (regs .x10).toNat) (ha2 : (regs .x10).toNat + 48 ≤ 0xc0000000) (ha8 : (regs .x10).toNat % 8 = 0)
    (hq : top.toNat ≤ (regs .x12).toNat) (hq2 : (regs .x12).toNat + 24 ≤ 0xc0000000) (hq8 : (regs .x12).toNat % 8 = 0)
    (hap2 : Apart (regs .x10) 48 (regs .x12) 24) (hV2 : VecT env m (regs .x10 + 24#64) 24)
    (hPost : ∀ r' m', r' .x2 = top → PostM env regs m top m' → Post regs m r' m') :
    ∀ R M, SInv60 env m top ret regs R M → Cont60 m regs M →
      (env.next M).toNat + g24 (m.getMem (regs .x10 + 24#64)) ≤ env.heapEnd.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 60, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hC hfit
  obtain ⟨c1, c2, c3, c4⟩ := hC
  unfold Apart at hap2
  unfold g24 at hfit
  have hlay := env.layout
  rv_introT hI
  obtain ⟨-, -, hb2'⟩ := pull_live hV2
  have hltm := (env.next m).isLt
  have eq8 : (regs .x12 + 8#64).toNat = (regs .x12).toNat + 8 := toNat_add_ofNat (by omega)
  have eq16 : (regs .x12 + 16#64).toNat = (regs .x12).toNat + 16 := toNat_add_ofNat (by omega)
  have p0 := c3 (regs .x12) ⟨by omega, by omega⟩
  have p8 := c3 (regs .x12 + 8#64) ⟨by omega, by omega⟩
  have p16 := c3 (regs .x12 + 16#64) ⟨by omega, by omega⟩
  have hlen : (m.getMem (regs .x10 + 40#64)).toNat ≤ (m.getMem (regs .x10 + 24#64)).toNat := by
    have := hV2.2.2; rwa [vecLen_eq, vecCap_eq, add24_16] at this
  have hc24 : M.getMem (rvCapAt (regs .x10 + 24#64)) = m.getMem (rvCapAt (regs .x10 + 24#64)) := by
    rw [Runtime.GrowOne.rvCapAt_eq]; exact hI_20
  have hp32 : M.getMem (rvPtrAt (regs .x10 + 24#64)) = m.getMem (rvPtrAt (regs .x10 + 24#64)) := by
    rw [Runtime.GrowOne.rvPtrAt_eq, add24_8]; exact hI_21
  have hRV : RawVecT env M (regs .x10 + 24#64) 24 := hV2.2.1.keep hc24 hp32 hI_28.1
  have hnM := hI_28.2.1
  have hlt := (env.next M).isLt
  have hW' := hW.heapEnd_le
  have tk : ∀ k : Nat, k ≤ 48 → (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k :=
    fun k hk => toNat_add_ofNat (by omega)
  have hB := hRV.2.2.1
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, add24_8, hI_20, hI_21] at hB
  rv_symT hp stop [86] with [hL] using [hg]
  · -- room: `pull`'s element at index `len`
    have hne : (m.getMem (regs .x10 + 40#64)).toNat ≠ (m.getMem (regs .x10 + 24#64)).toNat :=
      fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨hb1, hb2, hb3⟩ := hB.resolve_left (by omega)
    unfold Env.Live at hb2
    refine fin hp hL hn hk hstk hnx hW h16 ha ha2 ha8 hPost _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hI_14, hI_15, hI_16, hI_17, hI_18, hI_19, ?_, ?_,
        ?_, ?_, ?_, Or.inl ⟨hI_21, hI_20⟩, ⟨hI_23, hI_24, hI_25, hI_26, hI_27⟩, hI_28, hI_29, hI_30, hI_31⟩
      ⟨c1, by rw [hI_21]; exact ElemsEq.of_keeps c2 (by omega),
        ⟨by simp only [Tactic.rf]; exact p0, by simp only [Tactic.rf]; exact p8,
          by simp only [Tactic.rf]; exact p16⟩, c4⟩
    · simp only [Tactic.rf]; rw [hI_21, addr24 (by omega)]
    all_goals first | (rw [hI_20]; omega) | (rw [hI_21]; omega) | (rw [hI_20, hI_21]; omega)
  · -- `grow_one(self.pull)`'s heap
    show (env.next M).toNat + ((3 * (M.getMem (rvCapAt (regs .x10 + 24#64))).toNat + 9) * 24 + 7) ≤ _
    rw [Runtime.GrowOne.rvCapAt_eq, hI_20]; omega
  · -- full: `grow_one(self.pull)`, then the element at index `len` of the grown buffer
    have e24 := tk 24 (by omega)
    have e32 : (regs .x10 + 24#64 + 8#64).toNat = (regs .x10).toNat + 32 := by rw [add24_8]; exact tk 32 (by omega)
    have hR1 : ∀ b : Word, top.toNat - 48 ≤ b.toNat → b.toNat ≠ (regs .x10 + 24#64).toNat →
        b.toNat ≠ (regs .x10 + 24#64 + 8#64).toNat → m1.getMem b = M.getMem b := fun b h1 h2 h3 =>
      keep1_1 b (BitVec.le_def.2 (by rw [top48 (by omega)]; exact h1)) (not_growOut rfl h2 h3)
    simp only [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, add24_8] at hret1_16 hret1_17 hret1_18
    simp only [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, add24_8] at hret1_21 hret1_22
    rw [hI_20] at hret1_16
    rw [hI_20, hI_21, show Layouts.Vec.byteSize = 24 from rfl] at hret1_18
    have hcap : (m.getMem (regs .x10 + 24#64)).toNat + 1 ≤ (m1.getMem (regs .x10 + 24#64)).toNat := hret1_16
    have hfr := hret1_17
    unfold Env.Fresh at hfr
    rw [show Layouts.Vec.byteSize = 24 from rfl] at hfr
    have hc' := congrArg BitVec.toNat hc
    obtain ⟨hb1, -, hb3⟩ := hret1_21.resolve_left (by omega)
    have hnm1 := hret1_14.1
    have k0 := hR1 (regs .x10) (by omega) (by omega) (by omega)
    have k8 := hR1 (regs .x10 + 8#64) (by rw [tk 8 (by omega)]; omega) (by rw [tk 8 (by omega)]; omega)
      (by rw [tk 8 (by omega)]; omega)
    have k16 := hR1 (regs .x10 + 16#64) (by rw [tk 16 (by omega)]; omega) (by rw [tk 16 (by omega)]; omega)
      (by rw [tk 16 (by omega)]; omega)
    have k40 := hR1 (regs .x10 + 40#64) (by rw [tk 40 (by omega)]; omega) (by rw [tk 40 (by omega)]; omega)
      (by rw [tk 40 (by omega)]; omega)
    have e : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 48 → (top + c).toNat = top.toNat - k :=
      fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
    have ks : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → 0 < k → k ≤ 40 → m1.getMem (top + c) = M.getMem (top + c) :=
      fun c k hc h0 hk => hR1 _ (by rw [e c k hc (by omega)]; omega) (by rw [e c k hc (by omega)]; omega)
        (by rw [e c k hc (by omega)]; omega)
    have hW' := hW.heapEnd_le
    have hH : ∀ b : Word, b.toNat < (env.next M).toNat → m1.getMem b = M.getMem b := fun b hb =>
      hret1_14.getMem_below_next hnM hb (not_growOut (a := regs .x10 + 24#64) rfl (by omega) (by omega))
    have q0 := hR1 (regs .x12) (by omega) (by omega) (by omega)
    have q8 := hR1 (regs .x12 + 8#64) (by omega) (by omega) (by omega)
    have q16 := hR1 (regs .x12 + 16#64) (by omega) (by omega) (by omega)
    have hlt1 := (env.next m1).isLt
    refine fin hp hL hn hk hstk hnx hW h16 ha ha2 ha8 hPost _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hret1_22, hb1, ?_, hb3,
        Or.inr (by have := hI_28.1; omega), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, hret1_15, hret1_25.trans hI_30,
        by rw [k8, k0]; exact hI_31⟩
      ⟨c1.keep (fun b hb => hH b (by simp only [InRange, vecPtr_eq, vecLen_eq] at hb; omega))
          (by rw [vecPtr_eq, vecPtr_eq, k8])
          (by simp only [vecPtr_eq, vecLen_eq]; omega),
        ElemsEq.grown (ElemsEq.of_keeps c2 (by omega)) hret1_18 (by omega) (by omega) (by omega)
          (fun h => by rcases hb2' with h0 | ⟨-, h8⟩ <;> omega) hb3,
        ⟨by simp only [Tactic.rf]; rw [q0, p0], by simp only [Tactic.rf]; rw [q8, p8],
          by simp only [Tactic.rf]; rw [q16, p16]⟩,
        by simp only [BufsApart, k0, k8]; omega⟩
    · simp only [Tactic.rf]; rw [addr24 (by omega)]
    · rw [k16]; exact hI_14
    · rw [k16, k0]; exact hI_15
    · rw [k0]; exact hI_16
    · rw [k8]; exact hI_17
    · rw [k8, k0]; omega
    · rw [k8]; exact hI_19
    · omega
    · exact hfr.2
    · rw [ks _ 8 rfl (by omega) (by omega)]; exact hI_23
    · rw [ks _ 16 rfl (by omega) (by omega)]; exact hI_24
    · rw [ks _ 24 rfl (by omega) (by omega)]; exact hI_25
    · rw [ks _ 32 rfl (by omega) (by omega)]; exact hI_26
    · rw [ks _ 40 rfl (by omega) (by omega)]; exact hI_27
    · exact hI_28.trans hret1_14 (by rw [top48 (by omega)]; omega) fun b hb =>
        Or.inr (Or.inr (Or.inr (Or.inl (growOut_in (k := 24) (by exact tk 24 (by omega)) (by omega) (by omega) hb))))

set_option rv_sym.heap true in
/-- **From instruction 52 to 60**, `PairT.stores` with the second `grow_one`'s bound carried to `callB`. -/
theorem storesB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hn : 48 ≤ need) (hnG : 48 + needG ≤ need)
    (hg : GrowVW env p L.growOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {Post : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    (hk : ∀ r' m', HoldsT.post env Post OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (ha : top.toNat ≤ (regs .x10).toNat) (ha2 : (regs .x10).toNat + 48 ≤ 0xc0000000) (ha8 : (regs .x10).toNat % 8 = 0)
    (hq : top.toNat ≤ (regs .x12).toNat) (hq2 : (regs .x12).toNat + 24 ≤ 0xc0000000) (hq8 : (regs .x12).toNat % 8 = 0)
    (hap2 : Apart (regs .x10) 48 (regs .x12) 24) (hV2 : VecT env m (regs .x10 + 24#64) 24)
    (hPost : ∀ r' m', r' .x2 = top → PostM env regs m top m' → Post regs m r' m') :
    ∀ R M, SInv1 env m top ret regs R M → Cont1 m regs M → PairT.Loaded R .x13 .x14 .x15 m (regs .x11) →
      (env.next M).toNat + g24 (m.getMem (regs .x10 + 24#64)) ≤ env.heapEnd.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 52, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hC hld hfit
  obtain ⟨c1, c2, -, c4, c5⟩ := hC
  obtain ⟨l0, l8, l16⟩ := hld
  have hap := hap2
  unfold Apart at hap
  have hlay := env.layout
  rv_introT hI
  obtain ⟨hl2, -, hb2'⟩ := pull_live hV2
  have hnm := hI_30.1
  have ba := c5
  unfold BufsApart at ba
  rw [hI_22, hI_23] at ba
  have hnM := hI_30.2.1
  have hW' := hW.heapEnd_le
  obtain ⟨hf3, hn3⟩ := frame_elem (v1 := R .x13) (v2 := R .x14) (v3 := R .x15) hI_30 hI_19 hI_15 hI_16
    (hI_21.imp (fun ⟨e8, e0⟩ c hc1 hc2 => Or.inr (Or.inl (by
      unfold SlotOut; rw [← e0, ← e8]; exact ⟨hI_16, by omega, by omega⟩))) id)
  have tk : ∀ k : Nat, k ≤ 48 → (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k :=
    fun k hk => toNat_add_ofNat (by omega)
  have e16 := tk 16 (by omega)
  have hA : (R .x10).toNat + 24 ≤ env.heapEnd.toNat := by omega
  have rd : ∀ b : Word, env.stackLimit.toNat ≤ b.toNat → b ≠ regs .x10 + 16#64 →
      ((((M.setMem (R .x10) (R .x13)).setMem (R .x10 + 8#64) (R .x14)).setMem (R .x10 + 16#64) (R .x15)).setMem
        (regs .x10 + 16#64) (m.getMem (regs .x10 + 16#64) + 1#64)).getMem b = M.getMem b := fun b hb hne => by
    rw [MachineState.getMem_setMem_ne hne, get_elem hA hb]
  have ne : ∀ k : Nat, k ≤ 48 → k ≠ 16 → regs .x10 + BitVec.ofNat 64 k ≠ regs .x10 + 16#64 := fun k hk hk' e => by
    have := congrArg BitVec.toNat e
    rw [tk k hk, e16] at this
    omega
  have e : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 48 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
  have rs : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → 0 < k → k ≤ 48 →
      ((((M.setMem (R .x10) (R .x13)).setMem (R .x10 + 8#64) (R .x14)).setMem (R .x10 + 16#64) (R .x15)).setMem
        (regs .x10 + 16#64) (m.getMem (regs .x10 + 16#64) + 1#64)).getMem (top + c) = M.getMem (top + c) :=
    fun c k hc h0 hk => rd _ (by rw [e c k hc hk]; omega) fun he => by
      have := congrArg BitVec.toNat he; rw [e c k hc hk, e16] at this; omega
  have hl1 : (m.getMem (regs .x10 + 16#64) + 1#64).toNat = (m.getMem (regs .x10 + 16#64)).toNat + 1 :=
    toNat_add_ofNat (by omega)
  have hnext : env.next ((((M.setMem (R .x10) (R .x13)).setMem (R .x10 + 8#64) (R .x14)).setMem
      (R .x10 + 16#64) (R .x15)).setMem (regs .x10 + 16#64) (m.getMem (regs .x10 + 16#64) + 1#64)) = env.next M := by
    rw [Tactic.next_setMem (fun h => by rw [h] at e16; omega), hn3]
  have r0 := rd (regs .x10) (by omega) (by simp)
  have r8 := rd (regs .x10 + 8#64) (by rw [tk 8 (by omega)]; omega) (ne 8 (by omega) (by omega))
  have r24 := rd (regs .x10 + 24#64) (by rw [tk 24 (by omega)]; omega) (ne 24 (by omega) (by omega))
  have r32 := rd (regs .x10 + 32#64) (by rw [tk 32 (by omega)]; omega) (ne 32 (by omega) (by omega))
  have r40 := rd (regs .x10 + 40#64) (by rw [tk 40 (by omega)]; omega) (ne 40 (by omega) (by omega))
  rv_symT hp stop [60] with [hL]
  have eq8 : (regs .x12 + 8#64).toNat = (regs .x12).toNat + 8 := toNat_add_ofNat (by omega)
  have hs16 : (regs .x10 + 16#64).toNat < (regs .x12).toNat ∨ (regs .x12).toNat + 24 ≤ (regs .x10 + 16#64).toNat := by
    omega
  refine callB hp hL hn hnG hg hk hstk hnx hW h16 ha ha2 ha8 hq hq2 hq8 hap2 hV2 hPost _ _
    ⟨rfl, rfl, rfl, hI_22, hI_24, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, by simp only [MachineState.code_setMem, hI_32], ?_⟩
    ⟨⟨by simp only [vecPtr_eq, vecLen_eq, r8]; exact c1.keep (keeps_stores (by omega) (by omega) (by omega)) (by omega),
        fun j hj => by
          simp only [vecPtr_eq, vecLen_eq, r8]
          have eB : (M.getMem (regs .x10 + 8#64) + BitVec.ofNat 64 (24 * (m.getMem (regs .x10 + 16#64)).toNat +
              8 * j)).toNat = (M.getMem (regs .x10 + 8#64)).toNat + (24 * (m.getMem (regs .x10 + 16#64)).toNat +
              8 * j) := toNat_add_ofNat (by omega)
          rw [MachineState.getMem_setMem_ne (fun h => by rw [h] at eB; omega)]
          exact get3 hj (by omega) (by omega) l0 l8 l16⟩,
      c2.trans (keeps_stores (by omega) (by omega) (by omega)),
      c4.trans (keeps_stores (by omega) (by omega) hs16),
      by simp only [BufsApart, r0, r8, r24, r32]; exact c5⟩ (by rw [hnext]; exact hfit)
  · rw [MachineState.getMem_setMem_eq, hl1]
  · rw [MachineState.getMem_setMem_eq, hl1, r0]; omega
  · rw [r0]; exact hI_17
  · rw [r8]; exact hI_18
  · rw [r0, r8, hnext]; exact hI_19
  · rw [r8]; exact hI_20
  · rw [r24]; exact hI_22
  · rw [r32]; exact hI_23
  · rw [r40]; exact hI_24
  · rw [rs _ 8 rfl (by omega) (by omega)]; exact hI_25
  · rw [rs _ 16 rfl (by omega) (by omega)]; exact hI_26
  · rw [rs _ 24 rfl (by omega) (by omega)]; exact hI_27
  · rw [rs _ 32 rfl (by omega) (by omega)]; exact hI_28
  · rw [rs _ 40 rfl (by omega) (by omega)]; exact hI_29
  · exact Tactic.frame_out hf3 (Or.inl ⟨by rw [e16]; omega, by rw [e16]; omega⟩) (fun h => by rw [h] at e16; omega)
  · have hR := hI_15
    refine Tactic.static_store (Tactic.static_store (Tactic.static_store (Tactic.static_store hI_31 ?_) ?_) ?_) ?_
    all_goals first
      | (left; omega)
      | (left; rw [toNat_add_ofNat (by omega)]; omega)
      | (right; rw [e16]; omega)
  · rw [r8, r0]; exact hI_21

set_option rv_sym.heap true in
/-- **From instruction 30 to 52**, `PairT.mid` with the second `grow_one`'s bound carried to `storesB`. -/
theorem midB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hn : 48 ≤ need) (hnG : 48 + needG ≤ need)
    (hg : GrowVW env p L.growOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {Post : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    (hk : ∀ r' m', HoldsT.post env Post OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (ha : top.toNat ≤ (regs .x10).toNat) (ha2 : (regs .x10).toNat + 48 ≤ 0xc0000000) (ha8 : (regs .x10).toNat % 8 = 0)
    (hs : top.toNat ≤ (regs .x11).toNat) (hs2 : (regs .x11).toNat + 24 ≤ 0xc0000000) (hs8 : (regs .x11).toNat % 8 = 0)
    (hq : top.toNat ≤ (regs .x12).toNat) (hq2 : (regs .x12).toNat + 24 ≤ 0xc0000000) (hq8 : (regs .x12).toNat % 8 = 0)
    (hap2 : Apart (regs .x10) 48 (regs .x12) 24) (hV2 : VecT env m (regs .x10 + 24#64) 24)
    (hPost : ∀ r' m', r' .x2 = top → PostM env regs m top m' → Post regs m r' m') :
    ∀ R M, MInv env m top ret regs R M → Cont1 m regs M →
      (env.next M).toNat + g24 (m.getMem (regs .x10 + 24#64)) ≤ env.heapEnd.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 30, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hC hfit
  have es8 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
  have es16 : (regs .x11 + 16#64).toNat = (regs .x11).toNat + 16 := toNat_add_ofNat (by omega)
  have u0 := hC.2.2.1 (regs .x11) ⟨by omega, by omega⟩
  have u8 := hC.2.2.1 (regs .x11 + 8#64) ⟨by omega, by omega⟩
  have u16 := hC.2.2.1 (regs .x11 + 16#64) ⟨by omega, by omega⟩
  have hlay := env.layout
  rv_introT hI
  have hnM := hI_29.2.1
  have hlt := (env.next M).isLt
  rv_symT hp stop [52] with [hL]
  refine storesB hp hL hn hnG hg hk hstk hnx hW h16 ha ha2 ha8 hq hq2 hq8 hap2 hV2 hPost _ _
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hI_14, hI_15, hI_16, hI_17, hI_18,
      hI_19, hI_21, hI_22, hI_23, ⟨hI_24, hI_25, hI_26, hI_27, hI_28⟩, hI_29, hI_30, hI_31⟩ hC
    ⟨by simp only [Tactic.rf]; exact u0, by simp only [Tactic.rf]; exact u8,
      by simp only [Tactic.rf]; exact u16⟩ hfit
  simp only [Tactic.rf]
  rw [addr24 (by omega)]

set_option rv_sym.heap true in
/-- **`Flushes::pair` with no abort**: `PairT.total`'s proof, both `grow_one`s through `GrowVW`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG : Nat} (hnG : 48 + needG ≤ need)
    (hg : GrowVW env p L.growOne.idx needG) :
    SpecB env p i need := by
  rv_autoT hp stop [30] with [hL] using [hg]
  all_goals
    have hlay := env.layout
    rw [hpre_2] at hpre_18 hpre_22 hpre_25
    have hap2 : Apart (regs .x10) 48 (regs .x12) 24 := hpre_29
    have hap1' : Apart (regs .x10) 48 (regs .x11) 24 := hpre_28
    have hap2' := hap2
    unfold Apart at hap1' hap2'
    have hltm := (env.next m).isLt
    have hlim : env.stackLimit.toNat + 48 ≤ top.toNat := by omega
    obtain ⟨hF0, hS0, hn0, hsl⟩ := saved_ok (out := OutT regs m) (ret := ret) (regs := regs) hlim hpre_5 hpre_4
    have sv : ∀ b : Word, top.toNat ≤ b.toNat → (saved m top ret regs).getMem b = m.getMem b :=
      fun b hb => saved_get (by omega) (.inl hb)
    have tk : ∀ k : Nat, k ≤ 48 → (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k :=
      fun k hk => toNat_add_ofNat (by omega)
    have hV2 : VecT env m (regs .x10 + 24#64) 24 := ⟨hpre_12, ⟨hpre_13, hpre_14, hpre_15, hpre_16⟩, hpre_17⟩
    obtain ⟨hl2, -, hb2'⟩ := pull_live hV2
    have hB := hpre_9
    simp only [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, Env.Live] at hB hpre_10
    have hlen := hpre_11
    rw [vecLen_eq, vecCap_eq] at hlen
    have ks1 : Keeps m (saved m top ret regs) (m.getMem (regs .x10 + 8#64))
        (24 * (m.getMem (regs .x10 + 16#64)).toNat) := keeps_saved (by omega) (by omega)
    have ks2 : Keeps m (saved m top ret regs) (m.getMem (regs .x10 + 32#64))
        (24 * (m.getMem (regs .x10 + 40#64)).toNat) := keeps_saved (by omega) (by omega)
    have ks3 : Keeps m (saved m top ret regs) (regs .x11) 24 := keeps_saved (by omega) (.inr (.inl hpre_22))
    have ks4 : Keeps m (saved m top ret regs) (regs .x12) 24 := keeps_saved (by omega) (.inr (.inl hpre_25))
    simp only [saved] at hF0 hS0 hn0 hsl sv ks1 ks2 ks3 ks4
    have s0 := sv (regs .x10) (by omega)
    have s8 := sv (regs .x10 + 8#64) (by rw [tk 8 (by omega)]; omega)
    have s16 := sv (regs .x10 + 16#64) (by rw [tk 16 (by omega)]; omega)
    have s24 := sv (regs .x10 + 24#64) (by rw [tk 24 (by omega)]; omega)
    have s32 := sv (regs .x10 + 32#64) (by rw [tk 32 (by omega)]; omega)
    have s40 := sv (regs .x10 + 40#64) (by rw [tk 40 (by omega)]; omega)
    have hPost : ∀ r' m', r' .x2 = top → PostM env regs m top m' → PostT env regs m r' m' :=
      fun r' m' h1 h2 => by unfold PostT; rw [h1]; exact h2
    have hfit0 : (env.next m).toNat + (g24 (m.getMem (regs .x10)) + g24 (m.getMem (regs .x10 + 24#64))) ≤
      env.heapEnd.toNat := hpre_30
    have hW0 := hpre_32.heapEnd_le
    unfold g24 at hfit0
  · -- room
    have hne : (m.getMem (regs .x10 + 16#64)).toNat ≠ (m.getMem (regs .x10)).toNat :=
      fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨hb1, hb2, hb3⟩ := hB.resolve_left (by omega)
    refine midB hp hL (by omega) hnG hg hk hpre_3 hpre_5 hpre_32 hpre_31 hpre_18 hpre_19 hpre_21 hpre_22 hpre_23
      hpre_24 hpre_25 hpre_26 hpre_27 hap2 hV2 hPost _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_,
        Or.inl ⟨s8, s0⟩, s16, s24, s32, s40, hsl, hF0, hS0, by simp only [MachineState.code_setMem]⟩
      ⟨by rw [s8]; exact ElemsEq.of_keeps ks1 (by omega), ks2, ks3, ks4,
        by simp only [BufsApart, s0, s8, s24, s32]; exact hpre_20⟩ ?_
    all_goals simp only [s0, s8, hn0, g24]
    all_goals omega
  all_goals try
    (simp only [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, Env.Live, s0, s8, hn0]
     first | exact hpre_10 | exact hB | exact hB.imp id fun h => h.2.1)
  · -- `grow_one(self.push)`'s size
    rw [Runtime.GrowOne.rvCapAt_eq, s0, show Layouts.Vec.byteSize = 24 from rfl]; omega
  · -- `grow_one(self.push)`'s heap
    simp only [growOneBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq,
      s0, show Layouts.Vec.byteSize = 24 from rfl]
    omega
  · -- full: `grow_one(self.push)`, then room
    have hR1 : ∀ b : Word, top.toNat - 48 ≤ b.toNat → b.toNat ≠ (regs .x10).toNat →
        b.toNat ≠ (regs .x10 + 8#64).toNat → MachineState.getMem m1 b = _ := fun b h1 h2 h3 =>
      keep1_1 b (BitVec.le_def.2 (by rw [top48 (by omega)]; exact h1)) (not_growOut rfl h2 h3)
    simp only [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, s0] at hret1_16 hret1_17 hret1_18
    simp only [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq] at hret1_21 hret1_22
    rw [s8, show Layouts.Vec.byteSize = 24 from rfl] at hret1_18
    have hfr := hret1_17
    unfold Env.Fresh at hfr
    rw [show Layouts.Vec.byteSize = 24 from rfl, hn0] at hfr
    have hc' := congrArg BitVec.toNat hc
    obtain ⟨hb1, -, hb3⟩ := hret1_21.resolve_left (by omega)
    have k16 := hR1 (regs .x10 + 16#64) (by rw [tk 16 (by omega)]; omega) (by rw [tk 16 (by omega)]; omega)
      (by rw [tk 16 (by omega), tk 8 (by omega)]; omega)
    have k24 := hR1 (regs .x10 + 24#64) (by rw [tk 24 (by omega)]; omega) (by rw [tk 24 (by omega)]; omega)
      (by rw [tk 24 (by omega), tk 8 (by omega)]; omega)
    have k32 := hR1 (regs .x10 + 32#64) (by rw [tk 32 (by omega)]; omega) (by rw [tk 32 (by omega)]; omega)
      (by rw [tk 32 (by omega), tk 8 (by omega)]; omega)
    have k40 := hR1 (regs .x10 + 40#64) (by rw [tk 40 (by omega)]; omega) (by rw [tk 40 (by omega)]; omega)
      (by rw [tk 40 (by omega), tk 8 (by omega)]; omega)
    have e : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 48 → (top + c).toNat = top.toNat - k :=
      fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
    have ks : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → 0 < k → k ≤ 40 → MachineState.getMem m1 (top + c) = _ :=
      fun c k hc h0 hk => hR1 _ (by rw [e c k hc (by omega)]; omega) (by rw [e c k hc (by omega)]; omega)
        (by rw [e c k hc (by omega), tk 8 (by omega)]; omega)
    obtain ⟨l8, l16, l24, l32, l40⟩ := hsl
    have hW' := hpre_32.heapEnd_le
    have hH : ∀ b : Word, b.toNat < (env.next m).toNat → MachineState.getMem m1 b = _ := fun b hb =>
      hret1_14.getMem_below_next (by rw [hn0]; exact hpre_5) (by rw [hn0]; exact hb)
        (not_growOut (a := regs .x10) rfl (by omega) (by rw [tk 8 (by omega)]; omega))
    have hlt1 := (env.next m1).isLt
    have hfr1 := hfr.1
    have hfr2 := hfr.2
    refine midB hp hL (by omega) hnG hg hk hpre_3 hpre_5 hpre_32 hpre_31 hpre_18 hpre_19 hpre_21 hpre_22 hpre_23
      hpre_24 hpre_25 hpre_26 hpre_27 hap2 hV2 hPost _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, hret1_22, hb1, hfr.2, hb3,
        Or.inr hfr.1, by rw [k16, s16], by rw [k24, s24], by rw [k32, s32], by rw [k40, s40],
        ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, hret1_15, by rw [hret1_25]; simp only [MachineState.code_setMem]⟩
      ⟨ElemsEq.grown (ElemsEq.of_keeps ks1 (by omega)) hret1_18 hlen (by omega) (by omega)
          (fun h => by rcases hB with h0 | ⟨-, -, h8⟩ <;> omega) hb3,
        ks2.trans fun b hb => hH b (by unfold InRange at hb; omega),
        ks3.trans fun b hb => hR1 b (by unfold InRange at hb; omega) (by unfold InRange at hb; omega)
          (by rw [tk 8 (by omega)]; unfold InRange at hb; omega),
        ks4.trans fun b hb => hR1 b (by unfold InRange at hb; omega) (by unfold InRange at hb; omega)
          (by rw [tk 8 (by omega)]; unfold InRange at hb; omega),
        by simp only [BufsApart, k24, k32, s24, s32]; omega⟩ ?_
    · rw [ks _ 8 rfl (by omega) (by omega)]; exact l8
    · rw [ks _ 16 rfl (by omega) (by omega)]; exact l16
    · rw [ks _ 24 rfl (by omega) (by omega)]; exact l24
    · rw [ks _ 32 rfl (by omega) (by omega)]; exact l32
    · rw [ks _ 40 rfl (by omega) (by omega)]; exact l40
    · exact hF0.trans hret1_14 (by rw [top48 (by omega)]; omega) fun b hb =>
        Or.inr (Or.inr (Or.inr (Or.inl (growOut_in (k := 0) (by exact rfl) (by omega) (by omega) hb))))
    · have h1 := hret1_24
      simp only [growOneBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq,
        s0, show Layouts.Vec.byteSize = 24 from rfl] at h1
      unfold g24; omega

/-- `PreB` at the heap end `hE = NEXT + pairBudget`: `self`'s headers lie on the stack, so `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + pairBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨⟨hv1, hv2, hso, hba⟩, hrest⟩, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hso1 := hso.1
  have hso2 := hso.2
  rw [ht] at hso1
  have e24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
  refine ⟨⟨⟨Runtime.WinB.VecT.lower hv1 (.inr (by omega)) hn hge,
    Runtime.WinB.VecT.lower hv2 (.inr (by omega)) hn hge, hso, hba⟩, hrest⟩, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`pair`'s heap use**: `NEXT` at most `pairBudget` higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + pairBudget regs m)
      OutT :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.PairB

/-- info: 'Rv64mc.Proof.Layout.PairB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.PairB.total
