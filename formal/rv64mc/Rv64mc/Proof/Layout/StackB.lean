/-
  Rv64mc.Proof.Layout.StackB

  `stack` (182) never aborts where the heap at entry holds its budget (`SpecB`, `stBudget` for `n` kappas):
  `stacked_blocks`' (`39 + n (24 n + 79)`), the blocks' kappas' block (`8 nb + 7`), its `reserve` (`24 nb + 71`), the
  offsets (`stack_offsets`, `8 nb + 7`) and `vec![None; n]` (`16 n + 7`), with `nb ≤ n` blocks. `stacked_blocks` is
  called under its contract with its value (`StackedBlocksBF`), so every block is below `n` (`BL`); that fact is
  carried through the cuts of `StackT` beside its states, kept by the callees' frames (the blocks lie below `NEXT` at
  each call and in no callee's `Out`) and by the loops' stores (into blocks allocated after the blocks'), and refutes
  both loops' bounds checks (`kappas[block]`, `offsets[block]`). Each allocating callee is called under its second
  contract, so `handle_error` is reached on no path; `NB c` carries `NEXT` within the charges `c` made before a cut.

  ## Main definitions

  * `stBase`, `stBudget`, `PreB`, `SpecB`, `BL`, `NB`, `c86`, `c136`, `c142`

  ## Main results

  * `bl_store`, `bl_frame`, `bl_of_usizes`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.StackT
import Rv64mc.Proof.Layout.StackedBlocksBF
import Rv64mc.Proof.Multilinear.StackOffsetsB
import Rv64mc.Proof.Runtime.ReserveB
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Runtime.TryAllocateInB
import Rv64mc.Proof.Multilinear.OwnSliceB

namespace Rv64mc.Proof.Layout.StackB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.ReserveB (ReserveSpecBW reserveBudget)
open Rv64mc.Proof.Runtime.TryAllocateInT (TryAllocSafePost OkBuf)
open Rv64mc.Proof.Runtime.TryAllocateInB (TryAllocPreB taBudget)
open Rv64mc.Proof.Runtime.CloneT (ClonePostT)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.StackT
open Rv64mc.Gen.Verifier.Layout.Stack (Link tmpl)

/-- `stacked_blocks`' budget for `n` columns. -/
def stBase (n : Nat) : Nat := 39 + n * StackedBlocksB.sbCost n

/-- `stack`'s budget for `n = a2` kappas. -/
def stBudget (regs : Reg → Word) (_m : MachineState) : Nat :=
  stBase (regs .x12).toNat + 56 * (regs .x12).toNat + 92

/-- The charges made before each cut: the blocks and their kappas' block; its `reserve`; the offsets. -/
def c86 (regs : Reg → Word) : Nat := stBase (regs .x12).toNat + 8 * (regs .x12).toNat + 7
def c136 (regs : Reg → Word) : Nat := stBase (regs .x12).toNat + 32 * (regs .x12).toNat + 78
def c142 (regs : Reg → Word) : Nat := stBase (regs .x12).toNat + 40 * (regs .x12).toNat + 85

/-- `NEXT` within `c` bytes of the entry's. -/
def NB (env : Env) (m : MachineState) (c : Nat) (M : MachineState) : Prop :=
  (env.next M).toNat ≤ (env.next m).toNat + c

/-- **Every block below `n`**: each of the `nb` words of the blocks' buffer `B` below `n`. -/
def BL (M : MachineState) (B : Word) (nb n : Nat) : Prop :=
  ∀ a : Word, B.toNat ≤ a.toNat → a.toNat < B.toNat + 8 * nb → (a.toNat - B.toNat) % 8 = 0 → (M.getMem a).toNat < n

/-- The precondition with no abort: `PreT` and `Fits`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env stBudget regs m

/-- **`stack` with no abort.** -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) (Spec.Whir.SretOut 32)

/-- A store past the blocks keeps them. -/
theorem bl_store {M : MachineState} {B a v : Word} {nb n : Nat} (hbl : BL M B nb n)
    (ha : nb = 0 ∨ B.toNat + 8 * nb ≤ a.toNat) : BL (M.setMem a v) B nb n := fun b h1 h2 h3 => by
  rw [MachineState.getMem_setMem_ne fun e => by rw [e] at h1 h2; rcases ha with h | h <;> omega]
  exact hbl b h1 h2 h3

/-- A call whose frame starts with the blocks below `NEXT`, and whose `Out` is on the stack, keeps them. -/
theorem bl_frame {env : Env} {top : Word} {out : Word → Prop} {M M' : MachineState} {B : Word} {nb n : Nat}
    (hF : env.Frame top out M M') (hB : nb = 0 ∨ B.toNat + 8 * nb ≤ (env.next M).toNat)
    (hout : ∀ a, out a → env.stackLimit.toNat ≤ a.toNat) (hbl : BL M B nb n) : BL M' B nb n := fun a h1 h2 h3 => by
  have hlay := env.layout
  have hnM := hF.2.1
  have hnm := hF.1
  have hB' : B.toNat + 8 * nb ≤ (env.next M).toNat := by rcases hB with h | h <;> omega
  rw [hF.2.2 a fun hw => by
    rcases hw with hw | hw | hw | hw
    · omega
    · omega
    · rw [hw] at h2; omega
    · have := hout a hw; omega]
  exact hbl a h1 h2 h3

/-- `stacked_blocks`' value gives every block below `n`. -/
theorem bl_of_usizes {M : MachineState} {B : Word} {n : Nat}
    (hu : Spec.Layout.UsizesAt M B (Model.stackedBlocksRust n)) :
    BL M B (Model.stackedBlocksRust n).length n := fun a h1 h2 h3 => by
  obtain ⟨hlt, hw⟩ := hu
  simp only [List.length_map] at hlt hw
  have hk : (a.toNat - B.toNat) / 8 < (Model.stackedBlocksRust n).length := by omega
  have ha : B + BitVec.ofNat 64 (8 * ((a.toNat - B.toNat) / 8)) = a := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat (by omega)]; omega
  have hv := hw _ (by simpa only [List.length_map] using hk)
  rw [ha] at hv
  rw [hv, List.getElem_map, BitVec.toNat_ofNat]
  have hmem := List.getElem_mem (l := Model.stackedBlocksRust n) hk
  unfold Model.stackedBlocksRust at hmem
  simp only [List.mem_filter, List.mem_range] at hmem
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hmem.1

theorem length_le (n : Nat) : (Model.stackedBlocksRust n).length ≤ n := by
  unfold Model.stackedBlocksRust
  exact (List.length_filter_le _ _).trans (List.length_range ▸ Nat.le_refl _)

/-- The second loop's head with the blocks below `n` and before the offsets' block `x12`. -/
def L2B (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (B O : Word) (nb k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  L2 env m top ret regs B O nb k R M ∧ BL M B nb (regs .x12).toNat ∧ B.toNat + 8 * nb ≤ (R .x12).toNat

set_option rv_sym.heap true in
/-- **The second loop** with no abort: each block below `n`, so `offsets[block]` in bounds. -/
theorem loop2B {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needP : Nat} (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top B O : Word} {nb : Nat} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hnP : env.stackLimit.toNat + 128 + needP ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hfin : ∀ R M, Fin env m top ret regs R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 202, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, L2B env m top ret regs B O nb k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 176, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (L2B env m top ret regs B O nb) fun k R M hI ih => ?_
  obtain ⟨⟨hR2, hR8, hR9, hR10, hR14, hsv, hn16, hP, hk, hB1, hB8, hB2, hO1, hO8, hO2, h21, h22, h18, h13, hsl, hF,
    hS, hc⟩, hbl, hBO⟩ := hI
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hnm := hF.1
  have hnM := hF.2.1
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  have h8 := Runtime.CloneT.toNat_add_neg (t := R .x18) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
  have h8' := Runtime.CloneT.toNat_add_neg (t := R .x13) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
  have hbk : (M.getMem (R .x21)).toNat < (regs .x12).toNat := hbl _ (by omega) (by omega) (by omega)
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 (And.intro hR10 (And.intro hR14 hsv))))
  rv_introT hR
  rv_symT hp stop [182, 202] with [hL] using [hpb]
  · exact hfin _ _ ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, hn16, hP, hsl, hF, hS, hc_1⟩
  · have hb := hbk
    clear hc
    obtain ⟨hP1, hP2, hP3, hP4⟩ := hP.resolve_left (by omega)
    have hsh : (M.getMem (R .x21) <<< 4).toNat = 16 * (M.getMem (R .x21)).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have hA : (R .x12 + M.getMem (R .x21) <<< 4).toNat = (R .x12).toNat + 16 * (M.getMem (R .x21)).toNat := by
      rw [BitVec.toNat_add, hsh]; omega
    have hA8 : (R .x12 + M.getMem (R .x21) <<< 4 + 8#64).toNat =
        (R .x12).toNat + 16 * (M.getMem (R .x21)).toNat + 8 := by
      rw [toNat_add_ofNat (by omega), hA]
    obtain ⟨s1, f1, t1, c1, n1⟩ := store_ok (a := R .x12 + M.getMem (R .x21) <<< 4) (v := 1#64) hlim hsl hF hS hc_1
      (by omega) (by omega)
    obtain ⟨s2, f2, t2, c2, n2⟩ := store_ok (a := R .x12 + M.getMem (R .x21) <<< 4 + 8#64)
      (v := M.getMem (R .x22)) hlim s1 f1 t1 c1 (by rw [hA8]; omega) (by rw [hA8, n1]; omega)
    have hbl2 := bl_store (a := R .x12 + M.getMem (R .x21) <<< 4 + 8#64) (v := M.getMem (R .x22))
      (bl_store (a := R .x12 + M.getMem (R .x21) <<< 4) (v := 1#64) hbl (.inr (by omega))) (.inr (by rw [hA8]; omega))
    have hP' : (regs .x12).toNat = 0 ∨ (0x10000000 ≤ (R .x12).toNat ∧ (env.next m).toNat ≤ (R .x12).toNat ∧
        (R .x12).toNat + (regs .x12).toNat * 16 ≤ (env.next (((M.setMem (R .x12 + M.getMem (R .x21) <<< 4) 1#64).setMem
          (R .x12 + M.getMem (R .x21) <<< 4 + 8#64) (M.getMem (R .x22))))).toNat ∧ (R .x12).toNat % 8 = 0) :=
      .inr ⟨hP1, hP2, by rw [n2, n1]; exact hP3, hP4⟩
    clear hsl hF hS s1 f1 t1 c1
    rv_symT hp stop [176, 202] with [hL]
    · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h8]; simp; omega))
      refine ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, hn16, hP', by omega, hB1, hB8,
        by rw [n2, n1]; exact hB2, hO1, hO8, by rw [n2, n1]; exact hO2, ?_, ?_, ?_, ?_, s2, f2, t2, c2⟩, hbl2, ?_⟩ <;>
        simp only [Tactic.rf]
      · rw [toNat_add_ofNat (by omega)]; omega
      · rw [toNat_add_ofNat (by omega)]; omega
      · rw [h8]; omega
      · rw [h8']; omega
      · exact hBO
    · exact hfin _ _ ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, hn16, hP', s2, f2, t2, c2⟩

set_option rv_sym.heap true in
/-- **From instruction 142** with no abort: `vec![None; n]` under `try_allocate_in`'s second contract (`Ok`, so
    `handle_error` is not reached), then the second loop or `fin`. -/
theorem at142B {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needT needH : Nat}
    (hta : HoldsT env p L.tryAllocateInInVerifier.idx needT (TryAllocPreB env)
      (fun regs m r' m' => (TryAllocSafePost env regs m r' m' ∧ OkBuf env (regs .x14).toNat regs m') ∧
        m'.getMem (taTagAt (regs .x10)) = 0#64 ∧ (env.next m').toNat ≤ (env.next m).toNat + taBudget regs m)
      TryAllocOut)
    (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top B : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hnT : env.stackLimit.toNat + 128 + needT ≤ top.toNat) (hnH : env.stackLimit.toNat + 128 + needH ≤ top.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hfit : Fits env stBudget regs m)
    (hfin : ∀ R M, Fin env m top ret regs R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 202, ret, top⟩ :: rest, R, M⟩)
    (hl2 : ∀ O nb k R M, L2B env m top ret regs B O nb k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 176, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Inv142 env m top ret regs B R M → BL M B (R .x19).toNat (regs .x12).toNat →
      (R .x19).toNat ≤ (regs .x12).toNat → NB env m (c142 regs) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 142, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hbl hnb hN
  obtain ⟨hR2, hR8, hR9, hR21, hR18, hR22, hR23, hsv, hn8, hB, hV, hlen, hsl, hF, hS, hc⟩ := hI
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have hnM := hF.2.1
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  have g : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 128 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
  have e128 := g 18446744073709551488#64 128 rfl (by omega)
  have e104 := g 18446744073709551512#64 104 rfl (by omega)
  unfold NB c142 at hN
  unfold Fits stBudget at hfit
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 (And.intro hR21 (And.intro hR18 (And.intro hR22
    (And.intro hR23 hsv))))))
  rv_introT hR
  rv_symT hp stop [176, 202] with [hL] using [hta, hhe]
  · simp only [show (16#64 : Word).toNat = 16 from rfl, show (8#64 : Word).toNat = 8 from rfl]; omega
  · unfold taBudget
    simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte, show (16#64 : Word).toNat = 16 from rfl]
    omega
  · exact hc (by simpa [taTagAt] using hret1_18)
  all_goals
    obtain ⟨hn16, hok⟩ := hret1_16 hc_2
    rw [show (16#64 : Word).toNat = 16 from rfl, cap_slot, ptr_slot] at hok
    rw [show (16#64 : Word).toNat = 16 from rfl] at hn16
    have hcap : m1.getMem (top + 18446744073709551520#64) = regs .x12 := by
      rcases hok with ⟨h0, h1⟩ | ⟨-, h1, -⟩
      · rw [h1]; exact (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega) : (0#64 : Word) = regs .x12)
      · exact h1
    have hP : (regs .x12).toNat = 0 ∨ (0x10000000 ≤ (m1.getMem (top + 18446744073709551528#64)).toNat ∧
        (env.next m).toNat ≤ (m1.getMem (top + 18446744073709551528#64)).toNat ∧
        (m1.getMem (top + 18446744073709551528#64)).toNat + (regs .x12).toNat * 16 ≤ (env.next m1).toNat ∧
        (m1.getMem (top + 18446744073709551528#64)).toNat % 8 = 0) := by
      rcases hok with ⟨h0, -⟩ | ⟨-, -, hfr, h8⟩
      · exact .inl (by omega)
      · unfold Env.Fresh at hfr; exact .inr ⟨by omega, by omega, by omega, h8⟩
    have hF1 : env.Frame top Tactic.F m m1 := hF.trans hret1_14 (by rw [e128]; omega) fun b hb => Or.inl (by
      change InRange (top + 18446744073709551512#64) tryAllocBytes b at hb
      unfold InRange tryAllocBytes at hb; rw [e104] at hb; omega)
    have hsl1 : Slots m1 top ret regs := slots_keep (by omega)
      (fun a h1 h2 => keep1_1 a (BitVec.le_def.2 (by rw [e128]; omega)) fun hb => by
        change InRange (top + 18446744073709551512#64) tryAllocBytes a at hb
        unfold InRange tryAllocBytes at hb; rw [e104] at hb; omega) hsl
    have hc1 := hret1_20.trans hc_1
    have hnm1 := hret1_14.1
  · exact hfin _ _ ⟨rfl, rfl, rfl, hcap, ⟨rfl, rfl, rfl, rfl⟩, hn16, hP, hsl1, hF1, hret1_15, hc1⟩
  · have hnb0 : (R .x19).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨hB1, hB8, hB2⟩ := hB.resolve_left hnb0
    have hbl1 : BL m1 B (R .x19).toNat (regs .x12).toNat := bl_frame hret1_14 (.inr hB2) (fun b hb => by
      change InRange (top + 18446744073709551512#64) tryAllocBytes b at hb
      unfold InRange tryAllocBytes at hb; rw [e104] at hb; omega) hbl
    have hpt : (env.next M).toNat ≤ (m1.getMem (top + 18446744073709551528#64)).toNat := by
      rcases hok with ⟨h0, -⟩ | ⟨-, -, hfr, -⟩
      · omega
      · exact hfr.1
    have hb := hV.2.1.2.2.1
    have hl := hV.2.2
    rw [hlen] at hl
    rw [vecCap_eq] at hl
    have hp8 : top + 18446744073709551512#64 + 8#64 = top + 18446744073709551520#64 := by rw [BitVec.add_assoc]; rfl
    have hp16 : top + 18446744073709551512#64 + 16#64 = top + 18446744073709551528#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [rvCapAt_eq, rvPtrAt_eq, hp8] at hb
    rw [vecLen_eq, hp16] at hlen
    obtain ⟨hO1, hO2, hO8⟩ : 0x10000000 ≤ (M.getMem (top + 18446744073709551520#64)).toNat ∧
        (M.getMem (top + 18446744073709551520#64)).toNat + 8 * (R .x19).toNat ≤ (env.next M).toNat ∧
        (M.getMem (top + 18446744073709551520#64)).toNat % 8 = 0 := by
      rcases hb with h0 | ⟨h1, h2, h3⟩
      · omega
      · unfold Env.Live at h2; exact ⟨h1, by omega, h3⟩
    have hx3 : (R .x19 <<< 3).toNat = 8 * (R .x19).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    refine hl2 (M.getMem (top + 18446744073709551520#64)) (R .x19).toNat ((R .x19).toNat - 1) _ _
      ⟨⟨rfl, rfl, rfl, hcap, rfl, ⟨rfl, rfl, rfl, rfl⟩, hn16, hP, by omega, hB1, hB8, by omega, hO1, hO8, by omega,
        ?_, ?_, ?_, ?_, hsl1, hF1, hret1_15, hc1⟩, hbl1, ?_⟩ <;> simp only [Tactic.rf]
    · omega
    · omega
    · rw [hx3]; omega
    · rw [hlen, hx3]; omega
    · omega

set_option rv_sym.heap true in
/-- **From instruction 136** with no abort: the blocks' offsets under `stack_offsets`' second contract, then
    `at142B`. -/
theorem at136B {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needO : Nat}
    (hso : HoldsT env p L.stackOffsets.idx needO (Multilinear.StackOffsetsB.PreB env)
      (fun regs m r' m' => ClonePostT env 8 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Multilinear.StackOffsetsB.soBudget regs m) (Spec.Whir.SretOut 32))
    {Q : State rvIsa → Prop} {ret top B : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hnO : env.stackLimit.toNat + 128 + needO ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hfit : Fits env stBudget regs m)
    (h142 : ∀ R M, Inv142 env m top ret regs B R M → BL M B (R .x19).toNat (regs .x12).toNat →
      (R .x19).toNat ≤ (regs .x12).toNat → NB env m (c142 regs) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 142, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Inv136 env m top ret regs B R M → BL M B (R .x19).toNat (regs .x12).toNat →
      (R .x19).toNat ≤ (regs .x12).toNat → NB env m (c136 regs) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 136, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hbl hnb hN
  obtain ⟨hR2, hR8, hR9, hR21, hR18, hR22, hR23, hR12, hsv, hn8, hB, hbuf, hsl, hF, hS, hc⟩ := hI
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hnm := hF.1
  have hnM := hF.2.1
  have g : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 128 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
  have e128 := g 18446744073709551488#64 128 rfl (by omega)
  have e104 := g 18446744073709551512#64 104 rfl (by omega)
  unfold NB c136 at hN
  unfold Fits stBudget at hfit
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 (And.intro hR21 (And.intro hR18 (And.intro hR22
    (And.intro hR23 (And.intro hR12 hsv)))))))
  rv_introT hR
  rv_symT hp stop [142] with [hL] using [hso]
  · unfold Multilinear.StackOffsetsB.soBudget
    simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]
    omega
  have hn1 := hret1_14.1
  have hF1 : env.Frame top Tactic.F m m1 := hF.trans hret1_14 (by rw [e128]; omega) fun b hb => Or.inl (by
    change InRange (top + 18446744073709551512#64) 32 b at hb
    unfold InRange at hb; rw [e104] at hb; omega)
  have hsl1 : Slots m1 top ret regs := slots_keep (by omega) (fun a h1 h2 => hret1_14.2.2 a fun hw => by
    rcases hw with hw | hw | hw | hw
    · rw [e128] at hw; omega
    · have := hret1_14.2.1; omega
    · rw [hw] at h1; omega
    · change InRange (top + 18446744073709551512#64) 32 a at hw
      unfold InRange at hw; rw [e104] at hw; omega) hsl
  have hB' : (R .x19).toNat = 0 ∨ (0x10000000 ≤ B.toNat ∧ B.toNat % 8 = 0 ∧
      B.toNat + 8 * (R .x19).toNat ≤ (env.next m1).toNat) := hB.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by omega⟩
  have hbl1 : BL m1 B (R .x19).toNat (regs .x12).toNat :=
    bl_frame hret1_14 (hB.imp id fun ⟨_, _, h3⟩ => h3) (fun b hb => by
      change InRange (top + 18446744073709551512#64) 32 b at hb
      unfold InRange at hb; rw [e104] at hb; omega) hbl
  have hN1 : NB env m (c142 regs) m1 := by
    have h24 := hret1_24
    unfold Multilinear.StackOffsetsB.soBudget at h24
    simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at h24
    unfold NB c142
    omega
  exact h142 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, hn8, hB',
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, hret1_22, hsl1, hF1, hret1_15, hret1_25.trans hc⟩
    hbl1 hnb hN1

/-- The first loop's head with the blocks below `n`, at most `n` of them, before the kappas' block `P`, and `NEXT`
    within `c136`. -/
def L1B (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (B P : Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  L1 env m top ret regs B P k R M ∧ BL M B (R .x19).toNat (regs .x12).toNat ∧ (R .x19).toNat ≤ (regs .x12).toNat ∧
    B.toNat + 8 * (R .x19).toNat ≤ P.toNat ∧ NB env m (c136 regs) M

set_option rv_sym.heap true in
/-- **The first loop** with no abort: each block below `n`, so `kappas[block]` in bounds. -/
theorem loop1B {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needP : Nat} (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top B P : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hnP : env.stackLimit.toNat + 128 + needP ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hK : BufT env m (regs .x12) (regs .x11) 8)
    (h136 : ∀ R M, Inv136 env m top ret regs B R M → BL M B (R .x19).toNat (regs .x12).toNat →
      (R .x19).toNat ≤ (regs .x12).toNat → NB env m (c136 regs) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 136, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, L1B env m top ret regs B P k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (L1B env m top ret regs B P) fun k R M hI ih => ?_
  obtain ⟨⟨hR2, hR8, hR9, hR20, hR21, hR18, hR11, hR22, hR23, hsv, hn8, hk, hB1, hB8, hB2, hP1, hP8, hP2, h12, h13,
    h14, h15, hsl, hF, hS, hc⟩, hbl, hnb, hBP, hN⟩ := hI
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have hnM := hF.2.1
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  have h1 := Runtime.CloneT.toNat_add_neg (t := R .x15) (c := 18446744073709551615#64) (k := 1) rfl (by omega)
  have hbk : (M.getMem (R .x14)).toNat < (regs .x12).toNat := hbl _ (by omega) (by omega) (by omega)
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 (And.intro hR20 (And.intro hR21 (And.intro hR18
    (And.intro hR11 (And.intro hR22 (And.intro hR23 hsv))))))))
  rv_introT hR
  rv_symT hp stop [118] with [hL] using [hpb]
  have hb := hbk
  clear hc
  obtain ⟨hK1, hK2, hK8⟩ : 0x10000000 ≤ (regs .x11).toNat ∧
      (regs .x11).toNat + 8 * (regs .x12).toNat ≤ (env.next m).toNat ∧ (regs .x11).toNat % 8 = 0 := by
    rcases hK with h | ⟨h1, h2, h3⟩
    · omega
    · unfold Env.Live at h2; exact ⟨h1, by omega, h3⟩
  have hsh : (M.getMem (R .x14) <<< 3).toNat = 8 * (M.getMem (R .x14)).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hA : (regs .x11 + M.getMem (R .x14) <<< 3).toNat = (regs .x11).toNat + 8 * (M.getMem (R .x14)).toNat := by
    rw [BitVec.toNat_add, hsh]; omega
  have hst := fun v => store_ok (a := R .x13) (v := v) hlim hsl hF hS hc_1 (by omega) (by omega)
  have hbs := fun v => bl_store (a := R .x13) (v := v) hbl (.inr (by omega))
  have x1 : (R .x12 + 1#64).toNat = (R .x12).toNat + 1 := toNat_add_ofNat (by omega)
  have x8 : (R .x13 + 8#64).toNat = (R .x13).toNat + 8 := toNat_add_ofNat (by omega)
  have x8' : (R .x14 + 8#64).toNat = (R .x14).toNat + 8 := toNat_add_ofNat (by omega)
  clear hsl hF hS
  rv_symT hp stop [114, 136] with [hL]
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h1]; simp; omega))
    refine ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_,
      hB1, hB8, ?_, hP1, hP8, ?_, ?_, ?_, ?_, ?_, (hst _).1, (hst _).2.1, (hst _).2.2.1, (hst _).2.2.2.1⟩, hbs _,
      ?_, ?_, ?_⟩ <;> try simp only [Tactic.rf]
    all_goals first
      | exact hn8
      | exact hnb
      | exact hBP
      | (unfold NB at hN ⊢; rw [(hst _).2.2.2.2]; exact hN)
      | (rw [(hst _).2.2.2.2]; omega)
      | (rw [x1]; omega)
      | (rw [x8]; omega)
      | (rw [x8']; omega)
      | (rw [h1]; omega)
      | omega
  · have hk0 : k = 0 := by have := congrArg BitVec.toNat hc; rw [h1] at this; simp at this; omega
    subst hk0
    refine h136 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, (hst _).1, (hst _).2.1,
      (hst _).2.2.1, (hst _).2.2.2.1⟩ (hbs _) ?_ ?_ <;> try simp only [Tactic.rf]
    · exact BitVec.eq_of_toNat_eq (by rw [x1]; omega)
    · exact hn8
    · exact .inr ⟨hB1, hB8, by rw [(hst _).2.2.2.2]; omega⟩
    · exact .inr ⟨by omega, by unfold Env.Live; rw [(hst _).2.2.2.2]; omega, hP8⟩
    · exact hnb
    · unfold NB at hN ⊢; rw [(hst _).2.2.2.2]; exact hN

/-- `reserve`'s charge at `x10 = a`, `x11 = b`. -/
theorem rb_gen {regs : Reg → Word} {m : MachineState} {a b : Word} (h10 : regs .x10 = a) (h11 : regs .x11 = b) :
    reserveBudget 8 regs m = (2 * (vecCap m a).toNat + (vecLen m a).toNat + b.toNat + 8) * 8 + 7 := by
  unfold reserveBudget; rw [h10, h11]

set_option rv_sym.heap true in
/-- **From instruction 86** with no abort: the blocks' kappas' header built and `reserve`d under its second
    contract, then the first loop or `at136B`. -/
theorem at86B {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needR : Nat} (hre : ReserveSpecBW env 8 8 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top B : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hnR : env.stackLimit.toNat + 128 + needR ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hfit : Fits env stBudget regs m)
    (h136 : ∀ R M, Inv136 env m top ret regs B R M → BL M B (R .x19).toNat (regs .x12).toNat →
      (R .x19).toNat ≤ (regs .x12).toNat → NB env m (c136 regs) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 136, ret, top⟩ :: rest, R, M⟩)
    (hl1 : ∀ P k R M, L1B env m top ret regs B P k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Inv86 env m top ret regs B R M → BL M B (R .x19).toNat (regs .x12).toNat →
      (R .x19).toNat ≤ (regs .x12).toNat → ((R .x19).toNat = 0 ∨ B.toNat + 8 * (R .x19).toNat ≤ (R .x10).toNat) →
      NB env m (c86 regs) M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 86, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hbl hnb hBP hN
  obtain ⟨hR2, hR8, hR9, hR20, hR21, hR18, hR22, hR23, hsv, hn8, h11, hBP', hsl, hF, hS, hc⟩ := hI
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have hnM := hF.2.1
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  have g : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 128 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
  have e128 := g 18446744073709551488#64 128 rfl (by omega)
  have e104 := g 18446744073709551512#64 104 rfl (by omega)
  have e96 := g 18446744073709551520#64 96 rfl (by omega)
  have e88 := g 18446744073709551528#64 88 rfl (by omega)
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 (And.intro hR20 (And.intro hR21 (And.intro hR18
    (And.intro hR22 (And.intro hR23 hsv)))))))
  have hP0 : (R .x11).toNat = 0 ∨ ((env.next m).toNat ≤ (R .x10).toNat ∧ (R .x10).toNat % 8 = 0 ∧
      (R .x10).toNat + 8 * (R .x11).toNat ≤ (env.next M).toNat) := by
    rcases hBP' with h0 | ⟨-, -, -, h1, h2, h3⟩
    · exact .inl (by omega)
    · exact .inr ⟨h1, h2, by omega⟩
  obtain ⟨hV3, hlv3, hcap3, hptr3, hlen3, hsl3, hF3, hS3, hc3, hN3⟩ :=
    hdr_ok (ret := ret) (regs := regs) hlim h16 hW hsl hF hS hc (by omega) hP0
  simp only [hdr] at hV3 hlv3 hcap3 hptr3 hlen3 hsl3 hF3 hS3 hc3 hN3
  clear hP0
  have hle3 := hV3.2.2
  rv_introT hR
  rv_symT hp stop [114, 136] with [hL] using [hre]
  · unfold NB c86 at hN
    unfold Fits stBudget at hfit
    unfold Fits
    rw [rb_gen (a := top + 18446744073709551512#64) (b := R .x19)
      (by simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte])
      (by simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]), hcap3, hlen3, hN3]
    simp only [BitVec.toNat_ofNat]
    omega
  all_goals
    have p8 : top + 18446744073709551512#64 + 8#64 = top + 18446744073709551520#64 := by rw [BitVec.add_assoc]; rfl
    have p16 : top + 18446744073709551512#64 + 16#64 = top + 18446744073709551528#64 := by
      rw [BitVec.add_assoc]; rfl
    obtain ⟨-, hp1⟩ := hret1_17 (by rw [hcap3, hlen3]; simp only [BitVec.toNat_ofNat]; omega)
    have p1 : m1.getMem (top + 18446744073709551520#64) = R .x10 := by rw [← p8, ← vecPtr_eq, hp1, hptr3]
    have l1 : m1.getMem (top + 18446744073709551528#64) = 0#64 := by rw [← p16, ← vecLen_eq, hret1_16, hlen3]
    clear hret1_18 hret1_19 hret1_20 hret1_21 hret1_22 hret1_23 hret1_24 hret1_25 hV3 hlv3 hle3
    have hgo' : ∀ b : Word, GrowOut (updReg (Tactic.rf (R .x0) L.s4.hi (top + 18446744073709551488#64) (R .x3) (R .x4)
        (R .x5) (R .x6) (R .x7) (regs .x12) (regs .x10) (top + 18446744073709551512#64) (R .x19) (R .x12) (R .x13)
        (R .x14) (R .x15) (R .x16) (R .x17) (R .x19 <<< 3) (R .x19) (regs .x11) B (regs .x22) (regs .x23) (regs .x24)
        (regs .x25) (regs .x26) (regs .x27) (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 200#64))
        (hdr M top (R .x11) (R .x10)) b → b.toNat = top.toNat - 104 ∨ b.toNat = top.toNat - 96 := fun b hb => by
      unfold GrowOut at hb
      rw [rvCapAt_eq, rvPtrAt_eq] at hb
      rcases hb with hb | hb
      · exact .inl (by rw [hb]; exact e104)
      · refine .inr (by rw [hb]; exact (congrArg BitVec.toNat p8).trans e96)
    have hF1 : env.Frame top Tactic.F m m1 := hF3.trans hret1_14 (by rw [e128]; omega) fun b hb => Or.inl (by
      rcases hgo' b hb with h | h <;> rw [h] <;> omega)
    have hsl1 : Slots m1 top ret regs := slots_keep (by omega)
      (fun a h1 h2 => keep1_1 a (BitVec.le_def.2 (by rw [e128]; omega)) fun hb => by
        rcases hgo' a hb with h | h <;> omega) hsl3
    have hbl1 : BL m1 B (R .x19).toNat (regs .x12).toNat := by
      have hBn : (R .x19).toNat = 0 ∨ B.toNat + 8 * (R .x19).toNat ≤ (env.next M).toNat :=
        hBP'.imp id fun ⟨_, _, h, _⟩ => h
      refine bl_frame hret1_14 ?_ ?_ ?_
      · rw [hN3]; exact hBn
      · intro b hb; rcases hgo' b hb with h | h <;> omega
      exact bl_store (bl_store (bl_store hbl (hBn.imp id fun h => by rw [e104]; omega))
        (hBn.imp id fun h => by rw [e96]; omega)) (hBn.imp id fun h => by rw [e88]; omega)
    have hN1 : NB env m (c136 regs) m1 := by
      have h26 := hret1_26
      rw [rb_gen (a := top + 18446744073709551512#64) (b := R .x19)
        (by simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte])
        (by simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]), hcap3, hlen3] at h26
      simp only [BitVec.toNat_ofNat] at h26
      unfold NB c86 at hN
      unfold NB c136
      omega
    have hc1 := hret1_27.trans hc3
    have hn1 := hret1_14.1
    rw [hN3] at hn1
    have hS1 := hret1_15
    clear keep1_1 keep1_2 hret1_14 hret1_15 hret1_16 hret1_17 hret1_26 hret1_27 hgo' hsl3 hF3 hS3 hc3 hp1
  · refine h136 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ⟨rfl, rfl, rfl, rfl⟩, hn8, ?_, ?_, hsl1, hF1, hS1,
      hc1⟩ hbl1 hnb hN1 <;> simp only [Tactic.rf]
    · rw [l1, hc]
    · exact .inl (by rw [hc]; rfl)
    · exact .inl (by rw [hc]; rfl)
  · have hnb0 : (R .x19).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨hB1, hB8, hB2, hP1, hP8, hP2⟩ := hBP'.resolve_left hnb0
    have hBP1 := hBP.resolve_left hnb0
    refine hl1 (m1.getMem (top + 18446744073709551520#64)) ((R .x19).toNat - 1) _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, hn8, ?_, hB1, hB8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsl1, hF1, hS1,
      hc1⟩, hbl1, hnb, ?_, hN1⟩ <;> try simp only [Tactic.rf]
    · omega
    · omega
    · rw [p1]; exact hP1
    · rw [p1]; exact hP8
    · rw [p1]; omega
    · rw [l1]; simp
    · rw [l1, p1]; simp
    · omega
    · omega
    · rw [p1]; exact hBP1

/-- The overflow check `8 n > isize::MAX` fails for `n < 2^60`. -/
theorem no_ovf {x : Word} (h : x.toNat < 2 ^ 60) :
    BinOp.ult.eval 0#64 (x >>> 61) ||| BinOp.ult.eval 9223372036854775800#64 (x <<< 3) = 0#64 := by
  have h1 : x >>> 61 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat]
    omega
  have h2 : (x <<< 3).toNat = 8 * x.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
  have h3 : ¬ BitVec.ult 9223372036854775800#64 (x <<< 3) := by
    simp only [BitVec.ult, decide_eq_true_eq, h2]; simp only [BitVec.toNat_ofNat]; omega
  simp [BinOp.eval, h1, h3]

set_option rv_sym.heap true in
/-- **`stack` with no abort**, with 128 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needH needA needR needO needT needP : Nat} (hnB : 128 + needB ≤ need) (hnH : 128 + needH ≤ need)
    (hnA : 128 + needA ≤ need) (hnR : 128 + needR ≤ need) (hnO : 128 + needO ≤ need) (hnT : 128 + needT ≤ need)
    (hnP : 128 + needP ≤ need)
    (hsb : HoldsT env p L.stackedBlocks.idx needB (StackedBlocksB.PreB env)
      (fun regs m r' m' => StackedBlocksW.PostF env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + StackedBlocksB.sbBudget regs m) SretVecOut)
    (hhe : Aborts env p L.handleError.idx needH)
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hre : ReserveSpecBW env 8 8 p L.reserve.idx needR)
    (hso : HoldsT env p L.stackOffsets.idx needO (Multilinear.StackOffsetsB.PreB env)
      (fun regs m r' m' => ClonePostT env 8 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Multilinear.StackOffsetsB.soBudget regs m) (Spec.Whir.SretOut 32))
    (hta : HoldsT env p L.tryAllocateInInVerifier.idx needT (TryAllocPreB env)
      (fun regs m r' m' => ((TryAllocPost env regs m r' m' ∧ TryAllocSafePost env regs m r' m' ∧
        OkBuf env (regs .x14).toNat regs m') ∧ m'.getMem (taTagAt (regs .x10)) = 0#64) ∧
        (env.next m').toNat ≤ (env.next m).toNat + taBudget regs m) TryAllocOut)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP) : SpecB env p i need := by
  have hta' : HoldsT env p L.tryAllocateInInVerifier.idx needT (TryAllocPreB env)
      (fun regs m r' m' => (TryAllocSafePost env regs m r' m' ∧ OkBuf env (regs .x14).toNat regs m') ∧
        m'.getMem (taTagAt (regs .x10)) = 0#64 ∧ (env.next m').toNat ≤ (env.next m).toNat + taBudget regs m)
      TryAllocOut :=
    Isa.TContract.mono hta (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, ⟨⟨_, h1, h2⟩, h3⟩, h4⟩, hc⟩ =>
      ⟨⟨ha, hf, hs, ⟨⟨h1, h2⟩, h3, h4⟩⟩, hc⟩) fun _ _ _ _ _ _ _ h => h
  rv_autoT hp stop [86] with [hL] using [hsb, hhe, hal]
  -- `stacked_blocks`' `Fits`
  · unfold StackedBlocksB.sbBudget
    simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]
    have h := hpre_11
    unfold stBudget stBase at h
    omega
  all_goals
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
    have := hpre_13.nextAddr_ge
    have hW1 := hpre_13.heapEnd_le
    have hge := hpre_13.next_ge
    have hpre : PreT env regs m := ⟨⟨hpre_6, hpre_7⟩, hpre_8, hpre_9, hpre_10⟩
    obtain ⟨hsl0, hF0, hS0, hc0⟩ := saved_ok (ret := ret) (regs := regs) hlim hpre_5 hpre_4
    simp only [saved] at hsl0 hF0 hS0 hc0
    have g : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 128 → (top + c).toNat = top.toNat - k :=
      fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
    have e128 := g 18446744073709551488#64 128 rfl (by omega)
    have hF1 : env.Frame top Tactic.F m m1 := hF0.trans hret1_14 (by rw [e128]; omega) fun b hb => Or.inl (by
      change InRange (top + 18446744073709551488#64) Layouts.Vec.byteSize b at hb
      unfold InRange Layouts.Vec.byteSize at hb; rw [e128] at hb; omega)
    have hsl1 : Slots m1 top ret regs := slots_keep (by omega)
      (fun a h1 h2 => keep1_1 a (BitVec.le_def.2 (by rw [e128]; omega)) fun hb => by
        change InRange (top + 18446744073709551488#64) Layouts.Vec.byteSize a at hb
        unfold InRange Layouts.Vec.byteSize at hb; rw [e128] at hb; omega) hsl0
    have p8 : top + 18446744073709551488#64 + 8#64 = top + 18446744073709551496#64 := by rw [BitVec.add_assoc]; rfl
    have p16 : top + 18446744073709551488#64 + 16#64 = top + 18446744073709551504#64 := by
      rw [BitVec.add_assoc]; rfl
    have hl := hret1_21
    rw [vecLen_eq, vecCap_eq, p16] at hl
    have hcb := hret1_20
    rw [rvCapAt_eq] at hcb
    have hb := hret1_19
    rw [rvCapAt_eq, rvPtrAt_eq, p8] at hb
    have hn8 : (m1.getMem (top + 18446744073709551504#64)).toNat * 8 < 2 ^ 63 := by omega
    have hB : (m1.getMem (top + 18446744073709551504#64)).toNat = 0 ∨
        (0x10000000 ≤ (m1.getMem (top + 18446744073709551496#64)).toNat ∧
          (m1.getMem (top + 18446744073709551496#64)).toNat % 8 = 0 ∧
          (m1.getMem (top + 18446744073709551496#64)).toNat + 8 * (m1.getMem (top + 18446744073709551504#64)).toNat ≤
            (env.next m1).toNat) := by
      rcases hb with h0 | ⟨h1, h2, h3⟩
      · exact .inl (by omega)
      · unfold Env.Live at h2; exact .inr ⟨h1, h3, by omega⟩
    have hsh : (m1.getMem (top + 18446744073709551504#64) <<< 3).toNat =
        8 * (m1.getMem (top + 18446744073709551504#64)).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have hnm1 := hret1_14.1
    have hnm0 := hF0.1
    have hc1 := hret1_26.trans hc0
    -- the blocks: `Model.stackedBlocksRust n`, each below `n`, at most `n` of them
    have hlen := hret1_23
    have hus := hret1_24
    simp only [StackedBlocksW.blocksOf, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at hlen hus
    rw [vecLen_eq, p16] at hlen
    rw [vecPtr_eq, p8] at hus
    have hle := length_le (regs .x12).toNat
    have hnbv : (m1.getMem (top + 18446744073709551504#64)).toNat =
        (Model.stackedBlocksRust (regs .x12).toNat).length := by
      rw [hlen, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hbl1 : BL m1 (m1.getMem (top + 18446744073709551496#64)) (m1.getMem (top + 18446744073709551504#64)).toNat
        (regs .x12).toNat := hnbv ▸ bl_of_usizes hus
    have hnb : (m1.getMem (top + 18446744073709551504#64)).toNat ≤ (regs .x12).toNat := by omega
    have hsb1 := hret1_25
    unfold StackedBlocksB.sbBudget at hsb1
    simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at hsb1
    have hfit := hpre_11
    unfold stBudget stBase at hfit
    clear hret1_16 hret1_17 hret1_19 hret1_20 hret1_21 hret1_22 hret1_23 hret1_24 hret1_25 hb hlen hus
    have hfin := fin hp hL hk hlim hpre_13 hpre_12 hpre_2 hpre
    have h86 := at86B (B := m1.getMem (top + 18446744073709551496#64)) hp hL hre (by omega) hpre_13 hpre_12 hpre_11
      (at136B hp hL hso (by omega) hpre_13 hpre_12 hpre_11
        (at142B hp hL hta' hhe hstop (by omega) (by omega) hpre_13 hpre_12 hpre_11 hfin
          fun O nb k R M h => loop2B hp hL hpb hstop (by omega) hpre_13 hpre_12 hfin k R M h))
      fun P k R M h => loop1B (P := P) hp hL hpb hstop (by omega) hpre_13 hpre_12 hpre_10
        (at136B hp hL hso (by omega) hpre_13 hpre_12 hpre_11
          (at142B hp hL hta' hhe hstop (by omega) (by omega) hpre_13 hpre_12 hpre_11 hfin
            fun O nb k R M h => loop2B hp hL hpb hstop (by omega) hpre_13 hpre_12 hfin k R M h))
        k R M h
  · have h0 : (m1.getMem (top + 18446744073709551504#64)).toNat = 0 := by
      have := congrArg BitVec.toNat hc; rw [hsh] at this; simp at this; omega
    refine h86 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, hn8,
      by simp only [Tactic.rf]; simp; omega, .inl h0, hsl1, hF1, hret1_15, hc1⟩ hbl1 hnb (.inl h0) ?_
    unfold NB c86 stBase
    omega
  · rw [hsh]; omega
  -- `alloc`'s `Fits`: the blocks' kappas' block
  · unfold allocBudget
    simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]
    rw [hsh]
    omega
  · have hF2 : env.Frame top Tactic.F m m2 := hF1.trans hret2_14 (by rw [e128]; omega) fun b hb => hb.elim
    have hsl2 : Slots m2 top ret regs := slots_keep (by omega)
      (fun a h1 h2 => keep2_1 a (BitVec.le_def.2 (by rw [e128]; omega))) hsl1
    have hnm2 := hret2_14.1
    have hbl2 := bl_frame hret2_14 (hB.imp id fun ⟨_, _, h⟩ => h) (fun _ h => h.elim) hbl1
    have hN2 : NB env m (c86 regs) m2 := by
      have h19 := hret2_19
      unfold allocBudget at h19
      simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at h19
      rw [hsh] at h19
      unfold NB c86 stBase
      omega
    rw [hsh] at hret2_18
    refine h86 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, hn8, rfl, ?_, hsl2, hF2, hret2_15,
      hret2_20.trans hc1⟩ hbl2 hnb ?_ hN2
    · simp only [Tactic.rf]
      exact hB.imp_right fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by omega, by omega, hret2_17, by omega⟩
    · simp only [Tactic.rf]
      exact hB.imp_right fun ⟨_, _, h3⟩ => by omega
  -- the capacity check does not fail
  · exact hc (no_ovf (by omega))

/-- `PreB` at the heap end `hE = NEXT + stBudget`: the result's slot `Owned`, so `Placed`; `BufT` reads `NEXT`
    only. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + stBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨ho, hw, ha, hb⟩, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  refine ⟨⟨ho, Multilinear.OwnSliceB.inWin_lower hw ho hlim hn hge, ha, hb⟩, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`stack`'s heap use**: `NEXT` at most `stBudget` bytes higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + stBudget regs m)
      (Spec.Whir.SretOut 32) :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.StackB

/-- info: 'Rv64mc.Proof.Layout.StackB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.StackB.total
