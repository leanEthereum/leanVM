/-
  Rv64mc.Proof.Whir.SubspaceRootsB

  `verifier::whir::subspace_roots(log_n)` never aborts where the heap at entry holds `srBudget` (`specB`):
  `SubspaceRootsT`'s contract with no stopping set under `PreB`. `roots = [1]` takes `15` bytes, the layer's `log_n`
  words `8 log_n + 7`, `reserve(log_n)` on the layer (it has the room) at most its stated `24 log_n + 71`
  (`srA = 32 log_n + 101` in all), and `roots`' growth `100 (log_n + 1)^2` (`SubspaceRootsB.Parts`). `Fits` bounds
  `log_n`'s bytes, so the size check passes; `alloc` under `Fits` never returns null, so neither `handle_error` nor
  `panic_nounwind_fmt` is reached.

  ## Main definitions

  * `srA`, `srBudget`, `PreB`, `specB`

  ## Main results

  * `midB`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Whir.SubspaceRootsB.Parts
import Rv64mc.Proof.Whir.DeriveConfigT
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Runtime.ReserveB

namespace Rv64mc.Proof.Whir.SubspaceRootsB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.ReserveB (reserveBudget ReserveSpecBW)
open Rv64mc.Proof.Whir.VecWordT (vecT_stores shl3 ovf)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Proof.Whir.SubspaceRootsT
open Rv64mc.Gen.Verifier.Whir.SubspaceRoots (Link tmpl)

/-- The heap besides `roots`' growth: `roots = [1]`, the layer, `reserve(log_n)`'s stated budget. -/
def srA (regs : Reg → Word) : Nat := 32 * (regs .x11).toNat + 101

/-- `subspace_roots`' heap. -/
def srBudget (regs : Reg → Word) (_m : MachineState) : Nat := srTotal (srA regs) regs

/-- The precondition with no abort: `PreT`, `Fits`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env srBudget regs m

/-- **`subspace_roots` with no abort.** -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) (SretOut Layouts.Vec.byteSize)

/-- The size check passes for a count below `2^32`. -/
theorem ovf_ok {x : Word} (h : x.toNat < 2 ^ 32) :
    BinOp.ult.eval 0#64 (x >>> 61) ||| BinOp.ult.eval 9223372036854775800#64 (x <<< 3) = 0#64 := by
  have e1 : (0#64).ult (x >>> 61) = false := by
    simp only [BitVec.ult, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, decide_eq_false_iff_not]
    simp; omega
  have e2 : (9223372036854775800#64).ult (x <<< 3) = false := by
    simp only [BitVec.ult, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, decide_eq_false_iff_not]
    rw [Nat.mod_eq_of_lt (by omega)]; simp; omega
  simp only [BinOp.eval, e1, e2]
  decide

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- One of `reserve`'s preconditions on the layer's header (`log_n` words at `p`, `Lay` unless none). -/
local macro "rpre" : tactic => `(tactic| (
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bc, bp, h488]
    first
      | exact hn63
      | rcases hLay with h0 | ⟨l1, l2, l3, l4⟩
        · exact .inl h0
        · first
            | exact .inr (by unfold Env.Live; omega)
            | exact .inr ⟨l2, by unfold Env.Live; omega, l4⟩))

set_option rv_sym.heap true in
/-- **After the allocations, with no abort** (instruction 54): `mid`, `reserve` with its heap use. -/
theorem midB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 192 + needR ≤ need) (hres : ReserveSpecBW env 8 8 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hfit : (env.next m).toNat + srBudget regs m ≤ env.heapEnd.toNat)
    (hfin : ∀ R M, FinInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 278, ret, top⟩ :: rest, R, M⟩)
    (hfill : ∀ lp j R M, FInv env ret top regs m lp j R M ∧ NxR env m top (srA regs) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 134, ret, top⟩ :: rest, R, M⟩)
    (hout : ∀ lp R M, OInv env ret top regs m lp (regs .x11).toNat R M → NxR env m top (srA regs) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, MInv env ret top regs m R M → (env.next M).toNat ≤ (env.next m).toNat + 8 * (regs .x11).toNat + 30 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 108, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hN
  have hlay := env.layout
  obtain ⟨-, -, -, -, h424, h488, h504, h480, hn63, hLay, hM, hB⟩ := id hI
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := id hB
  have hnM := hM.1.2.1
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  obtain ⟨bc, bp, bC, bP, bL⟩ := hdrL top M
  rv_introT hI
  rv_symT hp stop [134, 184, 278] with [hL, hlim] using [hres]
  -- `reserve(0)`'s precondition (the layer's header, empty)
  iterate 4 rpre
  · unfold Fits reserveBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bC, bL, h488, h504]
    have hf : (env.next m).toNat + srBudget regs m ≤ env.heapEnd.toNat := hfit
    unfold srBudget srTotal srA at hf
    simp only [BitVec.toNat_ofNat]
    omega
  -- `log_n = 0`: the exit
  · have h0 : (regs .x11).toNat = 0 := by have := congrArg BitVec.toNat hc; simpa using this
    obtain ⟨hM1, hB1, -, rd1⟩ := res_ok hlim hM hB hret1_14 (fun a ha => by
      simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bc, bp] at ha
      exact ha) keep1_1 hret1_27 hret1_15
    refine hfin _ _ ⟨rfl, ?_, ?_, hM1, hB1⟩
    · rw [rd1 18446744073709551424#64 (by tn) (by tn) (by tn)]; exact h424
    · rw [rd1 18446744073709551480#64 (by tn) (by tn) (by tn), h480, h0]; rfl
  -- `reserve(log_n)`'s precondition
  iterate 4 rpre
  · unfold Fits reserveBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bC, bL, h488, h504]
    have hf : (env.next m).toNat + srBudget regs m ≤ env.heapEnd.toNat := hfit
    unfold srBudget srTotal srA at hf
    simp only [BitVec.toNat_ofNat]
    omega
  all_goals
    obtain ⟨hM2, hB2, hn2, rd2⟩ := res_ok hlim hM hB hret2_14 (fun a ha => by
      simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bc, bp] at ha
      exact ha) keep2_1 hret2_27 hret2_15
    have hn0 : (regs .x11).toNat ≠ 0 := fun h => hc_1 (BitVec.eq_of_toNat_eq (by simpa using h))
    obtain ⟨l1, l2, l3, l4⟩ := hLay.resolve_left hn0
    have h496 : m2.getMem (top + 18446744073709551496#64) = M.getMem (top + 18446744073709551496#64) := by
      have := (hret2_17 (by rw [bC, bL, h488, h504]; simp)).2
      rwa [(hdrL top m2).2.2.2.1, bP] at this
    have g504 : m2.getMem (top + 18446744073709551504#64) = 0#64 := by
      rw [rd2 18446744073709551504#64 (by tn) (by tn) (by tn)]; exact h504
    have hnm2 := hM2.1.2.1
    have hL2 : Lay env m (regs .x11).toNat (m2.getMem (top + 18446744073709551496#64)) m2 :=
      ⟨by rw [h496]; exact l1, by rw [h496]; exact l2, by rw [h496]; omega, by rw [h496]; exact l4⟩
    have hN2 : (env.next m2).toNat ≤ (env.next m).toNat + srA regs + 100 * (1 * 1) := by
      have h := hret2_26
      unfold reserveBudget at h
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bC, bL, h488, h504,
        BitVec.toNat_ofNat] at h
      unfold srA
      omega
    have g480 : m2.getMem (top + 18446744073709551480#64) = 1#64 := by
      rw [rd2 18446744073709551480#64 (by tn) (by tn) (by tn)]; exact h480
  -- `log_n = 1`: the last word `1 << 1` stored, on to the passes' head
  · rw [h496, g504, BitVec.zero_shiftLeft, BitVec.add_zero]; exact hW.heapObj l2 (by omega)
  · rw [h496, g504, BitVec.zero_shiftLeft, BitVec.add_zero]; exact l4
  · have h1 : (regs .x11).toNat = 1 := by have := congrArg BitVec.toNat hc; simpa using this
    have hlp : (m2.getMem (top + 18446744073709551496#64) + m2.getMem (top + 18446744073709551504#64) <<< 3) =
        m2.getMem (top + 18446744073709551496#64) := by rw [g504, BitVec.zero_shiftLeft, BitVec.add_zero]
    rw [hlp]
    obtain ⟨hM3, hB3, hn3, rd3⟩ := heap_ok hlim hM2 hB2 (a := m2.getMem (top + 18446744073709551496#64))
      (by rw [h496]; omega) (by rw [h496]; omega) (1#64 <<< (regs .x11 &&& 63#64).toNat)
    obtain ⟨hM4, hn4⟩ := hM3.slot (a := top + 18446744073709551432#64)
      (v := m2.getMem (top + 18446744073709551496#64) + 8#64) hlim (by tn) (by tn)
    have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by tn
    have hB4 := hB3.keep (X := (m2.setMem (m2.getMem (top + 18446744073709551496#64))
      (1#64 <<< (regs .x11 &&& 63#64).toNat)).setMem (top + 18446744073709551432#64)
        (m2.getMem (top + 18446744073709551496#64) + 8#64)) (by rw [hn4]) (by omega) fun a h1 h2 =>
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
    have rd : ∀ c : Word, c ≠ 18446744073709551432#64 → ∀ q, c.toNat + q = 2 ^ 64 → q ≤ 192 → q ≠ 128 →
        q ≠ 120 → ((m2.setMem (m2.getMem (top + 18446744073709551496#64))
          (1#64 <<< (regs .x11 &&& 63#64).toNat)).setMem (top + 18446744073709551432#64)
            (m2.getMem (top + 18446744073709551496#64) + 8#64)).getMem (top + c) = M.getMem (top + c) :=
      fun c hc' q hq hq1 hq2 hq3 => by
        have e : (top + c).toNat = top.toNat - q := by rw [BitVec.toNat_add]; omega
        rw [MachineState.getMem_setMem_ne (ne_off hc'), rd3 c (by omega), rd2 c (by omega) (by omega) (by omega)]
    refine hout (m2.getMem (top + 18446744073709551496#64)) _ _ ⟨rfl, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, by omega, ?_,
      ?_, hn63, hL2.mono (by rw [hn4, hn3]), hM4, hB4⟩ ?_
    all_goals try simp only [Tactic.rf]
    · rw [rd _ (by decide) 144 rfl (by omega) (by omega) (by omega)]
    · rw [rd _ (by decide) 136 rfl (by omega) (by omega) (by omega), h480]
    · rw [g504, h1]; rfl
    · rw [g504, h1]; rfl
    · rw [h1]; rfl
    · rw [rd _ (by decide) 136 rfl (by omega) (by omega) (by omega), h480, h1]; rfl
    · rw [MachineState.getMem_setMem_eq]
    · rw [rd _ (by decide) 192 rfl (by omega) (by omega) (by omega)]; exact h424
    · unfold NxR rlen
      rw [hn4, hn3, MachineState.getMem_setMem_ne (ne_off (by decide)), rd3 18446744073709551480#64 (by tn), g480]
      exact hN2
  -- `log_n ≥ 2`: the fill loop
  · have h1 : (regs .x11).toNat ≠ 1 := fun h => hc (BitVec.eq_of_toNat_eq (by simpa using h))
    refine hfill (m2.getMem (top + 18446744073709551496#64)) ((regs .x11).toNat - 1) _ _ ⟨⟨rfl, rfl, rfl, ?_, rfl,
      ?_, ?_, by omega, ?_, ?_, ?_, ?_, hn63, hL2, hM2, hB2⟩, ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [rd2 18446744073709551472#64 (by tn) (by tn) (by tn)]
    · simp only [BitVec.toNat_ofNat]; omega
    · simp only [BitVec.toNat_ofNat]; omega
    · rw [g504, BitVec.zero_shiftLeft, BitVec.add_zero]; simp only [BitVec.toNat_ofNat]
    · rw [g504, BitVec.zero_add, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [rd2 18446744073709551480#64 (by tn) (by tn) (by tn)]; exact h480
    · rw [rd2 18446744073709551424#64 (by tn) (by tn) (by tn)]; exact h424
    · unfold NxR rlen
      rw [g480]
      exact hN2

set_option rv_sym.heap true in
/-- **`subspace_roots` never aborts where the heap holds `srBudget`**, with 192 bytes of stack beyond its
    callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR needA needH needB needS needD needM needG needP : Nat} (hnR : 192 + needR ≤ need)
    (hnA : 192 + needA ≤ need) (hnH : 192 + needH ≤ need) (hnB : 192 + needB ≤ need) (hnS : 192 + needS ≤ need)
    (hnD : 192 + needD ≤ need) (hnM : 192 + needM ≤ need) (hnG : 192 + needG ≤ need) (hnP : 192 + needP ≤ need)
    (hres : ReserveSpecBW env 8 8 p L.reserve.idx needR)
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH) (hbm : ZeroB env p L.baseMul.idx needB Spec.Field.BaseMul.Post)
    (hsp : ZeroB env p L.spread.idx needS Spec.Field.Spread.Post)
    (hrd : ZeroB env p L.reduce.idx needD Spec.Field.Reduce.Post)
    (hmm : MoveB env p L.memmove.idx needM) (hgo : GrowB env p L.growOne.idx needG)
    (hpn : Aborts env p L.panicNounwindFmt.idx needP) :
    specB env p i need := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 192 ≤ top.toNat)]
  have hfin := fin_ok env p i L hp (by omega) hk hpre_3 hpre_11 hpre_12 hpre_6 hpre_7 (hpre_2 ▸ ⟨hpre_8, hpre_9⟩)
  have hft : (env.next m).toNat + srTotal (srA regs) regs ≤ env.heapEnd.toNat := hpre_10
  have hout := fun lp => outerB env p i L hp (by omega) hpre_3 hpre_11 hpre_12 (lp := lp) (A := srA regs) fun k hl =>
    innerB env p i L hp hL hnB hnS hnD hbm hsp hrd hpre_3 hpre_11 hpre_12
      (remB env p i L hp hL hnM hnG hmm hgo hpre_3 hpre_11 hpre_12 hft
        (pushB env p i L hp (by omega) hpre_3 hpre_11 hpre_12 hfin hl))
  have hmid := midB env p i L hp hL hnR hres hpre_3 hpre_11 hpre_12 hpre_10 hfin
    (fun lp => fillB env p i L hp (by omega) hpre_3 hpre_11 hpre_12 fun R M h n => hout lp _ R M ⟨h, n⟩)
    fun lp R M h n => hout lp _ R M ⟨h, n⟩
  clear hout
  clear hfin
  rv_symT hp stop [108] with [hL, (by omega : env.stackLimit.toNat + 192 ≤ top.toNat)] using [hal, hhe, hpn]
  -- `roots`' block fits
  · have hf : (env.next m).toNat + srBudget regs m ≤ env.heapEnd.toNat := hpre_10
    unfold srBudget srTotal srA at hf
    unfold allocBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, show (8#64 : Word).toNat = 8 from rfl]
    omega
  rotate_right
  -- `log_n`'s size check fails: refuted by `Fits`
  · have hf : (env.next m).toNat + srBudget regs m ≤ env.heapEnd.toNat := hpre_10
    unfold srBudget srTotal srA at hf
    have := hpre_12.heapEnd_le
    exact hc (ovf_ok (by omega))
  all_goals
    have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
    have hov := ovf hc_2
    have e8 := shl3 (x := regs .x11) (by omega)
    have hn1 := hret1_14.1
    have hn1' := hret1_14.2.1
    have hge := hpre_12.next_ge
    have hf : (env.next m).toNat + srBudget regs m ≤ env.heapEnd.toNat := hpre_10
    unfold srBudget srTotal srA at hf
    have hn19 := hret1_19
    unfold allocBudget at hn19
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, show (8#64 : Word).toNat = 8 from rfl] at hn19
    have hlay := env.layout
  -- `log_n = 0`
  · have h0 : (regs .x11).toNat = 0 := by have := congrArg BitVec.toNat hc; rw [e8] at this; simpa using this
    refine hmid _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, .inl h0, ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_
    all_goals try rv_closeT
    simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq, next_stk hlim]
    have h18 := hret1_18
    simp only [BitVec.toNat_ofNat] at h18
    rw [Tactic.next_setMem (Tactic.ne_of_toNat (by omega))]
    simp only [BitVec.toNat_ofNat]; omega
  · rw [e8]; omega
  · unfold allocBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e8]
    omega
  -- `log_n > 0`: the layer allocated
  · have hn3 := hret3_14.1
    have hn3' := hret3_14.2.1
    have hs3 := hret3_18
    rw [e8] at hs3
    refine hmid _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, .inr ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_
    all_goals try rv_closeT
    have le : ∀ c : Word, 2 ^ 64 - 192 ≤ c.toNat → top + 18446744073709551424#64 ≤ top + c := fun c hc =>
      Tactic.le_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]; have := c.isLt; omega)
    simp (disch := decide) only [getMem_setMem_off, next_stk hlim]
    rw [keep3_1 (top + 18446744073709551472#64) (le _ (by decide)),
      keep3_1 (top + 18446744073709551464#64) (le _ (by decide))]
    simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
    have h18 := hret1_18
    simp only [BitVec.toNat_ofNat] at h18 ⊢
    omega
    have h19 := hret3_19
    unfold allocBudget at h19
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e8] at h19
    omega

/-- `PreB` at the heap end `hE = NEXT + srBudget`: the slot `Owned` (below `NEXT` or above the stack pointer), so
    `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m) (hle : (env.next m).toNat + srBudget regs m = hE.toNat) :
    PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hw, ha, ho⟩, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨Runtime.WinB.InWin.lower hw ?_ hn hge, ha, ho⟩, ?_⟩
  · rcases ho.1 with h1 | h1
    · exact .inl h1
    · rw [ht] at h1
      exact .inr (show env.stackLimit.toNat ≤ (regs .x10).toNat by omega)
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`subspace_roots`' heap use**: `NEXT` at most `srBudget` higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + srBudget regs m)
      (SretOut Layouts.Vec.byteSize) :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Whir.SubspaceRootsB

/-- info: 'Rv64mc.Proof.Whir.SubspaceRootsB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.SubspaceRootsB.total
