/-
  Rv64mc.Proof.Whir.ExtRowB

  `verifier::whir::ext_row(words)` never aborts where the heap at entry holds `erBudget` (`specB`): `ExtRowT`'s
  contract with no stopping set under `PreB`. The result's block of `h = len / 2` elements of `16` bytes takes
  `16 h + 7`, its `reserve(h)` (the room is there) at most its stated `48 h + 135`. `Fits` bounds those bytes, so the
  size check passes, and `alloc` under `Fits` never returns null. The entry and `res_ok` are restated with the
  callees' heap use; the copy loop and the exit allocate nothing and are `ExtRowT`'s.

  ## Main definitions

  * `erBudget`, `PreB`, `specB`

  ## Main results

  * `res_okB`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Whir.ExtRowT
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Runtime.ReserveB
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Whir.ExtRowB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.ReserveB (reserveBudget ReserveSpecBW)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Whir.ExtRowT
open Rv64mc.Gen.Verifier.Whir.ExtRow (Link tmpl)

/-- `ext_row`'s heap: the block of `len / 2` elements of `16` bytes (`a2` the words' length) and its `reserve`. -/
def erBudget (regs : Reg → Word) (_m : MachineState) : Nat := 64 * ((regs .x12).toNat / 2) + 142

/-- The precondition with no abort: `PreT`, `Fits`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env erBudget regs m

/-- **`ext_row` with no abort.** -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) (SretOut Layouts.Vec.byteSize)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **`reserve(len / 2)` with its heap use**, then the copy loop, or the exit when there is no pair. -/
theorem res_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 64 + needR ≤ need) (hres : ReserveSpecBW env 8 16 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hfit : (env.next m).toNat + erBudget regs m ≤ env.heapEnd.toNat)
    (hloop : ∀ k R M, LInv env ret top regs m ((regs .x12).toNat / 2) k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 76, ret, top⟩ :: rest, R, M⟩)
    (hfin : ∀ R M, FinInv env ret top regs m ((regs .x12).toNat / 2) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 90, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, RInv env ret top regs m R M →
      (M.getMem (top + 18446744073709551552#64)).toNat = (regs .x12).toNat / 2 →
      (env.next M).toNat ≤ (env.next m).toNat + (16 * ((regs .x12).toNat / 2) + 7) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 50, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv hcap hN
  have hf : (env.next m).toNat + erBudget regs m ≤ env.heapEnd.toNat := hfit
  unfold erBudget at hf
  obtain ⟨-, -, -, -, -, hK, hH, hS⟩ := id hinv
  have hV := hH.vecT (by omega) hW.top_le hal
  rv_introT hinv
  rv_symT hp stop [76, 90] with [hL, (by omega : env.stackLimit.toNat + 64 ≤ top.toNat)] using [hres]
  -- `reserve(len / 2)`'s bound and `Fits`: the capacity is `len / 2`, the length `0`
  all_goals
    have hl0 : (M.getMem (top + 18446744073709551568#64)).toNat = 0 := by rw [hH.2.2.2.2.2.2.2.2]; rfl
    have hn2' := shr1 (regs .x12)
  · have := hW.heapEnd_le
    rw [hcap, hl0, hn2']; omega
  · unfold reserveBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, vecCap, vecLen, (hdr_words top).2.2.1,
      (hdr_words top).2.2.2.1, hcap, hl0, hn2']
    omega
  all_goals
    have hlay := env.layout
    have hsp : (top + 18446744073709551552#64).toNat = top.toNat - 64 := by tn
    have hH1 := hH.reserve (by rw [hsp]; omega) (by rw [hsp]; omega)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact shr1 _) hret1_14 hret1_27 hret1_15
      ⟨hret1_16, hret1_17, hret1_18⟩
    have hz : m1.getMem (top + 18446744073709551568#64) = 0#64 := hH1.2.2.2.2.2.2.2.2
    have hn2 := shr1 (regs .x12)
  -- no pair: the exit
  · refine hfin _ _ ⟨by rv_closeT, by rv_closeT, ?_, rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hH1⟩
    · simp only [Tactic.rf, hz]
      have := congrArg BitVec.toNat hc; rw [hn2] at this; simp only [BitVec.toNat_ofNat] at this; rw [this]
    · have := congrArg BitVec.toNat hc; rw [hn2] at this; simp only [BitVec.toNat_ofNat] at this; omega
  -- the copy loop
  · have hn0 : (regs .x12).toNat / 2 ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by rw [hn2, h]; rfl))
    obtain ⟨wl, ww, wa⟩ := hS.resolve_left (by omega)
    have hw := ww.lt
    have hw2 : (regs .x11).toNat + 8 * (regs .x12).toNat ≤ 0xc0000000 := by
      have := env.layout; unfold InWin at ww; rcases ww with h | h <;> omega
    refine hloop _ _ _ ⟨by rv_closeT, by rv_closeT, ?_, ?_, ?_, ?_, by omega, Nat.le_refl _, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hH1, wl, ww, wa⟩
    all_goals simp only [Tactic.rf, hz]
    · rw [BitVec.zero_add]; apply BitVec.eq_of_toNat_eq; rw [hn2, BitVec.toNat_ofNat]; omega
    · rw [toNat_add_ofNat (by omega)]
    · rw [BitVec.toNat_add, toNat_add_ofNat (by omega), shl4 (x := regs .x12 >>> 1) (by rw [hn2]; omega), hn2]; omega
    · have hcap1 := hH1.2.2.2.2.2.2.1
      obtain ⟨-, hql, -⟩ := hH1.2.2.2.2.1.resolve_left (by omega)
      have hnx1 := hH1.1.2.1
      unfold Env.Live at hql
      have hlay := env.layout
      rw [show (0#64 : Word) <<< 4 = 0#64 from rfl, BitVec.zero_add, toNat_add_ofNat (by omega)]

set_option rv_sym.heap true in
/-- **`ext_row` never aborts where the heap holds `erBudget`**: the block of `len / 2` elements under `Fits`, the
    header, then `reserve` with its heap use and the copy. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR needA needH : Nat} (hnR : 64 + needR ≤ need) (hnA : 64 + needA ≤ need) (hnH : 64 + needH ≤ need)
    (hres : ReserveSpecBW env 8 16 p L.reserve.idx needR)
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH) : specB env p i need := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 64 ≤ top.toNat)]
  have hfin := fin_ok env p i L hp hk hpre_3 (by omega) hpre_12 hpre_13 hpre_6 hpre_7 (hpre_2 ▸ ⟨hpre_8, hpre_9⟩)
    (n := (regs .x12).toNat / 2)
  have hres_ok := res_okB env p i L hp hL hnR hres hpre_3 hpre_12 hpre_13 hpre_11
    (loop env p i L hp hpre_3 (by omega) hpre_12 hpre_13 hfin) hfin
  have hf : (env.next m).toNat + erBudget regs m ≤ env.heapEnd.toNat := hpre_11
  unfold erBudget at hf
  have hhe' := hpre_13.heapEnd_le
  clear hfin
  have hl60 : (regs .x12).toNat = 0 ∨ (regs .x12).toNat < 2 ^ 60 := by
    rcases hpre_10 with h | ⟨h1, -, -⟩
    · exact .inl h
    · right; unfold Env.Live at h1; have := env.layout; have := hpre_13.top_le; omega
  have hn2 := shr1 (regs .x12)
  rv_symT hp stop [50] with [hL, (by omega : env.stackLimit.toNat + 64 ≤ top.toNat)] using [hal, hhe]
  · refine hres_ok _ _ ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hpre_10⟩ ?_ ?_
    all_goals rv_closeT
    exact .inl rfl
  · have hc' : (regs .x12).toNat / 2 ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by rw [hn2, h]; rfl))
    rw [shl4 (x := regs .x12 >>> 1) (by rw [hn2]; omega), hn2]; omega
  · have hc' : (regs .x12).toNat / 2 ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by rw [hn2, h]; rfl))
    unfold allocBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [shl4 (x := regs .x12 >>> 1) (by rw [hn2]; omega), hn2]; omega
  · refine hres_ok _ _ ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hpre_10⟩ ?_ ?_
    all_goals rv_closeT
    · have hc' : (regs .x12).toNat / 2 ≠ 0 := fun h => hc_1 (BitVec.eq_of_toNat_eq (by rw [hn2, h]; rfl))
      refine .inr ⟨by have := hpre_13.next_ge; omega, ?_, hret1_17⟩
      unfold Env.Live
      repeat (rw [Env.next_setMem_stack]; rotate_left; tn)
      rw [shl4 (x := regs .x12 >>> 1) (by rw [hn2]; omega)] at hret1_18; omega
    · exact .inr hret1_16
    · have hc' : (regs .x12).toNat / 2 ≠ 0 := fun h => hc_1 (BitVec.eq_of_toNat_eq (by rw [hn2, h]; rfl))
      have h19 := hret1_19
      unfold allocBudget at h19
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h19
      rw [shl4 (x := regs .x12 >>> 1) (by rw [hn2]; omega), hn2] at h19
      omega

/-- `PreB` at the heap end `hE = NEXT + erBudget`: the slot `Owned`, so `Placed`; the words, unless none, live
    (`SliceW`), so below `NEXT`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m) (hle : (env.next m).toNat + erBudget regs m = hE.toNat) :
    PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hw, ha, ho, hsl⟩, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨Runtime.WinB.InWin.lower hw ?_ hn hge, ha, ho, ?_⟩, ?_⟩
  · rcases ho.1 with h1 | h1
    · exact .inl h1
    · rw [ht] at h1
      exact .inr (show env.stackLimit.toNat ≤ (regs .x10).toNat by omega)
  · rcases hsl with h0 | ⟨hl, hw', ha'⟩
    · exact .inl h0
    · exact .inr ⟨hl, Runtime.WinB.InWin.lower hw' (.inl (by unfold Env.Live at hl; omega)) hn hge, ha'⟩
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`ext_row`'s heap use**: `NEXT` at most `erBudget` higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + erBudget regs m)
      (SretOut Layouts.Vec.byteSize) :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Whir.ExtRowB

/-- info: 'Rv64mc.Proof.Whir.ExtRowB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.ExtRowB.total
