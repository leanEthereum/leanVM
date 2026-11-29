/-
  Rv64mc.Proof.Whir.LanesOfB

  `verify_whir`'s closure `lanes_of(row)` (86) never aborts where the heap at entry holds `loBudget = 64 len + 142`
  (`specB`): `LanesOfT`'s contract with no stopping set under `PreB`. Above level `0` it tail-calls `ext_row`, whose
  `erBudget` (`64 (len / 2) + 142`) `loBudget` bounds. At level `0` the block of `len` elements of `16` bytes takes
  `16 len + 7` and its `reserve(len)` (the room is there) at most its stated `48 len + 135`; `Fits` bounds `len`
  below `2^59`, so the size check passes, and `alloc` under `Fits` never returns null. The entry and `res_ok` are
  restated with the callees' heap use; the copy loop and the exit allocate nothing and are `LanesOfT`'s.

  ## Main definitions

  * `loBudget`, `PreB`, `specB`

  ## Main results

  * `res_okB`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Whir.LanesOfT
import Rv64mc.Proof.Whir.ExtRowB

namespace Rv64mc.Proof.Whir.LanesOfB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.ReserveB (reserveBudget ReserveSpecBW)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Whir.ExtRowT (SliceW Hdr Keep shl4 shr1 hdr_words)
open Rv64mc.Proof.Whir.LanesOfT
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.Closure0 (Link tmpl)

/-- `lanes_of`'s heap: at level `0` the block of `len` elements (`a3` the words' length) and its `reserve`; above
    it `ext_row`'s, no more. -/
def loBudget (regs : Reg → Word) (_m : MachineState) : Nat := 64 * (regs .x13).toNat + 142

/-- The precondition with no abort: `PreT`, `Fits`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env loBudget regs m

/-- **`lanes_of` with no abort.** -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) (SretOut Layouts.Vec.byteSize)

/-- `ext_row` with no abort and its heap use (`BoolB2a.extRowW`). -/
def ExtW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (ExtRowB.PreB env)
    (fun regs m r' m' => ExtRowT.PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + ExtRowB.erBudget regs m)
    (SretOut Layouts.Vec.byteSize)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **`reserve(len)` with its heap use**, then the copy loop, or the exit when `row` is empty. -/
theorem res_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 64 + needR ≤ need) (hres : ReserveSpecBW env 8 16 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hfit : (env.next m).toNat + loBudget regs m ≤ env.heapEnd.toNat)
    (hloop : ∀ k R M, LInv env ret top regs m (regs .x13).toNat k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 122, ret, top⟩ :: rest, R, M⟩)
    (hfin : ∀ R M, FinInv env ret top regs m (regs .x13).toNat R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 134, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, RInv env ret top regs m R M →
      (M.getMem (top + 18446744073709551552#64)).toNat = (regs .x13).toNat →
      (env.next M).toNat ≤ (env.next m).toNat + (16 * (regs .x13).toNat + 7) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 92, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv hcap hN
  have hf : (env.next m).toNat + loBudget regs m ≤ env.heapEnd.toNat := hfit
  unfold loBudget at hf
  obtain ⟨-, -, -, -, -, -, hK, hH, hS, h59⟩ := id hinv
  have hV := hH.vecT (by omega) hW.top_le hal
  rv_introT hinv
  rv_symT hp stop [122, 134] with [hL, (by omega : env.stackLimit.toNat + 64 ≤ top.toNat)] using [hres]
  -- `reserve(len)`'s bound and `Fits`: the capacity is `len`, the length `0`
  all_goals
    have hl0 : (M.getMem (top + 18446744073709551568#64)).toNat = 0 := by rw [hH.2.2.2.2.2.2.2.2]; rfl
  · unfold reserveBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, vecCap, vecLen, (hdr_words top).2.2.1,
      (hdr_words top).2.2.2.1, hcap, hl0]
    omega
  all_goals
    have hlay := env.layout
    have hsp : (top + 18446744073709551552#64).toNat = top.toNat - 64 := by tn
    have hH1 := hH.reserve (by rw [hsp]; omega) (by rw [hsp]; omega)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hret1_14 hret1_27 hret1_15
      ⟨hret1_16, hret1_17, hret1_18⟩
    have hz : m1.getMem (top + 18446744073709551568#64) = 0#64 := hH1.2.2.2.2.2.2.2.2
  -- `row` empty: the exit
  · refine hfin _ _ ⟨by rv_closeT, by rv_closeT, ?_, rfl, h59, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hH1⟩
    simp only [Tactic.rf, hz, hc]; rfl
  -- the copy loop
  · have hn0 : (regs .x13).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    obtain ⟨wl, ww, wa⟩ := hS.resolve_left hn0
    have hw := ww.lt
    have hw2 : (regs .x12).toNat + 8 * (regs .x13).toNat ≤ 0xc0000000 := by
      unfold InWin at ww; rcases ww with h | h <;> omega
    have s3 : (regs .x13 <<< 3).toNat = 8 * (regs .x13).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have s8 : (regs .x13 <<< 3 + 18446744073709551608#64).toNat = 8 * (regs .x13).toNat - 8 := by
      rw [BitVec.toNat_add, s3, BitVec.toNat_ofNat]; omega
    refine hloop _ _ _ ⟨by rv_closeT, by rv_closeT, ?_, ?_, rfl, ?_, by omega, Nat.le_refl _, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hH1, wl, ww, wa⟩
    all_goals simp only [Tactic.rf, hz]
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ushiftRight, s8, Nat.shiftRight_eq_div_pow]
      simp only [BitVec.toNat_ofNat]
      omega
    · rw [BitVec.toNat_add, s8]; omega
    · have hcap1 := hH1.2.2.2.2.2.2.1
      obtain ⟨-, hql, -⟩ := hH1.2.2.2.2.1.resolve_left (by omega)
      have hnx1 := hH1.1.2.1
      unfold Env.Live at hql
      rw [show (0#64 : Word) <<< 4 = 0#64 from rfl, BitVec.zero_add, toNat_add_ofNat (by omega)]

set_option rv_sym.heap true in
/-- **`lanes_of` never aborts where the heap holds `loBudget`**: `ext_row` above level `0` under its `Fits`; else
    the block of `len` elements under `Fits`, the header, then `reserve` with its heap use and the copy. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE needR needA needH : Nat} (hnE : needE ≤ need) (hnR : 64 + needR ≤ need) (hnA : 64 + needA ≤ need)
    (hnH : 64 + needH ≤ need) (hext : ExtW env p L.extRow.idx needE)
    (hres : ReserveSpecBW env 8 16 p L.reserve.idx needR)
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH) : specB env p i need := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 64 ≤ top.toNat)]
  have hres_ok := fun (h11 : regs .x11 = 0#64) =>
    have hfin := fin_ok env p i L hp hk hpre_3 (by omega) hpre_12 hpre_13 hpre_6 hpre_7 (hpre_2 ▸ ⟨hpre_8, hpre_9⟩) h11
      (n := (regs .x13).toNat)
    res_okB env p i L hp hL hnR hres hpre_3 hpre_12 hpre_13 hpre_11
      (loop env p i L hp hpre_3 (by omega) hpre_12 hpre_13 hfin) hfin
  have hf : (env.next m).toNat + loBudget regs m ≤ env.heapEnd.toNat := hpre_11
  unfold loBudget at hf
  have hhe' := hpre_13.heapEnd_le
  rv_symT hp stop [92] with [hL, (by omega : env.stackLimit.toNat + 64 ≤ top.toNat)] using [hext, hal, hhe]
  all_goals try
    have h59 : (regs .x13).toNat < 2 ^ 59 := by
      have := congrArg BitVec.toNat hc_2
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
      simp only [BitVec.toNat_ofNat] at this
      omega
  -- `row` empty: the header `(0, 8, 0)`
  · refine hres_ok hc_1 _ _ ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hpre_10, h59⟩ ?_ ?_
    all_goals rv_closeT
    exact .inl rfl
  · rw [shl4 (by omega)]; omega
  · unfold allocBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [shl4 (by omega)]; omega
  -- the header `(len, ptr, 0)`, `ptr` from `alloc`
  · refine hres_ok hc_1 _ _ ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hpre_10, h59⟩ ?_ ?_
    all_goals rv_closeT
    · refine .inr ⟨by have := hpre_13.next_ge; omega, ?_, hret1_17⟩
      unfold Env.Live
      repeat (rw [Env.next_setMem_stack]; rotate_left; tn)
      rw [shl4 (by omega)] at hret1_18; omega
    · exact .inr hret1_16
    · have h19 := hret1_19
      unfold allocBudget at h19
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h19
      rw [shl4 (by omega)] at h19
      omega
  -- `len ≥ 2^59`: refuted by `Fits`
  · exfalso
    apply hc
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat]
    have := env.heapEnd.isLt
    omega
  -- `ext_row` under its `Fits`
  · have h : (env.next m).toNat + loBudget regs m ≤ env.heapEnd.toNat := hpre_11
    unfold loBudget at h
    unfold ExtRowB.erBudget
    simp only [Tactic.rf]
    omega
  -- `ext_row`'s result
  · have := hret4_21
    simp only [vecLen, vecCap, Layouts.Vec.len, Layouts.Vec.cap, BitVec.add_zero] at this
    exact this
  · simp only [hc, ↓reduceIte]; exact hret4_22
  · simpa only [vecCap, vecPtr, Layouts.Vec.cap, Layouts.Vec.ptr, BitVec.add_zero] using hret4_23

/-- `PreB` at the heap end `hE = NEXT + loBudget`: the slot `Owned`, so `Placed`; the words, unless none, live
    (`SliceW`), so below `NEXT`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m) (hle : (env.next m).toNat + loBudget regs m = hE.toNat) :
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

/-- **`lanes_of`'s heap use**: `NEXT` at most `loBudget` higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + loBudget regs m)
      (SretOut Layouts.Vec.byteSize) :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Whir.LanesOfB

/-- info: 'Rv64mc.Proof.Whir.LanesOfB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.LanesOfB.total
