/-
  Rv64mc.Proof.Keccak.InstanceWeightsB

  `instance_weights(s) -> Vec<E>` never aborts where the heap at entry holds its budget (`specB`, `iwBudget`): the
  weights' block of `256` bytes and `alloc`'s rounding, and what `reserve`'s stated budget charges at the header
  `(16, q, 0)` with `16` more (`ReserveB.reserveBudget`, though `reserve` finds the room). `alloc`'s null check
  (`handle_error`) is refuted from `AllocPost`; the bit-filtered sum is taken with no abort
  (`ESumEmbedBitsB.SumSafeB`: its range `0..24`, `powers`' length, and its objects on the stack).

  The proof is `InstanceWeightsT.total`'s. The powers' loop (`InstanceWeightsT.loopA`, reused) allocates nothing; it
  runs at `env.lowerHeap N` for `N` the entry's `NEXT`, so the frame it returns bounds `NEXT` by `N` (`memOk_raise`),
  which `alloc`'s and `reserve`'s `Fits` need (`midB`, `InstanceWeightsT.mid` with `alloc` through its heap use and
  `reserve` through `ReserveSpecB`). The weights' loop (`loopBB`) is `InstanceWeightsT.loopB` over the sum's
  contract with no abort; the exit (`fin_ok`) is reused.

  ## Main definitions

  * `iwBudget`, `PreB`, `specB`

  ## Main results

  * `memOk_raise`, `memOk_lower`, `midB`, `loopBB`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Keccak.InstanceWeightsT
import Rv64mc.Proof.Field.ESumEmbedBitsB
import Rv64mc.Proof.Runtime.ReserveB
import Rv64mc.Proof.Runtime.AllocB

namespace Rv64mc.Proof.Keccak.InstanceWeightsB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le MemOk)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.ReserveB (ReserveSpecB reserveBudget)
open Rv64mc.Proof.Keccak.InstanceWeightsT
open Rv64mc.Gen.Verifier.Keccak.InstanceWeights (Link tmpl d_c64_a72ced70_words)

/-- `instance_weights`' budget: the weights' block (`256` bytes and `7` of rounding) and `reserve`'s stated budget at
    the header `(16, q, 0)` with `16` more, `(2 * 16 + 0 + 16 + 8) * 16 + 7`. -/
def iwBudget : Nat := 263 + 903

/-- The precondition with no abort: `PreT` and `Fits`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env (fun _ _ => iwBudget) regs m

/-- **`instance_weights` with no abort.** -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) Spec.Keccak.InstanceWeights.Out

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## The frame at a lower heap end -/

/-- `MemOk` at a lower heap end holds at `env`, with `NEXT` below that end. -/
theorem memOk_raise {env : Env} {H top : Word} {out : Word → Prop} {cs vs : List Word} {m M : MachineState}
    (h : MemOk (env.lowerHeap H) top out cs vs m M) : MemOk env top out cs vs m M ∧ (env.next M).toNat ≤ H.toNat := by
  obtain ⟨hF, hc, hs, hv⟩ := h
  have hle : (env.next M).toNat ≤ (env.lowerHeap H).heapEnd.toNat := hF.2.1
  have := env.lowerHeap_heapEnd_le H
  refine ⟨⟨⟨hF.1, by omega, hF.2.2⟩, hc, hs, hv⟩, ?_⟩
  change (env.next M).toNat ≤ (if H.toNat ≤ env.heapEnd.toNat then H else env.heapEnd).toNat at hle
  split at hle
  · exact hle
  · omega

/-- `MemOk` at `env` holds at a lower heap end above `NEXT`. -/
theorem memOk_lower {env : Env} {H top : Word} {out : Word → Prop} {cs vs : List Word} {m M : MachineState}
    (h : MemOk env top out cs vs m M) (hle : (env.next M).toNat ≤ H.toNat) :
    MemOk (env.lowerHeap H) top out cs vs m M := by
  obtain ⟨hF, hc, hs, hv⟩ := h
  refine ⟨⟨hF.1, ?_, hF.2.2⟩, hc, hs, hv⟩
  show (env.next M).toNat ≤ (if H.toNat ≤ env.heapEnd.toNat then H else env.heapEnd).toNat
  have := hF.2.1
  split <;> omega

/-! ## The parts -/

set_option rv_sym.heap true in
/-- **After the powers with no stop**: `InstanceWeightsT.mid`, `alloc` through its heap use and `reserve` through
    `ReserveSpecB`, both fitting where the heap holds `iwBudget` after the powers. -/
theorem midB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needH needR : Nat} (hnA : 528 + needA ≤ need) (hnH : 528 + needH ≤ need) (hnR : 528 + needR ≤ need)
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH) (hres : ReserveSpecB env 8 16 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hb : ∀ q R M, BInv env ret top regs m (L.d_c64_a72ced70.hi + L.d_c64_a72ced70.lo) q 16 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 196, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, MInv env ret top regs m R M → (env.next M).toNat + iwBudget ≤ env.heapEnd.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 148, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hfit
  have hlay := env.layout
  obtain ⟨-, -, -, hM⟩ := id hI
  have hlim : env.stackLimit.toNat + 528 ≤ top.toNat := by omega
  rv_introT hI
  rv_symT hp stop [196] with [hL, hlim] using [hac, hhe, hres]
  -- `alloc`'s `Fits`, then `reserve`'s: the header `(16, q, 0)` and `16` more, `NEXT` past the block
  all_goals try (simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat]; unfold iwBudget at hfit; omega)
  all_goals try (unfold Fits reserveBudget
                 have h19 := hret1_19
                 simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
                   BitVec.toNat_ofNat] at h19
                 rw [Env.next_setMem_stack (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
                   Env.next_setMem_stack (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
                   Env.next_setMem_stack (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
                 obtain ⟨-, -, bC, -, bL⟩ := hdr top (((m1.setMem (top + 18446744073709551480#64) 16#64).setMem
                   (top + 18446744073709551488#64) (r1 .x10)).setMem (top + 18446744073709551496#64) 0#64)
                 simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bC, bL,
                   (hdr_stores hlim).1, (hdr_stores hlim).2.2.1, BitVec.toNat_ofNat]
                 unfold iwBudget at hfit
                 omega)
  all_goals
    obtain ⟨bc, bp, -, -, -⟩ := hdr top M
    have hn1 := hret1_14.1
    have hn1' := hret1_14.2.1
    have hhe := hW.heapEnd_le
    have hge := hW.next_ge
    have hnM := hM.next_le
    have h18 := hret1_18
    simp only [BitVec.toNat_ofNat] at h18
  -- `reserve(16)`'s precondition
  iterate 4
    simp only [bc, bp, (hdr_stores hlim).1, (hdr_stores hlim).2.1]
    rotate_left
  rotate_left
  · exact .inr (by unfold Env.Live; rw [(hdr_stores hlim).2.2.2, show (16#64).toNat = 16 from rfl]; omega)
  · decide
  · exact .inr ⟨by omega, by
      unfold Env.Live; rw [(hdr_stores hlim).2.2.2, show (16#64).toNat = 16 from rfl]; omega, hret1_17⟩
  · decide
  -- the weights' loop head
  · obtain ⟨hM1, -⟩ := call_ok hlim hM hret1_14 keep1_1 hret1_20 hret1_15
    have hM2 : Mem env ret top regs m (((m1.setMem (top + 18446744073709551480#64) 16#64).setMem
        (top + 18446744073709551488#64) (r1 .x10)).setMem (top + 18446744073709551496#64) 0#64) :=
      (slot_ok hlim (slot_ok hlim (slot_ok hlim hM1 (by tn) (by tn) _).1 (by tn) (by tn) _).1 (by tn) (by tn) _).1
    obtain ⟨hM3, hn3, g480, g488, g496⟩ := res_ok (n := 16) hlim hM2 hret3_14
      (fun a ha => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bc, bp] at ha
        exact ha) keep3_1 hret3_26 hret3_15 hret3_16 hret3_17
      (by rw [(hdr_stores hlim).1, (hdr_stores hlim).2.2.1]; decide)
    rw [(hdr_stores hlim).1] at g480
    rw [(hdr_stores hlim).2.1] at g488
    rw [(hdr_stores hlim).2.2.1] at g496
    rw [(hdr_stores hlim).2.2.2] at hn3
    rw [g496, g488]
    have hz : 0#64 <<< 4 + r1 .x10 = r1 .x10 := by rw [BitVec.zero_shiftLeft, BitVec.zero_add]
    refine hb (r1 .x10) _ _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, by simp only [Tactic.rf], ?_, ?_, rfl, rfl,
      by omega, Nat.le_refl _, g480, g488, ⟨by omega, by omega, by omega, hret1_17⟩, hM3⟩
    all_goals simp only [Tactic.rf, hz]
    · rw [toNat_add_ofNat (by omega)]
    · rw [toNat_add_ofNat (by omega)]

set_option rv_sym.heap true in
/-- **The weights' loop with no stop**: `InstanceWeightsT.loopB` over the sum's contract with no abort (its range
    `0..24`, the iterator, `e` and `powers` on the stack), from its head: the next entry `e` of the table stored at `top - 108`, the iterator over
    its bits built at `top - 104`, their sum (`E::sum`) stored in the block; back to the head, or on to the exit;
    one weight fewer left. -/
theorem loopBB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd : DataRef.InData env [(L.d_c64_a72ced70, d_c64_a72ced70_words)])
    {need needS : Nat} (hnS : 528 + needS ≤ need)
    (hsum : Field.ESumEmbedBitsB.SumSafeB env p L.sumMapFilterRangeUsizeInHbf23f0ea.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m) {q : Word}
    (hfin : ∀ R M, FInv env ret top regs m q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 224, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, BInv env ret top regs m (L.d_c64_a72ced70.hi + L.d_c64_a72ced70.lo) q j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 196, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (BInv env ret top regs m (L.d_c64_a72ced70.hi + L.d_c64_a72ced70.lo) q)
    fun j R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨-, -, -, -, -, h19, h20, h21, -, -, hj1, hj16, h480, h488, hB, hM⟩ := id hI
  have hlim : env.stackLimit.toNat + 528 ≤ top.toNat := by omega
  have ht := tbl_win hW hd (x := R .x19) (k := 16 - j) (by omega) (by omega)
  rv_introT hI
  rv_symT hp stop [196, 224] with [hL, hlim] using [hsum]
  · exact ht.1
  all_goals
    simp only [w32 hal] at *
    obtain ⟨hMX, nX, rdX⟩ := iter_ok hlim hM (replaceWord32 (M.getMem (top + 18446744073709551504#64))
      (byteOffset (top + 18446744073709551508#64) / 4) (BitVec.truncate 32 ((UnOp.sext Width.b4).eval
        (BitVec.zeroExtend 64 (M.getWord32 (R .x19)))))) (top + 18446744073709551508#64) 0#64 24#64
      (top + 18446744073709551096#64)
  · exact hMX.2.2.1
  · rw [Tactic.next_setMem (Tactic.next_ne_of_stack (by tn))]; exact hM.1.2.1
  · rw [nX]; exact hM.next_le
  all_goals
    obtain ⟨hM1, hn1, rd1⟩ := call_ok hlim hMX hret1_14 keep1_1 hret1_16 hret1_15
    rw [nX] at hn1
    have hhe := hW.heapEnd_le
    have hnM := hM.1.2.1
    obtain ⟨b1, b2, b3, b4⟩ := id hB
    have e8 : (R .x20 + 18446744073709551608#64).toNat = (R .x20).toNat - 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨hM2, hB2, rd2⟩ := heap_ok (a := R .x20 + 18446744073709551608#64) hlim hM1
      (⟨b1, b2, by omega, b4⟩ : Buf env m q m1) (by omega) (by omega) (r1 .x10)
    obtain ⟨hM3, hB3, rd3⟩ := heap_ok (a := R .x20) hlim hM2 hB2 (by omega) (by omega) (r1 .x11)
    have r : ∀ o : Word, ∀ k, o.toNat + k = 2 ^ 64 → 112 < k → k ≤ 528 →
        ((m1.setMem (R .x20 + 18446744073709551608#64) (r1 .x10)).setMem (R .x20) (r1 .x11)).getMem (top + o) =
          M.getMem (top + o) := fun o k ho h1 h2 => by
      have e : (top + o).toNat = top.toNat - k := by rw [BitVec.toNat_add]; omega
      rw [rd3 _ (by omega), rd2 _ (by omega), rd1 _ (by omega), rdX o k ho h1 h2]
    have g480 := r 18446744073709551480#64 136 rfl (by omega) (by omega)
    have g488 := r 18446744073709551488#64 128 rfl (by omega) (by omega)
    rw [h480] at g480
    rw [h488] at g488
  -- back to the head
  · have hw := inWindow_iff.1 ht.1
    have hj2 : 2 ≤ j := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by omega)]; omega))
    refine ih (j - 1) _ _ (by omega) ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_, ?_, ?_, rfl, rfl, by omega,
      by omega, g480, g488, hB3, hM3⟩
    all_goals simp only [Tactic.rf]
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · exact h21
  -- the weights done
  · exact hfin _ _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, g480, g488, hB3, hM3⟩

set_option rv_sym.heap true in
/-- **`instance_weights` with no abort**: the prologue, `powers` set to `[1, 0, ..., 0]`, the powers' loop at the
    heap end `NEXT`, the weights' block and the weights' loop. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd : DataRef.InData env [(L.d_c64_a72ced70, d_c64_a72ced70_words)])
    {need needU needA needH needR needS : Nat} (hnU : 528 + needU ≤ need) (hnA : 528 + needA ≤ need)
    (hnH : 528 + needH ≤ need) (hnR : 528 + needR ≤ need) (hnS : 528 + needS ≤ need)
    (hmul : ∀ hE, Field.EMulT.specT (env.lowerHeap hE) p L.mul.idx needU)
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH) (hres : ReserveSpecB env 8 16 p L.reserve.idx needR)
    (hsum : Field.ESumEmbedBitsB.SumSafeB env p L.sumMapFilterRangeUsizeInHbf23f0ea.idx needS) :
    specB env p i need := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 528 ≤ top.toNat)]
  have hfin := fin_ok env p i L hp (by omega : 528 ≤ need) hk hpre_3 hpre_11 hpre_12 hpre_6 hpre_7
    (hpre_2 ▸ ⟨hpre_8, hpre_9⟩)
  have hf : (env.next m).toNat + iwBudget ≤ env.heapEnd.toNat := hpre_10
  have hm := midB env p i L hp hL hnA hnH hnR hac hhe hres hstop hpre_3 hpre_11 hpre_12
    fun q => loopBB env p i L hp hL hd hnS hsum hpre_3 hpre_11 hpre_12 (hfin q) 16
  have ha := loopA (env.lowerHeap (env.next m)) p i L hp hL hnU (hmul _) hpre_3 hpre_11 (hpre_12.lowerHeap _)
    fun R M h => hm R M ⟨h.1, h.2.1, h.2.2.1, (memOk_raise h.2.2.2).1⟩
      (by have := (memOk_raise h.2.2.2).2; omega)
  clear hfin hm
  rv_symT hp stop [128] with [hL, (by omega : env.stackLimit.toNat + 528 ≤ top.toNat)]
  refine ha 23 _ _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, ?_, rfl, by omega, by omega, memOk_lower ⟨?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ ?_⟩
  all_goals try rv_closeT
  simp only [Tactic.rf]
  tn

/-- `PreB` at the heap end `hE = NEXT + iwBudget`: the result's slot `Owned` (below `NEXT` or above the stack
    pointer), so `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + iwBudget = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hw, ha, ho⟩, hf⟩, -⟩, -⟩ := h
  have hf' : (env.next m).toNat + iwBudget ≤ env.heapEnd.toNat := hf
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨Runtime.WinB.InWin.lower hw ?_ hn hge, ha, ho⟩, ?_⟩
  · rcases ho.1 with h1 | h1
    · exact .inl h1
    · rw [ht] at h1
      exact .inr (show env.stackLimit.toNat ≤ (regs .x10).toNat by omega)
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`instance_weights`' heap use**: `NEXT` at most `iwBudget` higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + iwBudget)
      Spec.Keccak.InstanceWeights.Out :=
  HoldsT.within (Pre := PreB) (B := fun _ _ => iwBudget) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Keccak.InstanceWeightsB

/-- info: 'Rv64mc.Proof.Keccak.InstanceWeightsB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.InstanceWeightsB.total
