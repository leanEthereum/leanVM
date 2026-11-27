/-
  Rv64mc.Proof.Multilinear.EqKernelT

  `verifier::multilinear::eq_kernel(point) -> Vec<E>` is total (`total`, of `specT`, `EqKernelT/Parts.lean`): from a
  result's slot owned, in a window, 8-byte aligned, and a point none or in a window and 8-byte aligned, it returns with
  the slot a vector of `E`s (`VecT`) of `1 << (len & 63)` elements, its buffer allocated since the entry, writing at
  most the slot besides its stack and what it allocates, or the run ends with `a0 = 2` where `from_elem`, the bounds
  checks or `Scaler::new` do. Safety only: the values (`Model.eqKernelRust`, `Spec/Multilinear/EqKernel.lean`) are
  owed.

  The code builds the vector (`from_elem`, the result's header at `sret`), stores `ONE` at its first element, then for
  each coordinate runs the outer loop (`EqKernelT/Loops.lean`'s `outer`) and returns (`fin_ok`). `Scaler::mul` is
  stepped with its safety contract (`ScalerMulSafeT.safeT`), whose precondition `Scaler::new`'s safety post gives.

  ## Main results

  * `mem_call`, `buf_of`, `fin_ok`, `total`
-/

import Rv64mc.Proof.Multilinear.EqKernelT.Loops

namespace Rv64mc.Proof.Multilinear.EqKernelT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Gen.Verifier.Multilinear.EqKernel (Link tmpl)

set_option rv_sym.heap true in
/-- **The exit**: the epilogue restores the saved registers from their slots and returns, the result's header as
    `Frm` keeps it. -/
theorem fin_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 128 ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) (Spec.Whir.SretOut Layouts.Vec.byteSize) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {N q : Word} (hN : N = 1#64 <<< (regs .x12 &&& 63#64).toNat) :
    ∀ R M, FInv env ret top regs m N q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  obtain ⟨-, ⟨hF, hcd, hst, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, -⟩, hV, hl, hq, -, -, -, -, -,
    hq4⟩ := id hinv
  rv_introT hinv
  rv_symT hp with [(by omega : env.stackLimit.toNat + 128 ≤ top.toNat)]
  exact ⟨⟨rfl, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩, hF, hst, hV, by rw [hl, hN],
    by rw [hq]; exact hq4⟩

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`Mem` across `from_elem`** (`m1`, from the stack pointer `top - 128`, writing at most the result's header), and
    `NEXT` at the entry at most `NEXT` at the call. -/
theorem mem_call {env : Env} {ret top : Word} {regs : Reg → Word} {m M m1 : MachineState} {out : Word → Prop}
    (hlim : env.stackLimit.toNat + 128 ≤ top.toNat)
    (ho : (regs .x10).toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x10).toNat)
    (hM : Mem env ret top regs m M) (hf : env.Frame (top + 18446744073709551488#64) out M m1)
    (hout : ∀ a, out a → InRange (regs .x10) 24 a)
    (hk : ∀ a : Word, top + 18446744073709551488#64 ≤ a → ¬ out a → m1.getMem a = M.getMem a)
    (hc : m1.code = M.code) (hs : env.Static m1) :
    Mem env ret top regs m m1 ∧ (env.next m).toNat ≤ (env.next M).toNat := by
  have hlay := env.layout
  have e488 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
  have hnM := hM.next_le
  have hnx := hM.1.2.1
  exact ⟨hM.call slots (by omega) (by omega) hf hc hs (fun a ha => Tactic.mw_out (hout a ha))
    fun a h1 h2 => hk a (Tactic.le_of_toNat (by omega)) fun h => by
      have := hout a h; unfold InRange at this; omega, hnM⟩

/-- `from_elem`'s result, a vector of `N ≠ 0` elements: its buffer `q` in the heap window, 8-byte aligned, below
    `NEXT`, `16 N` bytes below `2^63`. -/
theorem buf_of {env : Env} {m1 : MachineState} {a : Word}
    (h19 : (m1.getMem (rvCapAt a)).toNat = 0 ∨ 0x10000000 ≤ (m1.getMem (rvPtrAt a)).toNat ∧
      env.Live m1 (m1.getMem (rvPtrAt a)) ((m1.getMem (rvCapAt a)).toNat * 16) ∧
        (m1.getMem (rvPtrAt a)).toNat % 8 = 0)
    (h20 : (m1.getMem (rvCapAt a)).toNat * 16 < 2 ^ 63) (h21 : (vecLen m1 a).toNat ≤ (vecCap m1 a).toNat)
    (hN : ¬ m1.getMem (a + 16#64) = 0#64) :
    1 ≤ (vecLen m1 a).toNat ∧ (vecLen m1 a).toNat * 16 < 2 ^ 63 ∧ 0x10000000 ≤ (vecPtr m1 a).toNat ∧
      (vecPtr m1 a).toNat % 8 = 0 ∧ (vecPtr m1 a).toNat + 16 * (vecLen m1 a).toNat ≤ (env.next m1).toNat := by
  rw [Runtime.GrowOne.rvCapAt_eq, ← Runtime.VecHdrT.vecCap_eq] at h19 h20
  rw [Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecPtr_eq] at h19
  have h0 : (vecLen m1 a).toNat ≠ 0 := fun h => hN (BitVec.eq_of_toNat_eq (by
    rw [← Runtime.VecHdrT.vecLen_eq]; simpa using h))
  rcases h19 with h | ⟨h1, h2, h3⟩
  · omega
  · unfold Env.Live at h2
    exact ⟨by omega, by omega, h1, h3, by omega⟩

set_option rv_sym.heap true in
/-- **`eq_kernel` is total**: `from_elem` into `sret`, the first element stored, then the outer loop (`outer`) or, for
    an empty point, the exit (`fin_ok`). -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needF needN needM needS needP needB : Nat} (hnF : 128 + needF ≤ need) (hnN : 128 + needN ≤ need)
    (hnM : 128 + needM ≤ need) (hnS : 128 + needS ≤ need) (hnP : 128 + needP ≤ need) (hnB : 128 + needB ≤ need)
    (hfe : Runtime.FromElemT.FromElemSpecT env p L.fromElemGlobal.idx needF)
    (hnew : ScalerNewT.safeT env p L.new.idx needN) (hmul : ScalerMulSafeT.safeT env p L.mul.idx needM)
    (hsif : Aborts env p L.sliceIndexFail.idx needS) (hpf : Aborts env p L.panicFmt.idx needP)
    (hpbc : Aborts env p L.panicBoundsCheck.idx needB) :
    specT env p i need := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 128 ≤ top.toNat)]
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  have ho : (regs .x10).toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x10).toNat := hpre_2 ▸ hpre_8
  have hfin := fun N q hN =>
    fin_ok env p i L hp (by omega : 128 ≤ need) hk hpre_3 hpre_11 hpre_12 (N := N) (q := q) hN
  rv_symT hp stop [80, 154] with [hL, hlim] using [hfe, hpbc]
  all_goals
    have hlay := env.layout
    have hhe := hpre_12.heapEnd_le
    have hn1 := hret1_14.2.1
    obtain ⟨b1, b2, b3, b4, b5⟩ := buf_of hret1_19 hret1_20 hret1_21 (by assumption)
    rw [Runtime.VecHdrT.vecPtr_eq] at b3 b4 b5
  · rw [inWindow_iff]; omega
  · exact b4
  · rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega
  · rw [toNat_add_ofNat (by omega)]; omega
  all_goals
    obtain ⟨hM1, hn0⟩ := mem_call (m := m) (regs := regs) (ret := ret) hlim ho
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT)
      hret1_14 (fun a ha => by
        simpa only [SretVecOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using ha)
      keep1_1 hret1_24 hret1_15
    obtain ⟨hf1, -⟩ := hret1_23.resolve_left (by rw [← hret1_22]; omega)
    rw [Runtime.VecHdrT.vecPtr_eq] at hf1
    have hF1 : Frm env ret top regs m (vecLen m1 (regs .x10)) (m1.getMem (regs .x10 + 8#64)) m1 :=
      ⟨hM1, ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, rfl, rfl, b1, b2, b3, b4, b5,
        by omega⟩
    obtain ⟨hF2, -⟩ := Frm.store hlim ho hF1 (a := m1.getMem (regs .x10 + 8#64)) (by omega) (by omega) 1#64
    obtain ⟨hF3, -⟩ := Frm.store hlim ho hF2 (a := m1.getMem (regs .x10 + 8#64) + 8#64)
      (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega) 0#64
  -- no coordinate: the exit
  · exact hfin _ _ hret1_22 _ _ ⟨rfl, hF3⟩
  -- the outer loop
  · have hlen : (regs .x12).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by simpa using h))
    have hpt := hpre_10.resolve_left hlen
    have hpw := hpt.1
    unfold InWin at hpw
    refine outer env p i L hp hL hnN hnM hnS hnP hnew hmul hsif hpf hpre_3 hpre_11 hpre_12 ho hpt hstop
      (hfin _ _ hret1_22) (regs .x12).toNat _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, by omega, hF3⟩
    all_goals simp only [Tactic.rf]
    all_goals simp
    · rw [Nat.shiftLeft_eq]; omega

end Rv64mc.Proof.Multilinear.EqKernelT

/-- info: 'Rv64mc.Proof.Multilinear.EqKernelT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.EqKernelT.total
