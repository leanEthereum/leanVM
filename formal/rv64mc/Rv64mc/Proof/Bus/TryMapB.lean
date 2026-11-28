/-
  Rv64mc.Proof.Bus.TryMapB

  `<[usize; 2]>::try_map` with `verify_bus_balance`'s claim closure never aborts where the values have at least two
  elements and the heap at entry holds both clones of the point (`PreB`): `Fits` bounds the point's length, so the
  size check passes and `handle_error` is not called; both bounds checks pass; each `alloc` is called under `Fits`
  (its heap use, `allocW`'s shape), the second's from the first's heap use. The proof is `TryMapT.total`'s and
  `mid`'s (`midB`), `fin` reused.

  ## Main definitions

  * `tmBudget`, `PreB`, `SpecB`

  ## Main results

  * `midB`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Bus.TryMapT
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Runtime.CloneB
import Rv64mc.Proof.Runtime.WinB
import Rv64mc.Proof.Runtime.MemcpyNextB

namespace Rv64mc.Proof.Bus.TryMapB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Proof.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT VecT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Bus.TryMapT (ClosureT PreT PostT saved saved_ok val0_ok CloneBufT fin)
open Rv64mc.Gen.Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3 (Link tmpl)

/-- The prologue's stores keep `NEXT`. -/
theorem saved_next {env : Env} {m : MachineState} {top ret : Word} {regs : Reg → Word}
    (hlim : env.stackLimit.toNat + 112 ≤ top.toNat) : env.next (saved m top ret regs) = env.next m := by
  have := top.isLt
  simp only [saved]
  rw [Env.next_setMem_stack, Env.next_setMem_stack, Env.next_setMem_stack, Env.next_setMem_stack,
    Env.next_setMem_stack, Env.next_setMem_stack, Env.next_setMem_stack, Env.next_setMem_stack,
    Env.next_setMem_stack, Env.next_setMem_stack, Env.next_setMem_stack, Env.next_setMem_stack,
    Env.next_setMem_stack]
  all_goals (rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)

/-- `try_map`'s budget: two clones of the point's `n` elements (`a1 + 16`), each with `alloc`'s rounding. -/
def tmBudget (regs : Reg → Word) (m : MachineState) : Nat := 2 * (16 * (m.getMem (regs .x11 + 16#64)).toNat + 7)

/-- `try_map`'s precondition with no abort: `PreT`, at least two values, `Fits`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ 1 < (m.getMem (m.getMem (regs .x11 + 24#64) + 16#64)).toNat ∧ Fits env tmBudget regs m

/-- **`<[usize; 2]>::try_map` with `verify_bus_balance`'s claim closure, with no abort.** -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) (fun regs _ => InRange (regs .x10) (2 * Layouts.ColumnClaim.byteSize))

set_option rv_sym.heap true in
/-- **From the first clone made, with no abort**: the second clone, under `Fits` of its block, then `fin`. -/
theorem midB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needM needH needP : Nat} (hn : 112 ≤ need) (hnA : 112 + needA ≤ need) (hnM : 112 + needM ≤ need)
    (hnH : 112 + needH ≤ need) (hnP : 112 + needP ≤ need)
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (hhe : Aborts env p L.handleError.idx needH) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {n B S V c1 q1 : Word}
    (hk : ∀ r' m', HoldsT.post env (PostT env) (fun regs _ => InRange (regs .x10) 96) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hown : env.Owned m top (regs .x10) 96) (hwin : InWin env (regs .x10) 96) (hal : (regs .x10).toNat % 8 = 0)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hn63 : 16 * n.toNat < 2 ^ 63)
    (hnm : m.getMem (regs .x11 + 16#64) = n) (hB : B.toNat = 16 * n.toNat)
    (hVw : InWin env V 24) (hV8 : V.toNat % 8 = 0)
    (hVo : V.toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ V.toNat)
    (hVb : BufT env m (m.getMem V) (m.getMem (V + 8#64)) 16)
    (hVl : (m.getMem (V + 16#64)).toNat ≤ (m.getMem V).toNat) (hSb : BufT env m n S 16)
    (R : Reg → Word) (M : MachineState)
    (hR : R .x2 = top + 18446744073709551504#64 ∧ R .x8 = regs .x10 ∧ R .x9 = B ∧ R .x18 = S ∧ R .x19 = q1 ∧
      R .x20 = V ∧ R .x21 = n ∧ R .x24 = c1)
    (hK : ∀ a, top + 18446744073709551504#64 ≤ a → M.getMem a = (saved m top ret regs).getMem a)
    (hF : env.Frame top Tactic.F m M) (hS : env.Static M) (hcode : M.code = m.code)
    (h1 : CloneBufT env m M n c1 q1) (hv2 : 1 < (m.getMem (V + 16#64)).toNat)
    (hfit : (env.next M).toNat + (16 * n.toNat + 7) ≤ env.heapEnd.toNat) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩ := by
  have hlay := env.layout
  have hKeep := SpecExtendT.keep_of_frame hF (by omega)
  have hnmM := hF.1
  have hFn := hF.2.1
  have hK' := hK
  simp only [saved] at hK
  rv_introT hR
  rv_symT hp stop [124, 134] with [hL, hKeep] using [hac, hcp, hhe, hpb]
  -- the second bounds check, `alloc`'s null block: not reached
  all_goals try (intro _ _ _ _ _ _
                 exfalso
                 first
                   | exact absurd (BitVec.lt_def.1 hc) (by simp only [BitVec.toNat_ofNat]; omega)
                   | (have h0 := congrArg BitVec.toNat ‹r2 .x10 = 0#64›
                      have := hW.next_ge
                      simp only [BitVec.toNat_ofNat] at h0
                      omega))
  -- `alloc`'s `Fits`
  all_goals try (simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hB]
                 omega)
  -- no bytes but a point, or bytes but no point: not reached
  · exfalso; apply hc; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat hc_2; rw [hB] at this; simp only [BitVec.toNat_ofNat] at this ⊢; omega
  · refine fin (c1 := c1) (q1 := q1) hp hn hk hstk hnx hown hwin hal hW h16 hn63 hnm _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hK' hF hS hcode h1 (Or.inl ⟨?_, rfl⟩)
    rw [hc]; rfl
  · exfalso; apply hc_2; apply BitVec.eq_of_toNat_eq
    rw [hB, hc]; rfl
  · have hn0 : n.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by simpa using h))
    obtain ⟨hS1, hS2, -⟩ := hSb.resolve_left hn0
    unfold Env.Live at hS2
    have hE := hW.heapEnd_le
    have hq2 : (env.next m).toNat ≤ (r2 .x10).toNat := Nat.le_trans hnmM hret2_16
    have hn2 := hret2_14.2.1
    have hB16 : B.toNat = n.toNat * 16 := by rw [hB]; ring
    rv_symT hp stop [134] with [hL] using [hcp]
    · refine Or.inr ⟨Or.inl ⟨by omega, by omega⟩, Or.inl (by omega), inWindow_iff.2 (Or.inl ⟨by omega, by omega⟩),
        Or.inl (by omega)⟩
    · have hnx1 := hret1_14.1
      have hHS : env.heapEnd.toNat ≤ env.stackLimit.toNat := by omega
      have hD : (r2 .x10).toNat = (r2 .x10).toNat + 16 * 0 := rfl
      have t112 : (top + 18446744073709551504#64).toNat = top.toNat - 112 :=
        CloneT.toNat_add_neg (k := 112) rfl (by omega)
      refine fin (c1 := c1) (q1 := q1) (c2 := n) (q2 := r2 .x10) hp hn hk hstk hnx hown hwin hal hW h16 hn63 hnm _ m1
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ ?_ hret1_15 (hret1_19.trans (hret2_20.trans hcode)) ?_ ?_
      · intro a ha
        have hlo : env.stackLimit.toNat ≤ a.toNat := by rw [BitVec.le_def, t112] at ha; omega
        rw [keep1_1 a ha fun hb => SpecExtendT.not_slot (SpecExtendT.dwords_in (n := B.toNat) hret2_17 hD hb)
          (by omega) hHS hlo,
          keep2_1 a ha]
        exact hK' a ha
      · refine (Tactic.frame_call hF hret2_14 (by omega)).trans hret1_14 (by omega) fun b hb => ?_
        obtain ⟨hb1, hb2⟩ := SpecExtendT.dwords_in (n := B.toNat) hret2_17 hD hb
        rw [Nat.mul_zero, Nat.add_zero] at hb1 hb2
        rw [hret2_18] at hb2
        exact Or.inr (Or.inl ⟨Nat.le_trans hq2 hb1, Nat.lt_of_lt_of_le hb2 hnx1⟩)
      · rcases h1 with h | ⟨h1, h2, ⟨h3, h4⟩, h5⟩
        · exact .inl h
        · have := hret2_14.1
          exact .inr ⟨h1, h2, ⟨h3, by omega⟩, h5⟩
      · have := hW.next_ge
        refine .inr ⟨rfl, by omega, ⟨hq2, ?_⟩, hret2_17⟩
        rw [← hnm] at hB
        omega

set_option rv_sym.heap true in
/-- **`try_map` with no abort**, with 112 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needM needH needP : Nat} (hnA : 112 + needA ≤ need) (hnM : 112 + needM ≤ need)
    (hnH : 112 + needH ≤ need) (hnP : 112 + needP ≤ need)
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (hhe : Aborts env p L.handleError.idx needH) (hpb : Aborts env p L.panicBoundsCheck.idx needP) :
    SpecB env p i need := by
  rv_autoT hp stop [86, 96] with [hL] using [hac, hcp, hhe, hpb]
  -- the size check's failure: not reached, `Fits` bounds the point
  all_goals try (show False
                 have hf := hpre_24
                 unfold Fits tmBudget at hf
                 have hEnd := hpre_26.heapEnd_le
                 exact hc (CloneB.chk_ok (s := 4) (by decide) (by
                   rw [show (9223372036854775800#64 : Word).toNat = 9223372036854775800 from rfl]; omega)))
  all_goals
    first
    | have hov := Multilinear.SelectorPoint.ovf hc_2
    | have hov := Multilinear.SelectorPoint.ovf hc
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
    have hVb : BufT env m (m.getMem (m.getMem (regs .x11 + 24#64)))
        (m.getMem (m.getMem (regs .x11 + 24#64) + 8#64)) 16 := by
      simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero] at hpre_18
      exact hpre_18
    have hVl : (m.getMem (m.getMem (regs .x11 + 24#64) + 16#64)).toNat ≤
        (m.getMem (m.getMem (regs .x11 + 24#64))).toNat := by
      rwa [ReserveT.vecLen_eq, ReserveT.vecCap_eq] at hpre_20
    have hVo : (m.getMem (regs .x11 + 24#64)).toNat + 24 ≤ (env.next m).toNat ∨
        top.toNat ≤ (m.getMem (regs .x11 + 24#64)).toNat := by rw [← hpre_2]; exact hpre_21
    have hsv := saved_ok (ret := ret) (regs := regs) hlim hpre_5 hpre_4
    have hown : env.Owned m top (regs .x10) 96 := ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩
  -- the first clone's `alloc` under `Fits`
  all_goals try (show (env.next _).toNat + allocBudget _ _ ≤ env.heapEnd.toNat
                 simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hov.1]
                 simp only [tmBudget] at hpre_24
                 omega)
  -- the first value's words
  · exact (val0_ok hpre_26 hVb hpre_5 hVl hc_1).1.1
  · exact (val0_ok hpre_26 hVb hpre_5 hVl hc_1).1.2
  · exact (val0_ok hpre_26 hVb hpre_5 hVl hc_1).2.1
  · exact (val0_ok hpre_26 hVb hpre_5 hVl hc_1).2.2
  -- no bytes but a point: not reached
  · exfalso; apply hc; apply BitVec.eq_of_toNat_eq
    have := hov.1; rw [hc_3] at this; simp only [BitVec.toNat_ofNat] at this ⊢; omega
  -- no point: the first clone empty
  · refine midB (c1 := 0#64) (q1 := 8#64) hp hL (by omega) hnA hnM hnH hnP hac hcp hhe hpb hk hpre_3 hpre_5
      hown hpre_8 hpre_9 hpre_26 hpre_25 hov.2 rfl hov.1 hpre_15 hpre_17 hVo hVb hVl hpre_14 _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ _ => rfl) hsv.1 hsv.2.1 hsv.2.2 (Or.inl ⟨?_, rfl⟩) hpre_23 ?_
    · rw [hc]; rfl
    · have hsn := saved_next (ret := ret) (regs := regs) (m := m) hlim
      simp only [saved] at hsn
      rw [hsn]
      simp only [tmBudget] at hpre_24
      omega
  · rw [hov.1]; exact hov.2
  -- bytes but no point: not reached
  · exfalso; apply hc_3; apply BitVec.eq_of_toNat_eq
    rw [hov.1, hc]; rfl
  -- the first clone's copy
  · have hn0 : (m.getMem (regs .x11 + 16#64)).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by simpa using h))
    obtain ⟨hS1, hS2, -⟩ := hpre_14.resolve_left hn0
    unfold Env.Live at hS2
    have hE := hpre_26.heapEnd_le
    have hq2 := hret2_16
    have hn2 := hret2_14.2.1
    have hB16 := hov.1
    rv_symT hp stop [96] with [hL] using [MemcpyNextB.keepsNext hcp]
    · refine Or.inr ⟨Or.inl ⟨by have := hpre_26.next_ge; omega, by omega⟩, Or.inl (by omega),
        inWindow_iff.2 (Or.inl ⟨by omega, by omega⟩), Or.inl (by omega)⟩
    · have hnx1 := hret1_14.1
      have hHS : env.heapEnd.toNat ≤ env.stackLimit.toNat := by omega
      have hD : (r2 .x10).toNat = (r2 .x10).toNat + 16 * 0 := rfl
      have t112 : (top + 18446744073709551504#64).toNat = top.toNat - 112 :=
        CloneT.toNat_add_neg (k := 112) rfl (by omega)
      refine midB (c1 := m.getMem (regs .x11 + 16#64)) (q1 := r2 .x10) hp hL (by omega) hnA hnM hnH hnP hac hcp hhe
        hpb hk hpre_3 hpre_5 hown hpre_8 hpre_9 hpre_26 hpre_25 hov.2 rfl hov.1 hpre_15 hpre_17 hVo hVb hVl
        hpre_14 _ m1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ ?_ hret1_15 (hret1_20.trans (hret2_20.trans hsv.2.2))
        ?_ hpre_23 ?_
      · intro a ha
        have hlo : env.stackLimit.toNat ≤ a.toNat := by rw [BitVec.le_def, t112] at ha; omega
        rw [keep1_1 a ha fun hb => SpecExtendT.not_slot
          (SpecExtendT.dwords_in (n := (m.getMem (regs .x11 + 16#64) <<< 4).toNat) hret2_17 hD hb) (by omega) hHS hlo,
          keep2_1 a ha]
        rfl
      · refine (Tactic.frame_call hsv.1 hret2_14 (by omega)).trans hret1_14 (by omega) fun b hb => ?_
        obtain ⟨hb1, hb2⟩ :=
          SpecExtendT.dwords_in (n := (m.getMem (regs .x11 + 16#64) <<< 4).toNat) hret2_17 hD hb
        rw [Nat.mul_zero, Nat.add_zero] at hb1 hb2
        rw [hret2_18] at hb2
        exact Or.inr (Or.inl ⟨Nat.le_trans hq2 hb1, Nat.lt_of_lt_of_le hb2 hnx1⟩)
      · have := hpre_26.next_ge
        refine .inr ⟨rfl, by omega, ⟨hq2, ?_⟩, hret2_17⟩
        rw [hB16] at hret2_18
        omega
      · have h1 := hret1_19
        have h2 := hret2_19
        simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hB16] at h2
        simp only [tmBudget] at hpre_24
        omega


/-- An object `Owned` at the stack pointer is `Placed`. -/
theorem placed_of_owned {env : Env} {m : MachineState} {sp top a : Word} {n : Nat} (h : env.Owned m sp a n)
    (ht : sp = top) (hs : env.stackLimit.toNat ≤ top.toNat) : Runtime.WinB.Placed env m a n := by
  rcases h.1 with h1 | h1
  · exact .inl h1
  · subst ht; exact .inr (by omega)

/-- `PreB` at the heap end `hE = NEXT + tmBudget`: the result's slot, the closure and the values' header `Owned`,
    so `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + tmBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨ho, hw, ha, ⟨hfw, hfa, hfo, hpt, hv, hvo⟩⟩, h2, hf⟩, -⟩, -⟩ := h
  have hs' : env.stackLimit.toNat ≤ top.toNat := by omega
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨ho, Runtime.WinB.InWin.lower hw (placed_of_owned ho ht hs') hn hge, ha,
    ⟨Runtime.WinB.InWin.lower hfw (placed_of_owned hfo ht hs') hn hge, hfa, hfo, hpt,
      Runtime.WinB.VecT.lower hv (placed_of_owned hvo ht hs') hn hge, hvo⟩⟩, h2, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`try_map`'s heap use**: `NEXT` at most `tmBudget` higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + tmBudget regs m)
      (fun regs _ => InRange (regs .x10) (2 * Layouts.ColumnClaim.byteSize)) :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Bus.TryMapB

/-- info: 'Rv64mc.Proof.Bus.TryMapB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TryMapB.total
