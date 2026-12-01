/-
  Rv64mc.Proof.Multilinear.DotB

  `dot` never aborts on slices of one length (`specB`): `DotOwnT`'s total contract with no stopping set, under `PreB`,
  `DotOwnT.PreT` and `xs.length = ys.length`, so `assert_eq!(a.len(), b.len())` holds. The proof is `DotOwnT.total`'s,
  the assert's failing path closed by the lengths. The safety forms with no element named follow as `DotSafeT`'s and
  `DotSliceSafeT`'s do: `safeB` from `DotSafeT.PreS`, `sliceB` from `DotSliceSafeT.PreO`. It does not allocate.

  ## Main definitions

  * `PreB`, `specB`

  ## Main results

  * `total`, `preB_lower`, `safeB`, `zero`, `sliceB`, `preS_lower`, `preO_lower`
-/

import Rv64mc.Proof.Multilinear.DotSliceSafeT
import Rv64mc.Proof.Multilinear.OwnSliceB

namespace Rv64mc.Proof.Multilinear.DotB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Multilinear.Dot Rv64mc.Proof.Multilinear
open Rv64mc.Proof.Multilinear.Dot
open Rv64mc.Proof.Multilinear.DotOwnT (PreT body_val)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Gen.Verifier.Multilinear.Dot (Link tmpl)

/-- The precondition with no abort: `DotOwnT.PreT` and slices of one length. -/
def PreB (env : Env) (xs ys : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env xs ys regs m ∧ xs.length = ys.length

/-- **`dot` with no abort**: on slices of one length it returns `Dot.Post`'s value. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ xs ys, HoldsT env p i need (PreB env xs ys) (Post xs ys)

/-- **`dot` never aborts on slices of one length.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needF : Nat} (hnM : 64 + needM ≤ need) (hnF : 64 + needF ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hfail : Aborts env p L.assertFailedUsizeUsize.idx needF) :
    specB env p i need := by
  intro xs ys
  rv_autoT hp with [hL] using [hmul, hfail]
  all_goals have hlx := hpre_11
  all_goals have hly := hpre_13
  all_goals simp only [Layouts.E.byteSize] at hlx hly
  -- the assert's failure: the lengths agree
  on_goal 1 => exact hc (by simp only [List.length_map, hpre_16])
  all_goals have hlen : xs.length = ys.length := hpre_16
  · intro v hv
    rw [dotRust_acc hlen, Option.some.injEq] at hv
    subst hv
    have h0 : xs.length = 0 := by simpa using (len_zero (by simp; omega)).1 hc
    simp [acc, h0, Model.limbs_zero, Model.eZero]
  have h0 : xs.length ≠ 0 := fun h => hc ((len_zero (by simp; omega)).2 (by simpa using h))
  have hox : env.Owned m top (regs .x10) (Layouts.E.byteSize * xs.length) := hpre_2 ▸ ⟨hpre_10, hpre_11⟩
  have hoy : env.Owned m top (regs .x12) (Layouts.E.byteSize * ys.length) := hpre_2 ▸ ⟨hpre_12, hpre_13⟩
  have hlim : env.stackLimit.toNat ≤ top.toNat := by omega
  obtain ⟨hwx, halx⟩ := hpre_14.resolve_left h0
  obtain ⟨hwy, haly⟩ := hpre_15.resolve_left (by omega)
  rw [← hlen] at hwy
  have hq : (regs .x12).toNat + 16 * (List.map Model.limbs xs).length + 8 < 2 ^ 64 := by
    have := hpre_18.heapEnd_le
    simp only [List.length_map]; unfold InWin at hwy; omega
  refine Total.loop (DotT.LoopInv env xs ys ret top regs m) ?_ (xs.length - 1) _ _ ?_
  · intro k R M hI ih
    obtain ⟨hlt, hinv, hcode⟩ := hI
    obtain ⟨j, hj⟩ : ∃ j, j + k + 1 = xs.length := ⟨xs.length - 1 - k, by omega⟩
    rw [show xs.length - 1 - k = j by omega] at hinv
    have hx0 : (regs .x10 + BitVec.ofNat 64 (16 * j)).toNat = (regs .x10).toNat + 16 * j :=
      toNat_add_ofNat (by unfold InWin at hwx; omega)
    have hx8 : (regs .x10 + BitVec.ofNat 64 (16 * j) + 8#64).toNat = (regs .x10).toNat + (16 * j + 8) := by
      rw [toNat_add_ofNat (by rw [hx0]; unfold InWin at hwx; omega), hx0, Nat.add_assoc]
    have hy0 : (regs .x12 + BitVec.ofNat 64 (16 * j)).toNat = (regs .x12).toNat + 16 * j :=
      toNat_add_ofNat (by unfold InWin at hwy; omega)
    have hy8 : (regs .x12 + BitVec.ofNat 64 (16 * j) + 8#64).toNat = (regs .x12).toNat + (16 * j + 8) := by
      rw [toNat_add_ofNat (by rw [hy0]; unfold InWin at hwy; omega), hy0, Nat.add_assoc]
    rv_introT hinv
    have hnm := hinv_14.1
    rv_symT hp with [hL] using [hmul]
    · cases k with
      | zero => exact absurd ((end_iff hq (by simp; omega)).2 (by simp; omega)) hc
      | succ k =>
        refine ih k _ _ (by omega) ⟨by omega, ?_, by rw [hret1_18, hcode]⟩
        rw [show xs.length - 1 - k = j + 1 by omega]
        rv_closeT
        · exact step_ptr _ _
        · exact step_ptr _ _
        all_goals rw [← body_val hinv_14 hpre_5 hlim hpre_7 hpre_9 hox hoy (by omega) (by omega)]
    have he := (end_iff hq (by simp; omega)).1 hc
    simp only [List.length_map] at he
    intro v hv
    rw [dotRust_acc hlen, Option.some.injEq] at hv
    subst hv
    rw [← he, ← body_val hinv_14 hpre_5 hlim hpre_7 hpre_9 hox hoy (by omega) (by omega)]
    exact ⟨rfl, rfl⟩
  · refine ⟨by omega, ?_, by rv_closeT⟩
    rw [show xs.length - 1 - (xs.length - 1) = 0 by omega]
    rv_closeT
    all_goals first
      | exact start_ptr _
      | (rw [show acc xs ys 0 = 0 from rfl, Model.limbs_zero]; rfl)

variable {env : Env}

/-- `PreB` at a heap end no lower than `NEXT`: both slices owned, so below `NEXT` or on the stack. -/
theorem preB_lower {need : Nat} {ret top : Word} {xs ys : List E} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env xs ys) ret top regs m) (hle : (env.next m).toNat ≤ hE.toNat) :
    PreB (env.lowerHeap hE) xs ys regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨h1, h2, hox, hoy, hwx, hwy⟩, hl⟩, -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  refine ⟨⟨h1, h2, hox, hoy, ?_, ?_⟩, hl⟩
  · exact hwx.imp id fun h => ⟨OwnSliceB.inWin_lower h.1 hox hlim hn hle, h.2⟩
  · exact hwy.imp id fun h => ⟨OwnSliceB.inWin_lower h.1 hoy hlim hn hle, h.2⟩

/-- **`dot`'s safety with no abort**: from `DotSafeT.PreS` (one length) it returns, writing nothing outside its
    stack. -/
theorem safeB {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need) :
    HoldsT env p i need (DotSafeT.PreS env) (fun _ _ _ _ => True) :=
  fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩ hstop hk =>
    h _ _ Q ret top rest regs m ⟨⟨he, hs, hst, hn, ⟨DotSafeT.preT_of_preS hP, by
      simp only [DotSafeT.elemsAt_length]⟩, hal⟩, hW⟩ hstop
      fun r' m' ⟨⟨ha', hf, hs', _⟩, hc⟩ => hk r' m' ⟨⟨ha', hf, hs', trivial⟩, hc⟩

/-- `DotSafeT.PreS` at a heap end no lower than `NEXT`. -/
theorem preS_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (DotSafeT.PreS env) ret top regs m) (hle : (env.next m).toNat ≤ hE.toNat) :
    DotSafeT.PreS (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨h13, hox, hoy, hw⟩, -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  exact ⟨h13, hox, hoy, hw.imp id fun h => ⟨OwnSliceB.inWin_lower h.1 hox hlim hn hle, h.2.1,
    OwnSliceB.inWin_lower h.2.2.1 hoy hlim hn hle, h.2.2.2⟩⟩

set_option rv_sym.heap true in
/-- **Two empty slices**: `dot` returns. -/
theorem zero (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 64 ≤ need) :
    HoldsT env p i need (fun regs _ => regs .x11 = 0#64 ∧ regs .x13 = 0#64) (fun _ _ _ _ => True) := by
  rv_autoT hp

/-- **`dot` never aborts over two `OwnSlice` slices of one length** (`DotSliceSafeT.PreO`). -/
theorem sliceB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needF : Nat} (hnM : 64 + needM ≤ need) (hnF : 64 + needF ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hfail : Aborts env p L.assertFailedUsizeUsize.idx needF) :
    HoldsT env p i need (DotSliceSafeT.PreO env) (fun _ _ _ _ => True) :=
  fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, ⟨h13, hx, hy⟩, hal⟩, hW⟩ hstop hk => by
    by_cases h0 : (regs .x11).toNat = 0
    · have e0 : regs .x11 = 0#64 := BitVec.eq_of_toNat_eq h0
      exact zero env p i L hp (by omega) Q ret top rest regs m
        ⟨⟨he, hs, hst, hn, ⟨e0, h13.trans e0⟩, hal⟩, hW⟩ hstop hk
    · obtain ⟨hox, hwx, hax⟩ := hx.resolve_left h0
      obtain ⟨hoy, hwy, hay⟩ := hy.resolve_left h0
      exact safeB (total env p i L hp hL hnM hnF hmul hfail) Q ret top rest regs m
        ⟨⟨he, hs, hst, hn, ⟨h13, hox, hoy, .inr ⟨hwx, hax, hwy, hay⟩⟩, hal⟩, hW⟩ hstop hk

/-- `DotSliceSafeT.PreO` at a heap end no lower than `NEXT`. -/
theorem preO_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (DotSliceSafeT.PreO env) ret top regs m) (hle : (env.next m).toNat ≤ hE.toNat) :
    DotSliceSafeT.PreO (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨h13, hx, hy⟩, -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  exact ⟨h13, OwnSliceB.lower hx hlim hn hle, OwnSliceB.lower hy hlim hn hle⟩

end Rv64mc.Proof.Multilinear.DotB

/-- info: 'Rv64mc.Proof.Multilinear.DotB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.DotB.total

/-- info: 'Rv64mc.Proof.Multilinear.DotB.sliceB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.DotB.sliceB
