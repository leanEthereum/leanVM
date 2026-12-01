/-
  Rv64mc.Proof.Runtime.ReserveB

  `Vec<T>::reserve`'s second contract (`ReserveSpecB`): `ReserveSpecT` with no abort, where the new capacity's bytes
  fit an `isize` with room (no capacity overflow, so no `handle_error`) and the heap holds a block of them
  (`reserveBudget`). Its postcondition adds a bound on the capacity, `max(2 cap, len + additional, 8)` as
  `grow_amortized` chooses it, which a caller's heap accounting through a loop needs. Proved over `reserveBody` for
  `T` no more aligned than it is long (`total`), from `do_reserve_and_handle`'s contract with no abort
  (`DoReserveB`): where `reserve` grows, `len + additional` exceeds the capacity, so it is positive, as
  `grow_amortized`'s `GrowPreB` asks; and for each `T` the image keeps (`e_total`, ...).

  ## Main definitions

  * `reserveBudget`, `ReservePreB`, `ReservePostB`, `ReserveSpecB`, `ReserveSpecBW`

  ## Main results

  * `total`; `e_total`, `form_total`, `optionE_total`, `busBlock_total`, `k_total`, `u8_total`, `usize_total`
-/

import Rv64mc.Proof.Runtime.ReserveT
import Rv64mc.Proof.Runtime.DoReserveB
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Runtime.ReserveB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.ReserveT (reserveBody vecCap_eq vecLen_eq getMem_owned)
open Rv64mc.Proof.Runtime.DoReserveB (DoReserveSpecB)
open Rv64mc.Proof.Runtime.GrowAmortizedB (gaBudget)

/-- At most one block of a capacity above `max(2 cap, len + additional, 8)`, and `alloc`'s rounding. -/
def reserveBudget (size : Nat) (regs : Reg → Word) (m : MachineState) : Nat :=
  (2 * (vecCap m (regs .x10)).toNat + (vecLen m (regs .x10)).toNat + (regs .x11).toNat + 8) * size + 7

/-- `reserve`'s precondition with no abort: `ReserveSpecT`'s, the capacity's bytes below `2^63` with room, `Fits`. -/
def ReservePreB (env : Env) (align size : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  ReservePre env align size regs m ∧ VecT env m (regs .x10) size ∧
    (2 * (vecCap m (regs .x10)).toNat + (vecLen m (regs .x10)).toNat + (regs .x11).toNat + 8) * size < 2 ^ 63 ∧
    Fits env (reserveBudget size) regs m

/-- `reserve`'s postcondition with the capacity bounded. -/
def ReservePostB (env : Env) (size : Nat) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  ReservePost env size regs m r' m' ∧ VecT env m' (regs .x10) size ∧
    ((vecCap m' (regs .x10)).toNat ≤ 2 * (vecCap m (regs .x10)).toNat ∨
      (vecCap m' (regs .x10)).toNat ≤ (vecLen m (regs .x10)).toNat + (regs .x11).toNat ∨
      (vecCap m' (regs .x10)).toNat ≤ 8)

/-- **`Vec<T>::reserve` with no abort**, stated. -/
def ReserveSpecB (env : Env) (align size : Nat) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (ReservePreB env align size) (ReservePostB env size) GrowOut

/-- `ReserveSpecB` with its heap use (`HoldsT.within`'s postcondition), as a caller takes it. -/
def ReserveSpecBW (env : Env) (align size : Nat) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (ReservePreB env align size)
    (fun regs m r' m' => ReservePostB env size regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + reserveBudget size regs m) GrowOut

set_option rv_sym.heap true in
/-- **`reserve` with no abort**, for `T` no more aligned than it is long, with no stack beyond
    `do_reserve_and_handle`'s. -/
theorem total {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {fd : Lfundef (Op Reg) Reg} (hp : p[i]? = some fd)
    {s0 : Site} {dr : Callee} {align size : Nat} (hb : fd.body = reserveBody s0 dr align size) (hdr : dr.WF p)
    (hs0 : s0.WF dr) (halign : align < 2 ^ 63) (hsize : size < 2 ^ 63) (has : align ≤ size) {need : Nat}
    (hDr : DoReserveSpecB env p dr.idx need) : ReserveSpecB env align size p i need := by
  obtain ⟨name, addr, depth, body⟩ := fd
  simp only at hb
  subst hb
  simp only [Callee.WF] at hdr
  simp only [Site.WF] at hs0
  rv_autoT hp with [Lprog.Isa.addrAt, hdr, hs0, reserveBody] using [hDr]
  all_goals
    have hlay := env.layout
    have hsz' : (BitVec.ofNat 64 size).toNat = size := by rw [BitVec.toNat_ofNat]; omega
    have hal' : (BitVec.ofNat 64 align).toNat = align := by rw [BitVec.toNat_ofNat]; omega
    have hown : env.Owned m top (regs .x10) 24 := ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩
    have hw : (regs .x10).toNat + 24 < 2 ^ 64 := hown.2
    have hle := hpre_15
    rw [vecCap_eq, vecLen_eq] at hle
    have hsub : (m.getMem (regs .x10) - m.getMem (regs .x10 + 16#64)).toNat =
        (m.getMem (regs .x10)).toNat - (m.getMem (regs .x10 + 16#64)).toNat := by
      rw [BitVec.toNat_sub]; omega
  -- `do_reserve_and_handle(self, len, additional, align, size)`'s precondition
  · rw [hsz']; exact hpre_10
  · rw [hal']; exact hpre_11
  · rw [hal']; exact hpre_12
  · rw [hsz']; exact hpre_13
  · rw [hsz']; exact hpre_14
  · rw [hsz']; exact hpre_19
  · rw [hsz']; exact hpre_20
  · have h22 := hpre_22
    rw [vecCap_eq, vecLen_eq] at h22
    rw [hsz', GrowOne.rvCapAt_eq]
    exact h22
  · rw [hsz', hal']; exact has
  · have h23 := hpre_23
    unfold Fits reserveBudget at h23
    rw [vecCap_eq, vecLen_eq] at h23
    simp only [gaBudget, Tactic.rf, hsz', GrowOne.rvCapAt_eq]
    exact h23
  -- after the grow: the length kept, the buffer grown, the `Vec` still a vector's, the capacity bounded
  all_goals try
    have h16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have hlen : m1.getMem (regs .x10 + 16#64) = m.getMem (regs .x10 + 16#64) :=
      getMem_owned hret1_14 hown hpre_5 (by omega) ⟨by omega, by omega⟩ fun h => by
        rcases h with h | h
        · have := congrArg BitVec.toNat h
          rw [h16, Tactic.rf, GrowOne.rvCapAt_eq] at this
          omega
        · have := congrArg BitVec.toNat h
          rw [h16, Tactic.rf, GrowOne.rvPtrAt_eq, toNat_add_ofNat (by omega)] at this
          omega
  · exact hlen
  · intro h
    rw [BitVec.lt_def, hsub] at hc
    omega
  · intro _
    rw [hsz'] at hret1_17
    refine ⟨hret1_16, hret1_17, fun k hk => hret1_18 k (by rw [hsz']; exact hk)⟩
  · rw [hsz'] at hret1_21; exact hret1_21
  · rw [hsz'] at hret1_22; exact hret1_22
  · rw [hlen]
    rw [GrowOne.rvCapAt_eq] at hret1_16
    omega
  · simp only [GrowOne.rvCapAt_eq] at hret1_23
    exact hret1_23
  -- no grow
  · intro h
    rw [BitVec.le_def, hsub] at hc
    omega
  · exact hle
/-- `ReservePreB` at the heap end `hE = NEXT + reserveBudget`: the `Vec` `Owned` (below `NEXT` or above the stack
    pointer), so `Placed`. -/
theorem preB_lower {env : Env} {align size need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState}
    {hE : Word} (h : HoldsT.pre env need (ReservePreB env align size) ret top regs m)
    (hle : (env.next m).toNat + reserveBudget size regs m = hE.toNat) :
    ReservePreB (env.lowerHeap hE) align size regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨hr, hv, hb, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨hr, Runtime.WinB.VecT.lower hv ?_ hn hge, hb, ?_⟩
  · rcases hr.1.1 with h1 | h1
    · exact .inl h1
    · rw [ht] at h1
      exact .inr (show env.stackLimit.toNat ≤ (regs .x10).toNat by omega)
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`reserve`'s heap use** (`ReserveSpecBW`), from its contracts at every lower heap end (`HoldsT.within`). -/
theorem within {env : Env} {align size : Nat} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : ReserveSpecB env align size p i need) (hl : ∀ hE, ReserveSpecB (env.lowerHeap hE) align size p i need) :
    ReserveSpecBW env align size p i need :=
  HoldsT.within (Pre := fun e => ReservePreB e align size) h hl fun _ _ _ _ _ h hE => preB_lower h hE


/-! ## The instances -/

section Instances

open Rv64mc.Gen.Alloc.Vec

variable {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}

theorem e_total (L : VecE.Reserve.Link) (hp : p[i]? = some (VecE.Reserve.tmpl L)) (hL : L.WF p)
    (hDr : DoReserveSpecB env p L.doReserveAndHandleGlobal.idx need) : ReserveSpecB env 8 16 p i need :=
  total hp rfl hL.doReserveAndHandleGlobal hL.s0 (by decide) (by decide) (by decide) hDr

theorem form_total (L : VecForm.Reserve.Link) (hp : p[i]? = some (VecForm.Reserve.tmpl L)) (hL : L.WF p)
    (hDr : DoReserveSpecB env p L.doReserveAndHandleGlobal.idx need) : ReserveSpecB env 8 24 p i need :=
  total hp rfl hL.doReserveAndHandleGlobal hL.s0 (by decide) (by decide) (by decide) hDr

theorem optionE_total (L : VecOptionE.Reserve.Link) (hp : p[i]? = some (VecOptionE.Reserve.tmpl L)) (hL : L.WF p)
    (hDr : DoReserveSpecB env p L.doReserveAndHandleGlobal.idx need) : ReserveSpecB env 8 24 p i need :=
  total hp rfl hL.doReserveAndHandleGlobal hL.s0 (by decide) (by decide) (by decide) hDr

theorem busBlock_total (L : VecBusBlock.Reserve.Link) (hp : p[i]? = some (VecBusBlock.Reserve.tmpl L)) (hL : L.WF p)
    (hDr : DoReserveSpecB env p L.doReserveAndHandleGlobal.idx need) : ReserveSpecB env 8 48 p i need :=
  total hp rfl hL.doReserveAndHandleGlobal hL.s0 (by decide) (by decide) (by decide) hDr

theorem k_total (L : VecK.Reserve.Link) (hp : p[i]? = some (VecK.Reserve.tmpl L)) (hL : L.WF p)
    (hDr : DoReserveSpecB env p L.doReserveAndHandleGlobal.idx need) : ReserveSpecB env 8 8 p i need :=
  total hp rfl hL.doReserveAndHandleGlobal hL.s0 (by decide) (by decide) (by decide) hDr

theorem u8_total (L : VecU8.Reserve.Link) (hp : p[i]? = some (VecU8.Reserve.tmpl L)) (hL : L.WF p)
    (hDr : DoReserveSpecB env p L.doReserveAndHandleGlobal.idx need) : ReserveSpecB env 1 1 p i need :=
  total hp rfl hL.doReserveAndHandleGlobal hL.s0 (by decide) (by decide) (by decide) hDr

theorem usize_total (L : VecUsize.Reserve.Link) (hp : p[i]? = some (VecUsize.Reserve.tmpl L)) (hL : L.WF p)
    (hDr : DoReserveSpecB env p L.doReserveAndHandleGlobal.idx need) : ReserveSpecB env 8 8 p i need :=
  total hp rfl hL.doReserveAndHandleGlobal hL.s0 (by decide) (by decide) (by decide) hDr

end Instances

end Rv64mc.Proof.Runtime.ReserveB

/-- info: 'Rv64mc.Proof.Runtime.ReserveB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.ReserveB.total
