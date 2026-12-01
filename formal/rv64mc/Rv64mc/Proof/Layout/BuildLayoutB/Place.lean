/-
  Rv64mc.Proof.Layout.BuildLayoutB.Place

  `build_layout` (function 45) with no abort from label 338 (`P338B`, the offsets `nK` long) to the `Layout`'s stores
  (label 457, `OkS`) or the residual's error (label 432, `ErrS`): `BuildLayoutT.sh_okR` (the first `next`, `alloc(96)`)
  and the placements loop (`nx_ok`, `ex_ok`, `st_ok`, `pl_loop`) over the callees' no-abort contracts.

  `next` aborts only on a bound check of `offsets` (`PlacementNextB.RoomB`): at the loop's head after `d` placements
  its count is `d`, and a placement is read only while kappas are left, `d < nK`, the offsets' length (`LX`). The
  placements' buffer grows (`do_reserve_and_handle`) only when full, at a capacity and a length `d < nK`, charging
  at most `plG` (`dr_sealedB`), so after `d` placements `NEXT` is at most `N3 + d plG` (`PRB`); `alloc(96)` charges
  `103`, and `plB = 103 + nK plG`.

  ## Main definitions

  * `LX`, `PRC`, `NxPreB`, `NxPostB`, `DrPreB`, `DrPostB`, `PNB`, `PSB`

  ## Main results

  * `offLen_keep`, `nx_sealedB`, `dr_sealedB`, `nx_okB`, `ex_okB`, `st_okB`, `pl_loopB`, `sh_okRB`, `place_okB`
-/

import Rv64mc.Proof.Layout.BuildLayoutB.PostInv
import Rv64mc.Proof.Layout.PlacementNextB
import Rv64mc.Proof.Layout.StateDerivedB
import Rv64mc.Proof.Runtime.DoReserveB

namespace Rv64mc.Proof.Layout.BuildLayoutB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Layout.BuildLayoutT Rv64mc.Proof.Layout.BuildLayoutInvB Rv64mc.Proof.Layout.BuildLayoutBudB
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.PlacementNextT (IterT)
open Rv64mc.Proof.Layout.PlacementNextB (offsetsLen)
open Rv64mc.Proof.Runtime.GrowAmortizedB (GrowPreB gaBudget)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-! ## The loop's states -/

/-- **The placements loop's facts besides `PR`** after `d` placements: the shunt's (`sp + 0xd8`) count `d`, the
    offsets its closure reads `nK` long, its slice's end below `NEXT`. -/
def LX (env : Env) (top : Word) (d : Nat) (M : MachineState) : Prop :=
  (M.getMem (top + 18446744073709551304#64)).toNat = d ∧ offsetsLen M (top + 18446744073709551288#64) = nK ∧
    (M.getMem (top + 18446744073709551296#64)).toNat ≤ (env.next M).toNat

/-- **The placements loop's head with no abort** after `d` placements: `PRB` and `LX`. -/
def PRC (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (N3 d : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  PRB env top ret regs m N3 d R M ∧ LX env top d M

/-- **Past `next` with no abort** after `d` placements: `PN` over `8 (nK - d)` bytes, the placements `d` long, `NEXT`
    at most `N3 + d plG`, the offsets and the end as in `LX`, and on a read the count `d + 1`. -/
def PNB (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (N3 d : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  PN env top ret regs m (8 * (nK - d)) R M ∧ (vecLen M (hPl top)).toNat = d ∧ (env.next M).toNat ≤ N3 + d * plG ∧
    offsetsLen M (top + 18446744073709551288#64) = nK ∧
    (M.getMem (top + 18446744073709551296#64)).toNat ≤ (env.next M).toNat ∧
    (M.getMem (top + 18446744073709551488#64) ≠ 2#64 → (M.getMem (top + 18446744073709551304#64)).toNat = d + 1)

/-- **At the placement's store with no abort**, the `d + 1`-th: `PS` over the bytes left, the placements `d` long,
    `NEXT` at most `N3 + (d + 1) plG`, `LX` at `d + 1`. -/
def PSB (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (N3 d : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  d < nK ∧ PS env top ret regs m (8 * (nK - (d + 1))) R M ∧ (vecLen M (hPl top)).toNat = d ∧
    (env.next M).toNat ≤ N3 + (d + 1) * plG ∧ LX env top (d + 1) M

/-! ## Facts kept -/

/-- **The offsets' length `next`'s closure reads kept** by a memory agreeing on the words from `sp` to the shunt's
    end but its cursor and count. -/
theorem offLen_keep {M M' : MachineState} {sp s it : Word} (h : IterT env M sp s it)
    (hk : ∀ a : Word, sp.toNat ≤ a.toNat → a.toNat < it.toNat + 40 → a.toNat % 8 = 0 → a.toNat ≠ it.toNat →
      a.toNat ≠ it.toNat + 16 → M'.getMem a = M.getMem a) : offsetsLen M' it = offsetsLen M it := by
  obtain ⟨⟨o1, o2⟩, hal, -, -, -, -, e1, e2, e3, v1, v2, hv, -⟩ := h
  have t24 : (it + 24#64).toNat = it.toNat + 24 := toNat_add_ofNat (by omega)
  have k24 : M'.getMem (it + 24#64) = M.getMem (it + 24#64) :=
    hk _ (by omega) (by omega) (by omega) (by omega) (by omega)
  set E := M.getMem (it + 24#64) with hE
  have kE : M'.getMem E = M.getMem E := hk _ (by omega) (by omega) (by omega) (by omega) (by omega)
  set V := M.getMem E with hV
  have hva := hv.2.1.2.1
  have q16 : (V + 16#64).toNat = V.toNat + 16 := toNat_add_ofNat (by omega)
  unfold offsetsLen
  rw [k24, kE, hk _ (by omega) (by omega) (by omega) (by omega) (by omega)]

theorem cur_endB {M : MachineState} {sp s it : Word} {d : Nat} (h : IterT env M sp s it)
    (hn : (M.getMem (it + 8#64)).toNat - (M.getMem it).toNat = 8 * (nK - d)) :
    M.getMem it = M.getMem (it + 8#64) ∨ d < nK := by
  rcases Nat.lt_or_ge d nK with h1 | h1
  · exact .inr h1
  · left
    have := h.2.2.2.1
    apply BitVec.eq_of_toNat_eq
    have : nK - d = 0 := by omega
    rw [this] at hn
    omega

/-! ## `next`'s and `do_reserve_and_handle`'s contracts in the loop -/

/-- `next`'s arguments at label 414 with no abort, sealed: `NxPre`, `LX` after `d` placements, kappas left only if
    `d < nK`. -/
@[irreducible] def NxPreB (env : Env) (top : Word) (d : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  NxPre env top r M ∧ LX env top d M ∧
    (M.getMem (top + 18446744073709551288#64) = M.getMem (top + 18446744073709551296#64) ∨ d < nK)

/-- After `next` with no abort, sealed: `NxPost`, on a read the count one higher, `NEXT` kept. -/
@[irreducible] def NxPostB (env : Env) (top : Word) (r : Reg → Word) (M : MachineState) (r' : Reg → Word)
    (M' : MachineState) : Prop :=
  NxPost top r M r' M' ∧
    (M.getMem (top + 18446744073709551288#64) ≠ M.getMem (top + 18446744073709551296#64) →
      M'.getMem (top + 18446744073709551304#64) = M.getMem (top + 18446744073709551304#64) + 1#64) ∧
    (env.next M').toNat ≤ (env.next M).toNat

/-- **`next`'s no-abort contract at label 414**, from `NxPreB` to `NxPostB`, writing at most `NxOut`. -/
theorem nx_sealedB {p : Lprog (Op Reg) Reg} {j needN d : Nat} {top : Word}
    (hnx : HoldsT env p j needN (PlacementNextB.PreB env)
      (fun r m r' m' => PlacementNextB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      PlacementNextT.OutT)
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (h16 : top.toNat % 16 = 0) :
    HoldsT env p j needN (NxPreB env top d) (NxPostB env top) (NxOut top) := by
  have q1 : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  have q2 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := top_sub rfl (by omega)
  have q3 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := top_sub rfl (by omega)
  have q4 : (top + 18446744073709551384#64).toNat = top.toNat - 232 := top_sub rfl (by omega)
  have e8 : top + 18446744073709551288#64 + 8#64 = top + 18446744073709551296#64 := by rw [BitVec.add_assoc]; rfl
  have e16 : top + 18446744073709551288#64 + 16#64 = top + 18446744073709551304#64 := by rw [BitVec.add_assoc]; rfl
  have e32 : top + 18446744073709551288#64 + 32#64 = top + 18446744073709551320#64 := by rw [BitVec.add_assoc]; rfl
  refine Isa.TContract.mono hnx (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold NxPreB at hcp
    obtain ⟨hcp, ⟨hd, hoff, hend⟩, hcur⟩ := hcp
    unfold NxPre at hcp
    obtain ⟨r2, r10, r11, w32, hI⟩ := hcp
    have hle := hI.2.2.2.1
    rw [e8] at hle
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold PlacementNextT.PreT PlacementNextT.StackObj
      rw [r2, r10, r11, q1, q2]
      exact ⟨⟨by omega, by omega⟩, by omega, hI⟩
    · unfold PlacementNextB.RoomB
      rw [r11, e8, e16]
      rcases hcur with h0 | hlt
      · exact .inl h0
      · refine .inr ⟨by rw [hoff]; decide, by rw [hoff, hd]; exact hlt, .inl ?_⟩
        omega
    · rw [r10, r11, q2, q3]; omega
    · rw [r11, e32, w32, q3, q4]; omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold NxPreB at hcp
    obtain ⟨hcp, -, -⟩ := hcp
    unfold NxPre at hcp
    obtain ⟨-, r10, r11, w32, -⟩ := hcp
    obtain ⟨⟨hP, hinc⟩, hN⟩ := hP
    refine ⟨⟨ha, ⟨hf.1, hf.2.1, fun a hna => hf.2.2 a fun hw => hna ?_⟩, hst, ?_⟩, hc⟩
    · rcases hw with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · refine .inr (.inr (.inr ?_))
        unfold PlacementNextT.OutT at h
        rw [r10, r11, e16, e32, w32] at h
        exact h
    · unfold NxPostB NxPost
      unfold PlacementNextT.PostT at hP
      rw [r10, r11, e8] at hP
      rw [r11, e8, e16] at hinc
      exact ⟨hP, hinc, by omega⟩

/-- `do_reserve_and_handle`'s arguments at label 425 with no abort, sealed: `DrPre`, the placements full at `d < nK`,
    `NEXT` at most `N3 + d plG`, the heap's room `N3 + nK plG`. -/
@[irreducible] def DrPreB (env : Env) (top : Word) (N3 d : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  DrPre env top r M ∧ (vecCap M (hPl top)).toNat = d ∧ (vecLen M (hPl top)).toNat = d ∧ d < nK ∧
    (env.next M).toNat ≤ N3 + d * plG ∧ N3 + nK * plG ≤ env.heapEnd.toNat

/-- After `do_reserve_and_handle` with no abort, sealed: `DrPost`, `NEXT` at most `plG` higher. -/
@[irreducible] def DrPostB (env : Env) (top : Word) (r : Reg → Word) (M : MachineState) (r' : Reg → Word)
    (M' : MachineState) : Prop :=
  DrPost env top r M r' M' ∧ (env.next M').toNat ≤ (env.next M).toNat + plG

/-- A growth at a capacity and a length `d < nK` charges at most `plG`. -/
theorem ga_leB {d : Nat} (h : d < nK) : (2 * d + d + 1 + 8) * 24 + 7 ≤ plG := by
  unfold plG
  have : 2 * d + d + 1 + 8 ≤ 2 * nK + nK + 1 + 8 := by omega
  exact Nat.add_le_add_right (Nat.mul_le_mul_right 24 this) 7

/-- The room for a growth after `d < nK` placements. -/
theorem room_stepB {n N3 d H g : Nat} (hd : d < nK) (hn : n ≤ N3 + d * plG) (hr : N3 + nK * plG ≤ H)
    (hg : g ≤ plG) : n + g ≤ H := by
  have := Nat.mul_le_mul_right plG (show d + 1 ≤ nK by omega)
  rw [Nat.succ_mul] at this
  generalize d * plG = A at *
  generalize nK * plG = C at *
  omega

/-- **`do_reserve_and_handle`'s no-abort contract at label 425**, from `DrPreB` to `DrPostB`, writing at most
    `DrOut`. -/
theorem dr_sealedB {p : Lprog (Op Reg) Reg} {j needD N3 d : Nat} {top : Word}
    (hdr : HoldsT env p j needD (GrowPreB env)
      (fun r m r' m' => Runtime.DoReserveB.DoReservePostB env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + gaBudget r m) GrowOut)
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) :
    HoldsT env p j needD (DrPreB env top N3 d) (DrPostB env top) (DrOut top) := by
  have hH : (hPl top).toNat = top.toNat - 176 := top_sub rfl (by omega)
  have hS : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  have hga : ∀ (r : Reg → Word) (M : MachineState), r .x10 = hPl top → r .x11 = vecLen M (hPl top) →
      r .x12 = 1#64 → r .x14 = 24#64 → (vecCap M (hPl top)).toNat = d → (vecLen M (hPl top)).toNat = d →
      gaBudget r M = (2 * d + d + 1 + 8) * 24 + 7 := fun r M r10 r11 r12 r14 hc hl => by
    unfold gaBudget
    rw [r10, r11, r12, r14, Runtime.GrowOne.rvCapAt_eq, ← vecCap_eq, hc, hl]
    rfl
  refine Isa.TContract.mono hdr (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold DrPreB at hcp
    obtain ⟨hcp, hcd, hld, hd, hn, hr⟩ := hcp
    unfold DrPre at hcp
    obtain ⟨r2, r10, r11, r12, r13, r14, hV⟩ := hcp
    have hR := hV.2.1
    have ⟨_, _, hb, hcap⟩ := hR
    have hg := hga r M' r10 r11 r12 r14 hcd hld
    have hgl := ga_leB hd
    have hd' : d < 158 := hd
    have h16 : Layouts.RawVecInner.byteSize = 16 := rfl
    refine ⟨?_, ?_, by rw [r13, r14]; decide, by rw [r11, r12, hld]; simp, ?_⟩
    · unfold Runtime.GrowAmortizedT.GrowPreT GrowPre
      rw [r2, r10, r13, r14]
      refine ⟨⟨⟨.inr (by omega), by omega⟩, by decide, by decide, by decide, ?_, hcap⟩, hR⟩
      exact hb.imp id fun h => h.2.1
    · rw [r10, r11, r12, r14, Runtime.GrowOne.rvCapAt_eq, ← vecCap_eq, hcd, hld]
      simp only [BitVec.toNat_ofNat]
      omega
    · unfold Fits; rw [hg]; exact room_stepB hd hn hr hgl
  · have hcp := hpre.1.2.2.2.2.1
    unfold DrPreB at hcp
    obtain ⟨hcp, hcd, hld, hd, -, -⟩ := hcp
    unfold DrPre at hcp
    obtain ⟨-, r10, r11, r12, -, r14, -⟩ := hcp
    obtain ⟨⟨⟨⟨g1, g2, -⟩, hR⟩, -⟩, hN⟩ := hP
    rw [hga r M' r10 r11 r12 r14 hcd hld] at hN
    have hgl := ga_leB hd
    simp only [r10, r11, r12, r14] at g1 g2 hR
    refine ⟨⟨ha, ⟨hf.1, hf.2.1, fun a hna => hf.2.2 a fun hw => hna ?_⟩, hst, ?_⟩, hc⟩
    · rcases hw with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · refine .inr (.inr (.inr ?_))
        unfold GrowOut at h
        rw [r10, Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq] at h
        exact h
    · unfold DrPostB DrPost
      simp only [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq] at g1 g2
      exact ⟨⟨by simpa [vecCap_eq] using g1, by simpa [vecCap_eq, vecPtr_eq] using g2, by simpa using hR⟩,
        by omega⟩

/-! ## The loop -/

theorem cnt_succB {c : Word} {d : Nat} (h : c.toNat = d) (hd : d < nK) : (c + 1#64).toNat = d + 1 := by
  have : d < 158 := hd
  rw [toNat_add_ofNat (by omega), h]

theorem nx_leB {a b N3 d : Nat} (h1 : a ≤ b) (h2 : b ≤ N3 + d * plG) : a ≤ N3 + d * plG := Nat.le_trans h1 h2

theorem nx_succB {a N3 d : Nat} (h : a ≤ N3 + d * plG) : a ≤ N3 + (d + 1) * plG := by
  rw [Nat.succ_mul]; omega

theorem nx_growB {a b N3 d : Nat} (h1 : a ≤ b + plG) (h2 : b ≤ N3 + d * plG) : a ≤ N3 + (d + 1) * plG := by
  rw [Nat.succ_mul]; omega

private theorem s544B (t : Nat) : t + 544 - 544 = t := by omega
private theorem s328B (t : Nat) : t + 544 - 328 = t + 216 := by omega
private theorem s128B (t : Nat) : t + 544 - 128 = t + 416 := by omega
private theorem s312B (t : Nat) : t + 544 - 312 = t + 232 := by omega
private theorem s232B (t : Nat) : t + 544 - 232 = t + 312 := by omega

/-- The words `next`'s shunt at `sp + 0xd8` keeps, from those `next` at label 414 keeps. -/
theorem hk_ofB {M X : MachineState} {top : Word} (hlim : env.stackLimit.toNat + 544 ≤ top.toNat)
    (rd : ∀ a : Word, top.toNat - 544 ≤ a.toNat → a.toNat % 8 = 0 → a.toNat < top.toNat - 128 →
      a.toNat ≠ top.toNat - 328 → a.toNat ≠ top.toNat - 312 → a.toNat ≠ top.toNat - 232 → X.getMem a = M.getMem a) :
    ∀ a : Word, (top + 18446744073709551072#64).toNat ≤ a.toNat →
      a.toNat < (top + 18446744073709551288#64).toNat + 40 → a.toNat % 8 = 0 →
      a.toNat ≠ (top + 18446744073709551288#64).toNat → a.toNat ≠ (top + 18446744073709551288#64).toNat + 16 →
      X.getMem a = M.getMem a := fun a h1 h3 h4 h5 h6 => by
  have q544 : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  have q288 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := top_sub rfl (by omega)
  rw [q544] at h1; rw [q288] at h3 h5 h6
  obtain ⟨t, ht⟩ : ∃ t, top.toNat = t + 544 := ⟨top.toNat - 544, by omega⟩
  rw [ht] at h1 h3 h5 h6 rd
  simp only [s544B, s328B, s128B, s312B, s232B] at h1 h3 h5 h6 rd
  clear q544 q288 ht hlim
  exact rd a h1 h4 (by omega) h5 (by omega) (by omega)

set_option rv_sym.heap true in
/-- **`next` with no abort** (pc 822 to 830): from the loop's head after `d` placements to past the call. -/
theorem nx_okB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN : Nat} (hnN : 544 + needN ≤ need)
    (hnx : HoldsT env p L.next.idx needN (PlacementNextB.PreB env)
      (fun r m r' m' => PlacementNextB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      PlacementNextT.OutT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {N3 d : Nat}
    (h830 : ∀ R M, PNB env top ret regs m N3 d R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 830, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PRC env top ret regs m N3 d R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 822, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨⟨hdK, ⟨⟨M0, MT, B, hc, hp', hl, r2, r19, r24, r9, hSF, hFr, hV, hVf, r22, r21, r8, hIt, hn⟩, hw⟩,
    hLen, hNx⟩, hX⟩
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hM := hFr.mem
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hnxS := nx_sealedB (d := d) (top := top) hnx hlim htl h16
  have e8 : top + 18446744073709551288#64 + 8#64 = top + 18446744073709551296#64 := by rw [BitVec.add_assoc]; rfl
  have hce := cur_endB (d := d) hIt (by rw [e8]; exact hn)
  rw [e8] at hce
  replace hSF := fun _ : True => hSF
  replace hFr := fun _ : True => hFr
  replace hV := fun _ : True => hV
  replace hVf := fun _ : True => hVf
  replace hIt := fun _ : True => hIt
  replace hw := fun _ : True => hw
  replace hn := fun _ : True => hn
  replace hX := fun _ : True => hX
  replace hce := fun _ : True => hce
  replace hLen := fun _ : True => hLen
  replace hNx := fun _ : True => hNx
  rv_introT r2
  rv_symT hp stop [830] with [hL, hnN] using [hnxS]
  · unfold NxPreB NxPre
    exact ⟨⟨by rw [up1, Tactic.rf_get_x2], by rw [up1, Tactic.rf_get_x10], by rw [up1, Tactic.rf_get_x11],
      hw trivial, hIt trivial⟩, hX trivial, hce trivial⟩
  have q488 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := top_sub rfl (by omega)
  have q288 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := top_sub rfl (by omega)
  have q304 : (top + 18446744073709551304#64).toNat = top.toNat - 312 := top_sub rfl (by omega)
  have q384 : (top + 18446744073709551384#64).toNat = top.toNat - 232 := top_sub rfl (by omega)
  have hno : ∀ a : Word, NxOut top (fun _ => 0#64) M a → (top.toNat - 128 ≤ a.toNat ∧ a.toNat < top.toNat - 104) ∨
      (top.toNat - 328 ≤ a.toNat ∧ a.toNat < top.toNat - 320) ∨
      (top.toNat - 312 ≤ a.toNat ∧ a.toNat < top.toNat - 304) ∨
      (top.toNat - 232 ≤ a.toNat ∧ a.toNat < top.toNat - 224) := fun a => by
    unfold NxOut InRange; rw [q488, q288, q304, q384]; omega
  obtain ⟨F1, rd1⟩ := Fr.call hlim (hFr trivial) hret1_14 (fun a ha => by have := hno a ha; omega)
    (fun a ha ho => keep1_1 a ha ho) hret1_17 hret1_15
  have rd1' : ∀ a : Word, top.toNat - 544 ≤ a.toNat → a.toNat % 8 = 0 → a.toNat < top.toNat - 128 →
      a.toNat ≠ top.toNat - 328 → a.toNat ≠ top.toNat - 312 → a.toNat ≠ top.toNat - 232 →
      MachineState.getMem m1 a = M.getMem a := fun a h1 h2 h3 h4 h5 h6 =>
    rd1 a h1 fun ho => by have := hno a ho; omega
  have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := hret1_14.1
  unfold NxPostB at hret1_16
  obtain ⟨hpost, hinc, hnx1⟩ := hret1_16
  have hH : (hPl top).toNat = top.toNat - 176 := top_sub rfl (by omega)
  have hH8 : (hPl top + 8#64).toNat = top.toNat - 168 := by rw [toNat_add_ofNat (by omega), hH]; omega
  have hH16 : (hPl top + 16#64).toNat = top.toNat - 160 := by rw [toNat_add_ofNat (by omega), hH]; omega
  have k0 := rd1' (hPl top) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have k8 := rd1' (hPl top + 8#64) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have k16 := rd1' (hPl top + 16#64) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have ec : vecCap m1 (hPl top) = vecCap M (hPl top) := by rw [vecCap_eq, vecCap_eq, k0]
  have ep : vecPtr m1 (hPl top) = vecPtr M (hPl top) := by rw [vecPtr_eq, vecPtr_eq, k8]
  have el : vecLen m1 (hPl top) = vecLen M (hPl top) := by rw [vecLen_eq, vecLen_eq, k16]
  have hV1 : VecT env m1 (hPl top) 24 := CloneFormsT.vecT_copy (hV trivial) (hV trivial).1 (by omega) hn1 k0 k8 k16
  have q320 : (top + 18446744073709551320#64).toNat = top.toNat - 296 := top_sub rfl (by omega)
  have hw1 := rd1' (top + 18446744073709551320#64) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have q296 : (top + 18446744073709551296#64).toNat = top.toNat - 320 := top_sub rfl (by omega)
  have k296 := rd1' (top + 18446744073709551296#64) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have hkk := hk_ofB hlim rd1'
  obtain ⟨hcnt, hoff, hend⟩ := hX trivial
  refine h830 _ _ ⟨⟨M0, MT, B, hc, hp', hl, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x19, r19],
    by rw [Tactic.rf_get_x24, r24], by rw [Tactic.rf_get_x9, r9], hSF trivial, F1, hV1, ?dj, ?g22, ?g21, ?g8, ?gw,
    ?adv⟩, by rw [el]; exact hLen trivial, nx_leB hnx1 (hNx trivial), by rw [offLen_keep (hIt trivial) hkk]; exact hoff,
    by rw [k296]; omega, ?cnt⟩
  case dj => rw [ec, ep]; exact hVf trivial
  case g22 => rw [Tactic.rf_get_x22, ep, r22]
  case g21 => rw [Tactic.rf_get_x21, el, r21]
  case g8 => rw [Tactic.rf_get_x8, Tactic.rf_get_x21, r8]
  case gw => rw [hw1]; exact hw trivial
  case cnt =>
    intro h2
    unfold NxPost at hpost
    have hlt := (hpost.resolve_left h2).1
    rw [hinc (fun h => by rw [h] at hlt; omega)]
    exact cnt_succB hcnt (by have := hn trivial; omega)
  case adv =>
    intro h2
    unfold NxPost at hpost
    obtain ⟨hlt, hcur⟩ := hpost.resolve_left h2
    have hm := (hIt trivial).2.2.2.2.1
    rw [e8] at hm
    have := (M.getMem (top + 18446744073709551296#64)).isLt
    have ec8 : (M.getMem (top + 18446744073709551288#64) + 8#64).toNat =
        (M.getMem (top + 18446744073709551288#64)).toNat + 8 := toNat_add_ofNat (by omega)
    have hn' := hn trivial
    refine ⟨iterT_upd (hIt trivial) hkk (.inr ⟨?_, hcur⟩) hn1, ?_, by omega⟩
    · rw [e8]; exact hlt
    · rw [k296, hcur, ec8]; omega

set_option rv_sym.heap true in
/-- **The `d + 1`-th placement's store with no abort** (pc 802 to 822): `st_ok`, the count, the offsets and the end
    kept. -/
theorem st_okB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (_hL : L.WF p)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0) {N3 d : Nat}
    (h822 : ∀ R M, PRC env top ret regs m N3 (d + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 822, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PSB env top ret regs m N3 d R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 802, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨hdK, ⟨M0, MT, B, hc, hp', hl, r2, r19, r24, r9, hSF, hFr, hV, hP0, r22, r21, hlt, r8, hw, hIt, hn⟩,
    hLen, hNx, hX⟩
  have htl := hW.top_le
  have hM := hFr.mem
  have hnM := hM.1.2.1
  have hlay := env.layout
  obtain ⟨-, -, hcap⟩ := FormReprT.vecT_buf hV
  have hb := PairFormT.vecT_bufCap hV
  have hc0 : (vecCap M (hPl top)).toNat ≠ 0 := by omega
  obtain ⟨g1, g2, g3⟩ := hb.resolve_left hc0
  unfold Env.Live at g2
  have hx8 : (R .x8).toNat = 24 * (R .x21).toNat := by rw [r8, BitVec.toNat_ofNat]; omega
  have hA : (R .x22 + R .x8).toNat = (vecPtr M (hPl top)).toNat + 24 * (R .x21).toNat := by
    rw [BitVec.toNat_add, hx8, r22]; omega
  have hroom : (vecPtr M (hPl top)).toNat + 24 * (R .x21).toNat + 24 ≤ (env.next M).toNat := by
    have := Nat.mul_le_mul_left 24 (show (R .x21).toNat + 1 ≤ (vecCap M (hPl top)).toNat by omega)
    omega
  have hal : (R .x22 + R .x8).toNat % 8 = 0 := by rw [hA]; omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  replace hSF := fun _ : True => hSF
  replace hFr := fun _ : True => hFr
  replace hV := fun _ : True => hV
  replace hIt := fun _ : True => hIt
  replace hX := fun _ : True => hX
  replace hLen := fun _ : True => hLen
  replace hNx := fun _ : True => hNx
  rv_introT r2
  rv_symT hp stop [822] with [_hL]
  have a8 : (R .x22 + R .x8 + 8#64).toNat = (R .x22 + R .x8).toNat + 8 := toNat_add_ofNat (by omega)
  have a16 : (R .x22 + R .x8 + 16#64).toNat = (R .x22 + R .x8).toNat + 16 := toNat_add_ofNat (by omega)
  have q456 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := top_sub rfl (by omega)
  obtain ⟨F1, n1⟩ := Fr.fresh hlim (a := R .x22 + R .x8 + 16#64) (v := M.getMem (top + 18446744073709551504#64))
    (by omega) (by omega) (hFr trivial)
  obtain ⟨F2, n2⟩ := Fr.fresh hlim (a := R .x22 + R .x8 + 8#64) (v := M.getMem (top + 18446744073709551496#64))
    (by omega) (by rw [n1]; omega) F1
  obtain ⟨F3, n3⟩ := Fr.fresh hlim (a := R .x22 + R .x8) (v := M.getMem (top + 18446744073709551488#64))
    (by omega) (by rw [n2, n1]; omega) F2
  have F4 := Fr.slot hlim (c := 18446744073709551456#64) (v := R .x21 + 1#64) (by decide) (by decide) F3
  generalize hM1 : (((M.setMem (R .x22 + R .x8 + 16#64) (M.getMem (top + 18446744073709551504#64))).setMem
      (R .x22 + R .x8 + 8#64) (M.getMem (top + 18446744073709551496#64))).setMem
      (R .x22 + R .x8) (M.getMem (top + 18446744073709551488#64))).setMem
      (top + 18446744073709551456#64) (R .x21 + 1#64) = M1 at F4
  have nM1 : env.next M1 = env.next M := by rw [← hM1, next_slot hlim (by decide), n3, n2, n1]
  have rd : ∀ a : Word, top.toNat - 544 ≤ a.toNat → a.toNat ≠ top.toNat - 160 → M1.getMem a = M.getMem a := by
    intro a h1 h2
    rw [← hM1, get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega)]
  have rdc : ∀ c : Word, 18446744073709551072 ≤ c.toNat → c.toNat ≠ 18446744073709551456 →
      M1.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    have := c.isLt
    have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
    exact rd _ (by omega) (by omega)
  have l16 : M1.getMem (top + 18446744073709551456#64) = R .x21 + 1#64 := by
    rw [← hM1, MachineState.getMem_setMem_eq]
  have hl1 : (R .x21 + 1#64).toNat = (R .x21).toNat + 1 := toNat_add_ofNat (by omega)
  have eH8 : hPl top + 8#64 = top + 18446744073709551448#64 := by rw [BitVec.add_assoc]; rfl
  have eH16 : hPl top + 16#64 = top + 18446744073709551456#64 := by rw [BitVec.add_assoc]; rfl
  have c0 : M1.getMem (hPl top) = vecCap M (hPl top) := by rw [vecCap_eq, rdc _ (by decide) (by decide)]
  have p8 : M1.getMem (hPl top + 8#64) = vecPtr M (hPl top) := by
    rw [vecPtr_eq, eH8, rdc _ (by decide) (by decide)]
  have v16 : M1.getMem (hPl top + 16#64) = R .x21 + 1#64 := by rw [eH16, l16]
  have ec : vecCap M1 (hPl top) = vecCap M (hPl top) := by rw [vecCap_eq, c0]
  have ep : vecPtr M1 (hPl top) = vecPtr M (hPl top) := by rw [vecPtr_eq, p8]
  have el : vecLen M1 (hPl top) = R .x21 + 1#64 := by rw [vecLen_eq, v16]
  have hq1 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := top_sub rfl (by omega)
  have hq2 : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  obtain ⟨hcnt, hoff, hend⟩ := hX trivial
  refine h822 _ _ ⟨⟨by omega, ⟨⟨M0, MT, B, hc, hp', hl, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x19, r19],
    by rw [Tactic.rf_get_x24, r24], by rw [Tactic.rf_get_x9, r9], hSF trivial, F4, ?vt, ?dj, ?g22, ?g21, ?g8, ?it,
    ?gn⟩, ?gw⟩, ?len, by rw [nM1]; exact hNx trivial⟩, ?cnt, ?off, ?en⟩
  case vt =>
    have hH : (hPl top).toNat = top.toNat - 176 := top_sub rfl (by omega)
    have hH' : (top + 18446744073709551440#64).toNat = top.toNat - 176 := hH
    have hw24 : InWin env (hPl top) 24 := .inr ⟨by omega, by omega⟩
    exact vecT_of hw24 (by omega) c0 p8 v16 (hb.mono (by rw [nM1])) (by omega) hcap
  case dj => right; rw [ep]; exact hP0
  case g22 => rw [Tactic.rf_get_x22, ep, r22]
  case g21 => rw [Tactic.rf_get_x21, el]
  case g8 =>
    rw [Tactic.rf_get_x8, Tactic.rf_get_x21, hl1]
    apply BitVec.eq_of_toNat_eq
    have := Nat.mul_le_mul_left 24 (show (R .x21).toNat + 1 ≤ (vecCap M (hPl top)).toNat by omega)
    rw [BitVec.toNat_add, hx8, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  case it =>
    refine iterT_upd (hIt trivial) (fun a h1 h2 _ _ _ => rd a (by omega) (by omega)) (.inl ?_) (by rw [nM1])
    exact rdc _ (by decide) (by decide)
  case gn => rw [rdc _ (by decide) (by decide), rdc _ (by decide) (by decide)]; exact hn
  case gw => rw [rdc _ (by decide) (by decide)]; exact hw
  case len => rw [el, hl1, r21, hLen trivial]
  case cnt => rw [rdc _ (by decide) (by decide)]; exact hcnt
  case off =>
    rw [offLen_keep (hIt trivial) (fun a h1 h2 _ _ _ => rd a (by omega) (by omega))]; exact hoff
  case en => rw [rdc _ (by decide) (by decide), nM1]; exact hend

theorem n8_eqB {d : Nat} : 8 * (nK - d) - 8 = 8 * (nK - (d + 1)) := by omega

set_option rv_sym.heap true in
/-- **The loop's exits with no abort** (pc 830 to 802, 864 or 914): `ex_ok`, the buffer full only at `d < nK`
    placements, so that its growth fits (`dr_sealedB`). -/
theorem ex_okB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD : Nat} (hnD : 544 + needD ≤ need)
    (hdr : HoldsT env p L.doReserveAndHandleGlobal.idx needD (GrowPreB env)
      (fun r m r' m' => Runtime.DoReserveB.DoReservePostB env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + gaBudget r m) GrowOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {N3 d : Nat} (hroom3 : N3 + nK * plG ≤ env.heapEnd.toNat)
    (h802 : ∀ R M, PSB env top ret regs m N3 d R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 802, ret, top⟩ :: rest, R, M⟩)
    (h914 : ∀ R M, OkS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩)
    (h864 : ∀ R M, ErrS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 864, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PNB env top ret regs m N3 d R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 830, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨⟨M0, MT, B, hcw, hp', hl, r2, r19, r24, r9, hSF, hFr, hV, hVf, r22, r21, r8, hw, hadv⟩, hLen, hNx,
    hoff, hend, hcnt⟩
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hM := hFr.mem
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hdrS := dr_sealedB (N3 := N3) (d := d) (top := top) hdr hlim
  obtain ⟨-, hle, hcap⟩ := FormReprT.vecT_buf hV
  have hb := PairFormT.vecT_bufCap hV
  replace hSF := fun _ : True => hSF
  replace hFr := fun _ : True => hFr
  replace hV := fun _ : True => hV
  replace hVf := fun _ : True => hVf
  replace hw := fun _ : True => hw
  replace hadv := fun _ : True => hadv
  replace hb := fun _ : True => hb
  replace hLen := fun _ : True => hLen
  replace hNx := fun _ : True => hNx
  replace hoff := fun _ : True => hoff
  replace hend := fun _ : True => hend
  replace hcnt := fun _ : True => hcnt
  replace hroom3 := fun _ : True => hroom3
  rv_introT r2
  rv_symT hp stop [802, 864, 866, 914] with [hL, hnD] using [hdrS]
  · -- `cap = -1`: no vector has it
    exfalso
    rw [vecCap_eq, ‹M.getMem (top + 18446744073709551440#64) = 18446744073709551615#64›] at hcap
    simp at hcap
  · have hb' := hb trivial
    rw [vecCap_eq, vecPtr_eq, show hPl top + 8#64 = top + 18446744073709551448#64 by rw [BitVec.add_assoc]; rfl]
      at hb'
    refine h914 _ _ ⟨M0, MT, B, hcw, hp', hl, by rw [Tactic.rf_get_x2], ?_, by rw [Tactic.rf_get_x19, r19],
      by rw [Tactic.rf_get_x24, r24], hSF trivial, hFr trivial, by rw [Tactic.rf_get_x9, Tactic.rf_get_x8]; exact hb',
      by rw [Tactic.rf_get_x9, Tactic.rf_get_x21, r21, ← vecCap_eq]; exact hle,
      by rw [Tactic.rf_get_x9, ← vecCap_eq]; exact hcap⟩
    rw [Tactic.rf_get_x22, (hFr trivial).lo hlim (by decide) (by decide)]
    exact (hSF trivial).2.1.2.1
  · refine h864 _ _ ⟨M0, MT, B, hcw, hp', hl, by rw [Tactic.rf_get_x2], ?_, hSF trivial, hFr trivial⟩
    rw [Tactic.rf_get_x22, (hFr trivial).lo hlim (by decide) (by decide)]
    exact (hSF trivial).2.1.2.1
  all_goals
    have hne : M.getMem (top + 18446744073709551488#64) ≠ 2#64 := by rwa [← r9]
    obtain ⟨hIt, hn8, hlt8⟩ := hadv trivial hne
    rw [n8_eqB] at hn8
    have hdlt : d < nK := by omega
  · -- room: the store
    have hlt : (vecLen M (hPl top)).toNat < (vecCap M (hPl top)).toNat := by
      rw [← r21]
      have : R .x21 ≠ vecCap M (hPl top) := by rwa [vecCap_eq]
      have : (R .x21).toNat ≠ (vecCap M (hPl top)).toNat := fun h => this (BitVec.eq_of_toNat_eq h)
      rw [r21] at this ⊢; omega
    refine h802 _ _ ⟨hdlt, ⟨M0, MT, B, hcw, hp', hl, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x19, r19],
      by rw [Tactic.rf_get_x24, r24], by rw [Tactic.rf_get_x9, r9], hSF trivial, hFr trivial, hV trivial,
      (hVf trivial).resolve_left (by omega), by rw [Tactic.rf_get_x22, r22], by rw [Tactic.rf_get_x21, r21],
      by rw [Tactic.rf_get_x21, r21]; exact hlt, by rw [Tactic.rf_get_x8, Tactic.rf_get_x21, r8], hw trivial, hIt,
      hn8⟩, hLen trivial, nx_succB (hNx trivial), hcnt trivial hne, hoff trivial, hend trivial⟩
  · unfold DrPreB DrPre
    refine ⟨⟨by rw [up1, Tactic.rf_get_x2], by rw [up1, Tactic.rf_get_x10], by rw [up1, Tactic.rf_get_x11, r21],
      by rw [up1, Tactic.rf_get_x12], by rw [up1, Tactic.rf_get_x13], by rw [up1, Tactic.rf_get_x14],
      hV trivial⟩, ?_, hLen trivial, hdlt, hNx trivial, hroom3 trivial⟩
    rw [vecCap_eq, ← ‹R .x21 = M.getMem (top + 18446744073709551440#64)›, r21]
    exact hLen trivial
  · -- full: `do_reserve_and_handle`, then the store
    have hH : (hPl top).toNat = top.toNat - 176 := top_sub rfl (by omega)
    have hH8 : (hPl top + 8#64).toNat = top.toNat - 168 := by rw [toNat_add_ofNat (by omega), hH]; omega
    have hH16 : (hPl top + 16#64).toNat = top.toNat - 160 := by rw [toNat_add_ofNat (by omega), hH]; omega
    have hdo : ∀ a : Word, DrOut top (fun _ => 0#64) M a → a.toNat = top.toNat - 176 ∨ a.toNat = top.toNat - 168 :=
      fun a ha => by rcases ha with rfl | rfl <;> omega
    obtain ⟨F1, rd1⟩ := Fr.call hlim (hFr trivial) hret1_14 (fun a ha => by have := hdo a ha; omega)
      (fun a ha ho => keep1_1 a ha ho) hret1_17 hret1_15
    have rd1' : ∀ a : Word, top.toNat - 544 ≤ a.toNat → a.toNat ≠ top.toNat - 176 → a.toNat ≠ top.toNat - 168 →
        MachineState.getMem m1 a = M.getMem a := fun a h1 h2 h3 =>
      rd1 a h1 fun ho => by have := hdo a ho; omega
    unfold DrPostB DrPost at hret1_16
    obtain ⟨⟨g1, ⟨g2, g3⟩, g4⟩, gN⟩ := hret1_16
    have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := hret1_14.1
    have k16 := rd1' (hPl top + 16#64) (by omega) (by omega) (by omega)
    have el : vecLen m1 (hPl top) = vecLen M (hPl top) := by rw [vecLen_eq, vecLen_eq, k16]
    have hV1 : VecT env m1 (hPl top) 24 := ⟨(hV trivial).1, g4, by rw [el]; omega⟩
    have hP0 := (Fr.get (hFr trivial)).2.1
    have q320 : (top + 18446744073709551320#64).toNat = top.toNat - 296 := top_sub rfl (by omega)
    have hq1 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := top_sub rfl (by omega)
    have q296 : (top + 18446744073709551296#64).toNat = top.toNat - 320 := top_sub rfl (by omega)
    have q304 : (top + 18446744073709551304#64).toNat = top.toNat - 312 := top_sub rfl (by omega)
    have hkk : ∀ a : Word, (top + 18446744073709551072#64).toNat ≤ a.toNat →
        a.toNat < (top + 18446744073709551288#64).toNat + 40 → a.toNat % 8 = 0 →
        a.toNat ≠ (top + 18446744073709551288#64).toNat →
        a.toNat ≠ (top + 18446744073709551288#64).toNat + 16 → MachineState.getMem m1 a = M.getMem a :=
      fun a h1 h3 _ _ _ => rd1' a (by rw [top_sub (k := 544) rfl (by omega)] at h1; exact h1)
        (by rw [hq1] at h3; omega) (by rw [hq1] at h3; omega)
    refine h802 _ _ ⟨hdlt, ⟨M0, MT, B, hcw, hp', hl, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x19, r19],
      by rw [Tactic.rf_get_x24, r24], by rw [Tactic.rf_get_x9, r9], hSF trivial, F1, hV1, by omega, ?_,
      by rw [Tactic.rf_get_x21, r21, el], by rw [Tactic.rf_get_x21, r21]; omega,
      by rw [Tactic.rf_get_x8, Tactic.rf_get_x21, r8], ?_, ?_, ?_⟩, by rw [el]; exact hLen trivial,
      nx_growB gN (hNx trivial), ?_, by rw [offLen_keep hIt hkk]; exact hoff trivial, ?_⟩
    · rw [Tactic.rf_get_x22, vecPtr_eq, show hPl top + 8#64 = top + 18446744073709551448#64 by
        rw [BitVec.add_assoc]; rfl]
    · rw [rd1' _ (by omega) (by omega) (by omega)]; exact hw trivial
    · refine iterT_upd hIt (fun a h1 _ _ _ _ => rd1' a ?_ ?_ ?_) (.inl ?_) hn1
      · rw [top_sub (k := 544) rfl (by omega)] at h1; exact h1
      all_goals first | (rw [hq1] at *; omega) | exact rd1' _ (by omega) (by omega) (by omega)
    · rw [rd1' _ (by omega) (by omega) (by omega), rd1' _ (by omega) (by omega) (by omega)]; exact hn8
    · rw [rd1' _ (by omega) (by omega) (by omega)]; exact hcnt trivial hne
    · rw [rd1' _ (by omega) (by omega) (by omega)]; exact Nat.le_trans (hend trivial) hn1

theorem n8_ltB {d : Nat} (h : d < nK) : 8 * (nK - (d + 1)) < 8 * (nK - d) := by omega

/-- **The placements loop with no abort**, from its head after `d` placements (pc 822) to the residual's error
    (pc 864) or the `Layout`'s stores (pc 914), the heap's room `N3 + nK plG`. -/
theorem pl_loopB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needD : Nat} (hnN : 544 + needN ≤ need) (hnD : 544 + needD ≤ need)
    (hnx : HoldsT env p L.next.idx needN (PlacementNextB.PreB env)
      (fun r m r' m' => PlacementNextB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      PlacementNextT.OutT)
    (hdr : HoldsT env p L.doReserveAndHandleGlobal.idx needD (GrowPreB env)
      (fun r m r' m' => Runtime.DoReserveB.DoReservePostB env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + gaBudget r m) GrowOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {N3 : Nat} (hroom3 : N3 + nK * plG ≤ env.heapEnd.toNat)
    (h914 : ∀ R M, OkS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩)
    (h864 : ∀ R M, ErrS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 864, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, PRC env top ret regs m N3 d R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 822, ret, top⟩ :: rest, R, M⟩ := by
  intro d R M hI
  refine Total.loop (I := rvIsa) (fun n R M => ∃ d, n = 8 * (nK - d) ∧ PRC env top ret regs m N3 d R M)
    (fun n R M hI ih => ?_) (8 * (nK - d)) R M ⟨d, rfl, hI⟩
  obtain ⟨d, rfl, hI⟩ := hI
  exact nx_okB hp hL hnN hnx hneed hW h16 (ex_okB hp hL hnD hdr hneed hW h16 hroom3
    (fun R' M' hS => st_okB hp hL (by omega) hW h16
      (fun R M hP => ih _ R M (n8_ltB hS.1) ⟨d + 1, rfl, hP⟩) R' M' hS) h914 h864) R M hI

/-- `alloc(96)`'s room. -/
theorem fitAB {a b N2 H : Nat} (h1 : b ≤ a + 0) (h2 : a ≤ N2) (h3 : N2 + plB ≤ H) :
    b + ((96#64 : Word).toNat + 7) ≤ H := by
  rw [plB_eq] at h3
  have : (96#64 : Word).toNat = 96 := rfl
  generalize nK * plG = C at h3
  omega

/-- `NEXT` after `alloc(96)`, at the loop's head with one placement. -/
theorem nx_allocB {n2 n1 n0 N2 : Nat} (h2 : n2 ≤ n1 + ((96#64 : Word).toNat + 7)) (h1 : n1 ≤ n0 + 0)
    (h0 : n0 ≤ N2) : n2 ≤ N2 + 103 + 1 * plG := by
  have : (96#64 : Word).toNat = 96 := rfl
  generalize 1 * plG = C
  omega

set_option hygiene false in
/-- `Fr` across a chain of stores into the frame above `sp + 0xa0`. -/
local macro "frs" : tactic => `(tactic| repeat (refine Fr.slot hlim (by decide) (by decide) ?_))

set_option linter.unusedSimpArgs false in
set_option rv_sym.heap true in
/-- **From label 338 with no abort** (pc 676) to the placements loop's head with one placement (pc 822, `PRC` at
    `N2 + 103`), the `Layout`'s stores (pc 914) or the residual's error (pc 864): `sh_okR`, the first `next`'s room
    (the offsets `nK` long, the count `0`), `alloc(96)`'s room within `plB`, `handle_error` not reached. -/
theorem sh_okRB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needA needH : Nat} (hnN : 544 + needN ≤ need) (hnA : 544 + needA ≤ need) (hnH : 544 + needH ≤ need)
    (hnx : HoldsT env p L.next.idx needN (PlacementNextB.PreB env)
      (fun r m r' m' => PlacementNextB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      PlacementNextT.OutT)
    (halloc : StateDerivedB.AllocW env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {N2 : Nat} (hroom : N2 + plB ≤ env.heapEnd.toNat)
    (h822 : ∀ R M, PRC env top ret regs m (N2 + 103) 1 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 822, ret, top⟩ :: rest, R, M⟩)
    (h914 : ∀ R M, OkS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩)
    (h864 : ∀ R M, ErrS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 864, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, P338B env top ret regs m N2 R M → (vecLen M (top + 18446744073709551288#64)).toNat = nK →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 676, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨⟨M0, MT, B, hk0, hq, hl, r2, r19, r24, hSF, hFr, hK, r21, r22, hO⟩, hN2, hKl⟩ hOl
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hM := hFr.mem
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  obtain ⟨kb, kl, kc⟩ := FormReprT.vecT_buf hK
  have kp : (vecPtr M (top + 18446744073709551232#64)).toNat +
      8 * (vecLen M (top + 18446744073709551232#64)).toNat < 2 ^ 64 := by
    rcases kb with h0 | ⟨-, h2, -⟩
    · rw [h0]; have := (vecPtr M (top + 18446744073709551232#64)).isLt; omega
    · unfold Env.Live at h2; have := (env.next M).isLt; omega
  have e3 : (R .x22 <<< 3).toNat = 8 * (R .x22).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, r22, Nat.mod_eq_of_lt (by omega)]; omega
  have ee : (R .x21 + R .x22 <<< 3).toNat = (R .x21).toNat + 8 * (R .x22).toNat := by
    rw [BitVec.toNat_add, e3, r21, r22]; omega
  rw [← r21, ← r22] at kb kp
  obtain ⟨ob, oc, ol⟩ := (show BufT env M (M.getMem (top + 18446744073709551288#64))
      (M.getMem (top + 18446744073709551296#64)) 16 ∧ (M.getMem (top + 18446744073709551288#64)).toNat * 16 < 2 ^ 63 ∧
      (M.getMem (top + 18446744073709551304#64)).toNat ≤ (M.getMem (top + 18446744073709551288#64)).toNat by
    have := PairFormT.vecT_bufCap hO
    obtain ⟨-, -, h3⟩ := FormReprT.vecT_buf hO
    have h4 := hO.2.2
    rw [vecCap_eq, vecPtr_eq, BitVec.add_assoc] at this
    rw [vecCap_eq] at h3
    rw [vecCap_eq, vecLen_eq, BitVec.add_assoc] at h4
    exact ⟨this, h3, h4⟩)
  have hO304 : (M.getMem (top + 18446744073709551304#64)).toNat = nK := by
    rw [← hOl, vecLen_eq, BitVec.add_assoc]; rfl
  have hKn : (R .x22).toNat = nK := by rw [r22]; exact hKl
  clear hK hO hOl hKl
  replace hO304 := fun _ : True => hO304
  replace hKn := fun _ : True => hKn
  replace kb := fun _ : True => kb
  replace kp := fun _ : True => kp
  replace ee := fun _ : True => ee
  replace hSF := fun _ : True => hSF
  replace hFr := fun _ : True => hFr
  replace hN2 := fun _ : True => hN2
  replace hroom := fun _ : True => hroom
  rv_introT r2
  rv_symT hp stop [822, 914, 864] with [hL, hnN, hnA, hnH] using [hnx, halloc, hhe]
  · have := ee trivial; omega
  · have := ee trivial; rw [this]; omega
  · have e := ee trivial
    have := kp trivial
    rcases kb trivial with h0 | ⟨g1, g2, g3⟩
    · left; apply BitVec.eq_of_toNat_eq; rw [e, h0]; rfl
    · right; unfold Env.Live at g2; rw [e]; exact ⟨.inl ⟨g1, by rw [Nat.add_sub_cancel_left]; omega⟩, g3⟩
  all_goals
    try simp (disch := decide) only [up1, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11,
      Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, vecLen_eq, vecCap_eq, vecPtr_eq]
    try simp only [BitVec.add_assoc, BitVec.reduceAdd]
    try simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off]
  all_goals
    have ea : (top + 18446744073709551256#64).toNat = top.toNat - 360 := top_sub rfl (by omega)
  · rw [ea, top_sub (k := 544) rfl (by omega)]; exact Nat.sub_le_sub_left (by decide) _
  · rw [ea, top_sub (k := 216) rfl (by omega)]; omega
  · simp only [Layouts.Vec.byteSize]; rw [ea]; exact .inr ⟨by omega, by omega⟩
  · simp only [Layouts.RawVecInner.byteSize]; rw [ea]; exact .inr ⟨by omega, by omega⟩
  · rw [ea]; omega
  · rw [show top + 18446744073709551256#64 + 8#64 = top + 18446744073709551264#64 from by rw [BitVec.add_assoc]; rfl]
    rdf
    rcases ob with h | ⟨g1, g2, g3⟩
    · exact .inl h
    · refine .inr ⟨g1, ?_, g3⟩
      unfold Env.Live at g2 ⊢
      nxf; exact g2
  · exact oc
  · rw [show top + 18446744073709551256#64 + 16#64 = top + 18446744073709551272#64 from by rw [BitVec.add_assoc]; rfl]
    rdf; exact ol
  · -- `next`'s room: the offsets (`nK` long) longer than four and than the count `0`, the kappas allocated
    rcases kb trivial with h0 | ⟨g1, g2, g3⟩
    · left; apply BitVec.eq_of_toNat_eq; rw [ee trivial, h0]; rfl
    · right
      unfold offsetsLen Runtime.WinB.Placed
      simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq,
        Transcript.getMem_setMem_off]
      rw [hO304 trivial]
      refine ⟨by decide, by decide, .inl ?_⟩
      nxf
      unfold Env.Live at g2
      rw [ee trivial]
      omega
  · -- `alloc(96)`'s room
    unfold Runtime.AllocB.allocBudget
    rw [up1, Tactic.rf_get_x10]
    exact fitAB hret1_18 (hN2 trivial) (hroom trivial)
  · -- `handle_error`: not reached, `alloc` returns at least `NEXT`
    intro _ _ _ _ _ _
    exfalso
    have := hWM.next_ge
    have a1 := hret1_14.1
    simp (disch := decide) only [next_slot hlim] at a1
    rw [hc] at hret2_16
    simp at hret2_16
    omega
  -- the three exits share `Fr` across `next`
  all_goals
    have t1464 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := top_sub rfl (by omega)
    have t1400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := top_sub rfl (by omega)
    have t1416 : (top + 18446744073709551416#64).toNat = top.toNat - 200 := top_sub rfl (by omega)
    have t1384 : (top + 18446744073709551384#64).toNat = top.toNat - 232 := top_sub rfl (by omega)
    obtain ⟨F1, rd1⟩ := Fr.call hlim (show Fr env ret top regs m M0 _ by frs; exact hFr trivial) hret1_14
      (fun a ha => by
        simp (disch := decide) only [PlacementNextT.OutT, up1, Tactic.rf_get_x10, Tactic.rf_get_x11,
          BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off] at ha
        unfold InRange at ha
        simp only [t1464, t1400, t1416, t1384] at ha
        omega)
      (fun a ha ho => keep1_1 a ha ho) hret1_19 hret1_15
    have nout : ∀ c : Word, 18446744073709551072 ≤ c.toNat → c.toNat < 18446744073709551384 ∨
        (18446744073709551392 ≤ c.toNat ∧ c.toNat < 18446744073709551400) ∨
        (18446744073709551408 ≤ c.toNat ∧ c.toNat < 18446744073709551416) ∨
        (18446744073709551424 ≤ c.toNat ∧ c.toNat < 18446744073709551464) →
        top.toNat - 544 ≤ (top + c).toNat ∧ (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := fun c h1 h2 => by
      have := c.isLt
      have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
      exact ⟨by omega, e⟩
    have rd1' := fun (c : Word) (h1 : 18446744073709551072 ≤ c.toNat) (h2 : c.toNat < 18446744073709551384 ∨
        (18446744073709551392 ≤ c.toNat ∧ c.toNat < 18446744073709551400) ∨
        (18446744073709551408 ≤ c.toNat ∧ c.toNat < 18446744073709551416) ∨
        (18446744073709551424 ≤ c.toNat ∧ c.toNat < 18446744073709551464)) =>
      rd1 (top + c) (nout c h1 h2).1 (by
        intro ha
        have e := (nout c h1 h2).2
        simp (disch := decide) only [PlacementNextT.OutT, up1, Tactic.rf_get_x10, Tactic.rf_get_x11,
          BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off] at ha
        unfold InRange at ha
        simp only [t1464, t1400, t1416, t1384] at ha
        have := c.isLt
        omega)
  · -- `Some`: `alloc(96)`, the first placement, the shunt copied
    have hP0 := (Fr.get F1).2.1
    have hA : (env.next M0).toNat ≤ (r2 .x10).toNat := by omega
    have hB : (r2 .x10).toNat + 96 = (env.next m2).toNat := by simpa using hret2_18
    have hge := hW.next_ge
    obtain ⟨F2, -⟩ := Fr.call hlim F1 hret2_14 (fun a h => h.elim) (fun a ha _ => keep2_1 a ha) hret2_20 hret2_15
    have hm2 := (Fr.mem F2).1.2.1
    have p8 : (r2 .x10 + 8#64).toNat = (r2 .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have p16 : (r2 .x10 + 16#64).toNat = (r2 .x10).toNat + 16 := toNat_add_ofNat (by omega)
    obtain ⟨G1, n1⟩ := Fr.fresh hlim (a := r2 .x10) (v := MachineState.getMem m1 (top + 18446744073709551464#64))
      hA (by omega) F2
    obtain ⟨G2, n2⟩ := Fr.fresh hlim (a := r2 .x10 + 8#64)
      (v := MachineState.getMem m1 (top + 18446744073709551472#64)) (by omega) (by rw [n1]; omega) G1
    obtain ⟨G3, n3⟩ := Fr.fresh hlim (a := r2 .x10 + 16#64)
      (v := MachineState.getMem m1 (top + 18446744073709551480#64)) (by omega) (by rw [n2, n1]; omega) G2
    have hh : ∀ (X : MachineState) (c v : Word) (k : Nat), 18446744073709551072 ≤ c.toNat → k ≤ 16 →
        (X.setMem (r2 .x10 + BitVec.ofNat 64 k) v).getMem (top + c) = X.getMem (top + c) := fun X c v k h1 h2 => by
      have := c.isLt
      have hlay := env.layout
      apply get_ne
      rw [BitVec.toNat_add, toNat_add_ofNat (by omega)]; omega
    have hh0 : ∀ (X : MachineState) (c v : Word), 18446744073709551072 ≤ c.toNat →
        (X.setMem (r2 .x10) v).getMem (top + c) = X.getMem (top + c) := fun X c v h1 => by
      have := hh X c v 0 h1 (by omega); simpa using this
    have hh8 : ∀ (X : MachineState) (c v : Word), 18446744073709551072 ≤ c.toNat →
        (X.setMem (r2 .x10 + 8#64) v).getMem (top + c) = X.getMem (top + c) := fun X c v h1 => hh X c v 8 h1 (by omega)
    have hh16 : ∀ (X : MachineState) (c v : Word), 18446744073709551072 ≤ c.toNat →
        (X.setMem (r2 .x10 + 16#64) v).getMem (top + c) = X.getMem (top + c) := fun X c v h1 =>
      hh X c v 16 h1 (by omega)
    have hP1 := (Fr.get F1).1
    have rd2 : ∀ c : Word, 18446744073709551072 ≤ c.toNat →
        MachineState.getMem m2 (top + c) = MachineState.getMem m1 (top + c) := fun c h1 =>
      keep2_1 _ (Tactic.le_of_toNat (by
        have := c.isLt; rw [top_sub (k := 544) rfl (by omega), BitVec.toNat_add]; omega))
    obtain ⟨hlt, hcur⟩ := hret1_16.resolve_left ‹¬MachineState.getMem m1 (top + 18446744073709551464#64) = 2#64›
    simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq,
      Transcript.getMem_setMem_off] at hlt hcur hret1_17
    have e := ee trivial
    have kp' := kp trivial
    have hnx3 : env.next (((MachineState.setMem m2 (r2 .x10)
        (MachineState.getMem m1 (top + 18446744073709551464#64))).setMem
        (r2 .x10 + 8#64) (MachineState.getMem m1 (top + 18446744073709551472#64))).setMem (r2 .x10 + 16#64)
        (MachineState.getMem m1 (top + 18446744073709551480#64))) = env.next m2 := by rw [n3, n2, n1]
    have hnM2 : (env.next M).toNat ≤ (env.next m2).toNat := by
      have a1 := hret1_14.1
      simp (disch := decide) only [next_slot hlim] at a1
      have a2 := hret2_14.1
      omega
    have hc1 : (MachineState.getMem m1 (top + 18446744073709551416#64)).toNat = 1 := by
      rw [hret1_17 (fun h => by have := congrArg BitVec.toNat h; omega)]; rfl
    have hm1end : MachineState.getMem m1 (top + 18446744073709551408#64) = R .x21 + R .x22 <<< 3 := by
      simp (disch := decide) only [rd1']; rdf
    have hl1 : 1 ≤ (R .x22).toNat := by omega
    have c8 : (R .x21 + 8#64).toNat = (R .x21).toNat + 8 := toNat_add_ofNat (by omega)
    refine h822 _ _ ⟨⟨by decide, ⟨⟨M0, MT, B, hk0, hq, hl, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x19, r19],
      by rw [Tactic.rf_get_x24, r24], by rw [Tactic.rf_get_x9], hSF trivial, by frs; exact G3, ?_, ?_, ?_, ?_, ?_, ?_,
      ?pn⟩, ?_⟩, ?len, ?nx⟩, ?cnt, ?off, ?en⟩
    case pn =>
      rdf
      rw [hcur, hm1end, c8, e, hKn trivial]
      have : 1 ≤ nK := by decide
      omega
    case len => rw [vecLen_eq]; rdf; rfl
    case nx =>
      nxf; rw [hnx3]
      unfold Runtime.AllocB.allocBudget at hret2_19
      rw [up1, Tactic.rf_get_x10] at hret2_19
      exact nx_allocB hret2_19 hret1_18 (hN2 trivial)
    case cnt => rdf; exact hc1
    case off =>
      unfold offsetsLen
      simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq,
        Transcript.getMem_setMem_off, hh0, hh8, hh16, rd2, rd1']
      exact hO304 trivial
    case en =>
      rdf; nxf; rw [hnx3, hm1end, e]
      rcases kb trivial with h0 | ⟨-, g2, -⟩
      · rw [hKn trivial] at h0; exact absurd h0 (by decide)
      · unfold Env.Live at g2; omega
    · refine vecT_of (c := 4#64) (q := r2 .x10) (l := 1#64) (.inr ⟨?_, ?_⟩) ?_ (by rdf)
        (by rdf) (by rdf)
        (.inr ⟨by omega, ?_, hret2_17⟩) (by decide) (by decide)
      · rw [top_sub (k := 176) rfl (by omega)]; omega
      · rw [top_sub (k := 176) rfl (by omega)]; omega
      · rw [top_sub (k := 176) rfl (by omega)]; omega
      · unfold Env.Live; nxf; rw [hnx3]; simp; omega
    · right; rw [vecPtr_eq]; rdf; exact hA
    · rw [Tactic.rf_get_x22, vecPtr_eq]; rdf
    · rw [Tactic.rf_get_x21, vecLen_eq]; rdf
    · rw [Tactic.rf_get_x8, Tactic.rf_get_x21]; rfl
    · refine iterT_mk (cur := R .x21 + 8#64) (en := R .x21 + R .x22 <<< 3) hlim htl h16 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rdf; exact hcur
      · rdf; simp (disch := decide) only [rd1']; rdf
      · rdf; simp (disch := decide) only [rd1']; rdf
      · rdf; simp (disch := decide) only [hh0, hh8, hh16, rd2, rd1']; rdf
      · refine vecT_of (c := M.getMem (top + 18446744073709551288#64)) (q := M.getMem (top + 18446744073709551296#64))
          (l := M.getMem (top + 18446744073709551304#64)) (.inr ⟨?_, ?_⟩) ?_ ?_ ?_ ?_ ?_ ol oc
        · rw [top_sub (k := 360) rfl (by omega)]; omega
        · rw [top_sub (k := 360) rfl (by omega)]; omega
        · rw [top_sub (k := 360) rfl (by omega)]; omega
        · rdf; simp (disch := decide) only [hh0, hh8, hh16, rd2, rd1']; rdf
        · rdf; simp (disch := decide) only [hh0, hh8, hh16, rd2, rd1']; rdf
        · rdf; simp (disch := decide) only [hh0, hh8, hh16, rd2, rd1']; rdf
        · refine ob.mono ?_; nxf; rw [hnx3]; exact hnM2
      · rdf; simp (disch := decide) only [rd1']; rdf
      · rw [c8, e]; omega
      · rw [c8, e]; omega
      · rcases Nat.lt_or_ge 1 (R .x22).toNat with h1 | h1
        · rcases kb trivial with h0 | ⟨g1, g2, g3⟩
          · omega
          · unfold Env.Live at g2
            right; rw [c8, e]; exact ⟨.inl ⟨by omega, by omega⟩, by omega⟩
        · left; apply BitVec.eq_of_toNat_eq; rw [c8, e]; omega
    · rdf; simp (disch := decide) only [rd1']; rdf
  all_goals
    have hx : MachineState.getMem m1 (top + 18446744073709551112#64) = regs .x10 := by
      simp (disch := decide) only [rd1']
      rdf
      rw [(hFr trivial).lo hlim (by decide) (by decide)]
      exact (hSF trivial).2.1.2.1
  · exact h864 _ _ ⟨M0, MT, B, hk0, hq, hl, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x22, hx], hSF trivial, F1⟩
  · exact h914 _ _ ⟨M0, MT, B, hk0, hq, hl, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x22, hx],
      by rw [Tactic.rf_get_x19, r19], by rw [Tactic.rf_get_x24, r24], hSF trivial, F1,
      (by rw [Tactic.rf_get_x9]; exact .inl rfl),
      by rw [Tactic.rf_get_x21]; simp, by rw [Tactic.rf_get_x9]; simp⟩


theorem room3B {N2 H : Nat} (h : N2 + plB ≤ H) : N2 + 103 + nK * plG ≤ H := by
  rw [plB_eq] at h
  generalize nK * plG = C at *
  omega

/-- **From label 338 with no abort** (pc 676) to the `Layout`'s stores (pc 914) or the residual's error (pc 864):
    `sh_okRB` then `pl_loopB`, the heap's room `N2 + plB`. -/
theorem place_okB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needA needH needD : Nat} (hnN : 544 + needN ≤ need) (hnA : 544 + needA ≤ need)
    (hnH : 544 + needH ≤ need) (hnD : 544 + needD ≤ need)
    (hnx : HoldsT env p L.next.idx needN (PlacementNextB.PreB env)
      (fun r m r' m' => PlacementNextB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      PlacementNextT.OutT)
    (halloc : StateDerivedB.AllocW env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hdr : HoldsT env p L.doReserveAndHandleGlobal.idx needD (GrowPreB env)
      (fun r m r' m' => Runtime.DoReserveB.DoReservePostB env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + gaBudget r m) GrowOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {N2 : Nat} (hroom : N2 + plB ≤ env.heapEnd.toNat)
    (h914 : ∀ R M, OkS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩)
    (h864 : ∀ R M, ErrS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 864, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, P338B env top ret regs m N2 R M → (vecLen M (top + 18446744073709551288#64)).toNat = nK →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 676, ret, top⟩ :: rest, R, M⟩ :=
  sh_okRB hp hL hnN hnA hnH hnx halloc hhe hneed hW h16 hroom
    (pl_loopB hp hL hnN hnD hnx hdr hneed hW h16 (room3B hroom) h914 h864 1) h914 h864

end Rv64mc.Proof.Layout.BuildLayoutB

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutB.place_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BuildLayoutB.place_okB
