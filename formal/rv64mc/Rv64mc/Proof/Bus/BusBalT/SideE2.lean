/-
  Rv64mc.Proof.Bus.BusBalT.SideE2

  The side loop's tail of `verify_bus_balance`, its first part (template labels 794 to 819): the chain of the first
  two tables at `sp + 0x3d0` (`E::sum` through `SumChainAnyT`, the tables `IterAny` by `iter_tab`; `DMem` across
  its stores, `dmem_st8`), the values' bounds check (label 812, `panic_bounds_check` at 940 when `k` is their length;
  `XOk`'s `k ≤ len` makes the test `k = len` a bound), the `k`-th value's address and the totals' capacity word
  (`VInv`).

  ## Main definitions

  * `St8`, `VInv`

  ## Main results

  * `dmem_st8`, `dmem_ge`, `ea_ok`
-/

import Rv64mc.Proof.Bus.BusBalT.SideE1

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option hygiene false in
/-- Reads at `top + c` through stores at `top + d` (`d ≠ c` by `decide`), the address kept as written. -/
local macro "rds" : tactic => `(tactic|
  simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off])

/-- The chain's stores (labels 800 to 808) at `sp + 0x3d0` to `sp + 0x408`. -/
abbrev St8 (top : Word) (X : MachineState) (a b c d e f g h : Word) : MachineState :=
  (((((((X.setMem (top + 18446744073709551440#64) a).setMem (top + 18446744073709551448#64) b).setMem
    (top + 18446744073709551456#64) c).setMem (top + 18446744073709551464#64) d).setMem
    (top + 18446744073709551472#64) e).setMem (top + 18446744073709551480#64) f).setMem
    (top + 18446744073709551488#64) g).setMem (top + 18446744073709551496#64) h

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **`DMem`, `SlT` and `FRD` across the chain's stores.** -/
theorem dmem_st8 {k : Nat} {M1 M : MachineState} {t1 t2 t3 a b c d e f g h : Word}
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hD : DMem env ret top regs m k M1 t1 t2 t3 M) :
    DMem env ret top regs m k M1 t1 t2 t3 (St8 top M a b c d e f g h) ∧ FRD top M (St8 top M a b c d e f g h) := by
  have hl : 1152 ≤ top.toNat := by omega
  refine ⟨?_, ?_⟩
  · refine dmem_slot (c := 18446744073709551496#64) hO hlim (by decide) (by decide) (by decide) ?_
    refine dmem_slot (c := 18446744073709551488#64) hO hlim (by decide) (by decide) (by decide) ?_
    refine dmem_slot (c := 18446744073709551480#64) hO hlim (by decide) (by decide) (by decide) ?_
    refine dmem_slot (c := 18446744073709551472#64) hO hlim (by decide) (by decide) (by decide) ?_
    refine dmem_slot (c := 18446744073709551464#64) hO hlim (by decide) (by decide) (by decide) ?_
    refine dmem_slot (c := 18446744073709551456#64) hO hlim (by decide) (by decide) (by decide) ?_
    refine dmem_slot (c := 18446744073709551448#64) hO hlim (by decide) (by decide) (by decide) ?_
    exact dmem_slot (c := 18446744073709551440#64) hO hlim (by decide) (by decide) (by decide) hD
  · refine FRD.slot (c := 18446744073709551496#64) ?_ hl (by decide) (by decide)
    refine FRD.slot (c := 18446744073709551488#64) ?_ hl (by decide) (by decide)
    refine FRD.slot (c := 18446744073709551480#64) ?_ hl (by decide) (by decide)
    refine FRD.slot (c := 18446744073709551472#64) ?_ hl (by decide) (by decide)
    refine FRD.slot (c := 18446744073709551464#64) ?_ hl (by decide) (by decide)
    refine FRD.slot (c := 18446744073709551456#64) ?_ hl (by decide) (by decide)
    refine FRD.slot (c := 18446744073709551448#64) ?_ hl (by decide) (by decide)
    exact FRD.slot (c := 18446744073709551440#64) FRD.refl hl (by decide) (by decide)

theorem ar648 {t x : Nat} (h1 : t - 648 ≤ x) (h2 : x < t - 624) (ht : 1152 ≤ t) :
    t - 1152 ≤ x ∧ x < t - 176 := by omega

theorem lt176 {a n h s t : Nat} (ha : a < n) (hn : n ≤ h) (hh : h ≤ s) (hs : s + 1152 ≤ t) : a < t - 176 := by
  omega

/-- `NEXT` across the chain's stores. -/
theorem next_st8 (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) {X : MachineState} {a b c d e f g h : Word} :
    env.next (St8 top X a b c d e f g h) = env.next X := by
  rw [next_slot hlim (c := 18446744073709551496#64) (by decide), next_slot hlim (c := 18446744073709551488#64)
    (by decide), next_slot hlim (c := 18446744073709551480#64) (by decide),
    next_slot hlim (c := 18446744073709551472#64) (by decide), next_slot hlim (c := 18446744073709551464#64)
    (by decide), next_slot hlim (c := 18446744073709551456#64) (by decide),
    next_slot hlim (c := 18446744073709551448#64) (by decide), next_slot hlim (c := 18446744073709551440#64)
    (by decide)]

/-- A word below the chain's stores, read through them. -/
theorem st8_low {X : MachineState} {a b c d e f g h x : Word} (hx : x.toNat < top.toNat - 176) :
    (St8 top X a b c d e f g h).getMem x = X.getMem x := by
  have hne : ∀ c : Word, 18446744073709551440 ≤ c.toNat → x ≠ top + c := fun c hc e => by
    have := c.isLt; rw [e, BitVec.toNat_add] at hx; omega
  rw [MachineState.getMem_setMem_ne (hne 18446744073709551496#64 (by decide)),
    MachineState.getMem_setMem_ne (hne 18446744073709551488#64 (by decide)),
    MachineState.getMem_setMem_ne (hne 18446744073709551480#64 (by decide)),
    MachineState.getMem_setMem_ne (hne 18446744073709551472#64 (by decide)),
    MachineState.getMem_setMem_ne (hne 18446744073709551464#64 (by decide)),
    MachineState.getMem_setMem_ne (hne 18446744073709551456#64 (by decide)),
    MachineState.getMem_setMem_ne (hne 18446744073709551448#64 (by decide)),
    MachineState.getMem_setMem_ne (hne 18446744073709551440#64 (by decide))]

/-- `NEXT` at the iteration's start in the heap window. -/
theorem dmem_ge {k : Nat} {M1 M : MachineState} {t1 t2 t3 : Word} (hW : Windows env top m)
    (hD : DMem env ret top regs m k M1 t1 t2 t3 M) : 0x10000000 ≤ (env.next M1).toNat := by
  obtain ⟨R1, hI⟩ := hD.2.1
  have := hI.2.2.2.2.2.2.1.1.1.1
  have := hW.next_ge
  omega

/-- At label 819, side `k`: the stack pointer, the result `x8`, `k` in `x23`, the `k`-th value's address (the
    values' pointer at `sp + 0xe0` plus `sp + 0xf8`) in `x10`, the totals' capacity word in `x11`, `k` below the
    values' length; `DMem`, `SlT`. -/
def VInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧ k < 3 ∧
    R .x10 = M1.getMem (top + 18446744073709550688#64) + BitVec.ofNat 64 k <<< 4 ∧
    R .x11 = M.getMem (top + 18446744073709551104#64) ∧
    k < (M1.getMem (top + 18446744073709550624#64)).toNat ∧ DMem env ret top regs m k M1 t1 t2 t3 M ∧
    SlT top k M1 M t1 t2 ∧ XOk env top m k M1 M

set_option rv_sym.heap true in
/-- **The chain's sum and the values' bounds check** (labels 794 to 819). -/
theorem ea_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nU nB : Nat} (hnU : 1152 + nU ≤ need) (hnB : 1152 + nB ≤ need)
    (hsum : SumChainAnyT env p L.sumChainIntoIterEIntoIterE.idx nU)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx nB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 : Word)
    (hnext : ∀ R M, VInv env ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1638, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, TlInv env ret top regs m k M1 t1 t2 t3 R M → XOk env top m k M1 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h23, hk3, h10, h11, h13, h9, hD, hS⟩ hX
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hhs : env.heapEnd.toNat ≤ env.stackLimit.toNat := by have := env.layout; omega
  have htop := hW.top_le
  have hB := hD.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x9 = M1.getMem (top + 18446744073709550624#64) ∧ R .x10 = M1.getMem (BLA top k + 40#64) ∧
      R .x11 = vecLen M1 (BLA top k) := ⟨h2, h8, h23, h9, h10, h11⟩
  have hY := PLift.up (And.intro hD hS)
  have hXl := PLift.up hX
  clear h2 h8 h23 h9 h10 h11 h13 hB hD hS hX
  rv_introT hR
  rv_symT hp stop [1638] with [hL, hlim] using [hsum, hpb]
  · obtain ⟨hD, hS⟩ := hY.down
    have hge := dmem_ge hW hD
    rw [hS.1]
    exact iter_tab hD.2.2.2.2.1 hge (by have := hW.heapEnd_le; have := hD.1.1.1.2.1; omega)
  · obtain ⟨hD, hS⟩ := hY.down
    have hge := dmem_ge hW hD
    rw [hS.2.2.2.2.2.1]
    exact iter_tab hD.2.2.2.2.2.1 hge (by have := hW.heapEnd_le; have := hD.1.1.1.2.1; omega)
  · obtain ⟨hD, hS⟩ := hY.down
    obtain ⟨d0, f0⟩ := dmem_st8 (a := M.getMem (top + 18446744073709550552#64))
      (b := M.getMem (top + 18446744073709550552#64)) (c := R .x13)
      (d := M.getMem (top + 18446744073709550552#64) + vecLen M1 (BLA top k) <<< 4)
      (e := M.getMem (top + 18446744073709550616#64)) (f := M.getMem (top + 18446744073709550616#64))
      (g := M.getMem (top + 18446744073709550504#64))
      (h := M.getMem (top + 18446744073709550616#64) + M1.getMem (BLA top k + 40#64) <<< 4) hC.tO hlim hD
    obtain ⟨d1, kk⟩ := dmem_none hC.tO hlim d0 hret1_14 hret1_16 hret1_15 keep1_1
    have hlay := env.layout
    have m1M : ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 1152 ≤ a.toNat) →
        a.toNat < top.toNat - 176 → m1.getMem a = M.getMem a := by
      intro a h1 h2
      rw [kk a (by rw [next_st8 hlim]; exact h1)]
      exact st8_low h2
    have hX1 : XOk env top m k M1 m1 := by
      have hfr : FR (top.toNat - 648) (top.toNat - 624) M m1 := by
        intro a h1 h2
        have := ar648 h1 h2 (by omega)
        exact m1M a (.inr this.1) this.2
      have hlo : ∀ a : Word, a.toNat < (env.next M).toNat → m1.getMem a = M.getMem a := by
        intro a ha
        exact m1M a (.inl ha) (lt176 ha hnM hhs hlim)
      refine xok_keep hXl.down (by rw [← next_st8 hlim]; exact hret1_14.1) hlo hfr hn0 (.inl ⟨?_, ?_⟩)
      · exact m1M _ (.inr (by tn)) (by tn)
      · exact m1M _ (.inr (by rw [toNat_add_ofNat (by tn)]; tn)) (by rw [toNat_add_ofNat (by tn)]; tn)
    have fr1 : FRD top M m1 := f0.trans (frd_call keep1_1 (by omega))
    have r1104 : m1.getMem (top + 18446744073709551104#64) = M.getMem (top + 18446744073709551104#64) := by
      rw [keep1_1 _ (Tactic.le_of_toNat (by tn))]; rds
    have g88 := hD.2.2.1.2.1 (top + 18446744073709550688#64) (by tn) (by tn)
    have hkl := hXl.down.2.2
    have ek : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
    have hne : k ≠ (M1.getMem (top + 18446744073709550624#64)).toNat := fun h =>
      hc (BitVec.eq_of_toNat_eq (by rw [ek]; exact h))
    refine hnext _ _ ⟨rfl, rfl, rfl, hk3, ?_, r1104.symm, by omega, d1, slT_keep (by omega) fr1 hS, hX1⟩
    show M.getMem (top + 18446744073709550688#64) + M.getMem (top + 18446744073709550712#64) = _
    rw [g88, hS.2.2.2.2.2.2.2]

end Rv64mc.Proof.Bus.BusBalT
