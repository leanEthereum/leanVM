/-
  Rv64mc.Proof.Bus.BusBalBC.CT1

  The side loop's tail over a join parameter `J` reading only the claims' words, its first parts (template labels 794
  to 822 or 827): `BusBalB.PC.eaB` (the chain's sum, `J` across the chain's stores and the call, which keep the words
  below `NEXT` and the claims' header, `j_dmem`) and `ebB` (which only reads). `j_grow` and `j_push` carry `J` across
  the tail's later stores, `grow_one` on the totals and the push into their buffer (at or above `NEXT` at `DMem`'s
  snapshot, where the claims' buffer is not).

  ## Main results

  * `hdr_ne`, `j_grow`, `j_push`, `eaG`, `ebG`
-/

import Rv64mc.Proof.Bus.BusBalBC.CH1
import Rv64mc.Proof.Bus.BusBalB.PCT2

namespace Rv64mc.Proof.Bus.BusBalBC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalB Rv64mc.Proof.Bus.BusBalB.PC
open Rv64mc.Proof.Bus.BusBalT (Ctx FR BKeep DMem TlInv VInv EGInv EPInv XOk St8 StP GePost xok_of xok_keep dmem_st8
  dmem_none next_st8 st8_low ar648 lt176 frd_call FRD slT_keep dmem_ge iter_tab val_at)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option hygiene false in
/-- Reads at `top + c` through stores at `top + d` (`d ≠ c` by `decide`), the address kept as written. -/
local macro "rds" : tactic => `(tactic|
  simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off])

variable {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- A word of the claims' header is in the frame, apart from the totals' header and the pointer's copy. -/
theorem hdr_ne {t x : Nat} (ht : 1152 ≤ t) (h1 : t - 648 ≤ x) (h2 : x < t - 624) :
    t - 1152 ≤ x ∧ x ≠ t - 512 ∧ x ≠ t - 504 ∧ x ≠ t - 1048 := by
  omega

/-- **`J` after `grow_one` on the totals and the new pointer's copy.** -/
theorem j_grow {J : MachineState → Prop} {k : Nat} {M1 M X : MachineState} {t1 t2 t3 v : Word}
    {r r' : Reg → Word} (hJ : KeepJ top J) (hj : J M) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hD : DMem env ret top regs m k M1 t1 t2 t3 M) (hP : GePost env ret top regs m r M r' X) :
    J (X.setMem (top + 18446744073709550568#64) v) := by
  unfold GePost at hP
  obtain ⟨-, -, kk, -⟩ := hP
  have hlay := env.layout
  have hnx := hD.1.1.1.2.1
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have eT : (top + 18446744073709551104#64).toNat = top.toNat - 512 := by tn
  have e8 : (top + 18446744073709551112#64).toNat = top.toNat - 504 := by tn
  have e68 : (top + 18446744073709550568#64).toNat = top.toNat - 1048 := by tn
  have kY : ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 1152 ≤ a.toNat) →
      a.toNat ≠ top.toNat - 512 → a.toNat ≠ top.toNat - 504 → a.toNat ≠ top.toNat - 1048 →
      (X.setMem (top + 18446744073709550568#64) v).getMem a = M.getMem a := fun a h1 h2 h3 h4 =>
    (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e68]; exact h4))).trans
      (kk a h1 (fun h => h2 (by rw [h, eT])) fun h => h3 (by rw [h, e8]))
  exact j_dmem hJ hj ht hD (fun a ha => kY a (.inl ha) (by omega) (by omega) (by omega))
    (fun a h1 h2 => have h := hdr_ne ht h1 h2; kY a (.inr h.1) h.2.1 h.2.2.1 h.2.2.2)

/-- **`J` after the push** of side `k`'s total into room for it in the totals' buffer. -/
theorem j_push {J : MachineState → Prop} {k : Nat} {M1 M : MachineState} {t1 t2 t3 u a b v : Word}
    (hJ : KeepJ top J) (hj : J M) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hk3 : k < 3)
    (hD : DMem env ret top regs m k M1 t1 t2 t3 M) (hk : k < (vecCap M (top + 18446744073709551104#64)).toNat)
    (hu : u = vecPtr M (top + 18446744073709551104#64) + BitVec.ofNat 64 k <<< 4) : J (StP top M u a b v) := by
  have hlay := env.layout
  have hnx := hD.1.1.1.2.1
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  obtain ⟨M0, -, hS0, hCl, hFc, hP⟩ := hD.2.2.2.2.2.2.2
  have hT := hP.2.2
  obtain ⟨-, ⟨-, -, h3, -⟩, -⟩ := hT.1
  rw [rvCapAt_eq, rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at h3
  have hc0 : (vecCap M (top + 18446744073709551104#64)).toNat ≠ 0 := by omega
  obtain ⟨-, hpl, -⟩ := h3.resolve_left hc0
  unfold Env.Live at hpl
  have hW0 := (hT.2.2.2.resolve_left hc0).1
  have hs : (BitVec.ofNat 64 k <<< 4).toNat = 16 * k := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have eu : u.toNat = (vecPtr M (top + 18446744073709551104#64)).toNat + 16 * k := by
    rw [hu, BitVec.toNat_add, hs]; omega
  have eu8 : (u + 8#64).toNat = u.toNat + 8 := toNat_add_ofNat (by omega)
  have e290 : (top + 18446744073709551120#64).toNat = top.toNat - 496 := by tn
  have rY : ∀ x : Word, (x.toNat < u.toNat ∨ u.toNat + 16 ≤ x.toNat) → x.toNat ≠ top.toNat - 496 →
      (StP top M u a b v).getMem x = M.getMem x := fun x h1 h2 => by
    rw [StP, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have hn0 := hS0.1
  exact keepJ_low hJ hj ht (clLow_snap hCl ht hFc) (fun x hx => rY x (.inl (by omega)) (by omega))
    (fun x h1 h2 => rY x (.inr (by omega)) (by omega))

set_option rv_sym.heap true in
/-- **The chain's sum and the values' bounds check with no abort** (labels 794 to 819), `J` carried. -/
theorem eaG (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nU : Nat} (hnU : 1152 + nU ≤ need)
    (hsum : SumW env p L.sumChainIntoIterEIntoIterE.idx nU)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {J : MachineState → Prop} (hJ : KeepJ top J) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 : Word)
    (hnext : ∀ R M, VInvB env ret top regs m k M1 t1 t2 t3 R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1638, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, TlInvB env ret top regs m k M1 t1 t2 t3 R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hTl, j, hj, hXJ⟩, hjM⟩
  have hX := xok_of hTl
  obtain ⟨h2, h8, h23, hk3, h10, h11, h13, h9, hD, hS⟩ := hTl
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hhs : env.heapEnd.toNat ≤ env.stackLimit.toNat := by have := env.layout; omega
  have htop := hW.top_le
  have hv3 : M1.getMem (top + 18446744073709550624#64) = 3#64 := by
    have h := hXJ.2.1
    unfold ValLenW at h
    rw [hD.2.2.1.1 _ (by tn) (by tn)] at h
    exact h
  have hXT := bxt_of hXJ
  have hB := hD.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x9 = M1.getMem (top + 18446744073709550624#64) ∧ R .x10 = M1.getMem (BusBalT.BLA top k + 40#64) ∧
      R .x11 = vecLen M1 (BusBalT.BLA top k) := ⟨h2, h8, h23, h9, h10, h11⟩
  have hY := PLift.up (And.intro hD hS)
  have hXl := PLift.up hX
  have hZ := PLift.up (And.intro hXT hj)
  have hJp := PLift.up hjM
  clear h2 h8 h23 h9 h10 h11 h13 hB hD hS hX hXT hXJ hj hjM
  rv_introT hR
  rv_symT hp stop [1638] with [hL, hlim, hv3, hk3] using [hsum]
  · obtain ⟨hD, hS⟩ := hY.down
    have hge := dmem_ge hW hD
    rw [hS.1]
    exact iter_tab hD.2.2.2.2.1 hge (by have := hW.heapEnd_le; have := hD.1.1.1.2.1; omega)
  · obtain ⟨hD, hS⟩ := hY.down
    have hge := dmem_ge hW hD
    rw [hS.2.2.2.2.2.1]
    exact iter_tab hD.2.2.2.2.2.1 hge (by have := hW.heapEnd_le; have := hD.1.1.1.2.1; omega)
  · exact absurd hc (k_ne3 hk3 hv3)
  · have hkl := hXl.down.2.2
    have ek : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
    have hne : k ≠ (M1.getMem (top + 18446744073709550624#64)).toNat := fun h =>
      hc (BitVec.eq_of_toNat_eq (by rw [ek]; exact h))
    clear hc
    obtain ⟨hD, hS⟩ := hY.down
    obtain ⟨d0, f0⟩ := dmem_st8 (a := M.getMem (top + 18446744073709550552#64))
      (b := M.getMem (top + 18446744073709550552#64)) (c := R .x13)
      (d := M.getMem (top + 18446744073709550552#64) + vecLen M1 (BusBalT.BLA top k) <<< 4)
      (e := M.getMem (top + 18446744073709550616#64)) (f := M.getMem (top + 18446744073709550616#64))
      (g := M.getMem (top + 18446744073709550504#64))
      (h := M.getMem (top + 18446744073709550616#64) + M1.getMem (BusBalT.BLA top k + 40#64) <<< 4) hC.tO hlim hD
    obtain ⟨d1, kk⟩ := dmem_none hC.tO hlim d0 hret1_14 hret1_17 hret1_15 keep1_1
    have hlay := env.layout
    have m1M : ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 1152 ≤ a.toNat) →
        a.toNat < top.toNat - 176 → m1.getMem a = M.getMem a := by
      intro a h1 h2
      rw [kk a (by rw [next_st8 hlim]; exact h1)]
      exact st8_low h2
    have hlo : ∀ a : Word, a.toNat < (env.next M).toNat → m1.getMem a = M.getMem a := by
      intro a ha
      exact m1M a (.inl ha) (lt176 ha hnM hhs hlim)
    have hfr : FR (top.toNat - 648) (top.toNat - 624) M m1 := by
      intro a h1 h2
      have := ar648 h1 h2 (by omega)
      exact m1M a (.inr this.1) this.2
    have hX1 : XOk env top m k M1 m1 := by
      refine xok_keep hXl.down (by rw [← next_st8 hlim]; exact hret1_14.1) hlo hfr hn0 (.inl ⟨?_, ?_⟩)
      · exact m1M _ (.inr (by tn)) (by tn)
      · exact m1M _ (.inr (by rw [toNat_add_ofNat (by tn)]; tn)) (by rw [toNat_add_ofNat (by tn)]; tn)
    have j1 : J m1 := j_dmem hJ hJp.down (Nat.le_trans (Nat.le_add_left _ _) hlim) hD hlo hfr
    have fr1 : FRD top M m1 := f0.trans (frd_call keep1_1 (by omega))
    have r1104 : m1.getMem (top + 18446744073709551104#64) = M.getMem (top + 18446744073709551104#64) := by
      rw [keep1_1 _ (Tactic.le_of_toNat (by tn))]; rds
    have r1112 : m1.getMem (top + 18446744073709551104#64 + 8#64) =
        M.getMem (top + 18446744073709551104#64 + 8#64) :=
      m1M _ (.inr (by rw [toNat_add_ofNat (by tn)]; tn)) (by rw [toNat_add_ofNat (by tn)]; tn)
    have g88 := hD.2.2.1.2.1 (top + 18446744073709550688#64) (by tn) (by tn)
    obtain ⟨hXT, hj⟩ := hZ.down
    have hK : BKeep top M m1 := bkeep_of (by omega) fun a h1 h2 => m1M a (.inr h1) h2
    have hg : m1.getMem (regs .x12) = M.getMem (regs .x12) :=
      (kk _ (.inr (Nat.le_trans (Nat.sub_le _ _) hC.hT))).trans (st8_high (by omega) hC.hT)
    have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := by rw [← next_st8 hlim]; exact hret1_14.1
    have hc1 : (env.next m1).toNat ≤ (env.next m).toNat + bud k j := by
      have := hret1_16; have := hXT.1.2; omega
    obtain ⟨M0, -, -, -, -, hP0⟩ := hD.2.2.2.2.2.2.2
    have hXT1 := bxt_keep hXT hK hlo hg hn1 hc1 hP0.2.1
      (.inl ⟨by rw [vecCap_eq, vecCap_eq]; exact r1104, by rw [vecPtr_eq, vecPtr_eq]; exact r1112⟩) (by omega)
    refine hnext _ _ ⟨⟨⟨rfl, rfl, rfl, hk3, ?_, r1104.symm, by omega, d1, slT_keep (by omega) fr1 hS, hX1⟩,
      j, hj, hXT1⟩, j1⟩
    show M.getMem (top + 18446744073709550688#64) + M.getMem (top + 18446744073709550712#64) = _
    rw [g88, hS.2.2.2.2.2.2.2]

set_option rv_sym.heap true in
/-- **The `k`-th value and the totals' capacity test** (labels 819 to 822 or 827), `J` carried (nothing is
    written). -/
theorem ebG (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + 1152 ≤ top.toNat) (hW : Windows env top m) {J : MachineState → Prop} (k : Nat)
    (M1 : MachineState) (t1 t2 t3 : Word)
    (hgrow : ∀ R M, EGInvB env ret top regs m k M1 t1 t2 t3 R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1644, ret, top⟩ :: rest, R, M⟩)
    (hpush : ∀ R M, EPInvB env ret top regs m k M1 t1 t2 t3 R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1654, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, VInvB env ret top regs m k M1 t1 t2 t3 R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1638, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h8, h23, hk3, h10, h11, hkl, hD, hS, hX⟩, j, hj, hXT⟩, hjM⟩
  have hlim := hstk
  obtain ⟨hv1, hv2, hv8⟩ := val_at hW hD hkl
  generalize M1.getMem (top + 18446744073709550688#64) + BitVec.ofNat 64 k <<< 4 = v at h10 hv1 hv2 hv8
  have hB := hD.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x10 = v ∧ R .x11 = M.getMem (top + 18446744073709551104#64) := ⟨h2, h8, h23, h10, h11⟩
  have hX' : XOk env top m (k + 1) M1 M := ⟨hX.1, hX.2.1, hkl⟩
  have hY := PLift.up (And.intro hD (And.intro hS (And.intro hX' (And.intro hXT hj))))
  have hJp := PLift.up hjM
  clear h2 h8 h23 h10 h11 hB hD hS hX hX' hXT hj hjM
  rv_introT hR
  rv_symT hp stop [1644, 1654] with [hlim, hv1, hv2, hv8]
  · obtain ⟨hD, hS, hX, hXT, hj⟩ := hY.down
    obtain ⟨M0, -, -, -, -, -, -, hT⟩ := hD.2.2.2.2.2.2.2
    have hlc := hT.1.2.2
    rw [hT.2.1, vecCap_eq] at hlc
    have ek : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
    have hne : (M.getMem (top + 18446744073709551104#64)).toNat ≠ k := fun h =>
      hc (BitVec.eq_of_toNat_eq (by rw [ek]; exact h.symm))
    exact hpush _ _ ⟨⟨⟨rfl, rfl, rfl, hk3, by rw [vecCap_eq]; omega, hD, hS, hX⟩, j, hj,
      bxt_mono hXT (Nat.le_add_right _ _)⟩, hJp.down⟩
  · obtain ⟨hD, hS, hX, hXT, hj⟩ := hY.down
    exact hgrow _ _ ⟨⟨⟨rfl, rfl, rfl, hk3, hc.symm, hD, hS, hX⟩, j, hj, hXT⟩, hJp.down⟩

end Rv64mc.Proof.Bus.BusBalBC

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.eaG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.eaG

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.ebG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.ebG
