/-
  Rv64mc.Proof.Bus.BusBalW.Head.B3

  The three bus layouts' values as the head of `verify_bus_balance`'s functional proof carries them from the
  `bus_layout` calls (instructions 30, 39, 48) to the bytecode's share (instruction 266), where `Mid.C2InvFB` reads
  them: `B3`, for each side `j`, `Mid.BLV` at `BLA top j` of `Mid.lays`' layout `j` and its placements' buffers none
  or allocated. It is kept by a memory agreeing on the three headers (`sp + 0x120` to `sp + 0x1c0`) and on the heap
  below `NEXT`, `NEXT` no lower (`b3_keep`).

  ## Main definitions

  * `SideV`, `B3`, `HeadFB`

  ## Main results

  * `b3_fb`, `plW_keepK`, `sideV_keep`, `b3_keep`, `bla_0`, `bla_1`, `bla_2`, `fw_len`, `tab_len`
-/

import Rv64mc.Proof.Bus.BusBalW.Head.Bl
import Rv64mc.Proof.Bus.BusBalW.Mid.Defs

namespace Rv64mc.Proof.Bus.BusBalW.Head

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (BLA)
open Rv64mc.Proof.Bus.BusLayoutW (PlW)
open Rv64mc.Proof.Bus.BusBalW.Mid (lays BLV LiveE C2InvFB)

/-- **A bus layout `lay` at `S`** in `M`: `Mid.BLV`'s placements and counts, the placements' buffers none or
    allocated. -/
def SideV (env : Env) (M : MachineState) (S : Word) (lay : Model.BusLayoutRust) : Prop :=
  PlW M (vecPtr M S) lay.framework ∧ PlW M (vecPtr M (S + 24#64)) lay.tables ∧
    (vecLen M S).toNat = lay.framework.length ∧ (M.getMem (S + 40#64)).toNat = lay.tables.length ∧
    LiveE env M (vecPtr M S) (16 * lay.framework.length) ∧ LiveE env M (vecPtr M (S + 24#64)) (16 * lay.tables.length)

/-- **The three bus layouts' values** at `M`, side `j`'s at `BLA top j`. -/
def B3 (env : Env) (a : Arg) (top : Word) (M : MachineState) : Prop :=
  ∀ j (hj : j < 3),
    SideV env M (BLA top j) ((lays a.l)[j]'(by simp only [lays, List.length_cons, List.length_nil]; omega))

/-- `B3` is `C2InvFB`'s conjunct. -/
theorem b3_fb {env : Env} {a : Arg} {top : Word} {M : MachineState} (h : B3 env a top M) :
    ∀ j (hj : j < 3), BLV M top j ((lays a.l)[j]'(by simp only [lays, List.length_cons, List.length_nil]; omega)) ∧
      LiveE env M (vecPtr M (BLA top j))
        (16 * ((lays a.l)[j]'(by simp only [lays, List.length_cons, List.length_nil]; omega)).framework.length) ∧
      LiveE env M (vecPtr M (BLA top j + 24#64))
        (16 * ((lays a.l)[j]'(by simp only [lays, List.length_cons, List.length_nil]; omega)).tables.length) :=
  fun j hj => by
    obtain ⟨p1, p2, c1, c2, l1, l2⟩ := h j hj
    exact ⟨⟨p1, p2, c1, c2⟩, l1, l2⟩

variable {env : Env} {top : Word} {M X : MachineState}

theorem bla_0 : BLA top 0 = top + 18446744073709550752#64 := by
  simp only [BLA, Nat.mul_zero]; exact BitVec.add_zero _

theorem bla_1 : BLA top 1 = top + 18446744073709550808#64 := by
  simp only [BLA, BitVec.add_assoc]; rfl

theorem bla_2 : BLA top 2 = top + 18446744073709550864#64 := by
  simp only [BLA, BitVec.add_assoc]; rfl

/-- The framework's placements are as many as its log-rows. -/
theorem fw_len (fw : List Nat) (bs : List BusBlock) : (Model.busLayoutRust fw bs).framework.length = fw.length := by
  rw [BusLayoutW.busLayout_eq]
  simp only [List.length_take, BusLayoutW.plc_length]
  omega

/-- The tables' placements are as many as the blocks. -/
theorem tab_len (fw : List Nat) (bs : List BusBlock) : (Model.busLayoutRust fw bs).tables.length = bs.length := by
  rw [BusLayoutW.busLayout_eq]
  simp only [List.length_drop, BusLayoutW.plc_length]
  omega

/-- **Placements kept** by a memory agreeing on their words. -/
theorem plW_keepK {Q : Word} {ps : List Model.PlacementRust} (h : PlW M Q ps)
    (hk : ∀ b : Word, Q.toNat ≤ b.toNat → b.toNat < Q.toNat + 16 * ps.length → X.getMem b = M.getMem b) :
    PlW X Q ps := by
  refine ⟨h.1, fun j hj => ?_⟩
  have h1 := h.1
  have e0 : (Q + BitVec.ofNat 64 (16 * j)).toNat = Q.toNat + 16 * j := toNat_add_ofNat (by omega)
  have e8 : (Q + BitVec.ofNat 64 (16 * j + 8)).toNat = Q.toNat + 16 * j + 8 := toNat_add_ofNat (by omega)
  rw [hk _ (by rw [e0]; omega) (by rw [e0]; omega), hk _ (by rw [e8]; omega) (by rw [e8]; omega)]
  exact h.2 j hj

theorem bla_nat (hlim : 1152 ≤ top.toNat) {j : Nat} (hj : j < 3) :
    (BLA top j).toNat = top.toNat - 864 + 56 * j := by
  have := top.isLt
  simp only [BLA]
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- **A bus layout's values kept** by a memory agreeing on its header's 48 bytes and on the heap below `NEXT`,
    `NEXT` no lower. -/
theorem sideV_keep {S : Word} {lay : Model.BusLayoutRust} (h : SideV env M S lay) (hS : S.toNat + 48 < 2 ^ 64)
    (hk : ∀ x : Word, S.toNat ≤ x.toNat → x.toNat < S.toNat + 48 → X.getMem x = M.getMem x)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hh : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b) : SideV env X S lay := by
  obtain ⟨p1, p2, c1, c2, l1, l2⟩ := h
  have hw : ∀ c : Nat, c < 48 → X.getMem (S + BitVec.ofNat 64 c) = M.getMem (S + BitVec.ofNat 64 c) :=
    fun c hc => hk _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have e8 : vecPtr X S = vecPtr M S := hw 8 (by omega)
  have e16 : vecLen X S = vecLen M S := hw 16 (by omega)
  have e32 : vecPtr X (S + 24#64) = vecPtr M (S + 24#64) := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; exact hw 32 (by omega)
  have e40 : X.getMem (S + 40#64) = M.getMem (S + 40#64) := hw 40 (by omega)
  have hlv : ∀ {q : Word} {n : Nat}, LiveE env M q n →
      ∀ b : Word, q.toNat ≤ b.toNat → b.toNat < q.toNat + n → X.getMem b = M.getMem b := fun hl b h1 h2 => by
    rcases hl with hl | hl
    · omega
    · unfold Env.Live at hl; exact hh b (by omega)
  unfold SideV
  rw [e8, e16, e32, e40]
  refine ⟨plW_keepK p1 (hlv l1), plW_keepK p2 (hlv l2), c1, c2, ?_, ?_⟩
  · exact l1.imp id fun h => by unfold Env.Live at h ⊢; omega
  · exact l2.imp id fun h => by unfold Env.Live at h ⊢; omega

/-- **`B3` kept** by a memory agreeing on the three headers and the heap below `NEXT`, `NEXT` no lower. -/
theorem b3_keep {a : Arg} (h : B3 env a top M) (hlim : 1152 ≤ top.toNat)
    (hk : ∀ x : Word, top.toNat - 1152 + 288 ≤ x.toNat → x.toNat < top.toNat - 1152 + 448 → X.getMem x = M.getMem x)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hh : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b) : B3 env a top X :=
  fun j hj => by
    have e := bla_nat hlim hj
    have := top.isLt
    exact sideV_keep (h j hj) (by omega) (fun x h1 h2 => hk x (by omega) (by omega)) hn hh

end Rv64mc.Proof.Bus.BusBalW.Head

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Head.b3_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Head.b3_keep
