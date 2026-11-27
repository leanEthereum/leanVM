/-
  Rv64mc.Proof.Layout.MemoryColsFootT

  `Flushes::memory_cols`'s second contract (`SpecF`): `StateDerivedT.PostT`, and its `Flushes` grown only by memory
  allocated during the call (`PairFootT.Grows`), what `tables` needs of the builders called after it allocates its
  `Vec<Table>`'s buffer. It pushes only through `memory`, whose second contract (`MemoryFootT.SpecF`) grows it so from
  `memory`'s entry, which keeps the `Flushes` of the entry (`postF`). The proof is `MemoryColsT.total`'s with that
  contract.

  ## Main definitions

  * `PostF`, `SpecF`

  ## Main results

  * `SpecF.specT`, `postF`, `totalF`
-/

import Rv64mc.Proof.Layout.MemoryColsT
import Rv64mc.Proof.Layout.MemoryFootT

namespace Rv64mc.Proof.Layout.MemoryColsFootT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Layout.PairT (OutT)
open Rv64mc.Proof.Layout.MemoryColsT (PreT PreS preS_eq MPre saved_frame at2 at3 at6 finA_ok finB_ok saved_read)
open Rv64mc.Gen.Verifier.Layout.Flushes.MemoryCols (Link tmpl)

variable {env : Env}

/-- The postcondition: `StateDerivedT.PostT`, and `self` grown only by memory allocated during the call. -/
def PostF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  StateDerivedT.PostT env regs m r' m' ∧ PairFootT.Grows env m m' (regs .x10)

/-- **`Flushes::memory_cols`, with where its result lies**, or the guest's abort. -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostF env) OutT AbortStop

/-- **The second contract gives the first.** -/
theorem SpecF.specT {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : MemoryColsT.SpecT env p i need :=
  Isa.TContract.mono h (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ ⟨⟨ha, hfr, hst, hP, _⟩, hc⟩ =>
    ⟨⟨ha, hfr, hst, hP⟩, hc⟩) fun _ _ _ _ _ _ _ h => h

/-- `memory`'s second postcondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def MPostF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  MemoryFootT.PostF env regs m r' m'

/-- **The return, from `memory`'s second postcondition**: `MemoryColsT.post`'s, and `self` grown only by fresh
    memory. -/
theorem postF {m M m3 : MachineState} {top : Word} {regs R' r3 : Reg → Word}
    (hpre : PreT env regs m) (h2 : regs .x2 = top) (hW : Windows env top m)
    (hstk : env.stackLimit.toNat + 208 ≤ top.toNat) (hF : env.Frame top Tactic.F m M)
    (hFs : env.Frame (top + 18446744073709551408#64) (OutT R' M) M m3)
    (hP : MPostF env R' M r3 m3) (s10 : R' .x10 = regs .x10) :
    (∀ x : Word, top.toNat - 56 ≤ x.toNat → x.toNat < top.toNat → m3.getMem x = M.getMem x) ∧
      env.Frame top (OutT regs m) m m3 ∧ ∀ r', PostF env regs m r' m3 := by
  unfold MPostF MemoryFootT.PostF at hP
  obtain ⟨hP1, hG⟩ := hP
  obtain ⟨k3, F3, hpost⟩ := MemoryColsT.post hpre h2 hW hstk hF hFs (by unfold MemoryColsT.MPost; exact hP1) s10
  refine ⟨k3, F3, fun r' => ⟨hpost r', ?_⟩⟩
  obtain ⟨⟨-, -, ⟨ha1, ha2⟩, -⟩, -, hFF, -⟩ := hpre
  rw [h2] at ha1
  have hlay := env.layout
  have htl := hW.top_le
  have kM := ConcatFormT.keepM (by omega) hF
  rw [s10] at hG
  exact PairFootT.Grows.of_keep hFF hF.1 (fun b hb => kM b (.inl hb)) (fun b h1 h2 => kM b (.inr (by omega))) hG

set_option rv_sym.heap true in
/-- **`Flushes::memory_cols` is total, with where its result lies.** -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needM : Nat} (hnK : 208 + Constant.need ≤ need) (hnC : 208 + needC ≤ need)
    (hnM : 208 + needM ≤ need)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    (hmem : MemoryFootT.SpecF env p L.memory.idx needM) : SpecF env p i need := by
  have hmem' : HoldsT env p L.memory.idx needM (MPre env) (MPostF env) OutT AbortStop := by
    unfold MPre MPostF; exact hmem
  suffices h : HoldsT env p i need (PreS env) (PostF env) OutT AbortStop by rwa [preS_eq] at h
  rv_autoT hp with [hL, hnK, hnC, hnM] using [hconst (Model.ofLimbsW (0#64, 0#64)), hcol, hmem']
  all_goals
    have hP : PreT env regs m := by rw [← preS_eq]; exact hpre_6
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 208 ≤ top.toNat := by omega
    have hc1 : 1 ≤ (regs .x14).toNat := hP.2.2.2.2.2.1
    have hcw := hP.2.2.2.2.2.2.1
    have hca : (regs .x13).toNat % 8 = 0 := hP.2.2.2.2.2.2.2
    rw [inWindow_iff] at hcw
  all_goals try (rw [inWindow_iff]; omega)
  all_goals try omega
  all_goals try
    have x8 : (regs .x13 + 8#64).toNat = (regs .x13).toNat + 8 := toNat_add_ofNat (by omega)
    have one : (1#64).toNat = 1 := rfl
    rw [BitVec.lt_def, one] at hc
    first
      | (rw [inWindow_iff, x8]; omega)
      | (rw [x8]; omega)
  all_goals
    obtain ⟨F2, S2, G0⟩ := at2 hpre_8 hpre_7 hlim (saved_frame (ret := ret) (regs := regs) hpre_5 hlim)
      hret1_14 rfl hret2_14 hret2_16 ⟨hret2_17, hret2_18⟩ rfl
  all_goals first
    | (obtain ⟨F3, S3, G1, n23, k32⟩ := at3 hpre_8 hpre_7 hlim F2 S2 hret3_14 rfl hret3_16 ⟨hret3_17, hret3_18⟩
       obtain ⟨FB, SB, PB⟩ := finB_ok hP hpre_2 hpre_8 hpre_7 hlim F3 S3 G0 G1 n23 k32
       first
         | (unfold MPre; refine PB _ ?_ ?_ ?_ ?_ <;> rfl)
         | (obtain ⟨k4, F4, hPost⟩ := postF hP hpre_2 hpre_8 hlim FB hret4_14 hret4_16 rfl
            obtain ⟨s8, s16, s24, s32, s40, s48, s56⟩ := saved_read (ret := ret) (regs := regs) hlim
              fun x l1 l2 => (k4 x l1 l2).trans (SB x l1 l2)
            first
              | exact s8
              | exact ⟨⟨rfl, s16, s24, s32, s40, s48, s56, rfl, rfl, rfl, rfl, rfl, rfl⟩, F4, hret4_15, hPost _⟩))
    | (obtain ⟨F5, S5, -, n25, k52⟩ := at3 hpre_8 hpre_7 hlim F2 S2 hret5_14 rfl hret5_16 ⟨hret5_17, hret5_18⟩
       obtain ⟨F6, S6, G1, n26, k62⟩ := at6 hpre_8 hpre_7 hlim F5 S5 n25 k52 hret6_14 rfl hret6_16
         ⟨hret6_17, hret6_18⟩
       obtain ⟨FA, SA, PA⟩ := finA_ok hP hpre_2 hpre_8 hpre_7 hlim F6 S6 G0 G1 n26 k62
       first
         | (unfold MPre; refine PA _ ?_ ?_ ?_ ?_ <;> rfl)
         | (obtain ⟨k7, F7, hPost⟩ := postF hP hpre_2 hpre_8 hlim FA hret7_14 hret7_16 rfl
            obtain ⟨s8, s16, s24, s32, s40, s48, s56⟩ := saved_read (ret := ret) (regs := regs) hlim
              fun x l1 l2 => (k7 x l1 l2).trans (SA x l1 l2)
            first
              | exact s8
              | exact ⟨⟨rfl, s16, s24, s32, s40, s48, s56, rfl, rfl, rfl, rfl, rfl, rfl⟩, F7, hret7_15, hPost _⟩))

end Rv64mc.Proof.Layout.MemoryColsFootT

/-- info: 'Rv64mc.Proof.Layout.MemoryColsFootT.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.MemoryColsFootT.totalF
