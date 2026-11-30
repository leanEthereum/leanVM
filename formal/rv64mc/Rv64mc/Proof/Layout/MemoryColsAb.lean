/-
  Rv64mc.Proof.Layout.MemoryColsAb

  `Flushes::memory_cols` keeps a lower bound on its value's regions: `MemoryColsF`'s functional contract with
  `self` holding `fl` at `N` (`FlushesAbove.FlushesAb`) and `N` at most `NEXT` in its precondition, and `self`
  holding the result at `N` in its postcondition. The run is `MemoryColsF`'s, with `memory` taken at `N`
  (`MemoryAb`): `self` is kept up to `memory`'s call (`flN_pre`), and `address` is passed on to `memory`, which
  needs no bound on it.

  ## Main definitions

  * `PreN`, `PostN`, `SpecN`, `MPreN`, `MPostN`

  ## Main results

  * `flN_pre`, `mPostN_post`, `mPostN_flushes`, `totalN`
-/

import Rv64mc.Proof.Layout.MemoryColsF
import Rv64mc.Proof.Layout.MemoryAb

namespace Rv64mc.Proof.Layout.MemoryColsAb

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Layout.FormReprT (vecT_lt)
open Rv64mc.Proof.Layout.PairT (OutT)
open Rv64mc.Proof.Layout.FlushesAbove (FlushesAb flushesAb_keep)
open Rv64mc.Proof.Layout.MemoryColsT
open Rv64mc.Proof.Layout.MemoryColsF (PreF PostF ColsKept valsM valsM_one valsM_two ofLimbsW_zero mvals col_word
  finA_vals finB_vals frame1)
open Rv64mc.Gen.Verifier.Layout.Flushes.MemoryCols (Link tmpl)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-- **The precondition at a bound**: `MemoryColsF.PreF`, `self` holding `fl` at `N`, `N` at most `NEXT`. -/
def PreN (env : Env) (N : Nat) (fl : Flushes) (addr : Form) (c : Nat) (cols : List Word) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreF env fl addr c cols regs m ∧ FlushesAb env N m (regs .x10) fl ∧ N ≤ (env.next m).toNat

/-- **The postcondition at a bound**: `MemoryColsF.PostF`, `self` holding the result at `N`. -/
def PostN (env : Env) (N : Nat) (fl : Flushes) (addr : Form) (cols : List Word) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostF env fl addr cols regs m r' m' ∧
    FlushesAb env N m' (regs .x10) (Model.FlushesRust.memoryCols fl addr (regs .x12).toNat (cols.map BitVec.toNat))

/-- **`Flushes::memory_cols`'s functional total contract at a bound.** -/
def SpecN (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ N fl addr c cols, HoldsT env p i need (PreN env N fl addr c cols) (PostN env N fl addr cols) OutT AbortStop

/-- **`self` kept** by a memory the frame relates to the entry, at a bound (`MemoryColsF.mvals`'s first half). -/
theorem flN_pre {N : Nat} {m M : MachineState} {top : Word} {regs : Reg → Word} {fl : Flushes}
    (hP : PreT env regs m) (h2 : regs .x2 = top) (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 208 ≤ top.toNat) (hF : env.Frame top Tactic.F m M)
    (hFl : FlushesAb env N m (regs .x10) fl) (hN : N ≤ (env.next m).toNat) :
    FlushesAb env N M (regs .x10) fl ∧ N ≤ (env.next M).toNat := by
  obtain ⟨⟨hV1, hV2, ⟨ha1, ha2⟩, -⟩, -⟩ := hP
  rw [h2] at ha1
  have hlay := env.layout
  have htl := hW.top_le
  have hlt := vecT_lt hV1
  have kM := Rv64mc.Proof.Layout.ConcatFormT.keepM (by omega) hF
  have hn := hF.1
  exact ⟨flushesAb_keep hV1 hV2 hFl hF.1 (fun x hx => kM x (.inl hx)) (fun x l1 l2 => kM x (.inr (by omega))),
    by omega⟩

/-- `memory`'s precondition at a bound, sealed so that the executor leaves it as one goal. -/
@[irreducible] def MPreN (env : Env) (N : Nat) (fl : Flushes) (addr : Form) (c : Nat) (vals : List Form)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  MemoryAb.PreN env N fl addr c vals regs m

/-- `memory`'s postcondition at a bound, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def MPostN (env : Env) (N : Nat) (fl : Flushes) (addr : Form) (vals : List Form) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  MemoryAb.PostN env N fl addr vals regs m r' m'

theorem mPostN_flushes {N : Nat} {fl : Flushes} {addr : Form} {vals : List Form} {regs r' : Reg → Word}
    {m m' : MachineState} {a : Word} (h : MPostN env N fl addr vals regs m r' m') (ha : regs .x10 = a) :
    FlushesAb env N m' a (Model.FlushesRust.memory fl addr (regs .x12).toNat vals) := by
  unfold MPostN at h; rw [← ha]; exact h.2

theorem mPostN_post {N : Nat} {fl : Flushes} {addr : Form} {vals : List Form} {regs r' : Reg → Word}
    {m m' : MachineState} (h : MPostN env N fl addr vals regs m r' m') : MPost env regs m r' m' := by
  unfold MPostN at h; unfold MPost; exact h.1.1

/-- The precondition at a bound, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PreNS (env : Env) (N : Nat) (fl : Flushes) (addr : Form) (c : Nat) (cols : List Word)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  PreN env N fl addr c cols regs m

theorem preNS_eq {N : Nat} {fl : Flushes} {addr : Form} {c : Nat} {cols : List Word} :
    PreNS env N fl addr c cols = PreN env N fl addr c cols := by unfold PreNS; rfl

set_option rv_sym.heap true in
/-- **`Flushes::memory_cols` returns `Model.FlushesRust.memoryCols`, at a bound.** -/
theorem totalN (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needM : Nat} (hnK : 208 + Constant.need ≤ need) (hnC : 208 + needC ≤ need)
    (hnM : 208 + needM ≤ need)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    (hmem : MemoryAb.SpecN env p L.memory.idx needM) : SpecN env p i need := by
  intro N fl addr c cols
  have hmem' : HoldsT env p L.memory.idx needM (MPreN env N fl addr c (valsM cols))
      (MPostN env N fl addr (valsM cols)) OutT AbortStop := by
    unfold MPreN MPostN; exact hmem _ _ _ _ _
  suffices h : HoldsT env p i need (PreNS env N fl addr c cols) (PostN env N fl addr cols) OutT AbortStop by
    rwa [preNS_eq] at h
  rv_autoT hp with [hL, hnK, hnC, hnM] using [hconst (Model.ofLimbsW (0#64, 0#64)), hcol, hmem']
  all_goals
    have hN0 : PreN env N fl addr c cols regs m := by rw [← preNS_eq]; exact hpre_6
    have hP0 := hN0.1
    have hP := hP0.1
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
    have hF1 := frame1 hpre_8 hlim (saved_frame (ret := ret) (regs := regs) hpre_5 hlim) hret1_14 rfl
    have hl : (regs .x14).toNat = cols.length := hP0.2.2.2.2.2.1
    have hO : ColsKept env m top (regs .x13) (8 * cols.length) := by rw [← hpre_2]; exact hP0.2.2.2.2.2.2
    have hw := hP0.2.2.2.2.1
    have hw0 : m1.getMem (regs .x13) = cols[0]'(by omega) := by
      have := col_word (k := 0) (by omega) hF1 hO hw (by omega); simpa using this
    have e0 : FormIn (env.next m1) (env.next m2) m2 (top + 18446744073709551536#64)
        (Model.colRust (cols[0]'(by omega)).toNat 0) := by
      have h := (hret2_16 : FormIn (env.next m1) (env.next m2) m2 (top + 18446744073709551536#64)
        (Model.colRust (m1.getMem (regs .x13)).toNat (0#64).toNat))
      rw [hw0] at h; exact h
  all_goals first
    | (obtain ⟨F3, S3, G1, n23, k32⟩ := at3 hpre_8 hpre_7 hlim F2 S2 hret3_14 rfl hret3_16 ⟨hret3_17, hret3_18⟩
       obtain ⟨FB, SB, PB⟩ := finB_ok hP hpre_2 hpre_8 hpre_7 hlim F3 S3 G0 G1 n23 k32
       first
         | (unfold MPreN MemoryAb.PreN MemoryF.PreF
            have hlen : cols.length = 1 := by
              rw [BitVec.le_def] at hc; have : (1#64).toNat = 1 := rfl; omega
            have e1 : FormIn (env.next m2) (env.next m3) m3 (top + 18446744073709551408#64) (Model.constantRust 0) := by
              have h := (hret3_16 : FormIn (env.next m2) (env.next m3) m3 (top + 18446744073709551408#64)
                (Model.constantRust (Model.ofLimbsW (0#64, 0#64))))
              rw [ofLimbsW_zero] at h; exact h
            obtain ⟨v1, v2⟩ := mvals hP hpre_2 hpre_8 hlim FB hP0.2.1 hP0.2.2.1
            have w := flN_pre hP hpre_2 hpre_8 hlim FB hN0.2.1 hN0.2.2
            refine ⟨⟨PB _ rfl rfl rfl rfl, v1, v2, hP0.2.2.2.1, ?_⟩, w.1, w.2⟩
            rw [valsM_one hlen]
            exact finB_vals hlim F3.2.1 n23 k32 e0 e1)
         | (obtain ⟨k4, F4, hPost⟩ := post hP hpre_2 hpre_8 hlim FB hret4_14 (mPostN_post hret4_16) rfl
            obtain ⟨s8, s16, s24, s32, s40, s48, s56⟩ := saved_read (ret := ret) (regs := regs) hlim
              fun x l1 l2 => (k4 x l1 l2).trans (SB x l1 l2)
            first
              | exact s8
              | (have h := mPostN_flushes hret4_16 rfl
                 unfold valsM at h
                 exact ⟨⟨rfl, s16, s24, s32, s40, s48, s56, rfl, rfl, rfl, rfl, rfl, rfl⟩, F4, hret4_15,
                   ⟨hPost _, h.toIn⟩, h⟩)))
    | (obtain ⟨F5, S5, -, n25, k52⟩ := at3 hpre_8 hpre_7 hlim F2 S2 hret5_14 rfl hret5_16 ⟨hret5_17, hret5_18⟩
       obtain ⟨F6, S6, G1, n26, k62⟩ := at6 hpre_8 hpre_7 hlim F5 S5 n25 k52 hret6_14 rfl hret6_16
         ⟨hret6_17, hret6_18⟩
       obtain ⟨FA, SA, PA⟩ := finA_ok hP hpre_2 hpre_8 hpre_7 hlim F6 S6 G0 G1 n26 k62
       first
         | (unfold MPreN MemoryAb.PreN MemoryF.PreF
            have hlen : 2 ≤ cols.length := by
              rw [BitVec.lt_def] at hc; have : (1#64).toNat = 1 := rfl; omega
            have hw1 : m5.getMem (regs .x13 + 8#64) = cols[1]'(by omega) := by
              have := col_word (k := 1) (by omega) F5 hO hw (by omega); simpa using this
            have e1 : FormIn (env.next m5) (env.next m6) m6 (top + 18446744073709551536#64)
                (Model.colRust (cols[1]'(by omega)).toNat 0) := by
              have h := (hret6_16 : FormIn (env.next m5) (env.next m6) m6 (top + 18446744073709551536#64)
                (Model.colRust (m5.getMem (regs .x13 + 8#64)).toNat (0#64).toNat))
              rw [hw1] at h; exact h
            obtain ⟨v1, v2⟩ := mvals hP hpre_2 hpre_8 hlim FA hP0.2.1 hP0.2.2.1
            have w := flN_pre hP hpre_2 hpre_8 hlim FA hN0.2.1 hN0.2.2
            refine ⟨⟨PA _ rfl rfl rfl rfl, v1, v2, hP0.2.2.2.1, ?_⟩, w.1, w.2⟩
            rw [valsM_two hlen]
            exact finA_vals hlim F6.2.1 n26 k62 e0 e1)
         | (obtain ⟨k7, F7, hPost⟩ := post hP hpre_2 hpre_8 hlim FA hret7_14 (mPostN_post hret7_16) rfl
            obtain ⟨s8, s16, s24, s32, s40, s48, s56⟩ := saved_read (ret := ret) (regs := regs) hlim
              fun x l1 l2 => (k7 x l1 l2).trans (SA x l1 l2)
            first
              | exact s8
              | (have h := mPostN_flushes hret7_16 rfl
                 unfold valsM at h
                 exact ⟨⟨rfl, s16, s24, s32, s40, s48, s56, rfl, rfl, rfl, rfl, rfl, rfl⟩, F7, hret7_15,
                   ⟨hPost _, h.toIn⟩, h⟩)))

end Rv64mc.Proof.Layout.MemoryColsAb

/-- info: 'Rv64mc.Proof.Layout.MemoryColsAb.totalN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.MemoryColsAb.totalN
