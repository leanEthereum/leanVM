/-
  Rv64mc.Proof.Layout.MemoryIfAb

  `Flushes::memory_if` keeps a lower bound on its value's regions: `MemoryIfF`'s functional contract with `self`
  holding `fl` at `N` (`FlushesAbove.FlushesAb`) and `N` at most `NEXT` in its precondition, and `self` holding the
  result at `N` in its postcondition. The run is `MemoryIfF`'s, with `counted` taken at `N` (`CountedAb`, through
  `MemoryAb.KPreN`): `self` is kept up to `counted`'s call (`flN_pre`), and `address` reaches the value only
  through `counted`'s copy, so it needs no bound.

  ## Main definitions

  * `PreN`, `PostN`, `SpecN`

  ## Main results

  * `flN_pre`, `totalN`
-/

import Rv64mc.Proof.Layout.MemoryIfF
import Rv64mc.Proof.Layout.MemoryAb

namespace Rv64mc.Proof.Layout.MemoryIfAb

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Layout.FormReprT (vecT_lt)
open Rv64mc.Proof.Layout.PairT (OutT)
open Rv64mc.Proof.Layout.StateDerivedT (top_sub)
open Rv64mc.Proof.Layout.FlushesAbove (FlushesAb flushesAb_keep)
open Rv64mc.Proof.Layout.MemoryIfT
open Rv64mc.Proof.Layout.MemoryF (gen_eq)
open Rv64mc.Proof.Layout.MemoryAb (KPreN KPostN kPostN_post kPostN_flushes)
open Rv64mc.Proof.Layout.MemoryIfF (PreF PostF counter ex1 ex2 kc kpre)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.AddScaledF (Hide hide_iff)
open Rv64mc.Proof.Layout.FormAddG (Extra)
open Rv64mc.Proof.Layout.LayoutLimbF (ColAF ProdAF)
open Rv64mc.Gen.Verifier.Layout.Flushes.MemoryIf (Link tmpl)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-- **The precondition at a bound**: `MemoryIfF.PreF`, `self` holding `fl` at `N`, `N` at most `NEXT`. -/
def PreN (env : Env) (N : Nat) (fl : Flushes) (flag : Nat) (addr : Form) (c : Nat) (vals : List Form)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  PreF env fl flag addr c vals regs m ∧ FlushesAb env N m (regs .x10) fl ∧ N ≤ (env.next m).toNat

/-- **The postcondition at a bound**: `MemoryIfF.PostF`, `self` holding the result at `N`. -/
def PostN (env : Env) (N : Nat) (fl : Flushes) (addr : Form) (vals : List Form) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostF env fl addr vals regs m r' m' ∧
    FlushesAb env N m' (regs .x10) (Model.FlushesRust.memoryIf fl (regs .x11).toNat addr (regs .x13).toNat vals)

/-- **`Flushes::memory_if`'s functional total contract at a bound.** -/
def SpecN (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ N fl flag addr c vals, HoldsT env p i need (PreN env N fl flag addr c vals) (PostN env N fl addr vals) OutT
    AbortStop

/-- **`self` at `counted`'s call**, at a bound: kept from the entry through the copy of `address`, `NEXT` no lower
    (`MemoryIfF.kpre`'s first half). -/
theorem flN_pre {N : Nat} {m M6 : MachineState} {top : Word} {regs : Reg → Word} {fl : Flushes}
    (hpre : PreT env regs m) (hFl : FlushesAb env N m (regs .x10) fl) (hN : N ≤ (env.next m).toNat)
    (h2 : regs .x2 = top) (hW : Windows env top m) (hstk : env.stackLimit.toNat + 144 ≤ top.toNat)
    (hF : env.Frame top Tactic.F m M6) :
    FlushesAb env N (chain M6 top (regs .x12)) (regs .x10) fl ∧
      N ≤ (env.next (chain M6 top (regs .x12))).toNat := by
  obtain ⟨⟨hV1, hV2, ⟨ha1, ha2⟩, -⟩, -, -, ⟨ho1, ho2⟩, -⟩ := hpre
  rw [h2] at ha1 ho1
  have hlay := env.layout
  have hge := hW.next_ge
  have hE := hW.heapEnd_le
  have htl := hW.top_le
  have hlt := vecT_lt hV1
  have t72 := top_sub (top := top) (c := 18446744073709551544#64) (k := 72) rfl (by omega)
  have x6 := hF.2.1
  have n6 := hF.1
  have nC : env.next (chain M6 top (regs .x12)) = env.next M6 := chain_get (by omega) (.inl (by omega))
  have FC := chain_frame (a := regs .x12) hF hstk
  have xC := FC.2.1
  have k0C : ∀ x : Word, (x.toNat < (env.next m).toNat ∨ top.toNat ≤ x.toNat) →
      (chain M6 top (regs .x12)).getMem x = m.getMem x := fun x hx => FC.2.2 x fun hw => by
    rcases hw with hw | hw | hw | hw
    · omega
    · omega
    · rw [hw] at hx; omega
    · exact hw
  have hn : (env.next m).toNat ≤ (env.next (chain M6 top (regs .x12))).toNat := by rw [nC]; omega
  exact ⟨flushesAb_keep hV1 hV2 hFl hn (fun x hx => k0C x (.inl hx)) (fun x l1 l2 => k0C x (.inr (by omega))),
    by omega⟩

/-- The precondition at a bound, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PreNS (env : Env) (N : Nat) (fl : Flushes) (flag : Nat) (addr : Form) (c : Nat)
    (vals : List Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreN env N fl flag addr c vals regs m

theorem preNS_eq {N : Nat} {fl : Flushes} {flag : Nat} {addr : Form} {c : Nat} {vals : List Form} :
    PreNS env N fl flag addr c vals = PreN env N fl flag addr c vals := by unfold PreNS; rfl

set_option rv_sym.heap true in
/-- **`Flushes::memory_if` returns `Model.FlushesRust.memoryIf`, at a bound.** -/
theorem totalN (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needP needA needK : Nat} (hnK : 144 + Constant.need ≤ need) (hnC : 144 + needC ≤ need)
    (hnP : 144 + needP ≤ need) (hnA : 144 + needA ≤ need) (hnN : 144 + needK ≤ need)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hcol : ColAF env p L.col.idx needC)
    (hprod : ProdAF env p L.prod.idx needP) (hadd : FormAddG.SpecG env p L.add.idx needA)
    (hcnt : CountedAb.SpecN env p L.counted.idx needK) : SpecN env p i need := by
  intro N fl flag addr c vals
  have hcnt' : HoldsT env p L.counted.idx needK
      (KPreN env N fl [Model.constantRust LeanVM.Protocol.Verifier.gen, addr] (counter flag c) vals)
      (KPostN env N fl [Model.constantRust LeanVM.Protocol.Verifier.gen, addr] (counter flag c) vals) OutT
      AbortStop := by
    unfold KPreN KPostN; exact hcnt _ _ _ _ _
  have hadd' : ∀ lo, HoldsT env p L.add.idx needA
      (fun regs m => APre env regs m ∧ Hide (∃ f os lo2 hi2, Extra env f os lo lo2 hi2 regs m))
      (fun regs m r' m' => APost env regs m r' m' ∧ Hide (∀ f os lo2 hi2, Extra env f os lo lo2 hi2 regs m →
        SelfV env lo (regs .x10) m' (Model.addRust f ⟨os⟩).terms)) FormAddT.OutT AbortStop := hadd
  suffices h : HoldsT env p i need (PreNS env N fl flag addr c vals) (PostN env N fl addr vals) OutT AbortStop by
    rwa [preNS_eq] at h
  rv_autoT hp with [hL, hnK, hnC, hnP, hnA, hnN]
    using [hconst (Model.ofLimbsW (2#64, 0#64)), hcol, hprod, hadd' (env.next m), hcnt']
  all_goals
    have hN0 : PreN env N fl flag addr c vals regs m := by rw [← preNS_eq]; exact hpre_6
    have hP0 := hN0.1
    have hP := hP0.1
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
    have htl := hpre_8.top_le
    have hE := hpre_8.heapEnd_le
    have hna := hpre_8.nextAddr_ge
    have hfw := hP.2.2.2.2.1.1.1
    have hfa : (regs .x12).toNat % 8 = 0 := hP.2.2.2.2.1.1.2.1.2.1
    unfold InWin at hfw
    simp only [Layouts.Vec.byteSize] at hfw
    have x8 : (regs .x12 + 8#64).toNat = (regs .x12).toNat + 8 := toNat_add_ofNat (by omega)
    have x16 : (regs .x12 + 16#64).toNat = (regs .x12).toNat + 16 := toNat_add_ofNat (by omega)
  all_goals try (rw [inWindow_iff]; omega)
  all_goals try omega
  all_goals
    obtain ⟨F2, S2, A1, B2⟩ := at2 hpre_8 hpre_7 hlim (saved_frame (ret := ret) (regs := regs) hpre_5 hlim)
      hret1_14 hret1_16 ⟨hret1_17, hret1_18⟩ rfl hret2_14 hret2_16 ⟨hret2_17, hret2_18⟩ rfl
    have X1 := ex1 hpre_8 hlim (saved_frame (ret := ret) (regs := regs) hpre_5 hlim) hret1_14 rfl
      ⟨hret1_19, hret1_20⟩ hret1_16 hret2_14 rfl hret2_16 ⟨hret2_19, hret2_20⟩
  · unfold APre; exact A1 _ rfl rfl rfl rfl rfl
  · exact hide_iff.2 ⟨_, _, _, _, X1 _ rfl rfl rfl⟩
  all_goals
    have W3 := (hide_iff.1 hret3_17) _ _ _ _ (X1 _ rfl rfl rfl)
    obtain ⟨F4, S4, A2, B4⟩ := at4 hpre_8 hpre_7 hlim F2 S2 B2 hret3_14 hret3_16 rfl rfl rfl hret4_14 hret4_16
      ⟨hret4_17, hret4_18⟩ rfl
    have X2 := ex2 hpre_8 hlim F2 B2 hret3_14 hret3_16 rfl rfl rfl W3 hret4_14 rfl hret4_16 ⟨hret4_19, hret4_20⟩
  · unfold APre; exact A2 _ rfl rfl rfl rfl rfl
  · exact hide_iff.2 ⟨_, _, _, _, X2 _ rfl rfl rfl⟩
  all_goals
    have W5 := (hide_iff.1 hret5_17) _ _ _ _ (X2 _ rfl rfl rfl)
    obtain ⟨F6, S6, C6, G6⟩ := at6 hpre_8 hpre_7 hlim F4 S4 B4 hret5_14 hret5_16 rfl rfl rfl hret6_14 hret6_16
      ⟨hret6_17, hret6_18⟩ rfl
  · have K := kc (a := regs .x12) htl hlim W5 hret6_14 rfl
    have c6 : FormIn (env.next m5) (env.next m6) m6 (top + 18446744073709551520#64)
        (Model.constantRust LeanVM.Protocol.Verifier.gen) := by rw [← gen_eq]; exact hret6_16
    have hA := flN_pre hP hN0.2.1 hN0.2.2 hpre_2 hpre_8 hlim F6
    obtain ⟨-, hFl, hfl, hav, hc, hvv⟩ := hP0
    subst hfl hc
    unfold KPreN CountedAb.PreN CountedF.PreF
    refine ⟨⟨(cnt_pre hP hpre_2 hpre_8 hpre_7 hlim F6 C6 G6 ?_ ?_ ?_ ?_ ?_ ?_).1,
      kpre hP hFl hav hvv hpre_2 hpre_8 hlim F6 c6 K ?_ ?_ ?_ ?_ ?_⟩, hA.1, hA.2⟩
    all_goals rfl
  all_goals
    obtain ⟨k7, F7, hPost⟩ := post hP hpre_2 hpre_8 hlim (chain_frame F6 hlim) hret7_14 (kPostN_post hret7_16) rfl
    obtain ⟨s8, s16, s24, s32, s40, s48⟩ := saved_read hlim S6 k7
  · exact s8
  · have h := kPostN_flushes hret7_16 rfl hP0.2.2.2.2.1
    have h' : FlushesAb env N m7 (regs .x10)
        (Model.FlushesRust.memoryIf fl (regs .x11).toNat addr (regs .x13).toNat vals) := by
      unfold Model.FlushesRust.memoryIf; rw [hP0.2.2.1, hP0.2.2.2.2.1]; exact h
    exact ⟨⟨rfl, s16, s24, s32, s40, s48, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, F7, hret7_15, ⟨hPost _, h'.toIn⟩,
      h'⟩

end Rv64mc.Proof.Layout.MemoryIfAb

/-- info: 'Rv64mc.Proof.Layout.MemoryIfAb.totalN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.MemoryIfAb.totalN
