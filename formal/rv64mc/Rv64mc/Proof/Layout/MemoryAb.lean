/-
  Rv64mc.Proof.Layout.MemoryAb

  `Flushes::memory` keeps a lower bound on its value's regions: `MemoryF`'s functional contract with `self` holding
  `fl` at `N` (`FlushesAbove.FlushesAb`) and `N` at most `NEXT` in its precondition, and `self` holding the result
  at `N` in its postcondition. The run is `MemoryF`'s, with `counted` taken at `N` (`CountedAb`): `self` is kept up
  to `counted`'s call (`flN_pre`), and `address` reaches the value only through `counted`'s copy, so it needs no
  bound.

  ## Main definitions

  * `PreN`, `PostN`, `SpecN`, `KPreN`, `KPostN`

  ## Main results

  * `flN_pre`, `kPostN_post`, `kPostN_flushes`, `totalN`
-/

import Rv64mc.Proof.Layout.MemoryF
import Rv64mc.Proof.Layout.CountedAb

namespace Rv64mc.Proof.Layout.MemoryAb

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Layout.FormReprT (vecT_lt)
open Rv64mc.Proof.Layout.PairT (OutT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.FlushesAbove (FlushesAb flushesAb_keep)
open Rv64mc.Proof.Layout.MemoryT
open Rv64mc.Proof.Layout.MemoryF (PreF PostF gen_eq vals_pre)
open Rv64mc.Gen.Verifier.Layout.Flushes.Memory (Link tmpl)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-- **The precondition at a bound**: `MemoryF.PreF`, `self` holding `fl` at `N`, `N` at most `NEXT`. -/
def PreN (env : Env) (N : Nat) (fl : Flushes) (addr : Form) (c : Nat) (vals : List Form) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreF env fl addr c vals regs m ∧ FlushesAb env N m (regs .x10) fl ∧ N ≤ (env.next m).toNat

/-- **The postcondition at a bound**: `MemoryF.PostF`, `self` holding the result at `N`. -/
def PostN (env : Env) (N : Nat) (fl : Flushes) (addr : Form) (vals : List Form) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostF env fl addr vals regs m r' m' ∧
    FlushesAb env N m' (regs .x10) (Model.FlushesRust.memory fl addr (regs .x12).toNat vals)

/-- **`Flushes::memory`'s functional total contract at a bound.** -/
def SpecN (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ N fl addr c vals, HoldsT env p i need (PreN env N fl addr c vals) (PostN env N fl addr vals) OutT AbortStop

/-- **`self` at `counted`'s call**, at a bound: kept from the entry, `NEXT` no lower (`MemoryF.vals_pre`'s
    first half). -/
theorem flN_pre {N : Nat} {m M1 M2 : MachineState} {top : Word} {regs R2 : Reg → Word} {fl : Flushes}
    (hpre : PreT env regs m) (hFl : FlushesAb env N m (regs .x10) fl) (hN : N ≤ (env.next m).toNat)
    (h2 : regs .x2 = top) (hW : Windows env top m)
    (hstk : env.stackLimit.toNat + 112 ≤ top.toNat) (hF : env.Frame top Tactic.F m M1)
    (d1 : env.Frame (top + 18446744073709551504#64) (Spec.Layout.Term.Out R2 (chain M1 top (regs .x11)))
      (chain M1 top (regs .x11)) M2)
    (r2 : R2 .x10 = top + 18446744073709551552#64) :
    FlushesAb env N M2 (regs .x10) fl ∧ N ≤ (env.next M2).toNat := by
  obtain ⟨⟨hV1, hV2, ⟨ha1, ha2⟩, -⟩, -, -, ⟨ho1, ho2⟩, -⟩ := hpre
  rw [h2] at ha1 ho1
  have hlay := env.layout
  have hge := hW.next_ge
  have hE := hW.heapEnd_le
  have htl := hW.top_le
  have hlt := vecT_lt hV1
  have n1 := hF.1
  have x1 := hF.2.1
  have nC : env.next (chain M1 top (regs .x11)) = env.next M1 := chain_get (by omega) (.inl (by omega))
  have n2 := d1.1
  have x2 := d1.2.1
  rw [nC] at n2
  have F2 := frame2 hstk hF d1 r2
  have k02 : ∀ x : Word, (x.toNat < (env.next m).toNat ∨ top.toNat ≤ x.toNat) → M2.getMem x = m.getMem x :=
    fun x hx => F2.2.2 x fun hw => by
      rcases hw with hw | hw | hw | hw
      · omega
      · omega
      · rw [hw] at hx; omega
      · exact hw
  have hn2 : (env.next m).toNat ≤ (env.next M2).toNat := by omega
  exact ⟨flushesAb_keep hV1 hV2 hFl hn2 (fun x hx => k02 x (.inl hx)) (fun x l1 l2 => k02 x (.inr (by omega))),
    by omega⟩

/-- `counted`'s precondition at a bound, sealed so that the executor leaves it as one goal. -/
@[irreducible] def KPreN (env : Env) (N : Nat) (fl : Flushes) (pre : List Form) (counter : Form)
    (suffix : List Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  CountedAb.PreN env N fl pre counter suffix regs m

/-- `counted`'s postcondition at a bound, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def KPostN (env : Env) (N : Nat) (fl : Flushes) (pre : List Form) (counter : Form)
    (suffix : List Form) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  CountedAb.PostN env N fl pre counter suffix regs m r' m'

theorem kPostN_post {N : Nat} {fl : Flushes} {pre suffix : List Form} {counter : Form} {regs r' : Reg → Word}
    {m m' : MachineState} (h : KPostN env N fl pre counter suffix regs m r' m') : KPost env regs m r' m' := by
  unfold KPostN at h; unfold KPost; exact h.1.1

theorem kPostN_flushes {N : Nat} {fl : Flushes} {pre suffix : List Form} {counter : Form} {regs r' : Reg → Word}
    {m m' : MachineState} {a : Word} (h : KPostN env N fl pre counter suffix regs m r' m') (ha : regs .x10 = a)
    {k : Nat} (hk : (regs .x13).toNat = k) :
    FlushesAb env N m' a (Model.FlushesRust.counted fl pre counter k suffix) := by
  unfold KPostN at h; rw [← ha, ← hk]; exact h.2

/-- The precondition at a bound, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PreNS (env : Env) (N : Nat) (fl : Flushes) (addr : Form) (c : Nat) (vals : List Form)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  PreN env N fl addr c vals regs m

theorem preNS_eq {N : Nat} {fl : Flushes} {addr : Form} {c : Nat} {vals : List Form} :
    PreNS env N fl addr c vals = PreN env N fl addr c vals := by unfold PreNS; rfl

set_option rv_sym.heap true in
/-- **`Flushes::memory` returns `Model.FlushesRust.memory`, at a bound.** -/
theorem totalN (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needK : Nat} (hnK : 112 + Constant.need ≤ need) (hnC : 112 + needC ≤ need)
    (hnN : 112 + needK ≤ need)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    (hcnt : CountedAb.SpecN env p L.counted.idx needK) : SpecN env p i need := by
  intro N fl addr c vals
  have hcnt' : HoldsT env p L.counted.idx needK
      (KPreN env N fl [Model.constantRust LeanVM.Protocol.Verifier.gen, addr] (Model.colRust c 1) vals)
      (KPostN env N fl [Model.constantRust LeanVM.Protocol.Verifier.gen, addr] (Model.colRust c 1) vals) OutT
      AbortStop := by
    unfold KPreN KPostN; exact hcnt _ _ _ _ _
  suffices h : HoldsT env p i need (PreNS env N fl addr c vals) (PostN env N fl addr vals) OutT AbortStop by
    rwa [preNS_eq] at h
  rv_autoT hp with [hL, hnK, hnC, hnN] using [hconst (Model.ofLimbsW (2#64, 0#64)), hcol, hcnt']
  all_goals
    have hN0 : PreN env N fl addr c vals regs m := by rw [← preNS_eq]; exact hpre_6
    have hP0 := hN0.1
    have hP := hP0.1
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
    have hfw := hP.2.2.2.2.1.1.1
    have hfa := hP.2.2.2.2.1.1.2.1.2.1
    unfold InWin at hfw
    simp only [Layouts.Vec.byteSize] at hfw
    have htl := hpre_8.top_le
    have hE := hpre_8.heapEnd_le
    have hna := hpre_8.nextAddr_ge
    have x8 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
    have x16 : (regs .x11 + 16#64).toNat = (regs .x11).toNat + 16 := toNat_add_ofNat (by omega)
  all_goals try (rw [inWindow_iff]; omega)
  all_goals try omega
  all_goals
    have t8 := top_sub (top := top) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
    have t16 := top_sub (top := top) (c := 18446744073709551600#64) (k := 16) rfl (by omega)
    have t24 := top_sub (top := top) (c := 18446744073709551592#64) (k := 24) rfl (by omega)
    have t32 := top_sub (top := top) (c := 18446744073709551584#64) (k := 32) rfl (by omega)
    have t40 := top_sub (top := top) (c := 18446744073709551576#64) (k := 40) rfl (by omega)
    have t112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
    have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
    have F0 : env.Frame top Tactic.F m (((((m.setMem (top + 18446744073709551608#64) ret).setMem
        (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
        (top + 18446744073709551584#64) (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)) :=
      Tactic.frame_store (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store
        (Tactic.frame_refl hpre_5) (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega)) (by omega)
        (by omega)) (by omega) (by omega)
    have F1 : env.Frame top Tactic.F m m1 := F0.trans hret1_14 (by omega) fun x hx => .inl (by
      unfold Spec.Layout.Term.Out InRange at hx
      simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Form.byteSize] at hx
      omega)
    have F2 := frame2 hlim F1 hret2_14 rfl
  · unfold KPreN CountedAb.PreN CountedF.PreF
    have h16' : FormIn (env.next m) (env.next m1) m1 (top + 18446744073709551504#64)
        (Model.constantRust LeanVM.Protocol.Verifier.gen) := by rw [← gen_eq]; exact hret1_16
    have h26' : FormIn (env.next m1) (env.next m2) m2 (top + 18446744073709551552#64) (Model.colRust c 1) := by
      rw [← hP0.2.2.2.1]; exact hret2_16
    have hA := flN_pre hP hN0.2.1 hN0.2.2 hpre_2 hpre_8 hlim F1 hret2_14 rfl
    exact ⟨⟨cnt_pre hP hpre_2 hpre_8 hpre_7 hlim F1 hret1_16 ⟨hret1_17, hret1_18⟩ hret2_14 hret2_16
      ⟨hret2_17, hret2_18⟩ rfl rfl rfl rfl rfl rfl rfl,
      vals_pre hP hP0.2.1 hP0.2.2.1 hP0.2.2.2.2 hpre_2 hpre_8 hlim F1 h16' hret2_14 h26' rfl rfl rfl rfl rfl rfl⟩,
      hA.1, hA.2⟩
  all_goals
    obtain ⟨k3, F3, hPost⟩ := post hP hpre_2 hpre_8 hlim F2 hret3_14 (kPostN_post hret3_16) rfl
    have o1 : ∀ x : Word, top.toNat - 40 ≤ x.toNat → x.toNat < top.toNat → ¬ Spec.Layout.Term.Out
        (updReg (Tactic.rf (regs .x0) L.s0.hi (top + 18446744073709551504#64) (regs .x3) (regs .x4) (regs .x5)
          (regs .x6) (regs .x7) (regs .x13) (regs .x12) (top + 18446744073709551504#64) 2#64 0#64 (regs .x13)
          (regs .x14) (regs .x15) (regs .x16) (regs .x17) (regs .x11) (regs .x10) (regs .x20) (regs .x21) (regs .x22)
          (regs .x23) (regs .x24) (regs .x25) (regs .x26) (regs .x27) (regs .x28) (regs .x29) (regs .x30) (regs .x31))
          .x1 (L.base + 60#64)) m x := fun x l1 l2 hx => by
      unfold Spec.Layout.Term.Out InRange at hx
      simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Form.byteSize] at hx
      omega
    have s : ∀ x : Word, top.toNat - 40 ≤ x.toNat → x.toNat < top.toNat → m3.getMem x =
        ((((((m.setMem (top + 18446744073709551608#64) ret).setMem
        (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
        (top + 18446744073709551584#64) (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19))).getMem x :=
      fun x l1 l2 => by
        have hna : x ≠ env.nextAddr := fun e => by rw [e] at l1; omega
        have := hret1_14.2.1
        have := hret2_14.2.1
        rw [k3 x l1 l2, fkeep hret2_14 (by omega) (.inr (by omega)) hna (fun h => by
            unfold Spec.Layout.Term.Out InRange at h
            simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Form.byteSize] at h
            omega)]
        refine (chain_get (M := m1) (top := top) (a := regs .x11) (by omega) (.inr (by omega))).trans ?_
        rw [fkeep hret1_14 (by omega) (.inr (by omega)) hna (o1 x l1 l2)]
    have rd : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → 0 < k → k ≤ 40 → m3.getMem (top + c) =
        ((((((m.setMem (top + 18446744073709551608#64) ret).setMem
        (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
        (top + 18446744073709551584#64) (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19))).getMem
          (top + c) := fun c k hc h0 hk => by
      have := top_sub (top := top) hc (by omega)
      exact s _ (by omega) (by omega)
    have s8 : m3.getMem (top + 18446744073709551608#64) = ret := by
      rw [rd _ 8 rfl (by omega) (by omega)]
      repeat rw [get_ne (by omega)]
      rw [MachineState.getMem_setMem_eq]
    have s16 : m3.getMem (top + 18446744073709551600#64) = regs .x8 := by
      rw [rd _ 16 rfl (by omega) (by omega)]
      repeat rw [get_ne (by omega)]
      rw [MachineState.getMem_setMem_eq]
    have s24 : m3.getMem (top + 18446744073709551592#64) = regs .x9 := by
      rw [rd _ 24 rfl (by omega) (by omega)]
      repeat rw [get_ne (by omega)]
      rw [MachineState.getMem_setMem_eq]
    have s32 : m3.getMem (top + 18446744073709551584#64) = regs .x18 := by
      rw [rd _ 32 rfl (by omega) (by omega)]
      repeat rw [get_ne (by omega)]
      rw [MachineState.getMem_setMem_eq]
    have s40 : m3.getMem (top + 18446744073709551576#64) = regs .x19 := by
      rw [rd _ 40 rfl (by omega) (by omega), MachineState.getMem_setMem_eq]
  · exact s8
  · have h := kPostN_flushes hret3_16 rfl hP0.2.2.2.1
    have h' : FlushesAb env N m3 (regs .x10) (Model.FlushesRust.memory fl addr (regs .x12).toNat vals) := by
      unfold Model.FlushesRust.memory; rw [hP0.2.2.2.1]; exact h
    exact ⟨⟨rfl, s16, s24, s32, s40, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, F3, hret3_15, ⟨hPost _, h'.toIn⟩,
      h'⟩

end Rv64mc.Proof.Layout.MemoryAb

/-- info: 'Rv64mc.Proof.Layout.MemoryAb.totalN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.MemoryAb.totalN
