/-
  Rv64mc.Proof.Layout.MemoryF

  `Flushes::memory(&mut self, address, count, values)` returns `Model.FlushesRust.memory`: `MemoryT`'s total contract
  with `self` holding `fl` (`PairW.FlushesIn`), `address` and `values` holding `addr` and `vals` (every buffer below
  `NEXT`) and `count`'s value `c`, in its precondition, and `self` holding `memory fl addr count vals` in its
  postcondition. The proof is `MemoryT.total`'s run with `counted` taken by its functional contract (`CountedF`):
  its prefix `[constant(SEP_MEM), address]` is `constant`'s `Form` and `address` moved, its counter `col(count, 1)`
  (`vals_pre`).

  ## Main definitions

  * `PreF`, `PostF`, `SpecF`, `specW`, `KPreF`, `KPostF`

  ## Main results

  * `gen_eq`, `vals_pre`, `totalF`
-/

import Rv64mc.Proof.Layout.MemoryT
import Rv64mc.Proof.Layout.CountedF

namespace Rv64mc.Proof.Layout.MemoryF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Layout.FormReprT (FormT vecT_lt)
open Rv64mc.Proof.Layout.PairT (FlushesT OutT)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.ConcatFormT (SliceFT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.FormInKeep (formIn_move formIn_keep)
open Rv64mc.Proof.Layout.AddScaledVals (formIn_mono)
open Rv64mc.Proof.Layout.ConcatFormF (SliceV formIn_lo)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.StateDerivedF (flushesIn_keep)
open Rv64mc.Proof.Layout.MemoryT
open Rv64mc.Gen.Verifier.Layout.Flushes.Memory (Link tmpl)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-- **The functional precondition**: `PreT`, `self` holding `fl`, `address` holding `addr`, `count` the number `c`,
    `values` holding `vals`, every buffer below `NEXT`. -/
def PreF (env : Env) (fl : Flushes) (addr : Form) (c : Nat) (vals : List Form) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreT env regs m ∧ FlushesIn env m (regs .x10) fl ∧ FormIn 0#64 (env.next m) m (regs .x11) addr ∧
    (regs .x12).toNat = c ∧ SliceV env m (regs .x13) 2#64 vals

/-- **The functional postcondition**: `StateDerivedT.PostT`, `self` holding `memory fl addr count vals`. -/
def PostF (env : Env) (fl : Flushes) (addr : Form) (vals : List Form) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  StateDerivedT.PostT env regs m r' m' ∧
    FlushesIn env m' (regs .x10) (Model.FlushesRust.memory fl addr (regs .x12).toNat vals)

/-- **The functional total contract of `Flushes::memory`.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fl addr c vals, HoldsT env p i need (PreF env fl addr c vals) (PostF env fl addr vals) OutT AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fl addr c vals, HoldsW env p i need (PreF env fl addr c vals) (PostF env fl addr vals) OutT

theorem ofF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  fun fl addr c vals => (h fl addr c vals).holds_abort_code

/-- `SEP_MEM = E::new(2, 0)` is the generator. -/
theorem gen_eq : Model.ofLimbsW (2#64, 0#64) = LeanVM.Protocol.Verifier.gen := by
  rw [← Model.ofLimbsW_limbs LeanVM.Protocol.Verifier.gen, Model.limbs_gen]; rfl

/-- **`counted`'s values at its call**: `self` holding `fl`; the prefix `[constant(SEP_MEM), address]` at
    `top - 112`, the counter at `top - 64`, `values` as at the entry. -/
theorem vals_pre {m M1 M2 : MachineState} {top : Word} {regs R2 R' : Reg → Word} {fl : Flushes} {addr cf : Form}
    {vals : List Form} (hpre : PreT env regs m) (hFl : FlushesIn env m (regs .x10) fl)
    (hav : FormIn 0#64 (env.next m) m (regs .x11) addr) (hvv : SliceV env m (regs .x13) 2#64 vals)
    (h2 : regs .x2 = top) (hW : Windows env top m)
    (hstk : env.stackLimit.toNat + 112 ≤ top.toNat) (hF : env.Frame top Tactic.F m M1)
    (c1 : FormIn (env.next m) (env.next M1) M1 (top + 18446744073709551504#64)
      (Model.constantRust LeanVM.Protocol.Verifier.gen))
    (d1 : env.Frame (top + 18446744073709551504#64) (Spec.Layout.Term.Out R2 (chain M1 top (regs .x11)))
      (chain M1 top (regs .x11)) M2)
    (d2 : FormIn (env.next M1) (env.next M2) M2 (top + 18446744073709551552#64) cf)
    (r2 : R2 .x10 = top + 18446744073709551552#64)
    (s10 : R' .x10 = regs .x10) (s11 : R' .x11 = top + 18446744073709551504#64)
    (s12 : R' .x12 = top + 18446744073709551552#64) (s14 : R' .x14 = regs .x13) (s15 : R' .x15 = 2#64) :
    FlushesIn env M2 (R' .x10) fl ∧
      CountedF.ArgsV env [Model.constantRust LeanVM.Protocol.Verifier.gen, addr] cf vals R' M2 := by
  obtain ⟨⟨hV1, hV2, ⟨ha1, ha2⟩, -⟩, -, -, ⟨ho1, ho2⟩, hfa, hsv⟩ := hpre
  rw [h2] at ha1 ho1 hsv
  have hlay := env.layout
  have hge := hW.next_ge
  have hE := hW.heapEnd_le
  have htl := hW.top_le
  have hlt := vecT_lt hV1
  have t112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t88 := top_sub (top := top) (c := 18446744073709551528#64) (k := 88) rfl (by omega)
  have t80 := top_sub (top := top) (c := 18446744073709551536#64) (k := 80) rfl (by omega)
  have t72 := top_sub (top := top) (c := 18446744073709551544#64) (k := 72) rfl (by omega)
  have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  have n1 := hF.1
  have x1 := hF.2.1
  have nC : env.next (chain M1 top (regs .x11)) = env.next M1 := chain_get (by omega) (.inl (by omega))
  have n2 := d1.1
  have x2 := d1.2.1
  rw [nC] at n2
  have o2 : ∀ x : Word, Spec.Layout.Term.Out R2 (chain M1 top (regs .x11)) x →
      top.toNat - 64 ≤ x.toNat ∧ x.toNat < top.toNat - 40 := fun x hx => by
    unfold Spec.Layout.Term.Out InRange at hx; rw [r2] at hx; simp only [Layouts.Form.byteSize] at hx; omega
  have k12 : ∀ x : Word, (x.toNat < (env.next M1).toNat ∨ (top.toNat - 112 ≤ x.toNat ∧
      (x.toNat < top.toNat - 88 ∨ top.toNat - 40 ≤ x.toNat))) → M2.getMem x = M1.getMem x := fun x hx => by
    have hna : x ≠ env.nextAddr := fun e => by rw [e] at hx; omega
    rw [fkeep d1 (by omega) (by rw [nC]; omega) hna (fun h => by have := o2 x h; omega), chain_get (by omega)
      (by omega)]
  have F2 := frame2 hstk hF d1 r2
  have k02 : ∀ x : Word, (x.toNat < (env.next m).toNat ∨ top.toNat ≤ x.toNat) → M2.getMem x = m.getMem x :=
    fun x hx => F2.2.2 x fun hw => by
      rcases hw with hw | hw | hw | hw
      · omega
      · omega
      · rw [hw] at hx; omega
      · exact hw
  obtain ⟨w0, w8, w16⟩ := chain_hdr (M := M1) (a := regs .x11) (top := top) (by omega)
  have hfw := hfa.1.1
  unfold InWin at hfw
  simp only [Layouts.Vec.byteSize] at hfw
  have k1a : ∀ k, k ≤ 16 → M1.getMem (regs .x11 + BitVec.ofNat 64 k) = m.getMem (regs .x11 + BitVec.ofNat 64 k) :=
    fun k hk => hF.2.2 _ fun hw => by
      have e : (regs .x11 + BitVec.ofNat 64 k).toNat = (regs .x11).toNat + k := toNat_add_ofNat (by omega)
      rcases hw with hw | hw | hw | hw
      · omega
      · omega
      · rw [hw] at e; omega
      · exact hw
  have k2c : ∀ x : Word, top.toNat - 88 ≤ x.toNat → x.toNat < top.toNat - 64 →
      M2.getMem x = (chain M1 top (regs .x11)).getMem x := fun x l1 l2 => by
    have hna : x ≠ env.nextAddr := fun e => by rw [e] at l1; omega
    exact fkeep d1 (by omega) (by rw [nC]; omega) hna (fun h => by have := o2 x h; omega)
  have hn2 : (env.next m).toNat ≤ (env.next M2).toNat := by omega
  have G1 : FormIn 0#64 (env.next M2) M2 (top + 18446744073709551504#64)
      (Model.constantRust LeanVM.Protocol.Verifier.gen) := by
    refine formIn_mono (formIn_lo (formIn_keep c1 (fun j hj => k12 _ (.inr ⟨?_, .inl ?_⟩))
      fun x l1 l2 => k12 x (.inl l2)) (by simp)) n2
    all_goals rw [toNat_add_ofNat (by omega), t112]; omega
  have G2 : FormIn 0#64 (env.next M2) M2 (top + 18446744073709551504#64 + BitVec.ofNat 64 (24 * 1)) addr := by
    rw [show top + 18446744073709551504#64 + BitVec.ofNat 64 (24 * 1) = top + 18446744073709551528#64 by
      rw [BitVec.add_assoc]; rfl]
    refine formIn_mono (formIn_move hav (fun j hj => ?_) fun x _ l2 => k02 x (.inl l2)) hn2
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · show M2.getMem (top + 18446744073709551528#64 + 0#64) = m.getMem (regs .x11 + 0#64)
      rw [BitVec.add_zero, BitVec.add_zero, k2c _ (by omega) (by omega), w0]
      simpa using k1a 0 (by omega)
    · show M2.getMem (top + 18446744073709551528#64 + 8#64) = m.getMem (regs .x11 + 8#64)
      rw [StateDerivedT.add_add (d := 18446744073709551536#64) rfl, k2c _ (by omega) (by omega), w8]
      exact k1a 8 (by omega)
    · show M2.getMem (top + 18446744073709551528#64 + 16#64) = m.getMem (regs .x11 + 16#64)
      rw [StateDerivedT.add_add (d := 18446744073709551544#64) rfl, k2c _ (by omega) (by omega), w16]
      exact k1a 16 (by omega)
  rw [s10]
  refine ⟨flushesIn_keep hV1 hV2 hFl hn2 (fun x hx => k02 x (.inl hx)) (fun x l1 l2 => k02 x (.inr (by omega))),
    ?_, ?_, ?_⟩
  · rw [s11]
    refine ⟨rfl, by simp only [List.length_cons, List.length_nil]; omega, fun k hk => ?_⟩
    simp only [List.length_cons, List.length_nil] at hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simpa using G1
    · exact G2
  · rw [s12]; exact formIn_lo d2 (by simp)
  · rw [s14, s15]; exact CountedF.sliceV_mono hsv hvv (fun x hx => k02 x hx) hn2

/-- `counted`'s functional precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def KPreF (env : Env) (fl : Flushes) (pre : List Form) (counter : Form) (suffix : List Form)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  CountedF.PreF env fl pre counter suffix regs m

/-- `counted`'s functional postcondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def KPostF (env : Env) (fl : Flushes) (pre : List Form) (counter : Form) (suffix : List Form)
    (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  CountedF.PostF env fl pre counter suffix regs m r' m'

/-- The functional precondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PreFS (env : Env) (fl : Flushes) (addr : Form) (c : Nat) (vals : List Form) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreF env fl addr c vals regs m

theorem preFS_eq {fl : Flushes} {addr : Form} {c : Nat} {vals : List Form} :
    PreFS env fl addr c vals = PreF env fl addr c vals := by unfold PreFS; rfl

theorem kPostF_post {fl : Flushes} {pre suffix : List Form} {counter : Form} {regs r' : Reg → Word}
    {m m' : MachineState} (h : KPostF env fl pre counter suffix regs m r' m') : KPost env regs m r' m' := by
  unfold KPostF at h; unfold KPost; exact h.1

theorem kPostF_flushes {fl : Flushes} {pre suffix : List Form} {counter : Form} {regs r' : Reg → Word}
    {m m' : MachineState} {a : Word} (h : KPostF env fl pre counter suffix regs m r' m') (ha : regs .x10 = a)
    {k : Nat} (hk : (regs .x13).toNat = k) :
    FlushesIn env m' a (Model.FlushesRust.counted fl pre counter k suffix) := by
  unfold KPostF at h; rw [← ha, ← hk]; exact h.2

set_option rv_sym.heap true in
/-- **`Flushes::memory` returns `Model.FlushesRust.memory`.** -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needK : Nat} (hnK : 112 + Constant.need ≤ need) (hnC : 112 + needC ≤ need)
    (hnN : 112 + needK ≤ need)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    (hcnt : CountedF.SpecF env p L.counted.idx needK) : SpecF env p i need := by
  intro fl addr c vals
  have hcnt' : HoldsT env p L.counted.idx needK
      (KPreF env fl [Model.constantRust LeanVM.Protocol.Verifier.gen, addr] (Model.colRust c 1) vals)
      (KPostF env fl [Model.constantRust LeanVM.Protocol.Verifier.gen, addr] (Model.colRust c 1) vals) OutT
      AbortStop := by
    unfold KPreF KPostF; exact hcnt _ _ _ _
  suffices h : HoldsT env p i need (PreFS env fl addr c vals) (PostF env fl addr vals) OutT AbortStop by
    rwa [preFS_eq] at h
  rv_autoT hp with [hL, hnK, hnC, hnN] using [hconst (Model.ofLimbsW (2#64, 0#64)), hcol, hcnt']
  all_goals
    have hP0 : PreF env fl addr c vals regs m := by rw [← preFS_eq]; exact hpre_6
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
  · unfold KPreF CountedF.PreF
    have h16' : FormIn (env.next m) (env.next m1) m1 (top + 18446744073709551504#64)
        (Model.constantRust LeanVM.Protocol.Verifier.gen) := by rw [← gen_eq]; exact hret1_16
    have h26' : FormIn (env.next m1) (env.next m2) m2 (top + 18446744073709551552#64) (Model.colRust c 1) := by
      rw [← hP0.2.2.2.1]; exact hret2_16
    exact ⟨cnt_pre hP hpre_2 hpre_8 hpre_7 hlim F1 hret1_16 ⟨hret1_17, hret1_18⟩ hret2_14 hret2_16
      ⟨hret2_17, hret2_18⟩ rfl rfl rfl rfl rfl rfl rfl,
      vals_pre hP hP0.2.1 hP0.2.2.1 hP0.2.2.2.2 hpre_2 hpre_8 hlim F1 h16' hret2_14 h26' rfl rfl rfl rfl rfl rfl⟩
  all_goals
    obtain ⟨k3, F3, hPost⟩ := post hP hpre_2 hpre_8 hlim F2 hret3_14 (kPostF_post hret3_16) rfl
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
  · refine ⟨⟨rfl, s16, s24, s32, s40, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, F3, hret3_15, hPost _, ?_⟩
    have h := kPostF_flushes hret3_16 rfl hP0.2.2.2.1
    unfold Model.FlushesRust.memory
    rw [hP0.2.2.2.1]
    exact h

end Rv64mc.Proof.Layout.MemoryF

/-- info: 'Rv64mc.Proof.Layout.MemoryF.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.MemoryF.totalF
