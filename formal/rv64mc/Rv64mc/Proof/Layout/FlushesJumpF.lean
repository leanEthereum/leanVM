/-
  Rv64mc.Proof.Layout.FlushesJumpF

  `flushes_jump` (function 191) returns `Model.flushesJumpRust`: the `Flushes` at `sret` holds the Model's value
  (`PairW.FlushesIn`). The run is `FlushesJumpT`'s, with `prod` and `col` taken with their `self` values
  (`LayoutLimbF.ProdAF`, `ColAF`), each `add` by its functional contract with ghosts chosen by the state
  (`FormAddG`), and `state_derived` by `StateDerivedF` with `StateDerivedFootT`; the second half is
  `FlushesJumpTailF`'s. `npc` (at `top - 120`) and `nfp` (at `top - 72`) are each the sum of two products and a
  column: each `add`'s `self` is kept across the next builder (`exJ`), and `npc`'s value, its region ending at `NEXT`
  after it was built, is kept across `nfp`'s five calls (`fx_term`, `fx_add`: the second chain's blocks lie above
  it). The `Flushes` is empty until `state_derived` (`empty_of_finv`), so `state_derived`'s `Below` holds.

  ## Main definitions

  * `npc`, `nfp`, `fl0`, `PostF`, `SpecF`, `specW`, `J1F`, `J2F`

  ## Main results

  * `fl_eq`, `empty_of_finv`, `formIn_fixed`, `fx_term`, `fx_add`, `exJ`, `p41F`, `p70F`, `totalF`
-/

import Rv64mc.Proof.Layout.FlushesJumpTailF
import Rv64mc.Proof.Layout.FlushesJumpT
import Rv64mc.Proof.Layout.MemoryIfF

namespace Rv64mc.Proof.Layout.FlushesJumpF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.FlushesMoveT (FFoot)
open Rv64mc.Proof.Layout.FlushesBuildT (FInv)
open Rv64mc.Proof.Layout.MemoryIfT (Fresh40 APre APost)
open Rv64mc.Proof.Layout.StateDerivedFootT (TermBlk)
open Rv64mc.Proof.Layout.StateDerivedT (top_sub)
open Rv64mc.Proof.Layout.StateDerivedF (Below ArgsIn)
open Rv64mc.Proof.Layout.LayoutLimbF (formIn_lo ColAF ProdAF)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV formIn_mono)
open Rv64mc.Proof.Layout.AddScaledF (Hide hide_iff)
open Rv64mc.Proof.Layout.FormAddG (Extra)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.FlushesInBuild (FlIn keep_call formIn_keep')
open Rv64mc.Proof.Layout.FlushesSetT (PreT PostT OutT cs Hi fnat self_nat ent ent_ok alloc_step)
open Rv64mc.Proof.Layout.FlushesJumpPartsT (SDPre SDPost Fresh40.mono cstep ckeep astep apre sd_pre sdstep)
open Rv64mc.Proof.Layout.FlushesJumpT (J1 J2 s48_8 s48_16 ent_next)
open Rv64mc.Proof.Layout.FlushesJumpTailF (tailV PostV Col1)
open Rv64mc.Gen.Verifier.Layout.FlushesJump (Link tmpl d_c8_f13ee6ed_words d_c8_23d7f42b_words d_c8_aae89fc0_words)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-- `npc`, as the binary builds it: `prod(13, 6, 0) + prod(13, 0, 1) + col(0, 1)`. -/
abbrev npc : Form :=
  Model.addRust (Model.addRust (Model.prodRust 13 6 0) (Model.prodRust 13 0 1)) (Model.colRust 0 1)

/-- `nfp`, as the binary builds it: `prod(13, 7, 0) + prod(13, 1, 0) + col(1, 0)`. -/
abbrev nfp : Form :=
  Model.addRust (Model.addRust (Model.prodRust 13 7 0) (Model.prodRust 13 1 0)) (Model.colRust 1 0)

/-- The `Flushes` after `state_derived`. -/
abbrev fl0 : Flushes := Model.FlushesRust.stateDerived {} 0 1 npc nfp

/-- **The binary's value is the Model's.** -/
theorem fl_eq : tailV fl0 = Model.flushesJumpRust := by
  unfold Model.flushesJumpRust tailV FlushesJumpTailF.mc2V FlushesJumpTailF.mc1V FlushesJumpTailF.bcV
    FlushesSetF.ops
  rw [show FlushesSetF.z = 0 from MemoryColsF.ofLimbsW_zero]
  rfl

/-- **The functional postcondition**: `PostT`, `sret` holding `Model.flushesJumpRust`. -/
def PostF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ FlushesIn env m' (regs .x10) Model.flushesJumpRust

/-- **The functional total contract of `flushes_jump`.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostF env) OutT AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsW env p i need (PreT env) (PostF env) OutT

theorem ofF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  h.holds_abort_code

/-! ## Values across the builders -/

/-- **An empty `Flushes`**: one whose footprint lies in `[NEXT at entry, NEXT at entry)` holds `{}`, its buffers
    empty. -/
theorem empty_of_finv {m M : MachineState} {a : Word} (hF : FInv env m a (env.next m).toNat M) :
    FlushesIn env M a {} ∧ ∀ lo : Word, Below M a lo ∧ Below M (a + 24#64) lo := by
  have c1 : (vecCap M a).toNat = 0 := by
    by_contra h
    have := hF.2.1 (vecPtr M a) (.inl ⟨Nat.le_refl _, by unfold PairFormT.hi; omega⟩)
    omega
  have c2 : (vecCap M (a + 24#64)).toNat = 0 := by
    by_contra h
    have := hF.2.1 (vecPtr M (a + 24#64)) (.inr (.inl ⟨Nat.le_refl _, by unfold PairFormT.hi; omega⟩))
    omega
  have l1 := hF.1.1.2.2
  have l2 := hF.1.2.1.2.2
  refine ⟨⟨by simp only [List.length_nil]; omega, by simp only [List.length_nil]; omega, fun i hi => ?_,
    fun i hi => ?_⟩, fun lo => ⟨.inl c1, .inl c2⟩⟩ <;> simp at hi

/-- **A `Form`'s value in a fixed region kept by a call** writing neither its header nor its region. -/
theorem formIn_fixed {lo N b t : Word} {out : Word → Prop} {M M' : MachineState} {f : Form}
    (h : FormIn lo N M b f) (hf : env.Frame t out M M') (hlim : env.stackLimit.toNat ≤ t.toNat)
    (hb : b.toNat + 24 < 2 ^ 64) (hbt : t.toNat ≤ b.toNat) (hN : N.toNat ≤ (env.next M).toNat)
    (hbo : ∀ x : Word, b.toNat ≤ x.toNat → x.toNat < b.toNat + 24 → ¬ out x)
    (hro : ∀ x : Word, lo.toNat ≤ x.toNat → x.toNat < N.toNat → ¬ out x) : FormIn lo N M' b f :=
  formIn_keep' h hb (fun x l1 l2 => keep_call hf hlim (.inl (by omega)) (hbo x l1 l2))
    fun x l1 l2 => keep_call hf hlim (.inr (by omega)) (hro x l1 l2)

/-- **Kept by a builder into the frame slot `d`**, a `Form` in the frame apart from `d` whose region lies below
    `NEXT`. -/
theorem fx_term {lo N b d top : Word} {R' : Reg → Word} {M M' : MachineState} {f : Form}
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000)
    (hf : env.Frame (top + 18446744073709551440#64) (Term.Out R' M) M M') (r10 : R' .x10 = d)
    (hd : top.toNat - 176 ≤ d.toNat) (hb : top.toNat - 176 ≤ b.toNat ∧ b.toNat + 24 ≤ top.toNat)
    (hbd : b.toNat + 24 ≤ d.toNat ∨ d.toNat + 24 ≤ b.toNat) (hN : N.toNat ≤ (env.next M).toNat)
    (h : FormIn lo N M b f) : FormIn lo N M' b f := by
  have hlay := env.layout
  obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
  have x2 := hf.2.1
  have n2 := hf.1
  have ho : ∀ x : Word, Term.Out R' M x → d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + 24 := fun x h => by
    unfold Term.Out InRange at h; rw [r10] at h; simp only [Layouts.Form.byteSize] at h; exact h
  exact formIn_fixed h hf (by omega) (by omega) (by omega) hN (fun x l1 l2 h => by have := ho x h; omega)
    fun x l1 l2 h => by have := ho x h; omega

/-- **Kept by an `add` into the frame slot `s` of `self` at the frame slot `g`**, whose block starts from `L`: a
    `Form` in the frame apart from both whose region ends by `L`. -/
theorem fx_add {lo N b s g top : Word} {R : Reg → Word} {M M' : MachineState} {f : Form} {L : Nat}
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000)
    (hf : env.Frame (top + 18446744073709551440#64) (FormAddT.OutT R M) M M') (r10 : R .x10 = s)
    (r11 : R .x11 = g) (Rg : Fresh40 M g L (env.next M).toNat)
    (hs : top.toNat - 176 ≤ s.toNat) (hg : top.toNat - 176 ≤ g.toNat)
    (hb : top.toNat - 176 ≤ b.toNat ∧ b.toNat + 24 ≤ top.toNat)
    (hbs : b.toNat + 24 ≤ s.toNat ∨ s.toNat + 24 ≤ b.toNat) (hbg : b.toNat + 24 ≤ g.toNat ∨ g.toNat + 24 ≤ b.toNat)
    (hN : N.toNat ≤ L) (hL : L ≤ (env.next M).toNat) (h : FormIn lo N M b f) : FormIn lo N M' b f := by
  have hlay := env.layout
  obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
  have x2 := hf.2.1
  have n2 := hf.1
  have ho : ∀ x : Word, FormAddT.OutT R M x → (s.toNat ≤ x.toNat ∧ x.toNat < s.toNat + 24) ∨
      (g.toNat ≤ x.toNat ∧ x.toNat < g.toNat + 24) ∨ (L ≤ x.toNat ∧ x.toNat < (env.next M).toNat) := fun x h => by
    unfold FormAddT.OutT InRange at h
    rw [r10, r11] at h
    unfold Fresh40 at Rg
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · rcases Rg with h0 | ⟨h1, h2⟩
      · rw [h0] at h; omega
      · exact .inr (.inr (by omega))
  exact formIn_fixed h hf (by omega) (by omega) (by omega) (by omega)
    (fun x l1 l2 h => by rcases ho x h with h' | h' | h' <;> omega)
    fun x l1 l2 h => by rcases ho x h with h' | h' | h' <;> omega

/-- **An `add`'s values** at a call from `top - 176` after a builder into `top - 48`: `self` at the frame slot `a`
    holding `f1` in `[lo, NEXT)` with its block from `lo`, kept across the builder; `other` the builder's `Form` holding
    `f2`. -/
theorem exJ {M1 M2 : MachineState} {top a lo : Word} {R2 : Reg → Word} {f1 f2 : Form}
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000)
    (ha : top.toNat - 120 ≤ a.toNat ∧ a.toNat + 24 ≤ top.toNat - 48)
    (d2 : env.Frame (top + 18446744073709551440#64) (Term.Out R2 M1) M1 M2)
    (r2 : R2 .x10 = top + 18446744073709551568#64)
    (V1 : SelfV env lo a M1 f1.terms) (hlo : lo.toNat ≤ (env.next M1).toNat)
    (B1 : Fresh40 M1 a lo.toNat (env.next M1).toNat)
    (e2 : FormIn (env.next M1) (env.next M2) M2 (top + 18446744073709551568#64) f2)
    (V2 : SelfV env (env.next M1) (top + 18446744073709551568#64) M2 f2.terms) :
    ∀ R : Reg → Word, R .x11 = a → R .x12 = M2.getMem (top + 18446744073709551576#64) →
      R .x13 = M2.getMem (top + 18446744073709551584#64) →
      Extra env f1 f2.terms lo (env.next M1) (env.next M2) R M2 := by
  intro R s11 s12 s13
  have hlay := env.layout
  obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
  have t48 := top_sub (top := top) (c := 18446744073709551568#64) (k := 48) rfl (by omega)
  have o2 : ∀ x : Word, Term.Out R2 M1 x → top.toNat - 48 ≤ x.toNat ∧ x.toNat < top.toNat - 24 := fun x hx => by
    unfold Term.Out InRange at hx; rw [r2] at hx; simp only [Layouts.Form.byteSize] at hx; omega
  have n2 := d2.1
  have x2 := d2.2.1
  obtain ⟨V1', p1, c1⟩ := MemoryIfF.selfV_thru d2 V1 (by omega) (by omega) (by omega) fun x hx => by
    have := o2 x hx; omega
  refine MemoryIfF.ex_of V1' (by omega) e2 (FormAddG.selfV_idx V2) (Nat.le_refl _) (by omega) ?_ s11
    (by rw [s12, s48_8]) (by rw [s13, s48_16])
  unfold Fresh40 at B1 ⊢
  rw [p1, c1]
  omega

/-! ## The parts -/

/-- `J1` and `npc`'s value at `top - 120`, its region ending at `NEXT`. -/
def J1F (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  J1 env top ret regs m R M ∧ FormIn (env.next m) (env.next M) M (top + 18446744073709551496#64) npc

/-- `J2` and `npc`'s and `nfp`'s values at `top - 120` and `top - 72`. -/
def J2F (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  J2 env top ret regs m R M ∧ FormIn (env.next m) (env.next M) M (top + 18446744073709551496#64) npc ∧
    FormIn (env.next m) (env.next M) M (top + 18446744073709551544#64) nfp

set_option rv_sym.heap true in
/-- **From label 41** (pc 83): `FlushesJumpT.p41`'s run, `nfp` built with its value (`exJ`), `npc`'s kept (`fx_term`,
    `fx_add`), then `p70F`. -/
theorem p41F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needP needA : Nat} (hnC : 176 + needC ≤ need) (hnP : 176 + needP ≤ need)
    (hnA : 176 + needA ≤ need)
    (hcol : ColAF env p L.col.idx needC) (hprod : ProdAF env p L.prod.idx needP)
    (hadd : FormAddG.SpecG env p L.add.idx needA)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h141 : ∀ R M, J2F env top ret regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 141, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J1F env top ret regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 83, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hJ
  obtain ⟨⟨r2, r8, hH, hM, hF, G0, B0⟩, U0⟩ := hJ
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  have hadd' : HoldsT env p L.add.idx needA
      (fun regs m => APre env regs m ∧ Hide (∃ f os lo2 hi2, Extra env f os (env.next M) lo2 hi2 regs m))
      (fun regs m r' m' => APost env regs m r' m' ∧ Hide (∀ f os lo2 hi2, Extra env f os (env.next M) lo2 hi2 regs m →
        SelfV env (env.next M) (regs .x10) m' (Model.addRust f ⟨os⟩).terms)) FormAddT.OutT AbortStop :=
    hadd (env.next M)
  have hnM : (env.next m).toNat ≤ (env.next M).toNat := hF.2.2.2
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) (env.next m).toNat M := fun _ => hF
  replace G0 : True → FormT env M (top + 18446744073709551496#64) := fun _ => G0
  replace B0 : True → Fresh40 M (top + 18446744073709551496#64) (env.next m).toNat (env.next M).toNat :=
    fun _ => B0
  replace U0 : True → FormIn (env.next m) (env.next M) M (top + 18446744073709551496#64) npc := fun _ => U0
  rv_introT r2
  rv_symT hp stop [141] with [hL, hnC, hnP, hnA] using [hcol, hprod, hadd']
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  all_goals
    obtain ⟨t120, -, -, t96, -, -, t72, -, -, t48, -, -⟩ := fnat (top := top) (by omega)
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    obtain ⟨M1, F1, A1, BA1⟩ := cstep (d := top + 18446744073709551544#64) hW h16 hlim (hM trivial) (hF trivial)
      ⟨by omega, by omega⟩ (by omega) hret1_14 rfl hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_21
    obtain ⟨G1, B1⟩ := ckeep (d := top + 18446744073709551544#64) hlim htl hret1_14 rfl
      (G0 trivial) (B0 trivial) (Nat.le_refl _) (by omega) (by omega) (by omega)
    obtain ⟨M2, F2, P2, BP2⟩ := cstep (d := top + 18446744073709551568#64) hW h16 hlim M1 F1
      ⟨by omega, by omega⟩ (by omega) hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_21
    obtain ⟨G2, B2⟩ := ckeep (d := top + 18446744073709551568#64) hlim htl hret2_14 rfl
      G1 B1 n1 (by omega) (by omega) (by omega)
    obtain ⟨A2, BA2⟩ := ckeep (d := top + 18446744073709551568#64) hlim htl hret2_14 rfl
      A1 BA1 (Nat.le_refl _) (by omega) (by omega) (by omega)
    have U1 := fx_term (d := top + 18446744073709551544#64) hlim htl hret1_14 rfl (by omega) ⟨by omega, by omega⟩
      (by omega) (Nat.le_refl _) (U0 trivial)
    have U2 := fx_term (d := top + 18446744073709551568#64) hlim htl hret2_14 rfl (by omega) ⟨by omega, by omega⟩
      (by omega) (by omega) U1
    have X1 := exJ (a := top + 18446744073709551544#64) hlim htl ⟨by omega, by omega⟩ hret2_14 rfl
      ⟨hret1_19, hret1_20⟩ n1 (MemoryIfT.blk_of hret1_16) hret2_16 ⟨hret2_19, hret2_20⟩
  · exact apre hlim htl (s := top + 18446744073709551520#64) ⟨by omega, by omega⟩ (by omega)
      ⟨by omega, by omega⟩ (by omega) A2 P2 BA2 BP2 rfl rfl rfl (by rw [s48_8]; rfl) (by rw [s48_16]; rfl)
  · exact hide_iff.2 ⟨_, _, _, _, X1 _ rfl rfl rfl⟩
  all_goals
    have W3 := (hide_iff.1 hret3_17) _ _ _ _ (X1 _ rfl rfl rfl)
    have n3 := hret3_14.1
    have n4 := hret4_14.1
    have hN := (hF trivial).2.2.2
    have U3 := fx_add (s := top + 18446744073709551520#64) (g := top + 18446744073709551544#64) hlim htl hret3_14
      rfl rfl (Fresh40.mono BA2 (Nat.le_refl _) n2) (by omega) (by omega) ⟨by omega, by omega⟩ (by omega)
      (by omega) (Nat.le_refl _) (by omega) U2
    obtain ⟨M3, F3, C3, BC3, K3⟩ := astep (s := top + 18446744073709551520#64) (f := top + 18446744073709551544#64)
      hW h16 hlim M2 F2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Fresh40.mono BA2 (Nat.le_refl _) n2) hN
      (by omega)
      hret3_14 hret3_16 rfl rfl rfl hret3_15 hret3_18
    obtain ⟨G3, B3⟩ := K3 _ _ _ G2 B2 (Nat.le_refl _) (by omega) (by omega) (by omega)
    obtain ⟨M4, F4, D4, BD4⟩ := cstep (d := top + 18446744073709551568#64) hW h16 hlim M3 F3
      ⟨by omega, by omega⟩ (by omega) hret4_14 rfl hret4_16 ⟨hret4_17, hret4_18⟩ hret4_15 hret4_21
    obtain ⟨G4, B4⟩ := ckeep (d := top + 18446744073709551568#64) hlim htl hret4_14 rfl
      G3 B3 (by omega) (by omega) (by omega) (by omega)
    obtain ⟨C4, BC4⟩ := ckeep (d := top + 18446744073709551568#64) hlim htl hret4_14 rfl
      C3 BC3 (Nat.le_refl _) (by omega) (by omega) (by omega)
    have U4 := fx_term (d := top + 18446744073709551568#64) hlim htl hret4_14 rfl (by omega) ⟨by omega, by omega⟩
      (by omega) (by omega) U3
    have X2 := exJ (a := top + 18446744073709551520#64) hlim htl ⟨by omega, by omega⟩ hret4_14 rfl
      W3 (by omega) BC3 hret4_16 ⟨hret4_19, hret4_20⟩
  · exact apre hlim htl (s := top + 18446744073709551544#64) ⟨by omega, by omega⟩ (by omega)
      ⟨by omega, by omega⟩ (by omega) C4 D4 BC4 BD4 rfl rfl rfl (by rw [s48_8]; rfl) (by rw [s48_16]; rfl)
  · exact hide_iff.2 ⟨_, _, _, _, X2 _ rfl rfl rfl⟩
  · have W5 := (hide_iff.1 hret5_17) _ _ _ _ (X2 _ rfl rfl rfl)
    have n5 := hret5_14.1
    have U5 := fx_add (s := top + 18446744073709551544#64) (g := top + 18446744073709551520#64) hlim htl hret5_14
      rfl rfl (Fresh40.mono BC4 (Nat.le_refl _) n4) (by omega) (by omega) ⟨by omega, by omega⟩ (by omega)
      (by omega) (by omega) (by omega) U4
    obtain ⟨M5, F5, N5, BN5, K5⟩ := astep (s := top + 18446744073709551544#64) (f := top + 18446744073709551520#64)
      hW h16 hlim M4 F4 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Fresh40.mono BC4 (Nat.le_refl _) n4) hN
      (by omega)
      hret5_14 hret5_16 rfl rfl rfl hret5_15 hret5_18
    obtain ⟨G5, B5⟩ := K5 _ _ _ G4 B4 (Nat.le_refl _) (by omega) (by omega) (by omega)
    exact h141 _ _ ⟨⟨⟨rfl, r8, ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩, M5, F5, G5,
      Fresh40.mono B5 (Nat.le_refl _) (by omega)⟩, N5, Fresh40.mono BN5 hN (Nat.le_refl _)⟩,
      formIn_mono U5 (by omega), formIn_lo W5.1 hnM⟩

/-- `state_derived`'s functional and total preconditions at `{}`, `npc`, `nfp`, sealed so that the executor leaves
    them as one goal. -/
@[irreducible] def SDPreF (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  StateDerivedF.PreF env {} npc nfp regs m ∧ StateDerivedT.PreT env regs m

/-- `state_derived`'s functional and footprint postconditions, sealed so that the executor keeps them as one
    hypothesis. -/
@[irreducible] def SDPostF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  StateDerivedF.PostF env {} npc nfp regs m r' m' ∧ StateDerivedFootT.PostF env regs m r' m'

theorem sd_specF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : StateDerivedF.SpecF env p i need)
    (h' : StateDerivedFootT.SpecF env p i need) :
    HoldsT env p i need (SDPreF env) (SDPostF env) PairT.OutT AbortStop := by
  unfold SDPreF SDPostF; exact (h {} npc nfp).and_both h'

set_option rv_sym.heap true in
/-- **From label 70** (pc 141): `state_derived` with `self` holding `{}` and `npc`, `nfp` their values, `alloc`,
    then `FlushesJumpTailF.p79F` with `self` holding `fl0`. -/
theorem p70F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needA : Nat} (hnS : 176 + needS ≤ need) (hnA : 176 + needA ≤ need)
    (hsd : HoldsT env p L.stateDerived.idx needS (SDPreF env) (SDPostF env) PairT.OutT AbortStop)
    (hal : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h159 : ∀ R M N, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      N ≤ (R .x10).toNat → (R .x10).toNat % 8 = 0 → (R .x10).toNat + 120 = (env.next M).toNat →
      FlIn env N M (top + 18446744073709551448#64) fl0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 159, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J2F env top ret regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 141, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hJ
  obtain ⟨⟨⟨r2, r8, hH, hM, hF, G1, B1⟩, G2, B2⟩, U1, U2⟩ := hJ
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  have hnM : (env.next m).toNat ≤ (env.next M).toNat := hF.2.2.2
  obtain ⟨hE, hB⟩ := empty_of_finv hF
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) (env.next m).toNat M := fun _ => hF
  replace G1 : True → FormT env M (top + 18446744073709551496#64) := fun _ => G1
  replace B1 : True → Fresh40 M (top + 18446744073709551496#64) (env.next m).toNat (env.next M).toNat :=
    fun _ => B1
  replace G2 : True → FormT env M (top + 18446744073709551544#64) := fun _ => G2
  replace B2 : True → Fresh40 M (top + 18446744073709551544#64) (env.next m).toNat (env.next M).toNat :=
    fun _ => B2
  replace U1 : True → FormIn (env.next m) (env.next M) M (top + 18446744073709551496#64) npc := fun _ => U1
  replace U2 : True → FormIn (env.next m) (env.next M) M (top + 18446744073709551544#64) nfp := fun _ => U2
  replace hE : True → FlushesIn env M (top + 18446744073709551448#64) {} := fun _ => hE
  replace hB : True → ∀ lo : Word, Below M (top + 18446744073709551448#64) lo ∧
      Below M (top + 18446744073709551448#64 + 24#64) lo := fun _ => hB
  rv_introT r2
  rv_symT hp stop [159] with [hL, hnS, hnA] using [hsd, hal, hpanic]
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · unfold SDPreF StateDerivedF.PreF
    refine ⟨⟨?_, hE trivial, env.next m, hnM, U1 trivial, U2 trivial, (hB trivial _).1, (hB trivial _).2⟩, ?_⟩
    all_goals
      rw [show StateDerivedT.PreT env = SDPre env from by unfold SDPre; rfl]
      exact sd_pre hW h16 hlim (hF trivial) (G1 trivial) (G2 trivial) rfl rfl rfl rfl
  unfold SDPostF StateDerivedF.PostF StateDerivedFootT.PostF at hret1_16
  obtain ⟨⟨-, hv⟩, hS, hg⟩ := hret1_16
  obtain ⟨M1, F1⟩ := sdstep hW hlim (hM trivial) (hF trivial) (G1 trivial) (B1 trivial) (G2 trivial) (B2 trivial)
    hret1_14 rfl hret1_17 hret1_15 hS.1 hg
  have fl1' := FlushesInBuild.FlIn.of (env := env) (a := top + 18446744073709551448#64) hv F1.1.1 F1.1.2.1
  obtain ⟨M2, F2⟩ := alloc_step hW h16 hlim M1 F1 hret2_14 hret2_19 hret2_15
  have fl2' : FlIn env (env.next m1).toNat m2 (top + 18446744073709551448#64) fl0 := by
    have hlay := env.layout
    have htl := hW.top_le
    obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
    exact fl1'.keep (fun x hx => keep_call hret2_14 (by omega) (.inr hx) id)
      fun b l1 l2 => keep_call hret2_14 (by omega) (.inl (by omega)) id
  refine h159 _ _ _ rfl r8 ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ M2 F2 hret2_16 hret2_17 ?_ fl2'
  rw [Tactic.rf_get_x10, ← hret2_18]; rfl

/-- **A static column of one word** from the link's data facts. -/
theorem col1_of {m : MachineState} {top : Word} {D : DataRef} {w : Word} (hW : Windows env top m)
    (hd : DataRef.InData env [(D, [w])])
    (hck : env.heapEnd.toNat ≤ (D.hi + D.lo).toNat ∧ (D.hi + D.lo).toNat + 8 ≤ env.nextAddr.toNat) :
    Col1 env D [w] := by
  have c := Layout.CloneFormsT.data_ok hW hd (List.mem_singleton_self _) (by simp)
  exact ⟨c.1, c.2, hd.words (List.mem_singleton_self _), rfl, hck⟩

set_option rv_sym.heap true in
/-- **`flushes_jump` returns `Model.flushesJumpRust`**, total, with 176 bytes of stack beyond its callees'. -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    (hd1 : DataRef.InData env [(L.d_c8_f13ee6ed, d_c8_f13ee6ed_words)])
    (hd2 : DataRef.InData env [(L.d_c8_23d7f42b, d_c8_23d7f42b_words)])
    (hd3 : DataRef.InData env [(L.d_c8_aae89fc0, d_c8_aae89fc0_words)])
    (hck1 : env.heapEnd.toNat ≤ (L.d_c8_f13ee6ed.hi + L.d_c8_f13ee6ed.lo).toNat ∧
      (L.d_c8_f13ee6ed.hi + L.d_c8_f13ee6ed.lo).toNat + 8 ≤ env.nextAddr.toNat)
    (hck2 : env.heapEnd.toNat ≤ (L.d_c8_23d7f42b.hi + L.d_c8_23d7f42b.lo).toNat ∧
      (L.d_c8_23d7f42b.hi + L.d_c8_23d7f42b.lo).toNat + 8 ≤ env.nextAddr.toNat)
    (hck3 : env.heapEnd.toNat ≤ (L.d_c8_aae89fc0.hi + L.d_c8_aae89fc0.lo).toNat ∧
      (L.d_c8_aae89fc0.hi + L.d_c8_aae89fc0.lo).toNat + 8 ≤ env.nextAddr.toNat)
    {need needS needA needC needB needP needM needD : Nat} (hnS : 176 + needS ≤ need) (hnA : 176 + needA ≤ need)
    (hnK : 176 + Constant.need ≤ need) (hnC : 176 + needC ≤ need) (hnB : 176 + needB ≤ need)
    (hnP : 176 + needP ≤ need) (hnM : 176 + needM ≤ need) (hnD : 176 + needD ≤ need)
    (hprodT : ProdAlT.prodSpecT env p L.prod.idx needP) (hprodF : ProdF.prodSpecF env p L.prod.idx needP)
    (hadd : FormAddG.SpecG env p L.add.idx needD)
    (hcolT : ColAlT.colSpecT env p L.col.idx needC) (hcolF : ColF.colSpecF env p L.col.idx needC)
    (hsd : StateDerivedF.SpecF env p L.stateDerived.idx needS)
    (hsdF : StateDerivedFootT.SpecF env p L.stateDerived.idx needS)
    (halloc : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hbc : BytecodeF.SpecF env p L.bytecode.idx needB)
    (hmc : MemoryColsF.SpecF env p L.memoryCols.idx needM) (hmcF : MemoryColsFootT.SpecF env p L.memoryCols.idx needM)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx 0) : SpecF env p i need := by
  have hprod := LayoutLimbF.prodAF_of hprodT hprodF
  have hcol := LayoutLimbF.colAF_of hcolT hcolF
  have hsd' := sd_specF hsd hsdF
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    halloc.mono_stop fun _ _ _ _ _ h => h.1
  have hbc' := FlushesBuildF.bc_specF hbc fl0 FlushesSetF.ops
  rv_autoT hp stop [83] with [hL, hnP, hnD, hnC] using [hprod, hadd (env.next m), hcol]
  all_goals
    have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
    have htl := hpre_10.top_le
    obtain ⟨M0, F0, -⟩ := ent_ok (ret := ret) (regs := regs) hpre_10 hpre_9 hlim hpre_4 hpre_5
    obtain ⟨t120, -, -, t96, -, -, t72, -, -, t48, -, -⟩ := fnat (top := top) (by omega)
    have n0 := F0.2.2.2
    have hn0 := ent_next (ret := ret) (regs := regs) hpre_10 hlim
    have hn0' := congrArg BitVec.toNat hn0
    have e1 := hret1_16
    rw [← hn0] at e1
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    obtain ⟨M1, F1, A1, BA1⟩ := cstep (d := top + 18446744073709551544#64) hpre_10 hpre_9 hlim M0 F0
      ⟨by omega, by omega⟩ (by omega) hret1_14 rfl e1 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_21
    obtain ⟨M2, F2, P2, BP2⟩ := cstep (d := top + 18446744073709551568#64) hpre_10 hpre_9 hlim M1 F1
      ⟨by omega, by omega⟩ (by omega) hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_21
    obtain ⟨A2, BA2⟩ := ckeep (d := top + 18446744073709551568#64) hlim htl hret2_14 rfl
      A1 BA1 (Nat.le_refl _) (by omega) (by omega) (by omega)
    have X1 := exJ (a := top + 18446744073709551544#64) hlim htl ⟨by omega, by omega⟩ hret2_14 rfl
      ⟨hret1_19, hret1_20⟩ (hn0'.symm.le.trans n1) (MemoryIfT.blk_of hret1_16) hret2_16 ⟨hret2_19, hret2_20⟩
  · exact apre hlim htl (s := top + 18446744073709551520#64) ⟨by omega, by omega⟩ (by omega)
      ⟨by omega, by omega⟩ (by omega) A2 P2 BA2 BP2 rfl rfl rfl (by rw [s48_8]; rfl) (by rw [s48_16]; rfl)
  · exact hide_iff.2 ⟨_, _, _, _, X1 _ rfl rfl rfl⟩
  all_goals
    have W3 := (hide_iff.1 hret3_17) _ _ _ _ (X1 _ rfl rfl rfl)
    have n3 := hret3_14.1
    have n4 := hret4_14.1
    obtain ⟨M3, F3, C3, BC3, -⟩ := astep (s := top + 18446744073709551520#64) (f := top + 18446744073709551544#64)
      hpre_10 hpre_9 hlim M2 F2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Fresh40.mono BA2 (Nat.le_refl _) n2)
      n0 (by have := F2.2.2.2; omega) hret3_14 hret3_16 rfl rfl rfl hret3_15 hret3_18
    obtain ⟨M4, F4, D4, BD4⟩ := cstep (d := top + 18446744073709551568#64) hpre_10 hpre_9 hlim M3 F3
      ⟨by omega, by omega⟩ (by omega) hret4_14 rfl hret4_16 ⟨hret4_17, hret4_18⟩ hret4_15 hret4_21
    obtain ⟨C4, BC4⟩ := ckeep (d := top + 18446744073709551568#64) hlim htl hret4_14 rfl
      C3 BC3 (Nat.le_refl _) (by omega) (by omega) (by omega)
    have BC3' : Fresh40 m3 (top + 18446744073709551520#64) (env.next m).toNat (env.next m3).toNat := by
      rw [← hn0']; exact BC3
    have X2 := exJ (a := top + 18446744073709551520#64) hlim htl ⟨by omega, by omega⟩ hret4_14 rfl
      W3 (hn0'.symm.le.trans (n1.trans (n2.trans n3))) BC3' hret4_16 ⟨hret4_19, hret4_20⟩
  · exact apre hlim htl (s := top + 18446744073709551496#64) ⟨by omega, by omega⟩ (by omega)
      ⟨by omega, by omega⟩ (by omega) C4 D4 BC4 BD4 rfl rfl rfl (by rw [s48_8]; rfl) (by rw [s48_16]; rfl)
  · exact hide_iff.2 ⟨_, _, _, _, X2 _ rfl rfl rfl⟩
  · have W5 := (hide_iff.1 hret5_17) _ _ _ _ (X2 _ rfl rfl rfl)
    have n5 := hret5_14.1
    obtain ⟨M5, F5, N5, BN5, -⟩ := astep (s := top + 18446744073709551496#64) (f := top + 18446744073709551520#64)
      hpre_10 hpre_9 hlim M4 F4 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Fresh40.mono BC4 (Nat.le_refl _) n4)
      n0 (by have := F4.2.2.2; omega) hret5_14 hret5_16 rfl rfl rfl hret5_15 hret5_18
    have hP : PreT env regs m := ⟨⟨hpre_6, hpre_7⟩, hpre_8⟩
    have c1 := col1_of hpre_10 hd1 hck1
    have c2 := col1_of hpre_10 hd2 hck2
    have c3 := col1_of hpre_10 hd3 hck3
    have h172 := FlushesJumpTailF.p172F hp hL hnM fl_eq (FlushesBuildF.mc_specF hmc hmcF _ _ 10 _) c3 hk hstop
      hpre_3 hpre_10 hpre_9 hP hpre_2
    have h158 := FlushesJumpTailF.p158F hp hL hnM hnP (FlushesBuildF.mc_specF hmc hmcF _ _ 9 _) hprodT c2 hstop
      hpre_3 hpre_10 hpre_9 h172
    have h144 := FlushesJumpTailF.p144F hp hL hnM hnP (FlushesBuildF.mc_specF hmc hmcF _ _ 8 _) hprodT c1 hstop
      hpre_3 hpre_10 hpre_9 h158
    have h104 := FlushesJumpTailF.p104F hp hL hnB hnP hbc' hprodT hstop hpre_3 hpre_10 hpre_9 hP hpre_2 h144
    have h79 := FlushesJumpTailF.p79F hp hL hnK hnC hconst hcolT hstop hpre_3 hpre_10 hpre_9 hP hpre_2 h104
    have h70 := p70F hp hL hnS hnA hsd' hal' hpanic hstop hpre_3 hpre_10 hpre_9 h79
    have h41 := p41F hp hL hnC hnP hnD hcol hprod hadd hstop hpre_3 hpre_10 hpre_9 h70
    exact h41 _ _ ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, M5, F5, N5,
      Fresh40.mono BN5 n0 (Nat.le_refl _)⟩, W5.1⟩

end Rv64mc.Proof.Layout.FlushesJumpF

/-- info: 'Rv64mc.Proof.Layout.FlushesJumpF.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesJumpF.totalF
