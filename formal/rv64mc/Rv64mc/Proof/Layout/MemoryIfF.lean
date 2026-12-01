/-
  Rv64mc.Proof.Layout.MemoryIfF

  `Flushes::memory_if(&mut self, flag, address, count, values)` returns `Model.FlushesRust.memoryIf`: `MemoryIfT`'s
  total contract with `self` holding `fl` (`PairW.FlushesIn`), `flag` and `count` the numbers `flag` and `c`,
  `address` and `values` holding `addr` and `vals` (every buffer below `NEXT`) in its precondition, and `self` holding
  `memoryIf fl flag addr count vals` in its postcondition. The proof is `MemoryIfT.total`'s run with `col` and `prod`
  taken with their `self` values (`LayoutLimbF.ColAF`, `ProdAF`), both `add`s by their functional contract with ghosts
  chosen by the state (`FormAddG`) at `lo = NEXT at entry`, and `counted` by its functional contract (`CountedF`)
  with the counter `counter flag c`. Each `add`'s `self` (`col`'s `Form`, then the first sum, kept across the next
  `prod` by `selfV_thru`) has its block below the `prod` allocated after it, which is `other`'s region
  (`ex_of`, `ex1`, `ex2`); the second sum is kept through `constant` and the copy of `address` (`kc`), and `counted`'s
  prefix is `constant(SEP_MEM)` and the copy (`kpre`).

  ## Main definitions

  * `PreF`, `PostF`, `SpecF`, `specW`, `counter`

  ## Main results

  * `selfV_thru`, `ex_of`, `ex1`, `ex2`, `kc`, `kpre`, `totalF`
-/

import Rv64mc.Proof.Layout.MemoryIfT
import Rv64mc.Proof.Layout.MemoryF
import Rv64mc.Proof.Layout.FormAddG
import Rv64mc.Proof.Layout.LayoutLimbF

namespace Rv64mc.Proof.Layout.MemoryIfF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PairT (FlushesT OutT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.ConcatFormF (SliceV formIn_lo)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.MemoryIfT
open Rv64mc.Proof.Layout.MemoryF (KPreF KPostF kPostF_post kPostF_flushes gen_eq)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.AddScaledF (OthV Hide hide_iff)
open Rv64mc.Proof.Layout.FormAddG (Extra)
open Rv64mc.Proof.Layout.LayoutLimbF (ColAF ProdAF)
open Rv64mc.Gen.Verifier.Layout.Flushes.MemoryIf (Link tmpl)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-- **The functional precondition**: `MemoryIfT.PreT`, `self` holding `fl`, `flag` the number `flag`, `address`
    holding `addr`, `count` the number `c`, `values` holding `vals`, every buffer below `NEXT`. -/
def PreF (env : Env) (fl : Flushes) (flag : Nat) (addr : Form) (c : Nat) (vals : List Form) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreT env regs m ∧ FlushesIn env m (regs .x10) fl ∧ (regs .x11).toNat = flag ∧
    FormIn 0#64 (env.next m) m (regs .x12) addr ∧ (regs .x13).toNat = c ∧ SliceV env m (regs .x14) 2#64 vals

/-- **The functional postcondition**: `StateDerivedT.PostT`, `self` holding `memoryIf fl flag addr count vals`. -/
def PostF (env : Env) (fl : Flushes) (addr : Form) (vals : List Form) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  StateDerivedT.PostT env regs m r' m' ∧
    FlushesIn env m' (regs .x10) (Model.FlushesRust.memoryIf fl (regs .x11).toNat addr (regs .x13).toNat vals)

/-- **The functional total contract of `Flushes::memory_if`.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fl flag addr c vals, HoldsT env p i need (PreF env fl flag addr c vals) (PostF env fl addr vals) OutT AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fl flag addr c vals, HoldsW env p i need (PreF env fl flag addr c vals) (PostF env fl addr vals) OutT

theorem ofF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  fun fl flag addr c vals => (h fl flag addr c vals).holds_abort_code

/-- The functional precondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PreFS (env : Env) (fl : Flushes) (flag : Nat) (addr : Form) (c : Nat) (vals : List Form)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  PreF env fl flag addr c vals regs m

theorem preFS_eq {fl : Flushes} {flag : Nat} {addr : Form} {c : Nat} {vals : List Form} :
    PreFS env fl flag addr c vals = PreF env fl flag addr c vals := by unfold PreFS; rfl

/-- The counter `col(count, 0) + prod(flag, count, 1) + prod(flag, count, 0)`. -/
def counter (flag c : Nat) : Form :=
  Model.addRust (Model.addRust (Model.colRust c 0) (Model.prodRust flag c 1)) (Model.prodRust flag c 0)

/-! ## Values across the calls -/

/-- **A `self` value kept by a call** that writes neither its header (at or above the call's stack pointer) nor
    below `NEXT`, with its header's pointer and capacity. -/
theorem selfV_thru {M M' : MachineState} {t a lo : Word} {out : Word → Prop} {acc : List (List Nat × E)}
    (hF : env.Frame t out M M') (hS : SelfV env lo a M acc) (hlim : env.stackLimit.toNat ≤ t.toNat)
    (hta : t.toNat ≤ a.toNat) (ha : a.toNat + 24 < 2 ^ 64)
    (ho : ∀ x : Word, out x → (x.toNat < a.toNat ∨ a.toNat + 24 ≤ x.toNat) ∧ env.stackLimit.toNat ≤ x.toNat) :
    SelfV env lo a M' acc ∧ vecPtr M' a = vecPtr M a ∧ vecCap M' a = vecCap M a := by
  have hlay := env.layout
  have hx := hF.2.1
  have hn := hF.1
  have hh : ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + 24 → M'.getMem x = M.getMem x := fun x l1 l2 =>
    fkeep (x := x) hF (.inr (by omega)) (.inr (by omega)) (fun e => by rw [e] at l1; omega)
      fun h => by have := ho x h; omega
  refine ⟨AddScaledVals.selfV_keep hS (fun b hb => fkeep (x := b) hF (.inl (by omega)) (.inl hb)
    (fun e => by rw [e] at hb; omega) fun h => by have := ho b h; omega) (fun j hj => hh _ ?_ ?_) hn, ?_, ?_⟩
  · rw [toNat_add_ofNat (by omega)]; omega
  · rw [toNat_add_ofNat (by omega)]; omega
  · rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]
    exact hh _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  · rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq]
    exact hh _ (Nat.le_refl _) (by omega)

/-- **`add`'s values**: `self` at `a` holding `f` in `[lo, NEXT)`, its block ending by `lo2`; `other` the `Form` at
    `o` holding `g` in `[lo2, hi2)`, below `NEXT` and `a`. -/
theorem ex_of {M : MachineState} {lo a o lo2 hi2 : Word} {R : Reg → Word} {f g : Form}
    (hS : SelfV env lo a M f.terms) (hlo : lo.toNat ≤ (env.next M).toNat) (hg : FormIn lo2 hi2 M o g)
    (hidx : ∀ t ∈ g.terms, ∀ i ∈ t.1, i < 2 ^ 64) (hh : hi2.toNat ≤ (env.next M).toNat) (ha : hi2.toNat ≤ a.toNat)
    (hb : Fresh40 M a lo.toNat lo2.toNat) (r11 : R .x11 = a) (r12 : R .x12 = M.getMem (o + 8#64))
    (r13 : R .x13 = M.getMem (o + 16#64)) : Extra env f g.terms lo lo2 hi2 R M := by
  obtain ⟨q, cap, hv, -⟩ := hg
  have q12 : R .x12 = q := by rw [r12, ← Runtime.VecHdrT.vecPtr_eq]; exact hv.ptr_eq
  have q13 : R .x13 = BitVec.ofNat 64 g.terms.length := by rw [r13, ← Runtime.VecHdrT.vecLen_eq]; exact hv.len_eq
  refine ⟨by rw [r11]; exact hS, hlo, ⟨by rw [q12]; exact hv.elems, hh, hidx, by rw [r11]; exact .inl ha, ?_⟩, ?_⟩
  · rw [r11]
    unfold Fresh40 at hb
    rcases hb with h0 | ⟨-, h2⟩
    · exact .inl h0
    · exact .inr (.inr h2)
  · rw [q13]; have := hv.len_le; have := hv.cap_lt
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

/-- **The first `add`'s values**: `self` `col(count, 0)` at `top - 120`, `other` `prod(flag, count, 1)` at
    `top - 96`. -/
theorem ex1 {m S m1 m2 : MachineState} {top : Word} {R1 R2 : Reg → Word} {f1 f2 : Form}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 144 ≤ top.toNat) (hF0 : env.Frame top Tactic.F m S)
    (d1 : env.Frame (top + 18446744073709551472#64) (Term.Out R1 S) S m1) (r1 : R1 .x10 = top + 18446744073709551496#64)
    (V1 : SelfV env (env.next m) (top + 18446744073709551496#64) m1 f1.terms)
    (e1 : FormIn (env.next m) (env.next m1) m1 (top + 18446744073709551496#64) f1)
    (d2 : env.Frame (top + 18446744073709551472#64) (Term.Out R2 m1) m1 m2)
    (r2 : R2 .x10 = top + 18446744073709551520#64)
    (e2 : FormIn (env.next m1) (env.next m2) m2 (top + 18446744073709551520#64) f2)
    (V2 : SelfV env (env.next m1) (top + 18446744073709551520#64) m2 f2.terms) :
    ∀ R : Reg → Word, R .x11 = top + 18446744073709551496#64 → R .x12 = m2.getMem (top + 18446744073709551528#64) →
      R .x13 = m2.getMem (top + 18446744073709551536#64) →
      Extra env f1 f2.terms (env.next m) (env.next m1) (env.next m2) R m2 := by
  intro R s11 s12 s13
  have hlay := env.layout
  have htl := hW.top_le
  have t96 := top_sub (top := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have t120 := top_sub (top := top) (c := 18446744073709551496#64) (k := 120) rfl (by omega)
  have t144 := top_sub (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have o1 : ∀ x : Word, Term.Out R1 S x → top.toNat - 120 ≤ x.toNat ∧ x.toNat < top.toNat - 96 := fun x hx => by
    unfold Term.Out InRange at hx; rw [r1] at hx; simp only [Layouts.Form.byteSize] at hx; omega
  have o2 : ∀ x : Word, Term.Out R2 m1 x → top.toNat - 96 ≤ x.toNat ∧ x.toNat < top.toNat - 72 := fun x hx => by
    unfold Term.Out InRange at hx; rw [r2] at hx; simp only [Layouts.Form.byteSize] at hx; omega
  have F1 : env.Frame top Tactic.F m m1 := hF0.trans d1 (by omega) fun x hx => .inl (by have := o1 x hx; omega)
  have n1 := F1.1
  have n2 := d2.1
  have x2 := d2.2.1
  obtain ⟨V1', p1, c1⟩ := selfV_thru d2 V1 (by omega) (by omega) (by omega) fun x hx => by have := o2 x hx; omega
  refine ex_of V1' (by omega) e2 (FormAddG.selfV_idx V2) (Nat.le_refl _) (by omega) ?_ s11
    (by rw [s12, StateDerivedT.add_add (d := 18446744073709551528#64) rfl])
    (by rw [s13, StateDerivedT.add_add (d := 18446744073709551536#64) rfl])
  unfold Fresh40
  rw [p1, c1]
  exact MemoryIfT.blk_of e1

/-- **The second `add`'s values**: `self` the first sum at `top - 144`, `other` `prod(flag, count, 0)` at
    `top - 96`. -/
theorem ex2 {m m2 m3 m4 : MachineState} {top : Word} {R3 r3 R4 : Reg → Word} {A f4 : Form}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 144 ≤ top.toNat) (hF2 : env.Frame top Tactic.F m m2)
    (hb2 : Fresh40 m2 (top + 18446744073709551496#64) (env.next m).toNat (env.next m2).toNat)
    (d3 : env.Frame (top + 18446744073709551472#64) (FormAddT.OutT R3 m2) m2 m3) (p3 : APost env R3 m2 r3 m3)
    (q2 : R3 .x2 = top + 18446744073709551472#64) (q10 : R3 .x10 = top + 18446744073709551472#64)
    (q11 : R3 .x11 = top + 18446744073709551496#64)
    (V3 : SelfV env (env.next m) (top + 18446744073709551472#64) m3 A.terms)
    (d4 : env.Frame (top + 18446744073709551472#64) (Term.Out R4 m3) m3 m4)
    (r4 : R4 .x10 = top + 18446744073709551520#64)
    (e4 : FormIn (env.next m3) (env.next m4) m4 (top + 18446744073709551520#64) f4)
    (V4 : SelfV env (env.next m3) (top + 18446744073709551520#64) m4 f4.terms) :
    ∀ R : Reg → Word, R .x11 = top + 18446744073709551472#64 → R .x12 = m4.getMem (top + 18446744073709551528#64) →
      R .x13 = m4.getMem (top + 18446744073709551536#64) →
      Extra env A f4.terms (env.next m) (env.next m3) (env.next m4) R m4 := by
  intro R s11 s12 s13
  have hlay := env.layout
  have htl := hW.top_le
  have t96 := top_sub (top := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have t144 := top_sub (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have o4 : ∀ x : Word, Term.Out R4 m3 x → top.toNat - 96 ≤ x.toNat ∧ x.toNat < top.toNat - 72 := fun x hx => by
    unfold Term.Out InRange at hx; rw [r4] at hx; simp only [Layouts.Form.byteSize] at hx; omega
  have n2 := hF2.1
  have n3 := d3.1
  have n4 := d4.1
  have x4 := d4.2.1
  obtain ⟨-, B3⟩ := add_res (lo := (env.next m).toNat) p3 (by rw [q2]; exact d3) (by rw [q11]; exact hb2)
    (by omega) q10
  obtain ⟨V3', p4, c4⟩ := selfV_thru d4 V3 (by omega) (by omega) (by omega) fun x hx => by have := o4 x hx; omega
  refine ex_of V3' (by omega) e4 (FormAddG.selfV_idx V4) (Nat.le_refl _) (by omega) ?_ s11
    (by rw [s12, StateDerivedT.add_add (d := 18446744073709551528#64) rfl])
    (by rw [s13, StateDerivedT.add_add (d := 18446744073709551536#64) rfl])
  unfold Fresh40 at B3 ⊢
  rw [p4, c4]
  exact B3

/-- **The counter at `counted`'s call**: the second sum at `top - 120`, kept by `constant` and the copy. -/
theorem kc {m5 m6 : MachineState} {top a : Word} {R6 : Reg → Word} {lo : Word} {K : Form}
    (htl : top.toNat ≤ 0xc0000000) (hlim : env.stackLimit.toNat + 144 ≤ top.toNat)
    (V5 : SelfV env lo (top + 18446744073709551496#64) m5 K.terms)
    (d6 : env.Frame (top + 18446744073709551472#64) (Term.Out R6 m5) m5 m6)
    (r6 : R6 .x10 = top + 18446744073709551520#64) :
    FormIn 0#64 (env.next (chain m6 top a)) (chain m6 top a) (top + 18446744073709551496#64) K := by
  have hlay := env.layout
  have t96 := top_sub (top := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have t120 := top_sub (top := top) (c := 18446744073709551496#64) (k := 120) rfl (by omega)
  have t144 := top_sub (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have o6 : ∀ x : Word, Term.Out R6 m5 x → top.toNat - 96 ≤ x.toNat ∧ x.toNat < top.toNat - 72 := fun x hx => by
    unfold Term.Out InRange at hx; rw [r6] at hx; simp only [Layouts.Form.byteSize] at hx; omega
  have x6 := d6.2.1
  obtain ⟨V6, -, -⟩ := selfV_thru d6 V5 (by omega) (by omega) (by omega) fun x hx => by have := o6 x hx; omega
  have nC : env.next (chain m6 top a) = env.next m6 := chain_get (by omega) (.inl (by omega))
  rw [nC]
  refine formIn_lo (FormInKeep.formIn_keep V6.1 (fun j hj => chain_get (by omega) (.inl ?_))
    fun x _ l2 => chain_get (by omega) (.inl (by omega))) (by simp)
  rw [toNat_add_ofNat (by omega)]; omega

/-- **`counted`'s values at its call**: `self` holding `fl`; the prefix `[constant(SEP_MEM), address]` at
    `top - 96`, the counter at `top - 120`, `values` as at the entry. -/
theorem kpre {m M5 M6 : MachineState} {top : Word} {regs R' : Reg → Word} {fl : Flushes} {addr K : Form}
    {vals : List Form} (hpre : PreT env regs m) (hFl : FlushesIn env m (regs .x10) fl)
    (hav : FormIn 0#64 (env.next m) m (regs .x12) addr) (hvv : SliceV env m (regs .x14) 2#64 vals)
    (h2 : regs .x2 = top) (hW : Windows env top m) (hstk : env.stackLimit.toNat + 144 ≤ top.toNat)
    (hF : env.Frame top Tactic.F m M6)
    (c6 : FormIn (env.next M5) (env.next M6) M6 (top + 18446744073709551520#64)
      (Model.constantRust LeanVM.Protocol.Verifier.gen))
    (hK : FormIn 0#64 (env.next (chain M6 top (regs .x12))) (chain M6 top (regs .x12))
      (top + 18446744073709551496#64) K)
    (s10 : R' .x10 = regs .x10) (s11 : R' .x11 = top + 18446744073709551520#64)
    (s12 : R' .x12 = top + 18446744073709551496#64) (s14 : R' .x14 = regs .x14) (s15 : R' .x15 = 2#64) :
    FlushesIn env (chain M6 top (regs .x12)) (R' .x10) fl ∧
      CountedF.ArgsV env [Model.constantRust LeanVM.Protocol.Verifier.gen, addr] K vals R'
        (chain M6 top (regs .x12)) := by
  obtain ⟨⟨hV1, hV2, ⟨ha1, ha2⟩, -⟩, -, -, ⟨ho1, ho2⟩, hfa, hsv⟩ := hpre
  rw [h2] at ha1 ho1 hsv
  have hlay := env.layout
  have hge := hW.next_ge
  have hE := hW.heapEnd_le
  have htl := hW.top_le
  have t96 := top_sub (top := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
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
  have k6a : ∀ k, k ≤ 16 → M6.getMem (regs .x12 + BitVec.ofNat 64 k) = m.getMem (regs .x12 + BitVec.ofNat 64 k) :=
    fun k hk => hF.2.2 _ fun hw => by
      have e : (regs .x12 + BitVec.ofNat 64 k).toNat = (regs .x12).toNat + k := toNat_add_ofNat (by omega)
      rcases hw with hw | hw | hw | hw
      · omega
      · omega
      · rw [hw] at e; omega
      · exact hw
  have hn : (env.next m).toNat ≤ (env.next (chain M6 top (regs .x12))).toNat := by rw [nC]; omega
  have G1 : FormIn 0#64 (env.next (chain M6 top (regs .x12))) (chain M6 top (regs .x12))
      (top + 18446744073709551520#64) (Model.constantRust LeanVM.Protocol.Verifier.gen) := by
    rw [nC]
    refine formIn_lo (FormInKeep.formIn_keep c6 (fun j hj => chain_get (by omega) (.inl ?_))
      fun x _ l2 => chain_get (by omega) (.inl (by omega))) (by simp)
    rw [toNat_add_ofNat (by omega)]; omega
  have G2 : FormIn 0#64 (env.next (chain M6 top (regs .x12))) (chain M6 top (regs .x12))
      (top + 18446744073709551520#64 + BitVec.ofNat 64 (24 * 1)) addr := by
    rw [show top + 18446744073709551520#64 + BitVec.ofNat 64 (24 * 1) = top + 18446744073709551544#64 by
      rw [BitVec.add_assoc]; rfl]
    refine AddScaledVals.formIn_mono (FormInKeep.formIn_move hav (fun j hj => ?_) fun x _ l2 => k0C x (.inl l2)) hn
    have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
    have t56 := top_sub (top := top) (c := 18446744073709551560#64) (k := 56) rfl (by omega)
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · show (chain M6 top (regs .x12)).getMem (top + 18446744073709551544#64 + 0#64) = m.getMem (regs .x12 + 0#64)
      rw [BitVec.add_zero, BitVec.add_zero]
      unfold chain; rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
      simpa using k6a 0 (by omega)
    · show (chain M6 top (regs .x12)).getMem (top + 18446744073709551544#64 + 8#64) = m.getMem (regs .x12 + 8#64)
      rw [StateDerivedT.add_add (d := 18446744073709551552#64) rfl]
      unfold chain; rw [get_ne (by omega), MachineState.getMem_setMem_eq]; exact k6a 8 (by omega)
    · show (chain M6 top (regs .x12)).getMem (top + 18446744073709551544#64 + 16#64) = m.getMem (regs .x12 + 16#64)
      rw [StateDerivedT.add_add (d := 18446744073709551560#64) rfl]
      unfold chain; rw [MachineState.getMem_setMem_eq]; exact k6a 16 (by omega)
  rw [s10]
  refine ⟨StateDerivedF.flushesIn_keep hV1 hV2 hFl hn (fun x hx => k0C x (.inl hx))
    (fun x l1 l2 => k0C x (.inr (by omega))), ?_, ?_, ?_⟩
  · rw [s11]
    refine ⟨rfl, by simp only [List.length_cons, List.length_nil]; omega, fun k hk => ?_⟩
    simp only [List.length_cons, List.length_nil] at hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simpa using G1
    · exact G2
  · rw [s12]; exact hK
  · rw [s14, s15]; exact CountedF.sliceV_mono hsv hvv (fun x hx => k0C x hx) hn

set_option rv_sym.heap true in
/-- **`Flushes::memory_if` returns `Model.FlushesRust.memoryIf`.** -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needP needA needK : Nat} (hnK : 144 + Constant.need ≤ need) (hnC : 144 + needC ≤ need)
    (hnP : 144 + needP ≤ need) (hnA : 144 + needA ≤ need) (hnN : 144 + needK ≤ need)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hcol : ColAF env p L.col.idx needC)
    (hprod : ProdAF env p L.prod.idx needP) (hadd : FormAddG.SpecG env p L.add.idx needA)
    (hcnt : CountedF.SpecF env p L.counted.idx needK) : SpecF env p i need := by
  intro fl flag addr c vals
  have hcnt' : HoldsT env p L.counted.idx needK
      (KPreF env fl [Model.constantRust LeanVM.Protocol.Verifier.gen, addr] (counter flag c) vals)
      (KPostF env fl [Model.constantRust LeanVM.Protocol.Verifier.gen, addr] (counter flag c) vals) OutT
      AbortStop := by
    unfold KPreF KPostF; exact hcnt _ _ _ _
  have hadd' : ∀ lo, HoldsT env p L.add.idx needA
      (fun regs m => APre env regs m ∧ Hide (∃ f os lo2 hi2, Extra env f os lo lo2 hi2 regs m))
      (fun regs m r' m' => APost env regs m r' m' ∧ Hide (∀ f os lo2 hi2, Extra env f os lo lo2 hi2 regs m →
        SelfV env lo (regs .x10) m' (Model.addRust f ⟨os⟩).terms)) FormAddT.OutT AbortStop := hadd
  suffices h : HoldsT env p i need (PreFS env fl flag addr c vals) (PostF env fl addr vals) OutT AbortStop by
    rwa [preFS_eq] at h
  rv_autoT hp with [hL, hnK, hnC, hnP, hnA, hnN]
    using [hconst (Model.ofLimbsW (2#64, 0#64)), hcol, hprod, hadd' (env.next m), hcnt']
  all_goals
    have hP0 : PreF env fl flag addr c vals regs m := by rw [← preFS_eq]; exact hpre_6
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
    obtain ⟨-, hFl, hfl, hav, hc, hvv⟩ := hP0
    subst hfl hc
    unfold KPreF CountedF.PreF
    refine ⟨(cnt_pre hP hpre_2 hpre_8 hpre_7 hlim F6 C6 G6 ?_ ?_ ?_ ?_ ?_ ?_).1,
      kpre hP hFl hav hvv hpre_2 hpre_8 hlim F6 c6 K ?_ ?_ ?_ ?_ ?_⟩
    all_goals rfl
  all_goals
    obtain ⟨k7, F7, hPost⟩ := post hP hpre_2 hpre_8 hlim (chain_frame F6 hlim) hret7_14 (kPostF_post hret7_16) rfl
    obtain ⟨s8, s16, s24, s32, s40, s48⟩ := saved_read hlim S6 k7
  · exact s8
  · refine ⟨⟨rfl, s16, s24, s32, s40, s48, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, F7, hret7_15, hPost _, ?_⟩
    have h := kPostF_flushes hret7_16 rfl hP0.2.2.2.2.1
    unfold Model.FlushesRust.memoryIf
    rw [hP0.2.2.1, hP0.2.2.2.2.1]
    exact h

end Rv64mc.Proof.Layout.MemoryIfF

/-- info: 'Rv64mc.Proof.Layout.MemoryIfF.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.MemoryIfF.totalF
