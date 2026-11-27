/-
  Rv64mc.Proof.Layout.LayoutLimbT

  `layout_limb` (function 209) is total: it returns a `Form` at `sret` whose whole block the call allocated
  (`SumArr3T.PostT`). Its four paths: `col` written straight into `sret` (after a dead `constant`); `constant(0)`
  copied into `sret`; or up to three products (`col` into `sp + 0xc0`, `prod`s into `sp + 0xa8` and `sp + 0x90`, each
  absent as `None`, capacity `-1`) laid out as an `Option<[Option<Form>; 3]>` at `sp` and summed into `sret`
  (`SumFlatT`). A safety-only contract (class D).

  The precondition asks only that `sret` be a caller's frame object, 8-byte aligned (so `col`'s and `sum`'s `sret`
  preconditions hold). `col`'s and `prod`'s preconditions ask nothing of their index arguments (`ColPre` is
  `SretPre`), so the path through label 35, whose second `prod` takes a register only the other path set, is covered.

  The proof is cut at the paths' heads: the entry run stops at pc 46, 78, 114 and 194 (labels 23, 39, 57, 97);
  `p23`, `p39`, `p57`, `p97` run each path, `fin` the stores and the sum (pc 132). Each part starts from
  `SumFlatT.Base` (the frame and the seven saved words of the prologue, the same as `sum`'s); `slot_step` keeps it,
  and the products' optional headers (`Opt`), across a `col` or `prod` into a frame slot; `col_ok`, `st_ok` and
  `fin_ok` give the postcondition and the frame at the three returns.

  ## Main definitions

  * `PreT`, `SpecT`, `Opt`, `ob`

  ## Main results

  * `slot_step`, `fin`, `p23`, `p39`, `p57`, `p97`, `total`
-/

import Rv64mc.Proof.Layout.SumFlatT
import Rv64mc.Proof.Layout.ColAlT
import Rv64mc.Proof.Layout.ProdAlT
import Rv64mc.Proof.Layout.ConstantAlT
import Rv64mc.Gen.Tmpl.Verifier.Layout.LayoutLimb

namespace Rv64mc.Proof.Layout.LayoutLimbT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.MemoryIfT (Fresh40)
open Rv64mc.Proof.Layout.SumArr3T (PostT OutT)
open Rv64mc.Proof.Layout.FormRegT (FormR FreshR)
open Rv64mc.Gen.Verifier.Layout.LayoutLimb (Link tmpl)

variable {env : Env}

/-- The total precondition: `sret` (`a0`) a caller's frame object, 8-byte aligned. -/
def PreT (_env : Env) (regs : Reg → Word) (_m : MachineState) : Prop :=
  StackObj (regs .x2) (regs .x10) 24 ∧ (regs .x10).toNat % 8 = 0

/-- **The total contract of `layout_limb`**, or the guest's abort. -/
def SpecT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) OutT AbortStop

/-- **An optional product's capacity `c` and its slot `s`**: `None` (`-1`), or the slot holds a `Form` of capacity
    `c`. -/
def Opt (env : Env) (M : MachineState) (c s : Word) : Prop :=
  c = 18446744073709551615#64 ∨ (M.getMem s = c ∧ FormT env M s)

/-- The option's stores (instructions 75 to 91): tag `1`, alive range `0..3`, the three headers copied from
    `top - 80`, `top - 104`, `top - 128` with capacities `c0`, `c1`, `c2`, the flatten's two inner iterators `None`. -/
def ob (M : MachineState) (top c0 c1 c2 : Word) : MachineState :=
  (((((((((((((M.setMem (top + 18446744073709551344#64) 1#64).setMem (top + 18446744073709551352#64) 0#64).setMem
    (top + 18446744073709551360#64) 3#64).setMem (top + 18446744073709551368#64) c0).setMem
    (top + 18446744073709551376#64) (M.getMem (top + 18446744073709551544#64))).setMem
    (top + 18446744073709551384#64) (M.getMem (top + 18446744073709551552#64))).setMem
    (top + 18446744073709551392#64) c1).setMem (top + 18446744073709551400#64)
    (M.getMem (top + 18446744073709551520#64))).setMem (top + 18446744073709551408#64)
    (M.getMem (top + 18446744073709551528#64))).setMem (top + 18446744073709551416#64) c2).setMem
    (top + 18446744073709551424#64) (M.getMem (top + 18446744073709551496#64))).setMem
    (top + 18446744073709551432#64) (M.getMem (top + 18446744073709551504#64))).setMem
    (top + 18446744073709551440#64) 18446744073709551614#64).setMem (top + 18446744073709551464#64)
    18446744073709551614#64

/-- `top - k` for the option's and the products' words. -/
theorem offs {top : Word} (h : 272 ≤ top.toNat) :
    (top + 18446744073709551344#64).toNat = top.toNat - 272 ∧ (top + 18446744073709551352#64).toNat = top.toNat - 264 ∧
    (top + 18446744073709551360#64).toNat = top.toNat - 256 ∧ (top + 18446744073709551368#64).toNat = top.toNat - 248 ∧
    (top + 18446744073709551376#64).toNat = top.toNat - 240 ∧ (top + 18446744073709551384#64).toNat = top.toNat - 232 ∧
    (top + 18446744073709551392#64).toNat = top.toNat - 224 ∧ (top + 18446744073709551400#64).toNat = top.toNat - 216 ∧
    (top + 18446744073709551408#64).toNat = top.toNat - 208 ∧ (top + 18446744073709551416#64).toNat = top.toNat - 200 ∧
    (top + 18446744073709551424#64).toNat = top.toNat - 192 ∧ (top + 18446744073709551432#64).toNat = top.toNat - 184 ∧
    (top + 18446744073709551440#64).toNat = top.toNat - 176 ∧ (top + 18446744073709551464#64).toNat = top.toNat - 152 ∧
    (top + 18446744073709551488#64).toNat = top.toNat - 128 ∧ (top + 18446744073709551496#64).toNat = top.toNat - 120 ∧
    (top + 18446744073709551504#64).toNat = top.toNat - 112 ∧ (top + 18446744073709551512#64).toNat = top.toNat - 104 ∧
    (top + 18446744073709551520#64).toNat = top.toNat - 96 ∧ (top + 18446744073709551528#64).toNat = top.toNat - 88 ∧
    (top + 18446744073709551536#64).toNat = top.toNat - 80 ∧ (top + 18446744073709551544#64).toNat = top.toNat - 72 ∧
    (top + 18446744073709551552#64).toNat = top.toNat - 64 :=
  ⟨top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega)⟩

/-- **A copied optional header**: `None` stays `None`; a `Form`'s header copied to `d` is a `Form` there. -/
theorem opt_move {M M' : MachineState} {c s d : Word} (h : Opt env M c s)
    (hn : (env.next M).toNat ≤ (env.next M').toNat) (hw : InWin env d 24) (hal : d.toNat % 8 = 0)
    (h0 : M'.getMem d = c) (h8 : M'.getMem (d + 8#64) = M.getMem (s + 8#64))
    (h16 : M'.getMem (d + 16#64) = M.getMem (s + 16#64))
    (hk : ∀ x : Word, x.toNat < (env.next M).toNat → M'.getMem x = M.getMem x) : SumFlatT.OptF env M' d := by
  rcases h with h | ⟨e, hF⟩
  · exact .inl (by rw [h0, h])
  · have hfoot := hF.foot
    exact .inr (StateDerivedT.FormT.move hF hn hw hal (by rw [h0, e]) h8 h16
      fun x l1 l2 => hk x (by rcases hfoot with h | ⟨-, h, -⟩ <;> omega)).1

/-- Two words of the frame at distinct offsets are distinct. -/
theorem gne {s : MachineState} {t c1 c2 v : Word} (h : c2 ≠ c1) :
    (s.setMem (t + c1) v).getMem (t + c2) = s.getMem (t + c2) :=
  get_ne fun e => h (by have e' := BitVec.eq_of_toNat_eq e; simpa using e')

/-- The option's stores keep every word outside `[top - 272, top - 144)`. -/
theorem ob_keep {M : MachineState} {top c0 c1 c2 x : Word} (h : 272 ≤ top.toNat)
    (hx : x.toNat < top.toNat - 272 ∨ top.toNat - 144 ≤ x.toNat) : (ob M top c0 c1 c2).getMem x = M.getMem x := by
  obtain ⟨q272, q264, q256, q248, q240, q232, q224, q216, q208, q200, q192, q184, q176, q152, -⟩ :=
    offs (top := top) h
  unfold ob; repeat rw [get_ne (by omega)]

macro "ob_rd" : tactic =>
  `(tactic| (unfold ob; repeat (first | rw [MachineState.getMem_setMem_eq] | rw [gne (by decide)])))

/-- The option's elements' words. -/
theorem ob_rd {M : MachineState} {top c0 c1 c2 : Word} :
    (ob M top c0 c1 c2).getMem (top + 18446744073709551368#64) = c0 ∧
    (ob M top c0 c1 c2).getMem (top + 18446744073709551376#64) = M.getMem (top + 18446744073709551544#64) ∧
    (ob M top c0 c1 c2).getMem (top + 18446744073709551384#64) = M.getMem (top + 18446744073709551552#64) ∧
    (ob M top c0 c1 c2).getMem (top + 18446744073709551392#64) = c1 ∧
    (ob M top c0 c1 c2).getMem (top + 18446744073709551400#64) = M.getMem (top + 18446744073709551520#64) ∧
    (ob M top c0 c1 c2).getMem (top + 18446744073709551408#64) = M.getMem (top + 18446744073709551528#64) ∧
    (ob M top c0 c1 c2).getMem (top + 18446744073709551416#64) = c2 ∧
    (ob M top c0 c1 c2).getMem (top + 18446744073709551424#64) = M.getMem (top + 18446744073709551496#64) ∧
    (ob M top c0 c1 c2).getMem (top + 18446744073709551432#64) = M.getMem (top + 18446744073709551504#64) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ob_rd

/-- The option's stores keep the static data. -/
theorem ob_static {M : MachineState} {top c0 c1 c2 : Word} (htl : top.toNat ≤ 0xc0000000)
    (hlim : env.stackLimit.toNat + 272 ≤ top.toNat) (hS : env.Static M) : env.Static (ob M top c0 c1 c2) := by
  obtain ⟨q272, q264, q256, q248, q240, q232, q224, q216, q208, q200, q192, q184, q176, q152, -⟩ :=
    offs (top := top) (by omega)
  unfold ob
  repeat (first | exact hS | refine Env.static_setMem_stack ?_ (by omega))

/-- **The option's elements**: each `None` or a `Form`, from the three products' slots. -/
theorem ob_opt {m M : MachineState} {top ret c0 c1 c2 : Word} {regs : Reg → Word} (hW : Windows env top m)
    (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 272 ≤ top.toNat)
    (hB : SumFlatT.Base env m top ret regs M) (o0 : Opt env M c0 (top + 18446744073709551536#64))
    (o1 : Opt env M c1 (top + 18446744073709551512#64)) (o2 : Opt env M c2 (top + 18446744073709551488#64)) :
    ∀ j, j < 3 →
      SumFlatT.OptF env (ob M top c0 c1 c2) (top + 18446744073709551344#64 + BitVec.ofNat 64 (24 * j + 24)) := by
  have hlay := env.layout
  have htl := hW.top_le
  have hn1 := hB.1.1
  have hx1 := hB.1.2.1
  have q248 := top_sub (top := top) (c := 18446744073709551368#64) (k := 248) rfl (by omega)
  have q224 := top_sub (top := top) (c := 18446744073709551392#64) (k := 224) rfl (by omega)
  have q200 := top_sub (top := top) (c := 18446744073709551416#64) (k := 200) rfl (by omega)
  have hk : ∀ x : Word, x.toNat < (env.next M).toNat → (ob M top c0 c1 c2).getMem x = M.getMem x :=
    fun x hx => ob_keep (by omega) (.inl (by omega))
  have nO : (env.next (ob M top c0 c1 c2)).toNat = (env.next M).toNat := by
    rw [show env.next (ob M top c0 c1 c2) = env.next M from ob_keep (by omega)
      (.inl (by have := hW.nextAddr_ge; omega))]
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8⟩ := ob_rd (M := M) (top := top) (c0 := c0) (c1 := c1) (c2 := c2)
  have a8 : ∀ a b : Word, a + b + 8#64 = a + (b + 8#64) := fun a b => BitVec.add_assoc a b 8#64
  have a16 : ∀ a b : Word, a + b + 16#64 = a + (b + 16#64) := fun a b => BitVec.add_assoc a b 16#64
  intro j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · rw [show top + 18446744073709551344#64 + BitVec.ofNat 64 (24 * 0 + 24) = top + 18446744073709551368#64 by
      rw [BitVec.add_assoc]; rfl]
    refine opt_move o0 (by omega) (.inr ⟨by omega, by omega⟩) (by omega) r0 ?_ ?_ hk
    · rw [a8, a8]; exact r1
    · rw [a16, a16]; exact r2
  · rw [show top + 18446744073709551344#64 + BitVec.ofNat 64 (24 * 1 + 24) = top + 18446744073709551392#64 by
      rw [BitVec.add_assoc]; rfl]
    refine opt_move o1 (by omega) (.inr ⟨by omega, by omega⟩) (by omega) r3 ?_ ?_ hk
    · rw [a8, a8]; exact r4
    · rw [a16, a16]; exact r5
  · rw [show top + 18446744073709551344#64 + BitVec.ofNat 64 (24 * 2 + 24) = top + 18446744073709551416#64 by
      rw [BitVec.add_assoc]; rfl]
    refine opt_move o2 (by omega) (.inr ⟨by omega, by omega⟩) (by omega) r6 ?_ ?_ hk
    · rw [a8, a8]; exact r7
    · rw [a16, a16]; exact r8

/-- **An optional header kept**: its 24 bytes and everything below `NEXT` unchanged. -/
theorem opt_keep {M M' : MachineState} {c s : Word} (h : Opt env M c s)
    (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hh : ∀ x : Word, s.toNat ≤ x.toNat → x.toNat < s.toNat + 24 → M'.getMem x = M.getMem x)
    (hk : ∀ x : Word, x.toNat < (env.next M).toNat → M'.getMem x = M.getMem x) : Opt env M' c s := by
  rcases h with h | ⟨e, hF⟩
  · exact .inl h
  · have hfoot := hF.foot
    refine .inr ⟨by rw [hh s (Nat.le_refl _) (by omega)]; exact e, FormReprT.FormT.keep hF hn hh
      fun x l1 l2 => hk x (by rcases hfoot with h | ⟨-, h, -⟩ <;> omega)⟩

/-- **A `col` or `prod` into the frame slot `d`**: the frame and the saved words kept, the slot a `Form`, every other
    slot's optional header kept. -/
theorem slot_step {m M M2 : MachineState} {top ret d : Word} {regs R' : Reg → Word}
    {f : LeanVM.Protocol.Verifier.Form} (hW : Windows env top m) (hlim : env.stackLimit.toNat + 272 ≤ top.toNat)
    (hB : SumFlatT.Base env m top ret regs M) (hd1 : top.toNat - 272 ≤ d.toNat) (hd2 : d.toNat + 24 ≤ top.toNat - 56)
    (hal : d.toNat % 8 = 0)
    (hF : env.Frame (top + 18446744073709551344#64) (Spec.Layout.Term.Out R' M) M M2) (r10 : R' .x10 = d)
    (e : FormIn (env.next M) (env.next M2) M2 d f) (a : TermAlT.FormAl M2 d) (hS : env.Static M2)
    (hc : M2.code = M.code) :
    SumFlatT.Base env m top ret regs M2 ∧ Opt env M2 (M2.getMem d) d ∧
      ∀ c s, Opt env M c s → top.toNat - 272 ≤ s.toNat → (s.toNat + 24 ≤ d.toNat ∨ d.toNat + 24 ≤ s.toNat) →
        s.toNat + 24 ≤ top.toNat → Opt env M2 c s := by
  have hlay := env.layout
  have htl := hW.top_le
  have hE := hW.heapEnd_le
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  have hge := hWM.next_ge
  have q272 := top_sub (top := top) (c := 18446744073709551344#64) (k := 272) rfl (by omega)
  have ho : ∀ x : Word, Spec.Layout.Term.Out R' M x → d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + 24 := fun x hx => by
    unfold Spec.Layout.Term.Out InRange at hx; rw [r10] at hx; simp only [Layouts.Form.byteSize] at hx; omega
  have hM := hB.1.2.1
  have n2 := hF.1
  have hM2 := hF.2.1
  have kp : ∀ x : Word, top.toNat - 272 ≤ x.toNat → (x.toNat < d.toNat ∨ d.toNat + 24 ≤ x.toNat) →
      M2.getMem x = M.getMem x := fun x l1 l2 =>
    fkeep hF (.inr (by omega)) (.inr (by omega)) (fun h => by rw [h] at l1; omega) fun h => by
      have := ho x h; omega
  have kn : ∀ x : Word, x.toNat < (env.next M).toNat → M2.getMem x = M.getMem x := fun x l1 =>
    fkeep hF (.inl (by omega)) (.inl l1) (fun h => by rw [h] at l1; omega) fun h => by have := ho x h; omega
  obtain ⟨o8, o16, o24, o32, o40, o48, o56, -⟩ := SumFlatT.offs (top := top) (by omega)
  obtain ⟨hF0, ⟨t1, t2, t3, t4, t5, t6, t7⟩, -, hc0⟩ := hB
  refine ⟨⟨hF0.trans hF (by omega) fun x hx => .inl (by have := ho x hx; omega), ?_, hS, by rw [hc, hc0]⟩,
    .inr ⟨rfl, TermAlT.formT_of e a hge (Nat.le_refl _) hM2 hE (.inr ⟨by omega, by omega⟩) hal⟩,
    fun c s h l1 l2 l3 => opt_keep h n2 (fun x x1 x2 => kp x (by omega) (by omega)) kn⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [kp _ (by omega) (by omega)]; exact t1
  · rw [kp _ (by omega) (by omega)]; exact t2
  · rw [kp _ (by omega) (by omega)]; exact t3
  · rw [kp _ (by omega) (by omega)]; exact t4
  · rw [kp _ (by omega) (by omega)]; exact t5
  · rw [kp _ (by omega) (by omega)]; exact t6
  · rw [kp _ (by omega) (by omega)]; exact t7

/-- `sum`'s postcondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def SPost (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop := PostT env regs m r' m'

/-- The callee-saved registers `s6` to `s11` as at entry. -/
def Hi (regs R : Reg → Word) : Prop :=
  R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧
    R .x27 = regs .x27

/-- The option's stores keep the frame. -/
theorem ob_frame {m M : MachineState} {top c0 c1 c2 : Word} (htl : top.toNat ≤ 0xc0000000)
    (hlim : env.stackLimit.toNat + 272 ≤ top.toNat) (hF : env.Frame top Tactic.F m M) :
    env.Frame top Tactic.F m (ob M top c0 c1 c2) := by
  obtain ⟨q272, q264, q256, q248, q240, q232, q224, q216, q208, q200, q192, q184, q176, q152, -⟩ :=
    offs (top := top) (by omega)
  unfold ob
  repeat refine Tactic.frame_store ?_ (by omega) (by omega)
  exact hF

/-- `NEXT` is kept by the option's stores. -/
theorem ob_next {M : MachineState} {top c0 c1 c2 : Word} (hW : Windows env top M)
    (h : env.stackLimit.toNat + 272 ≤ top.toNat) : env.next (ob M top c0 c1 c2) = env.next M :=
  ob_keep (by omega) (.inl (by have := hW.nextAddr_ge; have := env.layout; have := hW.top_le; omega))

/-- **After `sum`**: the postcondition and the frame. -/
theorem fin_ok {m M m1 : MachineState} {top ret c0 c1 c2 : Word} {regs R' r1 : Reg → Word}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 272 ≤ top.toNat)
    (hB : SumFlatT.Base env m top ret regs M) (r8 : R' .x10 = regs .x10)
    (hF : env.Frame (top + 18446744073709551344#64) (OutT R' (ob M top c0 c1 c2)) (ob M top c0 c1 c2) m1)
    (hP : SPost env R' (ob M top c0 c1 c2) r1 m1) :
    (∀ r', PostT env regs m r' m1) ∧ env.Frame top (OutT regs m) m m1 := by
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  have htl := hW.top_le
  have hlay := env.layout
  have nO := ob_next (c0 := c0) (c1 := c1) (c2 := c2) hWM (by omega)
  have n1 := hB.1.1
  unfold SPost PostT at hP
  rw [r8, nO] at hP
  obtain ⟨hf, hfr⟩ := hP
  have q272 := top_sub (top := top) (c := 18446744073709551344#64) (k := 272) rfl (by omega)
  refine ⟨fun _ => ⟨hf, ?_⟩, ?_⟩
  · rcases hfr with h | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr ⟨by omega, h2⟩
  · refine Tactic.frame_trans (Tactic.frame_weaken (ob_frame htl (by omega) hB.1)) hF (by omega) fun a ha => ?_
    unfold OutT at ha
    rw [r8] at ha
    exact Tactic.mw_out ha

/-- **The return through `sret` written by a callee**: `col`'s result at `sret` gives the postcondition and the
    frame. -/
theorem col_ok {m M M2 : MachineState} {top ret : Word} {regs R' : Reg → Word} {f : LeanVM.Protocol.Verifier.Form}
    (hW : Windows env top m) (hpre : PreT env regs m) (h2 : regs .x2 = top)
    (hB : SumFlatT.Base env m top ret regs M) (hlim : env.stackLimit.toNat + 272 ≤ top.toNat)
    (hF : env.Frame (top + 18446744073709551344#64) (Spec.Layout.Term.Out R' M) M M2) (r10 : R' .x10 = regs .x10)
    (e : FormIn (env.next M) (env.next M2) M2 (regs .x10) f) (a : TermAlT.FormAl M2 (regs .x10)) :
    (∀ r', PostT env regs m r' M2) ∧ env.Frame top (OutT regs m) m M2 := by
  have hlay := env.layout
  have htl := hW.top_le
  have hE := hW.heapEnd_le
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  have hge := hWM.next_ge
  obtain ⟨⟨ha1, ha2⟩, hal⟩ := hpre
  rw [h2] at ha1
  have q272 := top_sub (top := top) (c := 18446744073709551344#64) (k := 272) rfl (by omega)
  have n1 := hB.1.1
  refine ⟨fun _ => ⟨TermAlT.formT_of e a hge (Nat.le_refl _) hF.2.1 hE (.inr ⟨by omega, by omega⟩) hal, ?_⟩, ?_⟩
  · unfold Fresh40
    rcases MemoryIfT.blk_of e with h | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr ⟨by omega, h2⟩
  · refine Tactic.frame_trans (Tactic.frame_weaken hB.1) hF (by omega) fun x hx => Tactic.mw_out ?_
    unfold Spec.Layout.Term.Out at hx
    rw [r10] at hx
    exact hx

/-- **The return through `sret` written by the function**: a `Form`'s words `(c, q, l)` stored at `sret` give the
    postcondition, the static data and the frame (`SumFlatT.fin_ok` for this contract's precondition). -/
theorem st_ok {m M : MachineState} {top ret c q l : Word} {regs : Reg → Word}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 272 ≤ top.toNat) (hpre : PreT env regs m)
    (h2 : regs .x2 = top) (hB : SumFlatT.Base env m top ret regs M) (hR : FormR env M c q l)
    (hf : FreshR c q (env.next m).toNat (env.next M).toNat) :
    (∀ r', PostT env regs m r' (SumFlatT.fst M (regs .x10) c q l)) ∧ env.Static (SumFlatT.fst M (regs .x10) c q l) ∧
    env.Frame top (OutT regs m) m (SumFlatT.fst M (regs .x10) c q l) := by
  rw [SumFlatT.fst_eq]
  obtain ⟨⟨ha1, ha2⟩, hal⟩ := hpre
  obtain ⟨hF, -, hst, -⟩ := hB
  rw [h2] at ha1
  have hlay := env.layout
  have htl := hW.top_le
  have a8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have a16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have hx := hF.2.1
  have gM : ∀ x : Word, (x.toNat < (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ x.toNat) →
      (((M.setMem (regs .x10) c).setMem (regs .x10 + 8#64) q).setMem (regs .x10 + 16#64) l).getMem x =
        M.getMem x := fun x hx' => by rw [get_ne (by omega), get_ne (by omega), get_ne (by omega)]
  have nM := gM env.nextAddr (.inl (by omega))
  have hn : env.next (((M.setMem (regs .x10) c).setMem (regs .x10 + 8#64) q).setMem (regs .x10 + 16#64) l) =
      env.next M := nM
  have hfoot := hR.foot
  have hR' := hR.keep (m' := ((M.setMem (regs .x10) c).setMem (regs .x10 + 8#64) q).setMem (regs .x10 + 16#64) l)
    (by rw [hn]) fun b l1 l2 => gM b (.inl (by rcases hfoot with h | ⟨-, h, -⟩ <;> omega))
  have G := hR'.to_formT (a := regs .x10) (.inr ⟨by omega, by omega⟩) hal
    (by rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq])
    (by rw [get_ne (by omega), MachineState.getMem_setMem_eq]) (by rw [MachineState.getMem_setMem_eq])
  have n1 := hF.1
  have hs0 : env.stackLimit.toNat ≤ (regs .x10).toNat := by omega
  refine ⟨fun _ => ⟨G, FormRegT.FreshR.to_fresh40 (by rw [hn]; exact hf)
    (by rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq])
    (by rw [get_ne (by omega), MachineState.getMem_setMem_eq])⟩,
    Env.static_setMem_stack (Env.static_setMem_stack (Env.static_setMem_stack hst hs0) (by omega)) (by omega),
    ⟨by rw [hn]; exact n1, by rw [hn]; exact hx, fun x hx' => ?_⟩⟩
  by_cases hin : (regs .x10).toNat ≤ x.toNat ∧ x.toNat < (regs .x10).toNat + 24
  · exact absurd (.inr (.inr (.inr hin))) hx'
  · rw [gM x (by omega)]
    exact hF.2.2 x fun hw => hx' (by
      rcases hw with hw | hw | hw | hw
      · exact .inl hw
      · exact .inr (.inl (by rw [hn]; exact hw))
      · exact .inr (.inr (.inl hw))
      · exact hw.elim)

set_option rv_sym.heap true in
/-- **From the option's stores** (instruction 66): the sum over it into `sret`, the return. -/
theorem fin {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS : Nat} (hnS : 272 + needS ≤ need)
    (hsum : SumFlatT.SpecT env p L.sumFlattenIntoIterOptionFormN3.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M, R .x2 = top + 18446744073709551344#64 → R .x8 = regs .x10 → Hi regs R → SumFlatT.Base env m top ret regs M →
      Opt env M (R .x19) (top + 18446744073709551536#64) → Opt env M (R .x18) (top + 18446744073709551512#64) →
      Opt env M (R .x10) (top + 18446744073709551488#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r8 hH hB o0 o1 o2
  have hsum' : HoldsT env p L.sumFlattenIntoIterOptionFormN3.idx needS (SumFlatT.PreT env) (SPost env)
      SumArr3T.OutT AbortStop := by unfold SPost; exact hsum
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  have hfin : ∀ M1 R' r1 c0 c1 c2, R' .x10 = regs .x10 →
      env.Frame (top + 18446744073709551344#64) (OutT R' (ob M top c0 c1 c2)) (ob M top c0 c1 c2) M1 →
      SPost env R' (ob M top c0 c1 c2) r1 M1 →
      (∀ r', PostT env regs m r' M1) ∧ env.Frame top (OutT regs m) m M1 :=
    fun M1 R' r1 c0 c1 c2 e hF hP => fin_ok hW (by omega) hB e hF hP
  obtain ⟨k22, k23, k24, k25, k26, k27⟩ := hH
  obtain ⟨-, ⟨t1, t2, t3, t4, t5, t6, t7⟩, -, hcode⟩ := id hB
  replace hB : True → SumFlatT.Base env m top ret regs M := fun _ => hB
  rv_introT r2
  rv_symT hp with [hL, hnS] using [hsum']
  · exact ob_static (hW.top_le) (by omega) (hB trivial).2.2.1
  · exact (hB trivial).1.2.1
  · intro _; exact ⟨by decide, by decide, ob_opt hW h16 (by omega) (hB trivial) o0 o1 o2⟩
  · have e := ob_next (c0 := R .x19) (c1 := R .x18) (c2 := R .x10) hWM (by omega)
    unfold ob at e
    rw [e]; exact (hB trivial).1.1
  · obtain ⟨hP, hF⟩ := hfin m1 _ r1 _ _ _ (by rw [← r8]; rfl) hret1_14 hret1_16
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hF, hret1_15, hP _⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]; exact t2
    · rw [Tactic.rf_get_x9]; exact t3
    · rw [Tactic.rf_get_x18]; exact t4
    · rw [Tactic.rf_get_x19]; exact t5
    · rw [Tactic.rf_get_x20]; exact t6
    · rw [Tactic.rf_get_x21]; exact t7
    · rw [Tactic.rf_get_x22]; exact k22
    · rw [Tactic.rf_get_x23]; exact k23
    · rw [Tactic.rf_get_x24]; exact k24
    · rw [Tactic.rf_get_x25]; exact k25
    · rw [Tactic.rf_get_x26]; exact k26
    · rw [Tactic.rf_get_x27]; exact k27

set_option rv_sym.heap true in
/-- **From label 57** (instruction 57, pc 114): the last `prod` into `top - 128`, then `fin`. -/
theorem p57 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needP needS : Nat} (hnP : 272 + needP ≤ need) (hnS : 272 + needS ≤ need)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hsum : SumFlatT.SpecT env p L.sumFlattenIntoIterOptionFormN3.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M, R .x2 = top + 18446744073709551344#64 → R .x8 = regs .x10 → Hi regs R → SumFlatT.Base env m top ret regs M →
      Opt env M (R .x19) (top + 18446744073709551536#64) → Opt env M (R .x18) (top + 18446744073709551512#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r8 hH hB o0 o1
  have hfin := fin hp hL hnS hsum hk hstop hneed hW h16 hpre h2
  have hlim : env.stackLimit.toNat + 272 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  have hlay := env.layout
  have htl := hW.top_le
  replace hB : True → SumFlatT.Base env m top ret regs M := fun _ => hB
  replace o0 : True → Opt env M (R .x19) (top + 18446744073709551536#64) := fun _ => o0
  replace o1 : True → Opt env M (R .x18) (top + 18446744073709551512#64) := fun _ => o1
  rv_introT r2
  rv_symT hp stop [132] with [hL, hnP] using [hprod]
  · exact (hB trivial).2.2.1
  · exact (hB trivial).1.2.1
  · have q128 := top_sub (top := top) (c := 18446744073709551488#64) (k := 128) rfl (by omega)
    have q104 := top_sub (top := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
    have q80 := top_sub (top := top) (c := 18446744073709551536#64) (k := 80) rfl (by omega)
    obtain ⟨B2, O2, K⟩ := slot_step hW hlim (hB trivial) (d := top + 18446744073709551488#64) (by omega)
      (by omega) (by omega) hret1_14 rfl hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19
    obtain ⟨k22, k23, k24, k25, k26, k27⟩ := hH
    exact hfin _ _ rfl r8 ⟨k22, k23, k24, k25, k26, k27⟩ B2 (K _ _ (o0 trivial) (by omega) (by omega) (by omega))
      (K _ _ (o1 trivial) (by omega) (by omega) (by omega)) O2

set_option rv_sym.heap true in
/-- **From label 39** (pc 78): `col` into `top - 80`, `prod` into `top - 104`, then `p57` or `fin`. -/
theorem p39 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needP needS : Nat} (hnC : 272 + needC ≤ need) (hnP : 272 + needP ≤ need) (hnS : 272 + needS ≤ need)
    (hcol : ColAlT.colSpecT env p L.col.idx needC) (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hsum : SumFlatT.SpecT env p L.sumFlattenIntoIterOptionFormN3.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M, R .x2 = top + 18446744073709551344#64 → R .x8 = regs .x10 → Hi regs R → SumFlatT.Base env m top ret regs M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r8 hH hB
  have hfin := fin hp hL hnS hsum hk hstop hneed hW h16 hpre h2
  have h57 := p57 hp hL hnP hnS hprod hsum hk hstop hneed hW h16 hpre h2
  have hlim : env.stackLimit.toNat + 272 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  have hlay := env.layout
  have htl := hW.top_le
  have q128 := top_sub (top := top) (c := 18446744073709551488#64) (k := 128) rfl (by omega)
  have q104 := top_sub (top := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
  have q80 := top_sub (top := top) (c := 18446744073709551536#64) (k := 80) rfl (by omega)
  obtain ⟨k22, k23, k24, k25, k26, k27⟩ := hH
  replace hB : True → SumFlatT.Base env m top ret regs M := fun _ => hB
  rv_introT r2
  rv_symT hp stop [114, 132] with [hL, hnC, hnP] using [hcol, hprod]
  · exact (hB trivial).2.2.1
  · exact (hB trivial).1.2.1
  all_goals
    obtain ⟨B1, O1, -⟩ := slot_step hW hlim (hB trivial) (d := top + 18446744073709551536#64) (by omega)
      (by omega) (by omega) hret1_14 rfl hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19
    obtain ⟨B2, O2, K2⟩ := slot_step hW hlim B1 (d := top + 18446744073709551512#64) (by omega)
      (by omega) (by omega) hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_19
    have O1' := K2 _ _ O1 (by omega) (by omega) (by omega)
  · exact hfin _ _ rfl r8 ⟨k22, k23, k24, k25, k26, k27⟩ B2 O1' O2 (.inl rfl)
  · exact h57 _ _ rfl r8 ⟨k22, k23, k24, k25, k26, k27⟩ B2 O1' O2

set_option rv_sym.heap true in
/-- **From label 97** (pc 194): `constant(0)` into `top - 272`, copied to `sret`, the return. -/
theorem p97 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need : Nat} (hnK : 272 + Constant.need ≤ need) (hconst : ConstantAlT.specT env p L.constant.idx)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M, R .x2 = top + 18446744073709551344#64 → R .x8 = regs .x10 → Hi regs R → SumFlatT.Base env m top ret regs M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 194, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r8 hH hB
  have hlim : env.stackLimit.toNat + 272 ≤ top.toNat := by simp only [Constant.need, Term.need] at hnK; omega
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨k22, k23, k24, k25, k26, k27⟩ := hH
  replace hB : True → SumFlatT.Base env m top ret regs M := fun _ => hB
  rv_introT r2
  rv_symT hp with [hL, hnK] using [hconst (Model.ofLimbsW (0#64, 0#64))]
  · exact (hB trivial).2.2.1
  · exact (hB trivial).1.2.1
  · exact (hB trivial).2.1.1
  all_goals
    have hE := hW.heapEnd_le
    have hge := hWM.next_ge
    have q272 := top_sub (top := top) (c := 18446744073709551344#64) (k := 272) rfl (by omega)
    obtain ⟨B1, -, -⟩ := slot_step hW hlim (hB trivial) (d := top + 18446744073709551344#64) (by omega)
      (by omega) (by omega) hret1_14 rfl hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19
    have FT := TermAlT.formT_of hret1_16 ⟨hret1_17, hret1_18⟩ hge (Nat.le_refl _) hret1_14.2.1 hE
      (.inr ⟨by omega, by omega⟩) (by omega)
    have n1 := (hB trivial).1.1
    have fr : FreshR (vecCap m1 (top + 18446744073709551344#64)) (vecPtr m1 (top + 18446744073709551344#64))
        (env.next m).toNat (env.next m1).toNat := by
      rcases MemoryIfT.blk_of hret1_16 with h | ⟨h1, h2⟩
      · exact .inl h
      · exact .inr ⟨by omega, h2⟩
    obtain ⟨P, St, Fr⟩ := st_ok hW hlim hpre h2 B1 (FormR.of_formT FT) fr
    have e8 : top + 18446744073709551344#64 + 8#64 = top + 18446744073709551352#64 := by rw [BitVec.add_assoc]; rfl
    have e16 : top + 18446744073709551344#64 + 16#64 = top + 18446744073709551360#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [SumFlatT.fst_eq, vecCap_eq, vecPtr_eq, vecLen_eq, e8, e16] at P St Fr
    obtain ⟨-, ⟨t1, t2, t3, t4, t5, t6, t7⟩, -, hc0⟩ := hB trivial
    rw [r8]
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, Fr, St, P _⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]; exact t2
    · rw [Tactic.rf_get_x9]; exact t3
    · rw [Tactic.rf_get_x18]; exact t4
    · rw [Tactic.rf_get_x19]; exact t5
    · rw [Tactic.rf_get_x20]; exact t6
    · rw [Tactic.rf_get_x21]; exact t7
    · rw [Tactic.rf_get_x22]; exact k22
    · rw [Tactic.rf_get_x23]; exact k23
    · rw [Tactic.rf_get_x24]; exact k24
    · rw [Tactic.rf_get_x25]; exact k25
    · rw [Tactic.rf_get_x26]; exact k26
    · rw [Tactic.rf_get_x27]; exact k27
  · simp only [MachineState.code_setMem]; rw [hret1_19, hc0]

set_option rv_sym.heap true in
/-- **From label 23** (pc 46): a dead `constant(0)` into `top - 272`, `col` straight into `sret`, the return. -/
theorem p23 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnK : 272 + Constant.need ≤ need) (hnC : 272 + needC ≤ need)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M, R .x2 = top + 18446744073709551344#64 → R .x8 = regs .x10 → Hi regs R → SumFlatT.Base env m top ret regs M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 46, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r8 hH hB
  have hlim : env.stackLimit.toNat + 272 ≤ top.toNat := by simp only [Constant.need, Term.need] at hnK; omega
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  have hlay := env.layout
  have htl := hW.top_le
  have hsr := hpre
  obtain ⟨⟨ha1, ha2⟩, hal⟩ := hsr
  rw [h2] at ha1
  obtain ⟨k22, k23, k24, k25, k26, k27⟩ := hH
  replace hB : True → SumFlatT.Base env m top ret regs M := fun _ => hB
  rv_introT r2
  rv_symT hp with [hL, hnK, hnC] using [hconst (Model.ofLimbsW (0#64, 0#64)), hcol]
  · exact (hB trivial).2.2.1
  · exact (hB trivial).1.2.1
  · exact (hB trivial).2.1.1
  all_goals
    have q272 := top_sub (top := top) (c := 18446744073709551344#64) (k := 272) rfl (by omega)
    obtain ⟨B1, -, -⟩ := slot_step hW hlim (hB trivial) (d := top + 18446744073709551344#64) (by omega)
      (by omega) (by omega) hret1_14 rfl hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19
    rw [r8] at hret2_16 hret2_17 hret2_18
    obtain ⟨P, Fr⟩ := col_ok hW hpre h2 B1 hlim hret2_14 (by rw [← r8]; rfl) hret2_16 ⟨hret2_17, hret2_18⟩
    obtain ⟨-, ⟨t1, t2, t3, t4, t5, t6, t7⟩, -, hc0⟩ := hB trivial
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, Fr, hret2_15, P _⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]; exact t2
    · rw [Tactic.rf_get_x9]; exact t3
    · rw [Tactic.rf_get_x18]; exact t4
    · rw [Tactic.rf_get_x19]; exact t5
    · rw [Tactic.rf_get_x20]; exact t6
    · rw [Tactic.rf_get_x21]; exact t7
    · rw [Tactic.rf_get_x22]; exact k22
    · rw [Tactic.rf_get_x23]; exact k23
    · rw [Tactic.rf_get_x24]; exact k24
    · rw [Tactic.rf_get_x25]; exact k25
    · rw [Tactic.rf_get_x26]; exact k26
    · rw [Tactic.rf_get_x27]; exact k27
  · rw [hret2_19, hret1_19, hc0]

set_option rv_sym.heap true in
/-- **`layout_limb` is total**, with 272 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needP needS : Nat} (hnK : 272 + Constant.need ≤ need) (hnC : 272 + needC ≤ need)
    (hnP : 272 + needP ≤ need) (hnS : 272 + needS ≤ need)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hsum : SumFlatT.SpecT env p L.sumFlattenIntoIterOptionFormN3.idx needS) : SpecT env p i need := by
  rv_autoT hp stop [46, 78, 114, 194] with [hL, hnK, hnC, hnP, hnS]
  all_goals
    have hP : PreT env regs m := ⟨⟨hpre_6, hpre_7⟩, hpre_8⟩
    have hB0 := SumFlatT.pro_ok (ret := ret) (regs := regs) hpre_10 hpre_9 (by omega) hpre_5 hpre_4
    first
      | refine p23 hp hL hnK hnC hconst hcol hk hstop hpre_3 hpre_10 hpre_9 hP hpre_2 _ _ ?_ ?_ ?_ hB0
      | refine p39 hp hL hnC hnP hnS hcol hprod hsum hk hstop hpre_3 hpre_10 hpre_9 hP hpre_2 _ _ ?_ ?_ ?_ hB0
      | refine p57 hp hL hnP hnS hprod hsum hk hstop hpre_3 hpre_10 hpre_9 hP hpre_2 _ _ ?_ ?_ ?_ hB0 ?_ ?_
      | refine p97 hp hL hnK hconst hk hstop hpre_3 hpre_10 hpre_9 hP hpre_2 _ _ ?_ ?_ ?_ hB0
  all_goals first
    | rw [Tactic.rf_get_x2]
    | rw [Tactic.rf_get_x8]
    | exact ⟨Tactic.rf_get_x22 .., Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 ..,
        Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
    | exact .inl (by rw [Tactic.rf_get_x19])
    | exact .inl (by rw [Tactic.rf_get_x18])

end Rv64mc.Proof.Layout.LayoutLimbT

/-- info: 'Rv64mc.Proof.Layout.LayoutLimbT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.LayoutLimbT.total
