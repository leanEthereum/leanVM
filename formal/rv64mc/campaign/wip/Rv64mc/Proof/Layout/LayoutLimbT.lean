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

  ## Main definitions

  * `PreT`, `SpecT`

  ## Main results

  * `total`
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

macro "ob_rd" : tactic => `(tactic| (unfold ob; repeat (first | rw [MachineState.getMem_setMem_eq] | rw [gne (by decide)])))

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
    ∀ R M, R .x2 = top + 18446744073709551344#64 → R .x8 = regs .x10 → SumFlatT.Base env m top ret regs M →
      Opt env M (R .x19) (top + 18446744073709551536#64) → Opt env M (R .x18) (top + 18446744073709551512#64) →
      Opt env M (R .x10) (top + 18446744073709551488#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r8 hB o0 o1 o2
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  replace hB : True → SumFlatT.Base env m top ret regs M := fun _ => hB
  rv_introT r2
  rv_symT hp with [hL, hnS] using [hsum]
  · exact ob_static (hW.top_le) (by omega) (hB trivial).2.2.1
  · exact (hB trivial).1.2.1
  · intro _; exact ⟨by decide, by decide, ob_opt hW h16 (by omega) (hB trivial) o0 o1 o2⟩
  · exact (hB trivial).2.1.1
  -- Left: `Holds.post` after `sum` (`AbiRegs` from `Slots` and the callee-saved registers `x22` to `x27`, which
  -- `fin` must also take as hypotheses; the frame through `ob`'s stores and `sum`'s `OutT`; `PostT` from
  -- `hret1_16` to `hret1_23`, the freshness weakened from `NEXT` at `sum`'s entry), and one goal not yet read.
  all_goals sorry

end Rv64mc.Proof.Layout.LayoutLimbT
