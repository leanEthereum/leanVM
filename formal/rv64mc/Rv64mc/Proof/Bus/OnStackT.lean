/-
  Rv64mc.Proof.Bus.OnStackT

  `ColumnClaim::on_stack(&self, layout) -> Option<StackClaim>` is total (`total`, of `specT`), safety only: from the
  result's slot (`80` bytes at `a0`), the claim (`48` bytes at `a1`) and the layout (`192` bytes at `a2`) owned, in
  windows and 8-byte aligned, the slot apart from the claim, the layout's placements (`24` bytes each) none or in a
  window, aligned and owned, and the claim's point `OwnSlice`, it returns with the slot `None` (its first word `-1`)
  or `Some` of an `Eq` weight (its first word `2^63`) whose point (`a0 + 8`) is a vector (`VecT`), fresh unless empty,
  writing at most the slot, or the run ends with `a0 = 2` on a column past the placements or where `stack_point`
  does. The partial contract's value (`Spec/Bus/OnStack.lean`, `Model.onStackRust`) rests on `stack_point`'s partial
  contract, which no total proof gives (its total contract `StackPointT.SpecT` is safety only): owed.

  Cut before `stack_point`'s call (instruction 25, `TInv`, `tail`) and after its return (instruction 27, `FInv`,
  `fin`), so that no executor run carries both the precondition's disjunctions and the call; the facts the executor
  does not read are hidden (`True → _`) and used by hand (`elem_ok`: a placement's words in a window).

  ## Main definitions

  * `PreT`, `PostT`, `specT`, `Mem`, `TInv`, `FInv`

  ## Main results

  * `elem_ok`, `fin`, `tail`, `total`
-/

import Rv64mc.Proof.Multilinear.StackPointT
import Rv64mc.Proof.Runtime.HaltT
import Rv64mc.Proof.Runtime.SavedT
import Rv64mc.Proof.Layout.FormReprT
import Rv64mc.Spec.Whir.Basic
import Rv64mc.Gen.Tmpl.Verifier.Bus.ColumnClaim.OnStack

namespace Rv64mc.Proof.Bus.OnStackT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Gen.Verifier.Bus.ColumnClaim.OnStack (Link tmpl)

/-- The total precondition: the slot (`a0`, `80` bytes), the claim (`a1`, `48`) and the layout (`a2`, `192`) owned, in
    windows and 8-byte aligned; the slot apart from the claim; the layout's placements none or in a window, aligned
    and owned; the claim's point `OwnSlice`. -/
def PreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  InWin env (regs .x10) 80 ∧ (regs .x10).toNat % 8 = 0 ∧ env.Owned m (regs .x2) (regs .x10) 80 ∧
    InWin env (regs .x11) 48 ∧ (regs .x11).toNat % 8 = 0 ∧ env.Owned m (regs .x2) (regs .x11) 48 ∧
    InWin env (regs .x12) 192 ∧ (regs .x12).toNat % 8 = 0 ∧ env.Owned m (regs .x2) (regs .x12) 192 ∧
    ((regs .x10).toNat + 80 ≤ (regs .x11).toNat ∨ (regs .x11).toNat + 48 ≤ (regs .x10).toNat) ∧
    ((m.getMem (regs .x12 + 112#64)).toNat = 0 ∨
      InWin env (m.getMem (regs .x12 + 104#64)) (24 * (m.getMem (regs .x12 + 112#64)).toNat) ∧
      (m.getMem (regs .x12 + 104#64)).toNat % 8 = 0 ∧
      env.Owned m (regs .x2) (m.getMem (regs .x12 + 104#64)) (24 * (m.getMem (regs .x12 + 112#64)).toNat)) ∧
    OwnSlice env m (regs .x2) (m.getMem (regs .x11 + 8#64)) (m.getMem (regs .x11 + 16#64)).toNat

/-- The total postcondition: the slot `None`, or `Some` of an `Eq` weight whose point (`a0 + 8`) is a vector of `E`s,
    fresh unless empty. -/
def PostT (env : Env) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  m'.getMem (regs .x10) = 0xffffffffffffffff#64 ∨
    (m'.getMem (regs .x10) = 0x8000000000000000#64 ∧ VecT env m' (regs .x10 + 8#64) 16 ∧
      ((vecLen m' (regs .x10 + 8#64)).toNat = 0 ∨
        env.Fresh m m' (vecPtr m' (regs .x10 + 8#64)) ((vecLen m' (regs .x10 + 8#64)).toNat * 16)))

/-- **The total contract of `on_stack`**: `PreT` to `PostT`, writing at most the slot, or `a0 = 2`. -/
def specT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) (Spec.Whir.SretOut Layouts.OptionStackClaim.byteSize)
    (Stop := AbortStop)

/-- **A placement's word** `o` (of its `24` bytes) at a column below the placements' length: in a window and aligned. -/
theorem elem_ok {env : Env} {m : MachineState} {top pl idx len : Word} (hW : Windows env top m)
    (h : len.toNat = 0 ∨ InWin env pl (24 * len.toNat) ∧ pl.toNat % 8 = 0 ∧ env.Owned m top pl (24 * len.toNat))
    (hi : idx < len) (o : Nat) (ho : o + 8 ≤ 24) (ho8 : o % 8 = 0) :
    inWindow (pl + (idx <<< 4 + idx <<< 3) + BitVec.ofNat 64 o) 8 = true ∧
      (pl + (idx <<< 4 + idx <<< 3) + BitVec.ofNat 64 o).toNat % 8 = 0 := by
  have hlay := env.layout
  have hhe := hW.heapEnd_le
  have hna := hW.nextAddr_ge
  have hi' := BitVec.lt_def.1 hi
  rcases h with h0 | ⟨hw, ha, -⟩
  · omega
  have hl := hw.lt
  have e : (pl + (idx <<< 4 + idx <<< 3) + BitVec.ofNat 64 o).toNat = pl.toNat + 24 * idx.toNat + o := by
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  rw [inWindow_iff, e]
  unfold InWin at hw
  omega

/-- What every part keeps of memory: `SavedT.MemOk` with the three saved registers' slots (`top - 8` to `top - 24`). -/
abbrev Mem (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Rv64mc.Proof.Runtime.SavedT.MemOk env top (Spec.Whir.SretOut Layouts.OptionStackClaim.byteSize regs m)
    [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64] [ret, regs .x8, regs .x9] m M

/-- The state before `stack_point`'s call (instruction 25): the stack pointer, the slot in `s0` and its point's header
    (`a0 + 8`) in `a0`, the claim in `s1`, the claim's point in `a3`, `a4`, `s2` to `s11` as at the entry; `Mem`, the
    point `OwnSlice` at the stack pointer, `NEXT` as at the entry. -/
def TInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709551584#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x11 ∧ R .x10 = regs .x10 + 8#64 ∧
    R .x18 = regs .x18 ∧ R .x19 = regs .x19 ∧ R .x20 = regs .x20 ∧ R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧
    R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧
    Mem env ret top regs m M ∧ OwnSlice env M (top + 18446744073709551584#64) (R .x13) (R .x14).toNat ∧
    env.next M = env.next m

/-- The state after `stack_point`'s return (instruction 27): the stack pointer, the slot in `s0`, the claim in `s1`,
    `s2` to `s11` as at the entry; `Mem`. -/
def FInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709551584#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x11 ∧
    R .x18 = regs .x18 ∧ R .x19 = regs .x19 ∧ R .x20 = regs .x20 ∧ R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧
    R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧
    Mem env ret top regs m M

set_option rv_sym.heap true in
/-- **From `stack_point`'s return**: the value's two words and `Some`'s tag stored into the slot, the return; the
    point's header (`a0 + 8`) kept from `M`. -/
theorem fin (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) (Spec.Whir.SretOut Layouts.OptionStackClaim.byteSize) ret top regs m
      r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn32 : 32 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 80) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 80)
    (hwC : InWin env (regs .x11) 48) (haC : (regs .x11).toNat % 8 = 0) {R : Reg → Word} {M : MachineState}
    (hI : FInv env ret top regs m R M) (hV : VecT env M (regs .x10 + 8#64) 16)
    (hF : (vecLen M (regs .x10 + 8#64)).toNat = 0 ∨
      env.Fresh m M (vecPtr M (regs .x10 + 8#64)) ((vecLen M (regs .x10 + 8#64)).toNat * 16)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 54, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 32 ≤ top.toNat := by omega
  replace hV := fun (_ : True) => hV
  replace hF := fun (_ : True) => hF
  rv_introT hI
  rv_symT hp with [hlim]
  all_goals
    have hl := hwS.lt
    have o : ∀ k : Nat, k < 80 → Spec.Whir.SretOut Layouts.OptionStackClaim.byteSize regs m
        (regs .x10 + BitVec.ofNat 64 k) := fun k hk =>
      ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; simp; omega⟩
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hI_14 (o 64 (by omega))
      (hwS.ne_next_add (o := 64) (by omega))) (o 72 (by omega)) (hwS.ne_next_add (o := 72) (by omega)))
      (by simpa using o 0 (by omega)) (hwS.ne_next (Nat.le_refl _) (by omega))
  · have hn : ∀ v1 v2 v3 : Word, env.next (((M.setMem (regs .x10 + 64#64) v1).setMem (regs .x10 + 72#64) v2).setMem
        (regs .x10) v3) = env.next M := fun v1 v2 v3 => by
      rw [Tactic.next_setMem (hwS.ne_next (Nat.le_refl _) (by omega)),
        Tactic.next_setMem (hwS.ne_next_add (o := 72) (by omega)),
        Tactic.next_setMem (hwS.ne_next_add (o := 64) (by omega))]
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have hk : ∀ b : Word, (regs .x10 + 8#64).toNat ≤ b.toNat → b.toNat < (regs .x10 + 8#64).toNat + 24 →
        (((M.setMem (regs .x10 + 64#64) (M.getMem (regs .x11 + 32#64))).setMem (regs .x10 + 72#64)
          (M.getMem (regs .x11 + 40#64))).setMem (regs .x10) 9223372036854775808#64).getMem b = M.getMem b := by
      intro b h1 h2
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega))]
    have e16 : regs .x10 + 8#64 + 16#64 = regs .x10 + 24#64 := by rw [BitVec.add_assoc]; rfl
    have e8' : regs .x10 + 8#64 + 8#64 = regs .x10 + 16#64 := by rw [BitVec.add_assoc]; rfl
    have hF' := hF trivial
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq, e16, e8'] at hF'
    refine .inr ⟨rfl, Layout.FormReprT.vecT_keep (hV trivial) (by rw [hn]) hk, ?_⟩
    rcases hF' with h0 | ⟨f1, f2⟩
    · exact .inl h0
    · exact .inr ⟨f1, by rw [hn]; exact f2⟩

set_option rv_sym.heap true in
/-- **From `stack_point`'s call**: the call, the value's two words and `Some`'s tag stored into the slot, the
    return. -/
theorem tail (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS : Nat} (hnS : 32 + needS ≤ need) (hsp : Multilinear.StackPointT.SpecT env p L.stackPoint.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsT.post env (PostT env) (Spec.Whir.SretOut Layouts.OptionStackClaim.byteSize) ret top regs m
      r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 80) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 80)
    (hwC : InWin env (regs .x11) 48) (haC : (regs .x11).toNat % 8 = 0) {R : Reg → Word} {M : MachineState}
    (hI : TInv env ret top regs m R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 50, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 32 ≤ top.toNat := by omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hM, hO, hn⟩ := id hI
  rv_introT hI
  rv_symT hp stop [54] with [hL, hlim] using [hsp]
  have hlay := env.layout
  have hl := hwS.lt
  have e584 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hout : ∀ a, Spec.Whir.SretOut Layouts.Vec.byteSize
      (updReg (Tactic.rf (R .x0) L.s0.hi (top + 18446744073709551584#64) (R .x3) (R .x4) (R .x5) (R .x6) (R .x7)
        (regs .x10) (regs .x11) (regs .x10 + 8#64) (R .x11) (R .x12) (R .x13) (R .x14) (R .x15) (R .x16) (R .x17)
        (regs .x18) (regs .x19) (regs .x20) (regs .x21) (regs .x22) (regs .x23) (regs .x24) (regs .x25) (regs .x26)
        (regs .x27) (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 108#64)) M a →
      InRange (regs .x10) 80 a := fun a ha => by
    simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Vec.byteSize] at ha
    rw [toNat_add_ofNat (by omega)] at ha
    exact ⟨by omega, by omega⟩
  have hnx := hM.1.2.1
  rw [hn] at hnx
  have hM1 := hM.call (Runtime.SavedT.slots_le (K := 24)) (by omega) (by omega) hret1_14 hret1_24 hret1_15
    (fun a ha => Tactic.mw_out (hout a ha)) fun a h1 h2 => keep1_1 a (Tactic.le_of_toNat (by omega)) fun h => by
      have := hout a h; unfold InRange at this; rcases hoS.1 with h' | h' <;> omega
  refine fin env p i L hp hk hstk (by omega) hal hW hwS haS hoS hwC haC
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM1⟩
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩ ?_
  simpa only [Env.Fresh, hn] using hret1_23

set_option rv_sym.heap true in
/-- **`on_stack` is total.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needB : Nat} (hnS : 32 + needS ≤ need) (hnB : 32 + needB ≤ need)
    (hsp : Multilinear.StackPointT.SpecT env p L.stackPoint.idx needS)
    (hpbc : Aborts env p L.panicBoundsCheck.idx needB) :
    specT env p i need := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 32 ≤ top.toNat)]
  replace hpre_18 := fun (_ : True) => hpre_18
  replace hpre_19 := fun (_ : True) => hpre_19
  replace hpre_20 := fun (_ : True) => hpre_20
  rv_symT hp stop [50] with [hL, (by omega : env.stackLimit.toNat + 32 ≤ top.toNat)] using [hsp, hpbc]
  all_goals
    have hpl := hpre_19 trivial
    rw [hpre_2] at hpl
  -- the placement's three words
  · simpa using (elem_ok hpre_22 hpl hc 0 (by omega) rfl).1
  · simpa using (elem_ok hpre_22 hpl hc 0 (by omega) rfl).2
  -- no placement: `None`
  · exact .inl rfl
  · exact (elem_ok hpre_22 hpl hc_1 8 (by omega) rfl).1
  · exact (elem_ok hpre_22 hpl hc_1 8 (by omega) rfl).2
  · exact (elem_ok hpre_22 hpl hc_1 16 (by omega) rfl).1
  · exact (elem_ok hpre_22 hpl hc_1 16 (by omega) rfl).2
  -- `stack_point`'s call
  · have hlay := env.layout
    have hP : Mem env ret top regs m (((m.setMem (top + 18446744073709551608#64) ret).setMem
        (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT
    have hn : env.next (((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
        (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)) = env.next m := by
      have e : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 32 → c + top ≠ env.nextAddr := fun c k hc hk =>
        Tactic.next_ne_of_stack (by rw [BitVec.toNat_add]; omega)
      rw [Tactic.next_setMem (by rw [BitVec.add_comm]; exact e _ 24 rfl (by omega)),
        Tactic.next_setMem (by rw [BitVec.add_comm]; exact e _ 16 rfl (by omega)),
        Tactic.next_setMem (by rw [BitVec.add_comm]; exact e _ 8 rfl (by omega))]
    have hO := Multilinear.OwnSliceT.OwnSlice.frame (hpre_20 trivial) (top' := top + 18446744073709551584#64) hP.1
      (by rw [hpre_2, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    exact tail env p i L hp hL hnS hsp hstop hk hpre_3 hpre_21 hpre_22 hpre_6 hpre_7 ⟨hpre_2 ▸ hpre_8, hpre_9⟩
      hpre_10 hpre_11 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hP, hO, hn⟩

end Rv64mc.Proof.Bus.OnStackT

/-- info: 'Rv64mc.Proof.Bus.OnStackT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.OnStackT.total
