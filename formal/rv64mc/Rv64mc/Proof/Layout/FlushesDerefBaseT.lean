/-
  Rv64mc.Proof.Layout.FlushesDerefBaseT

  The contract of `flushes_deref` (function 190) and what its parts carry. The frame is 480 bytes (`top = sp + 480`):
  the six saved words at `top - 8` to `top - 48`, the `Flushes` at `top - 432` (`sp + 0x30`), the two sums `memory`
  reads at `top - 480` and `top - 456`. After `Flushes::default()` (label 90, memory `m0`) the parts carry
  `SavedT.MemOk`, `FlushesBuildT.FInv` with lower bound `NEXT` in `m0`, and `Sums`: the two sums `Form`s whose terms
  lie below `NEXT` in `m0`. Every call after `m0` writes only frame words at or above the `Flushes`, blocks
  allocated after `m0`, or the `Flushes`' spare slots (at or above `NEXT` in `m0` by `FInv`), so `Sums` is kept.

  ## Main definitions

  * `PreT`, `PostT`, `OutT`, `SpecT`, `Hi`, `Below`, `Sums`, `cpo`

  ## Main results

  * `Sums.keep`, `fstep`, `pstep`, `alloc_step`, `fin_ok`, `mc_pre`, `mem_pre`
-/

import Rv64mc.Proof.Layout.FlushesSetT
import Rv64mc.Proof.Layout.FlushesArithPartsT

namespace Rv64mc.Proof.Layout.FlushesDerefBaseT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.SavedT (MemOk Saved)
open Rv64mc.Proof.Layout.FormReprT (FormT FormsT)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.FlushesMoveT (FFoot)
open Rv64mc.Proof.Layout.FlushesBuildT (FInv)
open Rv64mc.Proof.Layout.FlushesSetT (Above MCPre BCPre)
open Rv64mc.Proof.Layout.FlushesArithPartsT (MPre)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)

variable {env : Env}

/-- The total precondition: `sret` (`a0`) a caller's frame object of 48 bytes, 8-byte aligned. -/
def PreT (_env : Env) (regs : Reg → Word) (_m : MachineState) : Prop :=
  StackObj (regs .x2) (regs .x10) 48 ∧ (regs .x10).toNat % 8 = 0

/-- The total postcondition: a `Flushes` of `Form`s at `sret` whose whole footprint lies at or above `NEXT` at entry. -/
def PostT (env : Env) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  FlushesFormT env m' (regs .x10) ∧ ∀ x, FFoot m' (regs .x10) x → (env.next m).toNat ≤ x.toNat

/-- What it writes besides its stack and what it allocates: `sret`. -/
def OutT (regs : Reg → Word) (_m : MachineState) (b : Word) : Prop := InRange (regs .x10) 48 b

/-- **The total contract of `flushes_deref`**, or the guest's abort. -/
def SpecT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) OutT AbortStop

/-- The saved words' offsets: `ra`, `s0` to `s4` at `top - 8` to `top - 48`. -/
abbrev cs : List Word := [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64,
  18446744073709551584#64, 18446744073709551576#64, 18446744073709551568#64]

/-- The callee-saved registers `s5` to `s11` as at entry. -/
def Hi (regs R : Reg → Word) : Prop :=
  R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧
    R .x26 = regs .x26 ∧ R .x27 = regs .x27

/-- `self` (`top - 432`) and the stack pointer (`top - 480`) as numbers. -/
theorem self_nat {top : Word} (h : 480 ≤ top.toNat) :
    (top + 18446744073709551184#64).toNat = top.toNat - 432 ∧ (top + 18446744073709551136#64).toNat = top.toNat - 480 :=
  ⟨top_sub rfl (by omega), top_sub rfl (by omega)⟩

/-- A `Form`'s terms below `n`, unless it has none. -/
def Below (M : MachineState) (a : Word) (n : Nat) : Prop :=
  (vecLen M a).toNat = 0 ∨ (vecPtr M a).toNat + 40 * (vecLen M a).toNat ≤ n

/-- **The two sums** at `top - 480` and `top - 456`: `Form`s whose terms lie below `n`. -/
def Sums (env : Env) (top : Word) (n : Nat) (M : MachineState) : Prop :=
  FormT env M (top + 18446744073709551136#64) ∧ FormT env M (top + 18446744073709551160#64) ∧
    Below M (top + 18446744073709551136#64) n ∧ Below M (top + 18446744073709551160#64) n

/-- A `Form` with its terms below `n` is kept by a memory agreeing on its header and below `n`. -/
theorem below_keep {M M' : MachineState} {a : Word} {n : Nat} (hf : FormT env M a) (hb : Below M a n)
    (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hh : ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + 24 → M'.getMem x = M.getMem x)
    (hk : ∀ x : Word, 0x10000000 ≤ x.toNat → x.toNat < n → M'.getMem x = M.getMem x) :
    FormT env M' a ∧ Below M' a n := by
  have hlt := FormReprT.vecT_lt hf.1
  have ep : vecPtr M' a = vecPtr M a := by
    rw [vecPtr_eq, vecPtr_eq]; exact hh _ (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)]; omega)
  have el : vecLen M' a = vecLen M a := by
    rw [vecLen_eq, vecLen_eq]; exact hh _ (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)]; omega)
  have hfoot := hf.foot
  refine ⟨FormReprT.FormT.keep hf hn hh fun x l1 l2 => hk x ?_ ?_, by unfold Below at hb ⊢; rw [ep, el]; exact hb⟩
  · rcases hfoot with h | ⟨h, -, -⟩ <;> omega
  · unfold Below at hb; rcases hb with h | h <;> omega

/-- **`Sums` kept** by a memory agreeing on the two headers and below `n`, `NEXT` no lower. -/
theorem Sums.keep {M M' : MachineState} {top : Word} {n : Nat} (h : Sums env top n M) (ht : 480 ≤ top.toNat)
    (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hk : ∀ x : Word, (top.toNat - 480 ≤ x.toNat ∧ x.toNat < top.toNat - 432) ∨
      (0x10000000 ≤ x.toNat ∧ x.toNat < n) → M'.getMem x = M.getMem x) : Sums env top n M' := by
  obtain ⟨f0, f1, b0, b1⟩ := h
  have q0 := top_sub (top := top) (c := 18446744073709551136#64) (k := 480) rfl ht
  have q1 := top_sub (top := top) (c := 18446744073709551160#64) (k := 456) rfl (by omega)
  obtain ⟨g0, c0⟩ := below_keep f0 b0 hn (fun x l1 l2 => hk x (.inl ⟨by omega, by omega⟩))
    fun x l1 l2 => hk x (.inr ⟨l1, l2⟩)
  obtain ⟨g1, c1⟩ := below_keep f1 b1 hn (fun x l1 l2 => hk x (.inl ⟨by omega, by omega⟩))
    fun x l1 l2 => hk x (.inr ⟨l1, l2⟩)
  exact ⟨g0, g1, c0, c1⟩

/-- **A `Flushes` step on `self`** (`state_step`, `bytecode`, `memory_cols`, `memory`): the saved words, `FInv` and
    the sums carried, the bound moved up to `NEXT` after it. -/
theorem fstep {m m0 M M1 : MachineState} {top ret : Word} {regs R' : Reg → Word} {N : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 480 ≤ top.toNat)
    (hm0 : (env.next m).toNat ≤ (env.next m0).toNat)
    (hM : MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M)
    (hF : FInv env m0 (top + 18446744073709551184#64) N M) (hS : Sums env top (env.next m0).toNat M)
    (hf : env.Frame (top + 18446744073709551136#64) (PairT.OutT R' M) M M1)
    (r10 : R' .x10 = top + 18446744073709551184#64)
    (hc : M1.code = M.code) (hst : env.Static M1) (hP : FlushesFormT env M1 (top + 18446744073709551184#64))
    (hg : PairFootT.Grows env M M1 (top + 18446744073709551184#64)) :
    MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M1 ∧
      FInv env m0 (top + 18446744073709551184#64) (env.next M1).toNat M1 ∧ Sums env top (env.next m0).toNat M1 := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨q432, q480⟩ := self_nat (top := top) (by omega)
  have hN := hF.2.2.2
  have hN0 := hF.2.2.1
  have hn1 := hf.1
  have hx1 := hf.2.1
  have hx := hM.1.2.1
  have ho : ∀ a, PairT.OutT R' M a → (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 384) ∨
      ((env.next m0).toNat ≤ a.toNat ∧ a.toNat < N) := fun a ha => by
    unfold PairT.OutT at ha
    rw [r10] at ha
    rcases ha with ha | ha
    · unfold InRange at ha; omega
    · exact .inr (hF.slot ha)
  refine ⟨hM.call (K := 48) (Runtime.SavedT.slots_le) (by omega) (by omega) hf hc hst (fun a ha => ?_)
    (fun a l1 l2 => ?_), hF.step hP hg hn1, hS.keep (by omega) hn1 fun x hx' => ?_⟩
  · rcases ho a ha with h | h
    · exact Tactic.mw_stack ⟨by omega, by omega⟩
    · exact Tactic.mw_fresh ⟨by omega, by omega⟩
  · exact fkeep hf (.inr (by omega)) (.inr (by omega)) (fun e => by rw [e] at l1; omega) fun h => by
      have := ho a h; omega
  · rcases hx' with h | h
    · exact fkeep hf (.inr (by omega)) (.inr (by omega)) (fun e => by rw [e] at h; omega) fun h' => by
        have := ho x h'; omega
    · exact fkeep hf (.inl (by omega)) (.inl (by omega)) (fun e => by rw [e] at h; omega) fun h' => by
        have := ho x h'; omega

/-- **A `col` or `prod` into `d`**, a frame slot at or above `top - 264` or a word of a block allocated after `N`:
    the saved words, `FInv` and the sums kept, `d` a `Form` whose terms lie at or above `NEXT` before the call, and
    every other `Form` whose header the call does not write kept, with where its terms lie. -/
theorem pstep {m m0 M M2 : MachineState} {top ret d : Word} {regs R' : Reg → Word} {N : Nat}
    {f : LeanVM.Protocol.Verifier.Form} (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hlim : env.stackLimit.toNat + 480 ≤ top.toNat) (hm0 : (env.next m).toNat ≤ (env.next m0).toNat)
    (hM : MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M)
    (hF : FInv env m0 (top + 18446744073709551184#64) N M) (hS : Sums env top (env.next m0).toNat M)
    (hd : (top.toNat - 264 ≤ d.toNat ∧ d.toNat + 24 ≤ top.toNat - 48) ∨
      (N ≤ d.toNat ∧ d.toNat + 24 ≤ (env.next M).toNat)) (hal : d.toNat % 8 = 0)
    (hf : env.Frame (top + 18446744073709551136#64) (Term.Out R' M) M M2) (r10 : R' .x10 = d)
    (e : FormIn (env.next M) (env.next M2) M2 d f) (a : TermAlT.FormAl M2 d) (hst : env.Static M2)
    (hc : M2.code = M.code) :
    MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M2 ∧
      FInv env m0 (top + 18446744073709551184#64) N M2 ∧ Sums env top (env.next m0).toNat M2 ∧
      FormT env M2 d ∧ Above M2 d (env.next M).toNat ∧
      ∀ b lo, top.toNat - 264 ≤ d.toNat → FormT env M b → Above M b lo →
        (b.toNat + 24 ≤ d.toNat ∨ d.toNat + 24 ≤ b.toNat) →
        (top.toNat - 480 ≤ b.toNat ∨ b.toNat + 24 ≤ (env.next M).toNat) → FormT env M2 b ∧ Above M2 b lo := by
  have hlay := env.layout
  have htl := hW.top_le
  have hE := hW.heapEnd_le
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hge := hWM.next_ge
  have hgm := hW.next_ge
  obtain ⟨q432, q480⟩ := self_nat (top := top) (by omega)
  have hx := hM.1.2.1
  have hFN := hF.2.2
  have n2 := hf.1
  have x2 := hf.2.1
  have ho : ∀ x : Word, Term.Out R' M x → d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + 24 := fun x hx' => by
    unfold Term.Out InRange at hx'; rw [r10] at hx'; simp only [Layouts.Form.byteSize] at hx'; omega
  have kp : ∀ x : Word, (x.toNat < d.toNat ∨ d.toNat + 24 ≤ x.toNat) →
      (top.toNat - 480 ≤ x.toNat ∨ x.toNat < (env.next M).toNat) → M2.getMem x = M.getMem x := fun x l1 l2 =>
    fkeep hf (by rcases l2 with h | h <;> omega) (by rcases l2 with h | h <;> omega)
      (fun h => by rw [h] at l2; omega) fun h => by have := ho x h; omega
  have G := TermAlT.formT_of e a hge (Nat.le_refl _) x2 hE
    (by rcases hd with h | h; exacts [.inr ⟨by omega, by omega⟩, .inl ⟨by omega, by omega⟩]) hal
  refine ⟨hM.call (K := 48) (Runtime.SavedT.slots_le) (by omega) (by omega) hf hc hst (fun x hx' => ?_)
    (fun x l1 l2 => kp x (by have := ho; rcases hd with h | h <;> omega) (.inl (by omega))),
    hF.keep (.inr ⟨by omega, by omega⟩) (by omega) n2 (fun x l1 l2 => kp x (by rcases hd with h | h <;> omega)
      (.inl (by omega))) (fun x l1 l2 => kp x (by rcases hd with h | h <;> omega) (.inr (by omega))),
    hS.keep (by omega) n2 (fun x hx' => kp x (by rcases hd with h | h <;> rcases hx' with h' | h' <;> omega)
      (by rcases hx' with h' | h' <;> omega)), G, ?_, fun b lo hds hb ha hbd hbs => ?_⟩
  · have := ho x hx'
    rcases hd with h | h
    · exact Tactic.mw_stack ⟨by omega, by omega⟩
    · exact Tactic.mw_fresh ⟨by omega, by omega⟩
  · have hle := G.1.2.2
    unfold Above
    rcases MemoryIfT.blk_of e with h | ⟨h1, -⟩
    · exact .inl (by omega)
    · exact .inr h1
  · have hlt := FormReprT.vecT_lt hb.1
    have hh : ∀ x : Word, b.toNat ≤ x.toNat → x.toNat < b.toNat + 24 → M2.getMem x = M.getMem x := fun x l1 l2 =>
      kp x (by omega) (by omega)
    have ep : vecPtr M2 b = vecPtr M b := by
      rw [vecPtr_eq, vecPtr_eq]; exact hh _ (by rw [toNat_add_ofNat (by omega)]; omega)
        (by rw [toNat_add_ofNat (by omega)]; omega)
    have el : vecLen M2 b = vecLen M b := by
      rw [vecLen_eq, vecLen_eq]; exact hh _ (by rw [toNat_add_ofNat (by omega)]; omega)
        (by rw [toNat_add_ofNat (by omega)]; omega)
    refine ⟨FlushesBuildT.form_keep hf hb hh fun x hx' => ?_, by unfold Above at ha ⊢; rw [ep, el]; exact ha⟩
    have := ho x hx'
    omega

/-- **`alloc`**: writing nothing of the caller's, it keeps the saved words, `FInv` and the sums. -/
theorem alloc_step {m m0 M M2 : MachineState} {top ret : Word} {regs : Reg → Word} {N : Nat}
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 480 ≤ top.toNat)
    (hM : MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M)
    (hF : FInv env m0 (top + 18446744073709551184#64) N M) (hS : Sums env top (env.next m0).toNat M)
    (hf : env.Frame (top + 18446744073709551136#64) (fun _ => False) M M2) (hc : M2.code = M.code)
    (hst : env.Static M2) :
    MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M2 ∧
      FInv env m0 (top + 18446744073709551184#64) N M2 ∧ Sums env top (env.next m0).toNat M2 := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨q432, q480⟩ := self_nat (top := top) (by omega)
  have hx := hM.1.2.1
  have hx2 := hf.2.1
  have hFN := hF.2.2
  have kp : ∀ x : Word, (top.toNat - 480 ≤ x.toNat ∨ x.toNat < (env.next M).toNat) → M2.getMem x = M.getMem x :=
    fun x l => fkeep hf (by rcases l with h | h <;> omega) (by rcases l with h | h <;> omega)
      (fun h => by rw [h] at l; omega) id
  exact ⟨hM.call (K := 48) (Runtime.SavedT.slots_le) (by omega) (by omega) hf hc hst (fun _ h => h.elim)
    (fun x l1 l2 => kp x (.inl (by omega))), hF.keep (.inr ⟨by omega, by omega⟩) (by omega) hf.1
    (fun x l1 l2 => kp x (.inl (by omega))) (fun x l1 l2 => kp x (.inr (by omega))),
    hS.keep (by omega) hf.1 fun x hx' => kp x (by rcases hx' with h | h <;> omega)⟩

/-- The copy of `self`'s 48 bytes to `d` (instructions 201 to 212, in their order). -/
def cpo (M : MachineState) (d top : Word) : MachineState :=
  (((((M.setMem (d + 32#64) (M.getMem (top + 18446744073709551216#64))).setMem (d + 40#64)
    (M.getMem (top + 18446744073709551224#64))).setMem d (M.getMem (top + 18446744073709551184#64))).setMem
    (d + 8#64) (M.getMem (top + 18446744073709551192#64))).setMem (d + 16#64)
    (M.getMem (top + 18446744073709551200#64))).setMem (d + 24#64) (M.getMem (top + 18446744073709551208#64))

/-- **The return**: `self` copied to `sret` gives the postcondition (its footprint at or above `NEXT` in `m0`, so at
    or above the entry's), the frame and the static data. -/
theorem fin_ok {m m0 M : MachineState} {top ret : Word} {regs : Reg → Word} {N : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 480 ≤ top.toNat) (hpre : PreT env regs m)
    (h2 : regs .x2 = top) (hm0 : (env.next m).toNat ≤ (env.next m0).toNat)
    (hM : MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M)
    (hF : FInv env m0 (top + 18446744073709551184#64) N M) :
    (∀ r', PostT env regs m r' (cpo M (regs .x10) top)) ∧ env.Frame top (OutT regs m) m (cpo M (regs .x10) top) ∧
      env.Static (cpo M (regs .x10) top) := by
  obtain ⟨⟨ha1, ha2⟩, hal⟩ := hpre
  rw [h2] at ha1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨q432, q480⟩ := self_nat (top := top) (by omega)
  set d := regs .x10 with hd
  have a8 : (d + 8#64).toNat = d.toNat + 8 := toNat_add_ofNat (by omega)
  have a16 : (d + 16#64).toNat = d.toNat + 16 := toNat_add_ofNat (by omega)
  have a24 : (d + 24#64).toNat = d.toNat + 24 := toNat_add_ofNat (by omega)
  have a32 : (d + 32#64).toNat = d.toNat + 32 := toNat_add_ofNat (by omega)
  have a40 : (d + 40#64).toNat = d.toNat + 40 := toNat_add_ofNat (by omega)
  have gM : ∀ x : Word, (x.toNat < d.toNat ∨ d.toNat + 48 ≤ x.toNat) → (cpo M d top).getMem x = M.getMem x :=
    fun x hx => by unfold cpo; repeat rw [get_ne (by omega)]
  have hn : env.next (cpo M d top) = env.next M := gM _ (.inl (by omega))
  have e : ∀ c k : Word, top + c + k = top + (c + k) := fun c k => BitVec.add_assoc ..
  have hM1 := hM.1
  obtain ⟨hP, hfoot⟩ := hF.move_out (M' := cpo M d top) (d := d) (by rw [hn]) (.inr ⟨by omega, by omega⟩) hal
    (by unfold cpo; repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)]))
    (by rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl)
    (by rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl)
    (by rw [e]; unfold cpo; rw [MachineState.getMem_setMem_eq]; rfl)
    (by rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl)
    (by rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl)
    fun x l1 l2 => gM x (.inl (by have := hF.2.2.2; have := hM1.2.1; omega))
  refine ⟨fun _ => ⟨hP, fun x hx => Nat.le_trans hm0 (hfoot x hx)⟩, ?_, ?_⟩
  · have F0 : env.Frame top (OutT regs m) m M := Tactic.frame_weaken hM1
    unfold cpo
    repeat refine Tactic.frame_out ?_ (by unfold OutT InRange; rw [← hd]; omega) (fun e => by
      have := congrArg BitVec.toNat e; omega)
    exact F0
  · unfold cpo
    repeat (first | exact hM.2.2.1 | refine Env.static_setMem_stack ?_ (by omega))

/-- **`memory_cols`' precondition** at the call: `self`, the product at `top - 192`, a static column array. -/
theorem mc_pre {m0 M : MachineState} {top : Word} {R' : Reg → Word} {N : Nat} {c w : Word}
    (hW : Windows env top M) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 480 ≤ top.toNat)
    (hF : FInv env m0 (top + 18446744073709551184#64) N M) (hD : FormT env M (top + 18446744073709551424#64))
    (hw1 : 1 ≤ w.toNat) (hcw : inWindow c (8 * w.toNat) = true) (hca : c.toNat % 8 = 0)
    (r2 : R' .x2 = top + 18446744073709551136#64) (r10 : R' .x10 = top + 18446744073709551184#64)
    (r11 : R' .x11 = top + 18446744073709551424#64) (r13 : R' .x13 = c) (r14 : R' .x14 = w) :
    MCPre env R' M := by
  have htl := hW.top_le
  obtain ⟨q432, q480⟩ := self_nat (top := top) (by omega)
  have q192 := top_sub (top := top) (c := 18446744073709551424#64) (k := 192) rfl (by omega)
  unfold MCPre MemoryColsT.PreT
  rw [r2, r10, r11, r13, r14]
  exact ⟨hF.flushesT ⟨by omega, by omega⟩, by omega, hF.1, ⟨by omega, by omega⟩, hD, hw1, hcw, hca⟩

/-- **`memory`'s precondition** at the call: `self`, the product at `top - 192`, the two sums. -/
theorem mem_pre {m0 M : MachineState} {top : Word} {R' : Reg → Word} {N : Nat}
    (hW : Windows env top M) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 480 ≤ top.toNat)
    (hF : FInv env m0 (top + 18446744073709551184#64) N M) (hS : Sums env top (env.next m0).toNat M)
    (hD : FormT env M (top + 18446744073709551424#64))
    (r2 : R' .x2 = top + 18446744073709551136#64) (r10 : R' .x10 = top + 18446744073709551184#64)
    (r11 : R' .x11 = top + 18446744073709551424#64) (r13 : R' .x13 = top + 18446744073709551136#64) :
    MPre env R' M := by
  have htl := hW.top_le
  obtain ⟨q432, q480⟩ := self_nat (top := top) (by omega)
  have q192 := top_sub (top := top) (c := 18446744073709551424#64) (k := 192) rfl (by omega)
  have two : (2#64).toNat = 2 := rfl
  unfold MPre MemoryT.PreT
  rw [r2, r10, r11, r13]
  refine ⟨hF.flushesT ⟨by omega, by omega⟩, by omega, hF.1, ⟨by omega, by omega⟩, hD,
    .inr ⟨by rw [two]; exact .inr ⟨by omega, by omega⟩, .inr (by omega), fun j hj => ?_⟩⟩
  rw [two] at hj
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · simpa using hS.1
  · rw [StateDerivedT.add_add (d := 18446744073709551160#64) rfl]; exact hS.2.1

end Rv64mc.Proof.Layout.FlushesDerefBaseT
