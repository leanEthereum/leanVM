/-
  Rv64mc.Proof.Layout.FlushesSetT

  `flushes_set` (function 189) is total and its result is what `tables` needs: a `Flushes` of `Form`s at `sret` whose
  whole footprint was allocated by the call (`PostT`), writing besides its stack and fresh memory only `sret`'s 48
  bytes. Safety only (class D).

  The body: `Flushes::default()` at `sp + 8`, `state_step`, a block of five `Form`s from `alloc` (`col` into it, then
  `col`, `col`, `constant`, `constant` into the frame, copied after it), `bytecode` over that `Vec<Form>`, `prod`,
  `memory_cols`, the `Flushes` copied to `sret`. The `Flushes` in the frame is carried across the parts by
  `FlushesBuildT.FInv`, the saved words by `SavedT.MemOk`.

  The proof is cut into parts at labels 19, 44 and 84 (`p19`, `p44`, `p84`), each a lemma whose continuation is the
  next part; `fstep` carries the invariants across a `Flushes` step, `pstep` across a `Form` built into a slot,
  `cpb_ok` across the copy into the block (whose words `cpbA` to `cpbH` read), `fin_ok` gives the postcondition.

  ## Main definitions

  * `PreT`, `PostT`, `OutT`, `SpecT`, `cpb`, `cpo`, `ent`, `Above`

  ## Main results

  * `fstep`, `pstep`, `cpb_ok`, `fin_ok`, `p19`, `p44`, `p84`, `total`
-/

import Rv64mc.Proof.Layout.FlushesBuildT
import Rv64mc.Proof.Layout.StateStepFootT
import Rv64mc.Proof.Layout.BytecodeT
import Rv64mc.Proof.Layout.MemoryColsFootT
import Rv64mc.Proof.Runtime.SavedT
import Rv64mc.Proof.Layout.ProdAlT
import Rv64mc.Gen.Tmpl.Verifier.Layout.FlushesSet

namespace Rv64mc.Proof.Layout.FlushesSetT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.SavedT (MemOk Saved)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.FlushesMoveT (FFoot)
open Rv64mc.Proof.Layout.FlushesBuildT (FInv)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Gen.Verifier.Layout.FlushesSet (Link tmpl d_c16_fd223b85_words)

variable {env : Env}

/-- The total precondition: `sret` (`a0`) a caller's frame object of 48 bytes, 8-byte aligned. -/
def PreT (_env : Env) (regs : Reg → Word) (_m : MachineState) : Prop :=
  StackObj (regs .x2) (regs .x10) 48 ∧ (regs .x10).toNat % 8 = 0

/-- The total postcondition: a `Flushes` of `Form`s at `sret` whose whole footprint lies at or above `NEXT` at entry. -/
def PostT (env : Env) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  FlushesFormT env m' (regs .x10) ∧ ∀ x, FFoot m' (regs .x10) x → (env.next m).toNat ≤ x.toNat

/-- What it writes besides its stack and what it allocates: `sret`. -/
def OutT (regs : Reg → Word) (_m : MachineState) (b : Word) : Prop := InRange (regs .x10) 48 b

/-- **The total contract of `flushes_set`**, or the guest's abort. -/
def SpecT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) OutT AbortStop

/-- The saved words' offsets: `ra`, `s0`, `s1` at `top - 8`, `top - 16`, `top - 24`. -/
abbrev cs : List Word := [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64]

/-- The callee-saved registers `s2` to `s11` as at entry. -/
def Hi (regs R : Reg → Word) : Prop :=
  R .x18 = regs .x18 ∧ R .x19 = regs .x19 ∧ R .x20 = regs .x20 ∧ R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧
    R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27

/-- `memory_cols`' precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def MCPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := MemoryColsT.PreT env regs m

/-- `memory_cols`' second postcondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def MCPost (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  MemoryColsFootT.PostF env regs m r' m'

/-- `self`, `sp + 8`, and its numbers. -/
theorem self_nat {top : Word} (h : 176 ≤ top.toNat) :
    (top + 18446744073709551448#64).toNat = top.toNat - 168 ∧ (top + 18446744073709551440#64).toNat = top.toNat - 176 :=
  ⟨top_sub rfl (by omega), top_sub rfl (by omega)⟩

/-- **A `Flushes` step on `self`** (`state_step`, `bytecode`, `memory_cols`): the saved words and `FInv` carried, the
    bound moved up to `NEXT` after it. -/
theorem fstep {m M M1 : MachineState} {top ret : Word} {regs R' : Reg → Word} {N : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (hM : MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M) (hF : FInv env m (top + 18446744073709551448#64) N M)
    (hf : env.Frame (top + 18446744073709551440#64) (PairT.OutT R' M) M M1)
    (r10 : R' .x10 = top + 18446744073709551448#64)
    (hc : M1.code = M.code) (hst : env.Static M1) (hP : FlushesFormT env M1 (top + 18446744073709551448#64))
    (hg : PairFootT.Grows env M M1 (top + 18446744073709551448#64)) :
    MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M1 ∧
      FInv env m (top + 18446744073709551448#64) (env.next M1).toNat M1 := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
  have hN := hF.2.2.2
  have hn1 := hf.1
  have hx1 := hf.2.1
  have ho : ∀ a, PairT.OutT R' M a → (top.toNat - 168 ≤ a.toNat ∧ a.toNat < top.toNat - 120) ∨
      ((env.next m).toNat ≤ a.toNat ∧ a.toNat < N) := fun a ha => by
    unfold PairT.OutT at ha
    rw [r10] at ha
    rcases ha with ha | ha
    · unfold InRange at ha; omega
    · exact .inr (hF.slot ha)
  refine ⟨hM.call (K := 24) (Runtime.SavedT.slots_le) (by omega) (by omega) hf hc hst (fun a ha => ?_)
    (fun a l1 l2 => ?_), hF.step hP hg hn1⟩
  · rcases ho a ha with h | h
    · exact Tactic.mw_stack ⟨by omega, by omega⟩
    · exact Tactic.mw_fresh ⟨h.1, by omega⟩
  · exact fkeep hf (.inr (by omega)) (.inr (by omega)) (fun e => by rw [e] at l1; omega) fun h => by
      have := ho a h; omega

/-- The copy of `self`'s 48 bytes to `d` (instructions 98 to 103, in their order). -/
def cpo (M : MachineState) (d top : Word) : MachineState :=
  (((((M.setMem (d + 32#64) (M.getMem (top + 18446744073709551480#64))).setMem (d + 40#64)
    (M.getMem (top + 18446744073709551488#64))).setMem d (M.getMem (top + 18446744073709551448#64))).setMem
    (d + 8#64) (M.getMem (top + 18446744073709551456#64))).setMem (d + 16#64)
    (M.getMem (top + 18446744073709551464#64))).setMem (d + 24#64) (M.getMem (top + 18446744073709551472#64))

/-- **The return**: `self` copied to `sret` gives the postcondition, the frame and the static data. -/
theorem fin_ok {m M : MachineState} {top ret : Word} {regs : Reg → Word} {N : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) (hpre : PreT env regs m)
    (h2 : regs .x2 = top) (hM : MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M)
    (hF : FInv env m (top + 18446744073709551448#64) N M) :
    (∀ r', PostT env regs m r' (cpo M (regs .x10) top)) ∧ env.Frame top (OutT regs m) m (cpo M (regs .x10) top) ∧
      env.Static (cpo M (regs .x10) top) := by
  obtain ⟨⟨ha1, ha2⟩, hal⟩ := hpre
  rw [h2] at ha1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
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
  refine ⟨fun _ => ⟨hP, hfoot⟩, ?_, ?_⟩
  · have F0 : env.Frame top (OutT regs m) m M := Tactic.frame_weaken hM1
    unfold cpo
    repeat refine Tactic.frame_out ?_ (by unfold OutT InRange; rw [← hd]; omega) (fun e => by
      have := congrArg BitVec.toNat e; omega)
    exact F0
  · unfold cpo
    repeat (first | exact hM.2.2.1 | refine Env.static_setMem_stack ?_ (by omega))

/-- **`memory_cols`' precondition** at the call: `self`, the product at `top - 48`, the two static columns. -/
theorem mc_pre {m M : MachineState} {top : Word} {R' : Reg → Word} {N : Nat} {c : Word}
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (hF : FInv env m (top + 18446744073709551448#64) N M) (hD : FormT env M (top + 18446744073709551568#64))
    (hcw : inWindow c 16 = true) (hca : c.toNat % 8 = 0)
    (r2 : R' .x2 = top + 18446744073709551440#64) (r10 : R' .x10 = top + 18446744073709551448#64)
    (r11 : R' .x11 = top + 18446744073709551568#64) (r13 : R' .x13 = c) (r14 : R' .x14 = 2#64) :
    MCPre env R' M := by
  have htl := hW.top_le
  obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
  have q48 := top_sub (top := top) (c := 18446744073709551568#64) (k := 48) rfl (by omega)
  unfold MCPre MemoryColsT.PreT
  rw [r2, r10, r11, r13, r14]
  refine ⟨hF.flushesT ⟨by omega, by omega⟩, by omega, hF.1, ⟨by omega, by omega⟩, hD, by decide, by simpa using hcw,
    hca⟩

set_option rv_sym.heap true in
/-- **From label 84** (pc 169): `memory_cols`, the copy to `sret`, the return. -/
theorem p84 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 176 + needM ≤ need)
    (hmc : HoldsT env p L.memoryCols.idx needM (MCPre env) (MCPost env) PairT.OutT AbortStop)
    (hcw : inWindow (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo) 16 = true)
    (hca : (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo).toNat % 8 = 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M N, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      FormT env M (top + 18446744073709551568#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 169, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N r2 r8 hH hM hF hD
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) N M := fun _ => hF
  replace hD : True → FormT env M (top + 18446744073709551568#64) := fun _ => hD
  rv_introT r2
  rv_symT hp with [hL, hnM] using [hmc]
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · exact mc_pre hW h16 hlim (hF trivial) (hD trivial) hcw hca rfl rfl rfl rfl rfl
  all_goals
    have hP : FlushesFormT env m1 (top + 18446744073709551448#64) ∧
        PairFootT.Grows env M m1 (top + 18446744073709551448#64) := by
      unfold MCPost MemoryColsFootT.PostF at hret1_16; exact ⟨hret1_16.1.1, hret1_16.2⟩
    obtain ⟨M1, F1⟩ := fstep hW hlim (hM trivial) (hF trivial) hret1_14 rfl hret1_17 hret1_15 hP.1 hP.2
    obtain ⟨-, -, -, t1, t2, t3, -⟩ := id M1
  · exact t1
  · obtain ⟨hPo, hFr, hSt⟩ := fin_ok hW hlim hpre h2 M1 F1
    rw [r8]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hFr, hSt, hPo _⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]; exact t2
    · rw [Tactic.rf_get_x9]; exact t3
    · rw [Tactic.rf_get_x18]; exact k18
    · rw [Tactic.rf_get_x19]; exact k19
    · rw [Tactic.rf_get_x20]; exact k20
    · rw [Tactic.rf_get_x21]; exact k21
    · rw [Tactic.rf_get_x22]; exact k22
    · rw [Tactic.rf_get_x23]; exact k23
    · rw [Tactic.rf_get_x24]; exact k24
    · rw [Tactic.rf_get_x25]; exact k25
    · rw [Tactic.rf_get_x26]; exact k26
    · rw [Tactic.rf_get_x27]; exact k27
  · simp only [MachineState.code_setMem]; rw [hret1_17]; exact (hM trivial).2.1

/-- `bytecode`'s precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def BCPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := BytecodeT.PreT env regs m

/-- `bytecode`'s postcondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def BCPost (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  BytecodeT.PostT env regs m r' m'

/-- A `Form`'s terms at or above `lo`, unless it has none. -/
def Above (M : MachineState) (a : Word) (lo : Nat) : Prop := (vecLen M a).toNat = 0 ∨ lo ≤ (vecPtr M a).toNat

/-- The five `Form`s' words copied into the block `B` after its first (instructions 44 to 68) and its header
    `(5, B, 5)` at `top - 72` (69 to 71). -/
def cpb (M : MachineState) (B top : Word) : MachineState :=
  ((((((((((((((M.setMem (B + 24#64) (M.getMem (top + 18446744073709551496#64))).setMem
    (B + 32#64) (M.getMem (top + 18446744073709551504#64))).setMem
    (B + 40#64) (M.getMem (top + 18446744073709551512#64))).setMem
    (B + 48#64) (M.getMem (top + 18446744073709551520#64))).setMem
    (B + 56#64) (M.getMem (top + 18446744073709551528#64))).setMem
    (B + 64#64) (M.getMem (top + 18446744073709551536#64))).setMem
    (B + 72#64) (M.getMem (top + 18446744073709551544#64))).setMem
    (B + 80#64) (M.getMem (top + 18446744073709551552#64))).setMem
    (B + 88#64) (M.getMem (top + 18446744073709551560#64))).setMem
    (B + 96#64) (M.getMem (top + 18446744073709551568#64))).setMem
    (B + 104#64) (M.getMem (top + 18446744073709551576#64))).setMem
    (B + 112#64) (M.getMem (top + 18446744073709551584#64))).setMem
    (top + 18446744073709551544#64) 5#64).setMem
    (top + 18446744073709551552#64) B).setMem
    (top + 18446744073709551560#64) 5#64

/-- `B + k` as a number, for the block's words. -/
theorem bnat {B : Word} (h : B.toNat + 120 < 2 ^ 64) :
    (B + 24#64).toNat = B.toNat + 24 ∧ (B + 32#64).toNat = B.toNat + 32 ∧ (B + 40#64).toNat = B.toNat + 40 ∧
    (B + 48#64).toNat = B.toNat + 48 ∧ (B + 56#64).toNat = B.toNat + 56 ∧ (B + 64#64).toNat = B.toNat + 64 ∧
    (B + 72#64).toNat = B.toNat + 72 ∧ (B + 80#64).toNat = B.toNat + 80 ∧ (B + 88#64).toNat = B.toNat + 88 ∧
    (B + 96#64).toNat = B.toNat + 96 ∧ (B + 104#64).toNat = B.toNat + 104 ∧ (B + 112#64).toNat = B.toNat + 112 :=
  ⟨toNat_add_ofNat (by omega), toNat_add_ofNat (by omega), toNat_add_ofNat (by omega), toNat_add_ofNat (by omega),
    toNat_add_ofNat (by omega), toNat_add_ofNat (by omega), toNat_add_ofNat (by omega), toNat_add_ofNat (by omega),
    toNat_add_ofNat (by omega), toNat_add_ofNat (by omega), toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)⟩

/-- The frame's words from `top - 120` to `top - 24` as numbers. -/
theorem fnat {top : Word} (h : 176 ≤ top.toNat) :
    (top + 18446744073709551496#64).toNat = top.toNat - 120 ∧ (top + 18446744073709551504#64).toNat = top.toNat - 112 ∧
    (top + 18446744073709551512#64).toNat = top.toNat - 104 ∧ (top + 18446744073709551520#64).toNat = top.toNat - 96 ∧
    (top + 18446744073709551528#64).toNat = top.toNat - 88 ∧ (top + 18446744073709551536#64).toNat = top.toNat - 80 ∧
    (top + 18446744073709551544#64).toNat = top.toNat - 72 ∧ (top + 18446744073709551552#64).toNat = top.toNat - 64 ∧
    (top + 18446744073709551560#64).toNat = top.toNat - 56 ∧ (top + 18446744073709551568#64).toNat = top.toNat - 48 ∧
    (top + 18446744073709551576#64).toNat = top.toNat - 40 ∧ (top + 18446744073709551584#64).toNat = top.toNat - 32 :=
  ⟨top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega)⟩

/-- The copy keeps every word outside `[B + 24, B + 120)` and `[top - 72, top - 48)`. -/
theorem cpb_keep {M : MachineState} {B top x : Word} (hB : B.toNat + 120 < 2 ^ 64) (ht : 176 ≤ top.toNat)
    (hx : ¬ ((B.toNat + 24 ≤ x.toNat ∧ x.toNat < B.toNat + 120) ∨
      (top.toNat - 72 ≤ x.toNat ∧ x.toNat < top.toNat - 48))) : (cpb M B top).getMem x = M.getMem x := by
  obtain ⟨-, -, -, -, -, -, t72, t64, t56, -⟩ := fnat ht
  have nB : ∀ k : Nat, 24 ≤ k → k + 8 ≤ 120 → x.toNat ≠ (B + BitVec.ofNat 64 k).toNat := fun k h1 h2 => by
    rw [toNat_add_ofNat (by omega)]; omega
  have n0 : x.toNat ≠ (top + 18446744073709551560#64).toNat := by omega
  have n1 : x.toNat ≠ (top + 18446744073709551552#64).toNat := by omega
  have n2 : x.toNat ≠ (top + 18446744073709551544#64).toNat := by omega
  unfold cpb
  rw [get_ne n0, get_ne n1, get_ne n2, get_ne (nB 112 (by omega) (by omega)), get_ne (nB 104 (by omega) (by omega)),
    get_ne (nB 96 (by omega) (by omega)), get_ne (nB 88 (by omega) (by omega)), get_ne (nB 80 (by omega) (by omega)),
    get_ne (nB 72 (by omega) (by omega)), get_ne (nB 64 (by omega) (by omega)), get_ne (nB 56 (by omega) (by omega)),
    get_ne (nB 48 (by omega) (by omega)), get_ne (nB 40 (by omega) (by omega)), get_ne (nB 32 (by omega) (by omega)),
    get_ne (nB 24 (by omega) (by omega))]

/-- Two words of the block at distinct offsets are distinct. -/
theorem bne {B : Word} (hB : B.toNat + 120 < 2 ^ 64) {j k : Nat} (hjk : j ≠ k) (hj : j ≤ 112) (hk : k ≤ 112) :
    (B + BitVec.ofNat 64 j).toNat ≠ (B + BitVec.ofNat 64 k).toNat := by
  rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]; omega

/-- A word of the block is not a word of the frame. -/
theorem bst {B y : Word} {k : Nat} (hB : B.toNat + 120 ≤ env.heapEnd.toNat) (hk : k ≤ 112)
    (hy : env.stackLimit.toNat ≤ y.toNat) : (B + BitVec.ofNat 64 k).toNat ≠ y.toNat := by
  have := env.layout; rw [toNat_add_ofNat (by omega)]; omega

set_option hygiene false in
/-- Reads a word of `cpb` through the stores after it. -/
local macro "cpb_rd" : tactic => `(tactic| (
  unfold cpb
  repeat (first
    | rewrite [get_ne (bst hBE (by omega) (by omega))]
    | rewrite [get_ne (Ne.symm (bst hBE (by omega) (by omega)))]
    | rewrite [get_ne (bne hB120 (by omega) (by omega) (by omega))]
    | rewrite [MachineState.getMem_setMem_eq]
    | rewrite [get_ne (by omega)])
  try rfl))

/-- Three words of the copy in the block. -/
theorem cpbA {M : MachineState} {B top : Word} (hBE : B.toNat + 120 ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000) :
    (cpb M B top).getMem (B + 24#64) = M.getMem (top + 18446744073709551496#64) ∧
      (cpb M B top).getMem (B + 32#64) = M.getMem (top + 18446744073709551504#64) ∧
      (cpb M B top).getMem (B + 40#64) = M.getMem (top + 18446744073709551512#64) := by
  have hB120 : B.toNat + 120 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
  obtain ⟨-, -, -, -, -, -, t72, t64, t56, -⟩ := fnat (top := top) (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> cpb_rd

/-- Three words of the copy in the block. -/
theorem cpbB {M : MachineState} {B top : Word} (hBE : B.toNat + 120 ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000) :
    (cpb M B top).getMem (B + 48#64) = M.getMem (top + 18446744073709551520#64) ∧
      (cpb M B top).getMem (B + 56#64) = M.getMem (top + 18446744073709551528#64) ∧
      (cpb M B top).getMem (B + 64#64) = M.getMem (top + 18446744073709551536#64) := by
  have hB120 : B.toNat + 120 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
  obtain ⟨-, -, -, -, -, -, t72, t64, t56, -⟩ := fnat (top := top) (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> cpb_rd

/-- Three words of the copy in the block. -/
theorem cpbC {M : MachineState} {B top : Word} (hBE : B.toNat + 120 ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000) :
    (cpb M B top).getMem (B + 72#64) = M.getMem (top + 18446744073709551544#64) ∧
      (cpb M B top).getMem (B + 80#64) = M.getMem (top + 18446744073709551552#64) ∧
      (cpb M B top).getMem (B + 88#64) = M.getMem (top + 18446744073709551560#64) := by
  have hB120 : B.toNat + 120 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
  obtain ⟨-, -, -, -, -, -, t72, t64, t56, -⟩ := fnat (top := top) (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> cpb_rd

/-- Three words of the copy in the block. -/
theorem cpbD {M : MachineState} {B top : Word} (hBE : B.toNat + 120 ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000) :
    (cpb M B top).getMem (B + 96#64) = M.getMem (top + 18446744073709551568#64) ∧
      (cpb M B top).getMem (B + 104#64) = M.getMem (top + 18446744073709551576#64) ∧
      (cpb M B top).getMem (B + 112#64) = M.getMem (top + 18446744073709551584#64) := by
  have hB120 : B.toNat + 120 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
  obtain ⟨-, -, -, -, -, -, t72, t64, t56, -⟩ := fnat (top := top) (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> cpb_rd

/-- The header `(5, B, 5)` at `top - 72`. -/
theorem cpbH {M : MachineState} {B top : Word} (hBE : B.toNat + 120 ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000) :
    (cpb M B top).getMem (top + 18446744073709551544#64) = 5#64 ∧
      (cpb M B top).getMem (top + 18446744073709551552#64) = B ∧
      (cpb M B top).getMem (top + 18446744073709551560#64) = 5#64 := by
  have hB120 : B.toNat + 120 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
  obtain ⟨-, -, -, -, -, -, t72, t64, t56, -⟩ := fnat (top := top) (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> cpb_rd

/-- **After the copy**: the saved words, `FInv` and `NEXT` kept, and `bytecode`'s precondition: `self`, and the five
    `Form`s a `Vec<Form>` whose header is at `top - 72`. -/
theorem cpb_ok {m M : MachineState} {top ret B : Word} {regs : Reg → Word} {N : Nat}
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (hM : MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M) (hF : FInv env m (top + 18446744073709551448#64) N M)
    (b1 : N ≤ B.toNat) (b2 : B.toNat % 8 = 0) (b3 : B.toNat + 120 ≤ (env.next M).toNat)
    (f0 : FormT env M B) (f1 : FormT env M (top + 18446744073709551496#64))
    (f2 : FormT env M (top + 18446744073709551520#64)) (f3 : FormT env M (top + 18446744073709551544#64))
    (f4 : FormT env M (top + 18446744073709551568#64)) (a0 : Above M B (B.toNat + 120))
    (a1 : Above M (top + 18446744073709551496#64) (B.toNat + 120))
    (a2 : Above M (top + 18446744073709551520#64) (B.toNat + 120))
    (a3 : Above M (top + 18446744073709551544#64) (B.toNat + 120))
    (a4 : Above M (top + 18446744073709551568#64) (B.toNat + 120)) :
    MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m (cpb M B top) ∧
      FInv env m (top + 18446744073709551448#64) N (cpb M B top) ∧
      ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551440#64 → R' .x10 = top + 18446744073709551448#64 →
        R' .x13 = top + 18446744073709551544#64 → BCPre env R' (cpb M B top) := by
  have hlay := env.layout
  have htl := hW.top_le
  have hx := hM.1.2.1
  have hn0 := hM.1.1
  have hFN := hF.2.2
  have hWM : Windows env top M := hW.after hM.2.1 hn0
  have hge := hWM.next_ge
  have hgm := hW.next_ge
  have hBE : B.toNat + 120 ≤ env.heapEnd.toNat := by omega
  have hB120 : B.toNat + 120 < 2 ^ 64 := by omega
  obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
  obtain ⟨t120, t112, t104, t96, t88, t80, t72, t64, t56, t48, t40, t32⟩ := fnat (top := top) (by omega)
  have kp : ∀ x : Word, ¬ ((B.toNat + 24 ≤ x.toNat ∧ x.toNat < B.toNat + 120) ∨
      (top.toNat - 72 ≤ x.toNat ∧ x.toNat < top.toNat - 48)) → (cpb M B top).getMem x = M.getMem x :=
    fun x hx' => cpb_keep hB120 (by omega) hx'
  have hn : env.next (cpb M B top) = env.next M := kp _ (by omega)
  have hc : (cpb M B top).code = M.code := by unfold cpb; simp only [MachineState.code_setMem]
  have M' := FlushesBuildT.memOk_of_agree (F := 176) (K := 24) hM (Runtime.SavedT.slots_le) hlim (by omega) hn hc
    fun x hx' => kp x (by omega)
  have F' := hF.keep (M' := cpb M B top) (.inr ⟨by omega, by omega⟩) (by omega) (by rw [hn])
    (fun x l1 l2 => kp x (by omega)) (fun x l1 l2 => kp x (by omega))
  refine ⟨M', F', fun R' r2 r10 r13 => ?_⟩
  unfold BCPre BytecodeT.PreT
  rw [r2, r10, r13]
  refine ⟨F'.flushesT ⟨by omega, by omega⟩, by omega, F'.1, ⟨by omega, by omega⟩, ?_⟩
  obtain ⟨hca, hpa, hc5, hp5, hl5⟩ := Runtime.SavedT.hdr_at top 18446744073709551544#64 (cpb M B top)
  obtain ⟨w0, w8, w16⟩ := cpbH (M := M) hBE hlim htl
  rw [show top + 18446744073709551552#64 = top + (18446744073709551544#64 + 8#64) from rfl] at w8
  rw [show top + 18446744073709551560#64 = top + (18446744073709551544#64 + 16#64) from rfl] at w16
  rw [w0] at hc5
  rw [w8] at hp5
  rw [w16] at hl5
  rw [show top + (18446744073709551544#64 + 8#64) = top + 18446744073709551552#64 from rfl] at hpa
  have hd : ∀ (s : Word) (k : Nat), FormT env M s → Above M s (B.toNat + 120) → 24 ≤ k → k ≤ 96 → k % 8 = 0 →
      (cpb M B top).getMem (B + BitVec.ofNat 64 k) = M.getMem s →
      (cpb M B top).getMem (B + BitVec.ofNat 64 k + 8#64) = M.getMem (s + 8#64) →
      (cpb M B top).getMem (B + BitVec.ofNat 64 k + 16#64) = M.getMem (s + 16#64) →
      FormT env (cpb M B top) (B + BitVec.ofNat 64 k) := fun s k hf ha k1 k2 k8 h0 h8 h16 => by
    have hfoot := hf.foot
    refine (StateDerivedT.FormT.move hf (by rw [hn]) (.inl ⟨by rw [toNat_add_ofNat (by omega)]; omega,
      by rw [toNat_add_ofNat (by omega)]; omega⟩) (by rw [toNat_add_ofNat (by omega)]; omega) h0 h8 h16
      fun x l1 l2 => kp x ?_).1
    unfold Above at ha
    rcases ha with h | h <;> rcases hfoot with h' | ⟨-, h', -⟩ <;> omega
  refine ⟨⟨.inr ⟨by omega, by simp only [Layouts.Vec.byteSize]; omega⟩,
    ⟨.inr ⟨by omega, by simp only [Layouts.RawVecInner.byteSize]; omega⟩, by omega, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [hca, hpa, w0, show top + 18446744073709551552#64 = top + (18446744073709551544#64 + 8#64) from rfl, w8]
    exact .inr ⟨by omega, by unfold Env.Live; rw [hn]; simp only [BitVec.toNat_ofNat]; omega, b2⟩
  · rw [hca, w0]; decide
  · rw [hl5, hc5]
  rw [hp5, hl5]
  intro i hi
  simp only [BitVec.toNat_ofNat] at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · rw [show B + BitVec.ofNat 64 (24 * 0) = B from BitVec.add_zero B]
    have hfoot := f0.foot
    exact FormReprT.FormT.keep f0 (by rw [hn]) (fun x l1 l2 => kp x (by omega)) fun x l1 l2 => kp x (by
      unfold Above at a0; rcases a0 with h | h <;> rcases hfoot with h' | ⟨-, h', -⟩ <;> omega)
  · obtain ⟨u0, u8, u16⟩ := cpbA (M := M) hBE hlim htl
    refine hd _ 24 f1 a1 (by omega) (by omega) (by omega) u0 ?_ ?_
    · rw [show B + BitVec.ofNat 64 24 + 8#64 = B + 32#64 from by rw [BitVec.add_assoc]; rfl,
        show top + 18446744073709551496#64 + 8#64 = top + 18446744073709551504#64 from by rw [BitVec.add_assoc]; rfl]
      exact u8
    · rw [show B + BitVec.ofNat 64 24 + 16#64 = B + 40#64 from by rw [BitVec.add_assoc]; rfl,
        show top + 18446744073709551496#64 + 16#64 = top + 18446744073709551512#64 from by rw [BitVec.add_assoc]; rfl]
      exact u16
  · obtain ⟨u0, u8, u16⟩ := cpbB (M := M) hBE hlim htl
    refine hd _ 48 f2 a2 (by omega) (by omega) (by omega) u0 ?_ ?_
    · rw [show B + BitVec.ofNat 64 48 + 8#64 = B + 56#64 from by rw [BitVec.add_assoc]; rfl,
        show top + 18446744073709551520#64 + 8#64 = top + 18446744073709551528#64 from by rw [BitVec.add_assoc]; rfl]
      exact u8
    · rw [show B + BitVec.ofNat 64 48 + 16#64 = B + 64#64 from by rw [BitVec.add_assoc]; rfl,
        show top + 18446744073709551520#64 + 16#64 = top + 18446744073709551536#64 from by rw [BitVec.add_assoc]; rfl]
      exact u16
  · obtain ⟨u0, u8, u16⟩ := cpbC (M := M) hBE hlim htl
    refine hd _ 72 f3 a3 (by omega) (by omega) (by omega) u0 ?_ ?_
    · rw [show B + BitVec.ofNat 64 72 + 8#64 = B + 80#64 from by rw [BitVec.add_assoc]; rfl,
        show top + 18446744073709551544#64 + 8#64 = top + 18446744073709551552#64 from by rw [BitVec.add_assoc]; rfl]
      exact u8
    · rw [show B + BitVec.ofNat 64 72 + 16#64 = B + 88#64 from by rw [BitVec.add_assoc]; rfl,
        show top + 18446744073709551544#64 + 16#64 = top + 18446744073709551560#64 from by rw [BitVec.add_assoc]; rfl]
      exact u16
  · obtain ⟨u0, u8, u16⟩ := cpbD (M := M) hBE hlim htl
    refine hd _ 96 f4 a4 (by omega) (by omega) (by omega) u0 ?_ ?_
    · rw [show B + BitVec.ofNat 64 96 + 8#64 = B + 104#64 from by rw [BitVec.add_assoc]; rfl,
        show top + 18446744073709551568#64 + 8#64 = top + 18446744073709551576#64 from by rw [BitVec.add_assoc]; rfl]
      exact u8
    · rw [show B + BitVec.ofNat 64 96 + 16#64 = B + 112#64 from by rw [BitVec.add_assoc]; rfl,
        show top + 18446744073709551568#64 + 16#64 = top + 18446744073709551584#64 from by rw [BitVec.add_assoc]; rfl]
      exact u16

/-- **A `col`, `prod` or `constant` into `d`**, a frame slot or a word of a block allocated after `N`: the saved words
    and `FInv` kept, `d` a `Form` whose terms lie at or above `NEXT` before the call, and every other `Form` whose
    header the call does not write kept, with where its terms lie. -/
theorem pstep {m M M2 : MachineState} {top ret d : Word} {regs R' : Reg → Word} {N : Nat}
    {f : LeanVM.Protocol.Verifier.Form} (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (hM : MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M) (hF : FInv env m (top + 18446744073709551448#64) N M)
    (hd : (top.toNat - 120 ≤ d.toNat ∧ d.toNat + 24 ≤ top.toNat - 24) ∨
      (N ≤ d.toNat ∧ d.toNat + 24 ≤ (env.next M).toNat)) (hal : d.toNat % 8 = 0)
    (hf : env.Frame (top + 18446744073709551440#64) (Term.Out R' M) M M2) (r10 : R' .x10 = d)
    (e : FormIn (env.next M) (env.next M2) M2 d f) (a : TermAlT.FormAl M2 d) (hst : env.Static M2)
    (hc : M2.code = M.code) :
    MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M2 ∧ FInv env m (top + 18446744073709551448#64) N M2 ∧
      FormT env M2 d ∧ Above M2 d (env.next M).toNat ∧
      ∀ b lo, top.toNat - 120 ≤ d.toNat → FormT env M b → Above M b lo →
        (b.toNat + 24 ≤ d.toNat ∨ d.toNat + 24 ≤ b.toNat) →
        (top.toNat - 176 ≤ b.toNat ∨ b.toNat + 24 ≤ (env.next M).toNat) → FormT env M2 b ∧ Above M2 b lo := by
  have hlay := env.layout
  have htl := hW.top_le
  have hE := hW.heapEnd_le
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hge := hWM.next_ge
  have hgm := hW.next_ge
  obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
  have hx := hM.1.2.1
  have hFN := hF.2.2
  have n2 := hf.1
  have x2 := hf.2.1
  have ho : ∀ x : Word, Term.Out R' M x → d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + 24 := fun x hx' => by
    unfold Term.Out InRange at hx'; rw [r10] at hx'; simp only [Layouts.Form.byteSize] at hx'; omega
  have kp : ∀ x : Word, (x.toNat < d.toNat ∨ d.toNat + 24 ≤ x.toNat) →
      (top.toNat - 176 ≤ x.toNat ∨ x.toNat < (env.next M).toNat) → M2.getMem x = M.getMem x := fun x l1 l2 =>
    fkeep hf (by rcases l2 with h | h <;> omega) (by rcases l2 with h | h <;> omega)
      (fun h => by rw [h] at l2; omega) fun h => by have := ho x h; omega
  have G := TermAlT.formT_of e a hge (Nat.le_refl _) x2 hE
    (by rcases hd with h | h; exacts [.inr ⟨by omega, by omega⟩, .inl ⟨by omega, by omega⟩]) hal
  refine ⟨hM.call (K := 24) (Runtime.SavedT.slots_le) (by omega) (by omega) hf hc hst (fun x hx' => ?_)
    (fun x l1 l2 => kp x (by have := ho; rcases hd with h | h <;> omega) (.inl (by omega))),
    hF.keep (.inr ⟨by omega, by omega⟩) (by omega) n2 (fun x l1 l2 => kp x (by rcases hd with h | h <;> omega)
      (.inl (by omega))) (fun x l1 l2 => kp x (by rcases hd with h | h <;> omega) (.inr (by omega))), G, ?_,
    fun b lo hds hb ha hbd hbs => ?_⟩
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

set_option rv_sym.heap true in
/-- **From label 44** (pc 89): the five `Form`s copied into the block, `bytecode`, `prod`, then `p84`. -/
theorem p44 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needP : Nat} (hnB : 176 + needB ≤ need) (hnP : 176 + needP ≤ need)
    (hbc : HoldsT env p L.bytecode.idx needB (BCPre env) (BCPost env) PairT.OutT AbortStop)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top)
    (h84 : ∀ R M N, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      FormT env M (top + 18446744073709551568#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 169, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      N ≤ (R .x9).toNat → (R .x9).toNat % 8 = 0 → (R .x9).toNat + 120 ≤ (env.next M).toNat →
      FormT env M (R .x9) → FormT env M (top + 18446744073709551496#64) →
      FormT env M (top + 18446744073709551520#64) → FormT env M (top + 18446744073709551544#64) →
      FormT env M (top + 18446744073709551568#64) →
      Above M (R .x9) ((R .x9).toNat + 120) → Above M (top + 18446744073709551496#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551520#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551544#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551568#64) ((R .x9).toNat + 120) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 89, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N r2 r8 hH hM hF b1 b2 b3 f0 f1 f2 f3 f4 a0 a1 a2 a3 a4
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) N M := fun _ => hF
  replace f0 : True → FormT env M (R .x9) := fun _ => f0
  replace f1 : True → FormT env M (top + 18446744073709551496#64) := fun _ => f1
  replace f2 : True → FormT env M (top + 18446744073709551520#64) := fun _ => f2
  replace f3 : True → FormT env M (top + 18446744073709551544#64) := fun _ => f3
  replace f4 : True → FormT env M (top + 18446744073709551568#64) := fun _ => f4
  replace a0 : True → Above M (R .x9) ((R .x9).toNat + 120) := fun _ => a0
  replace a1 : True → Above M (top + 18446744073709551496#64) ((R .x9).toNat + 120) := fun _ => a1
  replace a2 : True → Above M (top + 18446744073709551520#64) ((R .x9).toNat + 120) := fun _ => a2
  replace a3 : True → Above M (top + 18446744073709551544#64) ((R .x9).toNat + 120) := fun _ => a3
  replace a4 : True → Above M (top + 18446744073709551568#64) ((R .x9).toNat + 120) := fun _ => a4
  have hx9 : 0x10000000 ≤ (R .x9).toNat ∧ (R .x9).toNat + 120 ≤ 0x78000000 := by
    have := hWM.next_ge; have := hWM.heapEnd_le; have := (hF trivial).2.2.1; have := (hM trivial).1.2.1
    have := hW.next_ge; omega
  obtain ⟨hx9a, hx9b⟩ := hx9
  rv_introT r2
  rv_symT hp stop [169] with [hL, hnB, hnP] using [hbc, hprod]
  all_goals
    obtain ⟨M1, F1, BC⟩ := cpb_ok hW h16 hlim (hM trivial) (hF trivial) b1 b2 b3 (f0 trivial) (f1 trivial)
      (f2 trivial) (f3 trivial) (f4 trivial) (a0 trivial) (a1 trivial) (a2 trivial) (a3 trivial) (a4 trivial)
  · exact M1.2.2.1
  · exact (hM trivial).1.2.1
  · exact BC _ rfl rfl rfl
  · have hP : FlushesFormT env m1 (top + 18446744073709551448#64) ∧
        PairFootT.Grows env (cpb M (R .x9) top) m1 (top + 18446744073709551448#64) := by
      unfold BCPost BytecodeT.PostT at hret1_16; exact ⟨hret1_16.1.1, hret1_16.2⟩
    obtain ⟨M2, F2⟩ := fstep hW hlim M1 F1 hret1_14 rfl hret1_17 hret1_15 hP.1 hP.2
    obtain ⟨M3, F3, D3, -, -⟩ := pstep (d := top + 18446744073709551568#64) hW h16 hlim M2 F2
      (.inl ⟨by rw [(fnat (top := top) (by omega)).2.2.2.2.2.2.2.2.2.1]; omega,
        by rw [(fnat (top := top) (by omega)).2.2.2.2.2.2.2.2.2.1]; omega⟩)
      (by rw [(fnat (top := top) (by omega)).2.2.2.2.2.2.2.2.2.1]; omega) hret2_14 rfl hret2_16
      ⟨hret2_17, hret2_18⟩ hret2_15 hret2_19
    obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
    exact h84 _ _ _ rfl r8 ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ M3 F3 D3

/-- `Above` for a lower bound. -/
theorem Above.mono {M : MachineState} {a : Word} {lo lo' : Nat} (h : Above M a lo) (hl : lo' ≤ lo) : Above M a lo' := by
  unfold Above at h ⊢; omega

set_option rv_sym.heap true in
/-- **From label 19** (pc 39): `col` into the block `B`, `col`, `col`, `constant`, `constant` into the frame, then
    `p44`. -/
theorem p19 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnK : 176 + Constant.need ≤ need) (hnC : 176 + needC ≤ need)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top)
    (h44 : ∀ R M N, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      N ≤ (R .x9).toNat → (R .x9).toNat % 8 = 0 → (R .x9).toNat + 120 ≤ (env.next M).toNat →
      FormT env M (R .x9) → FormT env M (top + 18446744073709551496#64) →
      FormT env M (top + 18446744073709551520#64) → FormT env M (top + 18446744073709551544#64) →
      FormT env M (top + 18446744073709551568#64) →
      Above M (R .x9) ((R .x9).toNat + 120) → Above M (top + 18446744073709551496#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551520#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551544#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551568#64) ((R .x9).toNat + 120) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 89, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      N ≤ (R .x10).toNat → (R .x10).toNat % 8 = 0 → (R .x10).toNat + 120 = (env.next M).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 39, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N r2 r8 hH hM hF b1 b2 b3
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by simp only [Constant.need, Term.need] at hnK; omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) N M := fun _ => hF
  have hx10 : 0x10000000 ≤ (R .x10).toNat ∧ (R .x10).toNat + 120 ≤ 0x78000000 := by
    have := hWM.heapEnd_le; have := (hF trivial).2.2.1; have := (hM trivial).1.2.1; have := hW.next_ge; omega
  obtain ⟨hx10a, hx10b⟩ := hx10
  have hx10c : (R .x10).toNat + 120 ≤ env.heapEnd.toNat := by have := (hM trivial).1.2.1; omega
  replace b3 : True → (R .x10).toNat + 120 = (env.next M).toNat := fun _ => b3
  rv_introT r2
  rv_symT hp stop [89] with [hL, hnK, hnC] using [hconst (Model.ofLimbsW (0#64, 0#64)), hcol]
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · have := b3 trivial; simp only [Layouts.Form.byteSize]; omega
  obtain ⟨t120, -, -, t96, -, -, t72, -, -, t48, -, -⟩ := fnat (top := top) (by omega)
  have b3 := b3 trivial
  have n1 := hret1_14.1
  have n2 := hret2_14.1
  have n3 := hret3_14.1
  have n4 := hret4_14.1
  have n5 := hret5_14.1
  obtain ⟨M1, F1, G0, A0, -⟩ := pstep (d := R .x10) hW h16 hlim (hM trivial) (hF trivial) (.inr ⟨b1, by omega⟩) b2
    hret1_14 rfl hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19
  obtain ⟨M2, F2, G1, A1, K2⟩ := pstep (d := top + 18446744073709551496#64) hW h16 hlim M1 F1
    (.inl ⟨by omega, by omega⟩) (by omega) hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_19
  obtain ⟨G0, A0⟩ := K2 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨M3, F3, G2, A2, K3⟩ := pstep (d := top + 18446744073709551520#64) hW h16 hlim M2 F2
    (.inl ⟨by omega, by omega⟩) (by omega) hret3_14 rfl hret3_16 ⟨hret3_17, hret3_18⟩ hret3_15 hret3_19
  obtain ⟨G0, A0⟩ := K3 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨G1, A1⟩ := K3 _ _ (by omega) G1 A1 (by omega) (.inl (by omega))
  obtain ⟨M4, F4, G3, A3, K4⟩ := pstep (d := top + 18446744073709551544#64) hW h16 hlim M3 F3
    (.inl ⟨by omega, by omega⟩) (by omega) hret4_14 rfl hret4_16 ⟨hret4_17, hret4_18⟩ hret4_15 hret4_19
  obtain ⟨G0, A0⟩ := K4 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨G1, A1⟩ := K4 _ _ (by omega) G1 A1 (by omega) (.inl (by omega))
  obtain ⟨G2, A2⟩ := K4 _ _ (by omega) G2 A2 (by omega) (.inl (by omega))
  obtain ⟨M5, F5, G4, A4, K5⟩ := pstep (d := top + 18446744073709551568#64) hW h16 hlim M4 F4
    (.inl ⟨by omega, by omega⟩) (by omega) hret5_14 rfl hret5_16 ⟨hret5_17, hret5_18⟩ hret5_15 hret5_19
  obtain ⟨G0, A0⟩ := K5 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨G1, A1⟩ := K5 _ _ (by omega) G1 A1 (by omega) (.inl (by omega))
  obtain ⟨G2, A2⟩ := K5 _ _ (by omega) G2 A2 (by omega) (.inl (by omega))
  obtain ⟨G3, A3⟩ := K5 _ _ (by omega) G3 A3 (by omega) (.inl (by omega))
  refine h44 _ _ _ rfl r8 ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ M5 F5 ?_ ?_ ?_ G0 G1 G2 G3 G4 ?_ ?_ ?_ ?_
    ?_
  all_goals rw [Tactic.rf_get_x9]
  exacts [b1, b2, by omega, A0.mono (by omega), A1.mono (by omega), A2.mono (by omega), A3.mono (by omega),
    A4.mono (by omega)]

/-- `state_step`'s precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def SSPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := StateStepT.PreT env regs m

/-- `state_step`'s second postcondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def SSPost (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  StateStepFootT.PostF env regs m r' m'

/-- The prologue's three saved words and `Flushes::default()` at `top - 168` (instructions 1 to 11). -/
def ent (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  ((((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (regs .x8)).setMem
    (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551448#64) 0#64).setMem
    (top + 18446744073709551456#64) 8#64).setMem (top + 18446744073709551464#64) 0#64).setMem
    (top + 18446744073709551472#64) 0#64).setMem (top + 18446744073709551480#64) 8#64).setMem
    (top + 18446744073709551488#64) 0#64

/-- **The entry**: the saved words, an empty `Flushes` at `top - 168`, and `state_step`'s precondition. -/
theorem ent_ok {m : MachineState} {top ret : Word} {regs : Reg → Word} (hW : Windows env top m)
    (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) (hS : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) :
    MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m (ent m top ret regs) ∧
      FInv env m (top + 18446744073709551448#64) (env.next m).toNat (ent m top ret regs) ∧
      ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551440#64 → R' .x10 = top + 18446744073709551448#64 →
        SSPre env R' (ent m top ret regs) := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
  have q8 := top_sub (top := top) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
  have q16 := top_sub (top := top) (c := 18446744073709551600#64) (k := 16) rfl (by omega)
  have q24 := top_sub (top := top) (c := 18446744073709551592#64) (k := 24) rfl (by omega)
  have q160 := top_sub (top := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
  have q152 := top_sub (top := top) (c := 18446744073709551464#64) (k := 152) rfl (by omega)
  have q144 := top_sub (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have q136 := top_sub (top := top) (c := 18446744073709551480#64) (k := 136) rfl (by omega)
  have q128 := top_sub (top := top) (c := 18446744073709551488#64) (k := 128) rfl (by omega)
  have hn : env.next (ent m top ret regs) = env.next m := by
    show (ent m top ret regs).getMem env.nextAddr = m.getMem env.nextAddr
    unfold ent; repeat rw [get_ne (by omega)]
  have hM : MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m (ent m top ret regs) := by
    refine ⟨?_, by unfold ent; simp only [MachineState.code_setMem], ?_, ?_⟩
    · unfold ent
      repeat refine Tactic.frame_store ?_ (by omega) (by omega)
      exact Tactic.frame_refl hnx
    · unfold ent
      repeat (first | exact hS | refine Env.static_setMem_stack ?_ (by omega))
    · unfold ent
      refine ⟨?_, ?_, ?_, trivial⟩ <;> (repeat rw [get_ne (by omega)]) <;> rw [MachineState.getMem_setMem_eq]
  have hF := FlushesBuildT.FInv.init (env := env) (m := m) (M := ent m top ret regs)
    (a := top + 18446744073709551448#64)
    (.inr ⟨by omega, by omega⟩) (by omega)
    (by unfold ent; (repeat rw [get_ne (by omega)]); rw [MachineState.getMem_setMem_eq])
    (by rw [show top + 18446744073709551448#64 + 16#64 = top + 18446744073709551464#64 from by
          rw [BitVec.add_assoc]; rfl]; unfold ent; (repeat rw [get_ne (by omega)]); rw [MachineState.getMem_setMem_eq])
    (by rw [show top + 18446744073709551448#64 + 24#64 = top + 18446744073709551472#64 from by
          rw [BitVec.add_assoc]; rfl]; unfold ent; (repeat rw [get_ne (by omega)]); rw [MachineState.getMem_setMem_eq])
    (by rw [show top + 18446744073709551448#64 + 40#64 = top + 18446744073709551488#64 from by
          rw [BitVec.add_assoc]; rfl]; unfold ent; rw [MachineState.getMem_setMem_eq]) (by rw [hn])
  rw [hn] at hF
  refine ⟨hM, hF, fun R' r2 r10 => ?_⟩
  unfold SSPre StateStepT.PreT
  rw [r2, r10]
  exact ⟨hF.flushesT ⟨by omega, by omega⟩, by omega, hF.1⟩

/-- **`alloc`**: writing nothing of the caller's, it keeps the saved words and `FInv`. -/
theorem alloc_step {m M M2 : MachineState} {top ret : Word} {regs : Reg → Word} {N : Nat}
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (hM : MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M) (hF : FInv env m (top + 18446744073709551448#64) N M)
    (hf : env.Frame (top + 18446744073709551440#64) (fun _ => False) M M2) (hc : M2.code = M.code)
    (hst : env.Static M2) :
    MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M2 ∧ FInv env m (top + 18446744073709551448#64) N M2 := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
  have hx := hM.1.2.1
  have hx2 := hf.2.1
  have hFN := hF.2.2
  have kp : ∀ x : Word, (top.toNat - 176 ≤ x.toNat ∨ x.toNat < (env.next M).toNat) → M2.getMem x = M.getMem x :=
    fun x l => fkeep hf (by rcases l with h | h <;> omega) (by rcases l with h | h <;> omega)
      (fun h => by rw [h] at l; omega) id
  exact ⟨hM.call (K := 24) (Runtime.SavedT.slots_le) (by omega) (by omega) hf hc hst (fun _ h => h.elim)
    (fun x l1 l2 => kp x (.inl (by omega))), hF.keep (.inr ⟨by omega, by omega⟩) (by omega) hf.1
    (fun x l1 l2 => kp x (.inl (by omega))) (fun x l1 l2 => kp x (.inr (by omega)))⟩

set_option rv_sym.heap true in
/-- **`flushes_set` is total**, with 176 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd : DataRef.InData env [(L.d_c16_fd223b85, d_c16_fd223b85_words)])
    {need needS needA needC needB needP needM : Nat} (hnS : 176 + needS ≤ need) (hnA : 176 + needA ≤ need)
    (hnK : 176 + Constant.need ≤ need) (hnC : 176 + needC ≤ need) (hnB : 176 + needB ≤ need)
    (hnP : 176 + needP ≤ need) (hnM : 176 + needM ≤ need)
    (hss : StateStepFootT.SpecF env p L.stateStep.idx needS)
    (halloc : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    (hbc : BytecodeT.SpecT env p L.bytecode.idx needB) (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hmc : MemoryColsFootT.SpecF env p L.memoryCols.idx needM)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx 0) : SpecT env p i need := by
  have hss' : HoldsT env p L.stateStep.idx needS (SSPre env) (SSPost env) PairT.OutT AbortStop := by
    unfold SSPre SSPost; exact hss
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    halloc.mono_stop fun _ _ _ _ _ h => h.1
  have hbc' : HoldsT env p L.bytecode.idx needB (BCPre env) (BCPost env) PairT.OutT AbortStop := by
    unfold BCPre BCPost; exact hbc
  have hmc' : HoldsT env p L.memoryCols.idx needM (MCPre env) (MCPost env) PairT.OutT AbortStop := by
    unfold MCPre MCPost; exact hmc
  rv_autoT hp stop [39] with [hL, hnS, hnA] using [hss', hal', hpanic]
  all_goals
    have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
    have hP : PreT env regs m := ⟨⟨hpre_6, hpre_7⟩, hpre_8⟩
    obtain ⟨M0, F0, SS⟩ := ent_ok (ret := ret) (regs := regs) hpre_10 hpre_9 hlim hpre_4 hpre_5
  · exact SS _ rfl rfl
  · have hS : FlushesFormT env m1 (top + 18446744073709551448#64) ∧
        PairFootT.Grows env (ent m top ret regs) m1 (top + 18446744073709551448#64) := by
      unfold SSPost StateStepFootT.PostF at hret1_16; exact ⟨hret1_16.1.1, hret1_16.2⟩
    obtain ⟨M1, F1⟩ := fstep hpre_10 hlim M0 F0 hret1_14 rfl hret1_17 hret1_15 hS.1 hS.2
    obtain ⟨M2, F2⟩ := alloc_step hpre_10 hpre_9 hlim M1 F1 hret2_14 hret2_19 hret2_15
    have hcw : inWindow (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo) 16 = true ∧
        (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo).toNat % 8 = 0 := by
      have d0 := hpre_10.data_ok _ (hd _ (List.mem_singleton_self _) 0 (by simp [d_c16_fd223b85_words]))
      have d1 := hpre_10.data_ok _ (hd _ (List.mem_singleton_self _) 1 (by simp [d_c16_fd223b85_words]))
      simp only [Nat.mul_zero, BitVec.add_zero] at d0
      have hlt := inWindow_iff.1 d1.1
      have hl0 := inWindow_iff.1 d0.1
      have e8 : (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo + BitVec.ofNat 64 (8 * 1)).toNat =
          (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo).toNat + 8 := toNat_add_ofNat (by omega)
      rw [e8] at hlt
      exact ⟨inWindow_iff.2 (by omega), d0.2⟩
    have h84 := p84 hp hL hnM hmc' hcw.1 hcw.2 hk hstop hpre_3 hpre_10 hpre_9 hP hpre_2
    have h44 := p44 hp hL hnB hnP hbc' hprod hstop hpre_3 hpre_10 hpre_9 hP hpre_2 h84
    refine p19 hp hL hnK hnC hconst hcol hstop hpre_3 hpre_10 hpre_9 hP hpre_2 h44 _ _ _ rfl rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ M2 F2 hret2_16 hret2_17 ?_
    rw [Tactic.rf_get_x10, ← hret2_18]; rfl

end Rv64mc.Proof.Layout.FlushesSetT

/-- info: 'Rv64mc.Proof.Layout.FlushesSetT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesSetT.total
