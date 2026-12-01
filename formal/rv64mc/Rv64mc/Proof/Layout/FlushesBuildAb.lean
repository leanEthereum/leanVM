/-
  Rv64mc.Proof.Layout.FlushesBuildAb

  `FlushesBuildF` at a bound: what the `flushes_*` builders' proofs at their entry `NEXT` share where a `Flushes`'
  value is concerned, with every region at or above a bound `N0` (`FlushesAbove.FlushesAb`). A value kept by a
  builder into a slot (`fl_keepP`, `fl_call`); the operands copied into the block with `self` holding the value at
  `N0`, `bytecode`'s precondition at a bound (`cpb_valsN`); `bytecode`'s and `memory_cols`' contracts at a bound
  sealed for the executor (`BCPreN`, `MCPreN`, `mc_preN`); the result moved to `sret` (`fin_flushesN`). The parts
  that never touch the value (`fv_call`, `Vals5`, `hw3`, `cpb_vals`) are `FlushesBuildF`'s.

  ## Main definitions

  * `BCPreN`, `BCPostN`, `MCPreN`, `MCPostN`

  ## Main results

  * `fl_keepP`, `fl_call`, `bc_specN`, `cpb_valsN`, `mc_specN`, `mcPostN_elim`, `mc_preN`, `fin_flushesN`
-/

import Rv64mc.Proof.Layout.FlushesBuildF
import Rv64mc.Proof.Layout.FlushesAbove
import Rv64mc.Proof.Layout.BytecodeAb
import Rv64mc.Proof.Layout.MemoryColsAb

namespace Rv64mc.Proof.Layout.FlushesBuildAb

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.FlushesBuildT (FInv)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne)
open Rv64mc.Proof.Layout.FlushesInBuild (keep_call)
open Rv64mc.Proof.Layout.FlushesSetT (PreT cs self_nat cpo cpb fnat cpb_keep)
open Rv64mc.Proof.Layout.FlushesBuildF (Vals5 BCPreF MCPreF cpb_vals mc_preF)
open Rv64mc.Proof.Layout.FlushesAbove (FlushesAb FlAb flushesAb_keep flushesAb_move)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-! ## Values kept by a builder into a slot -/

/-- **A `Flushes`' value at `N0` kept by a builder into a frame slot `d`**: it writes nothing below `NEXT` nor
    `self`. -/
theorem fl_keepP {M M2 : MachineState} {top d : Word} {R' : Reg → Word} {fl : Flushes} {N0 : Nat}
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551440#64) (Term.Out R' M) M M2) (r10 : R' .x10 = d)
    (hd : top.toNat - 120 ≤ d.toNat) (hF : FlushesFormT env M (top + 18446744073709551448#64))
    (hv : FlushesAb env N0 M (top + 18446744073709551448#64) fl) :
    FlushesAb env N0 M2 (top + 18446744073709551448#64) fl := by
  have hlay := env.layout
  obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
  have x2 := hf.2.1
  have ho : ∀ x : Word, Term.Out R' M x → d.toNat ≤ x.toNat := fun x h => by
    unfold Term.Out InRange at h; rw [r10] at h; exact h.1
  exact flushesAb_keep hF.1 hF.2.1 hv hf.1
    (fun x hx => keep_call hf (by omega) (.inr hx) fun h => by have := ho x h; have := hf.1; omega)
    fun b l1 l2 => keep_call hf (by omega) (.inl (by omega)) fun h => by have := ho b h; omega

/-- **`FlAb` kept by a builder into `d`**, a frame slot at or above `top - 120` or a word in `[N, NEXT)`. -/
theorem fl_call {M M2 : MachineState} {top d : Word} {R' : Reg → Word} {fl : Flushes} {N0 N : Nat}
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551440#64) (Term.Out R' M) M M2) (r10 : R' .x10 = d)
    (hd : top.toNat - 120 ≤ d.toNat ∨ (N ≤ d.toNat ∧ d.toNat + 24 ≤ (env.next M).toNat))
    (hN : N ≤ (env.next M).toNat)
    (hv : FlAb env N0 N M (top + 18446744073709551448#64) fl) :
    FlAb env N0 N M2 (top + 18446744073709551448#64) fl := by
  have hlay := env.layout
  obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
  have x2 := hf.2.1
  have n2 := hf.1
  have ho : ∀ x : Word, Term.Out R' M x → d.toNat ≤ x.toNat := fun x h => by
    unfold Term.Out InRange at h; rw [r10] at h; exact h.1
  refine hv.keep (fun x hx => keep_call hf (by omega) (.inr (by omega)) fun h => ?_)
    fun b l1 l2 => keep_call hf (by omega) (.inl (by omega)) fun h => ?_
  · have := ho x h; rcases hd with hd | hd <;> omega
  · have := ho b h
    unfold Term.Out InRange at h; rw [r10] at h; simp only [Layouts.Form.byteSize] at h
    rcases hd with hd | hd <;> omega

/-! ## The block and `bytecode` -/

/-- `bytecode`'s precondition at a bound, sealed so that the executor leaves it as one goal. -/
@[irreducible] def BCPreN (env : Env) (N : Nat) (fl : Flushes) (ops : List Form) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  BytecodeAb.PreN env N fl ops regs m

/-- `bytecode`'s postcondition at a bound, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def BCPostN (env : Env) (N : Nat) (fl : Flushes) (ops : List Form) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  BytecodeAb.PostN env N fl ops regs m r' m'

theorem bc_specN {p : Lprog (Op Reg) Reg} {i need : Nat} (h : BytecodeAb.SpecN env p i need) (N : Nat)
    (fl : Flushes) (ops : List Form) :
    HoldsT env p i need (BCPreN env N fl ops) (BCPostN env N fl ops) PairT.OutT AbortStop := by
  unfold BCPreN BCPostN; exact h N fl ops

/-- **After the copy into the block**, at a bound: `FlushesBuildF.cpb_vals` with `self` holding `fl` at `N0`. -/
theorem cpb_valsN {m M : MachineState} {top ret B lo : Word} {regs : Reg → Word} {N0 N : Nat} {fl : Flushes}
    {f0 f1 f2 f3 f4 : Form}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (hM : MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M) (hF : FInv env m (top + 18446744073709551448#64) N M)
    (b1 : N ≤ B.toNat) (b3 : B.toNat + 120 ≤ (env.next M).toNat) (hlo : B.toNat + 120 ≤ lo.toNat)
    (hfl : FlAb env N0 N M (top + 18446744073709551448#64) fl) (hN0 : N0 ≤ (env.next M).toNat)
    (hV : Vals5 env M B top lo f0 f1 f2 f3 f4)
    (hBC : ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551440#64 → R' .x10 = top + 18446744073709551448#64 →
      R' .x13 = top + 18446744073709551544#64 → FlushesSetT.BCPre env R' (cpb M B top)) :
    ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551440#64 → R' .x10 = top + 18446744073709551448#64 →
      R' .x13 = top + 18446744073709551544#64 → BCPreN env N0 fl [f0, f1, f2, f3, f4] R' (cpb M B top) := by
  intro R' r2 r10 r13
  have h := cpb_vals hW hlim hM hF b1 b3 hlo hfl.toIn hV hBC R' r2 r10 r13
  have hlay := env.layout
  have htl := hW.top_le
  have hx := hM.1.2.1
  have hFN := hF.2.2
  have hB120 : B.toNat + 120 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
  obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
  obtain ⟨t120, t112, t104, t96, t88, t80, t72, t64, t56, t48, t40, t32⟩ := fnat (top := top) (by omega)
  have kp : ∀ x : Word, ¬ ((B.toNat + 24 ≤ x.toNat ∧ x.toNat < B.toNat + 120) ∨
      (top.toNat - 72 ≤ x.toNat ∧ x.toNat < top.toNat - 48)) → (cpb M B top).getMem x = M.getMem x :=
    fun x hx' => cpb_keep hB120 (by omega) hx'
  have hn : env.next (cpb M B top) = env.next M := kp _ (by omega)
  unfold BCPreF at h
  unfold BCPreN BytecodeAb.PreN
  refine ⟨h, ?_, by rw [hn]; exact hN0⟩
  rw [r10]
  exact (hfl.keep (fun x hx' => kp x (by omega)) fun b l1 l2 => kp b (by omega)).get (by rw [hn]; exact hFN.2)

/-! ## `memory_cols` -/

/-- `memory_cols`' precondition at a bound and its total one, sealed so that the executor leaves them as one goal. -/
@[irreducible] def MCPreN (env : Env) (N : Nat) (fl : Flushes) (addr : Form) (c : Nat) (cols : List Word)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  MemoryColsAb.PreN env N fl addr c cols regs m ∧ MemoryColsT.PreT env regs m

/-- `memory_cols`' postcondition at a bound and its footprint one, sealed so that the executor keeps them as one
    hypothesis. -/
@[irreducible] def MCPostN (env : Env) (N : Nat) (fl : Flushes) (addr : Form) (cols : List Word)
    (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  MemoryColsAb.PostN env N fl addr cols regs m r' m' ∧ MemoryColsFootT.PostF env regs m r' m'

theorem mc_specN {p : Lprog (Op Reg) Reg} {i need : Nat} (h : MemoryColsAb.SpecN env p i need)
    (h' : MemoryColsFootT.SpecF env p i need) (N : Nat) (fl : Flushes) (addr : Form) (c : Nat) (cols : List Word) :
    HoldsT env p i need (MCPreN env N fl addr c cols) (MCPostN env N fl addr cols) PairT.OutT AbortStop := by
  unfold MCPreN MCPostN; exact (h N fl addr c cols).and_both h'

theorem mcPostN_elim {N : Nat} {fl : Flushes} {addr : Form} {cols : List Word} {regs r' : Reg → Word}
    {m m' : MachineState} (h : MCPostN env N fl addr cols regs m r' m') :
    FlushesAb env N m' (regs .x10) (Model.FlushesRust.memoryCols fl addr (regs .x12).toNat (cols.map BitVec.toNat)) ∧
      FlushesFormT env m' (regs .x10) ∧ PairFootT.Grows env m m' (regs .x10) := by
  unfold MCPostN MemoryColsAb.PostN MemoryColsFootT.PostF at h
  exact ⟨h.1.2, h.2.1.1, h.2.2⟩

/-- **`memory_cols`' precondition at a bound** from its total one: `FlushesBuildF.mc_preF` with `self` holding `fl`
    at `N`, `N` at most `NEXT`. -/
theorem mc_preN {M : MachineState} {R' : Reg → Word} {a b : Word} {N : Nat} {fl : Flushes} {addr : Form} {c : Nat}
    {cols : List Word} {D : DataRef} (h0 : MemoryColsT.PreT env R' M) (hdw : DataRef.Words env D cols)
    (hcl : (D.hi + D.lo).toNat + 8 * cols.length < 2 ^ 64)
    (hck : env.heapEnd.toNat ≤ (D.hi + D.lo).toNat ∧ (D.hi + D.lo).toNat + 8 * cols.length ≤ env.nextAddr.toNat)
    (hst : env.Static M) (hv : FlushesAb env N M a fl) (hN : N ≤ (env.next M).toNat)
    (hA : FormIn 0#64 (env.next M) M b addr)
    (r10 : R' .x10 = a) (r11 : R' .x11 = b) (r12 : (R' .x12).toNat = c) (r13 : R' .x13 = D.hi + D.lo)
    (r14 : (R' .x14).toNat = cols.length) :
    MCPreN env N fl addr c cols R' M := by
  have h := mc_preF h0 hdw hcl hck hst hv.toIn hA r10 r11 r12 r13 r14
  unfold MCPreF at h
  unfold MCPreN MemoryColsAb.PreN
  exact ⟨⟨h.1, by rw [r10]; exact hv, hN⟩, h.2⟩

/-! ## The return -/

/-- **The return's value**, at a bound: `self` copied to `sret` holds what `self` held, at `N0`. -/
theorem fin_flushesN {m M : MachineState} {top ret : Word} {regs : Reg → Word} {N N0 : Nat} {fl : Flushes}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) (hpre : PreT env regs m)
    (h2 : regs .x2 = top) (hM : MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M)
    (hF : FInv env m (top + 18446744073709551448#64) N M)
    (hv : FlushesAb env N0 M (top + 18446744073709551448#64) fl) :
    FlushesAb env N0 (cpo M (regs .x10) top) (regs .x10) fl := by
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
  refine flushesAb_move hF.1.1 hF.1.2.1 hv (by rw [hn]) (fun x hx => gM x (.inl (by have := hM1.2.1; omega)))
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold cpo; repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])
  · rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl
  · rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl
  · rw [e]; unfold cpo; rw [MachineState.getMem_setMem_eq]; rfl
  · rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl
  · rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl

end Rv64mc.Proof.Layout.FlushesBuildAb

/--
info: 'Rv64mc.Proof.Layout.FlushesBuildAb.fin_flushesN' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Layout.FlushesBuildAb.fin_flushesN
