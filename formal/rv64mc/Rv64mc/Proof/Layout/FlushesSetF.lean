/-
  Rv64mc.Proof.Layout.FlushesSetF

  `flushes_set` (function 189) returns `Model.flushesSetRust`: the `Flushes` at `sret` holds the Model's value
  (`PairW.FlushesIn`). The run is `FlushesSetT`'s, with its callees taken by their functional contracts:
  `state_step` (`StateStepF`, with `StateStepFootT`), `col`, `constant`, `prod` (their posts' `FormIn`), `bytecode`
  (`BytecodeF`) and `memory_cols` (`MemoryColsF`, with `MemoryColsFootT`). The `Flushes`' value is carried as
  `FlushesInBuild.FlIn` from `state_step` to `bytecode`, across the block `alloc` returns and the stores into it.
  The five operands' values are kept across the later builders (`fv_call`) and copied into the block (`cpb_vals`),
  which `bytecode` reads as a slice (`SliceV`). `memory_cols`' columns are the static array's two words
  (`DataRef.Words`), in the static data between the heap's end and `NEXT`'s word (`ColsKept`). The result is
  moved to `sret` (`fin_flushes`).

  ## Main definitions

  * `PostF`, `SpecF`, `specW`, `ops`, `fl0`, `fl1`, `addr`

  ## Main results

  * `fl_eq`, `fv_call`, `fl_call`, `cpb_vals`, `fin_flushes`, `p84F`, `p44F`, `p19F`, `totalF`
-/

import Rv64mc.Proof.Layout.FlushesSetT
import Rv64mc.Proof.Layout.FlushesInBuild
import Rv64mc.Proof.Layout.StateStepF
import Rv64mc.Proof.Layout.BytecodeF
import Rv64mc.Proof.Layout.MemoryColsF

namespace Rv64mc.Proof.Layout.FlushesSetF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.SavedT (MemOk Saved)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.FlushesMoveT (FFoot)
open Rv64mc.Proof.Layout.FlushesBuildT (FInv)
open Rv64mc.Proof.Layout.FormInKeep (KeepsIn formIn_move)
open Rv64mc.Proof.Layout.AddScaledVals (formIn_mono)
open Rv64mc.Proof.Layout.LayoutLimbF (formIn_lo)
open Rv64mc.Proof.Layout.ConcatFormF (SliceV)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.StateDerivedF (flushesIn_keep)
open Rv64mc.Proof.Layout.FlushesInBuild (FlIn keep_call formIn_call formIn_keep' flushesIn_move flushesIn_default)
open Rv64mc.Proof.Layout.FlushesSetT (PreT PostT OutT cs Hi self_nat fstep cpo fin_ok cpb fnat cpb_keep cpbA cpbB
  cpbC cpbD cpbH cpb_ok pstep Above Above.mono ent ent_ok alloc_step)
open Rv64mc.Gen.Verifier.Layout.FlushesSet (Link tmpl d_c16_fd223b85_words)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-- **The functional postcondition**: `PostT`, `sret` holding `Model.flushesSetRust`. -/
def PostF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ FlushesIn env m' (regs .x10) Model.flushesSetRust

/-- **The functional total contract of `flushes_set`.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostF env) OutT AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsW env p i need (PreT env) (PostF env) OutT

theorem ofF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  h.holds_abort_code

/-- `constant(ZERO)`'s value, as the binary builds it. -/
abbrev z : E := Model.ofLimbsW (0#64, 0#64)

/-- The five operands, as the binary builds them. -/
def ops : List Form :=
  [Model.colRust 2 0, Model.colRust 3 0, Model.colRust 4 0, Model.constantRust z, Model.constantRust z]

/-- The `Flushes` after `state_step`. -/
abbrev fl0 : Flushes := Model.FlushesRust.stateStep {} 0 1

/-- The `Flushes` after `bytecode`. -/
abbrev fl1 : Flushes := Model.FlushesRust.bytecode fl0 0 6 2 ops

/-- `memory_cols`' address. -/
abbrev addr : Form := Model.prodRust 1 2 0

/-- **The binary's value is the Model's.** -/
theorem fl_eq : Model.FlushesRust.memoryCols fl1 addr 5 (d_c16_fd223b85_words.map BitVec.toNat) =
    Model.flushesSetRust := by
  unfold Model.flushesSetRust fl1 ops
  rw [show z = 0 from MemoryColsF.ofLimbsW_zero]
  rfl

/-! ## `memory_cols` and the return -/

/-- `memory_cols`' functional and total preconditions, sealed so that the executor leaves them as one goal. -/
@[irreducible] def MCPreF (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  MemoryColsF.PreF env fl1 addr 5 d_c16_fd223b85_words regs m ∧ MemoryColsT.PreT env regs m

/-- `memory_cols`' functional and footprint postconditions, sealed so that the executor keeps them as one
    hypothesis. -/
@[irreducible] def MCPostF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  MemoryColsF.PostF env fl1 addr d_c16_fd223b85_words regs m r' m' ∧ MemoryColsFootT.PostF env regs m r' m'

theorem mc_specF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : MemoryColsF.SpecF env p i need)
    (h' : MemoryColsFootT.SpecF env p i need) :
    HoldsT env p i need (MCPreF env) (MCPostF env) PairT.OutT AbortStop := by
  unfold MCPreF MCPostF; exact (h fl1 addr 5 _).and_both h'

/-- **`memory_cols`' precondition** at the call: `FlushesSetT.mc_pre`'s, `self` holding `fl1`, the product at
    `top - 48` holding `addr`, the static array's two words, between the heap's end and `NEXT`'s word. -/
theorem mc_preF {m M : MachineState} {top : Word} {R' : Reg → Word} {N : Nat} {D : DataRef}
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (hF : FInv env m (top + 18446744073709551448#64) N M) (hD : FormT env M (top + 18446744073709551568#64))
    (hcw : inWindow (D.hi + D.lo) 16 = true) (hca : (D.hi + D.lo).toNat % 8 = 0)
    (hdw : DataRef.Words env D d_c16_fd223b85_words)
    (hck : env.heapEnd.toNat ≤ (D.hi + D.lo).toNat ∧ (D.hi + D.lo).toNat + 16 ≤ env.nextAddr.toNat)
    (hst : env.Static M) (hv : FlushesIn env M (top + 18446744073709551448#64) fl1)
    (hA : FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addr)
    (r2 : R' .x2 = top + 18446744073709551440#64) (r10 : R' .x10 = top + 18446744073709551448#64)
    (r11 : R' .x11 = top + 18446744073709551568#64) (r12 : R' .x12 = 5#64) (r13 : R' .x13 = D.hi + D.lo)
    (r14 : R' .x14 = 2#64) :
    MCPreF env R' M := by
  have h0 := FlushesSetT.mc_pre hW h16 hlim hF hD hcw hca r2 r10 r11 r13 r14
  unfold FlushesSetT.MCPre at h0
  have hc := inWindow_iff.1 hcw
  unfold MCPreF MemoryColsF.PreF
  refine ⟨⟨h0, by rw [r10]; exact hv, by rw [r11]; exact hA, by rw [r12]; rfl, ?_, by rw [r14]; rfl, ?_⟩, h0⟩
  · rw [r13]
    exact ⟨by simp only [d_c16_fd223b85_words, List.length_cons, List.length_nil]; omega, fun k hk => hdw M hst k hk⟩
  · rw [r13]
    exact .inr (.inr ⟨hck.1, by simp only [d_c16_fd223b85_words, List.length_cons, List.length_nil]; omega⟩)

/-- **The return's value**: `self` copied to `sret` holds what `self` held. -/
theorem fin_flushes {m M : MachineState} {top ret : Word} {regs : Reg → Word} {N : Nat} {fl : Flushes}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) (hpre : PreT env regs m)
    (h2 : regs .x2 = top) (hM : MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M)
    (hF : FInv env m (top + 18446744073709551448#64) N M) (hv : FlushesIn env M (top + 18446744073709551448#64) fl) :
    FlushesIn env (cpo M (regs .x10) top) (regs .x10) fl := by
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
  refine flushesIn_move hF.1.1 hF.1.2.1 hv (by rw [hn]) (fun x hx => gM x (.inl (by have := hM1.2.1; omega)))
    ?_ ?_ ?_ ?_ ?_ ?_
  · unfold cpo; repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])
  · rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl
  · rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl
  · rw [e]; unfold cpo; rw [MachineState.getMem_setMem_eq]; rfl
  · rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl
  · rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl

set_option rv_sym.heap true in
/-- **From label 84** (pc 169): `memory_cols`, the copy to `sret`, the return, with `self` holding `fl1` and the
    product at `top - 48` holding `addr`. -/
theorem p84F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 176 + needM ≤ need)
    (hmc : HoldsT env p L.memoryCols.idx needM (MCPreF env) (MCPostF env) PairT.OutT AbortStop)
    (hcw : inWindow (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo) 16 = true)
    (hca : (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo).toNat % 8 = 0)
    (hdw : DataRef.Words env L.d_c16_fd223b85 d_c16_fd223b85_words)
    (hck : env.heapEnd.toNat ≤ (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo).toNat ∧
      (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo).toNat + 16 ≤ env.nextAddr.toNat)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M N, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      FormT env M (top + 18446744073709551568#64) → FlushesIn env M (top + 18446744073709551448#64) fl1 →
      FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addr →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 169, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N r2 r8 hH hM hF hD hv hA
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) N M := fun _ => hF
  replace hD : True → FormT env M (top + 18446744073709551568#64) := fun _ => hD
  replace hv : True → FlushesIn env M (top + 18446744073709551448#64) fl1 := fun _ => hv
  replace hA : True → FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addr := fun _ => hA
  rv_introT r2
  rv_symT hp with [hL, hnM] using [hmc]
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · exact mc_preF hW h16 hlim (hF trivial) (hD trivial) hcw hca hdw hck (hM trivial).2.2.1 (hv trivial) (hA trivial)
      rfl rfl rfl rfl rfl rfl
  all_goals
    unfold MCPostF MemoryColsF.PostF MemoryColsFootT.PostF at hret1_16
    obtain ⟨⟨-, hv1⟩, ⟨hP1, -⟩, hg1⟩ := hret1_16
    obtain ⟨M1, F1⟩ := fstep hW hlim (hM trivial) (hF trivial) hret1_14 rfl hret1_17 hret1_15 hP1 hg1
    obtain ⟨-, -, -, t1, t2, t3, -⟩ := id M1
  · exact t1
  · obtain ⟨hPo, hFr, hSt⟩ := fin_ok hW hlim hpre h2 M1 F1
    have hvo : FlushesIn env (cpo m1 (regs .x10) top) (regs .x10) Model.flushesSetRust := by
      rw [← fl_eq]; exact fin_flushes hW hlim hpre h2 M1 F1 hv1
    rw [r8]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hFr, hSt, hPo _, hvo⟩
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

/-! ## Values kept by a builder into a slot -/

/-- **A `Flushes`' value kept by a builder into a frame slot `d`**: it writes nothing below `NEXT` nor `self`. -/
theorem fl_keepP {M M2 : MachineState} {top d : Word} {R' : Reg → Word} {fl : Flushes}
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551440#64) (Term.Out R' M) M M2) (r10 : R' .x10 = d)
    (hd : top.toNat - 120 ≤ d.toNat) (hF : FlushesFormT env M (top + 18446744073709551448#64))
    (hv : FlushesIn env M (top + 18446744073709551448#64) fl) :
    FlushesIn env M2 (top + 18446744073709551448#64) fl := by
  have hlay := env.layout
  obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
  have x2 := hf.2.1
  have ho : ∀ x : Word, Term.Out R' M x → d.toNat ≤ x.toNat := fun x h => by
    unfold Term.Out InRange at h; rw [r10] at h; exact h.1
  exact flushesIn_keep hF.1 hF.2.1 hv hf.1
    (fun x hx => keep_call hf (by omega) (.inr hx) fun h => by have := ho x h; have := hf.1; omega)
    fun b l1 l2 => keep_call hf (by omega) (.inl (by omega)) fun h => by have := ho b h; omega

/-- **`FlIn` kept by a builder into `d`**, a frame slot at or above `top - 120` or a word in `[N, NEXT)`. -/
theorem fl_call {M M2 : MachineState} {top d : Word} {R' : Reg → Word} {fl : Flushes} {N : Nat}
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551440#64) (Term.Out R' M) M M2) (r10 : R' .x10 = d)
    (hd : top.toNat - 120 ≤ d.toNat ∨ (N ≤ d.toNat ∧ d.toNat + 24 ≤ (env.next M).toNat))
    (hN : N ≤ (env.next M).toNat)
    (hv : FlIn env N M (top + 18446744073709551448#64) fl) : FlIn env N M2 (top + 18446744073709551448#64) fl := by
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

/-- **A `Form`'s value kept by a builder into a frame slot `d`**: its header apart from `d`'s, in the frame or below
    `NEXT`. -/
theorem fv_call {M M2 : MachineState} {top d b lo : Word} {R' : Reg → Word} {f : Form}
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000)
    (hf : env.Frame (top + 18446744073709551440#64) (Term.Out R' M) M M2) (r10 : R' .x10 = d)
    (hd : top.toNat - 120 ≤ d.toNat)
    (hb : (top.toNat - 120 ≤ b.toNat ∧ b.toNat + 24 ≤ top.toNat ∧ (b.toNat + 24 ≤ d.toNat ∨ d.toNat + 24 ≤ b.toNat)) ∨
      b.toNat + 24 ≤ (env.next M).toNat)
    (h : FormIn lo (env.next M) M b f) : FormIn lo (env.next M2) M2 b f := by
  have hlay := env.layout
  obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
  have x2 := hf.2.1
  have n2 := hf.1
  have ho : ∀ x : Word, Term.Out R' M x → d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + 24 := fun x h => by
    unfold Term.Out InRange at h; rw [r10] at h; simp only [Layouts.Form.byteSize] at h; exact h
  refine formIn_call h hf (by omega) (by rcases hb with hb | hb <;> omega) (by rcases hb with hb | hb <;> omega)
    (fun x l1 l2 h => ?_) fun x l1 l2 h => by have := ho x h; omega
  have := ho x h
  rcases hb with hb | hb <;> omega

/-! ## The block and `bytecode` -/

/-- The five operands' values in the frame and the block, their buffers in `[lo, NEXT)`. -/
def Vals5 (env : Env) (M : MachineState) (B top lo : Word) : Prop :=
  FormIn lo (env.next M) M B (Model.colRust 2 0) ∧
    FormIn lo (env.next M) M (top + 18446744073709551496#64) (Model.colRust 3 0) ∧
    FormIn lo (env.next M) M (top + 18446744073709551520#64) (Model.colRust 4 0) ∧
    FormIn lo (env.next M) M (top + 18446744073709551544#64) (Model.constantRust z) ∧
    FormIn lo (env.next M) M (top + 18446744073709551568#64) (Model.constantRust z)

/-- `bytecode`'s functional precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def BCPreF (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  BytecodeF.PreF env fl0 ops regs m

/-- `bytecode`'s functional postcondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def BCPostF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  BytecodeF.PostF env fl0 ops regs m r' m'

theorem bc_specF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : BytecodeF.SpecF env p i need) :
    HoldsT env p i need (BCPreF env) (BCPostF env) PairT.OutT AbortStop := by
  unfold BCPreF BCPostF; exact h fl0 ops

/-- A header's three words read through a copy. -/
theorem hw3 {M M' : MachineState} {a a' : Word} (h0 : M'.getMem a' = M.getMem a)
    (h8 : M'.getMem (a' + 8#64) = M.getMem (a + 8#64)) (h16 : M'.getMem (a' + 16#64) = M.getMem (a + 16#64)) :
    ∀ j, j < 3 → M'.getMem (a' + BitVec.ofNat 64 (8 * j)) = M.getMem (a + BitVec.ofNat 64 (8 * j)) := by
  intro j hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · simpa using h0
  · exact h8
  · exact h16

/-- **After the copy into the block**: `self` holds `fl0` and the block the five operands, `bytecode`'s functional
    precondition. -/
theorem cpb_vals {m M : MachineState} {top ret B lo : Word} {regs : Reg → Word} {N : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (hM : MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M) (hF : FInv env m (top + 18446744073709551448#64) N M)
    (b1 : N ≤ B.toNat) (b3 : B.toNat + 120 ≤ (env.next M).toNat) (hlo : B.toNat + 120 ≤ lo.toNat)
    (hfl : FlIn env N M (top + 18446744073709551448#64) fl0) (hV : Vals5 env M B top lo)
    (hBC : ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551440#64 → R' .x10 = top + 18446744073709551448#64 →
      R' .x13 = top + 18446744073709551544#64 → FlushesSetT.BCPre env R' (cpb M B top)) :
    ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551440#64 → R' .x10 = top + 18446744073709551448#64 →
      R' .x13 = top + 18446744073709551544#64 → BCPreF env R' (cpb M B top) := by
  intro R' r2 r10 r13
  have hlay := env.layout
  have htl := hW.top_le
  have hx := hM.1.2.1
  have hFN := hF.2.2
  have hBE : B.toNat + 120 ≤ env.heapEnd.toNat := by omega
  have hB120 : B.toNat + 120 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
  obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
  obtain ⟨t120, t112, t104, t96, t88, t80, t72, t64, t56, t48, t40, t32⟩ := fnat (top := top) (by omega)
  have kp : ∀ x : Word, ¬ ((B.toNat + 24 ≤ x.toNat ∧ x.toNat < B.toNat + 120) ∨
      (top.toNat - 72 ≤ x.toNat ∧ x.toNat < top.toNat - 48)) → (cpb M B top).getMem x = M.getMem x :=
    fun x hx' => cpb_keep hB120 (by omega) hx'
  have hn : env.next (cpb M B top) = env.next M := kp _ (by omega)
  have hK : KeepsIn M (cpb M B top) lo (env.next M) := fun x l1 l2 => kp x (by omega)
  have h0 := hBC R' r2 r10 r13
  unfold FlushesSetT.BCPre at h0
  unfold BCPreF BytecodeF.PreF
  refine ⟨h0, ?_, ?_⟩
  · rw [r10]
    exact (hfl.keep (fun x hx' => kp x (by omega)) fun b l1 l2 => kp b (by omega)).get (by rw [hn]; exact hFN.2)
  rw [r13, show top + 18446744073709551544#64 + 8#64 = top + 18446744073709551552#64 from by
    rw [BitVec.add_assoc]; rfl, show top + 18446744073709551544#64 + 16#64 = top + 18446744073709551560#64 from by
    rw [BitVec.add_assoc]; rfl]
  obtain ⟨-, w8, w16⟩ := cpbH (M := M) hBE hlim htl
  rw [w8, w16]
  have e : ∀ c k : Word, B + c + k = B + (c + k) := fun c k => BitVec.add_assoc ..
  have et : ∀ c k : Word, top + c + k = top + (c + k) := fun c k => BitVec.add_assoc ..
  have fin : ∀ (a : Word) (f : Form), FormIn lo (env.next M) (cpb M B top) a f →
      FormIn 0#64 (env.next (cpb M B top)) (cpb M B top) a f := fun a f h => by
    rw [hn]; exact formIn_lo h (by simp)
  obtain ⟨v0, v1, v2, v3, v4⟩ := hV
  refine ⟨rfl, by simp only [ops, List.length_cons, List.length_nil]; omega, fun k hk => ?_⟩
  simp only [ops, List.length_cons, List.length_nil] at hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · rw [show B + BitVec.ofNat 64 (24 * 0) = B from BitVec.add_zero B]
    exact fin _ _ (formIn_keep' v0 (by omega) (fun x l1 l2 => kp x (by omega)) hK)
  · obtain ⟨u0, u8, u16⟩ := cpbA (M := M) hBE hlim htl
    refine fin _ _ (formIn_move v1 (hw3 u0 ?_ ?_) hK)
    · rw [e, et]; exact u8
    · rw [e, et]; exact u16
  · obtain ⟨u0, u8, u16⟩ := cpbB (M := M) hBE hlim htl
    refine fin _ _ (formIn_move v2 (hw3 u0 ?_ ?_) hK)
    · rw [e, et]; exact u8
    · rw [e, et]; exact u16
  · obtain ⟨u0, u8, u16⟩ := cpbC (M := M) hBE hlim htl
    refine fin _ _ (formIn_move v3 (hw3 u0 ?_ ?_) hK)
    · rw [e, et]; exact u8
    · rw [e, et]; exact u16
  · obtain ⟨u0, u8, u16⟩ := cpbD (M := M) hBE hlim htl
    refine fin _ _ (formIn_move v4 (hw3 u0 ?_ ?_) hK)
    · rw [e, et]; exact u8
    · rw [e, et]; exact u16

set_option rv_sym.heap true in
/-- **From label 44** (pc 89): `FlushesSetT.p44`'s run, `self` holding `fl0` as of `NEXT = N` and the five operands
    their values (`Vals5`), then `p84F`. -/
theorem p44F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needP : Nat} (hnB : 176 + needB ≤ need) (hnP : 176 + needP ≤ need)
    (hbc : HoldsT env p L.bytecode.idx needB (BCPreF env) (BCPostF env) PairT.OutT AbortStop)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top)
    (h84 : ∀ R M N, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      FormT env M (top + 18446744073709551568#64) → FlushesIn env M (top + 18446744073709551448#64) fl1 →
      FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addr →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 169, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N lo, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      N ≤ (R .x9).toNat → (R .x9).toNat % 8 = 0 → (R .x9).toNat + 120 ≤ (env.next M).toNat →
      FormT env M (R .x9) → FormT env M (top + 18446744073709551496#64) →
      FormT env M (top + 18446744073709551520#64) → FormT env M (top + 18446744073709551544#64) →
      FormT env M (top + 18446744073709551568#64) →
      Above M (R .x9) ((R .x9).toNat + 120) → Above M (top + 18446744073709551496#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551520#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551544#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551568#64) ((R .x9).toNat + 120) →
      FlIn env N M (top + 18446744073709551448#64) fl0 → (R .x9).toNat + 120 ≤ lo.toNat → Vals5 env M (R .x9) top lo →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 89, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N lo r2 r8 hH hM hF b1 b2 b3 f0 f1 f2 f3 f4 a0 a1 a2 a3 a4 hfl hlo hV
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨M1, F1, BC⟩ := cpb_ok hW h16 hlim hM hF b1 b2 b3 f0 f1 f2 f3 f4 a0 a1 a2 a3 a4
  have BCF := cpb_vals hW hlim hM hF b1 b3 hlo hfl hV BC
  clear BC hfl hV f0 f1 f2 f3 f4 a0 a1 a2 a3 a4
  replace M1 : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m (cpb M (R .x9) top) := fun _ => M1
  replace F1 : True → FInv env m (top + 18446744073709551448#64) N (cpb M (R .x9) top) := fun _ => F1
  replace BCF : True → ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551440#64 →
      R' .x10 = top + 18446744073709551448#64 → R' .x13 = top + 18446744073709551544#64 →
      BCPreF env R' (cpb M (R .x9) top) := fun _ => BCF
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) N M := fun _ => hF
  have hx9 : 0x10000000 ≤ (R .x9).toNat ∧ (R .x9).toNat + 120 ≤ 0x78000000 := by
    have := hWM.next_ge; have := hWM.heapEnd_le; have := (hF trivial).2.2.1; have := (hM trivial).1.2.1
    have := hW.next_ge; omega
  obtain ⟨hx9a, hx9b⟩ := hx9
  rv_introT r2
  rv_symT hp stop [169] with [hL, hnB, hnP] using [hbc, hprod]
  · exact (M1 trivial).2.2.1
  · exact (hM trivial).1.2.1
  · exact BCF trivial _ rfl rfl rfl
  · unfold BCPostF BytecodeF.PostF at hret1_16
    obtain ⟨hPT, hv1⟩ := hret1_16
    have hv1' : FlushesIn env m1 (top + 18446744073709551448#64) fl1 := hv1
    obtain ⟨M2, F2⟩ := fstep hW hlim (M1 trivial) (F1 trivial) hret1_14 rfl hret1_17 hret1_15 hPT.1.1 hPT.2
    have t48 := (fnat (top := top) (by omega)).2.2.2.2.2.2.2.2.2.1
    obtain ⟨M3, F3, D3, -, -⟩ := pstep (d := top + 18446744073709551568#64) hW h16 hlim M2 F2
      (.inl ⟨by rw [t48]; omega, by rw [t48]; omega⟩) (by rw [t48]; omega) hret2_14 rfl hret2_16
      ⟨hret2_17, hret2_18⟩ hret2_15 hret2_19
    have hv2 := fl_keepP (d := top + 18446744073709551568#64) hlim hret2_14 rfl (by rw [t48]; omega) F2.1 hv1'
    have hA : FormIn 0#64 (env.next m2) m2 (top + 18446744073709551568#64) addr := formIn_lo hret2_16 (by simp)
    obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
    exact h84 _ _ _ rfl r8 ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ M3 F3 D3 hv2 hA

set_option rv_sym.heap true in
/-- **From label 19** (pc 39): `FlushesSetT.p19`'s run, `self` holding `fl0` as of `NEXT = N` (`fl_call`), each
    operand's value from its builder's post kept across the later ones (`fv_call`), then `p44F`. -/
theorem p19F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnK : 176 + Constant.need ≤ need) (hnC : 176 + needC ≤ need)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top)
    (h44 : ∀ R M N lo, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      N ≤ (R .x9).toNat → (R .x9).toNat % 8 = 0 → (R .x9).toNat + 120 ≤ (env.next M).toNat →
      FormT env M (R .x9) → FormT env M (top + 18446744073709551496#64) →
      FormT env M (top + 18446744073709551520#64) → FormT env M (top + 18446744073709551544#64) →
      FormT env M (top + 18446744073709551568#64) →
      Above M (R .x9) ((R .x9).toNat + 120) → Above M (top + 18446744073709551496#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551520#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551544#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551568#64) ((R .x9).toNat + 120) →
      FlIn env N M (top + 18446744073709551448#64) fl0 → (R .x9).toNat + 120 ≤ lo.toNat → Vals5 env M (R .x9) top lo →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 89, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      N ≤ (R .x10).toNat → (R .x10).toNat % 8 = 0 → (R .x10).toNat + 120 = (env.next M).toNat →
      FlIn env N M (top + 18446744073709551448#64) fl0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 39, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N r2 r8 hH hM hF b1 b2 b3 hfl
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by simp only [Constant.need, Term.need] at hnK; omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  have hFN := hF.2.2.2
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) N M := fun _ => hF
  replace hfl : True → FlIn env N M (top + 18446744073709551448#64) fl0 := fun _ => hfl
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
  have fl1' := fl_call (d := R .x10) hlim hret1_14 rfl (.inr ⟨b1, by omega⟩) hFN (hfl trivial)
  have fl2' := fl_call (d := top + 18446744073709551496#64) hlim hret2_14 rfl (.inl (by omega)) (by omega) fl1'
  have fl3' := fl_call (d := top + 18446744073709551520#64) hlim hret3_14 rfl (.inl (by omega)) (by omega) fl2'
  have fl4' := fl_call (d := top + 18446744073709551544#64) hlim hret4_14 rfl (.inl (by omega)) (by omega) fl3'
  have fl5' := fl_call (d := top + 18446744073709551568#64) hlim hret5_14 rfl (.inl (by omega)) (by omega) fl4'
  have V0 : FormIn (env.next M) (env.next m1) m1 (R .x10) (Model.colRust 2 0) := hret1_16
  have V1 : FormIn (env.next M) (env.next m2) m2 (top + 18446744073709551496#64) (Model.colRust 3 0) :=
    formIn_lo hret2_16 n1
  have V2 : FormIn (env.next M) (env.next m3) m3 (top + 18446744073709551520#64) (Model.colRust 4 0) :=
    formIn_lo hret3_16 (by omega)
  have V3 : FormIn (env.next M) (env.next m4) m4 (top + 18446744073709551544#64) (Model.constantRust z) :=
    formIn_lo hret4_16 (by omega)
  have V4 : FormIn (env.next M) (env.next m5) m5 (top + 18446744073709551568#64) (Model.constantRust z) :=
    formIn_lo hret5_16 (by omega)
  have V0 := fv_call (d := top + 18446744073709551496#64) hlim htl hret2_14 rfl (by omega) (.inr (by omega)) V0
  have V0 := fv_call (d := top + 18446744073709551520#64) hlim htl hret3_14 rfl (by omega) (.inr (by omega)) V0
  have V0 := fv_call (d := top + 18446744073709551544#64) hlim htl hret4_14 rfl (by omega) (.inr (by omega)) V0
  have V0 := fv_call (d := top + 18446744073709551568#64) hlim htl hret5_14 rfl (by omega) (.inr (by omega)) V0
  have V1 := fv_call (d := top + 18446744073709551520#64) hlim htl hret3_14 rfl (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V1
  have V1 := fv_call (d := top + 18446744073709551544#64) hlim htl hret4_14 rfl (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V1
  have V1 := fv_call (d := top + 18446744073709551568#64) hlim htl hret5_14 rfl (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V1
  have V2 := fv_call (d := top + 18446744073709551544#64) hlim htl hret4_14 rfl (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V2
  have V2 := fv_call (d := top + 18446744073709551568#64) hlim htl hret5_14 rfl (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V2
  have V3 := fv_call (d := top + 18446744073709551568#64) hlim htl hret5_14 rfl (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V3
  refine h44 _ _ _ (env.next M) rfl r8 ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ M5 F5 ?_ ?_ ?_ G0 G1 G2 G3
    G4 ?_ ?_ ?_ ?_ ?_ fl5' ?_ ?_
  all_goals rw [Tactic.rf_get_x9]
  exacts [b1, b2, by omega, A0.mono (by omega), A1.mono (by omega), A2.mono (by omega), A3.mono (by omega),
    A4.mono (by omega), by omega, ⟨V0, V1, V2, V3, V4⟩]

/-! ## The entry and `state_step` -/

/-- `state_step`'s functional and total preconditions at `{}`, sealed so that the executor leaves them as one goal. -/
@[irreducible] def SSPreF (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  StateStepF.PreF env {} regs m ∧ StateStepT.PreT env regs m

/-- `state_step`'s functional and footprint postconditions at `{}`, sealed so that the executor keeps them as one
    hypothesis. -/
@[irreducible] def SSPostF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  StateStepF.PostF env {} regs m r' m' ∧ StateStepFootT.PostF env regs m r' m'

theorem ss_specF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : StateStepF.SpecF env p i need)
    (h' : StateStepFootT.SpecF env p i need) :
    HoldsT env p i need (SSPreF env) (SSPostF env) PairT.OutT AbortStop := by
  unfold SSPreF SSPostF; exact (h {}).and_both h'

/-- **The entry's `Flushes::default()`** holds `{}`, and `state_step`'s functional precondition. -/
theorem ent_flushes {m : MachineState} {top ret : Word} {regs : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (hSS : ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551440#64 → R' .x10 = top + 18446744073709551448#64 →
      FlushesSetT.SSPre env R' (ent m top ret regs)) :
    ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551440#64 → R' .x10 = top + 18446744073709551448#64 →
      SSPreF env R' (ent m top ret regs) := by
  intro R' r2 r10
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
  have h0 := hSS R' r2 r10
  unfold FlushesSetT.SSPre at h0
  unfold SSPreF StateStepF.PreF
  refine ⟨⟨h0, ?_⟩, h0⟩
  rw [r10]
  refine flushesIn_default ?_ ?_
  · rw [show top + 18446744073709551448#64 + 16#64 = top + 18446744073709551464#64 from by rw [BitVec.add_assoc]; rfl]
    unfold ent; (repeat rw [get_ne (by omega)]); rw [MachineState.getMem_setMem_eq]
  · rw [show top + 18446744073709551448#64 + 40#64 = top + 18446744073709551488#64 from by rw [BitVec.add_assoc]; rfl]
    unfold ent; rw [MachineState.getMem_setMem_eq]

set_option rv_sym.heap true in
/-- **`flushes_set` returns `Model.flushesSetRust`**, total, with 176 bytes of stack beyond its callees'. -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hd : DataRef.InData env [(L.d_c16_fd223b85, d_c16_fd223b85_words)])
    (hck : env.heapEnd.toNat ≤ (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo).toNat ∧
      (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo).toNat + 16 ≤ env.nextAddr.toNat)
    {need needS needA needC needB needP needM : Nat} (hnS : 176 + needS ≤ need) (hnA : 176 + needA ≤ need)
    (hnK : 176 + Constant.need ≤ need) (hnC : 176 + needC ≤ need) (hnB : 176 + needB ≤ need)
    (hnP : 176 + needP ≤ need) (hnM : 176 + needM ≤ need)
    (hss : StateStepF.SpecF env p L.stateStep.idx needS) (hssF : StateStepFootT.SpecF env p L.stateStep.idx needS)
    (halloc : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    (hbc : BytecodeF.SpecF env p L.bytecode.idx needB) (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hmc : MemoryColsF.SpecF env p L.memoryCols.idx needM) (hmcF : MemoryColsFootT.SpecF env p L.memoryCols.idx needM)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx 0) : SpecF env p i need := by
  have hss' := ss_specF hss hssF
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    halloc.mono_stop fun _ _ _ _ _ h => h.1
  have hbc' := bc_specF hbc
  have hmc' := mc_specF hmc hmcF
  have hdw := hd.words (List.mem_singleton_self _)
  rv_autoT hp stop [39] with [hL, hnS, hnA] using [hss', hal', hpanic]
  all_goals
    have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
    have hP : PreT env regs m := ⟨⟨hpre_6, hpre_7⟩, hpre_8⟩
    obtain ⟨M0, F0, SS⟩ := ent_ok (ret := ret) (regs := regs) hpre_10 hpre_9 hlim hpre_4 hpre_5
  · exact ent_flushes hpre_10 hlim SS _ rfl rfl
  · unfold SSPostF StateStepF.PostF StateStepFootT.PostF at hret1_16
    obtain ⟨⟨-, hv⟩, ⟨hS1, -⟩, hg⟩ := hret1_16
    obtain ⟨M1, F1⟩ := fstep hpre_10 hlim M0 F0 hret1_14 rfl hret1_17 hret1_15 hS1 hg
    have fl1' := FlushesInBuild.FlIn.of (env := env) (a := top + 18446744073709551448#64) hv F1.1.1 F1.1.2.1
    obtain ⟨M2, F2⟩ := alloc_step hpre_10 hpre_9 hlim M1 F1 hret2_14 hret2_19 hret2_15
    have fl2' : FlIn env (env.next m1).toNat m2 (top + 18446744073709551448#64) fl0 := by
      have hlay := env.layout
      obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
      exact fl1'.keep (fun x hx => keep_call hret2_14 (by omega) (.inr hx) id)
        fun b l1 l2 => keep_call hret2_14 (by omega) (.inl (by omega)) id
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
    have h84 := p84F hp hL hnM hmc' hcw.1 hcw.2 hdw hck hk hstop hpre_3 hpre_10 hpre_9 hP hpre_2
    have h44 := p44F hp hL hnB hnP hbc' hprod hstop hpre_3 hpre_10 hpre_9 hP hpre_2 h84
    refine p19F hp hL hnK hnC hconst hcol hstop hpre_3 hpre_10 hpre_9 hP hpre_2 h44 _ _ _ rfl rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ M2 F2 hret2_16 hret2_17 ?_ fl2'
    rw [Tactic.rf_get_x10, ← hret2_18]; rfl

end Rv64mc.Proof.Layout.FlushesSetF

/-- info: 'Rv64mc.Proof.Layout.FlushesSetF.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesSetF.totalF
