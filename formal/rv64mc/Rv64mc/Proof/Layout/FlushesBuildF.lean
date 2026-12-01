/-
  Rv64mc.Proof.Layout.FlushesBuildF

  What the `flushes_*` builders' functional proofs share, over `flushes_set`'s frame (176 bytes, `self` at
  `top - 168`, the slots at `top - 120` to `top - 48`, `FlushesSetT`'s lemmas): a `Flushes`' value kept by a builder
  into a slot (`fl_keepP`, `fl_call`), a `Form`'s (`fv_call`); the five operands copied into the block as
  `bytecode`'s slice (`cpb_vals`); `bytecode`'s and `memory_cols`' functional contracts sealed for the executor
  (`BCPreF`, `MCPreF`, `mc_preF`); the result moved to `sret` (`fin_flushes`).

  ## Main definitions

  * `Vals5`, `BCPreF`, `BCPostF`, `MCPreF`, `MCPostF`

  ## Main results

  * `fl_keepP`, `fl_call`, `fv_call`, `hw3`, `cpb_vals`, `mc_specF`, `mcPostF_elim`, `mc_preF`, `fin_flushes`
-/

import Rv64mc.Proof.Layout.FlushesSetT
import Rv64mc.Proof.Layout.FlushesInBuild
import Rv64mc.Proof.Layout.BytecodeF
import Rv64mc.Proof.Layout.MemoryColsF

namespace Rv64mc.Proof.Layout.FlushesBuildF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.FlushesBuildT (FInv)
open Rv64mc.Proof.Layout.FormInKeep (KeepsIn formIn_move)
open Rv64mc.Proof.Layout.LayoutLimbF (formIn_lo)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne)
open Rv64mc.Proof.Layout.StateDerivedF (flushesIn_keep)
open Rv64mc.Proof.Layout.FlushesInBuild (FlIn keep_call formIn_call formIn_keep' flushesIn_move)
open Rv64mc.Proof.Layout.FlushesSetT (PreT cs self_nat cpo cpb fnat cpb_keep cpbA cpbB cpbC cpbD cpbH)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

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

/-- The five operands' values `f0` (in the block `B`) to `f4` (in the frame), their buffers in `[lo, NEXT)`. -/
def Vals5 (env : Env) (M : MachineState) (B top lo : Word) (f0 f1 f2 f3 f4 : Form) : Prop :=
  FormIn lo (env.next M) M B f0 ∧ FormIn lo (env.next M) M (top + 18446744073709551496#64) f1 ∧
    FormIn lo (env.next M) M (top + 18446744073709551520#64) f2 ∧
    FormIn lo (env.next M) M (top + 18446744073709551544#64) f3 ∧
    FormIn lo (env.next M) M (top + 18446744073709551568#64) f4

/-- `bytecode`'s functional precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def BCPreF (env : Env) (fl : Flushes) (ops : List Form) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  BytecodeF.PreF env fl ops regs m

/-- `bytecode`'s functional postcondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def BCPostF (env : Env) (fl : Flushes) (ops : List Form) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  BytecodeF.PostF env fl ops regs m r' m'

theorem bc_specF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : BytecodeF.SpecF env p i need) (fl : Flushes)
    (ops : List Form) : HoldsT env p i need (BCPreF env fl ops) (BCPostF env fl ops) PairT.OutT AbortStop := by
  unfold BCPreF BCPostF; exact h fl ops

/-- A header's three words read through a copy. -/
theorem hw3 {M M' : MachineState} {a a' : Word} (h0 : M'.getMem a' = M.getMem a)
    (h8 : M'.getMem (a' + 8#64) = M.getMem (a + 8#64)) (h16 : M'.getMem (a' + 16#64) = M.getMem (a + 16#64)) :
    ∀ j, j < 3 → M'.getMem (a' + BitVec.ofNat 64 (8 * j)) = M.getMem (a + BitVec.ofNat 64 (8 * j)) := by
  intro j hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · simpa using h0
  · exact h8
  · exact h16

/-- **After the copy into the block**: `self` holds `fl` and the block the five operands, `bytecode`'s functional
    precondition. -/
theorem cpb_vals {m M : MachineState} {top ret B lo : Word} {regs : Reg → Word} {N : Nat} {fl : Flushes}
    {f0 f1 f2 f3 f4 : Form}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (hM : MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M) (hF : FInv env m (top + 18446744073709551448#64) N M)
    (b1 : N ≤ B.toNat) (b3 : B.toNat + 120 ≤ (env.next M).toNat) (hlo : B.toNat + 120 ≤ lo.toNat)
    (hfl : FlIn env N M (top + 18446744073709551448#64) fl) (hV : Vals5 env M B top lo f0 f1 f2 f3 f4)
    (hBC : ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551440#64 → R' .x10 = top + 18446744073709551448#64 →
      R' .x13 = top + 18446744073709551544#64 → FlushesSetT.BCPre env R' (cpb M B top)) :
    ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551440#64 → R' .x10 = top + 18446744073709551448#64 →
      R' .x13 = top + 18446744073709551544#64 → BCPreF env fl [f0, f1, f2, f3, f4] R' (cpb M B top) := by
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
  refine ⟨rfl, by simp only [List.length_cons, List.length_nil]; omega, fun k hk => ?_⟩
  simp only [List.length_cons, List.length_nil] at hk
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

/-- `memory_cols`' functional and total preconditions, sealed so that the executor leaves them as one goal. -/
@[irreducible] def MCPreF (env : Env) (fl : Flushes) (addr : Form) (c : Nat) (cols : List Word) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  MemoryColsF.PreF env fl addr c cols regs m ∧ MemoryColsT.PreT env regs m

/-- `memory_cols`' functional and footprint postconditions, sealed so that the executor keeps them as one
    hypothesis. -/
@[irreducible] def MCPostF (env : Env) (fl : Flushes) (addr : Form) (cols : List Word) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  MemoryColsF.PostF env fl addr cols regs m r' m' ∧ MemoryColsFootT.PostF env regs m r' m'

theorem mc_specF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : MemoryColsF.SpecF env p i need)
    (h' : MemoryColsFootT.SpecF env p i need) (fl : Flushes) (addr : Form) (c : Nat) (cols : List Word) :
    HoldsT env p i need (MCPreF env fl addr c cols) (MCPostF env fl addr cols) PairT.OutT AbortStop := by
  unfold MCPreF MCPostF; exact (h fl addr c cols).and_both h'

theorem mcPostF_elim {fl : Flushes} {addr : Form} {cols : List Word} {regs r' : Reg → Word} {m m' : MachineState}
    (h : MCPostF env fl addr cols regs m r' m') :
    FlushesIn env m' (regs .x10) (Model.FlushesRust.memoryCols fl addr (regs .x12).toNat (cols.map BitVec.toNat)) ∧
      FlushesFormT env m' (regs .x10) ∧ PairFootT.Grows env m m' (regs .x10) := by
  unfold MCPostF MemoryColsF.PostF MemoryColsFootT.PostF at h
  exact ⟨h.1.2, h.2.1.1, h.2.2⟩

/-- **`memory_cols`' functional precondition** from its total one: `self` holding `fl`, `address` holding `addr`,
    `columns` a static array's words, between the heap's end and `NEXT`'s word. -/
theorem mc_preF {M : MachineState} {R' : Reg → Word} {a b : Word} {fl : Flushes} {addr : Form} {c : Nat}
    {cols : List Word} {D : DataRef} (h0 : MemoryColsT.PreT env R' M) (hdw : DataRef.Words env D cols)
    (hcl : (D.hi + D.lo).toNat + 8 * cols.length < 2 ^ 64)
    (hck : env.heapEnd.toNat ≤ (D.hi + D.lo).toNat ∧ (D.hi + D.lo).toNat + 8 * cols.length ≤ env.nextAddr.toNat)
    (hst : env.Static M) (hv : FlushesIn env M a fl) (hA : FormIn 0#64 (env.next M) M b addr)
    (r10 : R' .x10 = a) (r11 : R' .x11 = b) (r12 : (R' .x12).toNat = c) (r13 : R' .x13 = D.hi + D.lo)
    (r14 : (R' .x14).toNat = cols.length) :
    MCPreF env fl addr c cols R' M := by
  unfold MCPreF MemoryColsF.PreF
  refine ⟨⟨h0, by rw [r10]; exact hv, by rw [r11]; exact hA, r12, ?_, r14, ?_⟩, h0⟩
  · rw [r13]; exact ⟨hcl, fun k hk => hdw M hst k hk⟩
  · rw [r13]; exact .inr (.inr hck)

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

end Rv64mc.Proof.Layout.FlushesBuildF
