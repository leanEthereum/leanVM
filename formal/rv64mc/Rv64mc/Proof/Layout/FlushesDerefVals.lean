/-
  Rv64mc.Proof.Layout.FlushesDerefVals

  What `flushes_deref`'s functional proof carries over its 480-byte frame (`FlushesDerefBaseT`: `self` at
  `top - 432`, the two sums at `top - 480` and `top - 456`, the operands' slots at `top - 264` to `top - 192`). The
  sums' values (`SV`) are kept from `Flushes::default()` to `memory` by every call that writes neither their headers
  nor the heap below `NEXT` at `Flushes::default()` (`keepH`, `SV.keep`). The `Flushes`' value is kept by a builder
  into a slot (`fl_call`, `fl_keepP`), an operand's by a builder into another slot (`fv_call`). The five operands are
  copied into the block as `bytecode`'s slice (`cpb_vals`), `memory`'s functional contract is sealed for the
  executor (`MPreF`, `mem_preF`), and the result is moved to `sret` (`fin_flushes`).

  ## Main definitions

  * `SV`, `DVals5`, `MPreF`, `MPostF`

  ## Main results

  * `keepH`, `SV.keep`, `pout`, `tout`, `fl_call`, `fl_keepP`, `fv_call`, `sv_fl`, `sv_b`, `sv_alloc`, `cpb_vals`,
    `mem_specF`, `mPostF_elim`, `mem_preF`, `fin_flushes`
-/

import Rv64mc.Proof.Layout.FlushesDerefTailT
import Rv64mc.Proof.Layout.FlushesBuildF
import Rv64mc.Proof.Layout.MemoryF

namespace Rv64mc.Proof.Layout.FlushesDerefVals

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.FlushesBuildT (FInv)
open Rv64mc.Proof.Layout.FormInKeep (KeepsIn formIn_move)
open Rv64mc.Proof.Layout.AddScaledVals (formIn_mono)
open Rv64mc.Proof.Layout.LayoutLimbF (formIn_lo)
open Rv64mc.Proof.Layout.ConcatFormF (SliceV)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Layout.StateDerivedF (flushesIn_keep)
open Rv64mc.Proof.Layout.FlushesInBuild (FlIn keep_call formIn_call formIn_keep' flushesIn_move)
open Rv64mc.Proof.Layout.FlushesBuildF (BCPreF hw3)
open Rv64mc.Proof.Layout.FlushesDerefBaseT (PreT cs self_nat cpo)
open Rv64mc.Proof.Layout.FlushesDerefTailT (cpb fnat cpb_keep cpbA cpbB cpbC cpbD cpbH)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-! ## The sums' values -/

/-- **The two sums' values** at `top - 480` and `top - 456`, their buffers below `n`. -/
def SV (top n : Word) (M : MachineState) (s0 s1 : Form) : Prop :=
  FormIn 0#64 n M (top + 18446744073709551136#64) s0 ∧ FormIn 0#64 n M (top + 18446744073709551160#64) s1

/-- **A call from the stack pointer keeps the sums' headers and the heap below `n`** when it writes neither. -/
theorem keepH {M M2 : MachineState} {top n : Word} {out : Word → Prop}
    (hf : env.Frame (top + 18446744073709551136#64) out M M2) (hlim : env.stackLimit.toNat + 480 ≤ top.toNat)
    (hn : n.toNat ≤ (env.next M).toNat)
    (ho : ∀ x, out x → top.toNat - 432 ≤ x.toNat ∨ (n.toNat ≤ x.toNat ∧ x.toNat < top.toNat - 480)) :
    ∀ x : Word, (top.toNat - 480 ≤ x.toNat ∧ x.toNat < top.toNat - 432) ∨ x.toNat < n.toNat →
      M2.getMem x = M.getMem x := by
  have hlay := env.layout
  obtain ⟨-, q480⟩ := self_nat (top := top) (by omega)
  have x2 := hf.2.1
  have n2 := hf.1
  intro x hx
  exact keep_call hf (by omega) (by rcases hx with h | h <;> omega) fun h => by
    have := ho x h; rcases hx with h' | h' <;> omega

theorem SV.keep {M M' : MachineState} {top n : Word} {s0 s1 : Form} (h : SV top n M s0 s1)
    (ht : 480 ≤ top.toNat)
    (hk : ∀ x : Word, (top.toNat - 480 ≤ x.toNat ∧ x.toNat < top.toNat - 432) ∨ x.toNat < n.toNat →
      M'.getMem x = M.getMem x) : SV top n M' s0 s1 := by
  obtain ⟨-, q480⟩ := self_nat (top := top) ht
  have q456 := top_sub (top := top) (c := 18446744073709551160#64) (k := 456) rfl (by omega)
  have hlt := top.isLt
  exact ⟨formIn_keep' h.1 (by omega) (fun x l1 l2 => hk x (.inl ⟨by omega, by omega⟩)) fun b _ l2 => hk b (.inr l2),
    formIn_keep' h.2 (by omega) (fun x l1 l2 => hk x (.inl ⟨by omega, by omega⟩)) fun b _ l2 => hk b (.inr l2)⟩

/-- What a `Flushes` step on `self` writes: `self`, or a spare slot at or above `NEXT` in `m0`. -/
theorem pout {m0 M : MachineState} {top x : Word} {R' : Reg → Word} {N : Nat} (ht : 480 ≤ top.toNat)
    (r10 : R' .x10 = top + 18446744073709551184#64) (hF : FInv env m0 (top + 18446744073709551184#64) N M)
    (h : PairT.OutT R' M x) : top.toNat - 432 ≤ x.toNat ∨ ((env.next m0).toNat ≤ x.toNat ∧ x.toNat < N) := by
  obtain ⟨q432, -⟩ := self_nat (top := top) ht
  unfold PairT.OutT at h
  rw [r10] at h
  rcases h with h | h
  · unfold InRange at h; omega
  · exact .inr (hF.slot h)

/-- What a builder into `d` writes: its slot. -/
theorem tout {M : MachineState} {d : Word} {R' : Reg → Word} (r10 : R' .x10 = d) :
    ∀ x, Term.Out R' M x → d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + 24 := by
  intro x h
  unfold Term.Out InRange at h; rw [r10] at h; simp only [Layouts.Form.byteSize] at h; exact h

/-! ## The `Flushes`' and the operands' values across a builder -/

/-- **`FlIn` kept by a builder into `d`**, a frame slot at or above `top - 264` or a word in `[N, NEXT)`. -/
theorem fl_call {M M2 : MachineState} {top d : Word} {R' : Reg → Word} {fl : Flushes} {N : Nat}
    (hlim : env.stackLimit.toNat + 480 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551136#64) (Term.Out R' M) M M2) (r10 : R' .x10 = d)
    (hd : top.toNat - 264 ≤ d.toNat ∨ (N ≤ d.toNat ∧ d.toNat + 24 ≤ (env.next M).toNat))
    (hN : N ≤ (env.next M).toNat)
    (hv : FlIn env N M (top + 18446744073709551184#64) fl) : FlIn env N M2 (top + 18446744073709551184#64) fl := by
  have hlay := env.layout
  obtain ⟨q432, q480⟩ := self_nat (top := top) (by omega)
  have x2 := hf.2.1
  have n2 := hf.1
  refine hv.keep (fun x hx => keep_call hf (by omega) (.inr (by omega)) fun h => ?_)
    fun b l1 l2 => keep_call hf (by omega) (.inl (by omega)) fun h => ?_
  · have := tout r10 _ h; rcases hd with hd | hd <;> omega
  · have := tout r10 _ h; rcases hd with hd | hd <;> omega

/-- **A `Flushes`' value kept by a builder into a frame slot `d`** at or above `top - 264`. -/
theorem fl_keepP {M M2 : MachineState} {top d : Word} {R' : Reg → Word} {fl : Flushes}
    (hlim : env.stackLimit.toNat + 480 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551136#64) (Term.Out R' M) M M2) (r10 : R' .x10 = d)
    (hd : top.toNat - 264 ≤ d.toNat) (hF : FlushesFormT env M (top + 18446744073709551184#64))
    (hv : FlushesIn env M (top + 18446744073709551184#64) fl) :
    FlushesIn env M2 (top + 18446744073709551184#64) fl := by
  have hlay := env.layout
  obtain ⟨q432, q480⟩ := self_nat (top := top) (by omega)
  have x2 := hf.2.1
  exact flushesIn_keep hF.1 hF.2.1 hv hf.1
    (fun x hx => keep_call hf (by omega) (.inr hx) fun h => by have := tout r10 _ h; have := hf.1; omega)
    fun b l1 l2 => keep_call hf (by omega) (.inl (by omega)) fun h => by have := tout r10 _ h; omega

/-- **A `Form`'s value kept by a builder into a frame slot `d`**: its header apart from `d`'s, in the frame or below
    `NEXT`. -/
theorem fv_call {M M2 : MachineState} {top d b lo : Word} {out : Word → Prop} {f : Form}
    (hlim : env.stackLimit.toNat + 480 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000)
    (hf : env.Frame (top + 18446744073709551136#64) out M M2)
    (ho : ∀ x, out x → d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + 24)
    (hd : top.toNat - 480 ≤ d.toNat)
    (hb : (top.toNat - 480 ≤ b.toNat ∧ b.toNat + 24 ≤ top.toNat ∧ (b.toNat + 24 ≤ d.toNat ∨ d.toNat + 24 ≤ b.toNat)) ∨
      b.toNat + 24 ≤ (env.next M).toNat)
    (h : FormIn lo (env.next M) M b f) : FormIn lo (env.next M2) M2 b f := by
  have hlay := env.layout
  obtain ⟨q432, q480⟩ := self_nat (top := top) (by omega)
  have x2 := hf.2.1
  have n2 := hf.1
  refine formIn_call h hf (by omega) (by rcases hb with hb | hb <;> omega) (by rcases hb with hb | hb <;> omega)
    (fun x l1 l2 h => ?_) fun x l1 l2 h => by have := ho x h; omega
  have := ho x h
  rcases hb with hb | hb <;> omega

/-- **The sums' values kept by a `Flushes` step on `self`.** -/
theorem sv_fl {m0 M M1 : MachineState} {top : Word} {R' : Reg → Word} {N : Nat} {s0 s1 : Form}
    (hlim : env.stackLimit.toNat + 480 ≤ top.toNat) (hx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hf : env.Frame (top + 18446744073709551136#64) (PairT.OutT R' M) M M1)
    (r10 : R' .x10 = top + 18446744073709551184#64) (hF : FInv env m0 (top + 18446744073709551184#64) N M)
    (h : SV top (env.next m0) M s0 s1) : SV top (env.next m0) M1 s0 s1 := by
  have hlay := env.layout
  have hN := hF.2.2
  obtain ⟨-, q480⟩ := self_nat (top := top) (by omega)
  exact h.keep (by omega) (keepH hf hlim (by omega) fun x hx' => by
    rcases pout (by omega) r10 hF hx' with h' | h'
    · exact .inl h'
    · exact .inr ⟨h'.1, by omega⟩)

/-- **The sums' values kept by a builder into `d`**, a frame slot at or above `top - 432` or a word at or above
    `n`. -/
theorem sv_b {M M2 : MachineState} {top n d : Word} {R' : Reg → Word} {s0 s1 : Form}
    (hlim : env.stackLimit.toNat + 480 ≤ top.toNat) (hn : n.toNat ≤ (env.next M).toNat)
    (hf : env.Frame (top + 18446744073709551136#64) (Term.Out R' M) M M2) (r10 : R' .x10 = d)
    (hd : top.toNat - 432 ≤ d.toNat ∨ (n.toNat ≤ d.toNat ∧ d.toNat + 24 ≤ (env.next M).toNat))
    (h : SV top n M s0 s1) : SV top n M2 s0 s1 := by
  have hlay := env.layout
  have x2 := hf.2.1
  have n2 := hf.1
  obtain ⟨-, q480⟩ := self_nat (top := top) (by omega)
  exact h.keep (by omega) (keepH hf hlim hn fun x hx' => by
    have := tout r10 _ hx'; rcases hd with hd | hd <;> omega)

/-- **The sums' values kept by `alloc`.** -/
theorem sv_alloc {M M2 : MachineState} {top n : Word} {s0 s1 : Form}
    (hlim : env.stackLimit.toNat + 480 ≤ top.toNat) (hn : n.toNat ≤ (env.next M).toNat)
    (hf : env.Frame (top + 18446744073709551136#64) (fun _ => False) M M2) (h : SV top n M s0 s1) :
    SV top n M2 s0 s1 :=
  h.keep (by omega) (keepH hf hlim hn fun _ h => h.elim)

/-! ## The block and `bytecode` -/

/-- The five operands' values `f0` (in the block `B`) to `f4` (in the frame), their buffers in `[lo, NEXT)`. -/
def DVals5 (env : Env) (M : MachineState) (B top lo : Word) (f0 f1 f2 f3 f4 : Form) : Prop :=
  FormIn lo (env.next M) M B f0 ∧ FormIn lo (env.next M) M (top + 18446744073709551352#64) f1 ∧
    FormIn lo (env.next M) M (top + 18446744073709551376#64) f2 ∧
    FormIn lo (env.next M) M (top + 18446744073709551400#64) f3 ∧
    FormIn lo (env.next M) M (top + 18446744073709551424#64) f4

/-- **After the copy into the block**: `self` holds `fl` and the block the five operands, `bytecode`'s functional
    precondition. -/
theorem cpb_vals {m m0 M : MachineState} {top ret B lo v : Word} {regs : Reg → Word} {N : Nat} {fl : Flushes}
    {f0 f1 f2 f3 f4 : Form} (hv5 : v = 5#64)
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 480 ≤ top.toNat)
    (hM : MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M)
    (hF : FInv env m0 (top + 18446744073709551184#64) N M)
    (b1 : N ≤ B.toNat) (b3 : B.toNat + 120 ≤ (env.next M).toNat) (hlo : B.toNat + 120 ≤ lo.toNat)
    (hfl : FlIn env N M (top + 18446744073709551184#64) fl) (hV : DVals5 env M B top lo f0 f1 f2 f3 f4)
    (hBC : ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551136#64 → R' .x10 = top + 18446744073709551184#64 →
      R' .x13 = top + 18446744073709551400#64 → FlushesSetT.BCPre env R' (cpb M B top v)) :
    ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551136#64 → R' .x10 = top + 18446744073709551184#64 →
      R' .x13 = top + 18446744073709551400#64 → BCPreF env fl [f0, f1, f2, f3, f4] R' (cpb M B top v) := by
  intro R' r2 r10 r13
  have hlay := env.layout
  have htl := hW.top_le
  have hx := hM.1.2.1
  have hFN := hF.2.2
  have hBE : B.toNat + 120 ≤ env.heapEnd.toNat := by omega
  have hB120 : B.toNat + 120 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
  obtain ⟨q432, q480⟩ := self_nat (top := top) (by omega)
  obtain ⟨t264, t256, t248, t240, t232, t224, t216, t208, t200, t192, t184, t176⟩ := fnat (top := top) (by omega)
  have kp : ∀ x : Word, ¬ ((B.toNat + 24 ≤ x.toNat ∧ x.toNat < B.toNat + 120) ∨
      (top.toNat - 216 ≤ x.toNat ∧ x.toNat < top.toNat - 192)) → (cpb M B top v).getMem x = M.getMem x :=
    fun x hx' => cpb_keep hB120 (by omega) hx'
  have hn : env.next (cpb M B top v) = env.next M := kp _ (by omega)
  have hK : KeepsIn M (cpb M B top v) lo (env.next M) := fun x l1 l2 => kp x (by omega)
  have h0 := hBC R' r2 r10 r13
  unfold FlushesSetT.BCPre at h0
  unfold BCPreF BytecodeF.PreF
  refine ⟨h0, ?_, ?_⟩
  · rw [r10]
    exact (hfl.keep (fun x hx' => kp x (by omega)) fun b l1 l2 => kp b (by omega)).get (by rw [hn]; exact hFN.2)
  rw [r13, show top + 18446744073709551400#64 + 8#64 = top + 18446744073709551408#64 from by
    rw [BitVec.add_assoc]; rfl, show top + 18446744073709551400#64 + 16#64 = top + 18446744073709551416#64 from by
    rw [BitVec.add_assoc]; rfl]
  obtain ⟨-, w8, w16⟩ := cpbH (M := M) (v := v) hBE hlim htl
  rw [w8, w16]
  have e : ∀ c k : Word, B + c + k = B + (c + k) := fun c k => BitVec.add_assoc ..
  have et : ∀ c k : Word, top + c + k = top + (c + k) := fun c k => BitVec.add_assoc ..
  have fin : ∀ (a : Word) (f : Form), FormIn lo (env.next M) (cpb M B top v) a f →
      FormIn 0#64 (env.next (cpb M B top v)) (cpb M B top v) a f := fun a f h => by
    rw [hn]; exact formIn_lo h (by simp)
  obtain ⟨v0, v1, v2, v3, v4⟩ := hV
  refine ⟨by rw [hv5]; rfl, by simp only [List.length_cons, List.length_nil]; omega, fun k hk => ?_⟩
  simp only [List.length_cons, List.length_nil] at hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · rw [show B + BitVec.ofNat 64 (24 * 0) = B from BitVec.add_zero B]
    exact fin _ _ (formIn_keep' v0 (by omega) (fun x l1 l2 => kp x (by omega)) hK)
  · obtain ⟨u0, u8, u16⟩ := cpbA (M := M) (v := v) hBE hlim htl
    refine fin _ _ (formIn_move v1 (hw3 u0 ?_ ?_) hK)
    · rw [e, et]; exact u8
    · rw [e, et]; exact u16
  · obtain ⟨u0, u8, u16⟩ := cpbB (M := M) (v := v) hBE hlim htl
    refine fin _ _ (formIn_move v2 (hw3 u0 ?_ ?_) hK)
    · rw [e, et]; exact u8
    · rw [e, et]; exact u16
  · obtain ⟨u0, u8, u16⟩ := cpbC (M := M) (v := v) hBE hlim htl
    refine fin _ _ (formIn_move v3 (hw3 u0 ?_ ?_) hK)
    · rw [e, et]; exact u8
    · rw [e, et]; exact u16
  · obtain ⟨u0, u8, u16⟩ := cpbD (M := M) (v := v) hBE hlim htl
    refine fin _ _ (formIn_move v4 (hw3 u0 ?_ ?_) hK)
    · rw [e, et]; exact u8
    · rw [e, et]; exact u16

/-! ## `memory` -/

/-- `memory`'s functional and total preconditions, sealed so that the executor leaves them as one goal. -/
@[irreducible] def MPreF (env : Env) (fl : Flushes) (addr : Form) (c : Nat) (vals : List Form) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  MemoryF.PreF env fl addr c vals regs m ∧ MemoryT.PreT env regs m

/-- `memory`'s functional and footprint postconditions, sealed so that the executor keeps them as one hypothesis. -/
@[irreducible] def MPostF (env : Env) (fl : Flushes) (addr : Form) (vals : List Form) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  MemoryF.PostF env fl addr vals regs m r' m' ∧ MemoryFootT.PostF env regs m r' m'

theorem mem_specF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : MemoryF.SpecF env p i need)
    (h' : MemoryFootT.SpecF env p i need) (fl : Flushes) (addr : Form) (c : Nat) (vals : List Form) :
    HoldsT env p i need (MPreF env fl addr c vals) (MPostF env fl addr vals) PairT.OutT AbortStop := by
  unfold MPreF MPostF; exact (h fl addr c vals).and_both h'

theorem mPostF_elim {fl : Flushes} {addr : Form} {vals : List Form} {regs r' : Reg → Word} {m m' : MachineState}
    (h : MPostF env fl addr vals regs m r' m') :
    FlushesIn env m' (regs .x10) (Model.FlushesRust.memory fl addr (regs .x12).toNat vals) ∧
      FlushesFormT env m' (regs .x10) ∧ PairFootT.Grows env m m' (regs .x10) := by
  unfold MPostF MemoryF.PostF MemoryFootT.PostF at h
  exact ⟨h.1.2, h.2.1.1, h.2.2⟩

/-- **`memory`'s functional precondition** at the call: `self` holding `fl`, the product at `top - 192` holding
    `addr`, the two sums at `top - 480` their values. -/
theorem mem_preF {M : MachineState} {top n : Word} {R' : Reg → Word} {fl : Flushes} {addr s0 s1 : Form} {c : Nat}
    (ht : 480 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000) (h0 : MemoryT.PreT env R' M)
    (hv : FlushesIn env M (top + 18446744073709551184#64) fl)
    (hA : FormIn 0#64 (env.next M) M (top + 18446744073709551424#64) addr) (hS : SV top n M s0 s1)
    (hn : n.toNat ≤ (env.next M).toNat)
    (r10 : R' .x10 = top + 18446744073709551184#64) (r11 : R' .x11 = top + 18446744073709551424#64)
    (r12 : (R' .x12).toNat = c) (r13 : R' .x13 = top + 18446744073709551136#64) :
    MPreF env fl addr c [s0, s1] R' M := by
  obtain ⟨-, q480⟩ := self_nat (top := top) ht
  unfold MPreF MemoryF.PreF
  refine ⟨⟨h0, by rw [r10]; exact hv, by rw [r11]; exact hA, r12, ?_⟩, h0⟩
  rw [r13]
  refine ⟨rfl, by simp only [List.length_cons, List.length_nil]; omega, fun k hk => ?_⟩
  simp only [List.length_cons, List.length_nil] at hk
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · rw [show top + 18446744073709551136#64 + BitVec.ofNat 64 (24 * 0) = top + 18446744073709551136#64 from
      BitVec.add_zero _]
    exact formIn_mono hS.1 hn
  · rw [show top + 18446744073709551136#64 + BitVec.ofNat 64 (24 * 1) = top + 18446744073709551160#64 from by
      rw [BitVec.add_assoc]; rfl]
    exact formIn_mono hS.2 hn

/-! ## The return -/

/-- **The return's value**: `self` copied to `sret` holds what `self` held. -/
theorem fin_flushes {m m0 M : MachineState} {top ret : Word} {regs : Reg → Word} {N : Nat} {fl : Flushes}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 480 ≤ top.toNat) (hpre : PreT env regs m)
    (h2 : regs .x2 = top)
    (hM : MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M)
    (hF : FInv env m0 (top + 18446744073709551184#64) N M)
    (hv : FlushesIn env M (top + 18446744073709551184#64) fl) :
    FlushesIn env (cpo M (regs .x10) top) (regs .x10) fl := by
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
  refine flushesIn_move hF.1.1 hF.1.2.1 hv (by rw [hn]) (fun x hx => gM x (.inl (by have := hM1.2.1; omega)))
    ?_ ?_ ?_ ?_ ?_ ?_
  · unfold cpo; repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])
  · rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl
  · rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl
  · rw [e]; unfold cpo; rw [MachineState.getMem_setMem_eq]; rfl
  · rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl
  · rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl

end Rv64mc.Proof.Layout.FlushesDerefVals
