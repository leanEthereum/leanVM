/-
  Rv64mc.Proof.Layout.SpecExtendFormF

  `<Vec<Form> as SpecExtend<&Form, slice::Iter<Form>>>::spec_extend` clones its source: `SpecExtendFormT`'s total
  contract with the source's `Form`s `fs` in its precondition (`SrcIn`: `Spec.Layout.FormIn` in some `[lo, hi)`
  below `NEXT` and apart from the vector's spare slots) and the `n` new elements holding `fs` in its postcondition,
  each `FormIn [NEXT at entry, NEXT)` (`PostF`). The proof is `SpecExtendFormT.total`'s run, each part carrying the
  clones done (`SpecExtendFormVals.DoneF`) and, in the inner loop, the terms cloned (`TermsF`), with
  `<Vec<usize> as Clone>::clone`'s functional contract (`CloneUsizeF`) for the monomials.

  ## Main definitions

  * `SrcIn`, `PreF`, `PostF`, `SpecF`, `specW`, `ArgsF`, `OInvF`, `TInvF`, `IInvF`

  ## Main results

  * `totalF`
-/

import Rv64mc.Proof.Layout.SpecExtendFormT
import Rv64mc.Proof.Layout.SpecExtendFormVals
import Rv64mc.Proof.Runtime.CloneUsizeF

namespace Rv64mc.Proof.Layout.SpecExtendFormF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.ReserveT (ReserveSpecT)
open Rv64mc.Proof.Runtime.CloneUsizeF (CloneSpecF)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.CloneFormsT (Slots MemOk es slots_keep vecT_copy new_form TermsT.keep saved data_ok)
open Rv64mc.Proof.Layout.FormInKeep (KeepsIn)
open Rv64mc.Proof.Layout.SpecExtendFormT
open Rv64mc.Proof.Layout.SpecExtendFormVals
open Rv64mc.Gen.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend (Link tmpl d_c8_51ab739d_words)
open LeanVM.Protocol.Verifier (Form)
open LeanVM.Parameters (E)

/-- **The source's `Form`s `fs`**: one per element, each `FormIn [lo, hi)`, that region below `NEXT` and apart
    from the vector's spare slots. -/
def SrcIn (env : Env) (fs : List Form) (lo hi : Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  fs.length = cnt regs ∧ ElemsAt 24 (FormIn lo hi) m (regs .x11) fs ∧ hi.toNat ≤ (env.next m).toNat ∧
    (hi.toNat ≤ spareLo m (regs .x10) ∨ spareHi m (regs .x10) ≤ lo.toNat)

/-- `SrcIn` for some region, sealed for the executor. -/
@[irreducible] def SrcEx (env : Env) (fs : List Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∃ lo hi, SrcIn env fs lo hi regs m

theorem srcEx_elim {env : Env} {fs : List Form} {regs : Reg → Word} {m : MachineState} (h : SrcEx env fs regs m) :
    ∃ lo hi, SrcIn env fs lo hi regs m := by
  unfold SrcEx at h; exact h

/-- **The functional precondition**: `PreT`, the source holding `fs`. -/
def PreF (env : Env) (fs : List Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ SrcEx env fs regs m

/-- **The functional postcondition**: `PostT`, the new elements holding `fs`, in `[NEXT at entry, NEXT)`. -/
def PostF (env : Env) (fs : List Form) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  PostT env regs m r' m' ∧ ElemsAt 24 (FormIn (env.next m) (env.next m')) m'
    (vecPtr m (regs .x10) + BitVec.ofNat 64 (24 * (vecLen m (regs .x10)).toNat)) fs

/-- **The functional total contract of `Vec<Form>::spec_extend` from a slice.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fs, HoldsT env p i need (PreF env fs) (PostF env fs) OutT AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fs, HoldsW env p i need (PreF env fs) (PostF env fs) OutT

theorem ofF {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  fun fs => (h fs).holds_abort_code

/-! ## The entry's facts -/

/-- The entry's facts and the source's values. -/
def ArgsF (env : Env) (fs : List Form) (lo hi : Word) (m : MachineState) (top : Word) (regs : Reg → Word) : Prop :=
  Args env m top regs ∧ SrcIn env fs lo hi regs m

/-- The clones done, from the vector's old end, in `[NEXT at entry, H)`. -/
abbrev DF (env : Env) (fs : List Form) (m : MachineState) (regs : Reg → Word) (H : Word) (j : Nat)
    (M : MachineState) : Prop :=
  DoneF fs (env.next m) H (vecPtr m (regs .x10)) (vecLen m (regs .x10)).toNat j M

/-- **The source's region is kept** by a memory with `MemOk`. -/
theorem ArgsF.keep {env : Env} {fs : List Form} {lo hi : Word} {m M : MachineState} {top ret : Word}
    {regs : Reg → Word} (hA : ArgsF env fs lo hi m top regs) (hM : MemOk env m top ret regs (SlotOut regs m) M) :
    KeepsIn m M lo hi := fun b h1 h2 => by
  obtain ⟨hA0, -, -, hhi, hap⟩ := hA
  refine keepF hM.2.1 (by have := hA0.1; omega) (.inl (by omega)) fun hs => ?_
  obtain ⟨s1, s2⟩ := hs
  have hn : 0 < cnt regs := by omega
  have := hA0.buf hn
  unfold spareLo spareHi at *
  rcases hap with h | h <;> omega

/-- **The source's `Form` `j`.** -/
theorem ArgsF.src {env : Env} {fs : List Form} {lo hi : Word} {m : MachineState} {top : Word} {regs : Reg → Word}
    (hA : ArgsF env fs lo hi m top regs) {j : Nat} (hj : j < cnt regs) :
    ∃ f, fs[j]? = some f ∧ FormIn lo hi m (regs .x11 + BitVec.ofNat 64 (24 * j)) f := by
  obtain ⟨-, hl, hE, -⟩ := hA
  have hj' : j < fs.length := by omega
  exact ⟨fs[j], List.getElem?_eq_getElem hj', hE.2 j hj'⟩

/-! ## The return -/

/-- **The new elements' values at the return**: the clones kept by the length's store. -/
theorem exit_vals {env : Env} {fs : List Form} {lo hi : Word} {m M : MachineState} {top : Word} {regs : Reg → Word}
    {v : Word} (hA : ArgsF env fs lo hi m top regs) (hnm : (env.next m).toNat ≤ (env.next M).toNat)
    (hnM : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hd : DF env fs m regs (env.next M) (cnt regs) M) :
    ElemsAt 24 (FormIn (env.next m) (env.next (M.setMem (regs .x10 + 16#64) v))) (M.setMem (regs .x10 + 16#64) v)
      (vecPtr m (regs .x10) + BitVec.ofNat 64 (24 * (vecLen m (regs .x10)).toNat)) fs := by
  have hlay := env.layout
  obtain ⟨hA0, hl, -⟩ := hA
  obtain ⟨hhd1, hhd2⟩ := hA0.hdr
  have hstk := hA0.1
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have hn16 : regs .x10 + 16#64 ≠ env.nextAddr := fun e => by
    have := congrArg BitVec.toNat e; rw [e16] at this; omega
  have ne : ∀ b : Word, b.toNat < top.toNat → (M.setMem (regs .x10 + 16#64) v).getMem b = M.getMem b := fun b hb =>
    MachineState.getMem_setMem_ne fun e => by rw [e, e16] at hb; omega
  rw [Tactic.next_setMem hn16]
  rcases Nat.eq_zero_or_pos (cnt regs) with h0 | h0
  · have : fs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨by simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; exact BitVec.isLt _, fun k hk => absurd hk
      (by simp)⟩
  obtain ⟨b1, b2, -, b4⟩ := hA0.buf h0
  have hd' := doneF_keep (M' := M.setMem (regs .x10 + 16#64) v) hd (by omega) (fun b h1 h2 => ne b (by omega))
    (fun b h1 h2 => ne b (by omega))
  rw [← hl] at hd'
  exact elems_of_doneF hd' (by omega)

set_option rv_sym.heap true in
/-- **The return**, from instruction 206, the clones done: `SpecExtendFormT.exit` with the new elements' values. -/
theorem exitF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {fs : List Form} {lo hi : Word}
    (hk : ∀ r' m', HoldsT.post env (PostF env fs) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hA : ArgsF env fs lo hi m top regs) :
    ∀ R M, XRegs top regs R → (R .x21).toNat = (vecLen m (regs .x10)).toNat + cnt regs →
      MemOk env m top ret regs (SlotOut regs m) M →
      DoneT env M (vecPtr m (regs .x10)) (vecLen m (regs .x10)).toNat (cnt regs) (env.next m).toNat
        (env.next M).toNat →
      DF env fs m regs (env.next M) (cnt regs) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 206, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR h21 hM hdone hd
  have hlay := env.layout
  have hv := exit_vals (v := R .x21) hA hM.2.1.1 hM.2.1.2.1 hd
  obtain ⟨hPost, hF', hS'⟩ := exit_post (r := fun _ => 0#64) hA.1 h21 hM hdone
  have hv' : True → ElemsAt 24 (FormIn (env.next m) (env.next (M.setMem (regs .x10 + 16#64) (R .x21))))
      (M.setMem (regs .x10 + 16#64) (R .x21))
      (vecPtr m (regs .x10) + BitVec.ofNat 64 (24 * (vecLen m (regs .x10)).toNat)) fs := fun _ => hv
  clear hv hd
  obtain ⟨hstk, hW, h16, -⟩ := id hA.1
  obtain ⟨hhd1, hhd2⟩ := hA.1.hdr
  obtain ⟨hsl, -, -, hc0⟩ := hM
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13⟩ := hsl
  have := hW.nextAddr_ge
  have w16 : inWindow (regs .x10 + 16#64) 8 = true := by
    rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega
  clear hA
  rv_introT hR
  rv_symT hp with [_hL]
  exact ⟨⟨rfl, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13⟩, hF', hS', hPost, hv' trivial⟩

/-! ## The join -/

/-- **The clones done after the join's three stores** at `A = P + 24 (l + j)`: the new `Form` is `fs[j]`. -/
theorem join_vals {env : Env} {fs : List Form} {m M : MachineState} {top ret A c Q L Hw : Word} {regs : Reg → Word}
    {j : Nat} {f : Form} (hA : Args env m top regs) (hM : MemOk env m top ret regs (SlotOut regs m) M)
    (hAeq : A = vecPtr m (regs .x10) + BitVec.ofNat 64 (24 * ((vecLen m (regs .x10)).toNat + j)))
    (hj : j < cnt regs) (hmH : (env.next m).toNat ≤ Hw.toNat) (hH : Hw.toNat ≤ (env.next M).toNat)
    (hd : DF env fs m regs Hw j M) (hf : fs[j]? = some f) (hlen : L.toNat = f.terms.length)
    (hL : L.toNat * 40 < 2 ^ 63)
    (hnew : c.toNat = 0 ∧ L.toNat = 0 ∨ c = L ∧ Hw.toNat ≤ Q.toNat ∧ Q.toNat + 40 * L.toNat ≤ (env.next M).toNat ∧
      TermsF f (Q + BitVec.ofNat 64 (40 * L.toNat)) (env.next M) Q L.toNat M) :
    DF env fs m regs (env.next M) (j + 1) (((M.setMem A c).setMem (A + 8#64) Q).setMem (A + 16#64) L) := by
  have hlay := env.layout
  obtain ⟨b1, b2, b3, b4⟩ := hA.buf (by omega)
  have hnM := hM.2.1.2.1
  have hnm := hM.2.1.1
  have eA : A.toNat = (vecPtr m (regs .x10)).toNat + 24 * ((vecLen m (regs .x10)).toNat + j) := by
    rw [hAeq]; exact toNat_add_ofNat (by omega)
  have e8 : (A + 8#64).toNat = A.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (A + 16#64).toNat = A.toNat + 16 := toNat_add_ofNat (by omega)
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
  have hk : ∀ b : Word, (b.toNat < A.toNat ∨ A.toNat + 24 ≤ b.toNat) →
      (((M.setMem A c).setMem (A + 8#64) Q).setMem (A + 16#64) L).getMem b = M.getMem b := fun b hb => by
    rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by omega))]
  have r0 : (((M.setMem A c).setMem (A + 8#64) Q).setMem (A + 16#64) L).getMem A = c := by
    rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
      MachineState.getMem_setMem_eq]
  have r8 : (((M.setMem A c).setMem (A + 8#64) Q).setMem (A + 16#64) L).getMem (A + 8#64) = Q := by
    rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
  have r16 : (((M.setMem A c).setMem (A + 8#64) Q).setMem (A + 16#64) L).getMem (A + 16#64) = L :=
    MachineState.getMem_setMem_eq
  have hold := doneF_mono (doneF_keep hd (by omega) (fun b h1 h2 => hk b (.inl (by omega)))
    (fun b h1 h2 => hk b (.inr (by omega)))) hH
  refine doneF_succ hold hf ?_
  rw [← hAeq]
  refine formIn_new r0 r8 r16 hlen hL ?_
  rcases hnew with h | ⟨h1, h2, h3, h4⟩
  · exact .inl h
  · refine .inr ⟨h1, by omega, h3, termsF_keep h4 (by have := (env.next M).isLt; omega) (fun b h5 h6 => hk b
      (.inr (by omega))) (fun b h5 h6 => hk b (.inr ?_)) le_rfl⟩
    rw [toNat_add_ofNat (by have := (env.next M).isLt; omega)] at h5
    omega

/-- The outer loop's head (instruction 66) with `k + 1` `Form`s left: `OInv` with the clones done. -/
def OInvF (env : Env) (fs : List Form) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  JRegs top regs m R ∧ ∃ j, j + k + 1 = cnt regs ∧ (R .x22).toNat = j ∧
    (R .x21).toNat = (vecLen m (regs .x10)).toNat + j ∧
    DoneT env M (vecPtr m (regs .x10)) (vecLen m (regs .x10)).toNat j (env.next m).toNat (env.next M).toNat ∧
    MemOk env m top ret regs (SlotOut regs m) M ∧ DF env fs m regs (env.next M) j M

set_option rv_sym.heap true in
/-- **The join**, from instruction 186, the clone of `fs[j]` built: `SpecExtendFormT.join` with the clones
    done. -/
theorem joinF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {fs : List Form} {lo hi : Word}
    (hk : ∀ r' m', HoldsT.post env (PostF env fs) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hA : ArgsF env fs lo hi m top regs) {Hw : Word} {j k : Nat}
    {f : Form} (hf : fs[j]? = some f)
    (h66 : 0 < k → ∀ R M, OInvF env fs m top ret regs (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, JRegs top regs m R → (R .x22).toNat = j → (R .x21).toNat = (vecLen m (regs .x10)).toNat + j →
      j + k + 1 = cnt regs → (R .x25).toNat * 40 < 2 ^ 63 → (R .x25).toNat = f.terms.length →
      ((R .x10).toNat = 0 ∧ (R .x25).toNat = 0 ∨ R .x10 = R .x25 ∧ Hw.toNat ≤ (R .x23).toNat ∧
        (R .x23).toNat + 40 * (R .x25).toNat ≤ (env.next M).toNat ∧ (R .x23).toNat % 8 = 0 ∧
        TermsT env M (R .x23) (R .x25).toNat ∧
        TermsF f (R .x23 + BitVec.ofNat 64 (40 * (R .x25).toNat)) (env.next M) (R .x23) (R .x25).toNat M) →
      (env.next m).toNat ≤ Hw.toNat → Hw.toNat ≤ (env.next M).toNat →
      DoneT env M (vecPtr m (regs .x10)) (vecLen m (regs .x10)).toNat j (env.next m).toNat Hw.toNat →
      DF env fs m regs Hw j M → MemOk env m top ret regs (SlotOut regs m) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 186, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR h22 h21 hjk hL40 hlen hnew hmH hH hdone hd hM
  have hlay := env.layout
  have hex := exitF hp hL hk hA
  obtain ⟨hstk, hW, h16, -⟩ := id hA.1
  have := hW.nextAddr_ge
  have h176 : 176 ≤ top.toNat := by omega
  obtain ⟨b1, b2, b3, b4⟩ := hA.1.buf (by omega)
  have hnM := hM.2.1.2.1
  have eS : (R .x21 <<< 4 + R .x21 <<< 3).toNat = 24 * ((vecLen m (regs .x10)).toNat + j) := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, h21]
    omega
  have eA : (vecPtr m (regs .x10) + (R .x21 <<< 4 + R .x21 <<< 3)).toNat =
      (vecPtr m (regs .x10)).toNat + 24 * ((vecLen m (regs .x10)).toNat + j) := by
    rw [BitVec.toNat_add, eS]; omega
  have hAw : vecPtr m (regs .x10) + (R .x21 <<< 4 + R .x21 <<< 3) =
      vecPtr m (regs .x10) + BitVec.ofNat 64 (24 * ((vecLen m (regs .x10)).toNat + j)) :=
    BitVec.eq_of_toNat_eq (by rw [eA, toNat_add_ofNat (by omega)])
  obtain ⟨m3, n3, d3⟩ := join_mem (A := vecPtr m (regs .x10) + (R .x21 <<< 4 + R .x21 <<< 3)) (c := R .x10)
    (Q := R .x23) (L := R .x25) hA.1 h176 hM hAw (by omega) hmH hH hdone hL40
    (hnew.imp id fun ⟨a, b, c, d, e, _⟩ => ⟨a, b, c, d, e⟩)
  have hv3 := join_vals (fs := fs) (A := vecPtr m (regs .x10) + (R .x21 <<< 4 + R .x21 <<< 3)) (c := R .x10)
    (Q := R .x23) (L := R .x25) hA.1 hM hAw (by omega) hmH hH hd hf hlen hL40
    (hnew.imp id fun ⟨a, b, c, _, _, f⟩ => ⟨a, b, c, f⟩)
  rw [← n3] at hv3
  have hv3' : True → DF env fs m regs (env.next (((M.setMem (vecPtr m (regs .x10) + (R .x21 <<< 4 + R .x21 <<< 3))
      (R .x10)).setMem (vecPtr m (regs .x10) + (R .x21 <<< 4 + R .x21 <<< 3) + 8#64) (R .x23)).setMem
      (vecPtr m (regs .x10) + (R .x21 <<< 4 + R .x21 <<< 3) + 16#64) (R .x25))) (j + 1)
      (((M.setMem (vecPtr m (regs .x10) + (R .x21 <<< 4 + R .x21 <<< 3))
      (R .x10)).setMem (vecPtr m (regs .x10) + (R .x21 <<< 4 + R .x21 <<< 3) + 8#64) (R .x23)).setMem
      (vecPtr m (regs .x10) + (R .x21 <<< 4 + R .x21 <<< 3) + 16#64) (R .x25)) := fun _ => hv3
  clear hv3 hd hnew
  have e22 : (R .x22 + 1#64).toNat = j + 1 := by rw [toNat_add_ofNat (by omega)]; omega
  have e21 : (R .x21 + 1#64).toNat = (vecLen m (regs .x10)).toNat + (j + 1) := by
    rw [toNat_add_ofNat (by omega)]; omega
  have h18 := hR.2.2.2.1
  have hcM : M.code = m.code := hM.2.2.2
  rv_introT hR
  rv_symT hp stop [66, 206] with [hL]
  · have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [e22, h18]; omega)) hc
      · exact h
    clear hc
    exact h66 hk0 _ _ ⟨⟨rfl, rfl, rfl, h18, rfl, rfl⟩, j + 1, by omega, e22, e21, d3, m3, hv3' trivial⟩
  · have hk0 : k = 0 := by have := congrArg BitVec.toNat hc; rw [e22, h18] at this; omega
    clear hc
    have hj1 : j + 1 = cnt regs := by omega
    have hv := hv3' trivial
    rw [hj1] at d3 e21 hv
    exact hex _ _ ⟨rfl, rfl⟩ e21 m3 d3 hv

/-! ## The inner loop -/

/-- The memory after the term's seven stores (`SpecExtendFormT.term_mem`). -/
abbrev M7of (M : MachineState) (top A u1 u2 e0 e1 : Word) : MachineState :=
  (((((((M.setMem (top + 18446744073709551496#64) u1).setMem (top + 18446744073709551504#64) u2).setMem A
    (M.getMem (top + 18446744073709551472#64))).setMem (A + 8#64) (M.getMem (top + 18446744073709551480#64))).setMem
    (A + 16#64) (M.getMem (top + 18446744073709551488#64))).setMem (A + 24#64) e0).setMem (A + 32#64) e1)

/-- **The values after the term's seven stores** at `A = T + 40 t`: the term the clone at `top - 144` and the
    coefficient `x.2`, `t + 1` terms; the clones done kept. -/
theorem term_vals {env : Env} {fs : List Form} {m M : MachineState} {top ret A T Hw u1 u2 e0 e1 : Word}
    {regs : Reg → Word} {j t FL : Nat} {f : Form} {x : List Nat × E} (hlim : env.stackLimit.toNat + 160 ≤ top.toNat)
    (hM : MemOk env m top ret regs (SlotOut regs m) M) (hA : A.toNat = T.toNat + 40 * t) (ht : t < FL)
    (hTm : (env.next m).toNat ≤ T.toNat) (hHT : Hw.toNat ≤ T.toNat) (hT2 : T.toNat + 40 * FL ≤ (env.next M).toNat)
    (hP : (vecPtr m (regs .x10)).toNat + 24 * ((vecLen m (regs .x10)).toNat + j) ≤ (env.next m).toNat)
    (hterms : TermsF f (T + BitVec.ofNat 64 (40 * FL)) (env.next M) T t M) (hd : DF env fs m regs Hw j M)
    (hC : CloneAt M (top + 18446744073709551472#64) (T + BitVec.ofNat 64 (40 * FL)) (env.next M) x.1)
    (hx : f.terms[t]? = some x) (he0 : e0 = (Model.limbs x.2).1) (he1 : e1 = (Model.limbs x.2).2) :
    TermsF f (T + BitVec.ofNat 64 (40 * FL)) (env.next M) T (t + 1) (M7of M top A u1 u2 e0 e1) ∧
      DF env fs m regs Hw j (M7of M top A u1 u2 e0 e1) := by
  have hlay := env.layout
  have hnM := hM.2.1.2.1
  have hnm := hM.2.1.1
  have e : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 160 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => es hc (by omega)
  have e120 := e 18446744073709551496#64 120 rfl (by omega)
  have e112 := e 18446744073709551504#64 112 rfl (by omega)
  have hs144 : (top + 18446744073709551472#64 + 8#64) = top + 18446744073709551480#64 := by
    rw [BitVec.add_assoc]; rfl
  have hs128 : (top + 18446744073709551472#64 + 16#64) = top + 18446744073709551488#64 := by
    rw [BitVec.add_assoc]; rfl
  have e8 : (A + 8#64).toNat = A.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (A + 16#64).toNat = A.toNat + 16 := toNat_add_ofNat (by omega)
  have e24 : (A + 24#64).toNat = A.toNat + 24 := toNat_add_ofNat (by omega)
  have e32 : (A + 32#64).toNat = A.toNat + 32 := toNat_add_ofNat (by omega)
  have eL : (T + BitVec.ofNat 64 (40 * FL)).toNat = T.toNat + 40 * FL := toNat_add_ofNat (by omega)
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
  have hk : ∀ b : Word, b.toNat < top.toNat - 160 → (b.toNat < A.toNat ∨ A.toNat + 40 ≤ b.toNat) →
      (M7of M top A u1 u2 e0 e1).getMem b = M.getMem b := fun b h1 h3 => by
    simp only [M7of]
    rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by omega))]
  have hkL : KeepsIn M (M7of M top A u1 u2 e0 e1) (T + BitVec.ofNat 64 (40 * FL)) (env.next M) := fun b h1 h2 =>
    hk b (by omega) (.inr (by omega))
  have hnew : TermIn (T + BitVec.ofNat 64 (40 * FL)) (env.next M) (M7of M top A u1 u2 e0 e1)
      (T + BitVec.ofNat 64 (40 * t)) x := by
    have eA : T + BitVec.ofNat 64 (40 * t) = A :=
      BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega)
    rw [eA]
    refine termIn_new hC (fun o ho => ?_) ?_ ?_ hkL
    · rcases (by omega : o = 0 ∨ o = 1 ∨ o = 2) with rfl | rfl | rfl
      · show (M7of M top A u1 u2 e0 e1).getMem (A + 0#64) = M.getMem (top + 18446744073709551472#64 + 0#64)
        rw [BitVec.add_zero, BitVec.add_zero]
        simp only [M7of]
        rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
          MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
          MachineState.getMem_setMem_eq]
      · show (M7of M top A u1 u2 e0 e1).getMem (A + 8#64) = M.getMem (top + 18446744073709551472#64 + 8#64)
        rw [hs144]
        simp only [M7of]
        rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
          MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
      · show (M7of M top A u1 u2 e0 e1).getMem (A + 16#64) = M.getMem (top + 18446744073709551472#64 + 16#64)
        rw [hs128]
        simp only [M7of]
        rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
          MachineState.getMem_setMem_eq]
    · simp only [M7of]
      rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq, he0]
    · simp only [M7of]
      rw [MachineState.getMem_setMem_eq, he1]
  refine ⟨termsF_succ (termsF_keep hterms (by omega) (fun b h1 h2 => hk b (by omega) (.inl (by omega))) hkL le_rfl)
    hx hnew, doneF_keep hd (by omega) (fun b h1 h2 => hk b (by omega) (.inl (by omega)))
    fun b h1 h2 => hk b (by omega) (.inl (by omega))⟩

/-- The inner loop's registers and memory, `TInv` with the terms cloned and the clones done. -/
def TInvF (env : Env) (fs : List Form) (m : MachineState) (top ret : Word) (regs : Reg → Word) (Hw : Word) (j : Nat)
    (a T : Word) (f : Form) (t q : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  TInv env m top ret regs Hw.toNat j a T t q R M ∧
    TermsF f (T + BitVec.ofNat 64 (40 * (vecLen m a).toNat)) (env.next M) T t M ∧ DF env fs m regs Hw j M

/-- The inner loop's head (instruction 124) with `q` terms left. -/
def IInvF (env : Env) (fs : List Form) (m : MachineState) (top ret : Word) (regs : Reg → Word) (Hw : Word) (j : Nat)
    (a T : Word) (f : Form) (q : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ t, TInvF env fs m top ret regs Hw j a T f t q R M

set_option rv_sym.heap true in
/-- **The inner loop's back edge** (instruction 168): `SpecExtendFormT.back` with the values. -/
theorem backF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {fs : List Form} {lo hi : Word}
    (hk : ∀ r' m', HoldsT.post env (PostF env fs) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hA : ArgsF env fs lo hi m top regs) {a T Hw : Word}
    {j k t q : Nat} {f : Form} (hf : fs[j]? = some f) (hfl : (vecLen m a).toNat = f.terms.length)
    (hjk : j + k + 1 = cnt regs) (hmH : (env.next m).toNat ≤ Hw.toNat) (hFL40 : (vecLen m a).toNat * 40 < 2 ^ 63)
    (h66 : 0 < k → ∀ R M, OInvF env fs m top ret regs (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩)
    (h124 : ∀ R M, IInvF env fs m top ret regs Hw j a T f q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 124, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, R .x24 = R .x26 → TInvF env fs m top ret regs Hw j a T f t q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 168, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h24 hI
  have hJ := joinF hp hL hk hA hf h66 (Hw := Hw) (j := j) (k := k)
  obtain ⟨⟨hR, h22, h21, h25, h23, h20, h27, s160, s152, hHT, hT2, hT8, hdone, hM, htq, h26, h19, hterms⟩, hTF,
    hd⟩ := hI
  obtain ⟨hstk, hW, h16, -⟩ := hA.1
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hTF' : True → TermsF f (T + BitVec.ofNat 64 (40 * (vecLen m a).toNat)) (env.next M) T t M := fun _ => hTF
  have hd' : True → DF env fs m regs Hw j M := fun _ => hd
  clear hTF hd
  have hR' := And.intro hR h24
  rv_introT hR'
  rv_symT hp stop [124, 186] with [hL]
  · have hq0 : q ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h26, h27]; omega))
    clear hc
    exact h124 _ _ ⟨t, ⟨⟨rfl, rfl, rfl, hR.2.2.2⟩, h22, h21, h25, h23, h20, h27, s160, s152, hHT, hT2, hT8, hdone, hM,
      htq, h26, h19, hterms⟩, hTF' trivial, hd' trivial⟩
  · have hq0 : q = 0 := by have := congrArg BitVec.toNat hc; rw [h26, h27] at this; omega
    clear hc
    have hft : t = (vecLen m a).toNat := by omega
    refine hJ _ _ ⟨rfl, rfl, rfl, hR.2.2.2, ?_, ?_⟩ h22 h21 hjk ?_ ?_ (.inr ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩) hmH (by omega)
      hdone (hd' trivial) hM
    · simp only [Tactic.rf]; exact s152
    · simp only [Tactic.rf]; exact s160
    · simp only [Tactic.rf]; rw [h25]; exact hFL40
    · simp only [Tactic.rf]; rw [h25]; exact hfl
    · simp only [Tactic.rf]; rw [h23]; exact hHT
    · simp only [Tactic.rf]; rw [h23, h25]; exact hT2
    · simp only [Tactic.rf]; rw [h23]; exact hT8
    · simp only [Tactic.rf]; rw [h23, h25, ← hft]; exact hterms
    · simp only [Tactic.rf]; rw [h23, h25, ← hft]; rw [← hft] at hTF'; exact hTF' trivial

set_option rv_sym.heap true in
/-- **After the monomial's clone** (instruction 138): `SpecExtendFormT.after` with the values, the clone at
    `top - 144` the source term's monomial. -/
theorem afterF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {fs : List Form} {lo hi : Word}
    (hk : ∀ r' m', HoldsT.post env (PostF env fs) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hA : ArgsF env fs lo hi m top regs) {a T Hw : Word}
    {j k t q : Nat} {f : Form} {x : List Nat × E} (hf : fs[j]? = some f)
    (hfl : (vecLen m a).toNat = f.terms.length) (hx : f.terms[t]? = some x)
    (hsrc : TermIn lo hi m (vecPtr m a + BitVec.ofNat 64 (40 * t)) x) (hs1 : lo.toNat ≤ (vecPtr m a).toNat + 40 * t)
    (hs2 : (vecPtr m a).toNat + 40 * t + 40 ≤ hi.toNat)
    (hjk : j + k + 1 = cnt regs) (hmH : (env.next m).toNat ≤ Hw.toNat) (hFL40 : (vecLen m a).toNat * 40 < 2 ^ 63)
    (hP1 : 0x10000000 ≤ (vecPtr m a).toNat)
    (hP2 : (vecPtr m a).toNat + 40 * (vecLen m a).toNat ≤ (env.next m).toNat) (hP8 : (vecPtr m a).toNat % 8 = 0)
    (h66 : 0 < k → ∀ R M, OInvF env fs m top ret regs (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩)
    (h124 : ∀ R M, IInvF env fs m top ret regs Hw j a T f (q - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 124, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (KRegs top regs R ∧ R .x24 = R .x26 + 40#64) → (R .x22).toNat = j →
      (R .x21).toNat = (vecLen m (regs .x10)).toNat + j → R .x25 = vecLen m a → R .x23 = T →
      (R .x20).toNat = 40 * q → (R .x27).toNat = (vecPtr m a).toNat + 40 * (vecLen m a).toNat →
      (R .x26).toNat = (vecPtr m a).toNat + 40 * t → (R .x19).toNat = T.toNat + 40 * t → t + q = (vecLen m a).toNat →
      0 < q → M.getMem (top + 18446744073709551456#64) = 0x0333333333333333#64 →
      M.getMem (top + 18446744073709551464#64) = vecPtr m (regs .x10) →
      Hw.toNat ≤ T.toNat → T.toNat + 40 * (vecLen m a).toNat ≤ (env.next M).toNat → T.toNat % 8 = 0 →
      DoneT env M (vecPtr m (regs .x10)) (vecLen m (regs .x10)).toNat j (env.next m).toNat Hw.toNat →
      MemOk env m top ret regs (SlotOut regs m) M → TermsT env M T t → VecT env M (top + 18446744073709551472#64) 8 →
      TermsF f (T + BitVec.ofNat 64 (40 * (vecLen m a).toNat)) (env.next M) T t M → DF env fs m regs Hw j M →
      CloneAt M (top + 18446744073709551472#64) (T + BitVec.ofNat 64 (40 * (vecLen m a).toNat)) (env.next M) x.1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR h22 h21 h25 h23 h20 h27 h26 h19 htq hq s160 s152 hHT hT2 hT8 hdone hM hterms hV hTF hd hC
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, -⟩ := id hA.1
  have := hW.nextAddr_ge
  have h176 : 176 ≤ top.toNat := by omega
  obtain ⟨b1, b2, b3, b4⟩ := hA.1.buf (by omega)
  have hge := hW.next_ge
  have hnM := hM.2.1.2.1
  have hnm := hM.2.1.1
  have hcM : M.code = m.code := hM.2.2.2
  have hW1 := hW.heapEnd_le
  have hTm : (env.next m).toNat ≤ T.toNat := by omega
  have hx26 : R .x26 = vecPtr m a + BitVec.ofNat 64 (40 * t) :=
    BitVec.eq_of_toNat_eq (by rw [h26, toNat_add_ofNat (by omega)])
  rw [← hx26] at hsrc
  obtain ⟨-, -, -, he0, he1, -⟩ := src_of (S := top) hsrc (by omega) (by omega) (hA.keep hM)
    (by have := hA.2.2.2.1; omega)
  obtain ⟨m7, n7, s160', s152', ht7, hd7⟩ := term_mem (A := R .x19) (u1 := M.getMem (R .x26 + 24#64))
    (u2 := M.getMem (R .x26 + 32#64)) (e0 := M.getMem (R .x26 + 24#64)) (e1 := M.getMem (R .x26 + 32#64)) hstk h176
    hM hV h19 (by omega : t < (vecLen m a).toNat) hTm hHT hT2 hT8 hterms hdone (by omega) hge
  have hval : True → TermsF f (T + BitVec.ofNat 64 (40 * (vecLen m a).toNat)) (env.next M) T t M ∧
      DF env fs m regs Hw j M ∧
      CloneAt M (top + 18446744073709551472#64) (T + BitVec.ofNat 64 (40 * (vecLen m a).toNat)) (env.next M) x.1 ∧
      M.getMem (R .x26 + 24#64) = (Model.limbs x.2).1 ∧ M.getMem (R .x26 + 32#64) = (Model.limbs x.2).2 :=
    fun _ => ⟨hTF, hd, hC, he0, he1⟩
  have w24 : (R .x26 + 24#64).toNat = (R .x26).toNat + 24 := toNat_add_ofNat (by omega)
  have w32 : (R .x26 + 32#64).toNat = (R .x26).toNat + 32 := toNat_add_ofNat (by omega)
  have v8 : (R .x19 + 8#64).toNat = (R .x19).toNat + 8 := toNat_add_ofNat (by omega)
  have v16 : (R .x19 + 16#64).toNat = (R .x19).toNat + 16 := toNat_add_ofNat (by omega)
  have v24 : (R .x19 + 24#64).toNat = (R .x19).toNat + 24 := toNat_add_ofNat (by omega)
  have v32 : (R .x19 + 32#64).toNat = (R .x19).toNat + 32 := toNat_add_ofNat (by omega)
  have e19 : (R .x19 + 40#64).toNat = T.toNat + 40 * (t + 1) := by rw [toNat_add_ofNat (by omega)]; omega
  have e26 : (R .x26 + 40#64).toNat = (vecPtr m a).toNat + 40 * (t + 1) := by
    rw [toNat_add_ofNat (by omega)]; omega
  have e20 : (R .x20 + 18446744073709551576#64).toNat = 40 * (q - 1) := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hback := backF hp hL hk hA hf hfl (t := t + 1) (q := q - 1) hjk hmH hFL40 h66 h124
  have h18 := hR.1.2.2.2
  clear hV hdone hterms hTF hd hC hsrc he0 he1 hx26 hA h66 h124 hk hf hfl hs1 hs2
  rv_introT hR
  rv_symT hp stop [168] with [hL]
  obtain ⟨hTF, hd, hC, he0, he1⟩ := hval trivial
  obtain ⟨hv1, hv2⟩ := term_vals (fs := fs) (A := R .x19) (u1 := M.getMem (R .x26 + 24#64))
    (u2 := M.getMem (R .x26 + 32#64)) (e0 := M.getMem (R .x26 + 24#64)) (e1 := M.getMem (R .x26 + 32#64)) hstk
    hM h19 (by omega : t < (vecLen m a).toNat) hTm hHT hT2 (by omega) hTF hd hC hx he0 he1
  rw [← n7] at hv1
  exact hback _ _ rfl ⟨⟨⟨rfl, rfl, rfl, h18⟩, h22, h21, h25, h23, e20, h27, s160'.trans s160, s152'.trans s152, hHT,
    by rw [n7]; exact hT2, hT8, hd7, m7, by omega, e26, e19, ht7⟩, hv1, hv2⟩

set_option rv_sym.heap true in
/-- **The inner loop**, from its head to the join: `SpecExtendFormT.inner` with the values, each monomial cloned by
    `clone`'s functional contract. -/
theorem innerF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 160 + needC ≤ need) (hcl : CloneSpecF env p L.clone.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {fs : List Form} {lo hi : Word}
    (hk : ∀ r' m', HoldsT.post env (PostF env fs) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : ArgsF env fs lo hi m top regs) {a T Hw : Word}
    {j k : Nat} {f : Form} (hf : fs[j]? = some f) (hjk : j + k + 1 = cnt regs) (hmH : (env.next m).toNat ≤ Hw.toNat)
    (hFa : FormT env m a) (hFi : FormIn lo hi m a f)
    (hag : ∀ b : Word, (vecPtr m a).toNat ≤ b.toNat → b.toNat < (vecPtr m a).toNat + 40 * (vecLen m a).toNat →
      ¬ SlotOut regs m b)
    (h66 : 0 < k → ∀ R M, OInvF env fs m top ret regs (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩) :
    ∀ q R M, IInvF env fs m top ret regs Hw j a T f q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 124, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (IInvF env fs m top ret regs Hw j a T f) fun q R M hI ih => ?_
  have hlay := env.layout
  have hJ := joinF hp hL hk hA hf h66 (Hw := Hw) (j := j) (k := k)
  have hFL40 : (vecLen m a).toNat * 40 < 2 ^ 63 := by
    have := (vecT_buf hFa.1).2; have := Nat.mul_le_mul_right 40 this.1; omega
  obtain ⟨hfl, -, hparts⟩ := formIn_parts hFi
  obtain ⟨hstk, hW, h16, -⟩ := id hA.1
  obtain ⟨t, ⟨hR, h22, h21, h25, h23, h20, h27, s160, s152, hHT, hT2, hT8, hdone, hM, htq, h26, h19, hterms⟩, hTF,
    hd⟩ := id hI
  clear hI
  have := hW.nextAddr_ge
  have h18 := hR.2.2.2
  rcases Nat.eq_zero_or_pos q with hq | hq
  · -- no term left: to the join
    clear hFa
    have hx : R .x20 = 0#64 := BitVec.eq_of_toNat_eq (by rw [h20, hq]; rfl)
    have hft : t = (vecLen m a).toNat := by omega
    rw [← hft] at hTF
    have hTF' : True → TermsF f (T + BitVec.ofNat 64 (40 * t)) (env.next M) T t M := fun _ => hTF
    have hd' : True → DF env fs m regs Hw j M := fun _ => hd
    clear hTF hd hparts hA ih h66 hk hstop
    have hR' := And.intro hR hx
    rv_introT hR'
    rv_symT hp stop [186] with [hL]
    refine hJ _ _ ⟨rfl, rfl, rfl, h18, ?_, ?_⟩ h22 h21 hjk ?_ ?_ (.inr ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩) hmH (by omega) hdone
      (hd' trivial) hM
    · simp only [Tactic.rf]; exact s152
    · simp only [Tactic.rf]; exact s160
    · simp only [Tactic.rf]; rw [h25]; exact hFL40
    · simp only [Tactic.rf]; rw [h25]; exact hfl
    · simp only [Tactic.rf]; rw [h23]; exact hHT
    · simp only [Tactic.rf]; rw [h23, h25]; exact hT2
    · simp only [Tactic.rf]; rw [h23]; exact hT8
    · simp only [Tactic.rf]; rw [h23, h25, ← hft]; exact hterms
    · simp only [Tactic.rf]; rw [h23, h25, ← hft]; exact hTF' trivial
  · have hFL : 0 < (vecLen m a).toNat := by omega
    obtain ⟨hP1, hP2, hP8⟩ := hFa.foot.resolve_left (by omega)
    have ht : t < f.terms.length := by omega
    obtain ⟨hsrc, es0, hs1, hs2⟩ := hparts t ht
    have hx : f.terms[t]? = some f.terms[t] := List.getElem?_eq_getElem ht
    have hafter := afterF hp hL hk hA hf hfl hx hsrc hs1 hs2 (T := T) (q := q) hjk hmH hFL40 hP1 hP2 hP8 h66
      (fun R' M' h => ih (q - 1) R' M' (by omega) h)
    have hx26 : R .x26 = vecPtr m a + BitVec.ofNat 64 (40 * t) :=
      BitVec.eq_of_toNat_eq (by rw [h26, toNat_add_ofNat (by omega)])
    have hnm := hM.2.1.1
    have hnM := hM.2.1.2.1
    have hW1 := hW.heapEnd_le
    have hSt : env.Static M := hM.2.2.1
    have hcM : M.code = m.code := hM.2.2.2
    have h176 : 176 ≤ top.toNat := by omega
    obtain ⟨b1, b2, b3, b4⟩ := hA.1.buf (by omega)
    have w8 : (R .x26 + 8#64).toNat = (R .x26).toNat + 8 := toNat_add_ofNat (by omega)
    have w16 : (R .x26 + 16#64).toNat = (R .x26).toNat + 16 := toNat_add_ofNat (by omega)
    have ag : ∀ b : Word, (vecPtr m a).toNat ≤ b.toNat → b.toNat < (vecPtr m a).toNat + 40 * (vecLen m a).toNat →
        M.getMem b = m.getMem b := fun b h1 h2 =>
      keepF hM.2.1 (by omega) (.inl (by omega)) (hag b h1 h2)
    have hBt : BufT env M (M.getMem (R .x26 + 16#64)) (M.getMem (R .x26 + 8#64)) 8 := by
      have hv := (vecT_buf (hFa.2 t (by omega))).1
      rw [← hx26, vecLen_eq, vecPtr_eq] at hv
      rw [ag _ (by omega) (by omega), ag _ (by omega) (by omega)]
      exact hv.mono hnm
    have e144 := es (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
    rw [← hx26] at hsrc
    have hS := src_of (S := top + 18446744073709551472#64) hsrc (by omega) (by omega) (hA.keep hM)
      (by rw [e144]; have := hA.2.2.2.1; omega)
    have hS' : True → WordsAt M (M.getMem (R .x26 + 8#64)) (f.terms[t].1.map (BitVec.ofNat 64)) ∧
        (M.getMem (R .x26 + 16#64)).toNat = (f.terms[t].1.map (BitVec.ofNat 64)).length ∧
        ((f.terms[t].1.map (BitVec.ofNat 64)).length = 0 ∨
          (M.getMem (R .x26 + 8#64)).toNat + 8 * (f.terms[t].1.map (BitVec.ofNat 64)).length ≤
            (top + 18446744073709551472#64).toNat ∨
          (top + 18446744073709551472#64).toNat + 24 ≤ (M.getMem (R .x26 + 8#64)).toNat) ∧
        f.terms[t].1.length < 2 ^ 63 := fun _ => ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.2.2⟩
    have hTF' : True → TermsF f (T + BitVec.ofNat 64 (40 * (vecLen m a).toNat)) (env.next M) T t M := fun _ => hTF
    have hd' : True → DF env fs m regs Hw j M := fun _ => hd
    clear hFa ag hag hS hsrc hTF hd hparts hA ih h66 hk hx26 hs1 hs2 es0
    rv_introT hR
    rv_symT hp stop [138, 186] with [hL] using [hcl (f.terms[t].1.map (BitVec.ofNat 64))]
    · exact absurd (congrArg BitVec.toNat hc) (by rw [h20]; simp only [BitVec.toNat_ofNat]; omega)
    · obtain ⟨g1, g2, g3, -⟩ := hS' trivial
      exact Runtime.CloneUsizeF.src_intro g1 g2 g3
    · -- after the clone
      obtain ⟨-, g2, -, hlt⟩ := hS' trivial
      have e160 := es (top := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
      have e152 := es (top := top) (c := 18446744073709551464#64) (k := 152) rfl (by omega)
      obtain ⟨hM1, hn1, hk1⟩ := call_keep hstk h176 hM hret1_14 hret1_15 hret1_25 (fun b hb => by
        obtain ⟨h1, h2⟩ := hb
        change (top + 18446744073709551472#64).toNat ≤ b.toNat at h1
        change b.toNat < (top + 18446744073709551472#64).toNat + 24 at h2
        omega) keep1_2
      have hd1 := Runtime.CloneUsizeF.dst_elim hret1_24
      simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at hd1
      have eL : (T + BitVec.ofNat 64 (40 * (vecLen m a).toNat)).toNat = T.toNat + 40 * (vecLen m a).toNat :=
        toNat_add_ofNat (by omega)
      have hC1 : CloneAt m1 (top + 18446744073709551472#64) (T + BitVec.ofNat 64 (40 * (vecLen m a).toNat))
          (env.next m1) f.terms[t].1 := by
        refine cloneAt_of hd1.1 hd1.2 hret1_22 (by rw [g2, List.length_map]) hlt (hret1_23.imp id fun h => ?_)
        unfold Env.Fresh at h
        exact ⟨by omega, h.2⟩
      refine hafter _ _ ⟨⟨rfl, rfl, rfl, h18⟩, rfl⟩ h22 h21 h25 h23 h20 h27 h26 h19 htq hq ?_ ?_ hHT (by omega) hT8
        ?_ hM1 ?_ ?_ ?_ ?_ hC1
      · rw [hk1 _ (.inr (by omega)) (.inl (by omega))]; exact s160
      · rw [hk1 _ (.inr (by omega)) (.inl (by omega))]; exact s152
      · exact DoneT.keep hdone (by omega) hn1 fun b hb => hk1 b (.inl (by omega)) (.inl (by omega))
      · exact TermsT.keep hterms (by omega) hn1 fun b h1 h2 => hk1 b (.inl (by omega)) (.inl (by omega))
      · exact ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
      · exact termsF_keep (hTF' trivial) (by omega) (fun b h1 h2 => hk1 b (.inl (by omega)) (.inl (by omega)))
          (fun b h1 h2 => hk1 b (.inl (by omega)) (.inl (by omega))) hn1
      · exact doneF_keep (hd' trivial) (by omega) (fun b h1 h2 => hk1 b (.inl (by omega)) (.inl (by omega)))
          (fun b h1 h2 => hk1 b (.inl (by omega)) (.inl (by omega)))

/-! ## The outer loop -/

set_option rv_sym.heap true in
/-- **The outer loop**, from its head to the return: `SpecExtendFormT.outer` with the clones done. -/
theorem outerF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needC needH : Nat} (hnA : 160 + needA ≤ need) (hnC : 160 + needC ≤ need)
    (hnH : 160 + needH ≤ need)
    (hal : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hcl : CloneSpecF env p L.clone.idx needC) (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {fs : List Form} {lo hi : Word}
    (hk : ∀ r' m', HoldsT.post env (PostF env fs) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : ArgsF env fs lo hi m top regs) :
    ∀ k R M, OInvF env fs m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (OInvF env fs m top ret regs) fun k R M hI ih => ?_
  have hlay := env.layout
  have h66 : 0 < k → ∀ R M, OInvF env fs m top ret regs (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩ := fun hk0 R' M' h => ih (k - 1) R' M'
    (by omega) h
  obtain ⟨hR, j, hjk, h22, h21, hdone, hM, hd⟩ := hI
  obtain ⟨hstk, hW, h16, -⟩ := id hA.1
  obtain ⟨hFa, ea, hbel, hhdr, hag⟩ := hA.1.src (j := j) (by omega)
  obtain ⟨f, hf, hFi⟩ := hA.src (j := j) (by omega)
  have hfl := (formIn_parts hFi).1
  obtain ⟨b1, b2, b3, b4⟩ := hA.1.buf (by omega)
  have := hW.nextAddr_ge
  have h176 : 176 ≤ top.toNat := by omega
  have eS : (R .x22 <<< 4 + R .x22 <<< 3).toNat = 24 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, h22]
    omega
  have ha : regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) = regs .x11 + BitVec.ofNat 64 (24 * j) := by
    rw [BitVec.eq_of_toNat_eq (x := R .x22 <<< 4 + R .x22 <<< 3) (y := BitVec.ofNat 64 (24 * j)) (by
      rw [eS, BitVec.toNat_ofNat]; omega)]
  have hFL40 : (vecLen m (regs .x11 + BitVec.ofNat 64 (24 * j))).toNat * 40 < 2 ^ 63 := by
    have := (vecT_buf hFa.1).2; have := Nat.mul_le_mul_right 40 this.1; omega
  have hlt := vecT_lt hFa.1
  have hnm := hM.2.1.1
  have hnM := hM.2.1.2.1
  have hW1 := hW.heapEnd_le
  have hSt : env.Static M := hM.2.2.1
  have hcM : M.code = m.code := hM.2.2.2
  have w8 : (regs .x11 + BitVec.ofNat 64 (24 * j) + 8#64).toNat = (regs .x11).toNat + 24 * j + 8 := by
    rw [toNat_add_ofNat (by omega), ea]
  have w16 : (regs .x11 + BitVec.ofNat 64 (24 * j) + 16#64).toNat = (regs .x11).toNat + 24 * j + 16 := by
    rw [toNat_add_ofNat (by omega), ea]
  have ag8 : M.getMem (regs .x11 + BitVec.ofNat 64 (24 * j) + 8#64) =
      vecPtr m (regs .x11 + BitVec.ofNat 64 (24 * j)) :=
    keepF hM.2.1 (by omega) (by rw [w8]; omega) (hhdr _ (by omega) (by omega))
  have ag16 : M.getMem (regs .x11 + BitVec.ofNat 64 (24 * j) + 16#64) =
      vecLen m (regs .x11 + BitVec.ofNat 64 (24 * j)) :=
    keepF hM.2.1 (by omega) (by rw [w16]; omega) (hhdr _ (by omega) (by omega))
  have hin := fun T => innerF hp hL hnC hcl hk hstop hneed hA (a := regs .x11 + BitVec.ofNat 64 (24 * j)) (T := T)
    (Hw := env.next M) hf hjk hnm hFa hFi hag h66
  have hJ := joinF hp hL hk hA hf h66 (Hw := env.next M) (j := j) (k := k)
  rw [← ha] at ag8 ag16 hFL40 hfl
  have hFLn : (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64)).toNat * 40 < 2 ^ 63 := by
    rw [ag16]; exact hFL40
  have hFLl : True → (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64)).toNat = f.terms.length :=
    fun _ => by rw [ag16]; exact hfl
  have s40 : (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64) <<< 5 +
      M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64) <<< 3).toNat =
      40 * (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64)).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  have sh : M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64) <<< 3 >>> 3 =
      M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have e160 := es (top := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
  have h18 := hR.2.2.2.1
  have hd' : True → DF env fs m regs (env.next M) j M := fun _ => hd
  clear hd hFi hfl hA ih h66 hk
  rv_introT hR
  rv_symT hp stop [124, 186] with [hL] using [hal, hhe]
  · -- no terms, no block
    have hF0 : (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64)).toNat = 0 := by
      have := congrArg BitVec.toNat hc; rw [s40] at this; simp only [BitVec.toNat_ofNat] at this; omega
    clear hc
    exact hJ _ _ ⟨rfl, rfl, rfl, h18, rfl, rfl⟩ h22 h21 hjk hFLn (hFLl trivial) (.inl ⟨rfl, hF0⟩) hnm (Nat.le_refl _)
      hdone (hd' trivial) hM
  · -- after `alloc`, no terms
    have hF0 : (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64)).toNat = 0 := by rw [hc]; rfl
    clear hc
    obtain ⟨hM2, hn2, hk2⟩ := call_keep hstk h176 hM hret2_14 hret2_15 hret2_19 (fun b hb => hb.elim)
      (fun a h _ => keep2_2 a h)
    exact hJ _ _ ⟨rfl, rfl, rfl, h18, rfl, rfl⟩ h22 h21 hjk hFLn (hFLl trivial) (.inl ⟨rfl, hF0⟩) hnm hn2
      (DoneT.keep hdone (by omega) hn2 fun b hb => hk2 b (.inl (by omega)) (.inl (by omega)))
      (doneF_keep (hd' trivial) (by omega) (fun b h1 h2 => hk2 b (.inl (by omega)) (.inl (by omega)))
        fun b h1 h2 => hk2 b (.inl (by omega)) (.inl (by omega))) hM2
  · -- `min(n, n - 1)` is `n`: not reached
    have hF1 : (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64)).toNat ≠ 0 :=
      fun h => hc_4 (BitVec.eq_of_toNat_eq h)
    rw [sh, BitVec.lt_def, BitVec.toNat_add] at hc
    simp only [BitVec.toNat_ofNat] at hc
    omega
  · -- into the inner loop
    have hF1 : (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64)).toNat ≠ 0 :=
      fun h => hc_4 (BitVec.eq_of_toNat_eq h)
    clear hc
    have hLa : (vecLen m (regs .x11 + BitVec.ofNat 64 (24 * j))).toNat ≠ 0 := by
      have := ag16; rw [ha] at this; rw [← this, ← ha]; exact hF1
    obtain ⟨-, hP2, -⟩ := hFa.foot.resolve_left hLa
    rw [← ha, ← ag8, ← ag16] at hP2
    have e1 : (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64) + 18446744073709551615#64).toNat =
        (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64)).toNat - 1 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have e27 : (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 8#64) +
        ((M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64) + 18446744073709551615#64) <<< 5 +
        (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64) + 18446744073709551615#64) <<< 3) +
        40#64).toNat =
        (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 8#64)).toNat +
          40 * (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64)).toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft,
        Nat.shiftLeft_eq, Nat.shiftLeft_eq, e1]
      simp only [BitVec.toNat_ofNat]
      have : 2 ^ 5 * ((M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64)).toNat - 1) +
        2 ^ 3 * ((M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64)).toNat - 1) + 40 =
        40 * (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64)).toNat := by omega
      omega
    obtain ⟨hM2, hn2, hk2⟩ := call_keep hstk h176 hM hret2_14 hret2_15 hret2_19 (fun b hb => hb.elim)
      (fun a h _ => keep2_2 a h)
    have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
    have e152 := es (top := top) (c := 18446744073709551464#64) (k := 152) rfl (by omega)
    obtain ⟨m3, n3, k3⟩ := frame_store (a := top + 18446744073709551456#64) (v := 230584300921369395#64) hstk h176
      hM2 (by omega) (by omega)
    obtain ⟨m4, n4, k4⟩ := frame_store (a := top + 18446744073709551464#64) (v := vecPtr m (regs .x10)) hstk h176
      m3 (by omega) (by omega)
    have hN : env.next ((m2.setMem (top + 18446744073709551456#64) 230584300921369395#64).setMem
        (top + 18446744073709551464#64) (vecPtr m (regs .x10))) = env.next m2 := by rw [n4, n3]
    rw [s40] at hret2_18
    refine hin (r2 .x10) (vecLen m (regs .x11 + BitVec.ofNat 64 (24 * j))).toNat _ _ ⟨0, ⟨⟨rfl, rfl, rfl, h18⟩,
      h22, h21, by rw [← ha]; exact ag16, rfl, by rw [← ha, ← ag16]; exact s40, ?_, ?_, MachineState.getMem_setMem_eq,
      hret2_16, by rw [hN, ← ha, ← ag16]; omega, hret2_17, ?_, m4, by omega, ?_, by simp only [Tactic.rf]; omega,
      fun t ht => absurd ht (Nat.not_lt_zero _)⟩, fun s _ hs0 => absurd hs0 (Nat.not_lt_zero _), ?_⟩
    · simp only [Tactic.rf]; rw [← ha, ← ag8, ← ag16]; exact e27
    · rw [k4 _ (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
    · refine DoneT.keep hdone (by omega) (by rw [hN]; exact hn2) fun b hb => ?_
      rw [k4 _ (ne _ _ (by omega)), k3 _ (ne _ _ (by omega))]
      exact hk2 b (.inl (by omega)) (.inl (by omega))
    · simp only [Tactic.rf]; rw [← ha, ← ag8]; omega
    · refine doneF_keep (hd' trivial) (by omega) (fun b h1 h2 => ?_) fun b h1 h2 => ?_ <;>
        rw [k4 _ (ne _ _ (by omega)), k3 _ (ne _ _ (by omega))] <;>
        exact hk2 b (.inl (by omega)) (.inl (by omega))

/-! ## The entry -/

set_option rv_sym.heap true in
/-- **`Vec<Form>::spec_extend` from a slice clones its source**: the new elements hold the source's `Form`s, each
    in `[NEXT at entry, NEXT)`. -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd : DataRef.InData env [(L.d_c8_51ab739d, d_c8_51ab739d_words)])
    {need needR needA needC needH : Nat} (hnR : 160 + needR ≤ need) (hnA : 160 + needA ≤ need)
    (hnC : 160 + needC ≤ need) (hnH : 160 + needH ≤ need)
    (hres : ReserveSpecT env 8 24 p L.reserve.idx needR) (hal : AllocSpecT env p L.alloc.idx needA)
    (hcl : CloneSpecF env p L.clone.idx needC) (hhe : Aborts env p L.handleError.idx needH) :
    SpecF env p i need := by
  intro fs
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hw1 := hd.words (List.mem_cons_self ..)
  rv_autoT hp stop [66, 206] with [hL, hw1] using [hres]
  all_goals
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
    have h176 : 176 ≤ top.toNat := by have := hpre_24.nextAddr_ge; omega
    have hA : Args env m top regs := ⟨hlim, hpre_24, hpre_23, hpre_2, ⟨hpre_6, ⟨hpre_7, hpre_8, hpre_9, hpre_10⟩,
      hpre_11⟩, ⟨hpre_12, hpre_13⟩, hpre_14, hpre_15, hpre_16, hpre_17, hpre_18, hpre_19, hpre_20, hpre_21⟩
    have hx8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have hx16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have hcap0 : (saved m top ret regs).getMem (regs .x10) = m.getMem (regs .x10) :=
      saved_get h176 (.inr (by rw [← hpre_2]; exact hpre_12))
    have hptr0 : (saved m top ret regs).getMem (regs .x10 + 8#64) = m.getMem (regs .x10 + 8#64) :=
      saved_get h176 (.inr (by rw [← hpre_2, hx8]; omega))
    have hlen0 : (saved m top ret regs).getMem (regs .x10 + 16#64) = m.getMem (regs .x10 + 16#64) :=
      saved_get h176 (.inr (by rw [← hpre_2, hx16]; omega))
    have hSn : (saved m top ret regs).getMem env.nextAddr = m.getMem env.nextAddr :=
      saved_get h176 (.inl (by omega))
    simp only [saved] at hcap0 hptr0 hlen0 hSn
    obtain ⟨lo, hi, hsrc⟩ := srcEx_elim hpre_22
    have hAF : ArgsF env fs lo hi m top regs := ⟨hA, hsrc⟩
  -- `reserve`'s precondition, read through the prologue's stores
  all_goals try
    simp only [rvCapAt_eq, rvPtrAt_eq, hcap0, hptr0, Env.Live, Env.next, hSn] at hpre_9 hpre_10 hpre_11 ⊢
    first
    | exact hpre_9
    | exact hpre_10
    | exact hpre_9.imp id fun h => h.2.1
    | (rwa [vecLen_eq, vecCap_eq] at hpre_11)
  all_goals try exact (data_ok hpre_24 hd (List.mem_cons_self ..) (by decide)).1
  all_goals try exact (data_ok hpre_24 hd (List.mem_cons_self ..) (by decide)).2
  -- after `reserve`
  all_goals
    have hn : ((regs .x12 - regs .x11) >>> 3 * 12297829382473034411#64).toNat = cnt regs := cnt_toNat hpre_16 hpre_17
    have h18 := hpre_18
    rw [vecCap_eq, vecLen_eq] at h18
    have hroom := hret1_17 (by
      rw [hn, vecCap_eq, vecLen_eq, hcap0, hlen0]
      omega)
    have hcap : m1.getMem (regs .x10) = (saved m top ret regs).getMem (regs .x10) := by
      have := hroom.1; rwa [vecCap_eq, vecCap_eq] at this
    have hptr : m1.getMem (regs .x10 + 8#64) = (saved m top ret regs).getMem (regs .x10 + 8#64) := hroom.2
    obtain ⟨hM1, hk1⟩ := after_reserve hA h176 hpre_5 hpre_4 hret1_14 hret1_15 hret1_25 (fun b hb => hb) hcap hptr
    have hl1 : m1.getMem (regs .x10 + 16#64) = vecLen m (regs .x10) := hk1 _ (.inr (by rw [hx16, ← hpre_2]; omega))
    have hp1 : m1.getMem (regs .x10 + 8#64) = vecPtr m (regs .x10) := hk1 _ (.inr (by rw [hx8, ← hpre_2]; omega))
  · -- `a1 = a2`: no `Form`s
    have hn0 : cnt regs = 0 := by unfold cnt; rw [hc]; simp
    exact exitF hp hL hk hAF _ _ ⟨rfl, rfl⟩ (by simp only [Tactic.rf]; rw [hl1, hn0]; rfl) hM1
      (fun _ h => absurd h (by omega)) fun _ _ h => absurd h (by omega)
  · -- into the outer loop
    have hn0 : 0 < cnt regs := by
      have : (regs .x12).toNat ≠ (regs .x11).toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
      unfold cnt; omega
    exact outerF hp hL hnA hnC hnH hal' hcl hhe hk hstop hpre_3 hAF (cnt regs - 1) _ _
      ⟨⟨rfl, rfl, rfl, hn, hp1, rfl⟩, 0, by omega, rfl, by simp only [Tactic.rf]; rw [hl1]; rfl,
        fun _ h => absurd h (by omega), hM1, fun _ _ h => absurd h (by omega)⟩


end Rv64mc.Proof.Layout.SpecExtendFormF

/-- info: 'Rv64mc.Proof.Layout.SpecExtendFormF.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.SpecExtendFormF.totalF
