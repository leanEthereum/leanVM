/-
  Rv64mc.Proof.Layout.CloneFormsF

  `<Vec<Form> as Clone>::clone` clones its source's values: `CloneFormsFreshT`'s total contract with the source's
  `Form`s `fs` in its precondition (`SrcIn`: the `n` elements at `a1`, each `Spec.Layout.FormIn` in some `[lo, hi)`
  below `NEXT`) and the result holding `fs` in its postcondition (`PostF`: `FormInKeep.CoordsIn` over
  `[NEXT at entry, NEXT)`). The proof is `CloneFormsFreshT.total`'s run, each part carrying the clones done (`DF`:
  `SpecExtendFormVals.DoneF` from the result's block `D`, their buffers between that block's end and the `NEXT` of
  the pass) and, in the inner loop, the terms cloned (`SpecExtendFormVals.TermsF`), with
  `<Vec<usize> as Clone>::clone`'s functional contract (`CloneUsizeF`) for the monomials. This module holds the
  contract, the value lemmas and the parts that end at the return; `CloneFormsFLoop` the loops and `totalF`.

  ## Main definitions

  * `SrcIn`, `SrcEx`, `PreF`, `PostF`, `SpecF`, `specW`, `ArgsF`, `DF`, `OInvF`, `TInvF`, `IInvF`

  ## Main results

  * `exit_vals`, `join_vals`, `term_vals`: the values after the return's, the join's and a term's stores
  * `exitF`, `joinF`, `backF`, `afterF`
-/

import Rv64mc.Proof.Layout.CloneFormsFreshT
import Rv64mc.Proof.Layout.SpecExtendFormVals
import Rv64mc.Proof.Runtime.CloneUsizeF

namespace Rv64mc.Proof.Layout.CloneFormsF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.CloneUsizeF (CloneSpecF)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq post_ok)
open Rv64mc.Proof.Layout.CloneFormsT hiding PostT SpecT exit join back after inner outer total
open Rv64mc.Proof.Layout.CloneFormsFreshT hiding SpecT exit join back after inner outer total
open Rv64mc.Proof.Layout.FormInKeep (KeepsIn CoordsIn)
open Rv64mc.Proof.Layout.SpecExtendFormVals
open Rv64mc.Gen.Alloc.Vec.VecForm.AsClone.Clone (Link tmpl d_c8_d6dfd6bc_words d_c8_51ab739d_words)
open LeanVM.Protocol.Verifier (Form)
open LeanVM.Parameters (E)

/-- **The source's `Form`s `fs`**: one per element, each `FormIn [lo, hi)`, that region below `NEXT`. -/
def SrcIn (env : Env) (fs : List Form) (lo hi : Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  (regs .x12).toNat = fs.length ∧ ElemsAt 24 (FormIn lo hi) m (regs .x11) fs ∧ hi.toNat ≤ (env.next m).toNat

/-- `SrcIn` for some region, sealed for the executor. -/
@[irreducible] def SrcEx (env : Env) (fs : List Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∃ lo hi, SrcIn env fs lo hi regs m

theorem srcEx_elim {env : Env} {fs : List Form} {regs : Reg → Word} {m : MachineState} (h : SrcEx env fs regs m) :
    ∃ lo hi, SrcIn env fs lo hi regs m := by
  unfold SrcEx at h; exact h

theorem srcEx_intro {env : Env} {fs : List Form} {regs : Reg → Word} {m : MachineState} {lo hi : Word}
    (h : SrcIn env fs lo hi regs m) : SrcEx env fs regs m := by
  unfold SrcEx; exact ⟨lo, hi, h⟩

/-- **The functional precondition**: `CloneFormsT.PreT`, the source holding `fs`. -/
def PreF (env : Env) (fs : List Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  CloneFormsT.PreT env regs m ∧ SrcEx env fs regs m

/-- **The functional postcondition**: `CloneFormsFreshT.PostT`, the result holding `fs` in
    `[NEXT at entry, NEXT)`. -/
def PostF (env : Env) (fs : List Form) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  PostT env regs m r' m' ∧ CoordsIn (env.next m) (env.next m') m' (regs .x10) fs

/-- **The functional total contract of `<Vec<Form> as Clone>::clone`.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fs, HoldsT env p i need (PreF env fs) (PostF env fs) SretVecOut AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fs, HoldsW env p i need (PreF env fs) (PostF env fs) SretVecOut

theorem ofF {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  fun fs => (h fs).holds_abort_code

/-! ## The values -/

/-- The entry's facts and the source's values. -/
def ArgsF (env : Env) (fs : List Form) (lo hi : Word) (m : MachineState) (top : Word) (regs : Reg → Word) : Prop :=
  Args env m top regs ∧ SrcIn env fs lo hi regs m

/-- **The `j` clones done** in the result's block `D` of `n`: the `Form` at `D + 24 i` is `fs[i]`, its buffers
    between the block's end and `H`. -/
abbrev DF (fs : List Form) (D : Word) (n : Nat) (H : Word) (j : Nat) (M : MachineState) : Prop :=
  DoneF fs (D + BitVec.ofNat 64 (24 * n)) H D 0 j M

/-- **The source's region is kept** by a memory with `MemOk`. -/
theorem ArgsF.keep {env : Env} {fs : List Form} {lo hi : Word} {m M : MachineState} {top ret : Word}
    {regs : Reg → Word} (hA : ArgsF env fs lo hi m top regs) (hM : MemOk env m top ret regs Tactic.F M) :
    KeepsIn m M lo hi := fun b _ h2 =>
  hM.2.1.getMem_below_next (hM.2.1.1.trans hM.2.1.2.1) (by have := hA.2.2.2; omega) id

/-- **The source's `Form` `j`.** -/
theorem ArgsF.src {env : Env} {fs : List Form} {lo hi : Word} {m : MachineState} {top : Word} {regs : Reg → Word}
    (hA : ArgsF env fs lo hi m top regs) {j : Nat} (hj : j < (regs .x12).toNat) :
    ∃ f, fs[j]? = some f ∧ FormIn lo hi m (regs .x11 + BitVec.ofNat 64 (24 * j)) f := by
  obtain ⟨-, hl, hE, -⟩ := hA
  have hj' : j < fs.length := by omega
  exact ⟨fs[j], List.getElem?_eq_getElem hj', hE.2 j hj'⟩

/-- **A `Form` in a region with a lower start.** -/
theorem formIn_lo {lo lo' hi a : Word} {M : MachineState} {f : Form} (h : FormIn lo hi M a f)
    (hl : lo'.toNat ≤ lo.toNat) : FormIn lo' hi M a f := by
  obtain ⟨q, cap, hv, hb⟩ := h
  refine ⟨q, cap, ⟨hv.ptr_eq, hv.cap_eq, hv.len_eq, hv.len_le, hv.cap_lt, hv.elems.1,
    fun k hk => termIn_lo (hv.elems.2 k hk) hl⟩, ?_⟩
  rcases hb with h | ⟨h1, h2⟩
  · exact .inl h
  · exact .inr ⟨by omega, h2⟩

/-- **The result at the return**: the header `(n, D, n)` stored at `a0`, the clones done kept. -/
theorem exit_vals {env : Env} {fs : List Form} {lo hi : Word} {m M M' : MachineState} {top D : Word}
    {regs : Reg → Word} (hA : ArgsF env fs lo hi m top regs) (hnM : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hD : (regs .x12).toNat = 0 ∨ Blk env m D (regs .x12).toNat M)
    (hd : DF fs D (regs .x12).toNat (env.next M) (regs .x12).toNat M)
    (r0 : M'.getMem (regs .x10) = regs .x12) (r8 : M'.getMem (regs .x10 + 8#64) = D)
    (r16 : M'.getMem (regs .x10 + 16#64) = regs .x12) (hn : env.next M' = env.next M)
    (rk : ∀ b : Word, (b.toNat < (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ b.toNat) →
      M'.getMem b = M.getMem b) :
    CoordsIn (env.next m) (env.next M') M' (regs .x10) fs := by
  have hlay := env.layout
  obtain ⟨⟨hstk, -, -, hown, -, -, -, -⟩, hl, -, -⟩ := hA
  have ex : regs .x12 = BitVec.ofNat 64 fs.length := by rw [← hl, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hp : vecPtr M' (regs .x10) = D := by rw [vecPtr_eq, r8]
  have hc : vecCap M' (regs .x10) = BitVec.ofNat 64 fs.length := by rw [vecCap_eq, r0, ex]
  have hle : vecLen M' (regs .x10) = BitVec.ofNat 64 fs.length := by rw [vecLen_eq, r16, ex]
  rcases hD with h0 | ⟨b1, b2, b3⟩
  · have hnil : fs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    have hD0 : D.toNat + 24 * ([] : List Form).length < 2 ^ 64 := by
      simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; exact D.isLt
    exact ⟨D, 0, ⟨hp, hc, hle, le_rfl, by decide, hD0, fun k hk => absurd hk (by simp)⟩, .inl rfl⟩
  have h24 := hown.2
  have eLo : (D + BitVec.ofNat 64 (24 * (regs .x12).toNat)).toNat = D.toNat + 24 * (regs .x12).toNat :=
    toNat_add_ofNat (by omega)
  have hsep : ∀ b : Word, D.toNat ≤ b.toNat → b.toNat < (env.next M).toNat →
      (b.toNat < (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ b.toNat) := fun b h1 h2 => by
    rcases hown.1 with h | h <;> omega
  have hd' := doneF_keep (M' := M') hd (by omega) (fun b h1 h2 => rk b (hsep b (by omega) (by omega)))
    fun b h1 h2 => rk b (hsep b (by omega) h2)
  have hE := elems_of_doneF (hl ▸ hd') (by omega)
  simp only [Nat.mul_zero] at hE
  rw [show D + BitVec.ofNat 64 0 = D from BitVec.add_zero _] at hE
  refine ⟨D, fs.length, ⟨hp, hc, hle, le_rfl, by omega, hE.1, fun k hk => ?_⟩,
    .inr ⟨by omega, by rw [hn]; simp only [Layouts.Vec.byteSize]; omega⟩⟩
  rw [hn]
  exact formIn_lo (hE.2 k hk) (by rw [← hl, eLo]; omega)

set_option rv_sym.heap true in
/-- **The return**, from instruction 226: `CloneFormsFreshT.exit` with the result's values. -/
theorem exitF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {fs : List Form} {lo hi : Word}
    (hk : ∀ r' m', HoldsT.post env (PostF env fs) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hAF : ArgsF env fs lo hi m top regs) :
    ∀ D R M, XRegs top D regs R → MemOk env m top ret regs Tactic.F M →
      ((regs .x12).toNat = 0 ∨ (Blk env m D (regs .x12).toNat M ∧
        ∃ H, DoneT env M D (regs .x12).toNat (regs .x12).toNat H ∧ H ≤ (env.next M).toNat)) →
      CapsT m M (regs .x11) D (regs .x12).toNat →
      DF fs D (regs .x12).toNat (env.next M) (regs .x12).toNat M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 226, ret, top⟩ :: rest, R, M⟩ := by
  intro D R M hR hM hD hC hd
  have hlay := env.layout
  have hA := hAF.1
  obtain ⟨hstk, hW, h16, hown, hwin, hal, hB, -⟩ := hA
  obtain ⟨hsl0, hF0, hS0, hc0⟩ := hM
  have hM' : MemOk env m top ret regs (SretVecOut regs m) M := ⟨hsl0, Tactic.frame_weaken hF0, hS0, hc0⟩
  obtain ⟨hM3, hn3, r0, r8, r16, rk⟩ := hdr3 (v0 := regs .x12) (v1 := D) (v2 := regs .x12) hstk hown hwin hM'
  have hv := exit_vals hAF hF0.2.1 (hD.imp id fun h => h.1) hd r0 r8 r16 hn3 rk
  rw [hn3] at hv
  have hv' : True → CoordsIn (env.next m) (env.next M) (((M.setMem (regs .x10) (regs .x12)).setMem
      (regs .x10 + 8#64) D).setMem (regs .x10 + 16#64) (regs .x12)) (regs .x10) fs := fun _ => hv
  clear hv hd hAF
  have hge := hW.next_ge
  have hnm := hF0.1
  have hnM := hF0.2.1
  have hW1 := hW.heapEnd_le
  have hsmall : (regs .x12).toNat * 24 ≤ 0x78000000 := by
    rcases hB with h | ⟨-, h2, -⟩
    · rw [h]; omega
    · unfold Env.Live at h2; omega
  have hd2 : (regs .x12).toNat = 0 ∨ ((env.next m).toNat ≤ D.toNat ∧ ∃ H, H ≤ (env.next M).toNat ∧
      DoneT env (((M.setMem (regs .x10) (regs .x12)).setMem (regs .x10 + 8#64) D).setMem (regs .x10 + 16#64)
        (regs .x12)) D (regs .x12).toNat (regs .x12).toNat H) := by
    rcases hD with h | ⟨⟨b1, b2, b3⟩, H, hdone, hH⟩
    · exact .inl h
    refine .inr ⟨b1, H, hH, DoneT.keep hdone (by omega) (Nat.le_refl _) (by rw [hn3]) fun b hb => rk b ?_⟩
    have := hown.2
    rcases hown.1 with h1 | h1 <;> rcases hb with h2 | h2 <;> omega
  have hC3 : CapsT m (((M.setMem (regs .x10) (regs .x12)).setMem (regs .x10 + 8#64) D).setMem (regs .x10 + 16#64)
      (regs .x12)) (regs .x11) D (regs .x12).toNat := by
    rcases hD with h | ⟨⟨b1, b2, b3⟩, -⟩
    · intro i hi; omega
    refine hC.keep (by omega) fun b h1 h2 => rk b ?_
    have := hown.2
    rcases hown.1 with h | h <;> omega
  have hPost : ∀ r, PostT env regs m r
      (((M.setMem (regs .x10) (regs .x12)).setMem (regs .x10 + 8#64) D).setMem (regs .x10 + 16#64) (regs .x12)) := by
    intro r
    refine ⟨⟨post_ok hwin hal r0 r8 r16 ?_ (by omega), ?_⟩, ?_, by rw [vecPtr_eq, r8]; exact hC3⟩
    · rcases hD with h | ⟨⟨b1, b2, b3⟩, -⟩
      · exact .inl h
      · exact .inr ⟨by omega, b1, by rw [hn3]; omega, b3⟩
    · rw [vecPtr_eq, r8]
      intro j hj
      rcases hd2 with h | ⟨-, H, -, hdone⟩
      · omega
      exact (hdone j hj).1
    · rw [vecPtr_eq, r8]
      intro j hj
      rcases hd2 with h | ⟨b1, H, hH, hdone⟩
      · omega
      rw [hn3]
      rcases (hdone j hj).2 with h | ⟨h1, h2⟩
      · exact .inl h
      · exact .inr ⟨by omega, by omega⟩
  clear hd2 hC3
  obtain ⟨-, hF3, hS3, hc3⟩ := hM3
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13⟩ := hsl0
  have h24 := hown.2
  have := hW.nextAddr_ge
  have hw : ∀ k : Nat, k ≤ 16 → inWindow (regs .x10 + BitVec.ofNat 64 k) 8 = true := fun k hk => by
    have e : (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k := toNat_add_ofNat (by omega)
    rw [inWindow_iff, e]; unfold InWin at hwin; omega
  have w0 : inWindow (regs .x10) 8 = true := by simpa using hw 0 (by omega)
  have w8 := hw 8 (by omega)
  have w16 := hw 16 (by omega)
  rv_introT hR
  rv_symT hp with [_hL]
  all_goals try first | exact (hPost (fun _ => 0#64)).1.1.1.2.1.2.2.1 |
    exact (hPost (fun _ => 0#64)).1.1.1.2.1.2.2.2 | exact hv' trivial
  · have h := (hPost (fun _ => 0#64)).1.1.2.2
    rwa [vecPtr_eq, r8] at h
  · have h := (hPost (fun _ => 0#64)).1.2
    rwa [vecPtr_eq, r8] at h
  · have h := (hPost (fun _ => 0#64)).2.1
    unfold FreshTermsT at h
    rw [hn3] at h
    exact h
  · have h := (hPost (fun _ => 0#64)).2.2
    unfold CapsT at h
    simpa only [vecCap_eq, vecLen_eq] using h

/-! ## The join -/

/-- **The clones done after the join's three stores** at `A = D + 24 j`: the new `Form` is `fs[j]`, its terms'
    block `Q` above the pass's bound `Hw`. -/
theorem join_vals {fs : List Form} {M : MachineState} {A c Q L Hw D N : Word} {n j : Nat} {f : Form}
    (hAeq : A = D + BitVec.ofNat 64 (24 * j)) (hj : j < n) (hDn : D.toNat + 24 * n ≤ Hw.toNat)
    (hH : Hw.toNat ≤ N.toNat) (hd : DF fs D n Hw j M) (hf : fs[j]? = some f) (hlen : L.toNat = f.terms.length)
    (hL : L.toNat * 40 < 2 ^ 63)
    (hnew : c.toNat = 0 ∧ L.toNat = 0 ∨ c = L ∧ Hw.toNat ≤ Q.toNat ∧ Q.toNat + 40 * L.toNat ≤ N.toNat ∧
      TermsF f (Q + BitVec.ofNat 64 (40 * L.toNat)) N Q L.toNat M) :
    DF fs D n N (j + 1) (((M.setMem A c).setMem (A + 8#64) Q).setMem (A + 16#64) L) := by
  have hN := N.isLt
  have eLo : (D + BitVec.ofNat 64 (24 * n)).toNat = D.toNat + 24 * n := toNat_add_ofNat (by omega)
  have eA : A.toNat = D.toNat + 24 * j := by rw [hAeq]; exact toNat_add_ofNat (by omega)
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
  rw [Nat.zero_add, ← hAeq]
  refine formIn_new r0 r8 r16 hlen hL ?_
  rcases hnew with h | ⟨h1, h2, h3, h4⟩
  · exact .inl h
  · refine .inr ⟨h1, by omega, h3, termsF_keep h4 (by omega) (fun b h5 h6 => hk b (.inr (by omega)))
      (fun b h5 h6 => hk b (.inr ?_)) le_rfl⟩
    rw [toNat_add_ofNat (by omega)] at h5
    omega

/-- The outer loop's head (instruction 78) with `k + 1` `Form`s left: `OInvC` with the clones done. -/
def OInvF (env : Env) (fs : List Form) (m : MachineState) (top ret : Word) (regs : Reg → Word) (D : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  OInvC env m top ret regs D k R M ∧ DF fs D (regs .x12).toNat (env.next M) ((regs .x12).toNat - (k + 1)) M

set_option rv_sym.heap true in
/-- **The join**, from instruction 194, the clone of `fs[j]` built: `CloneFormsFreshT.join` with the clones
    done. -/
theorem joinF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {fs : List Form} {lo hi : Word}
    (hk : ∀ r' m', HoldsT.post env (PostF env fs) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hAF : ArgsF env fs lo hi m top regs) {D Hw : Word}
    {j k : Nat} {f : Form} (hf : fs[j]? = some f)
    (h78 : 0 < k → ∀ R M, OInvF env fs m top ret regs D (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, JRegs top D regs R → (R .x19).toNat = (regs .x11).toNat + 24 * j → (R .x24).toNat = j →
      (R .x25).toNat = k + 1 → j + k + 1 = (regs .x12).toNat →
      (R .x23).toNat = (regs .x11).toNat + 24 * (regs .x12).toNat → (R .x26).toNat * 40 < 2 ^ 63 →
      ((R .x13).toNat = 0 ∧ (R .x26).toNat = 0 ∨ R .x13 = R .x26 ∧ Hw.toNat ≤ (R .x10).toNat ∧
        (R .x10).toNat + 40 * (R .x26).toNat ≤ (env.next M).toNat ∧ (R .x10).toNat % 8 = 0 ∧
        TermsT env M (R .x10) (R .x26).toNat ∧
        TermsF f (R .x10 + BitVec.ofNat 64 (40 * (R .x26).toNat)) (env.next M) (R .x10) (R .x26).toNat M) →
      Blk env m D (regs .x12).toNat M → D.toNat + 24 * (regs .x12).toNat ≤ Hw.toNat → Hw.toNat ≤ (env.next M).toNat →
      DoneT env M D (regs .x12).toNat j Hw.toNat → MemOk env m top ret regs Tactic.F M →
      R .x26 = vecLen m (regs .x11 + BitVec.ofNat 64 (24 * j)) → CapsT m M (regs .x11) D j →
      (R .x26).toNat = f.terms.length → DF fs D (regs .x12).toNat Hw j M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 194, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR h19 h24 h25 hjk h23 hL40 hnew hB hDH hH hdone hM hLs hC hlen hd
  have hlay := env.layout
  have hex := exitF hp hL hk hAF
  obtain ⟨hstk, hW, h16, hown, hwin, hal, hsrc, hforms⟩ := id hAF.1
  obtain ⟨b1, b2, b3⟩ := id hB
  have hge := hW.next_ge
  have hnM := hM.2.1.2.1
  have hW1 := hW.heapEnd_le
  have hsrc' : (regs .x11).toNat + 24 * (regs .x12).toNat ≤ (env.next m).toNat := by
    rcases hsrc with h | ⟨-, h2, -⟩
    · omega
    · unfold Env.Live at h2; omega
  have eS : (R .x24 <<< 4 + R .x24 <<< 3).toNat = 24 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, h24]
    omega
  have eA : (D + (R .x24 <<< 4 + R .x24 <<< 3)).toNat = D.toNat + 24 * j := by
    rw [BitVec.toNat_add, eS]; omega
  have hAw : D + (R .x24 <<< 4 + R .x24 <<< 3) = D + BitVec.ofNat 64 (24 * j) :=
    BitVec.eq_of_toNat_eq (by rw [eA, toNat_add_ofNat (by omega)])
  have e8 : (D + (R .x24 <<< 4 + R .x24 <<< 3) + 8#64).toNat = D.toNat + 24 * j + 8 := by
    rw [toNat_add_ofNat (by omega), eA]
  have e16 : (D + (R .x24 <<< 4 + R .x24 <<< 3) + 16#64).toNat = D.toNat + 24 * j + 16 := by
    rw [toNat_add_ofNat (by omega), eA]
  obtain ⟨m3, n3, d3⟩ := join_mem (A := D + (R .x24 <<< 4 + R .x24 <<< 3)) (c := R .x13) (P := R .x10) (L := R .x26)
    hstk hge hM hB hAw (by omega) hDH hH hdone hL40 (hnew.imp id fun ⟨a, b, c, d, e, _⟩ => ⟨a, b, c, d, e⟩)
  have hv3 := join_vals (A := D + (R .x24 <<< 4 + R .x24 <<< 3)) (c := R .x13) (Q := R .x10) (L := R .x26)
    (N := env.next M) hAw (by omega) hDH hH hd hf hlen hL40 (hnew.imp id fun ⟨a, b, c, _, _, f⟩ => ⟨a, b, c, f⟩)
  rw [← n3] at hv3
  have hv3' : True → DF fs D (regs .x12).toNat (env.next (((M.setMem (D + (R .x24 <<< 4 + R .x24 <<< 3))
      (R .x13)).setMem (D + (R .x24 <<< 4 + R .x24 <<< 3) + 8#64) (R .x10)).setMem
      (D + (R .x24 <<< 4 + R .x24 <<< 3) + 16#64) (R .x26))) (j + 1)
      (((M.setMem (D + (R .x24 <<< 4 + R .x24 <<< 3)) (R .x13)).setMem (D + (R .x24 <<< 4 + R .x24 <<< 3) + 8#64)
      (R .x10)).setMem (D + (R .x24 <<< 4 + R .x24 <<< 3) + 16#64) (R .x26)) := fun _ => hv3
  have hC3 := hC.join (P := R .x10) (by omega) hAw
    (by rcases hnew with ⟨h1, h2⟩ | ⟨h1, -⟩; exacts [h1.trans h2.symm, by rw [h1]]) hLs
  clear hv3 hd hnew
  have e19 : (R .x19 + 24#64).toNat = (regs .x11).toNat + 24 * (j + 1) := by
    rw [toNat_add_ofNat (by omega)]; omega
  have e24 : (R .x24 + 1#64).toNat = j + 1 := by rw [toNat_add_ofNat (by omega)]; omega
  have e25 : (R .x25 + 18446744073709551615#64).toNat = k := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hcM : M.code = m.code := hM.2.2.2
  rv_introT hR
  rv_symT hp stop [78, 226] with [hL]
  · have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [e25, h]; rfl)) hc
      · exact h
    clear hc
    have hjn : (regs .x12).toNat - (k - 1 + 1) = j + 1 := by omega
    exact h78 hk0 _ _ ⟨⟨⟨⟨rfl, rfl, rfl, rfl⟩, h23, j + 1, by omega, e19, e24,
      by show (R .x25 + 18446744073709551615#64).toNat = k - 1 + 1; omega,
      ⟨b1, by rw [n3]; exact b2, b3⟩, d3, m3⟩, by rw [hjn]; exact hC3⟩, by rw [hjn]; exact hv3' trivial⟩
  · have hk0 : k = 0 := by have := congrArg BitVec.toNat hc; rw [e25] at this; exact this
    clear hc
    have hj1 : j + 1 = (regs .x12).toNat := by omega
    have hv := hv3' trivial
    rw [hj1] at d3 hC3 hv
    exact hex D _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩ m3 (.inr ⟨⟨b1, by rw [n3]; exact b2, b3⟩, _, d3, Nat.le_refl _⟩) hC3 hv

/-! ## The inner loop -/

/-- The memory after the term's seven stores (`CloneFormsT.term_mem`). -/
abbrev M7of (M : MachineState) (top A u1 u2 e0 e1 : Word) : MachineState :=
  (((((((M.setMem (top + 18446744073709551496#64) u1).setMem (top + 18446744073709551504#64) u2).setMem A
    (M.getMem (top + 18446744073709551472#64))).setMem (A + 8#64) (M.getMem (top + 18446744073709551480#64))).setMem
    (A + 16#64) (M.getMem (top + 18446744073709551488#64))).setMem (A + 24#64) e0).setMem (A + 32#64) e1)

/-- **The values after the term's seven stores** at `A = T + 40 t`: the term the clone at `top - 144` and the
    coefficient `x.2`, `t + 1` terms; the clones done kept. -/
theorem term_vals {env : Env} {fs : List Form} {M : MachineState} {top A T Hw D u1 u2 e0 e1 : Word}
    {n j t FL : Nat} {f : Form} {x : List Nat × E} (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (hnM : (env.next M).toNat ≤ env.heapEnd.toNat) (hA : A.toNat = T.toNat + 40 * t) (ht : t < FL)
    (hHT : Hw.toNat ≤ T.toNat) (hT2 : T.toNat + 40 * FL ≤ (env.next M).toNat) (hDn : D.toNat + 24 * n ≤ Hw.toNat)
    (hj : j ≤ n) (hterms : TermsF f (T + BitVec.ofNat 64 (40 * FL)) (env.next M) T t M) (hd : DF fs D n Hw j M)
    (hC : CloneAt M (top + 18446744073709551472#64) (T + BitVec.ofNat 64 (40 * FL)) (env.next M) x.1)
    (hx : f.terms[t]? = some x) (he0 : e0 = (Model.limbs x.2).1) (he1 : e1 = (Model.limbs x.2).2) :
    TermsF f (T + BitVec.ofNat 64 (40 * FL)) (env.next M) T (t + 1) (M7of M top A u1 u2 e0 e1) ∧
      DF fs D n Hw j (M7of M top A u1 u2 e0 e1) := by
  have hlay := env.layout
  have e : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 176 → (top + c).toNat = top.toNat - k :=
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
  have hk : ∀ b : Word, b.toNat < top.toNat - 176 → (b.toNat < A.toNat ∨ A.toNat + 40 ≤ b.toNat) →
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

/-- The inner loop's registers and memory: `TInvC` with the terms cloned and the clones done. -/
def TInvF (env : Env) (fs : List Form) (m : MachineState) (top ret : Word) (regs : Reg → Word) (D Hw : Word)
    (j k : Nat) (a T : Word) (f : Form) (t q : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  TInvC env m top ret regs D Hw.toNat j k a T t q R M ∧
    TermsF f (T + BitVec.ofNat 64 (40 * (vecLen m a).toNat)) (env.next M) T t M ∧ DF fs D (regs .x12).toNat Hw j M

/-- The inner loop's head (instruction 130) with `q` terms left. -/
def IInvF (env : Env) (fs : List Form) (m : MachineState) (top ret : Word) (regs : Reg → Word) (D Hw : Word)
    (j k : Nat) (a T : Word) (f : Form) (q : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ t, TInvF env fs m top ret regs D Hw j k a T f t q R M

set_option rv_sym.heap true in
/-- **The inner loop's back edge** (instruction 174): `CloneFormsFreshT.back` with the values. -/
theorem backF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {fs : List Form} {lo hi : Word}
    (hk : ∀ r' m', HoldsT.post env (PostF env fs) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hAF : ArgsF env fs lo hi m top regs) {D a T Hw : Word}
    {j k t q : Nat} {f : Form} (hf : fs[j]? = some f) (hfl : (vecLen m a).toNat = f.terms.length)
    (ha : a.toNat = (regs .x11).toNat + 24 * j) (hjk : j + k + 1 = (regs .x12).toNat)
    (hDH : D.toNat + 24 * (regs .x12).toNat ≤ Hw.toNat) (hFL40 : (vecLen m a).toNat * 40 < 2 ^ 63)
    (h78 : 0 < k → ∀ R M, OInvF env fs m top ret regs D (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩)
    (h130 : ∀ R M, IInvF env fs m top ret regs D Hw j k a T f q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, R .x23 = R .x27 → TInvF env fs m top ret regs D Hw j k a T f t q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 174, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h23 hI
  have hJ := joinF hp hL hk hAF hf h78 (Hw := Hw) (j := j) (k := k)
  obtain ⟨⟨⟨hR, h19, h24, h25, h26, h21, h22, sT, s23, hHT, hT2, hT8, hB, hdone, hM, htq, h27, h20, hterms⟩, hC⟩,
    hTF, hd⟩ := hI
  obtain ⟨hstk, hW, h16, -⟩ := id hAF.1
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hTF' : True → TermsF f (T + BitVec.ofNat 64 (40 * (vecLen m a).toNat)) (env.next M) T t M := fun _ => hTF
  have hd' : True → DF fs D (regs .x12).toNat Hw j M := fun _ => hd
  clear hTF hd
  have hR' := And.intro hR h23
  rv_introT hR'
  rv_symT hp stop [130, 176] with [hL]
  · -- more terms: `x27 ≠ x22`
    have hq0 : q ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h27, h22]; omega))
    clear hc
    exact h130 _ _ ⟨t, ⟨⟨⟨rfl, rfl, rfl, rfl⟩, h19, h24, h25, h26, h21, h22, sT, s23, hHT, hT2, hT8, hB, hdone, hM,
      htq, h27, h20, hterms⟩, hC⟩, hTF' trivial, hd' trivial⟩
  · have hq0 : q = 0 := by have := congrArg BitVec.toNat hc; rw [h27, h22] at this; omega
    clear hc
    have hft : t = (vecLen m a).toNat := by omega
    rv_symT hp stop [194] with [hL]
    refine hJ _ _ ⟨rfl, rfl, rfl, rfl⟩ ?_ ?_ ?_ hjk ?_ ?_ (.inr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩) hB hDH (by omega) hdone hM
      ?_ hC ?_ (hd' trivial)
    · simp only [Tactic.rf]; rw [h19]; exact ha
    · simpa only [Tactic.rf] using h24
    · simpa only [Tactic.rf] using h25
    · simpa only [Tactic.rf] using s23
    · simp only [Tactic.rf]; rw [h26]; exact hFL40
    · simp only [Tactic.rf]
    · simp only [Tactic.rf]; rw [sT]; exact hHT
    · simp only [Tactic.rf]; rw [sT, h26]; exact hT2
    · simp only [Tactic.rf]; rw [sT]; exact hT8
    · simp only [Tactic.rf]; rw [sT, h26, ← hft]; exact hterms
    · simp only [Tactic.rf]; rw [sT, h26, ← hft]; rw [← hft] at hTF'; exact hTF' trivial
    · simp only [Tactic.rf]; rw [h26, ← addr_eq ha]
    · simp only [Tactic.rf]; rw [h26]; exact hfl

set_option rv_sym.heap true in
/-- **After the monomial's clone** (instruction 144): `CloneFormsFreshT.after` with the values, the clone at
    `top - 144` the source term's monomial. -/
theorem afterF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {fs : List Form} {lo hi : Word}
    (hk : ∀ r' m', HoldsT.post env (PostF env fs) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hAF : ArgsF env fs lo hi m top regs) {D a T Hw : Word}
    {j k t q : Nat} {f : Form} {x : List Nat × E} (hf : fs[j]? = some f)
    (hfl : (vecLen m a).toNat = f.terms.length) (hx : f.terms[t]? = some x)
    (hsrc : TermIn lo hi m (vecPtr m a + BitVec.ofNat 64 (40 * t)) x) (hs1 : lo.toNat ≤ (vecPtr m a).toNat + 40 * t)
    (hs2 : (vecPtr m a).toNat + 40 * t + 40 ≤ hi.toNat)
    (ha : a.toNat = (regs .x11).toNat + 24 * j) (hjk : j + k + 1 = (regs .x12).toNat)
    (hDH : D.toNat + 24 * (regs .x12).toNat ≤ Hw.toNat) (hFL40 : (vecLen m a).toNat * 40 < 2 ^ 63)
    (hP1 : 0x10000000 ≤ (vecPtr m a).toNat)
    (hP2 : (vecPtr m a).toNat + 40 * (vecLen m a).toNat ≤ (env.next m).toNat)
    (hP8 : (vecPtr m a).toNat % 8 = 0)
    (h78 : 0 < k → ∀ R M, OInvF env fs m top ret regs D (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩)
    (h130 : ∀ R M, IInvF env fs m top ret regs D Hw j k a T f (q - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (JRegs top D regs R ∧ R .x23 = R .x27 + 40#64) → R .x19 = a → (R .x24).toNat = j →
      (R .x25).toNat = k + 1 → R .x26 = vecLen m a → (R .x21).toNat = 40 * q →
      (R .x22).toNat = (vecPtr m a).toNat + 40 * (vecLen m a).toNat → (R .x27).toNat = (vecPtr m a).toNat + 40 * t →
      (R .x20).toNat = T.toNat + 40 * t → t + q = (vecLen m a).toNat → 0 < q →
      M.getMem (top + 18446744073709551448#64) = T →
      (M.getMem (top + 18446744073709551456#64)).toNat = (regs .x11).toNat + 24 * (regs .x12).toNat →
      Hw.toNat ≤ T.toNat → T.toNat + 40 * (vecLen m a).toNat ≤ (env.next M).toNat → T.toNat % 8 = 0 →
      Blk env m D (regs .x12).toNat M → DoneT env M D (regs .x12).toNat j Hw.toNat →
      MemOk env m top ret regs Tactic.F M →
      TermsT env M T t → VecT env M (top + 18446744073709551472#64) 8 → CapsT m M (regs .x11) D j →
      TermsF f (T + BitVec.ofNat 64 (40 * (vecLen m a).toNat)) (env.next M) T t M →
      DF fs D (regs .x12).toNat Hw j M →
      CloneAt M (top + 18446744073709551472#64) (T + BitVec.ofNat 64 (40 * (vecLen m a).toNat)) (env.next M) x.1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 144, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR h19 h24 h25 h26 h21 h22 h27 h20 htq hq sT s23 hHT hT2 hT8 hB hdone hM hterms hV hC hTF hd hCl
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, -, -, -, -, -⟩ := id hAF.1
  obtain ⟨b1, b2, b3⟩ := id hB
  have hge := hW.next_ge
  have hnM := hM.2.1.2.1
  have hnm := hM.2.1.1
  have hW1 := hW.heapEnd_le
  have hcM : M.code = m.code := hM.2.2.2
  have hTm : (env.next m).toNat ≤ T.toNat := by omega
  have hx27 : R .x27 = vecPtr m a + BitVec.ofNat 64 (40 * t) :=
    BitVec.eq_of_toNat_eq (by rw [h27, toNat_add_ofNat (by omega)])
  rw [← hx27] at hsrc
  obtain ⟨-, -, -, he0, he1, -⟩ := src_of (S := top) hsrc (by omega) (by omega) (hAF.keep hM)
    (by have := hAF.2.2.2; omega)
  obtain ⟨m7, n7, sT7, s237, ht7, hd7⟩ := term_mem (A := R .x20) (u1 := M.getMem (R .x27 + 24#64))
    (u2 := M.getMem (R .x27 + 32#64)) (e0 := M.getMem (R .x27 + 24#64)) (e1 := M.getMem (R .x27 + 32#64)) hstk hge hM
    hV h20 (by omega : t < (vecLen m a).toNat) hTm hHT hT2 hT8 hterms hdone hDH (by omega)
  have hval : True → TermsF f (T + BitVec.ofNat 64 (40 * (vecLen m a).toNat)) (env.next M) T t M ∧
      DF fs D (regs .x12).toNat Hw j M ∧
      CloneAt M (top + 18446744073709551472#64) (T + BitVec.ofNat 64 (40 * (vecLen m a).toNat)) (env.next M) x.1 ∧
      M.getMem (R .x27 + 24#64) = (Model.limbs x.2).1 ∧ M.getMem (R .x27 + 32#64) = (Model.limbs x.2).2 :=
    fun _ => ⟨hTF, hd, hCl, he0, he1⟩
  have w24 : (R .x27 + 24#64).toNat = (R .x27).toNat + 24 := toNat_add_ofNat (by omega)
  have w32 : (R .x27 + 32#64).toNat = (R .x27).toNat + 32 := toNat_add_ofNat (by omega)
  have v8 : (R .x20 + 8#64).toNat = (R .x20).toNat + 8 := toNat_add_ofNat (by omega)
  have v16 : (R .x20 + 16#64).toNat = (R .x20).toNat + 16 := toNat_add_ofNat (by omega)
  have v24 : (R .x20 + 24#64).toNat = (R .x20).toNat + 24 := toNat_add_ofNat (by omega)
  have v32 : (R .x20 + 32#64).toNat = (R .x20).toNat + 32 := toNat_add_ofNat (by omega)
  have e20 : (R .x20 + 40#64).toNat = T.toNat + 40 * (t + 1) := by rw [toNat_add_ofNat (by omega)]; omega
  have e27 : (R .x27 + 40#64).toNat = (vecPtr m a).toNat + 40 * (t + 1) := by rw [toNat_add_ofNat (by omega)]; omega
  have e21 : (R .x21 + 18446744073709551576#64).toNat = 40 * (q - 1) := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hback := backF hp hL hk hAF hf hfl (t := t + 1) (q := q - 1) ha hjk hDH hFL40 h78 h130
  have hDj : D.toNat + 24 * j < 2 ^ 64 := by omega
  have e120 := es (top := top) (c := 18446744073709551496#64) (k := 120) rfl (by omega)
  have e112 := es (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  clear hV hdone hterms hTF hd hCl hsrc he0 he1 hx27 hAF h78 h130 hk hf hfl hs1 hs2
  rv_introT hR
  rv_symT hp stop [174] with [hL]
  obtain ⟨hTF, hd, hCl, he0, he1⟩ := hval trivial
  obtain ⟨hv1, hv2⟩ := term_vals (fs := fs) (A := R .x20) (u1 := M.getMem (R .x27 + 24#64))
    (u2 := M.getMem (R .x27 + 32#64)) (e0 := M.getMem (R .x27 + 24#64)) (e1 := M.getMem (R .x27 + 32#64)) hstk
    hnM h20 (by omega : t < (vecLen m a).toNat) hHT hT2 hDH (by omega) hTF hd hCl hx he0 he1
  rw [← n7] at hv1
  refine hback _ _ rfl ⟨⟨⟨⟨rfl, rfl, rfl, rfl⟩, h19, h24, h25, h26, e21, h22, sT7.trans sT, by rw [s237]; exact s23,
    hHT, by rw [n7]; exact hT2, hT8, ⟨b1, by rw [n7]; exact b2, b3⟩, hd7, m7, by omega, e27, e20, ht7⟩, ?_⟩, hv1, hv2⟩
  refine ((((((hC.setMem hDj ?_).setMem hDj ?_).setMem hDj ?_).setMem hDj ?_).setMem hDj ?_).setMem hDj ?_).setMem
    hDj ?_
  all_goals (try simp only [v8, v16, v24, v32, e120, e112])
  all_goals omega

end Rv64mc.Proof.Layout.CloneFormsF
