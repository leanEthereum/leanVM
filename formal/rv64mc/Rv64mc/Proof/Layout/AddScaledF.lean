/-
  Rv64mc.Proof.Layout.AddScaledF

  `Form::add_scaled(&mut self, other, weight)` computes `Model.addScaledRust`: with `self` holding the terms of
  `f` (`AddScaledVals.SelfV`), `other`'s terms `os` in a region apart from what `add_scaled` writes (`OthV`) and the
  weight's limbs, `self` holds `addScaledRust f ⟨os⟩ w` at the return. `AddScaledT`'s parts again, each with the
  terms `self` holds so far: the search's index is `Model.partitionPointRust` (`AddScaledSearchF`), an equal
  monomial (`memcmp`) gets the weighted coefficient (`AddScaledVals.selfV_coef`), any other is cloned
  (`CloneUsizeF`) and inserted there (`AddScaledVals.selfV_store`), as `Model.addTermRust` does.

  The weight's limbs are read from the two stack slots the prologue saves them in (`WtOk`, part of the outer
  loop's invariant `OInvF`); `PreF`'s conjuncts past `AddScaledT.PreT` are sealed (`Hide`, `ExtraF`) for the run
  of the entry (`totalS`).

  ## Main definitions

  * `OthV`, `step`, `PreF`, `PostF`, `SpecF`, `specW`, `WtOk`, `OInvF`, `ExtraF`

  ## Main results

  * `after_cm_vals`, `grow_vals`, `merge_vals`: the values across the clone and the product, `grow_one`, the
    coefficient's stores
  * `exitF`, `storeF`, `moveF`, `insF`, `at116F`, `at108F`, `outerF`, `totalS`, `totalF`
-/

import Rv64mc.Proof.Layout.AddScaledT
import Rv64mc.Proof.Layout.AddScaledVals
import Rv64mc.Proof.Runtime.CloneUsizeF

namespace Rv64mc.Proof.Layout.AddScaledF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.GrowOneT (GrowOneSpecT)
open Rv64mc.Proof.Runtime.MemcmpT (MemcmpSpecT)
open Rv64mc.Proof.Runtime.MemmoveT (MemmoveSpecT)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Layout.PairT (KeptOrFresh)
open Rv64mc.Proof.Layout.AddScaledSearchT (SKeep inWin_word sh40 sh40' termT)
open Rv64mc.Proof.Layout.AddScaledT
open Rv64mc.Proof.Layout.AddScaledVals
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Gen.Verifier.Layout.Form.AddScaled (Link tmpl)
open LeanVM.Protocol.Verifier (Form)
open LeanVM.Parameters (E)

/-- **`other`'s terms `os`** from `a1`, in `[lo2, hi2)` below `NEXT`, their indices below `2^64`, the region apart
    from `self`'s header `a` and from its terms' buffer at the entry. -/
def OthV (env : Env) (lo2 hi2 a a1 : Word) (m : MachineState) (os : List (List Nat × E)) : Prop :=
  ElemsAt Layouts.VecUsizeE.byteSize (TermIn lo2 hi2) m a1 os ∧ hi2.toNat ≤ (env.next m).toNat ∧
    (∀ t ∈ os, ∀ i ∈ t.1, i < 2 ^ 64) ∧ (hi2.toNat ≤ a.toNat ∨ a.toNat + 24 ≤ lo2.toNat) ∧
    ((vecCap m a).toNat = 0 ∨ hi2.toNat ≤ (vecPtr m a).toNat ∨
      (vecPtr m a).toNat + 40 * (vecCap m a).toNat ≤ lo2.toNat)

/-- The step `add_scaled` takes per term of `other`, weighted by `w`. -/
def step (w : E) (acc : List (List Nat × E)) (t : List Nat × E) : List (List Nat × E) :=
  Model.addTermRust acc t.1 (w * t.2)

/-- **The functional precondition**: `AddScaledT.PreT`, `self` holding `f`'s terms in `[lo, NEXT)`, `other`'s
    terms `os` (`OthV`), the weight's limbs in `a3`, `a4`. -/
def PreF (env : Env) (f : Form) (os : List (List Nat × E)) (w : E) (lo lo2 hi2 : Word) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreT env regs m ∧ SelfV env lo (regs .x10) m f.terms ∧ lo.toNat ≤ (env.next m).toNat ∧
    OthV env lo2 hi2 (regs .x10) (regs .x11) m os ∧ (regs .x12).toNat = os.length ∧
    regs .x13 = (Model.limbs w).1 ∧ regs .x14 = (Model.limbs w).2

/-- **The functional postcondition**: `AddScaledT.PostT`, `self` holding `addScaledRust f ⟨os⟩ w`. -/
def PostF (env : Env) (f : Form) (os : List (List Nat × E)) (w : E) (lo : Word) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ SelfV env lo (regs .x10) m' (Model.addScaledRust f ⟨os⟩ w).terms

/-- **The functional total contract of `Form::add_scaled`.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ f os w lo lo2 hi2, HoldsT env p i need (PreF env f os w lo lo2 hi2) (PostF env f os w lo) OutT AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ f os w lo lo2 hi2, HoldsW env p i need (PreF env f os w lo lo2 hi2) (PostF env f os w lo) OutT

theorem ofF {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  fun f os w lo lo2 hi2 => (h f os w lo lo2 hi2).holds_abort_code

variable {env : Env}

/-! ## `other`'s terms -/

/-- **`other`'s region is kept** in any memory `MemOk` reaches. -/
theorem oth_region {m M : MachineState} {top ret lo2 hi2 : Word} {regs : Reg → Word} {os : List (List Nat × E)}
    (hA : Args env m top regs) (hM : MemOk env m top ret regs M) (hO : OthV env lo2 hi2 (regs .x10) (regs .x11) m os) :
    ∀ b : Word, lo2.toNat ≤ b.toNat → b.toNat < hi2.toNat → M.getMem b = m.getMem b := by
  intro b h1 h2
  have hlay := env.layout
  obtain ⟨-, hW, -, -, -, -, -, -, -, -⟩ := hA
  obtain ⟨-, hh, -, hha, hhb⟩ := hO
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := hM.2.1.1.trans hM.2.1.2.1
  refine hM.2.1.getMem_below_next hnx (by omega) fun ho => ?_
  simp only [OutT, InRange] at ho
  rcases ho with ⟨o1, o2⟩ | ⟨o1, o2⟩
  · omega
  · rcases hhb with h | h | h
    · rw [h] at o2; omega
    · omega
    · omega

/-- **`other`'s term `t`** in any memory `MemOk` reaches. -/
theorem oth_term {m M : MachineState} {top ret lo2 hi2 : Word} {regs : Reg → Word} {os : List (List Nat × E)}
    (hA : Args env m top regs) (hM : MemOk env m top ret regs M) (hO : OthV env lo2 hi2 (regs .x10) (regs .x11) m os)
    (hlen : (regs .x12).toNat = os.length) {t : Nat} (ht : t < os.length) :
    TermIn lo2 hi2 M (regs .x11 + BitVec.ofNat 64 (40 * t)) os[t] := by
  have hlay := env.layout
  have hT := hO.1.2 t ht
  simp only [Layouts.VecUsizeE.byteSize] at hT
  have hbnd := hO.1.1
  simp only [Layouts.VecUsizeE.byteSize] at hbnd
  have hmn := termIn_mono hT
  refine termIn_copy hT (fun o ho _ => oth_kept hA hM _ ?_ ?_) (fun k hk => oth_region hA hM hO _ ?_ ?_)
  · rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]; omega
  · rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    have := Nat.mul_le_mul_left 40 (show t + 1 ≤ os.length by omega); omega
  · have := hmn.2.resolve_left (by omega); rw [toNat_add_ofNat (by omega)]; omega
  · have := hmn.2.resolve_left (by omega); rw [toNat_add_ofNat (by omega)]; omega

/-! ## The return -/

set_option rv_sym.heap true in
/-- **The return**, from instruction 162 (pc 324): `self` holding `addScaledRust f ⟨os⟩ w`. -/
theorem exitF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {f : Form} {os : List (List Nat × E)} {w : E} {lo : Word}
    (hk : ∀ r' m', HoldsT.post env (PostF env f os w lo) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hA : Args env m top regs) :
    ∀ R M, R .x2 = top + 18446744073709551472#64 → MemOk env m top ret regs M → FormT env M (regs .x10) →
      KeptOrFresh env m M (regs .x10) → SelfV env lo (regs .x10) M (Model.addScaledRust f ⟨os⟩ w).terms →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 324, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hM hF hkf hV
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, -⟩ := hA
  obtain ⟨⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13⟩, hF0, hS0, hc0⟩ := hM
  have := hW.nextAddr_ge
  have hV' : True → SelfV env lo (regs .x10) M (Model.addScaledRust f ⟨os⟩ w).terms := fun _ => hV
  clear hV
  rv_introT hR
  rv_symT hp
  · have h := hF.1.2.2
    rwa [vecLen_eq, vecCap_eq] at h
  · exact hF.2
  · rw [← vecPtr_eq, ← vecPtr_eq, ← vecCap_eq, ← vecCap_eq]; exact hkf
  · exact (hV' trivial).1
  · have h := (hV' trivial).2; rwa [vecPtr_eq, vecCap_eq] at h

/-- The weight's limbs in their two slots, `top - 144` and `top - 136`, where the prologue saved `a3` and `a4`. -/
def WtOk (M : MachineState) (top : Word) (w : E) : Prop :=
  M.getMem (top + 18446744073709551472#64) = (Model.limbs w).1 ∧
    M.getMem (top + 18446744073709551480#64) = (Model.limbs w).2

/-- **The weight's slots kept** by a memory agreeing on `[top - 144, top - 128)`. -/
theorem wtOk_keep {M M' : MachineState} {top : Word} {w : E} (h : WtOk M top w) (hlim : 144 ≤ top.toNat)
    (hk : ∀ b : Word, top.toNat - 144 ≤ b.toNat → b.toNat < top.toNat - 128 → M'.getMem b = M.getMem b) :
    WtOk M' top w := by
  have e1 := CloneFormsT.es (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have e2 := CloneFormsT.es (top := top) (c := 18446744073709551480#64) (k := 136) rfl (by omega)
  exact ⟨(hk _ (by omega) (by omega)).trans h.1, (hk _ (by omega) (by omega)).trans h.2⟩

/-- **The outer loop's head** with `k + 1` of `other`'s terms left, from term `t`: `OInv`, `self` holding the
    terms after `t` steps. -/
def OInvF (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (f : Form)
    (os : List (List Nat × E)) (w : E) (lo : Word) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551472#64 ∧ R .x18 = regs .x10 ∧ R .x23 = 1#64 ∧ R .x24 = M.getMem (regs .x10 + 8#64) ∧
    (R .x22).toNat = (regs .x11).toNat + 40 * (regs .x12).toNat ∧
    ∃ t, t + k + 1 = (regs .x12).toNat ∧ (R .x19).toNat = (regs .x11).toNat + 40 * t ∧
      MemOk env m top ret regs M ∧ FormT env M (regs .x10) ∧ KeptOrFresh env m M (regs .x10) ∧
      SelfV env lo (regs .x10) M ((os.take t).foldl (step w) f.terms) ∧ WtOk M top w

set_option rv_sym.heap true in
/-- **The new term's stores**, from instruction 116 (pc 232): the clone's header and the weighted coefficient at
    `T = P + 40 j`, the length one more, then the next of `other`'s terms (25) or the return. -/
theorem storeF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {f : Form} {os : List (List Nat × E)} {w : E} {lo : Word}
    (hk : ∀ r' m', HoldsT.post env (PostF env f os w lo) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hA : Args env m top regs) {k t : Nat}
    (hlen : (regs .x12).toNat = os.length)
    (h50 : 0 < k → ∀ R M, OInvF env m top ret regs f os w lo (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 50, ret, top⟩ :: rest, R, M⟩)
    {acc : List (List Nat × E)} {mo : List Nat} {c : E} :
    ∀ (R : Reg → Word) (M : MachineState) (P n T : Word) (j : Nat),
      R .x2 = top + 18446744073709551472#64 → R .x18 = regs .x10 → R .x23 = 1#64 → R .x24 = P → R .x25 = n →
      R .x21 = T → (R .x22).toNat = (regs .x11).toNat + 40 * (regs .x12).toNat →
      (R .x26).toNat = (regs .x11).toNat + 40 * (t + 1) → t + k + 1 = (regs .x12).toNat →
      T.toNat = P.toNat + 40 * j → j ≤ n.toNat →
      MemOk env m top ret regs M → KeptOrFresh env m M (regs .x10) → VecT env M (regs .x10) 40 →
      M.getMem (regs .x10 + 8#64) = P → M.getMem (regs .x10 + 16#64) = n → n.toNat < (M.getMem (regs .x10)).toNat →
      GapT env M P n.toNat j → VecT env M (top + 18446744073709551488#64) 8 →
      GapV env lo (regs .x10) M acc j → CloneV env lo (regs .x10) M (top + 18446744073709551488#64) mo →
      R .x19 = (Model.limbs c).1 → R .x20 = (Model.limbs c).2 → acc.length = n.toNat →
      acc.insertIdx j (mo, c) = (os.take (t + 1)).foldl (step w) f.terms → WtOk M top w →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 232, ret, top⟩ :: rest, R, M⟩ := by
  intro R M P n T j k2 k18 k23 k24 k25 k21 h22 h26 htk hT hj hM hkf hV hP hn hcap hgap hC hGV hCV h19 h20 hal hacc
    hwt
  have hR := And.intro k2 (And.intro k18 (And.intro k23 (And.intro k24 (And.intro k25 k21))))
  clear k2 k18 k23 k24 k25 k21
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, hpre⟩ := id hA
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hcM : M.code = m.code := hM.2.2.2
  have hnM := hM.2.1.2.1
  have hnm := hM.2.1.1
  obtain ⟨-, -, hbuf, hcap63⟩ := hV.2.1
  rw [rvCapAt_eq, rvPtrAt_eq, hP] at hbuf
  rw [rvCapAt_eq] at hcap63
  obtain ⟨hP1, hP2, hP8⟩ : 0x10000000 ≤ P.toNat ∧ P.toNat + 40 * (M.getMem (regs .x10)).toNat ≤ (env.next M).toNat ∧
      P.toNat % 8 = 0 := by
    rcases hbuf with h | ⟨h1, h2, h3⟩
    · omega
    · unfold Env.Live at h2; exact ⟨h1, by omega, h3⟩
  have e8 : (T + 8#64).toNat = T.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (T + 16#64).toNat = T.toNat + 16 := toNat_add_ofNat (by omega)
  have e24 : (T + 24#64).toNat = T.toNat + 24 := toNat_add_ofNat (by omega)
  have e32 : (T + 32#64).toNat = T.toNat + 32 := toNat_add_ofNat (by omega)
  have wa16 : inWindow (regs .x10 + 16#64) 8 = true := inWin_word hV.1 (by decide) hW1 this
  have ha8 : (regs .x10).toNat % 8 = 0 := hV.2.1.2.1
  have hlt := vecT_lt hV
  have a16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have s8 : top + 18446744073709551488#64 + 8#64 = top + 18446744073709551496#64 := by rw [BitVec.add_assoc]; rfl
  have s16 : top + 18446744073709551488#64 + 16#64 = top + 18446744073709551504#64 := by rw [BitVec.add_assoc]; rfl
  have htm := term_mem (S := top + 18446744073709551488#64) (v3 := R .x19) (v4 := R .x20) hstk hA hM hkf hV hP
    hcap hT hj hgap hC
  rw [s8, s16] at htm
  obtain ⟨m6, n6, g8, hF6, hkf6⟩ := htm
  have hha : (regs .x10).toNat + 24 ≤ (vecPtr M (regs .x10)).toNat ∨
      (vecPtr M (regs .x10)).toNat + 40 * (vecCap M (regs .x10)).toNat ≤ (regs .x10).toNat := by
    have h := hdr_apart hA hM hkf hV
    rw [vecPtr_eq, vecCap_eq]
    rcases h with h | h
    · omega
    · unfold PairT.Apart at h; omega
  have hSV := selfV_store (T := T) (n := n) (c := c) hGV hCV (by rw [vecPtr_eq, hP]; exact hT) hal.symm hha
    (vecT_lt hV) (by rw [s8, s16, ← h19, ← h20]; exact n6)
  rw [s8, s16, ← h19, ← h20, hacc] at hSV
  have hwt6 : WtOk ((((((M.setMem (T + 32#64) (R .x20)).setMem T (M.getMem (top + 18446744073709551488#64))).setMem
      (T + 8#64) (M.getMem (top + 18446744073709551496#64))).setMem (T + 16#64)
      (M.getMem (top + 18446744073709551504#64))).setMem (T + 24#64) (R .x19)).setMem (regs .x10 + 16#64)
      (n + 1#64)) top w := by
    refine wtOk_keep hwt (by omega) fun b h1 h2 => ?_
    obtain ⟨-, -, -, hx2, -, hown, -⟩ := id hA
    rw [hx2] at hown
    have hlt := vecT_lt hV
    have ne : ∀ y : Word, b.toNat ≠ y.toNat → b ≠ y := fun y hby e => hby (by rw [e])
    rw [MachineState.getMem_setMem_ne (ne _ (by rw [a16]; rcases hown.1 with h | h <;> omega)),
      MachineState.getMem_setMem_ne (ne _ (by omega)), MachineState.getMem_setMem_ne (ne _ (by omega)),
      MachineState.getMem_setMem_ne (ne _ (by omega)), MachineState.getMem_setMem_ne (ne _ (by omega)),
      MachineState.getMem_setMem_ne (ne _ (by omega))]
  have hex := exitF hp hk hA
  have e1 : (n + 1#64).toNat = n.toNat + 1 := toNat_add_ofNat (by omega)
  have hSV' : True → _ := fun _ => hSV
  have hwt6' : True → _ := fun _ => hwt6
  clear hV hgap hC hM hkf hbuf hpre hA hk hSV hGV hCV hacc hwt hwt6
  rv_introT hR
  rv_symT hp stop [50, 324]
  · have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h26, h22]; omega)) hc
      · exact h
    clear hc
    exact h50 hk0 _ _ ⟨rfl, rfl, rfl, g8.symm, h22, t + 1, by omega, h26, m6, hF6, hkf6, hSV' trivial, hwt6' trivial⟩
  · have hk0 : k = 0 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact h
      · exact absurd (by rw [hc]) (show (R .x26).toNat ≠ (R .x22).toNat by omega)
    have hSV := hSV' trivial
    rw [show t + 1 = os.length by omega, List.take_length] at hSV
    exact hex _ _ rfl m6 hF6 hkf6 hSV


set_option rv_sym.heap true in
/-- **The later terms moved one place up**, from instruction 104 (pc 208), the buffer with room: `memmove` of the
    terms from `j` to the length `n` one term up, then the new term's stores. -/
theorem moveF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 144 + needM ≤ need) (hmv : MemmoveSpecT env p L.memmove.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs) {X22 X26 : Word}
    {f : Form} {os : List (List Nat × E)} {wt : E} {lo : Word} {t : Nat} {acc : List (List Nat × E)}
    {mo : List Nat} {c : E}
    (h232 : ∀ (R : Reg → Word) (M : MachineState) (P n T : Word) (j : Nat),
      R .x2 = top + 18446744073709551472#64 → R .x18 = regs .x10 → R .x23 = 1#64 → R .x24 = P → R .x25 = n →
      R .x21 = T → R .x22 = X22 → R .x26 = X26 →
      T.toNat = P.toNat + 40 * j → j ≤ n.toNat →
      MemOk env m top ret regs M → KeptOrFresh env m M (regs .x10) → VecT env M (regs .x10) 40 →
      M.getMem (regs .x10 + 8#64) = P → M.getMem (regs .x10 + 16#64) = n → n.toNat < (M.getMem (regs .x10)).toNat →
      GapT env M P n.toNat j → VecT env M (top + 18446744073709551488#64) 8 →
      GapV env lo (regs .x10) M acc j → CloneV env lo (regs .x10) M (top + 18446744073709551488#64) mo →
      R .x19 = (Model.limbs c).1 → R .x20 = (Model.limbs c).2 → acc.length = n.toNat →
      acc.insertIdx j (mo, c) = (os.take (t + 1)).foldl (step wt) f.terms → WtOk M top wt →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 232, ret, top⟩ :: rest, R, M⟩) :
    ∀ (R : Reg → Word) (M : MachineState) (n w : Word),
      R .x2 = top + 18446744073709551472#64 → R .x18 = regs .x10 → R .x23 = 1#64 → R .x25 = n →
      R .x27 = w → R .x21 = w <<< 3 → R .x8 = w <<< 5 → R .x22 = X22 → R .x26 = X26 → w.toNat ≤ n.toNat →
      MemOk env m top ret regs M → KeptOrFresh env m M (regs .x10) → FormT env M (regs .x10) →
      M.getMem (regs .x10 + 16#64) = n → n.toNat < (M.getMem (regs .x10)).toNat →
      VecT env M (top + 18446744073709551488#64) 8 →
      SelfV env lo (regs .x10) M acc → lo.toNat ≤ (env.next M).toNat →
      CloneV env lo (regs .x10) M (top + 18446744073709551488#64) mo →
      R .x19 = (Model.limbs c).1 → R .x20 = (Model.limbs c).2 → acc.length = n.toNat →
      acc.insertIdx w.toNat (mo, c) = (os.take (t + 1)).foldl (step wt) f.terms → WtOk M top wt →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 208, ret, top⟩ :: rest, R, M⟩ := by
  intro R M n w k2 k18 k23 k25 k27 k21 k8 k22 k26 hw hM hkf hF hn hcap hC hSV hlo hCV h19 h20 hal hacc hwt
  have hR := And.intro k2 (And.intro k18 (And.intro k23 (And.intro k25 (And.intro k27 (And.intro k21
    (And.intro k8 (And.intro k22 k26)))))))
  clear k2 k18 k23 k25 k27 k21 k8 k22 k26
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, -⟩ := id hA
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hcM : M.code = m.code := hM.2.2.2
  have hnM := hM.2.1.2.1
  have hnm := hM.2.1.1
  have hS : env.Static M := hM.2.2.1
  have hlt := vecT_lt hF.1
  have hnl := hF.2
  rw [vecPtr_eq, vecLen_eq, hn] at hnl
  obtain ⟨hP1, hP2, hP8⟩ := (buf_foot hF.1).resolve_left (by omega)
  have hcap63 := hF.1.2.1.2.2.2
  rw [rvCapAt_eq] at hcap63
  have e40 : (w <<< 5 + w <<< 3).toNat = 40 * w.toNat := sh40' (by omega)
  have eT : (M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3)).toNat =
      (M.getMem (regs .x10 + 8#64)).toNat + 40 * w.toNat := by rw [BitVec.toNat_add, e40]; omega
  have eD : (M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3) + 40#64).toNat =
      (M.getMem (regs .x10 + 8#64)).toNat + 40 * w.toNat + 40 := by rw [toNat_add_ofNat (by omega), eT]
  have eN : ((n - w) <<< 5 + (n - w) <<< 3).toNat = 40 * (n.toNat - w.toNat) := by
    rw [sh40' (by rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 hw)]; omega),
      BitVec.toNat_sub_of_le (BitVec.le_def.2 hw)]
  have hC' : True → VecT env M (top + 18446744073709551488#64) 8 := fun _ => hC
  have hF' : True → FormT env M (regs .x10) := fun _ => hF
  have hM' : True → MemOk env m top ret regs M := fun _ => hM
  have hkf' : True → KeptOrFresh env m M (regs .x10) := fun _ => hkf
  have hnl' : True → TermsT env M (M.getMem (regs .x10 + 8#64)) n.toNat := fun _ => hnl
  have hA' : True → Args env m top regs := fun _ => hA
  have wa8 : inWindow (regs .x10 + 8#64) 8 = true := inWin_word hF.1.1 (by decide) hW1 this
  have ha8 : (regs .x10).toNat % 8 = 0 := hF.1.2.1.2.1
  have a8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e144 := CloneFormsT.es (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have e128 := CloneFormsT.es (top := top) (c := 18446744073709551488#64) (k := 128) rfl (by omega)
  have hSV' : True → SelfV env lo (regs .x10) M acc := fun _ => hSV
  have hCV' : True → CloneV env lo (regs .x10) M (top + 18446744073709551488#64) mo := fun _ => hCV
  have hwt' : True → WtOk M top wt := fun _ => hwt
  clear hC hF hM hkf hnl hA hSV hCV hwt
  rv_introT hR
  rv_symT hp stop [232] with [hL] using [hmv]
  · exact wa8
  · -- no later terms: `j = n`
    rw [BitVec.le_def] at hc
    have hwn : w.toNat = acc.length := by omega
    have hGV := gapV_of_selfV (hSV' trivial) (by rw [vecCap_eq]; omega) (by
      have := (selfV_parts (hSV' trivial)).2.2.2.1
      rw [vecCap_eq] at this; exact (this.resolve_left (by omega)).1)
    rw [← hwn] at hGV
    exact h232 _ _ _ n _ w.toNat rfl rfl rfl rfl rfl rfl rfl rfl eT hw (hM' trivial) (hkf' trivial) (hF' trivial).1 rfl
      hn hcap (fun t ht htj => hnl' trivial t (by omega)) (hC' trivial) hGV (hCV' trivial) h19 h20 hal hacc
      (hwt' trivial)
  · exact fun h => absurd h (by decide)
  · rw [BitVec.lt_def] at hc
    right
    unfold OffStack
    rw [inWindow_iff, eD, eN, eT]
    omega
  · -- after the move
    rw [BitVec.lt_def] at hc
    have hwn : w.toNat < n.toNat := by omega
    obtain ⟨hm1, n1, g0, g8, g16, hgap, hC1⟩ := move_mem (Src := M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3))
      (j := w.toNat) (n := n.toNat) hstk (hA' trivial) (hM' trivial) (hkf' trivial) (hF' trivial) rfl (by rw [hn])
      hcap hwn eT (by rw [e128]; omega) (hC' trivial) hret1_14
      (fun b hb => by
        have h : DwordsOf (M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3) + 40#64)
          ((n - w) <<< 5 + (n - w) <<< 3).toNat b := hb
        rwa [eN] at h) hret1_15 hret1_19 (by rw [← eN]; exact hret1_17)
    have hkf1 : KeptOrFresh env m m1 (regs .x10) := by
      have ep : vecPtr m1 (regs .x10) = vecPtr M (regs .x10) := g8
      have ec : vecCap m1 (regs .x10) = vecCap M (regs .x10) := by rw [vecCap_eq, vecCap_eq]; exact g0
      unfold KeptOrFresh; rw [ep, ec]; exact hkf' trivial
    have hV1 : VecT env m1 (regs .x10) 40 := by
      obtain ⟨w1, w2, w3⟩ := (hF' trivial).1
      refine ⟨w1, w2.keep (by rw [rvCapAt_eq]; exact g0) (by rw [rvPtrAt_eq]; exact g8) n1, ?_⟩
      rw [vecLen_eq, vecCap_eq, g16, g0]; rwa [vecLen_eq, vecCap_eq] at w3
    -- the values: the later terms one slot up, the clone kept
    have hSV := hSV' trivial
    have hCV := hCV' trivial
    have hlen := hal
    have hP0 : vecPtr M (regs .x10) = M.getMem (regs .x10 + 8#64) := vecPtr_eq _ _
    have hC0 : (vecCap M (regs .x10)).toNat = (M.getMem (regs .x10)).toNat := by rw [vecCap_eq]
    have e40 : w <<< 5 + w <<< 3 = BitVec.ofNat 64 (40 * w.toNat) := sh40 (by omega)
    have hD8 : (M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3) + 40#64).toNat % 8 = 0 := by rw [eD]; omega
    have kq : ∀ b : Word, (b.toNat < (env.next M).toNat ∨ top.toNat - 144 ≤ b.toNat) →
        (b.toNat < (M.getMem (regs .x10 + 8#64)).toNat + 40 * w.toNat + 40 ∨
          (M.getMem (regs .x10 + 8#64)).toNat + 40 * (n.toNat + 1) ≤ b.toNat) → m1.getMem b = M.getMem b := by
      intro b h1 h2
      have hno : ¬ DwordsOf (M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3) + 40#64)
          ((n - w) <<< 5 + (n - w) <<< 3).toNat b := by
        unfold DwordsOf InRange
        rw [toNat_alignToDword, eN, eD]
        omega
      rcases h1 with h1 | h1
      · exact hret1_14.getMem_below_next (by omega) h1 hno
      · exact hret1_14.getMem_above (by rw [e144]; omega) (by rw [e144]; omega) hno
    have hhdr : ∀ i, i < 3 → m1.getMem (regs .x10 + BitVec.ofNat 64 (8 * i)) =
        M.getMem (regs .x10 + BitVec.ofNat 64 (8 * i)) := fun i hi => by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · simpa using g0
      · exact g8
      · exact g16
    have hGV := gapV_move (j := w.toNat) hSV (by rw [hC0]; omega) (by omega)
      (by
        have := (selfV_parts hSV).2.2.2.1
        rw [hC0, hP0] at this; rw [hP0]; exact (this.resolve_left (by omega)).1)
      (by rw [hP0]; exact hP8)
      (fun k hk => by
        rw [hP0, ← e40]
        exact hret1_17 k (by rw [eN]; omega))
      (fun b h1 h2 => kq b (.inl h1) (by rw [hP0] at h2; omega)) hhdr n1
    have hS3 : ∀ i, i < 3 → m1.getMem (top + 18446744073709551488#64 + BitVec.ofNat 64 (8 * i)) =
        M.getMem (top + 18446744073709551488#64 + BitVec.ofNat 64 (8 * i)) := fun i hi =>
      kq _ (.inr (by rw [toNat_add_ofNat (by rw [e128]; omega), e128]; omega))
        (.inr (by rw [toNat_add_ofNat (by rw [e128]; omega), e128]; omega))
    have hCV1 : CloneV env lo (regs .x10) m1 (top + 18446744073709551488#64) mo := by
      refine cloneV_move hCV hS3 (fun k hk => ?_) n1 (.inl ⟨by rw [vecPtr_eq, vecPtr_eq]; exact g8,
        by rw [vecCap_eq, vecCap_eq]; exact g0⟩)
      obtain ⟨qc, capc, hv, hb, hbd, hsep⟩ := hCV
      have hq : vecPtr M (top + 18446744073709551488#64) = qc := hv.ptr_eq
      have hr : qc.toNat + 8 * mo.length ≤ (env.next M).toNat := by
        rcases hb with hb | ⟨-, hb2⟩
        · have := hv.len_le; omega
        · have := Nat.mul_le_mul_left 8 hv.len_le; omega
      have hsep := hsep.resolve_left (by omega)
      rw [hq]
      refine kq _ (.inl (by rw [toNat_add_ofNat (by omega)]; omega)) ?_
      rw [toNat_add_ofNat (by omega)]
      rw [hP0, hC0] at hsep
      rcases hsep.2 with h | h | h
      · omega
      · left; omega
      · right; have := Nat.mul_le_mul_left 40 (show n.toNat + 1 ≤ (M.getMem (regs .x10)).toNat by omega); omega
    exact h232 _ _ _ n _ w.toNat rfl rfl rfl rfl rfl rfl rfl rfl eT hw hm1 hkf1 hV1 g8 (g16.trans hn)
      (by rw [g0]; exact hcap) hgap hC1 hGV hCV1 h19 h20 hal hacc
      (wtOk_keep (hwt' trivial) (by omega) fun b h1 h2 => kq b (.inr (by omega)) (.inr (by omega)))


/-! ## The insertion -/

/-- **The values after the clone and the product**: the clone `mo` at `S = top - 128`, `self` still holding `acc`,
    the product `w c`, the weight's slots kept. -/
theorem after_cm_vals {m M m1 m2 : MachineState} {top a o lo lo2 hi2 : Word} {acc : List (List Nat × E)}
    {mo : List Nat} {co wt : E} (hl : env.stackLimit.toNat + 144 ≤ top.toNat)
    (hNm : (env.next m).toNat ≤ (env.next M).toNat)
    (hown : a.toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ a.toNat) (ha : a.toNat + 24 < 2 ^ 64)
    (hSV : SelfV env lo a M acc) (hlo : lo.toNat ≤ (env.next M).toNat) (hO : TermIn lo2 hi2 M o (mo, co))
    (hbd : ∀ i ∈ mo, i < 2 ^ 64) (hwt : WtOk M top wt)
    (hk1 : ∀ x : Word, (x.toNat < (env.next M).toNat ∨ (top + 18446744073709551472#64).toNat ≤ x.toNat) →
      ¬ InRange (top + 18446744073709551488#64) 24 x → m1.getMem x = M.getMem x)
    (hn1 : (env.next M).toNat ≤ (env.next m1).toNat) (hnx1 : (env.next m1).toNat ≤ env.heapEnd.toNat)
    (hlen1 : vecLen m1 (top + 18446744073709551488#64) = M.getMem (o + 16#64))
    (hfr1 : (M.getMem (o + 16#64)).toNat = 0 ∨
      env.Fresh M m1 (vecPtr m1 (top + 18446744073709551488#64)) ((M.getMem (o + 16#64)).toNat * 8))
    (hdst : WordsAt m1 (vecPtr m1 (top + 18446744073709551488#64)) (mo.map (BitVec.ofNat 64)) ∧
      vecCap m1 (top + 18446744073709551488#64) = M.getMem (o + 16#64))
    (hk2 : ∀ x : Word, (x.toNat < (env.next m1).toNat ∨ (top + 18446744073709551472#64).toNat ≤ x.toNat) →
      m2.getMem x = m1.getMem x)
    (hn2 : (env.next m1).toNat ≤ (env.next m2).toNat) :
    CloneV env lo a m2 (top + 18446744073709551488#64) mo ∧ SelfV env lo a m2 acc ∧
      Model.eMul (M.getMem (top + 18446744073709551472#64), M.getMem (top + 18446744073709551480#64))
        (M.getMem (o + 24#64), M.getMem (o + 32#64)) = Model.limbs (wt * co) ∧
      WtOk m2 top wt ∧ lo.toNat ≤ (env.next m2).toNat := by
  have hlay := env.layout
  have e144 := CloneFormsT.es (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have e128 := CloneFormsT.es (top := top) (c := 18446744073709551488#64) (k := 128) rfl (by omega)
  obtain ⟨q, cap, hv, hb, he⟩ := id hO
  have hq : M.getMem (o + 8#64) = q := hv.ptr_eq
  have hcl : cap < 2 ^ 63 := hv.cap_lt
  have hll : mo.length ≤ cap := hv.len_le
  have hlenw : M.getMem (o + 16#64) = BitVec.ofNat 64 mo.length := hv.len_eq
  have hlenn : (M.getMem (o + 16#64)).toNat = mo.length := by
    rw [hlenw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- below `NEXT M` or in the frame, outside the clone's header: kept to `m2`
  have k12 : ∀ x : Word, (x.toNat < (env.next M).toNat ∨ top.toNat - 144 ≤ x.toNat) →
      ¬ InRange (top + 18446744073709551488#64) 24 x → m2.getMem x = M.getMem x := fun x h1 h2 => by
    rw [hk2 x (by rw [e144]; omega), hk1 x (by rw [e144]; omega) h2]
  have hhdr : ∀ j, j < 3 → m2.getMem (a + BitVec.ofNat 64 (8 * j)) = M.getMem (a + BitVec.ofNat 64 (8 * j)) :=
    fun j hj => k12 _ (by rw [toNat_add_ofNat (by omega)]; omega) (by
      unfold InRange; rw [e128, toNat_add_ofNat (by omega)]; omega)
  have hSV2 : SelfV env lo a m2 acc :=
    selfV_keep hSV (fun b hb' => k12 b (.inl hb') (by unfold InRange; rw [e128]; omega)) hhdr (by omega)
  -- the clone at `m1`, then `m2`
  have hS1 : (vecPtr m1 a = vecPtr M a ∧ vecCap m1 a = vecCap M a) := by
    have g : ∀ j, j < 3 → m1.getMem (a + BitVec.ofNat 64 (8 * j)) = M.getMem (a + BitVec.ofNat 64 (8 * j)) :=
      fun j hj => hk1 _ (by rw [toNat_add_ofNat (by omega)]; rw [e144]; omega) (by
        unfold InRange; rw [e128, toNat_add_ofNat (by omega)]; omega)
    exact ⟨g 1 (by omega), g 0 (by omega)⟩
  obtain ⟨-, -, -, hreg, -⟩ := selfV_parts hSV
  have hCV1 : CloneV env lo a m1 (top + 18446744073709551488#64) mo := by
    refine cloneV_of (qc := vecPtr m1 (top + 18446744073709551488#64))
      ⟨rfl, by rw [hdst.2, hlenw], by rw [hlen1, hlenw], le_refl _, by omega, hdst.1⟩ ?_ hbd hlo ?_ ?_
    · rcases hfr1 with h | ⟨h1, h2⟩
      · left; omega
      · right; rw [hlenn] at h2; exact ⟨h1, by omega⟩
    · rcases hown with h | h
      · left; omega
      · right; omega
    · rw [hS1.1, hS1.2]; rcases hreg with h | ⟨-, h⟩
      · exact .inl h
      · exact .inr h
  have hCV2 : CloneV env lo a m2 (top + 18446744073709551488#64) mo := by
    obtain ⟨qc, capc, hvc, hbc, -, -⟩ := id hCV1
    have hqc : vecPtr m1 (top + 18446744073709551488#64) = qc := hvc.ptr_eq
    have hr : mo.length = 0 ∨ qc.toNat + 8 * mo.length ≤ (env.next m1).toNat := by
      rcases hbc with hbc | ⟨-, hb2⟩
      · have := hvc.len_le; left; omega
      · have := Nat.mul_le_mul_left 8 hvc.len_le; right; omega
    have hSk : ∀ j, j < 3 → m2.getMem (top + 18446744073709551488#64 + BitVec.ofNat 64 (8 * j)) =
        m1.getMem (top + 18446744073709551488#64 + BitVec.ofNat 64 (8 * j)) := fun j hj => by
      have e : (top + 18446744073709551488#64 + BitVec.ofNat 64 (8 * j)).toNat = top.toNat - 128 + 8 * j := by
        rw [toNat_add_ofNat (by rw [e128]; omega), e128]
      exact hk2 _ (.inr (by rw [e, e144]; omega))
    have hqk : ∀ k, k < mo.length → m2.getMem (vecPtr m1 (top + 18446744073709551488#64) +
        BitVec.ofNat 64 (8 * k)) = m1.getMem (vecPtr m1 (top + 18446744073709551488#64) + BitVec.ofNat 64 (8 * k)) :=
      fun k hk => by
        have hr' := hr.resolve_left (by omega)
        exact hk2 _ (.inl (by rw [hqc, toNat_add_ofNat (by omega)]; omega))
    have g1 : m2.getMem (a + 8#64) = m1.getMem (a + 8#64) := hk2 _ (by rw [toNat_add_ofNat (by omega), e144]; omega)
    have g0 : m2.getMem a = m1.getMem a := hk2 _ (by rw [e144]; omega)
    refine cloneV_move hCV1 hSk hqk hn2 (.inl ⟨g1, ?_⟩)
    unfold vecCap; rw [show a + BitVec.ofNat 64 Layouts.Vec.cap = a from BitVec.add_zero a]; exact g0
  refine ⟨hCV2, hSV2, ?_, ?_, by omega⟩
  · -- the product
    have hmo := termIn_mono hO
    rw [hwt.1, hwt.2]
    unfold EAt at he
    simp only [Layouts.VecUsizeE.f1, Layouts.E.c0, Layouts.E.c1] at he
    rw [add_add, add_add] at he
    rw [he.1, he.2, Model.eMul_eq]
  · exact wtOk_keep hwt (by omega) fun b h1 h2 => k12 b (.inr h1) (by unfold InRange; rw [e128]; omega)

/-- **The values after `grow_one`**: `self` in its new buffer, the clone and the weight's slots kept. -/
theorem grow_vals {m M m3 : MachineState} {top a lo : Word} {acc : List (List Nat × E)} {mo : List Nat} {wt : E}
    {out3 : Word → Prop} (hl : env.stackLimit.toNat + 144 ≤ top.toNat) (hnM : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hNm : (env.next m).toNat ≤ (env.next M).toNat)
    (hown : a.toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ a.toNat) (ha : a.toNat + 24 < 2 ^ 64)
    (hSV : SelfV env lo a M acc) (hlo : lo.toNat ≤ (env.next M).toNat)
    (hCV : CloneV env lo a M (top + 18446744073709551488#64) mo) (hwt : WtOk M top wt)
    (hfull : acc.length = (M.getMem a).toNat)
    (hF3 : env.Frame (top + 18446744073709551472#64) out3 M m3) (hout3 : ∀ b, out3 b → b = a ∨ b = a + 8#64)
    (hg1 : (M.getMem a).toNat + 1 ≤ (m3.getMem a).toNat)
    (hg2 : env.Fresh M m3 (m3.getMem (a + 8#64)) ((m3.getMem a).toNat * 40))
    (hg3 : ∀ k < (M.getMem a).toNat * 40, m3.getByte (m3.getMem (a + 8#64) + BitVec.ofNat 64 k) =
      M.getByte (M.getMem (a + 8#64) + BitVec.ofNat 64 k))
    (hRV : RawVecT env m3 a 40) (hfoot : (M.getMem a).toNat = 0 ∨ (M.getMem (a + 8#64)).toNat % 8 = 0) :
    SelfV env lo a m3 acc ∧ CloneV env lo a m3 (top + 18446744073709551488#64) mo ∧ WtOk m3 top wt ∧
      lo.toNat ≤ (env.next m3).toNat := by
  have hlay := env.layout
  have e144 := CloneFormsT.es (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have e128 := CloneFormsT.es (top := top) (c := 18446744073709551488#64) (k := 128) rfl (by omega)
  have a8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
  have a16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
  -- `grow_one` writes the header's first two words, its stack and fresh memory
  have hk : ∀ b : Word, (b.toNat < (env.next M).toNat ∨ top.toNat - 144 ≤ b.toNat) →
      (b.toNat < a.toNat ∨ a.toNat + 16 ≤ b.toNat) → m3.getMem b = M.getMem b := fun b h1 h2 => by
    have hno : ¬ out3 b := fun ho => by rcases hout3 b ho with e | e <;> rw [e] at h2 <;> omega
    rcases h1 with h1 | h1
    · exact hF3.getMem_below_next hnM h1 hno
    · exact hF3.getMem_above (by rw [e144]; omega) (by rw [e144]; omega) hno
  have hP8 : (m3.getMem (a + 8#64)).toNat % 8 = 0 := by
    have h := hRV.2.2.1
    rw [rvCapAt_eq, rvPtrAt_eq] at h
    rcases h with h | ⟨-, -, h⟩
    · omega
    · exact h
  obtain ⟨hlen, hle, hpb, hreg, hterms⟩ := selfV_parts hSV
  obtain ⟨hf1, hf2⟩ := hg2
  have hcap63 : (m3.getMem a).toNat < 2 ^ 63 := by
    have := hRV.2.2.2; rw [rvCapAt_eq] at this; omega
  refine ⟨?_, ?_, ?_, by have := hF3.1; omega⟩
  · refine selfV_reloc (P' := m3.getMem (a + 8#64)) (cap' := (m3.getMem a).toNat) hSV (vecPtr_eq _ _)
      (BitVec.eq_of_toNat_eq ?_) ?_ ?_ hcap63 hf1 (by omega) ?_ ?_ hlo
    · show (m3.getMem (a + BitVec.ofNat 64 0)).toNat = _
      rw [BitVec.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · show m3.getMem (a + 16#64) = M.getMem (a + 16#64)
      exact hk _ (by rcases hown with h | h <;> omega) (by omega)
    · rw [vecCap_eq] at hle; omega
    · intro t ht o ho ho8
      have hP8M := hfoot.resolve_left (by omega)
      rw [vecPtr_eq] at hpb ⊢
      have hcl : 40 * acc.length ≤ (env.next m3).toNat := by omega
      refine Runtime.GrownWords.getMem_eq_of_getByte ?_ ?_ fun k hk' => ?_
      · rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]; omega
      · rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]; omega
      · rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
          ← BitVec.ofNat_add]
        exact hg3 _ (by have := Nat.mul_le_mul_left 40 (show t + 1 ≤ acc.length by omega); omega)
    · intro b h1 h2
      exact hk b (.inl h1) (by omega)
  · obtain ⟨qc, capc, hvc, hbc, -, hsep⟩ := id hCV
    have hqc : vecPtr M (top + 18446744073709551488#64) = qc := hvc.ptr_eq
    have hr : mo.length = 0 ∨ qc.toNat + 8 * mo.length ≤ (env.next M).toNat := by
      rcases hbc with hbc | ⟨-, hb2⟩
      · have := hvc.len_le; left; omega
      · have := Nat.mul_le_mul_left 8 hvc.len_le; right; omega
    refine cloneV_move hCV (fun j hj => ?_) (fun k hk' => ?_) hF3.1 (.inr (by rw [vecPtr_eq]; exact hf1))
    · have e : (top + 18446744073709551488#64 + BitVec.ofNat 64 (8 * j)).toNat = top.toNat - 128 + 8 * j := by
        rw [toNat_add_ofNat (by rw [e128]; omega), e128]
      exact hk _ (.inr (by rw [e]; omega)) (by rw [e]; rcases hown with h | h <;> omega)
    · have hr' := hr.resolve_left (by omega)
      have hs := (hsep.resolve_left (by omega)).1
      rw [hqc]
      exact hk _ (.inl (by rw [toNat_add_ofNat (by omega)]; omega))
        (by rw [toNat_add_ofNat (by omega)]; rcases hs with h | h <;> omega)
  · exact wtOk_keep hwt (by omega) fun b h1 h2 => hk b (.inr h1) (by rcases hown with h | h <;> omega)

set_option rv_sym.heap true in
/-- **The insertion**, from instruction 87 (pc 174), `other`'s term `o`'s monomial's length in `x12`: its clone at
    `top - 128`, the weighted coefficient, the buffer grown when full, then the move. -/
theorem insF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needE needG : Nat} (hnC : 144 + needC ≤ need) (hnE : 144 + needE ≤ need)
    (hnG : 144 + needG ≤ need) (hcl : Runtime.CloneUsizeF.CloneSpecF env p L.clone.idx needC)
    (hmul : Field.EMulT.specT env p L.mul.idx needE) (hgo : GrowOneSpecT env 8 40 p L.growOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs) {X22 X26 : Word}
    {f : Form} {os : List (List Nat × E)} {wt : E} {lo lo2 hi2 : Word} {t : Nat} {acc : List (List Nat × E)}
    {mo : List Nat} {co : E}
    (h208 : ∀ (R : Reg → Word) (M : MachineState) (n w : Word),
      R .x2 = top + 18446744073709551472#64 → R .x18 = regs .x10 → R .x23 = 1#64 → R .x25 = n →
      R .x27 = w → R .x21 = w <<< 3 → R .x8 = w <<< 5 → R .x22 = X22 → R .x26 = X26 → w.toNat ≤ n.toNat →
      MemOk env m top ret regs M → KeptOrFresh env m M (regs .x10) → FormT env M (regs .x10) →
      M.getMem (regs .x10 + 16#64) = n → n.toNat < (M.getMem (regs .x10)).toNat →
      VecT env M (top + 18446744073709551488#64) 8 →
      SelfV env lo (regs .x10) M acc → lo.toNat ≤ (env.next M).toNat →
      CloneV env lo (regs .x10) M (top + 18446744073709551488#64) mo →
      R .x19 = (Model.limbs (wt * co)).1 → R .x20 = (Model.limbs (wt * co)).2 → acc.length = n.toNat →
      acc.insertIdx w.toNat (mo, wt * co) = (os.take (t + 1)).foldl (step wt) f.terms → WtOk M top wt →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 208, ret, top⟩ :: rest, R, M⟩) :
    ∀ (R : Reg → Word) (M : MachineState) (o n w : Word),
      R .x2 = top + 18446744073709551472#64 → R .x18 = regs .x10 → R .x19 = o → R .x23 = 1#64 → R .x25 = n →
      R .x27 = w → R .x21 = w <<< 3 → R .x8 = w <<< 5 → R .x22 = X22 → R .x26 = X26 → R .x12 = M.getMem (o + 16#64) →
      w.toNat ≤ n.toNat → MemOk env m top ret regs M → KeptOrFresh env m M (regs .x10) → FormT env M (regs .x10) →
      M.getMem (regs .x10 + 16#64) = n → VecT env M o 8 → InWin env o 40 →
      SelfV env lo (regs .x10) M acc → lo.toNat ≤ (env.next M).toNat → TermIn lo2 hi2 M o (mo, co) →
      hi2.toNat ≤ (env.next M).toNat → (∀ i ∈ mo, i < 2 ^ 64) → acc.length = n.toNat →
      acc.insertIdx w.toNat (mo, wt * co) = (os.take (t + 1)).foldl (step wt) f.terms → WtOk M top wt →
      o.toNat + 40 ≤ (env.next M).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 174, ret, top⟩ :: rest, R, M⟩ := by
  intro R M o n w k2 k18 k19 k23 k25 k27 k21 k8 k22 k26 k12 hw hM hkf hF hn ho hoW hSV hloN hO hhi2 hbd hal hacc hwt
    hoN
  have hR := And.intro k2 (And.intro k18 (And.intro k19 (And.intro k23 (And.intro k25 (And.intro k27 (And.intro k21
    (And.intro k8 (And.intro k22 (And.intro k26 k12)))))))))
  clear k2 k18 k19 k23 k25 k27 k21 k8 k22 k26 k12
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, -⟩ := id hA
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hcM : M.code = m.code := hM.2.2.2
  have hnM := hM.2.1.2.1
  have hnm := hM.2.1.1
  have hS : env.Static M := hM.2.2.1
  have hbo := (vecT_buf ho).1
  rw [vecLen_eq, vecPtr_eq] at hbo
  have hlo := vecT_lt ho
  have hlt := vecT_lt hF.1
  have wo8 : inWindow (o + 8#64) 8 = true := inWin_word ho.1 (by decide) hW1 this
  have wo16 : inWindow (o + 16#64) 8 = true := inWin_word ho.1 (by decide) hW1 this
  have wo24 : inWindow (o + 24#64) 8 = true := inWin_word hoW (by decide) hW1 this
  have wo32 : inWindow (o + 32#64) 8 = true := inWin_word hoW (by decide) hW1 this
  have wa0 : inWindow (regs .x10) 8 = true := by simpa using inWin_word (k := 0) hF.1.1 (by decide) hW1 this
  have hao := ho.2.1.2.1
  have haa := hF.1.2.1.2.1
  have hM' : True → MemOk env m top ret regs M := fun _ => hM
  have hkf' : True → KeptOrFresh env m M (regs .x10) := fun _ => hkf
  have hF' : True → FormT env M (regs .x10) := fun _ => hF
  have ho' : True → VecT env M o 8 := fun _ => ho
  have hA' : True → Args env m top regs := fun _ => hA
  have hSV' : True → SelfV env lo (regs .x10) M acc := fun _ => hSV
  have hO' : True → TermIn lo2 hi2 M o (mo, co) := fun _ => hO
  have hwt' : True → WtOk M top wt := fun _ => hwt
  have hacc' : True → acc.insertIdx w.toNat (mo, wt * co) = (os.take (t + 1)).foldl (step wt) f.terms := fun _ => hacc
  clear hM hkf hF ho hA hSV hO hwt hacc
  rv_introT hR
  rv_symT hp stop [208] with [hL] using [hcl (mo.map (BitVec.ofNat 64)), hmul, hgo]
  · -- `clone`'s source: `other`'s monomial
    obtain ⟨q, cap, hv, hb, -⟩ := hO' trivial
    have hmn := termIn_mono (hO' trivial)
    dsimp only at hmn
    have hq : M.getMem (o + 8#64) = q := hv.ptr_eq
    have hcl' : cap < 2 ^ 63 := hv.cap_lt
    have hll : mo.length ≤ cap := hv.len_le
    have e128 := CloneFormsT.es (top := top) (c := 18446744073709551488#64) (k := 128) rfl (by omega)
    refine Runtime.CloneUsizeF.src_intro ?_ ?_ ?_
    · show WordsAt M (M.getMem (o + 8#64)) _
      rw [hq]; exact hv.elems
    · show (M.getMem (o + 16#64)).toNat = _
      have := hv.len_eq; unfold vecLen at this; dsimp only at this
      rw [this, List.length_map, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · show _ ∨ (M.getMem (o + 8#64)).toNat + _ ≤ (top + 18446744073709551488#64).toNat ∨ _
      rw [List.length_map, e128]
      rcases hmn.2 with h | h
      · exact .inl h
      · right; left; omega
  · exact wa0
  all_goals
    obtain ⟨hm2, n2, hkf2, hF2, g0, g8, g16, hC2⟩ := after_cm hstk (hA' trivial) (hM' trivial) (hkf' trivial)
      (hF' trivial) hret1_14 (fun b hb => hb) hret1_15 hret1_25
      ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩ hret2_14 hret2_15 hret2_18
    have hRV2 := hF2.1.2.1
    have hl2 := hF2.1.2.2
    rw [vecLen_eq, vecCap_eq, g16, hn, g0] at hl2
  · -- room: no growth
    have hne : n.toNat ≠ (M.getMem (regs .x10)).toNat := fun h => hc (BitVec.eq_of_toNat_eq (by rw [h, g0]))
    obtain ⟨-, -, -, hx2, -, hown, -⟩ := hA' trivial
    rw [hx2] at hown
    have hd := Runtime.CloneUsizeF.dst_elim hret1_24
    simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at hd
    have hk1 : ∀ x : Word, (x.toNat < (env.next M).toNat ∨ (top + 18446744073709551472#64).toNat ≤ x.toNat) →
        ¬ InRange (top + 18446744073709551488#64) 24 x → m1.getMem x = M.getMem x := fun x h1 h2 => by
      refine keep1_2 x h1 ?_
      simpa [SretVecOut, Tactic.rf, Lprog.updReg_apply] using h2
    obtain ⟨hcv2, hsv2, hprod, hwt2, hlo2⟩ := after_cm_vals hstk hnm hown.1 (vecT_lt (hF' trivial).1)
      (hSV' trivial) hloN (hO' trivial) hbd (hwt' trivial) hk1 hret1_14.1
      hret1_14.2.1 hret1_22 hret1_23 hd keep2_2 hret2_14.1
    exact h208 _ _ n w rfl rfl rfl rfl rfl rfl rfl rfl rfl hw hm2 hkf2 hF2 (g16.trans hn) (by rw [g0]; omega) hC2
      hsv2 hlo2 hcv2 (by simp only [Tactic.rf]; rw [hprod]) (by simp only [Tactic.rf]; rw [hprod]) hal
      (hacc' trivial) hwt2
  · obtain ⟨-, -, -, hx2, -, hown, -⟩ := hA' trivial
    rw [hx2] at hown
    have e144 := CloneFormsT.es (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
    simp only [Layouts.RawVecInner.byteSize]
    rcases hown.1 with h | h <;> omega
  · exact hRV2.2.2.1.live
  · exact hRV2.2.2.2
  · exact hRV2.1
  · exact hRV2.2.2.1
  · exact hRV2.2.2.2
  · -- full: after `grow_one`
    rw [rvCapAt_eq] at hret3_16 hret3_17 hret3_18
    obtain ⟨hm3, hkf3, hF3, g16', hlt3, hC3⟩ := after_grow hstk (hA' trivial) hm2 hF2 (g16.trans hn)
      hc hC2 hret3_14 (fun b hb => by
        rcases hb with h | h
        · exact .inl (by rw [h, rvCapAt_eq]; rfl)
        · exact .inr h) hret3_15 hret3_23 hret3_16 hret3_17 hret3_18
      ⟨hret3_19, hret3_20, hret3_21, hret3_22⟩
    obtain ⟨-, -, -, hx2, -, hown, -⟩ := hA' trivial
    rw [hx2] at hown
    have hd := Runtime.CloneUsizeF.dst_elim hret1_24
    simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at hd
    have hk1 : ∀ x : Word, (x.toNat < (env.next M).toNat ∨ (top + 18446744073709551472#64).toNat ≤ x.toNat) →
        ¬ InRange (top + 18446744073709551488#64) 24 x → m1.getMem x = M.getMem x := fun x h1 h2 => by
      refine keep1_2 x h1 ?_
      simpa [SretVecOut, Tactic.rf, Lprog.updReg_apply] using h2
    obtain ⟨hcv2, hsv2, hprod, hwt2, hlo2⟩ := after_cm_vals hstk hnm hown.1 (vecT_lt (hF' trivial).1)
      (hSV' trivial) hloN (hO' trivial) hbd (hwt' trivial) hk1 hret1_14.1
      hret1_14.2.1 hret1_22 hret1_23 hd keep2_2 hret2_14.1
    have hfoot : (m2.getMem (regs .x10)).toNat = 0 ∨ (m2.getMem (regs .x10 + 8#64)).toNat % 8 = 0 := by
      rcases buf_foot hF2.1 with h | ⟨-, -, h⟩
      · exact .inl h
      · exact .inr h
    obtain ⟨hsv3, hcv3, hwt3, hlo3⟩ := grow_vals hstk hm2.2.1.2.1 hm2.2.1.1 hown.1 (vecT_lt (hF' trivial).1)
      hsv2 hlo2 hcv2 hwt2 (by rw [hal, hc]) hret3_14 (fun b hb => by
        rcases hb with h | h
        · exact .inl (by rw [h, rvCapAt_eq]; rfl)
        · exact .inr h) hret3_16 hret3_17 hret3_18 ⟨hret3_19, hret3_20, hret3_21, hret3_22⟩ hfoot
    exact h208 _ _ n w rfl rfl rfl rfl rfl rfl rfl rfl rfl hw hm3 hkf3 hF3 g16' hlt3 hC3
      hsv3 hlo3 hcv3 (by simp only [Tactic.rf]; rw [hprod]) (by simp only [Tactic.rf]; rw [hprod]) hal
      (hacc' trivial) hwt3

/-! ## After the search: the term there equal, or the insertion -/

theorem acc_succ {os : List (List Nat × E)} {wt : E} {init : List (List Nat × E)} {t : Nat} (ht : t < os.length) :
    (os.take (t + 1)).foldl (step wt) init = step wt ((os.take t).foldl (step wt) init) os[t] := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

/-- **The values after the coefficient added**: `self` holding `acc` with term `j`'s coefficient `c' + w c`. -/
theorem merge_vals {M m2 : MachineState} {top a lo T o : Word} {acc : List (List Nat × E)} {j : Nat}
    {co wt : E} (hSV : SelfV env lo a M acc) (hj : j < acc.length)
    (hT : T = vecPtr M a + BitVec.ofNat 64 (40 * j)) (hwt : WtOk M top wt)
    (hco : M.getMem (o + 24#64) = (Model.limbs co).1 ∧ M.getMem (o + 32#64) = (Model.limbs co).2)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → m2.getMem b = M.getMem b)
    (hhdr : ∀ i, i < 3 → m2.getMem (a + BitVec.ofNat 64 (8 * i)) = M.getMem (a + BitVec.ofNat 64 (8 * i)))
    (hn : (env.next M).toNat ≤ (env.next m2).toNat)
    (hha : a.toNat + 24 ≤ (vecPtr M a).toNat ∨ (vecPtr M a).toNat + 40 * (vecCap M a).toNat ≤ a.toNat)
    (ha : a.toNat + 24 < 2 ^ 64)
    (hN : env.next ((m2.setMem (T + 24#64) (M.getMem (T + 24#64) ^^^
        (Model.eMul (M.getMem (top + 18446744073709551472#64), M.getMem (top + 18446744073709551480#64))
          (M.getMem (o + 24#64), M.getMem (o + 32#64))).1)).setMem (T + 32#64) (M.getMem (T + 32#64) ^^^
        (Model.eMul (M.getMem (top + 18446744073709551472#64), M.getMem (top + 18446744073709551480#64))
          (M.getMem (o + 24#64), M.getMem (o + 32#64))).2)) = env.next m2) :
    SelfV env lo a ((m2.setMem (T + 24#64) (M.getMem (T + 24#64) ^^^
        (Model.eMul (M.getMem (top + 18446744073709551472#64), M.getMem (top + 18446744073709551480#64))
          (M.getMem (o + 24#64), M.getMem (o + 32#64))).1)).setMem (T + 32#64) (M.getMem (T + 32#64) ^^^
        (Model.eMul (M.getMem (top + 18446744073709551472#64), M.getMem (top + 18446744073709551480#64))
          (M.getMem (o + 24#64), M.getMem (o + 32#64))).2))
      (acc.set j (acc[j].1, acc[j].2 + wt * co)) := by
  obtain ⟨-, -, -, -, hterms⟩ := selfV_parts hSV
  have hSV2 := selfV_keep hSV hk hhdr hn
  have hp2 : vecPtr m2 a = vecPtr M a := hhdr 1 (by omega)
  have hc2 : vecCap m2 a = vecCap M a := hhdr 0 (by omega)
  obtain ⟨-, -, -, -, he⟩ := id (hterms j hj)
  unfold EAt at he
  simp only [Layouts.VecUsizeE.f1, Layouts.E.c0, Layouts.E.c1] at he
  rw [BitVec.add_assoc (vecPtr M a + _) (BitVec.ofNat 64 24) (BitVec.ofNat 64 8),
    show (BitVec.ofNat 64 24 + BitVec.ofNat 64 8 : Word) = 32#64 from rfl,
    show (BitVec.ofNat 64 0 : Word) = 0#64 from rfl, BitVec.add_zero] at he
  have e1 : (Model.limbs acc[j].2).1 ^^^ (Model.limbs (wt * co)).1 = (Model.limbs (acc[j].2 + wt * co)).1 := by
    rw [← Model.eAdd_eq]; rfl
  have e2 : (Model.limbs acc[j].2).2 ^^^ (Model.limbs (wt * co)).2 = (Model.limbs (acc[j].2 + wt * co)).2 := by
    rw [← Model.eAdd_eq]; rfl
  rw [hT, he.1, he.2, hwt.1, hwt.2, hco.1, hco.2, Model.eMul_eq, e1, e2, ← hp2] at hN ⊢
  exact selfV_coef hSV2 hj rfl (by rw [hp2, hc2]; exact hha) ha hN

set_option rv_sym.heap true in
/-- **A term at the index**, from instruction 58 (pc 116), the index `w` below the length: an equal monomial
    (`memcmp`) gets the weighted coefficient (`E::mul`), then the next of `other`'s terms (25) or the return; else
    the insertion (87). -/
theorem at116F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needE : Nat} (hnM : 144 + needM ≤ need) (hnE : 144 + needE ≤ need)
    (hcmp : MemcmpSpecT env p L.memcmp.idx needM) (hmul : Field.EMulT.specT env p L.mul.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {f : Form} {os : List (List Nat × E)} {wt : E} {lo lo2 hi2 : Word}
    (hk : ∀ r' m', HoldsT.post env (PostF env f os wt lo) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs) {k t : Nat} {o e : Word}
    (hO : OthV env lo2 hi2 (regs .x10) (regs .x11) m os) (hlen : (regs .x12).toNat = os.length)
    (ht : t < os.length)
    (h50 : 0 < k → ∀ R M, OInvF env m top ret regs f os wt lo (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 50, ret, top⟩ :: rest, R, M⟩)
    (h174 : ∀ (R : Reg → Word) (M : MachineState) (o' n w : Word),
      R .x2 = top + 18446744073709551472#64 → R .x18 = regs .x10 → R .x19 = o' → R .x23 = 1#64 → R .x25 = n →
      R .x27 = w → R .x21 = w <<< 3 → R .x8 = w <<< 5 → R .x22 = e → R .x26 = o + 40#64 →
      R .x12 = M.getMem (o' + 16#64) →
      w.toNat ≤ n.toNat → MemOk env m top ret regs M → KeptOrFresh env m M (regs .x10) → FormT env M (regs .x10) →
      M.getMem (regs .x10 + 16#64) = n → VecT env M o' 8 → InWin env o' 40 →
      ∀ (acc : List (List Nat × E)) (mo : List Nat) (co : E),
      SelfV env lo (regs .x10) M acc → lo.toNat ≤ (env.next M).toNat → TermIn lo2 hi2 M o' (mo, co) →
      hi2.toNat ≤ (env.next M).toNat → (∀ i ∈ mo, i < 2 ^ 64) → acc.length = n.toNat →
      acc.insertIdx w.toNat (mo, wt * co) = (os.take (t + 1)).foldl (step wt) f.terms → WtOk M top wt →
      o'.toNat + 40 ≤ (env.next M).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 174, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M (w : Word), SKeep (top + 18446744073709551472#64) (regs .x10) o e (M.getMem (regs .x10 + 8#64))
        (M.getMem (regs .x10 + 16#64)) R → R .x27 = w → R .x26 = o + 40#64 → R .x21 = w <<< 3 → R .x8 = w <<< 5 →
      w.toNat < (M.getMem (regs .x10 + 16#64)).toNat →
      o.toNat = (regs .x11).toNat + 40 * t → t + k + 1 = (regs .x12).toNat →
      e.toNat = (regs .x11).toNat + 40 * (regs .x12).toNat → MemOk env m top ret regs M →
      FormT env M (regs .x10) → KeptOrFresh env m M (regs .x10) →
      SelfV env lo (regs .x10) M ((os.take t).foldl (step wt) f.terms) → lo.toNat ≤ (env.next M).toNat →
      WtOk M top wt →
      w.toNat = Model.partitionPointRust ((os.take t).foldl (step wt) f.terms)
        (fun x => decide (x.1 < (os[t]'(by omega)).1)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 116, ret, top⟩ :: rest, R, M⟩ := by
  intro R M w ⟨k2, k18, k19, k22, k23, k24, k25⟩ k27 k26 k21 k8 hw ho htk he hM hF hkf hSV hloN hwt hidx
  have hR := And.intro k2 (And.intro k18 (And.intro k19 (And.intro k22 (And.intro k23 (And.intro k24 (And.intro k25
    (And.intro k27 (And.intro k26 (And.intro k21 k8)))))))))
  clear k2 k18 k19 k22 k23 k24 k25 k27 k26 k21 k8
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, -, -, -, hsrc, -, -, -⟩ := id hA
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hcM : M.code = m.code := hM.2.2.2
  have hnM := hM.2.1.2.1
  have hnm := hM.2.1.1
  have hS : env.Static M := hM.2.2.1
  have hsrc' : (regs .x11).toNat ≥ 0x10000000 ∧ (regs .x11).toNat + 40 * (regs .x12).toNat ≤ (env.next m).toNat := by
    rcases hsrc with h | ⟨h1, h2, -⟩
    · omega
    · unfold Env.Live at h2; omega
  have hoe : o = regs .x11 + BitVec.ofNat 64 (40 * t) := BitVec.eq_of_toNat_eq (by rw [ho, toNat_add_ofNat (by omega)])
  have hVo : VecT env M o 8 := hoe ▸ oth_terms hA hM t (by omega)
  have hoW : InWin env o 40 := .inl ⟨by omega, by omega⟩
  have hlo := vecT_lt hVo
  have wo8 : inWindow (o + 8#64) 8 = true := inWin_word hVo.1 (by decide) hW1 this
  have wo16 : inWindow (o + 16#64) 8 = true := inWin_word hVo.1 (by decide) hW1 this
  have wo24 : inWindow (o + 24#64) 8 = true := inWin_word hoW (by decide) hW1 this
  have wo32 : inWindow (o + 32#64) 8 = true := inWin_word hoW (by decide) hW1 this
  have hao := hVo.2.1.2.1
  have hlt := vecT_lt hF.1
  have hl := hF.1.2.2
  rw [vecLen_eq, vecCap_eq] at hl
  have hn40 : 40 * (M.getMem (regs .x10 + 16#64)).toNat < 2 ^ 64 := by
    have := hF.1.2.1.2.2.2; rw [rvCapAt_eq] at this; omega
  have hterms := hF.2
  rw [vecPtr_eq, vecLen_eq] at hterms
  have hT := termT hterms hw hn40
  have e40 := sh40' (x := w) (by omega)
  obtain ⟨hP1, hP2, hP8⟩ := (buf_foot hF.1).resolve_left (by omega)
  have eT : (M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3)).toNat =
      (M.getMem (regs .x10 + 8#64)).toNat + 40 * w.toNat := by rw [BitVec.toNat_add, e40]; omega
  have hTW : InWin env (M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3)) 40 := .inl ⟨by omega, by omega⟩
  have hTl := vecT_lt hT
  have wT8 := inWin_word (k := 8) hT.1 (by decide) hW1 this
  have wT16 := inWin_word (k := 16) hT.1 (by decide) hW1 this
  have wT24 := inWin_word (k := 24) hTW (by decide) hW1 this
  have wT32 := inWin_word (k := 32) hTW (by decide) hW1 this
  have hTa := hT.2.1.2.1
  obtain ⟨hb1, -, -⟩ := vecT_buf hT
  rw [vecLen_eq, vecPtr_eq] at hb1
  obtain ⟨hb2, -, -⟩ := vecT_buf hVo
  rw [vecLen_eq, vecPtr_eq] at hb2
  have hM' : True → MemOk env m top ret regs M := fun _ => hM
  have hkf' : True → KeptOrFresh env m M (regs .x10) := fun _ => hkf
  have hF' : True → FormT env M (regs .x10) := fun _ => hF
  have hVo' : True → VecT env M o 8 := fun _ => hVo
  have hA' : True → Args env m top regs := fun _ => hA
  have hT' : True → VecT env M (M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3)) 8 := fun _ => hT
  have hlo8 : (M.getMem (o + 16#64)).toNat * 8 < 2 ^ 63 := by
    have h1 := (vecT_buf hVo).2
    rw [vecLen_eq, vecCap_eq] at h1
    have h2 := hVo.2.1.2.2.2
    rw [rvCapAt_eq] at h2
    omega
  have hoN : o.toNat + 40 ≤ (env.next M).toNat := by omega
  have haN : (regs .x10 + 16#64).toNat < (env.next M).toNat ∨ top.toNat - 144 ≤ (regs .x10 + 16#64).toNat := by
    obtain ⟨-, -, -, hx2, -, hown, -⟩ := hA
    rw [hx2] at hown
    rw [toNat_add_ofNat (by omega)]
    rcases hown.1 with h | h <;> omega
  have haN8 : (regs .x10 + 8#64).toNat < (env.next M).toNat ∨ top.toNat - 144 ≤ (regs .x10 + 8#64).toNat := by
    obtain ⟨-, -, -, hx2, -, hown, -⟩ := hA
    rw [hx2] at hown
    rw [toNat_add_ofNat (by omega)]
    rcases hown.1 with h | h <;> omega
  have e40o : (o + 40#64).toNat = (regs .x11).toNat + 40 * (t + 1) := by rw [toNat_add_ofNat (by omega)]; omega
  -- the values
  set acc := (os.take t).foldl (step wt) f.terms with hacc0
  have e40w : w <<< 5 + w <<< 3 = BitVec.ofNat 64 (40 * w.toNat) := sh40 (by omega)
  obtain ⟨hlenA, -, -, -, htermsA⟩ := selfV_parts hSV
  rw [vecLen_eq] at hlenA
  have hwA : w.toNat < acc.length := by omega
  have hTA : TermIn lo (env.next M) M (M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3)) acc[w.toNat] := by
    rw [e40w, ← vecPtr_eq]; exact htermsA _ hwA
  have hSepA := hSV.2 _ hwA
  have hOt : TermIn lo2 hi2 M o os[t] := by rw [hoe]; exact oth_term hA hM hO hlen ht
  have hbdo : ∀ i ∈ os[t].1, i < 2 ^ 64 := hO.2.2.1 _ (List.getElem_mem ht)
  have hhi2 : hi2.toNat ≤ (env.next M).toNat := le_trans hO.2.1 hnm
  have hbdA : ∀ i ∈ acc[w.toNat].1, i < 2 ^ 64 := hSepA.1
  have hal : acc.length = (M.getMem (regs .x10 + 16#64)).toNat := hlenA.symm
  have hins : (∀ h : w.toNat < acc.length, acc[w.toNat].1 ≠ os[t].1) →
      acc.insertIdx w.toNat (os[t].1, wt * os[t].2) = (os.take (t + 1)).foldl (step wt) f.terms := fun hm => by
    rw [acc_succ ht, ← hacc0]; unfold step; rw [addTerm_eq_insert hidx.symm hm]
  have hlenw : (M.getMem (M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3) + 16#64)) =
      BitVec.ofNat 64 acc[w.toNat].1.length := by
    obtain ⟨_, _, hv, -, -⟩ := hTA; exact hv.len_eq
  have hleno : M.getMem (o + 16#64) = BitVec.ofNat 64 os[t].1.length := by
    obtain ⟨_, _, hv, -, -⟩ := hOt; exact hv.len_eq
  have hown' : (regs .x10).toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x10).toNat := by
    obtain ⟨-, -, -, hx2, -, hown, -⟩ := hA; rw [hx2] at hown; exact hown.1
  have hha : (regs .x10).toNat + 24 ≤ (vecPtr M (regs .x10)).toNat ∨
      (vecPtr M (regs .x10)).toNat + 40 * (vecCap M (regs .x10)).toNat ≤ (regs .x10).toNat := by
    have h := hdr_apart hA hM hkf hF.1
    rw [vecPtr_eq, vecCap_eq]
    rcases h with h | h
    · omega
    · unfold PairT.Apart at h; omega
  have hal1 : acc[w.toNat].1.length = 0 ∨
      (M.getMem (M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3) + 8#64)).toNat % 8 = 0 := by
    rcases hb1 with h | ⟨-, -, h⟩
    · left
      obtain ⟨_, _, hv, -, -⟩ := hTA
      have := hv.len_le; have := hv.cap_lt
      rw [hlenw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h; exact h
    · exact .inr h
  have hal2 : os[t].1.length = 0 ∨ (M.getMem (o + 8#64)).toNat % 8 = 0 := by
    rcases hb2 with h | ⟨-, -, h⟩
    · left
      obtain ⟨_, _, hv, -, -⟩ := hOt
      have := hv.len_le; have := hv.cap_lt
      rw [hleno, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h; exact h
    · exact .inr h
  have hb1' := fun (_ : True) => hb1
  have hb2' := fun (_ : True) => hb2
  have hoW' := fun (_ : True) => hoW
  have hTW' := fun (_ : True) => hTW
  have hSV' : True → SelfV env lo (regs .x10) M acc := fun _ => hSV
  have hwt' : True → WtOk M top wt := fun _ => hwt
  have hOt' : True → TermIn lo2 hi2 M o os[t] := fun _ => hOt
  have hTA' : True → TermIn lo (env.next M) M (M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3)) acc[w.toNat] :=
    fun _ => hTA
  have hins' := fun (_ : True) => hins
  clear hM hkf hF hVo hA hsrc hterms hT hb1 hb2 hoW hTW hsrc' hSV hwt hOt hTA hins htermsA hSepA hO
  rv_introT hR
  rv_symT hp stop [174, 50, 324] with [hL] using [hcmp, hmul]
  · exact wo16
  · -- lengths differ: the insertion
    have hm : ∀ h : w.toNat < acc.length, acc[w.toNat].1 ≠ os[t].1 := fun _ e => hc (by rw [hlenw, hleno, e])
    exact h174 _ _ o (M.getMem (regs .x10 + 16#64)) w rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega)
      (hM' trivial) (hkf' trivial) (hF' trivial) rfl (hVo' trivial) (hoW' trivial) acc os[t].1 os[t].2
      (hSV' trivial) hloN (hOt' trivial) hhi2 hbdo hal (hins' trivial hm) (hwt' trivial) hoN
  · exact wo8
  · -- `memcmp`'s two strings, each in its buffer
    rw [hc]
    have h8 : (M.getMem (o + 16#64) <<< 3).toNat = (M.getMem (o + 16#64)).toNat * 8 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    rw [h8]
    have hb1 := hb1' trivial
    rw [hc] at hb1
    have hb2 := hb2' trivial
    rcases Nat.eq_zero_or_pos (M.getMem (o + 16#64)).toNat with h0 | h0
    · left; omega
    · right
      rcases hb1 with h | ⟨h1, h2, -⟩
      · omega
      rcases hb2 with h | ⟨h3, h4, -⟩
      · omega
      unfold Env.Live at h2 h4
      exact ⟨.inl ⟨h1, by omega⟩, .inl ⟨h3, by omega⟩⟩
  · -- the monomials differ: the insertion
    obtain ⟨hm1, n1, hkf1, hF1, k1⟩ := call0 hstk (hA' trivial) (hM' trivial) (hkf' trivial) (hF' trivial) hret1_14
      hret1_15 hret1_17
    have go := k1 (o + 16#64) (.inl (by rw [toNat_add_ofNat (by omega)]; omega))
    have hm : ∀ h : w.toNat < acc.length, acc[w.toNat].1 ≠ os[t].1 := fun _ e =>
      hc ((cmp_iff (hTA' trivial) (hOt' trivial) hbdA hbdo hc_1 hal1 hal2).2 e)
    have hkM : ∀ b : Word, b.toNat < (env.next M).toNat → m1.getMem b = M.getMem b := fun b hb => k1 b (.inl hb)
    have hhdr1 : ∀ i, i < 3 → m1.getMem (regs .x10 + BitVec.ofNat 64 (8 * i)) =
        M.getMem (regs .x10 + BitVec.ofNat 64 (8 * i)) := fun i hi =>
      k1 _ (by rw [toNat_add_ofNat (by omega)]; rcases hown' with h | h <;> omega)
    have hOt1 : TermIn lo2 hi2 m1 o os[t] := by
      have hmn := termIn_mono (hOt' trivial)
      refine termIn_copy (hOt' trivial) (fun o' ho' _ => hkM _ (by rw [toNat_add_ofNat (by omega)]; omega))
        (fun k hk' => hkM _ ?_)
      have := hmn.2.resolve_left (by omega)
      rw [toNat_add_ofNat (by omega)]; omega
    exact h174 _ _ o (M.getMem (regs .x10 + 16#64)) w rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by rw [go]; exact hc_1) (by omega) hm1 hkf1 hF1 (k1 _ haN)
      (vecT_keep (hVo' trivial) n1 fun b _ h2 => k1 b (.inl (by omega))) (hoW' trivial) acc os[t].1 os[t].2
      (selfV_keep (hSV' trivial) hkM hhdr1 n1) (by omega) hOt1 (by omega) hbdo hal
      (hins' trivial hm) (wtOk_keep (hwt' trivial) (by omega) fun b h1 _ => k1 b (.inr (by omega))) (by omega)
  · exact wo24
  · exact wo32
  all_goals
    obtain ⟨hm1, n1, hkf1, hF1, k1⟩ := call0 hstk (hA' trivial) (hM' trivial) (hkf' trivial) (hF' trivial) hret1_14
      hret1_15 hret1_17
    obtain ⟨hm2, n2, hkf2, hF2, k2⟩ := call0 hstk (hA' trivial) hm1 hkf1 hF1 hret2_14 hret2_15 hret2_18
    have g8 : m2.getMem (regs .x10 + 8#64) = M.getMem (regs .x10 + 8#64) :=
      (k2 _ (haN8.imp (fun h => by omega) id)).trans (k1 _ haN8)
    have g16 : m2.getMem (regs .x10 + 16#64) = M.getMem (regs .x10 + 16#64) :=
      (k2 _ (haN.imp (fun h => by omega) id)).trans (k1 _ haN)
    obtain ⟨hm3, n3, hF3, hkf3, g8'⟩ := coef_mem (j := w.toNat)
      (T := M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3))
      (v1 := M.getMem (M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3) + 24#64) ^^^
        (Model.eMul (M.getMem (top + 18446744073709551472#64), M.getMem (top + 18446744073709551480#64))
          (M.getMem (o + 24#64), M.getMem (o + 32#64))).1)
      (v2 := M.getMem (M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3) + 32#64) ^^^
        (Model.eMul (M.getMem (top + 18446744073709551472#64), M.getMem (top + 18446744073709551480#64))
          (M.getMem (o + 24#64), M.getMem (o + 32#64))).2)
      hstk (hA' trivial) hm2 hkf2 hF2 (by rw [g8]; exact eT) (by rw [g16]; exact hw)
    have hmeq : acc[w.toNat].1 = os[t].1 :=
      (cmp_iff (hTA' trivial) (hOt' trivial) hbdA hbdo hc_1 hal1 hal2).1 hc_2
    have hk12 : ∀ b : Word, b.toNat < (env.next M).toNat → m2.getMem b = M.getMem b := fun b hb =>
      (k2 b (.inl (by omega))).trans (k1 b (.inl hb))
    have hhdr2 : ∀ i, i < 3 → m2.getMem (regs .x10 + BitVec.ofNat 64 (8 * i)) =
        M.getMem (regs .x10 + BitVec.ofNat 64 (8 * i)) := fun i hi => by
      have e : (regs .x10 + BitVec.ofNat 64 (8 * i)).toNat = (regs .x10).toNat + 8 * i := toNat_add_ofNat (by omega)
      exact (k2 _ (by rw [e]; rcases hown' with h | h <;> omega)).trans
        (k1 _ (by rw [e]; rcases hown' with h | h <;> omega))
    have hco : M.getMem (o + 24#64) = (Model.limbs os[t].2).1 ∧ M.getMem (o + 32#64) = (Model.limbs os[t].2).2 := by
      obtain ⟨_, _, -, -, he⟩ := hOt' trivial
      unfold EAt at he
      simp only [Layouts.VecUsizeE.f1, Layouts.E.c0, Layouts.E.c1] at he
      rw [BitVec.add_assoc o (BitVec.ofNat 64 24) (BitVec.ofNat 64 8),
        show (BitVec.ofNat 64 24 + BitVec.ofNat 64 8 : Word) = 32#64 from rfl,
        show (BitVec.ofNat 64 0 : Word) = 0#64 from rfl, BitVec.add_zero] at he
      exact he
    have hSV3 := merge_vals (top := top) (T := M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3)) (o := o)
      (co := os[t].2) (wt := wt) (hSV' trivial) hwA (by rw [e40w, vecPtr_eq]) (hwt' trivial) hco hk12 hhdr2
      (by omega) hha (vecT_lt (hF' trivial).1) n3
    have hacc' : acc.set w.toNat (acc[w.toNat].1, acc[w.toNat].2 + wt * os[t].2) =
        (os.take (t + 1)).foldl (step wt) f.terms := by
      rw [acc_succ ht, ← hacc0]; unfold step; rw [addTerm_eq_set hwA hidx.symm hmeq, hmeq]
    rw [hacc'] at hSV3
    have hwt3 : WtOk ((m2.setMem (M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3) + 24#64)
        (M.getMem (M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3) + 24#64) ^^^
          (Model.eMul (M.getMem (top + 18446744073709551472#64), M.getMem (top + 18446744073709551480#64))
            (M.getMem (o + 24#64), M.getMem (o + 32#64))).1)).setMem
        (M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3) + 32#64)
        (M.getMem (M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3) + 32#64) ^^^
          (Model.eMul (M.getMem (top + 18446744073709551472#64), M.getMem (top + 18446744073709551480#64))
            (M.getMem (o + 24#64), M.getMem (o + 32#64))).2)) top wt := by
      refine wtOk_keep (hwt' trivial) (by omega) fun b h1 h2 => ?_
      have ne : ∀ y : Word, b.toNat ≠ y.toNat → b ≠ y := fun y hby e => hby (by rw [e])
      rw [MachineState.getMem_setMem_ne (ne _ (by rw [toNat_add_ofNat (by omega)]; omega)),
        MachineState.getMem_setMem_ne (ne _ (by rw [toNat_add_ofNat (by omega)]; omega)),
        k2 b (.inr (by omega)), k1 b (.inr (by omega))]
  · -- equal: the coefficient added, then the next of `other`'s terms
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [e40o, he]; omega)) hc
      · exact h
    exact h50 hk0 _ _ ⟨rfl, rfl, rfl, (g8'.trans g8).symm, he, t + 1, by omega, e40o, hm3, hF3, hkf3, hSV3, hwt3⟩
  · -- the last of `other`'s terms: the return
    have hk0 : k = 0 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact h
      · exact absurd (by rw [hc]) (show (o + 40#64).toNat ≠ e.toNat by omega)
    rw [show t + 1 = os.length by omega, List.take_length] at hSV3
    exact exitF hp hk (hA' trivial) _ _ rfl hm3 hF3 hkf3 hSV3


/-- `self`'s monomials, as the search reads them. -/
theorem monos_of_selfV {lo a : Word} {M : MachineState} {acc : List (List Nat × E)} (h : SelfV env lo a M acc) :
    AddScaledSearchF.MonosAt M (M.getMem (a + 8#64)) (acc.map (·.1)) := by
  obtain ⟨-, -, -, -, hterms⟩ := selfV_parts h
  intro t ht
  simp only [List.length_map] at ht
  have hT := hterms t ht
  rw [vecPtr_eq] at hT
  obtain ⟨q, cap, hv, -, -⟩ := hT
  have hb := (h.2 t ht).1
  have hcl := hv.cap_lt
  have hll := hv.len_le
  refine ⟨?_, ?_, ?_⟩
  · have := hv.len_eq; unfold vecLen at this
    simp only [List.getElem_map]
    rw [show (M.getMem (a + 8#64) + BitVec.ofNat 64 (40 * t) + 16#64) =
      M.getMem (a + 8#64) + BitVec.ofNat 64 (40 * t) + BitVec.ofNat 64 Layouts.Vec.len from rfl, this,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · simp only [List.getElem_map]; exact hb
  · intro k hk
    simp only [List.getElem_map] at hk ⊢
    have hq : M.getMem (M.getMem (a + 8#64) + BitVec.ofNat 64 (40 * t) + 8#64) = q := hv.ptr_eq
    rw [hq]
    have := hv.elems.2 k (by simpa using hk)
    simpa using this

/-- `other`'s monomial, as the search reads it. -/
theorem ovals_of {lo2 hi2 o : Word} {M : MachineState} {x : List Nat × E} (h : TermIn lo2 hi2 M o x)
    (hb : ∀ i ∈ x.1, i < 2 ^ 64) : AddScaledSearchF.OVals M (M.getMem (o + 16#64)) (M.getMem (o + 8#64)) x.1 := by
  obtain ⟨q, cap, hv, -, -⟩ := h
  have hcl := hv.cap_lt
  have hll := hv.len_le
  have hq : M.getMem (o + 8#64) = q := hv.ptr_eq
  refine ⟨?_, hb, fun k hk => ?_⟩
  · have := hv.len_eq; unfold vecLen at this
    rw [show o + 16#64 = o + BitVec.ofNat 64 Layouts.Vec.len from rfl, this, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  · rw [hq]
    have := hv.elems.2 k (by simpa using hk)
    simpa using this

set_option rv_sym.heap true in
/-- **After the search**, from instruction 54 (pc 108), the index `x27` at most the length: a term there (58), or
    the insertion (87). -/
theorem at108F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hA : Args env m top regs) {k t : Nat} {o e : Word}
    {f : Form} {os : List (List Nat × E)} {wt : E} {lo lo2 hi2 : Word}
    (hO : OthV env lo2 hi2 (regs .x10) (regs .x11) m os) (hlen : (regs .x12).toNat = os.length)
    (ht : t < os.length)
    (h116 : ∀ R M (w : Word), SKeep (top + 18446744073709551472#64) (regs .x10) o e (M.getMem (regs .x10 + 8#64))
        (M.getMem (regs .x10 + 16#64)) R → R .x27 = w → R .x26 = o + 40#64 → R .x21 = w <<< 3 → R .x8 = w <<< 5 →
      w.toNat < (M.getMem (regs .x10 + 16#64)).toNat →
      o.toNat = (regs .x11).toNat + 40 * t → t + k + 1 = (regs .x12).toNat →
      e.toNat = (regs .x11).toNat + 40 * (regs .x12).toNat → MemOk env m top ret regs M →
      FormT env M (regs .x10) → KeptOrFresh env m M (regs .x10) →
      SelfV env lo (regs .x10) M ((os.take t).foldl (step wt) f.terms) → lo.toNat ≤ (env.next M).toNat →
      WtOk M top wt →
      w.toNat = Model.partitionPointRust ((os.take t).foldl (step wt) f.terms)
        (fun x => decide (x.1 < (os[t]'ht).1)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 116, ret, top⟩ :: rest, R, M⟩)
    (h174 : ∀ (R : Reg → Word) (M : MachineState) (o' n w : Word),
      R .x2 = top + 18446744073709551472#64 → R .x18 = regs .x10 → R .x19 = o' → R .x23 = 1#64 → R .x25 = n →
      R .x27 = w → R .x21 = w <<< 3 → R .x8 = w <<< 5 → R .x22 = e → R .x26 = o + 40#64 →
      R .x12 = M.getMem (o' + 16#64) →
      w.toNat ≤ n.toNat → MemOk env m top ret regs M → KeptOrFresh env m M (regs .x10) → FormT env M (regs .x10) →
      M.getMem (regs .x10 + 16#64) = n → VecT env M o' 8 → InWin env o' 40 →
      ∀ (acc : List (List Nat × E)) (mo : List Nat) (co : E),
      SelfV env lo (regs .x10) M acc → lo.toNat ≤ (env.next M).toNat → TermIn lo2 hi2 M o' (mo, co) →
      hi2.toNat ≤ (env.next M).toNat → (∀ i ∈ mo, i < 2 ^ 64) → acc.length = n.toNat →
      acc.insertIdx w.toNat (mo, wt * co) = (os.take (t + 1)).foldl (step wt) f.terms → WtOk M top wt →
      o'.toNat + 40 ≤ (env.next M).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 174, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, SKeep (top + 18446744073709551472#64) (regs .x10) o e (M.getMem (regs .x10 + 8#64))
        (M.getMem (regs .x10 + 16#64)) R → (R .x27).toNat ≤ (M.getMem (regs .x10 + 16#64)).toNat →
      o.toNat = (regs .x11).toNat + 40 * t → t + k + 1 = (regs .x12).toNat →
      e.toNat = (regs .x11).toNat + 40 * (regs .x12).toNat → MemOk env m top ret regs M →
      FormT env M (regs .x10) → KeptOrFresh env m M (regs .x10) →
      SelfV env lo (regs .x10) M ((os.take t).foldl (step wt) f.terms) → lo.toNat ≤ (env.next M).toNat →
      WtOk M top wt →
      (R .x27).toNat = Model.partitionPointRust ((os.take t).foldl (step wt) f.terms)
        (fun x => decide (x.1 < (os[t]'ht).1)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 108, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hK h27 ho htk he hM hF hkf hSV hloN hwt hidx
  obtain ⟨k2, k18, k19, k22, k23, k24, k25⟩ := hK
  have hR := And.intro k2 (And.intro k18 (And.intro k19 (And.intro k22 (And.intro k23 (And.intro k24 k25)))))
  clear k2 k18 k19 k22 k23 k24 k25
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, -, -, -, hsrc, -, -, -⟩ := id hA
  have hlt := vecT_lt hF.1
  have hl := hF.1.2.2
  rw [vecLen_eq, vecCap_eq] at hl
  obtain ⟨hl', -⟩ := And.intro hl hl
  have hsrc' : (regs .x11).toNat ≥ 0x10000000 ∧ (regs .x11).toNat + 40 * (regs .x12).toNat ≤ (env.next m).toNat := by
    rcases hsrc with h | ⟨h1, h2, -⟩
    · omega
    · unfold Env.Live at h2; omega
  have hW1 := hW.heapEnd_le
  have hna := hW.nextAddr_ge
  have hoe : o = regs .x11 + BitVec.ofNat 64 (40 * t) := BitVec.eq_of_toNat_eq (by rw [ho, toNat_add_ofNat (by omega)])
  have hVo : VecT env M o 8 := hoe ▸ oth_terms hA hM t (by omega)
  have hoW : InWin env o 40 := .inl ⟨by omega, by have := hM.2.1.1; have := hM.2.1.2.1; omega⟩
  have hlo := vecT_lt hVo
  have wo16 : inWindow (o + 16#64) 8 = true := inWin_word hVo.1 (by decide) hW1 hna
  have hao := hVo.2.1.2.1
  have hM' : True → MemOk env m top ret regs M := fun _ => hM
  have hkf' : True → KeptOrFresh env m M (regs .x10) := fun _ => hkf
  have hF' : True → FormT env M (regs .x10) := fun _ => hF
  have hVo' : True → VecT env M o 8 := fun _ => hVo
  have hA' : True → Args env m top regs := fun _ => hA
  set acc := (os.take t).foldl (step wt) f.terms with hacc0
  have hOt : TermIn lo2 hi2 M o os[t] := by rw [hoe]; exact oth_term hA hM hO hlen ht
  have hbdo : ∀ i ∈ os[t].1, i < 2 ^ 64 := hO.2.2.1 _ (List.getElem_mem ht)
  have hhi2 : hi2.toNat ≤ (env.next M).toNat := le_trans hO.2.1 hM.2.1.1
  have hoN : o.toNat + 40 ≤ (env.next M).toNat := by have := hM.2.1.1; omega
  obtain ⟨hlenA, -, -, -, -⟩ := selfV_parts hSV
  rw [vecLen_eq] at hlenA
  have hSV' : True → SelfV env lo (regs .x10) M acc := fun _ => hSV
  have hwt' : True → WtOk M top wt := fun _ => hwt
  have hOt' : True → TermIn lo2 hi2 M o os[t] := fun _ => hOt
  clear hM hkf hF hVo hA hsrc hSV hwt hOt hO
  rv_introT hR
  rv_symT hp stop [116, 174]
  · -- the index at the length: the insertion
    rw [BitVec.le_def] at hc
    have hins : acc.insertIdx (R .x27).toNat (os[t].1, wt * os[t].2) = (os.take (t + 1)).foldl (step wt) f.terms := by
      rw [acc_succ ht, ← hacc0]; unfold step
      exact (addTerm_eq_insert hidx.symm fun h => absurd h (by omega)).symm
    exact h174 _ _ o (M.getMem (regs .x10 + 16#64)) (R .x27) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by omega) (hM' trivial) (hkf' trivial) (hF' trivial) rfl (hVo' trivial) hoW acc os[t].1 os[t].2
      (hSV' trivial) hloN (hOt' trivial) hhi2 hbdo hlenA.symm hins (hwt' trivial) hoN
  · rw [BitVec.lt_def] at hc
    exact h116 _ _ (R .x27) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl hc ho htk he (hM' trivial)
      (hF' trivial) (hkf' trivial) (hSV' trivial) hloN (hwt' trivial) hidx

/-! ## The outer loop: one of `other`'s terms -/

set_option rv_sym.heap true in
/-- **The outer loop**, from its head (25, pc 50) to the return, `self` holding the terms after each step. -/
theorem outerF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needE needC needG needV : Nat} (hnM : 144 + needM ≤ need) (hnE : 144 + needE ≤ need)
    (hnC : 144 + needC ≤ need) (hnG : 144 + needG ≤ need) (hnV : 144 + needV ≤ need)
    (hcmp : MemcmpSpecT env p L.memcmp.idx needM) (hmul : Field.EMulT.specT env p L.mul.idx needE)
    (hcl : Runtime.CloneUsizeF.CloneSpecF env p L.clone.idx needC)
    (hgo : GrowOneSpecT env 8 40 p L.growOne.idx needG) (hmv : MemmoveSpecT env p L.memmove.idx needV)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {f : Form} {os : List (List Nat × E)} {wt : E} {lo lo2 hi2 : Word}
    (hk : ∀ r' m', HoldsT.post env (PostF env f os wt lo) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs)
    (hO : OthV env lo2 hi2 (regs .x10) (regs .x11) m os) (hlen : (regs .x12).toNat = os.length)
    (hlo0 : lo.toNat ≤ (env.next m).toNat) :
    ∀ k R M, OInvF env m top ret regs f os wt lo k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 50, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (OInvF env m top ret regs f os wt lo) fun k R M hI ih => ?_
  have hlay := env.layout
  have h50 : 0 < k → ∀ R M, OInvF env m top ret regs f os wt lo (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 50, ret, top⟩ :: rest, R, M⟩ := fun hk0 R' M' h => ih (k - 1) R' M'
    (by omega) h
  obtain ⟨h2, h18, h23, h24, h22, t, htk, h19, hM, hF, hkf, hSV, hwt⟩ := hI
  have ht : t < os.length := by omega
  obtain ⟨hstk, hW, -, -, -, -, hsrc, -, -, -⟩ := id hA
  have hsrc' : (regs .x11).toNat ≥ 0x10000000 ∧ (regs .x11).toNat + 40 * (regs .x12).toNat ≤ (env.next m).toNat := by
    rcases hsrc with h | ⟨h1, h2, -⟩
    · omega
    · unfold Env.Live at h2; omega
  have hnm := hM.2.1.1
  have hnx := hM.2.1.2.1
  have hW1 := hW.heapEnd_le
  have hoe : R .x19 = regs .x11 + BitVec.ofNat 64 (40 * t) :=
    BitVec.eq_of_toNat_eq (by rw [h19, toNat_add_ofNat (by omega)])
  have hVo : VecT env M (R .x19) 8 := hoe ▸ oth_terms hA hM t (by omega)
  have e40o : (R .x19 + 40#64).toNat = (regs .x11).toNat + 40 * (t + 1) := by rw [toNat_add_ofNat (by omega)]; omega
  have hlo : lo.toNat ≤ (env.next M).toNat := le_trans hlo0 hnm
  have hstore := fun (acc : List (List Nat × E)) (mo : List Nat) (c : E) =>
    storeF (acc := acc) (mo := mo) (c := c) hp hk hA (k := k) (t := t) hlen h50
  have h232 : ∀ (acc : List (List Nat × E)) (mo : List Nat) (c : E) (R' : Reg → Word) (M' : MachineState)
      (P n T : Word) (j : Nat),
      R' .x2 = top + 18446744073709551472#64 → R' .x18 = regs .x10 → R' .x23 = 1#64 → R' .x24 = P → R' .x25 = n →
      R' .x21 = T → R' .x22 = R .x22 → R' .x26 = R .x19 + 40#64 →
      T.toNat = P.toNat + 40 * j → j ≤ n.toNat →
      MemOk env m top ret regs M' → KeptOrFresh env m M' (regs .x10) → VecT env M' (regs .x10) 40 →
      M'.getMem (regs .x10 + 8#64) = P → M'.getMem (regs .x10 + 16#64) = n →
      n.toNat < (M'.getMem (regs .x10)).toNat →
      GapT env M' P n.toNat j → VecT env M' (top + 18446744073709551488#64) 8 →
      GapV env lo (regs .x10) M' acc j → CloneV env lo (regs .x10) M' (top + 18446744073709551488#64) mo →
      R' .x19 = (Model.limbs c).1 → R' .x20 = (Model.limbs c).2 → acc.length = n.toNat →
      acc.insertIdx j (mo, c) = (os.take (t + 1)).foldl (step wt) f.terms → WtOk M' top wt →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 232, ret, top⟩ :: rest, R', M'⟩ :=
    fun acc mo c R' M' P n T j k2 k18 k23 k24 k25 k21 k22 k26 hT hj hM' hkf' hV hP hn hcap hgap hC hGV hCV h19' h20'
      hal hacc hwt' =>
      hstore acc mo c R' M' P n T j k2 k18 k23 k24 k25 k21 (by rw [k22]; exact h22)
        (by rw [k26]; exact e40o) htk hT hj hM' hkf' hV hP hn hcap hgap hC hGV hCV h19' h20' hal hacc hwt'
  have h174 : ∀ (R' : Reg → Word) (M' : MachineState) (o' n w : Word),
      R' .x2 = top + 18446744073709551472#64 → R' .x18 = regs .x10 → R' .x19 = o' → R' .x23 = 1#64 → R' .x25 = n →
      R' .x27 = w → R' .x21 = w <<< 3 → R' .x8 = w <<< 5 → R' .x22 = R .x22 → R' .x26 = R .x19 + 40#64 →
      R' .x12 = M'.getMem (o' + 16#64) →
      w.toNat ≤ n.toNat → MemOk env m top ret regs M' → KeptOrFresh env m M' (regs .x10) →
      FormT env M' (regs .x10) →
      M'.getMem (regs .x10 + 16#64) = n → VecT env M' o' 8 → InWin env o' 40 →
      ∀ (acc : List (List Nat × E)) (mo : List Nat) (co : E),
      SelfV env lo (regs .x10) M' acc → lo.toNat ≤ (env.next M').toNat → TermIn lo2 hi2 M' o' (mo, co) →
      hi2.toNat ≤ (env.next M').toNat → (∀ i ∈ mo, i < 2 ^ 64) → acc.length = n.toNat →
      acc.insertIdx w.toNat (mo, wt * co) = (os.take (t + 1)).foldl (step wt) f.terms → WtOk M' top wt →
      o'.toNat + 40 ≤ (env.next M').toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 174, ret, top⟩ :: rest, R', M'⟩ :=
    fun R' M' o' n w k2 k18 k19 k23 k25 k27 k21 k8 k22 k26 k12 hw hM' hkf' hF' hn ho hoW acc mo co hSV' hlo' hO'
      hhi2 hbd hal hacc hwt' hoN =>
      insF (acc := acc) (mo := mo) (co := co) (t := t) hp hL hnC hnE hnG hcl hmul hgo hstop hneed hA
        (moveF (acc := acc) (mo := mo) (c := wt * co) (t := t) hp hL hnV hmv hneed hA (h232 acc mo (wt * co)))
        R' M' o' n w k2 k18 k19 k23 k25 k27 k21 k8 k22 k26 k12 hw hM' hkf' hF' hn ho hoW hSV' hlo' hO' hhi2 hbd hal
        hacc hwt' hoN
  have h116 := at116F hp hL hnM hnE hcmp hmul hk hneed hA (t := t) (o := R .x19) (e := R .x22) hO hlen ht h50 h174
  have h108 := at108F hp hA (k := k) (t := t) (o := R .x19) (e := R .x22) hO hlen ht h116 h174
  have hOt : TermIn lo2 hi2 M (R .x19) os[t] := by rw [hoe]; exact oth_term hA hM hO hlen ht
  obtain ⟨hlenA, -, -, -, -⟩ := selfV_parts hSV
  rw [vecLen_eq] at hlenA
  exact AddScaledSearchF.searchF hp (by omega) hW1 hW.nextAddr_ge hF hVo (monos_of_selfV hSV)
    (by rw [List.length_map]; exact hlenA) (ovals_of hOt (hO.2.2.1 _ (List.getElem_mem ht)))
    (fun R' hK h27 => h108 R' M hK (by
        rw [h27, partitionPoint_map, hlenA]; exact Model.partitionPointRust_le _ _) h19 htk h22 hM hF hkf hSV hlo
      hwt (by rw [h27, partitionPoint_map])) R h2 h18 rfl rfl h23 h24


/-! ## The entry -/

/-- `P`, sealed for the executor. -/
@[irreducible] def Hide (P : Prop) : Prop := P

theorem hide_iff {P : Prop} : Hide P ↔ P := by unfold Hide; exact Iff.rfl

/-- `PreF`'s conjuncts past `PreT`. -/
def ExtraF (env : Env) (f : Form) (os : List (List Nat × E)) (w : E) (lo lo2 hi2 : Word) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  SelfV env lo (regs .x10) m f.terms ∧ lo.toNat ≤ (env.next m).toNat ∧
    OthV env lo2 hi2 (regs .x10) (regs .x11) m os ∧ (regs .x12).toNat = os.length ∧
    regs .x13 = (Model.limbs w).1 ∧ regs .x14 = (Model.limbs w).2

set_option rv_sym.heap true in
/-- **`Form::add_scaled` computes `addScaledRust`**, its extra precondition sealed. -/
theorem totalS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needE needC needG needV : Nat} (hnM : 144 + needM ≤ need) (hnE : 144 + needE ≤ need)
    (hnC : 144 + needC ≤ need) (hnG : 144 + needG ≤ need) (hnV : 144 + needV ≤ need)
    (hcmp : MemcmpSpecT env p L.memcmp.idx needM) (hmul : Field.EMulT.specT env p L.mul.idx needE)
    (hcl : Runtime.CloneUsizeF.CloneSpecF env p L.clone.idx needC)
    (hgo : GrowOneSpecT env 8 40 p L.growOne.idx needG)
    (hmv : MemmoveSpecT env p L.memmove.idx needV) (f : Form) (os : List (List Nat × E)) (w : E) (lo lo2 hi2 : Word) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ Hide (ExtraF env f os w lo lo2 hi2 regs m))
      (PostF env f os w lo) OutT AbortStop := by
  rv_autoT hp stop [50, 324] with [hL]
  all_goals
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
    obtain ⟨hM0, hn0, hk0⟩ := saved_ok (ret := ret) (regs := regs) hlim hpre_5 hpre_4
    have hA : Args env m top regs := ⟨hlim, hpre_21, hpre_20, hpre_2, ⟨⟨hpre_6, ⟨hpre_7, hpre_8, hpre_9, hpre_10⟩,
      hpre_11⟩, hpre_12⟩, ⟨hpre_13, hpre_14⟩, hpre_15, hpre_16, hpre_17, hpre_18⟩
    have hF : FormT env m (regs .x10) := ⟨⟨hpre_6, ⟨hpre_7, hpre_8, hpre_9, hpre_10⟩, hpre_11⟩, hpre_12⟩
    rw [hpre_2] at hpre_13
    have hkeep : ∀ b : Word, b.toNat < (env.next m).toNat ∨ top.toNat ≤ b.toNat →
        (saved m top ret regs).getMem b = m.getMem b := fun b h => hk0 b (by have := hpre_21.heapEnd_le; omega)
    have hF0 : FormT env (saved m top ret regs) (regs .x10) := hF.keep (by rw [hn0])
      (fun b h1 h2 => hkeep b (by rcases hpre_13 with h | h <;> omega)) fun b h1 h2 => hkeep b (.inl (by
        rcases hF.foot with h | ⟨-, h3, -⟩
        · omega
        · omega))
    have a8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have g8 : (saved m top ret regs).getMem (regs .x10 + 8#64) = m.getMem (regs .x10 + 8#64) :=
      hkeep _ (by rcases hpre_13 with h | h <;> omega)
    have g0 : (saved m top ret regs).getMem (regs .x10) = m.getMem (regs .x10) :=
      hkeep _ (by rcases hpre_13 with h | h <;> omega)
    have hkf0 : KeptOrFresh env m (saved m top ret regs) (regs .x10) := .inl ⟨g8, by rw [vecCap_eq, vecCap_eq, g0]⟩
    obtain ⟨hSV0, hlo0, hO, hlen, hw13, hw14⟩ := hide_iff.1 hpre_19
    have hSV1 : SelfV env lo (regs .x10) (saved m top ret regs) f.terms :=
      selfV_keep hSV0 (fun b hb => hkeep b (.inl hb)) (fun j hj => hkeep _ (by
        rw [toNat_add_ofNat (by omega)]; rcases hpre_13 with h | h <;> omega)) (by rw [hn0])
    have hwt0 : WtOk (saved m top ret regs) top w := by
      refine ⟨?_, ?_⟩
      · simp only [saved]; rw [MachineState.getMem_setMem_eq, hw13]
      · simp only [saved]
        rw [MachineState.getMem_setMem_ne (fun e => by
          have := congrArg BitVec.toNat e
          rw [CloneFormsT.es (top := top) (c := 18446744073709551480#64) (k := 136) rfl (by omega),
            CloneFormsT.es (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)] at this
          omega), MachineState.getMem_setMem_eq, hw14]
    simp only [saved] at hM0 hF0 hkf0 g8 hSV1 hwt0
  · -- no terms in `other`
    have hos : os = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen, hc]; rfl)
    subst hos
    exact exitF hp hk hA _ _ rfl hM0 hF0 hkf0 hSV1
  · -- into the outer loop
    have hn0 : (regs .x12).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨hp1, hp2⟩ : (regs .x11).toNat ≥ 0x10000000 ∧ (regs .x11).toNat + 40 * (regs .x12).toNat ≤
        (env.next m).toNat := by
      rcases hpre_15 with h | ⟨h1, h2, -⟩
      · omega
      · unfold Env.Live at h2; omega
    have e40 := sh40' (x := regs .x12) (by omega)
    exact outerF hp hL hnM hnE hnC hnG hnV hcmp hmul hcl hgo hmv hk hstop hpre_3 hA hO hlen hlo0
      ((regs .x12).toNat - 1) _ _
      ⟨rfl, rfl, rfl, g8.symm, by simp only [Tactic.rf]; rw [BitVec.toNat_add, e40]; omega, 0, by omega,
        by simp only [Tactic.rf]; omega, hM0, hF0, hkf0, hSV1, hwt0⟩


/-- **`Form::add_scaled` computes `addScaledRust`**, with 144 bytes of stack beyond its callees'. -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needE needC needG needV : Nat} (hnM : 144 + needM ≤ need) (hnE : 144 + needE ≤ need)
    (hnC : 144 + needC ≤ need) (hnG : 144 + needG ≤ need) (hnV : 144 + needV ≤ need)
    (hcmp : MemcmpSpecT env p L.memcmp.idx needM) (hmul : Field.EMulT.specT env p L.mul.idx needE)
    (hcl : Runtime.CloneUsizeF.CloneSpecF env p L.clone.idx needC)
    (hgo : GrowOneSpecT env 8 40 p L.growOne.idx needG)
    (hmv : MemmoveSpecT env p L.memmove.idx needV) : SpecF env p i need := fun f os w lo lo2 hi2 =>
  Isa.TContract.mono (totalS env p i L hp hL hnM hnE hnC hnG hnV hcmp hmul hcl hgo hmv f os w lo lo2 hi2)
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, ⟨hP.1, hide_iff.2 hP.2⟩, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Layout.AddScaledF
