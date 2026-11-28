/-
  Rv64mc.Proof.Layout.AddScaledF

  `Form::add_scaled(&mut self, other, weight)` computes `Model.addScaledRust`: with `self` holding the terms of
  `f` (`AddScaledVals.SelfV`), `other`'s terms `os` in a region apart from what `add_scaled` writes (`OthV`) and the
  weight's limbs, `self` holds `addScaledRust f ⟨os⟩ w` at the return. `AddScaledT`'s parts again, each with the
  terms `self` holds so far: the search's index is `Model.partitionPointRust` (`AddScaledSearchF`), an equal
  monomial (`memcmp`) gets the weighted coefficient (`AddScaledVals.selfV_coef`), any other is cloned
  (`CloneUsizeF`) and inserted there (`AddScaledVals.selfV_store`), as `Model.addTermRust` does.

  ## Main definitions

  * `OthV`, `PreF`, `PostF`, `SpecF`, `OInvF`

  ## Main results

  * `exitF`, `storeF`, `moveF`, `insF`, `at116F`, `at108F`, `outerF`, `totalF`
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

/-- **The outer loop's head** with `k + 1` of `other`'s terms left, from term `t`: `OInv`, `self` holding the
    terms after `t` steps. -/
def OInvF (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (f : Form)
    (os : List (List Nat × E)) (w : E) (lo : Word) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551472#64 ∧ R .x18 = regs .x10 ∧ R .x23 = 1#64 ∧ R .x24 = M.getMem (regs .x10 + 8#64) ∧
    (R .x22).toNat = (regs .x11).toNat + 40 * (regs .x12).toNat ∧
    ∃ t, t + k + 1 = (regs .x12).toNat ∧ (R .x19).toNat = (regs .x11).toNat + 40 * t ∧
      MemOk env m top ret regs M ∧ FormT env M (regs .x10) ∧ KeptOrFresh env m M (regs .x10) ∧
      SelfV env lo (regs .x10) M ((os.take t).foldl (step w) f.terms)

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
      acc.insertIdx j (mo, c) = (os.take (t + 1)).foldl (step w) f.terms →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 232, ret, top⟩ :: rest, R, M⟩ := by
  intro R M P n T j k2 k18 k23 k24 k25 k21 h22 h26 htk hT hj hM hkf hV hP hn hcap hgap hC hGV hCV h19 h20 hal hacc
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
  have hex := exitF hp hk hA
  have e1 : (n + 1#64).toNat = n.toNat + 1 := toNat_add_ofNat (by omega)
  have hSV' : True → _ := fun _ => hSV
  clear hV hgap hC hM hkf hbuf hpre hA hk hSV hGV hCV hacc
  rv_introT hR
  rv_symT hp stop [50, 324]
  · have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h26, h22]; omega)) hc
      · exact h
    clear hc
    exact h50 hk0 _ _ ⟨rfl, rfl, rfl, g8.symm, h22, t + 1, by omega, h26, m6, hF6, hkf6, hSV' trivial⟩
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
      acc.insertIdx j (mo, c) = (os.take (t + 1)).foldl (step wt) f.terms →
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
      acc.insertIdx w.toNat (mo, c) = (os.take (t + 1)).foldl (step wt) f.terms →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 208, ret, top⟩ :: rest, R, M⟩ := by
  intro R M n w k2 k18 k23 k25 k27 k21 k8 k22 k26 hw hM hkf hF hn hcap hC hSV hlo hCV h19 h20 hal hacc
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
  clear hC hF hM hkf hnl hA hSV hCV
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


end Rv64mc.Proof.Layout.AddScaledF
