/-
  Rv64mc.Proof.Runtime.CloneEF

  `<Vec<E> as Clone>::clone` (function 55) copies its source's elements: `CloneT`'s total contract with the
  source's `E`s `es` (`EListAt`) in its precondition and the result's buffer holding them, its capacity its length, in
  its postcondition (`CloneSpecF`). The source must lie apart from the result's slot, which `clone` writes before
  `memcpy` reads the source (as `Spec.Runtime.CloneESpecR` asks). The proof is `CloneT.e_total`'s run with `memcpy`'s
  bytes read back as words (`CloneUsizeF.word_of_copy`), two per element.

  ## Main definitions

  * `Src`, `Dst`, `ClonePreF`, `ClonePostF`, `CloneSpecF`, `specW`

  ## Main results

  * `dst_nil`, `dst_copy`, `e_totalF`
-/

import Rv64mc.Proof.Runtime.CloneUsizeF

namespace Rv64mc.Proof.Runtime.CloneEF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Runtime.CloneT
open Rv64mc.Proof.Runtime.CloneUsizeF (saves_keep word_of_copy)

/-- The source's `len` elements `es`, apart from the result's slot (sealed for the executor). -/
@[irreducible] def Src (es : List (Word × Word)) (regs : Reg → Word) (m : MachineState) : Prop :=
  EListAt m (regs .x11) es ∧ (regs .x12).toNat = es.length ∧
    (es.length = 0 ∨ (regs .x11).toNat + 16 * es.length ≤ (regs .x10).toNat ∨
      (regs .x10).toNat + 24 ≤ (regs .x11).toNat)

/-- The result's buffer holding `es` (sealed for the executor). -/
@[irreducible] def Dst (es : List (Word × Word)) (regs : Reg → Word) (m' : MachineState) : Prop :=
  EListAt m' (vecPtr m' (regs .x10)) es ∧ vecCap m' (regs .x10) = regs .x12

theorem src_intro {es : List (Word × Word)} {regs : Reg → Word} {m : MachineState} (hw : EListAt m (regs .x11) es)
    (hl : (regs .x12).toNat = es.length) (ha : es.length = 0 ∨ (regs .x11).toNat + 16 * es.length ≤ (regs .x10).toNat ∨
      (regs .x10).toNat + 24 ≤ (regs .x11).toNat) : Src es regs m := by
  unfold Src; exact ⟨hw, hl, ha⟩

theorem dst_elim {es : List (Word × Word)} {regs : Reg → Word} {m' : MachineState} (h : Dst es regs m') :
    EListAt m' (vecPtr m' (regs .x10)) es ∧ vecCap m' (regs .x10) = regs .x12 := by
  unfold Dst at h; exact h

/-- The functional precondition: `ClonePreT` and `Src`. -/
def ClonePreF (env : Env) (es : List (Word × Word)) (regs : Reg → Word) (m : MachineState) : Prop :=
  ClonePreT env 16 regs m ∧ Src es regs m

/-- The functional postcondition: `ClonePostT` and `Dst`. -/
def ClonePostF (env : Env) (es : List (Word × Word)) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  ClonePostT env 16 regs m r' m' ∧ Dst es regs m'

/-- **The functional total contract of `<Vec<E> as Clone>::clone`.** -/
def CloneSpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ es, HoldsT env p i need (ClonePreF env es) (ClonePostF env es) SretVecOut AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ es, HoldsW env p i need (ClonePreF env es) (ClonePostF env es) SretVecOut

theorem ofF {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : CloneSpecF env p i need) : specW env p i need :=
  fun es => (h es).holds_abort_code

variable {env : Env}

/-- An empty source: the result holds no elements. -/
theorem dst_nil {es : List (Word × Word)} {regs : Reg → Word} {m M : MachineState} {v u w : Word}
    (h : Src es regs m) (h0 : regs .x12 = 0#64) (hv : v = regs .x12) (ha : (regs .x10).toNat + 24 < 2 ^ 64) :
    Dst es regs (((M.setMem (regs .x10) v).setMem (regs .x10 + 8#64) u).setMem (regs .x10 + 16#64) w) := by
  unfold Src at h
  obtain ⟨-, hl, -⟩ := h
  rw [h0] at hl
  have : es = [] := List.eq_nil_of_length_eq_zero (by simpa using hl.symm)
  subst this
  unfold Dst
  refine ⟨⟨by simpa using (vecPtr _ (regs .x10)).isLt, fun k h => absurd h (by simp)⟩, ?_⟩
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  unfold vecCap
  rw [show regs .x10 + BitVec.ofNat 64 Layouts.Vec.cap = regs .x10 from BitVec.add_zero _,
    MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
    MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
    MachineState.getMem_setMem_eq, hv]

theorem src_len {es : List (Word × Word)} {regs : Reg → Word} {m : MachineState} (h : Src es regs m) :
    (regs .x12).toNat = es.length := by
  unfold Src at h; exact h.2.1

/-- **The copied elements**: after the header's stores and `memcpy`, the result's buffer `q` holds the source's
    elements, two words each. -/
theorem dst_copy {es : List (Word × Word)} {regs : Reg → Word} {m m2 m3 : MachineState} {q : Word}
    (hsrc : Src es regs m) (hn0 : es.length ≠ 0) (hq8 : q.toNat % 8 = 0) (hs8 : (regs .x11).toNat % 8 = 0)
    (hqb : q.toNat + 16 * es.length < 2 ^ 64) (hx : (regs .x10).toNat + 24 < 2 ^ 64)
    (hp : (m3.setMem (regs .x10 + 16#64) (regs .x12)).getMem (regs .x10 + 8#64) = q)
    (hcap : vecCap (m3.setMem (regs .x10 + 16#64) (regs .x12)) (regs .x10) = regs .x12)
    (hcp : ∀ k, k < 16 * es.length → m3.getByte (q + BitVec.ofNat 64 k) =
      (((m2.setMem (regs .x10) (regs .x12)).setMem (regs .x10 + 8#64) q).setMem (regs .x10 + 16#64)
        0#64).getByte (regs .x11 + BitVec.ofNat 64 k))
    (hqap : (regs .x10).toNat + 24 ≤ q.toNat ∨ q.toNat + 16 * es.length ≤ (regs .x10).toNat)
    (hkeep : ∀ j, j < 2 * es.length → m2.getMem (regs .x11 + BitVec.ofNat 64 (8 * j)) =
      m.getMem (regs .x11 + BitVec.ofNat 64 (8 * j))) :
    Dst es regs (m3.setMem (regs .x10 + 16#64) (regs .x12)) := by
  unfold Src at hsrc
  obtain ⟨⟨hsb, hw⟩, hl, hap⟩ := hsrc
  simp only [Layouts.E.byteSize] at hsb
  have hap := hap.resolve_left hn0
  unfold Dst vecPtr
  simp only [Layouts.Vec.ptr]
  rw [hp]
  have h16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_lt (by omega)
  have h8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_lt (by omega)
  have word : ∀ j, j < 2 * es.length → (m3.setMem (regs .x10 + 16#64) (regs .x12)).getMem
      (q + BitVec.ofNat 64 (8 * j)) = m.getMem (regs .x11 + BitVec.ofNat 64 (8 * j)) := fun j hj => by
    have hqj : (q + BitVec.ofNat 64 (8 * j)).toNat = q.toNat + 8 * j := toNat_add_lt (by omega)
    have hsj : (regs .x11 + BitVec.ofNat 64 (8 * j)).toNat = (regs .x11).toNat + 8 * j := toNat_add_lt (by omega)
    rw [MachineState.getMem_setMem_ne (fun e => by rw [e] at hqj; omega), word_of_copy hq8 hs8 hqb (by omega) hcp
      (by omega), MachineState.getMem_setMem_ne (fun e => by rw [e] at hsj; omega),
      MachineState.getMem_setMem_ne (fun e => by rw [e] at hsj; omega),
      MachineState.getMem_setMem_ne (fun e => by rw [e] at hsj; omega), hkeep j hj]
  have addr : ∀ x : Word, x.toNat + 16 * es.length < 2 ^ 64 → ∀ k c, k < es.length → c < 2 →
      x + BitVec.ofNat 64 (Layouts.E.byteSize * k) + BitVec.ofNat 64 (8 * c) = x + BitVec.ofNat 64 (8 * (2 * k + c)) :=
    fun x hx k c hk hc => by
    apply BitVec.eq_of_toNat_eq
    simp only [Layouts.E.byteSize]
    rw [toNat_add_lt (by rw [toNat_add_lt (by omega)]; omega), toNat_add_lt (by omega), toNat_add_lt (by omega)]
    omega
  refine ⟨⟨by simp only [Layouts.E.byteSize]; omega, fun k hk => ?_⟩, hcap⟩
  have he := hw k hk
  simp only [EAt, Layouts.E.c0, Layouts.E.c1] at he ⊢
  rw [show (0 : Nat) = 8 * 0 from rfl, show (8 : Nat) = 8 * 1 from rfl] at he ⊢
  rw [addr _ hsb k 0 hk (by omega), addr _ hsb k 1 hk (by omega)] at he
  rw [addr _ (by omega) k 0 hk (by omega), addr _ (by omega) k 1 hk (by omega), word _ (by omega), word _ (by omega)]
  exact he

set_option hygiene false in
/-- What is left after `rv_autoT` of either template, for `T` of `2 ^ s` bytes. -/
local macro "clone_closeF " s:num : tactic => `(tactic| (
    all_goals try simp only [rvCapAt, rvPtrAt, vecLen, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr,
      Layouts.Vec.len] at *
    all_goals try rv_closeT
    all_goals
      obtain ⟨hsh, hle⟩ := shl_ok (s := $s) (by decide) hc_1
      simp only [show (9223372036854775800#64 : Word).toNat = 9223372036854775800 from rfl, Nat.reducePow] at hsh hle
      have hl := env.layout
      have hEnd := hpre_13.heapEnd_le
      have ho : (regs .x10).toNat + 24 < 2 ^ 64 := hpre_7
    -- `len * size = 0` with `len ≠ 0`: not reached, `len` is below `2 ^ 61`
    all_goals try
      have h0 : (regs .x12 <<< $s).toNat = 0 := by rw [hc_2]; rfl
      exact absurd (BitVec.eq_of_toNat_eq (by rw [show (0#64 : Word).toNat = 0 from rfl]; omega)) hc
    -- the copy's source: the old buffer, below `NEXT`
    all_goals
      have hn0 : (regs .x12).toNat ≠ 0 := by
        intro h
        have h3 : regs .x12 <<< $s = 0#64 := BitVec.eq_of_toNat_eq (by rw [hsh, h]; rfl)
        first | exact hc_2 h3 | exact hc h3
    -- `len = 0` with `len * size ≠ 0`: not reached
    all_goals try exact absurd (congrArg BitVec.toNat hc) hn0
    all_goals
      obtain ⟨hq1, hq2, hq3⟩ := hpre_10.resolve_left hn0
      unfold Env.Live at hq2
    · omega
    · omega
    · intro _ b h1 h2
      unfold InRange at h1 h2
      omega
    · have hn2 := hret2_14.2.1
      rw [hsh]
      exact .inr ⟨.inl ⟨by omega, by omega⟩, by unfold OffStack; omega, inWindow_iff.2 (.inl ⟨by omega, by omega⟩),
        by unfold OffStack; omega⟩
    -- after the copy: the header's words, in the caller's object, kept by `memcpy`
    all_goals
      have hW : InWin env (regs .x10) 24 := hpre_8
      have hnP : env.next (((m2.setMem (regs .x10) (regs .x12)).setMem (regs .x10 + 8#64) (r2 .x10)).setMem
          (regs .x10 + 16#64) 0#64) = env.next m2 := by
        rw [next_setMem_win hW (o := 16) (by decide), next_setMem_win hW (o := 8) (by decide),
          next_setMem_win0 hW (by decide)]
      simp only [CopyOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hnP] at keep3_2
      have h8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
      have h48 : (top + 0xffffffffffffffd0#64).toNat = top.toNat - 48 := toNat_add_neg rfl (by omega)
      have hown : (regs .x10).toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x10).toNat := by
        rw [← hpre_2]; exact hpre_6
      have hn2 := hret2_14.2.1
      have hc3 : m3.getMem (regs .x10) = regs .x12 := by
        rw [keep3_2 _ (by omega) (not_dwordsOf hret2_17 (by omega)),
          MachineState.getMem_setMem_ne (FinishGrow.ne16 ho).symm,
          MachineState.getMem_setMem_ne (FinishGrow.ne8 ho).symm,
          MachineState.getMem_setMem_eq]
      have hp3 : m3.getMem (regs .x10 + 8#64) = r2 .x10 := by
        rw [keep3_2 _ (by omega) (not_dwordsOf hret2_17 (by omega)),
          MachineState.getMem_setMem_ne (FinishGrow.ne816 ho), MachineState.getMem_setMem_eq]
      have hnF : env.next (m3.setMem (regs .x10 + 16#64) (regs .x12)) = env.next m3 :=
        next_setMem_win hW (o := 16) (by decide)
      have hn3 := hret3_14.1
      rw [hnP] at hn3
      rw [hsh] at hret2_18
    · rw [hc3, hp3]
      refine .inr ⟨by omega, ?_, hret2_17⟩
      unfold Env.Live
      rw [hnF]
      omega
    · rw [hc3]; omega
    · rw [hc3]
    · exact .inr ⟨by rw [hp3]; omega, by rw [hp3, hnF]; omega⟩))


set_option rv_sym.heap true in
/-- **`<Vec<E> as Clone>::clone` copies its source's elements.** -/
theorem e_totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Gen.Alloc.Vec.VecE.AsClone.Clone.Link)
    (hp : p[i]? = some (Gen.Alloc.Vec.VecE.AsClone.Clone.tmpl L)) (hL : L.WF p)
    {need needA needM needH : Nat} (hnA : 48 + needA ≤ need) (hnM : 48 + needM ≤ need) (hnH : 48 + needH ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA) (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (hhe : Aborts env p L.handleError.idx needH) : CloneSpecF env p i need := by
  intro es
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp with [hL] using [hal', hcp, hhe]
  all_goals try exact dst_nil hpre_11 hc (by first | rfl | exact hc.symm) hpre_7
  clone_closeF 4
  · have hl0 := src_len hpre_11
    have hsk := fun a => saves_keep (env := env) (m := m) (top := top) (a := a) (v1 := ret) (v2 := regs .x8)
      (v3 := regs .x9) (v4 := regs .x18) (v5 := regs .x19) (by omega)
    refine dst_copy hpre_11 (by omega) hret2_17 hq3 (by omega) ho
      (by
        have h16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
        rw [MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega), hp3])
      (by
        have h16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
        unfold vecCap
        rw [show regs .x10 + BitVec.ofNat 64 Layouts.Vec.cap = regs .x10 from BitVec.add_zero _,
          MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega), hc3])
      (fun k hk => hret3_17 k (by rw [hsh]; omega)) (by omega) (fun j hj => ?_)
    have hsj : (regs .x11 + BitVec.ofNat 64 (8 * j)).toNat = (regs .x11).toNat + 8 * j :=
      toNat_add_ofNat (by omega)
    rw [keep2_2 _ (.inl (lt_of_lt_of_eq (by omega) (congrArg BitVec.toNat (hsk 0#64).1.symm)))]
    exact (hsk _).2 (by omega) hpre_5

end Rv64mc.Proof.Runtime.CloneEF

/-- info: 'Rv64mc.Proof.Runtime.CloneEF.e_totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.CloneEF.e_totalF
