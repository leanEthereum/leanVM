/-
  Rv64mc.Proof.Runtime.CloneUsizeF

  `<Vec<usize> as Clone>::clone` copies its source's words: `CloneT`'s total contract with the source's words `ws`
  in its precondition and the result's buffer holding them, its capacity its length, in its postcondition
  (`CloneSpecF`). The source must lie apart from the result's slot, which `clone` writes before `memcpy` reads the
  source. The proof is `CloneT.usize_total`'s run with `memcpy`'s bytes read back as words
  (`GrownWords.getMem_eq_of_getByte`).

  ## Main definitions

  * `ClonePreF`, `ClonePostF`, `CloneSpecF`, `specW`

  ## Main results

  * `usize_totalF`
-/

import Rv64mc.Proof.Runtime.CloneT
import Rv64mc.Proof.Runtime.GrownWords
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Runtime.CloneUsizeF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Runtime.CloneT

/-- The source's `len` words `ws`, apart from the result's slot (sealed for the executor). -/
@[irreducible] def Src (ws : List Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  WordsAt m (regs .x11) ws ∧ (regs .x12).toNat = ws.length ∧
    (ws.length = 0 ∨ (regs .x11).toNat + 8 * ws.length ≤ (regs .x10).toNat ∨
      (regs .x10).toNat + 24 ≤ (regs .x11).toNat)

/-- The result's buffer holding `ws` (sealed for the executor). -/
@[irreducible] def Dst (ws : List Word) (regs : Reg → Word) (m' : MachineState) : Prop :=
  WordsAt m' (vecPtr m' (regs .x10)) ws ∧ vecCap m' (regs .x10) = regs .x12

theorem src_intro {ws : List Word} {regs : Reg → Word} {m : MachineState} (hw : WordsAt m (regs .x11) ws)
    (hl : (regs .x12).toNat = ws.length) (ha : ws.length = 0 ∨ (regs .x11).toNat + 8 * ws.length ≤ (regs .x10).toNat ∨
      (regs .x10).toNat + 24 ≤ (regs .x11).toNat) : Src ws regs m := by
  unfold Src; exact ⟨hw, hl, ha⟩

theorem dst_elim {ws : List Word} {regs : Reg → Word} {m' : MachineState} (h : Dst ws regs m') :
    WordsAt m' (vecPtr m' (regs .x10)) ws ∧ vecCap m' (regs .x10) = regs .x12 := by
  unfold Dst at h; exact h

/-- The functional precondition: `ClonePreT` and `Src`. -/
def ClonePreF (env : Env) (ws : List Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  ClonePreT env 8 regs m ∧ Src ws regs m

/-- The functional postcondition: `ClonePostT` and `Dst`. -/
def ClonePostF (env : Env) (ws : List Word) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  ClonePostT env 8 regs m r' m' ∧ Dst ws regs m'

/-- **The functional total contract of `<Vec<usize> as Clone>::clone`.** -/
def CloneSpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws, HoldsT env p i need (ClonePreF env ws) (ClonePostF env ws) SretVecOut AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws, HoldsW env p i need (ClonePreF env ws) (ClonePostF env ws) SretVecOut

theorem ofF {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : CloneSpecF env p i need) : specW env p i need :=
  fun ws => (h ws).holds_abort_code


variable {env : Env}

/-- An empty source: the result holds no words. -/
theorem dst_nil {ws : List Word} {regs : Reg → Word} {m M : MachineState} {v u w : Word} (h : Src ws regs m)
    (h0 : regs .x12 = 0#64) (hv : v = regs .x12) (ha : (regs .x10).toNat + 24 < 2 ^ 64) :
    Dst ws regs (((M.setMem (regs .x10) v).setMem (regs .x10 + 8#64) u).setMem (regs .x10 + 16#64) w) := by
  unfold Src at h
  obtain ⟨-, hl, -⟩ := h
  rw [h0] at hl
  have : ws = [] := List.eq_nil_of_length_eq_zero (by simpa using hl.symm)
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

/-- The callee-saved registers' five stores below `top` keep `NEXT` and every word below it. -/
abbrev Saves (m : MachineState) (top v1 v2 v3 v4 v5 : Word) : MachineState :=
  ((((m.setMem (top + 18446744073709551608#64) v1).setMem (top + 18446744073709551600#64) v2).setMem
    (top + 18446744073709551592#64) v3).setMem (top + 18446744073709551584#64) v4).setMem
    (top + 18446744073709551576#64) v5

theorem saves_keep {m : MachineState} {top a v1 v2 v3 v4 v5 : Word} (hlim : env.stackLimit.toNat + 48 ≤ top.toNat) :
    env.next (Saves m top v1 v2 v3 v4 v5) = env.next m ∧ (a.toNat < (env.next m).toNat →
      (env.next m).toNat ≤ env.heapEnd.toNat → (Saves m top v1 v2 v3 v4 v5).getMem a = m.getMem a) := by
  have hl := env.layout
  have e : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 40 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => toNat_add_neg hc (by omega)
  have n1 := e 18446744073709551608#64 8 rfl (by omega)
  have n2 := e 18446744073709551600#64 16 rfl (by omega)
  have n3 := e 18446744073709551592#64 24 rfl (by omega)
  have n4 := e 18446744073709551584#64 32 rfl (by omega)
  have n5 := e 18446744073709551576#64 40 rfl (by omega)
  have ne : ∀ b : Word, env.stackLimit.toNat ≤ b.toNat → b ≠ env.nextAddr :=
    fun b h2 h => by rw [h] at h2; omega
  refine ⟨?_, fun ha hn => ?_⟩
  · simp only [Saves]
    rw [Tactic.next_setMem (ne _ (by omega)), Tactic.next_setMem (ne _ (by omega)),
      Tactic.next_setMem (ne _ (by omega)), Tactic.next_setMem (ne _ (by omega)),
      Tactic.next_setMem (ne _ (by omega))]
  · simp only [Saves]
    have hne : ∀ b : Word, env.stackLimit.toNat ≤ b.toNat → a ≠ b := fun b h e' => by rw [e'] at ha; omega
    rw [MachineState.getMem_setMem_ne (hne _ (by omega)),
      MachineState.getMem_setMem_ne (hne _ (by omega)),
      MachineState.getMem_setMem_ne (hne _ (by omega)),
      MachineState.getMem_setMem_ne (hne _ (by omega)),
      MachineState.getMem_setMem_ne (hne _ (by omega))]

/-- A doubleword of a byte copy between aligned buffers. -/
theorem word_of_copy {M M' : MachineState} {q s : Word} {n j : Nat} (hq : q.toNat % 8 = 0) (hs : s.toNat % 8 = 0)
    (hqb : q.toNat + n < 2 ^ 64) (hsb : s.toNat + n < 2 ^ 64)
    (h : ∀ k, k < n → M'.getByte (q + BitVec.ofNat 64 k) = M.getByte (s + BitVec.ofNat 64 k)) (hj : 8 * j + 8 ≤ n) :
    M'.getMem (q + BitVec.ofNat 64 (8 * j)) = M.getMem (s + BitVec.ofNat 64 (8 * j)) := by
  have e : ∀ x : Word, x.toNat + n < 2 ^ 64 → ∀ k, k < 8 →
      x + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 k = x + BitVec.ofNat 64 (8 * j + k) := fun x hx k hk => by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_lt (by rw [toNat_add_lt (by omega)]; omega), toNat_add_lt (by omega), toNat_add_lt (by omega)]
    omega
  refine GrownWords.getMem_eq_of_getByte ?_ ?_ fun k hk => ?_
  · rw [toNat_add_lt (by omega)]; omega
  · rw [toNat_add_lt (by omega)]; omega
  · rw [e _ hqb k hk, e _ hsb k hk]; exact h _ (by omega)

/-- **The copied words**: after the header's stores and `memcpy`, the result's buffer `q` holds the source's
    words. -/
theorem src_len {ws : List Word} {regs : Reg → Word} {m : MachineState} (h : Src ws regs m) :
    (regs .x12).toNat = ws.length := by
  unfold Src at h; exact h.2.1

theorem dst_copy {ws : List Word} {regs : Reg → Word} {m m2 m3 : MachineState} {q : Word}
    (hsrc : Src ws regs m) (hn0 : ws.length ≠ 0) (hq8 : q.toNat % 8 = 0) (hs8 : (regs .x11).toNat % 8 = 0)
    (hqb : q.toNat + 8 * ws.length < 2 ^ 64) (hx : (regs .x10).toNat + 24 < 2 ^ 64)
    (hp : (m3.setMem (regs .x10 + 16#64) (regs .x12)).getMem (regs .x10 + 8#64) = q)
    (hcap : vecCap (m3.setMem (regs .x10 + 16#64) (regs .x12)) (regs .x10) = regs .x12)
    (hcp : ∀ k, k < 8 * ws.length → m3.getByte (q + BitVec.ofNat 64 k) =
      (((m2.setMem (regs .x10) (regs .x12)).setMem (regs .x10 + 8#64) q).setMem (regs .x10 + 16#64)
        0#64).getByte (regs .x11 + BitVec.ofNat 64 k))
    (hqap : (regs .x10).toNat + 24 ≤ q.toNat ∨ q.toNat + 8 * ws.length ≤ (regs .x10).toNat)
    (hkeep : ∀ j, j < ws.length → m2.getMem (regs .x11 + BitVec.ofNat 64 (8 * j)) =
      m.getMem (regs .x11 + BitVec.ofNat 64 (8 * j))) :
    Dst ws regs (m3.setMem (regs .x10 + 16#64) (regs .x12)) := by
  unfold Src at hsrc
  obtain ⟨⟨hsb, hw⟩, hl, hap⟩ := hsrc
  have hap := hap.resolve_left hn0
  unfold Dst vecPtr
  simp only [Layouts.Vec.ptr]
  rw [hp]
  refine ⟨⟨hqb, fun j hj => ?_⟩, hcap⟩
  have h16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_lt (by omega)
  have h8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_lt (by omega)
  have hqj : (q + BitVec.ofNat 64 (8 * j)).toNat = q.toNat + 8 * j := toNat_add_lt (by omega)
  have hsj : (regs .x11 + BitVec.ofNat 64 (8 * j)).toNat = (regs .x11).toNat + 8 * j := toNat_add_lt (by omega)
  rw [MachineState.getMem_setMem_ne (fun e => by rw [e] at hqj; omega), word_of_copy hq8 hs8 hqb (by omega) hcp
    (by omega), MachineState.getMem_setMem_ne (fun e => by rw [e] at hsj; omega),
    MachineState.getMem_setMem_ne (fun e => by rw [e] at hsj; omega),
    MachineState.getMem_setMem_ne (fun e => by rw [e] at hsj; omega), hkeep j hj]
  exact hw j hj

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
/-- **`<Vec<usize> as Clone>::clone` copies its source's words.** -/
theorem usize_totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Gen.Alloc.Vec.VecUsize.AsClone.Clone.Link)
    (hp : p[i]? = some (Gen.Alloc.Vec.VecUsize.AsClone.Clone.tmpl L)) (hL : L.WF p)
    {need needA needM needH : Nat} (hnA : 48 + needA ≤ need) (hnM : 48 + needM ≤ need) (hnH : 48 + needH ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA) (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (hhe : Aborts env p L.handleError.idx needH) : CloneSpecF env p i need := by
  intro ws
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp with [hL] using [hal', hcp, hhe]
  all_goals try exact dst_nil hpre_11 hc (by first | rfl | exact hc.symm) hpre_7
  clone_closeF 3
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
    have hsj : (regs .x11 + BitVec.ofNat 64 (8 * j)).toNat = (regs .x11).toNat + 8 * j := toNat_add_ofNat (by omega)
    rw [keep2_2 _ (.inl (lt_of_lt_of_eq (by omega) (congrArg BitVec.toNat (hsk 0#64).1.symm)))]
    exact (hsk _).2 (by omega) hpre_5

end Rv64mc.Proof.Runtime.CloneUsizeF
