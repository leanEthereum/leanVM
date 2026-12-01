/-
  Rv64mc.Proof.Layout.ConcatFormB

  `<[&[Form]] as Concat<Form>>::concat` (199) never aborts where the heap at entry holds `ccBudget fs0 fs1 fs2`: its
  functional contract (`ConcatFormF.SpecF`) with no stopping set, under `Fits`. The budget is a function of the
  slices' Model values alone: the result's block `24 t + 7` (`t` the three lengths' sum), and per `spec_extend` its
  `seBudget`, whose `reserve` charge `(2 cap + len + n + 8) 24 + 7` is at most `rsvC t = (3 t + 8) 24 + 7` (the
  vector's capacity is `t`, its length and the slice's at most `t` together), and the slice's clones (`formsB`).

  The proof is `ConcatFormF`'s, `alloc` by `AllocW` (its null result and the size check refuted) and each
  `spec_extend` by `SpecExtendFormB`'s contract with its heap use (`SEPreB`, `SEPostB`); each segment carries the room
  for the slices left.

  ## Main definitions

  * `rsvC`, `ccBudget`, `PreB`, `SpecB`, `SEPreB`, `SEPostB`

  ## Main results

  * `rsvB_le`, `call_preB`, `call_postB`, `at112B`, `at96B`, `at74B`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.ConcatFormF
import Rv64mc.Proof.Layout.SpecExtendFormB

namespace Rv64mc.Proof.Layout.ConcatFormB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.StateDerivedB (AllocW)
open Rv64mc.Proof.Layout.SpecExtendFormB (formsB rsvB seBudget)
open Rv64mc.Proof.Layout.ConcatFormT
open Rv64mc.Proof.Layout.ConcatFormF
open Rv64mc.Gen.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat (Link tmpl d_c8_d6dfd6bc_words)
open LeanVM.Protocol.Verifier (Form)

/-! ## The budget and the contract -/

/-- A `spec_extend`'s `reserve` charge into a vector of capacity `t`. -/
def rsvC (t : Nat) : Nat := (3 * t + 8) * 24 + 7

/-- **The heap `concat` may use**: the result's block and the three `spec_extend`s. -/
def ccBudget (fs0 fs1 fs2 : List Form) : Nat :=
  24 * (fs0.length + fs1.length + fs2.length) + 7 + 3 * rsvC (fs0.length + fs1.length + fs2.length) +
    formsB fs0 + formsB fs1 + formsB fs2

/-- **The precondition with no abort**: `PreF`, and the heap at entry holding `ccBudget fs0 fs1 fs2`. -/
def PreB (env : Env) (fs0 fs1 fs2 : List Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreF env fs0 fs1 fs2 regs m ∧ Fits env (fun _ _ => ccBudget fs0 fs1 fs2) regs m

/-- **`<[&[Form]] as Concat<Form>>::concat` with no abort**, concatenating its slices. -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fs0 fs1 fs2, HoldsT env p i need (PreB env fs0 fs1 fs2) (PostF env fs0 fs1 fs2) SretVecOut

/-- `Fits` of `ccBudget`, sealed for the executor. -/
@[irreducible] def FitsS (env : Env) (fs0 fs1 fs2 : List Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  Fits env (fun _ _ => ccBudget fs0 fs1 fs2) regs m

theorem preB_eq {env : Env} {fs0 fs1 fs2 : List Form} :
    (fun regs m => PreF env fs0 fs1 fs2 regs m ∧ FitsS env fs0 fs1 fs2 regs m) = PreB env fs0 fs1 fs2 := by
  unfold PreB FitsS; rfl

variable {env : Env}

/-! ## The calls to `spec_extend` -/

/-- `spec_extend`'s precondition with no abort, sealed so that the executor leaves it as one goal. -/
@[irreducible] def SEPreB (env : Env) (fs : List Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  SpecExtendFormB.PreB env fs regs m

/-- `spec_extend`'s functional postcondition and its heap use, sealed so that the executor keeps it as one
    hypothesis. -/
@[irreducible] def SEPostB (env : Env) (fs : List Form) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  SpecExtendFormF.PostF env fs regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + seBudget fs regs m

theorem se_specB {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : ∀ fs, HoldsT env p i need (SpecExtendFormB.PreB env fs)
      (fun regs m r' m' => SpecExtendFormF.PostF env fs regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + seBudget fs regs m) SpecExtendFormT.OutT) (fs : List Form) :
    HoldsT env p i need (SEPreB env fs) (SEPostB env fs) SpecExtendFormT.OutT := by
  unfold SEPreB SEPostB; exact h fs

/-- **`reserve`'s charge at a call** into the vector at `H` of capacity `c` holding `n`, by a slice of `l`, with
    `n + l ≤ c`: at most `rsvC c`. -/
theorem rsvB_le {m M : MachineState} {H : Word} {n c l : Nat} {R : Reg → Word} (hA : Acc env m M H n c)
    (r10 : R .x10 = H) (hcnt : SpecExtendFormT.cnt R = l) (hroom : n + l ≤ c) : rsvB R M ≤ rsvC c := by
  obtain ⟨-, hn, hc, -⟩ := hA
  unfold rsvB rsvC
  rw [r10, hn, hc, hcnt]
  omega

/-- **A slice's `spec_extend` with no abort**: its functional precondition and the heap holding `rsvC c` and the
    slice's clones. -/
theorem call_preB {m M : MachineState} {top q l : Word} {n c : Nat} {R : Reg → Word} {fs : List Form}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 96 ≤ top.toNat)
    (hF : env.Frame top Tactic.F m M) (hA : Acc env m M (top + 18446744073709551528#64) n c)
    (hs : SliceFT env m top q l) (hv : SliceV env m q l fs) (hroom : n + l.toNat ≤ c)
    (hfit : (env.next M).toNat + rsvC c + formsB fs ≤ env.heapEnd.toNat)
    (r2 : R .x2 = top + 18446744073709551520#64) (r10 : R .x10 = top + 18446744073709551528#64)
    (r11 : R .x11 = q) (r12 : R .x12 = q + (l <<< 4 + l <<< 3)) : SEPreB env fs R M := by
  have hP := call_preF hW hlim hF hA hs hv hroom r2 r10 r11 r12
  unfold SEPreF at hP
  have hle := rsvB_le hA r10 (cnt_of r11 r12 (slice_lt hs hW.heapEnd_le)) hroom
  unfold SEPreB
  refine ⟨hP, ?_⟩
  unfold Fits seBudget
  omega

/-- **After a slice's `spec_extend` with no abort**: `call_postF`, and `NEXT` at most `rsvC c` and the slice's
    clones higher. -/
theorem call_postB {m M m1 : MachineState} {top ret q l : Word} {n c : Nat} {regs R r1 : Reg → Word}
    {acc fs : List Form} (hW : Windows env top m) (hlim : env.stackLimit.toNat + 96 ≤ top.toNat)
    (hsl : Slots M top ret regs) (hF : env.Frame top Tactic.F m M)
    (hA : Acc env m M (top + 18446744073709551528#64) n c) (hV : AccV env M (top + 18446744073709551528#64) c acc)
    (hacc : acc.length = n) (hl : l.toNat = fs.length) (hroom : n + l.toNat ≤ c)
    (hb : q.toNat + 24 * l.toNat < 2 ^ 64)
    (hFs : env.Frame (top + 18446744073709551520#64) (SpecExtendFormT.OutT R M) M m1)
    (hP : SEPostB env fs R M r1 m1) (r10 : R .x10 = top + 18446744073709551528#64) (r11 : R .x11 = q)
    (r12 : R .x12 = q + (l <<< 4 + l <<< 3)) :
    (Acc env m m1 (top + 18446744073709551528#64) (n + l.toNat) c ∧ env.Frame top Tactic.F m m1 ∧
      Slots m1 top ret regs ∧ AccV env m1 (top + 18446744073709551528#64) c (acc ++ fs)) ∧
      (env.next m1).toNat ≤ (env.next M).toNat + rsvC c + formsB fs := by
  unfold SEPostB at hP
  have hP0 : SEPostF env fs R M r1 m1 := by unfold SEPostF; exact hP.1
  have hle := rsvB_le hA r10 (cnt_of r11 r12 hb) hroom
  have hn := hP.2
  unfold seBudget at hn
  exact ⟨call_postF hW hlim hsl hF hA hV hacc hl hroom hb hFs hP0 r10 r11 r12, by omega⟩

section Slices

variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 96 + needS ≤ need)
    (hse : ∀ fs, HoldsT env p L.specExtend.idx needS (SEPreB env fs) (SEPostB env fs) SpecExtendFormT.OutT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {fs0 fs1 fs2 : List Form}
    (hk : ∀ r' m', HoldsT.post env (PostF env fs0 fs1 fs2) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hpre : PreT env regs m) (hv : SlicesV env fs0 fs1 fs2 regs m)
include hp hL hnS hse hk hneed hW h16 h2 hpre hv

set_option rv_sym.heap true in
/-- **The third slice with no abort** (`at112F`), the heap holding one `rsvC` and its clones. -/
theorem at112B :
    ∀ R M, (R .x2 = top + 18446744073709551520#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x11 ∧
        R .x18 = m.getMem (regs .x11 + 40#64) ∧ Saved regs R) → Slots M top ret regs →
      env.Frame top Tactic.F m M → env.Static M → M.code = m.code →
      Acc env m M (top + 18446744073709551528#64)
        ((m.getMem (regs .x11 + 8#64)).toNat + (m.getMem (regs .x11 + 24#64)).toNat) (tot m (regs .x11)) →
      AccV env M (top + 18446744073709551528#64) (tot m (regs .x11)) (fs0 ++ fs1) →
      (env.next M).toNat + rsvC (tot m (regs .x11)) + formsB fs2 ≤ env.heapEnd.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 112, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨v0, v1, v2⟩ := slicesV_elim hv
  have htot : (fs0 ++ fs1 ++ fs2).length = tot m (regs .x11) := by
    unfold tot; simp only [List.length_append]; rw [← v0.1, ← v1.1, ← v2.1]
  have hfin := finF hp hL hk hW h2 hpre (by omega) h16 htot
  intro R M hR hsl hF hS hcd hA hV hfit
  have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
  have hs : True → SliceFT env m top (M.getMem (regs .x11 + 32#64)) (m.getMem (regs .x11 + 40#64)) := fun _ => by
    have := hpre.2.2.2.2.2.2.2.2
    rwa [h2, ← arr_keep (by omega) h2 hpre hF (k := 32) (by omega)] at this
  have hsv : True → SliceV env m (M.getMem (regs .x11 + 32#64)) (m.getMem (regs .x11 + 40#64)) fs2 := fun _ =>
    slice_vals (k := 32) (by omega) h2 hpre hF (by omega) v2
  have hroom : (m.getMem (regs .x11 + 8#64)).toNat + (m.getMem (regs .x11 + 24#64)).toNat +
      (m.getMem (regs .x11 + 40#64)).toNat ≤ tot m (regs .x11) := by unfold tot; omega
  have hacc : (fs0 ++ fs1).length = (m.getMem (regs .x11 + 8#64)).toNat + (m.getMem (regs .x11 + 24#64)).toNat := by
    simp only [List.length_append]; rw [← v0.1, ← v1.1]
  have hl := v2.1
  have hV' : True → AccV env M (top + 18446744073709551528#64) (tot m (regs .x11)) (fs0 ++ fs1) := fun _ => hV
  have hfit' : True → (env.next M).toNat + rsvC (tot m (regs .x11)) + formsB fs2 ≤ env.heapEnd.toNat :=
    fun _ => hfit
  clear hV v0 v1 v2 hv hfit
  rv_introT hR
  rv_symT hp stop [128] with [hL] using [hse fs2]
  · exact call_preB hW hlim hF hA (hs trivial) (hsv trivial) hroom (hfit' trivial) rfl rfl rfl rfl
  · obtain ⟨⟨hA1, hF1, hsl1, hV1⟩, -⟩ := call_postB hW hlim hsl hF hA (hV' trivial) hacc hl hroom
      (slice_lt (hs trivial) hW.heapEnd_le) hret1_14 hret1_16 rfl rfl rfl
    have e : (m.getMem (regs .x11 + 8#64)).toNat + (m.getMem (regs .x11 + 24#64)).toNat +
        (m.getMem (regs .x11 + 40#64)).toNat = tot m (regs .x11) := rfl
    rw [e] at hA1
    exact hfin _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hsl1 hF1 hret1_15 (hret1_17.trans hcd) hA1 hV1

set_option rv_sym.heap true in
/-- **The second slice with no abort** (`at96F`), the heap holding two `rsvC` and the last two slices' clones. -/
theorem at96B :
    ∀ R M, (R .x2 = top + 18446744073709551520#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x11 ∧
        R .x19 = m.getMem (regs .x11 + 24#64) ∧ R .x18 = m.getMem (regs .x11 + 40#64) ∧ Saved regs R) →
      Slots M top ret regs → env.Frame top Tactic.F m M → env.Static M → M.code = m.code →
      Acc env m M (top + 18446744073709551528#64) (m.getMem (regs .x11 + 8#64)).toNat (tot m (regs .x11)) →
      AccV env M (top + 18446744073709551528#64) (tot m (regs .x11)) fs0 →
      (env.next M).toNat + 2 * rsvC (tot m (regs .x11)) + formsB fs1 + formsB fs2 ≤ env.heapEnd.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩ := by
  have h112 := at112B hp hL hnS hse hk hneed hW h16 h2 hpre hv
  obtain ⟨v0, v1, -⟩ := slicesV_elim hv
  intro R M hR hsl hF hS hcd hA hV hfit
  have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
  have hs : True → SliceFT env m top (M.getMem (regs .x11 + 16#64)) (m.getMem (regs .x11 + 24#64)) := fun _ => by
    have := hpre.2.2.2.2.2.2.2.1
    rwa [h2, ← arr_keep (by omega) h2 hpre hF (k := 16) (by omega)] at this
  have hsv : True → SliceV env m (M.getMem (regs .x11 + 16#64)) (m.getMem (regs .x11 + 24#64)) fs1 := fun _ =>
    slice_vals (k := 16) (by omega) h2 hpre hF (by omega) v1
  have hroom : (m.getMem (regs .x11 + 8#64)).toNat + (m.getMem (regs .x11 + 24#64)).toNat ≤ tot m (regs .x11) := by
    unfold tot; omega
  have hacc : fs0.length = (m.getMem (regs .x11 + 8#64)).toNat := v0.1.symm
  have hl := v1.1
  have hV' : True → AccV env M (top + 18446744073709551528#64) (tot m (regs .x11)) fs0 := fun _ => hV
  have hfit' : True → (env.next M).toNat + 2 * rsvC (tot m (regs .x11)) + formsB fs1 + formsB fs2 ≤
      env.heapEnd.toNat := fun _ => hfit
  clear hV v0 v1 hv hfit
  rv_introT hR
  rv_symT hp stop [112] with [hL] using [hse fs1]
  · exact call_preB hW hlim hF hA (hs trivial) (hsv trivial) hroom (by have := hfit' trivial; omega) rfl rfl rfl
      rfl
  · obtain ⟨⟨hA1, hF1, hsl1, hV1⟩, hn1⟩ := call_postB hW hlim hsl hF hA (hV' trivial) hacc hl hroom
      (slice_lt (hs trivial) hW.heapEnd_le) hret1_14 hret1_16 rfl rfl rfl
    exact h112 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hsl1 hF1 hret1_15 (hret1_17.trans hcd) hA1 hV1
      (by have := hfit' trivial; omega)

set_option rv_sym.heap true in
/-- **From the join after `alloc` with no abort** (`at74F`), the heap holding three `rsvC` and the slices'
    clones. -/
theorem at74B :
    ∀ R M, (R .x2 = top + 18446744073709551520#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x11 ∧
        R .x20 = m.getMem (regs .x11 + 8#64) ∧ R .x19 = m.getMem (regs .x11 + 24#64) ∧
        R .x18 = m.getMem (regs .x11 + 40#64) ∧ Saved regs R) →
      Slots M top ret regs → env.Frame top Tactic.F m M → env.Static M → M.code = m.code →
      (R .x21).toNat = tot m (regs .x11) → (R .x21).toNat * 24 < 2 ^ 63 →
      ((R .x21).toNat = 0 ∨ (env.Fresh m M (R .x10) ((R .x21).toNat * 24) ∧ (R .x10).toNat % 8 = 0)) →
      (env.next M).toNat + 3 * rsvC (tot m (regs .x11)) + formsB fs0 + formsB fs1 + formsB fs2 ≤
        env.heapEnd.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 74, ret, top⟩ :: rest, R, M⟩ := by
  have h96 := at96B hp hL hnS hse hk hneed hW h16 h2 hpre hv
  obtain ⟨v0, -, -⟩ := slicesV_elim hv
  intro R M hR hsl hF hS hcd hc hc63 hB hfit
  have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
  obtain ⟨hA0, hF0, hS0, hk0⟩ := hdr_ok hlim h16 hW hF hS hc63 hB
  have hsl0 := hsl.keep (by omega) hk0
  rw [hc] at hA0
  have hV0 : AccV env (hdr M top (R .x21) (R .x10)) (top + 18446744073709551528#64) (tot m (regs .x11)) [] :=
    ⟨by simpa using BitVec.isLt _, fun k hk => absurd hk (by simp)⟩
  have hs : True → SliceFT env m top (M.getMem (regs .x11)) (m.getMem (regs .x11 + 8#64)) := fun _ => by
    have := hpre.2.2.2.2.2.2.1
    have hk := arr_keep (by omega) h2 hpre hF (k := 0) (by omega)
    rw [BitVec.add_zero] at hk
    rwa [h2, ← hk] at this
  have hsv : True → SliceV env m (M.getMem (regs .x11)) (m.getMem (regs .x11 + 8#64)) fs0 := fun _ => by
    have := slice_vals (k := 0) (fs := fs0) (by omega) h2 hpre hF (by omega) (by simpa using v0)
    simpa using this
  have hroom : 0 + (m.getMem (regs .x11 + 8#64)).toNat ≤ tot m (regs .x11) := by unfold tot; omega
  have hc0 : (hdr M top (R .x21) (R .x10)).code = m.code := by simp only [hdr, MachineState.code_setMem]; exact hcd
  have hl := v0.1
  have hV' : True → AccV env (hdr M top (R .x21) (R .x10)) (top + 18446744073709551528#64) (tot m (regs .x11)) [] :=
    fun _ => hV0
  have := hW.top_le
  have hNh : env.next (hdr M top (R .x21) (R .x10)) = env.next M := by
    have g : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 96 → (top + c).toNat = top.toNat - k :=
      fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
    simp only [hdr]
    rw [Env.next_setMem_stack (by rw [g _ 72 rfl (by omega)]; omega),
      Env.next_setMem_stack (by rw [g _ 80 rfl (by omega)]; omega),
      Env.next_setMem_stack (by rw [g _ 88 rfl (by omega)]; omega)]
  have hfit' : True → (env.next M).toNat + 3 * rsvC (tot m (regs .x11)) + formsB fs0 + formsB fs1 + formsB fs2 ≤
      env.heapEnd.toNat := fun _ => hfit
  have hcall : True → (env.next (hdr M top (R .x21) (R .x10))).toNat + rsvC (tot m (regs .x11)) + formsB fs0 ≤
      env.heapEnd.toNat := fun _ => by rw [hNh]; omega
  have hNh' : True → (env.next (hdr M top (R .x21) (R .x10))).toNat = (env.next M).toNat := fun _ => by rw [hNh]
  clear hk0 hsl hB hc hc63 hV0 v0 hv hfit hNh
  rv_introT hR
  rv_symT hp stop [96] with [hL] using [hse fs0]
  · exact call_preB hW hlim hF0 hA0 (hs trivial) (hsv trivial) hroom (hcall trivial) rfl rfl rfl rfl
  · obtain ⟨⟨hA1, hF1, hsl1, hV1⟩, hn1⟩ := call_postB hW hlim hsl0 hF0 hA0 (hV' trivial) rfl hl hroom
      (slice_lt (hs trivial) hW.heapEnd_le) hret1_14 hret1_16 rfl rfl rfl
    rw [Nat.zero_add] at hA1
    rw [List.nil_append] at hV1
    exact h96 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hsl1 hF1 hret1_15 (hret1_17.trans hc0) hA1 hV1
      (by have := hfit' trivial; have := hNh' trivial; omega)

end Slices

/-! ## The entry -/

/-- The three lengths' sum, from the slices' values. -/
theorem tot_eq {fs0 fs1 fs2 : List Form} {regs : Reg → Word} {m : MachineState} (hv : SlicesV env fs0 fs1 fs2 regs m) :
    tot m (regs .x11) = fs0.length + fs1.length + fs2.length := by
  obtain ⟨v0, v1, v2⟩ := slicesV_elim hv
  unfold tot; rw [v0.1, v1.1, v2.1]

/-- `ccBudget` with the lengths' sum as `tot`. -/
theorem fits_tot {fs0 fs1 fs2 : List Form} {regs : Reg → Word} {m : MachineState} (hv : SlicesV env fs0 fs1 fs2 regs m)
    (hf : FitsS env fs0 fs1 fs2 regs m) :
    (env.next m).toNat + 24 * tot m (regs .x11) + 7 + 3 * rsvC (tot m (regs .x11)) + formsB fs0 + formsB fs1 +
      formsB fs2 ≤ env.heapEnd.toNat := by
  unfold FitsS Fits ccBudget at hf
  simp only at hf
  rw [tot_eq hv]
  omega

set_option rv_sym.heap true in
/-- **`<[&[Form]] as Concat<Form>>::concat` never aborts** where the heap holds `ccBudget fs0 fs1 fs2`, and
    concatenates its slices. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd : DataRef.InData env [(L.d_c8_d6dfd6bc, d_c8_d6dfd6bc_words)])
    {need needA needS needH : Nat} (hnA : 96 + needA ≤ need) (hnS : 96 + needS ≤ need) (hnH : 96 + needH ≤ need)
    (hal : AllocW env p L.alloc.idx needA)
    (hse : ∀ fs, HoldsT env p L.specExtend.idx needS (SpecExtendFormB.PreB env fs)
      (fun regs m r' m' => SpecExtendFormF.PostF env fs regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + seBudget fs regs m) SpecExtendFormT.OutT)
    (hhe : Aborts env p L.handleError.idx needH) : SpecB env p i need := by
  intro fs0 fs1 fs2
  suffices h : HoldsT env p i need (fun regs m => PreF env fs0 fs1 fs2 regs m ∧ FitsS env fs0 fs1 fs2 regs m)
      (PostF env fs0 fs1 fs2) SretVecOut by rwa [preB_eq] at h
  have hse' := se_specB hse
  have hw1 := hd.words (List.mem_cons_self ..)
  rv_autoT hp stop [74] with [hL, hw1] using [hal, hhe]
  all_goals try exact (Layout.CloneFormsT.data_ok hpre_20 hd (List.mem_cons_self ..) (by decide)).1
  all_goals try exact (Layout.CloneFormsT.data_ok hpre_20 hd (List.mem_cons_self ..) (by decide)).2
  -- the size check's failure: not reached, the lengths' sum is below `2^30`
  all_goals try (have hpre : PreT env regs m :=
                   ⟨⟨hpre_6, hpre_7⟩, hpre_8, hpre_9, ⟨hpre_10, hpre_11⟩, hpre_12, hpre_13, hpre_14, hpre_15, hpre_16⟩
                 have := sum_ok hpre hpre_20.heapEnd_le
                 have e : (384307168202282325#64).toNat = 384307168202282325 := rfl
                 rw [BitVec.lt_def] at hc
                 omega)
  all_goals
    have hpre : PreT env regs m :=
      ⟨⟨hpre_6, hpre_7⟩, hpre_8, hpre_9, ⟨hpre_10, hpre_11⟩, hpre_12, hpre_13, hpre_14, hpre_15, hpre_16⟩
    have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
    obtain ⟨hsum, hlt⟩ := sum_ok hpre hpre_20.heapEnd_le
    have hfit := fits_tot hpre_17 hpre_18
    obtain ⟨h24, h63⟩ := sz24 hc_1
    obtain ⟨hsl0, hF0, hS0, hc0, hn0⟩ := saved_ok (ret := ret) (regs := regs) hlim hpre_5 hpre_4
    simp only [saved] at hsl0 hF0 hS0 hc0 hn0
    have h74 := at74B hp hL hnS hse' hk hpre_3 hpre_20 hpre_19 hpre_2 hpre hpre_17
  · have h0 : tot m (regs .x11) = 0 := by
      have := congrArg BitVec.toNat hc
      rw [h24, hsum, BitVec.toNat_ofNat] at this
      omega
    refine h74 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hsl0 hF0 hS0 hc0 ?_ ?_ (.inl ?_) ?_
    · simp only [Tactic.rf]; rw [h0]; rfl
    · simp only [Tactic.rf]; simp
    · simp only [Tactic.rf]; rfl
    · have := congrArg BitVec.toNat hn0; omega
  · show (_ : Word).toNat < 2 ^ 63
    rw [h24]; omega
  · simp only [Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]
    rw [h24, hsum]; have := congrArg BitVec.toNat hn0; omega
  · have e96 : (top + 18446744073709551520#64).toNat = top.toNat - 96 :=
      Runtime.CloneT.toNat_add_neg (k := 96) rfl (by omega)
    have hk1 := fun (x : Word) (l1 : top.toNat - 64 ≤ x.toNat) (_ : x.toNat < top.toNat) =>
      keep1_1 x (by rw [BitVec.le_def, e96]; omega)
    have hb1 := hret1_19
    simp only [Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at hb1
    rw [h24, hsum] at hb1
    rw [h24] at hret1_18
    refine h74 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (hsl0.keep (by omega) hk1)
      (hF0.trans hret1_14 (by rw [e96]; omega) fun b hb => hb.elim) hret1_15 (hret1_20.trans hc0) ?_ ?_
      (.inr ⟨⟨?_, ?_⟩, ?_⟩) (by have := congrArg BitVec.toNat hn0; omega)
    · simp only [Tactic.rf]; exact hsum
    · simp only [Tactic.rf]; omega
    · simp only [Tactic.rf]; omega
    · simp only [Tactic.rf]; omega
    · simp only [Tactic.rf]; exact hret1_17

/-! ## The heap use -/

section Lower

variable {H : Word}

/-- A slice at a lower heap end: its headers below `NEXT` or at or above the stack top. -/
theorem sliceFT_lower {m : MachineState} {top q n : Word} (h : SliceFT env m top q n)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hn : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hle : (env.next m).toNat ≤ H.toNat) : SliceFT (env.lowerHeap H) m top q n := by
  rcases h with h0 | ⟨hw, hloc, hF⟩
  · exact .inl h0
  have hp : Runtime.WinB.Placed env m q (24 * n.toNat) := by
    rcases hloc with h | h
    · exact .inl h
    · exact .inr (by omega)
  refine .inr ⟨Runtime.WinB.InWin.lower hw hp hn hle, hloc, fun k hk => ?_⟩
  have hw' := hw
  unfold InWin at hw'
  have := (env.next m).isLt
  have ek : (q + BitVec.ofNat 64 (24 * k)).toNat = q.toNat + 24 * k := toNat_add_ofNat (by omega)
  refine AddScaledLowerB.formT_lower (hF k hk) ?_ hn hle
  rcases hloc with h | h
  · exact .inl (by rw [ek]; omega)
  · exact .inr (by omega)

/-- **`PreB` at the heap end `NEXT + ccBudget`**: the result's slot and the array the caller's, the slices'
    headers below `NEXT` or on the stack. -/
theorem preB_lower {fs0 fs1 fs2 : List Form} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState}
    {hE : Word} (h : HoldsT.pre env need (PreB env fs0 fs1 fs2) ret top regs m)
    (hle : (env.next m).toNat + ccBudget fs0 fs1 fs2 = hE.toNat) : PreB (env.lowerHeap hE) fs0 fs1 fs2 regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨⟨hsr, hw10, ha10, hown, hw11, ha11, s0, s1, s2⟩, hv⟩, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; simp only at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  have hp : ∀ a k, env.Owned m (regs .x2) a k → Runtime.WinB.Placed env m a k := fun a k ho => by
    rcases ho.1 with h | h
    · exact .inl h
    · exact .inr (by omega)
  refine ⟨⟨⟨hsr, Runtime.WinB.InWin.lower hw10 (hp _ _ hsr) hn hge, ha10, hown,
    Runtime.WinB.InWin.lower hw11 (hp _ _ hown) hn hge, ha11, sliceFT_lower s0 hlim hn hge,
    sliceFT_lower s1 hlim hn hge, sliceFT_lower s2 hlim hn hge⟩, ?_⟩, ?_⟩
  · unfold SlicesV at hv ⊢; exact hv
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`concat`'s heap use**: `NEXT` at most `ccBudget fs0 fs1 fs2` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) (fs0 fs1 fs2 : List Form) :
    HoldsT env p i need (PreB env fs0 fs1 fs2)
      (fun regs m r' m' => PostF env fs0 fs1 fs2 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + ccBudget fs0 fs1 fs2)
      SretVecOut :=
  HoldsT.within (Pre := fun e => PreB e fs0 fs1 fs2) (B := fun _ _ => ccBudget fs0 fs1 fs2) (h fs0 fs1 fs2)
    (fun hE => hl hE fs0 fs1 fs2) fun _ _ _ _ _ h hE => preB_lower h hE

end Lower

end Rv64mc.Proof.Layout.ConcatFormB

/-- info: 'Rv64mc.Proof.Layout.ConcatFormB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.ConcatFormB.total

/-- info: 'Rv64mc.Proof.Layout.ConcatFormB.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.ConcatFormB.within
