/-
  Rv64mc.Proof.Bus.BusBalB.PCForms

  The side loop's forms as Model values (`BusBalB.PartC`): the six `Vec<Form>`s at `P` (the forms' buffer), three
  `Form`s each, every one a `self` value of `add_scaled` (`AddScaledVals.SelfV`) over `[lo, NEXT)` and in `[lo, W)`,
  with at most `B o s` terms, monomials at most `2` long and reading only `TABLE_WIDTHS[o]` columns (`FormsM`). It
  is kept

  * by a memory agreeing below `W` (`formsM_keepW`): every call and store of the side loop but `add_scaled` into one
    of the forms, `W` being `NEXT` at the block's start;
  * by `add_scaled` into form `(o0, s0)` (`formsM_add`): the other forms are read through words the call keeps
    (`others_kept`, from `BusBalT.FSep`), so each is the same value (`selfV_congr`), the target's value the call's.

  At the loop's head it holds with no term (`formsM_init`, from `FormsInit`), and at the loop's exit it gives
  `FormsOut` (`formsOut_of`).

  ## Main definitions

  * `FH`, `FormM`, `FormsM`

  ## Main results

  * `selfV_keepW`, `selfV_congr`, `formM_keepW`, `formsM_keepW`, `others_kept`, `formsM_add`, `formsM_init`,
    `formsOut_of`
-/

import Rv64mc.Proof.Bus.BusBalB.PCModel
import Rv64mc.Proof.Bus.BusBalB.Defs
import Rv64mc.Proof.Bus.BusBalT.SideB12
import Rv64mc.Proof.Layout.AddScaledBG

namespace Rv64mc.Proof.Bus.BusBalB.PC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Layout.FormReprT (FormT FormsT)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV selfV_parts termIn_copy termIn_mono formIn_mono)
open Rv64mc.Proof.Layout.LayoutOkB (FormIdxOk)
open Rv64mc.Proof.Bus.BusBalT (FormFoot FPiece FSep BusFormsT)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open LeanVM.Protocol.Verifier (Form)
open LeanVM.Parameters (E)

variable {env : Env}

/-! ## One `self` value kept -/

theorem cap_toNat {α : Type} {El : MachineState → Word → List α → Prop} {M : MachineState} {a q : Word}
    {cap : Nat}
    {xs : List α} (hv : VecAt El M a q cap xs) : (vecCap M a).toNat = cap := by
  rw [hv.cap_eq, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := hv.cap_lt; omega)

/-- **`self` kept below `W`**: a value in `[lo, W)` is kept by a memory agreeing below `W` and on its header. -/
theorem selfV_keepW {lo W a : Word} {M M' : MachineState} {acc : List (List Nat × E)}
    (h : SelfV env lo a M acc) (hW : FormIn lo W M a ⟨acc⟩)
    (hk : ∀ b : Word, b.toNat < W.toNat → M'.getMem b = M.getMem b)
    (ha : ∀ j, j < 3 → M'.getMem (a + BitVec.ofNat 64 (8 * j)) = M.getMem (a + BitVec.ofNat 64 (8 * j)))
    (hn : W.toNat ≤ (env.next M').toNat) : SelfV env lo a M' acc ∧ FormIn lo W M' a ⟨acc⟩ := by
  obtain ⟨-, hle, hpb, -, -⟩ := selfV_parts h
  have hF' := Layout.FormInKeep.formIn_keep hW ha fun b _ h2 => hk b h2
  obtain ⟨q, cap, hv, hb⟩ := hW
  have hp : vecPtr M' a = vecPtr M a := by have := ha 1 (by omega); simpa [vecPtr] using this
  have hc : vecCap M' a = vecCap M a := by have := ha 0 (by omega); simpa [vecCap] using this
  refine ⟨⟨formIn_mono hF' hn, fun t ht => ?_⟩, hF'⟩
  rw [hp, hc]
  have hq : vecPtr M a = q := hv.ptr_eq
  have hcap := cap_toNat hv
  have hT8 : (vecPtr M a + BitVec.ofNat 64 (40 * t) + 8#64).toNat = (vecPtr M a).toNat + 40 * t + 8 := by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have hk8 := hk (vecPtr M a + BitVec.ofNat 64 (40 * t) + 8#64) (by
    rcases hb with h0 | ⟨-, h2⟩
    · omega
    · simp only [Layouts.VecUsizeE.byteSize] at h2
      have := Nat.mul_le_mul_left 40 (show t + 1 ≤ cap by omega)
      rw [hT8, hq]; omega)
  obtain ⟨s1, s2⟩ := h.2 t ht
  exact ⟨s1, by rw [hk8]; exact s2⟩

/-- **`self` kept by its heap**: a memory agreeing on its header and on its `FormFoot`, `NEXT` no lower. -/
theorem selfV_congr {lo a : Word} {M M' : MachineState} {acc : List (List Nat × E)} (h : SelfV env lo a M acc)
    (ha : ∀ j, j < 3 → M'.getMem (a + BitVec.ofNat 64 (8 * j)) = M.getMem (a + BitVec.ofNat 64 (8 * j)))
    (hf : ∀ b, FormFoot M a b → M'.getMem b = M.getMem b) (hn : (env.next M).toNat ≤ (env.next M').toNat) :
    SelfV env lo a M' acc := by
  obtain ⟨hlen, hle, hpb, -, -⟩ := selfV_parts h
  obtain ⟨⟨q, cap, hv, hb⟩, hS⟩ := h
  have hq : vecPtr M a = q := hv.ptr_eq
  have hcap := cap_toNat hv
  have hp : vecPtr M' a = vecPtr M a := by have := ha 1 (by omega); simpa [vecPtr] using this
  have hc : vecCap M' a = vecCap M a := by have := ha 0 (by omega); simpa [vecCap] using this
  rw [hq] at hpb
  have hrec : ∀ t, t < acc.length → ∀ o, o < 40 →
      M'.getMem (q + BitVec.ofNat 64 (40 * t) + BitVec.ofNat 64 o) =
        M.getMem (q + BitVec.ofNat 64 (40 * t) + BitVec.ofNat 64 o) := by
    intro t ht o ho
    have := Nat.mul_le_mul_left 40 (show t + 1 ≤ acc.length by omega)
    apply hf; left; unfold InRange
    rw [hq, toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    rw [hcap]; omega
  have hmono : ∀ t (ht : t < acc.length), ∀ k, k < acc[t].1.length →
      M'.getMem (M.getMem (q + BitVec.ofNat 64 (40 * t) + 8#64) + BitVec.ofNat 64 (8 * k)) =
        M.getMem (M.getMem (q + BitVec.ofNat 64 (40 * t) + 8#64) + BitVec.ofNat 64 (8 * k)) := by
    intro t ht k hk
    have hT := hv.elems.2 t ht
    have hm := termIn_mono hT
    obtain ⟨q2, cap2, hv2, -, -⟩ := hT
    have hq2 : M.getMem (q + BitVec.ofNat 64 (40 * t) + 8#64) = q2 := hv2.ptr_eq
    have hc2 := cap_toNat hv2
    have hl2 := hv2.len_le
    rw [hq2] at hm ⊢
    have hm1 : q2.toNat + 8 * acc[t].1.length < 2 ^ 64 := hm.1
    have hl2 : acc[t].1.length ≤ cap2 := by simpa using hl2
    apply hf; right
    refine ⟨t, by omega, ?_⟩
    rw [hq, vecPtr_eq, hq2, hc2]; unfold InRange
    rw [toNat_add_ofNat (by omega)]
    omega
  have hF : FormIn lo (env.next M) M' a ⟨acc⟩ :=
    ⟨q, cap, Layout.FormInKeep.vecAt_move hv ha fun he => ⟨he.1, fun k hk =>
      termIn_copy (he.2 k hk) (fun o ho _ => hrec k hk o ho) (hmono k hk)⟩, hb⟩
  refine ⟨formIn_mono hF hn, fun t ht => ?_⟩
  rw [hp, hc, hq]
  obtain ⟨s1, s2⟩ := hS t ht
  rw [hq] at s2
  have h8 := hrec t ht 8 (by omega)
  exact ⟨s1, by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, h8]; exact s2⟩

/-! ## The forms -/

/-- Form `(o, s)`'s header: slot `s` of the `o`-th `Vec<Form>`'s buffer. -/
abbrev FH (M : MachineState) (P : Word) (o s : Nat) : Word :=
  vecPtr M (P + BitVec.ofNat 64 (24 * o)) + BitVec.ofNat 64 (24 * s)

/-- **A form at `a`, as a Model value**: a `self` value over `[lo, NEXT)`, in `[lo, W)`, at most `B` terms, every
    monomial at most `2` long, reading only the first `w` columns. -/
def FormM (env : Env) (lo W : Word) (M : MachineState) (a : Word) (w B : Nat) : Prop :=
  ∃ f : Form, SelfV env lo a M f.terms ∧ FormIn lo W M a f ∧ f.terms.length ≤ B ∧
    (∀ x ∈ f.terms, x.1.length ≤ 2) ∧ FormIdxOk w f

/-- **The forms at `P`, as Model values**: six `Vec<Form>`s of three forms each, the buffers below `W`, form
    `(o, s)` `FormM` with at most `B o s` terms. -/
def FormsM (env : Env) (lo W : Word) (M : MachineState) (P : Word) (B : Nat → Nat → Nat) : Prop :=
  P.toNat + 144 ≤ W.toNat ∧
    (∀ o, o < 6 → (vecLen M (P + BitVec.ofNat 64 (24 * o))).toNat = 3 ∧
      (vecPtr M (P + BitVec.ofNat 64 (24 * o))).toNat + 72 ≤ W.toNat) ∧
    ∀ o, o < 6 → ∀ s, s < 3 → FormM env lo W M (FH M P o s) (wOf o) (B o s)

theorem formM_mono {lo W a : Word} {M : MachineState} {w B B' : Nat} (h : FormM env lo W M a w B) (hB : B ≤ B') :
    FormM env lo W M a w B' :=
  have ⟨f, h1, h2, h3, h4, h5⟩ := h; ⟨f, h1, h2, by omega, h4, h5⟩

theorem formsM_mono {lo W P : Word} {M : MachineState} {B B' : Nat → Nat → Nat} (h : FormsM env lo W M P B)
    (hB : ∀ o s, B o s ≤ B' o s) : FormsM env lo W M P B' :=
  ⟨h.1, h.2.1, fun o ho s hs => formM_mono (h.2.2 o ho s hs) (hB o s)⟩

/-- `FormM` kept below `W`. -/
theorem formM_keepW {lo W a : Word} {M M' : MachineState} {w B : Nat} (h : FormM env lo W M a w B)
    (hk : ∀ b : Word, b.toNat < W.toNat → M'.getMem b = M.getMem b)
    (ha : ∀ j, j < 3 → M'.getMem (a + BitVec.ofNat 64 (8 * j)) = M.getMem (a + BitVec.ofNat 64 (8 * j)))
    (hn : W.toNat ≤ (env.next M').toNat) : FormM env lo W M' a w B := by
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨s1, s2⟩ := selfV_keepW h1 h2 hk ha hn
  exact ⟨f, s1, s2, h3, h4, h5⟩

theorem fh_toNat {M : MachineState} {P : Word} {o s : Nat}
    (hp : (vecPtr M (P + BitVec.ofNat 64 (24 * o))).toNat + 72 < 2 ^ 64)
    (hs : s < 3) : (FH M P o s).toNat = (vecPtr M (P + BitVec.ofNat 64 (24 * o))).toNat + 24 * s :=
  toNat_add_ofNat (by omega)

theorem p_toNat {P : Word} {o : Nat} (hP : P.toNat + 144 < 2 ^ 64) (ho : o < 6) :
    (P + BitVec.ofNat 64 (24 * o)).toNat = P.toNat + 24 * o := toNat_add_ofNat (by omega)

/-- **The forms kept below `W`**: by a memory agreeing below `W`, with `W` at most its `NEXT`. -/
theorem formsM_keepW {lo W P : Word} {M M' : MachineState} {B : Nat → Nat → Nat} (h : FormsM env lo W M P B)
    (hk : ∀ b : Word, b.toNat < W.toNat → M'.getMem b = M.getMem b) (hn : W.toNat ≤ (env.next M').toNat) :
    FormsM env lo W M' P B := by
  obtain ⟨hP, hL, hF⟩ := h
  have hWl := W.isLt
  have kP : ∀ o, o < 6 → ∀ c, c < 24 →
      M'.getMem (P + BitVec.ofNat 64 (24 * o) + BitVec.ofNat 64 c) =
        M.getMem (P + BitVec.ofNat 64 (24 * o) + BitVec.ofNat 64 c) := fun o ho c hc =>
    hk _ (by rw [toNat_add_ofNat (by rw [p_toNat (by omega) ho]; omega), p_toNat (by omega) ho]; omega)
  have hpe : ∀ o, o < 6 → vecPtr M' (P + BitVec.ofNat 64 (24 * o)) = vecPtr M (P + BitVec.ofNat 64 (24 * o)) :=
    fun o ho => kP o ho 8 (by omega)
  have hle : ∀ o, o < 6 → vecLen M' (P + BitVec.ofNat 64 (24 * o)) = vecLen M (P + BitVec.ofNat 64 (24 * o)) :=
    fun o ho => kP o ho 16 (by omega)
  refine ⟨hP, fun o ho => ?_, fun o ho s hs => ?_⟩
  · rw [hle o ho, hpe o ho]; exact hL o ho
  · have hb := (hL o ho).2
    have e := fh_toNat (M := M) (P := P) (o := o) (by omega) hs
    have hfh : FH M' P o s = FH M P o s := by simp only [FH]; rw [hpe o ho]
    rw [hfh]
    exact formM_keepW (hF o ho s hs) hk (fun j hj => hk _ (by rw [toNat_add_ofNat (by omega), e]; omega)) hn

/-! ## Across `add_scaled` into one of the forms -/

/-- **A vector's buffer**, nonempty: below `NEXT`, its length at most its capacity, of fewer than `2^63` bytes. -/
theorem vecT_buf {M : MachineState} {x : Word} {sz : Nat} (h : VecT env M x sz) (hl : 0 < (vecLen M x).toNat) :
    (vecPtr M x).toNat + (vecCap M x).toNat * sz ≤ (env.next M).toNat ∧
      (vecLen M x).toNat ≤ (vecCap M x).toNat ∧
      (vecCap M x).toNat * sz < 2 ^ 63 := by
  obtain ⟨-, ⟨-, -, hb, hc⟩, hle⟩ := h
  rw [rvCapAt_eq, rvPtrAt_eq, ← vecPtr_eq, ← vecCap_eq] at hb
  rw [rvCapAt_eq, ← vecCap_eq] at hc
  rcases hb with h0 | ⟨-, hlv, -⟩
  · omega
  · unfold Env.Live at hlv; exact ⟨hlv, hle, hc⟩

/-- The six `Vec<Form>`s' buffers, three `Form`s each, below `NEXT`. -/
theorem elems_bd {P : Word} {M : MachineState} (hBF : BusFormsT env M P 6)
    (hL : ∀ o, o < 6 → (vecLen M (P + BitVec.ofNat 64 (24 * o))).toNat = 3) :
    P.toNat + 144 ≤ (env.next M).toNat ∧ ∀ o, o < 6 →
      (vecPtr M (P + BitVec.ofNat 64 (24 * o))).toNat + 72 ≤ (env.next M).toNat ∧
        3 ≤ (vecCap M (P + BitVec.ofNat 64 (24 * o))).toNat ∧
        (vecCap M (P + BitVec.ofNat 64 (24 * o))).toNat < 2 ^ 63 := by
  refine ⟨?_, fun o ho => ?_⟩
  · rcases hBF.1 with h | ⟨-, -, h⟩
    · omega
    · omega
  · have hl := hL o ho
    obtain ⟨h1, h2, h3⟩ := vecT_buf (hBF.2 o ho).1 (by omega)
    exact ⟨by omega, by omega, by omega⟩

/-- **What `add_scaled` into form `(o0, s0)` keeps**: the forms' buffer `P`, and every other form's header and
    heap, from `FSep` and the call keeping every word below `NEXT` but the target's header and terms' buffer. -/
theorem others_kept {W0 P : Word} {M M' : MachineState} {o0 s0 : Nat}
    (hF : FSep env W0 M P 6) (hBF : BusFormsT env M P 6)
    (hL : ∀ o, o < 6 → (vecLen M (P + BitVec.ofNat 64 (24 * o))).toNat = 3) (ho0 : o0 < 6) (hs0 : s0 < 3)
    (hk : ∀ c : Word, c.toNat < (env.next M).toNat → ¬ InRange (FH M P o0 s0) 24 c →
      ¬ InRange (vecPtr M (FH M P o0 s0)) (40 * (vecCap M (FH M P o0 s0)).toNat) c → M'.getMem c = M.getMem c) :
    (∀ c, InRange P 144 c → M'.getMem c = M.getMem c) ∧
      ∀ o s, o < 6 → s < 3 → (o ≠ o0 ∨ s ≠ s0) →
        ∀ c, (InRange (FH M P o s) 24 c ∨ FormFoot M (FH M P o s) c) →
        M'.getMem c = M.getMem c := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := hF
  obtain ⟨hPb, hEb⟩ := elems_bd hBF hL
  have hfh : ∀ o s, o < 6 → s < 3 →
      (FH M P o s).toNat = (vecPtr M (P + BitVec.ofNat 64 (24 * o))).toNat + 24 * s := fun o s ho hs =>
    fh_toNat (by have := (hEb o ho).1; have := (env.next M).isLt; omega) hs
  have hL0 := hL o0 ho0
  have hE0 := hfh o0 s0 ho0 hs0
  -- the target's buffer is a `FormFoot` of the target
  have tb : ∀ c, InRange (vecPtr M (FH M P o0 s0)) (40 * (vecCap M (FH M P o0 s0)).toNat) c →
      FormFoot M (FH M P o0 s0) c := fun c h => .inl h
  refine ⟨fun c hc => ?_, fun o s ho hs hne c hc => ?_⟩
  · have hlt := (f1 c (.inl (show InRange P (24 * 6) c from hc))).2
    refine hk c hlt (fun h => ?_) (fun h => ?_)
    · rcases f2 o0 ho0 with h0 | h0
      · omega
      · unfold InRange at hc h; rw [hE0] at h; rw [hL0] at h0
        rcases h0 with h0 | h0 <;> omega
    · exact (f4 o0 s0 c ho0 (by omega) (tb c h)).1 hc
  · have hLo := hL o ho
    have hE := hfh o s ho hs
    rcases hc with hc | hc
    · have hin : InRange (vecPtr M (P + BitVec.ofNat 64 (24 * o)))
          (24 * (vecLen M (P + BitVec.ofNat 64 (24 * o))).toNat) c := by
        unfold InRange at hc ⊢; rw [hE] at hc; rw [hLo]; omega
      have hlt := (f1 c (.inr (.inl ⟨o, ho, hin⟩))).2
      refine hk c hlt (fun h => ?_) (fun h => ?_)
      · unfold InRange at hc h hin; rw [hE] at hc; rw [hE0] at h
        rcases Nat.lt_trichotomy o o0 with hlt' | heq | hgt
        · rcases f3 o o0 hlt' ho0 with h0 | h0 | h0
          · omega
          · omega
          · rw [hLo, hL0] at h0; rcases h0 with h0 | h0 <;> omega
        · subst heq
          rcases hne with hne | hne
          · exact hne rfl
          · rcases Nat.lt_or_gt_of_ne hne with h1 | h1 <;> omega
        · rcases f3 o0 o hgt ho with h0 | h0 | h0
          · omega
          · omega
          · rw [hLo, hL0] at h0; rcases h0 with h0 | h0 <;> omega
      · exact (f4 o0 s0 c ho0 (by omega) (tb c h)).2 o ho hin
    · have hlt := (f1 c (.inr (.inr ⟨o, s, ho, by omega, hc⟩))).2
      refine hk c hlt (fun h => ?_) (fun h => ?_)
      · have hin : InRange (vecPtr M (P + BitVec.ofNat 64 (24 * o0)))
            (24 * (vecLen M (P + BitVec.ofNat 64 (24 * o0))).toNat) c := by
          unfold InRange at h ⊢; rw [hE0] at h; rw [hL0]; omega
        exact (f4 o s c ho (by omega) hc).2 o0 ho0 hin
      · exact f5 o0 s0 o s c ho0 ho (by omega) (by omega) (hne.imp Ne.symm Ne.symm) (tb c h) hc

/-- **The forms across `add_scaled` into form `(o0, s0)`**: the target the call's value (`hT`), every other form
    the same value, its bound no lower; the forms then below the new `NEXT`. -/
theorem formsM_add {lo W W0 P : Word} {M M' : MachineState} {B B' : Nat → Nat → Nat} {o0 s0 : Nat}
    (h : FormsM env lo W M P B) (hF : FSep env W0 M P 6) (hBF : BusFormsT env M P 6)
    (hWN : W.toNat ≤ (env.next M).toNat)
    (ho0 : o0 < 6) (hs0 : s0 < 3)
    (hk : ∀ c : Word, c.toNat < (env.next M).toNat → ¬ InRange (FH M P o0 s0) 24 c →
      ¬ InRange (vecPtr M (FH M P o0 s0)) (40 * (vecCap M (FH M P o0 s0)).toNat) c → M'.getMem c = M.getMem c)
    (hN : (env.next M).toNat ≤ (env.next M').toNat)
    (hT : FormM env lo (env.next M') M' (FH M P o0 s0) (wOf o0) (B' o0 s0))
    (hB : ∀ o s, (o ≠ o0 ∨ s ≠ s0) → B o s ≤ B' o s) :
    FormsM env lo (env.next M') M' P B' ∧ ∀ o, o < 6 → ∀ s, s < 3 → FH M' P o s = FH M P o s := by
  obtain ⟨hP, hL, hFs⟩ := h
  have hL3 : ∀ o, o < 6 → (vecLen M (P + BitVec.ofNat 64 (24 * o))).toNat = 3 := fun o ho => (hL o ho).1
  obtain ⟨kP, kO⟩ := others_kept hF hBF hL3 ho0 hs0 hk
  have hWl := W.isLt
  have kw : ∀ o, o < 6 → ∀ c, c < 24 →
      M'.getMem (P + BitVec.ofNat 64 (24 * o) + BitVec.ofNat 64 c) =
        M.getMem (P + BitVec.ofNat 64 (24 * o) + BitVec.ofNat 64 c) := fun o ho c hc =>
    kP _ (by unfold InRange; rw [toNat_add_ofNat (by rw [p_toNat (by omega) ho]; omega), p_toNat (by omega) ho]; omega)
  have hpe : ∀ o, o < 6 → vecPtr M' (P + BitVec.ofNat 64 (24 * o)) = vecPtr M (P + BitVec.ofNat 64 (24 * o)) :=
    fun o ho => kw o ho 8 (by omega)
  have hle : ∀ o, o < 6 → vecLen M' (P + BitVec.ofNat 64 (24 * o)) = vecLen M (P + BitVec.ofNat 64 (24 * o)) :=
    fun o ho => kw o ho 16 (by omega)
  have hfh : ∀ o, o < 6 → ∀ s, s < 3 → FH M' P o s = FH M P o s := fun o ho s hs => by
    simp only [FH]; rw [hpe o ho]
  refine ⟨⟨by omega, fun o ho => ?_, fun o ho s hs => ?_⟩, hfh⟩
  · rw [hle o ho, hpe o ho]; have := (hL o ho).2; exact ⟨(hL o ho).1, by omega⟩
  · rw [hfh o ho s hs]
    by_cases e : o = o0 ∧ s = s0
    · obtain ⟨rfl, rfl⟩ := e; exact hT
    · have hne : o ≠ o0 ∨ s ≠ s0 := by omega
      obtain ⟨f, h1, -, h3, h4, h5⟩ := hFs o ho s hs
      have hb := (hL o ho).2
      have e := fh_toNat (M := M) (P := P) (o := o) (by omega) hs
      have hS := selfV_congr h1 (fun j hj => kO o s ho hs hne _ (.inl (by
          have e2 : (FH M P o s + BitVec.ofNat 64 (8 * j)).toNat = (FH M P o s).toNat + 8 * j :=
            toNat_add_ofNat (by omega)
          unfold InRange; rw [e2]; omega)))
        (fun c hc => kO o s ho hs hne c (.inr hc)) hN
      exact ⟨f, hS, hS.1, le_trans h3 (hB o s hne), h4, h5⟩

/-! ## At the loop's head and exit -/

/-- **A `Form` with a lower start.** -/
theorem formIn_lo {lo lo' hi a : Word} {M : MachineState} {f : Form} (h : FormIn lo hi M a f)
    (hl : lo'.toNat ≤ lo.toNat) : FormIn lo' hi M a f := by
  obtain ⟨q, cap, hv, hb⟩ := h
  refine ⟨q, cap, ⟨hv.ptr_eq, hv.cap_eq, hv.len_eq, hv.len_le, hv.cap_lt, hv.elems.1, fun k hk => ?_⟩, ?_⟩
  · obtain ⟨q2, cap2, hv2, hb2, he2⟩ := hv.elems.2 k hk
    refine ⟨q2, cap2, hv2, ?_, he2⟩
    rcases hb2 with h | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr ⟨by omega, h2⟩
  · rcases hb with h | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr ⟨by omega, h2⟩

/-- **The forms at the loop's head**: all empty, each a `self` value with no term, at or above `lo`. -/
theorem formsM_init {W0 lo P : Word} {M : MachineState} (hF : FSep env W0 M P 6) (hBF : BusFormsT env M P 6)
    (hlo : lo.toNat ≤ W0.toNat) (hL : ∀ o, o < 6 → (vecLen M (P + BitVec.ofNat 64 (24 * o))).toNat = 3)
    (h0 : ∀ o, o < 6 → ∀ s, s < 3 → (vecLen M (FH M P o s)).toNat = 0) :
    FormsM env lo (env.next M) M P (fun _ _ => 0) := by
  obtain ⟨hPb, hEb⟩ := elems_bd hBF hL
  refine ⟨hPb, fun o ho => ⟨hL o ho, (hEb o ho).1⟩, fun o ho s hs => ?_⟩
  have hFT : FormT env M (FH M P o s) := (hBF.2 o ho).2 s (by rw [hL o ho]; exact hs)
  obtain ⟨⟨-, ⟨-, -, hb, hc⟩, -⟩, -⟩ := hFT
  rw [rvCapAt_eq, rvPtrAt_eq, ← vecPtr_eq, ← vecCap_eq] at hb
  rw [rvCapAt_eq, ← vecCap_eq] at hc
  have hbuf : BufIn lo (env.next M) (vecPtr M (FH M P o s)) (vecCap M (FH M P o s)).toNat
      Layouts.VecUsizeE.byteSize := by
    rcases hb with hb | ⟨-, hlv, -⟩
    · exact .inl hb
    · rcases Nat.eq_zero_or_pos (vecCap M (FH M P o s)).toNat with hc0 | hc0
      · exact .inl hc0
      · have hp := (hF.1 (vecPtr M (FH M P o s)) (.inr (.inr ⟨o, s, ho, by rw [hL o ho]; exact hs,
          .inl (show InRange (vecPtr M (FH M P o s)) (40 * (vecCap M (FH M P o s)).toNat)
            (vecPtr M (FH M P o s)) by unfold InRange; omega)⟩))).1
        unfold Env.Live at hlv
        exact .inr ⟨by omega, by simp only [Layouts.VecUsizeE.byteSize]; omega⟩
  have hFI : FormIn lo (env.next M) M (FH M P o s) ⟨[]⟩ :=
    ⟨_, _, ⟨rfl, by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by omega)).symm,
      by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact h0 o ho s hs,
      Nat.zero_le _, by omega, ⟨by simp; exact (vecPtr M (FH M P o s)).isLt, fun k hk => absurd hk (by simp)⟩⟩,
      hbuf⟩
  exact ⟨⟨[]⟩, ⟨hFI, fun t ht => absurd ht (by simp)⟩, hFI, Nat.zero_le _, fun x hx => absurd hx (by simp),
    fun t ht => absurd ht (by simp)⟩

/-- **`FormsOut` from the forms as Model values** at the forms' header `hdr`. -/
theorem formsOut_of {lo W hdr : Word} {M : MachineState} {B : Nat → Nat → Nat}
    (hlen : (vecLen M hdr).toNat = 6) (hBF : BusFormsT env M (vecPtr M hdr) 6)
    (h : FormsM env lo W M (vecPtr M hdr) B) : FormsOut env M hdr := by
  refine ⟨hlen, fun o ho => ?_⟩
  have hL3 : ∀ o, o < 6 → (vecLen M (vecPtr M hdr + BitVec.ofNat 64 (24 * o))).toNat = 3 :=
    fun o ho => (h.2.1 o ho).1
  obtain ⟨-, hEb⟩ := elems_bd hBF hL3
  obtain ⟨hb72, hc3, hclt⟩ := hEb o ho
  obtain ⟨f0, a0, -, -, -, i0⟩ := h.2.2 o ho 0 (by omega)
  obtain ⟨f1, a1, -, -, -, i1⟩ := h.2.2 o ho 1 (by omega)
  obtain ⟨f2, a2, -, -, -, i2⟩ := h.2.2 o ho 2 (by omega)
  refine ⟨[f0, f1, f2], ⟨vecPtr M (vecPtr M hdr + BitVec.ofNat 64 (24 * o)),
    (vecCap M (vecPtr M hdr + BitVec.ofNat 64 (24 * o))).toNat, ⟨rfl, ?_, ?_, ?_, ?_, fun k hk => ?_⟩, ?_⟩,
    rfl, ?_⟩
  · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by omega)).symm
  · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact hL3 o ho
  · simp only [List.length_cons, List.length_nil]; omega
  · omega
  · simp only [List.length_cons, List.length_nil] at hk
    unfold Spec.Bus.LiveFormAt
    match k, hk with
    | 0, _ => exact formIn_lo a0.1 (Nat.zero_le _)
    | 1, _ => exact formIn_lo a1.1 (Nat.zero_le _)
    | 2, _ => exact formIn_lo a2.1 (Nat.zero_le _)
  · unfold Env.Live; simp only [List.length_cons, List.length_nil, Layouts.Form.byteSize]; omega
  · intro f hf
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact i0
    · exact i1
    · exact i2

end Rv64mc.Proof.Bus.BusBalB.PC

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.formsM_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.formsM_add

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.formsOut_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.formsOut_of
