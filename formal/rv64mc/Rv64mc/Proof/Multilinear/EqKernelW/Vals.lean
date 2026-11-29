/-
  Rv64mc.Proof.Multilinear.EqKernelW.Vals

  The values of `eq_kernel`'s functional proof (`Proof/Multilinear/EqKernelW`): the buffer after the first `k` passes
  (`outAt`) and after `j` steps of a pass (`passAt`), as `Model.eqKernelRust` folds them; a list of `E`s at `q`
  read (`elist_get`) and written one element at a time (`elist_set`); one step of the inner loop's memory
  (`elist_step`); the scaler `Scaler::new` left at the stack pointer (`ScV`), kept by memories that agree on its
  header and its tables (`ScV.keep`), and the window of its tables `Scaler::mul`'s total contract asks (`ScV.tabWin`).

  ## Main definitions

  * `init`, `outAt`, `passAt`, `ScV`

  ## Main results

  * `outAt_zero`, `outAt_succ`, `outAt_length`, `passAt_succ`, `length_outAt`, `length_passAt`
  * `elist_get`, `elist_set`, `elist_step`, `ScV.keep`, `ScV.tabWin`
-/

import Rv64mc.Proof.Multilinear.ScalerMulT
import Rv64mc.Proof.Multilinear.ScalerMulSafeT
import Rv64mc.Proof.Layout.FormReprT

namespace Rv64mc.Proof.Multilinear.EqKernelW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Multilinear.Scaler
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Multilinear.ScalerMulSafeT (ScalerOk)

/-! ## The model's buffer -/

/-- `vec![ZERO; 1 << len]` with `out[0] = ONE`. -/
def init (pt : List E) : List E := (List.replicate (2 ^ (pt.length % 64)) 0).set 0 1

/-- The buffer after the passes of the first `k` coordinates. -/
def outAt (pt : List E) (k : Nat) : List E :=
  (pt.take k).zipIdx.foldl (fun out rk ↦ Model.eqKernelPass rk.1 rk.2 out) (init pt)

/-- The buffer after `j` steps of the pass of coordinate `k`, value `r`. -/
def passAt (r : E) (k j : Nat) (out : List E) : List E :=
  (List.range j).foldl (Model.eqKernelStep (Model.Scaler.new r (2 ^ k)) (2 ^ k)) out

theorem outAt_zero (pt : List E) : outAt pt 0 = init pt := by simp [outAt]

theorem outAt_succ (pt : List E) {k : Nat} (hk : k < pt.length) :
    outAt pt (k + 1) = passAt pt[k] k (2 ^ k) (outAt pt k) := by
  rw [outAt, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.zipIdx_append,
    List.foldl_append, List.length_take, Nat.min_eq_left hk.le]
  simp [outAt, passAt, Model.eqKernelPass]

theorem outAt_length (pt : List E) : outAt pt pt.length = Model.eqKernelRust pt := by
  simp [outAt, init, Model.eqKernelRust]

theorem passAt_succ (r : E) (k j : Nat) (out : List E) :
    passAt r k (j + 1) out = Model.eqKernelStep (Model.Scaler.new r (2 ^ k)) (2 ^ k) (passAt r k j out) j := by
  simp [passAt, List.range_succ, List.foldl_append]

theorem length_step (s : Model.Scaler) (h : Nat) (out : List E) (j : Nat) :
    (Model.eqKernelStep s h out j).length = out.length := by
  simp [Model.eqKernelStep]

theorem length_passAt (r : E) (k j : Nat) (out : List E) : (passAt r k j out).length = out.length := by
  induction j with
  | zero => rfl
  | succ j ih => rw [passAt_succ, length_step, ih]

theorem length_outAt (pt : List E) (k : Nat) : (outAt pt k).length = 2 ^ (pt.length % 64) := by
  rw [outAt]
  generalize (pt.take k).zipIdx = l
  suffices ∀ out : List E, (l.foldl (fun out rk ↦ Model.eqKernelPass rk.1 rk.2 out) out).length = out.length by
    rw [this]; simp [init]
  induction l with
  | nil => intro out; rfl
  | cons a l ih => intro out; rw [List.foldl_cons, ih]; exact length_passAt _ _ _ _

/-! ## Lists of `E`s in memory -/

variable {m : MachineState}

/-- **Element `t` of a list of `E`s**, its two words at `a` and `a + 8`. -/
theorem elist_get {q a : Word} {es : List (Word × Word)} {t : Nat} (h : EListAt m q es) (ht : t < es.length)
    (ha : a.toNat = q.toNat + 16 * t) : m.getMem a = es[t].1 ∧ m.getMem (a + 8#64) = es[t].2 := by
  obtain ⟨e0, e1⟩ := h.2 t ht
  have hq : q + BitVec.ofNat 64 (Layouts.E.byteSize * t) = a := BitVec.eq_of_toNat_eq (by
    have := h.1; simp only [Layouts.E.byteSize] at this ⊢; rw [toNat_add_ofNat (by omega)]; omega)
  simp only [Layouts.E.c0, Layouts.E.c1, hq, BitVec.add_zero] at e0 e1
  exact ⟨e0, e1⟩

/-- **Element `t` written**: its two words stored at `a` and `a'`, `a + 8`. -/
theorem elist_set {q a a' : Word} {es : List (Word × Word)} {t : Nat} (h : EListAt m q es) (ht : t < es.length)
    (ha : a.toNat = q.toNat + 16 * t) (ha' : a'.toNat = a.toNat + 8) (x y : Word) :
    EListAt ((m.setMem a x).setMem a' y) q (es.set t (x, y)) := by
  have h1 := h.1
  simp only [Layouts.E.byteSize] at h1
  refine ⟨by simp only [List.length_set, Layouts.E.byteSize]; omega, fun k hk => ?_⟩
  rw [List.length_set] at hk
  have e0 : (q + BitVec.ofNat 64 (Layouts.E.byteSize * k) + BitVec.ofNat 64 Layouts.E.c0).toNat =
      q.toNat + 16 * k := by
    simp only [Layouts.E.byteSize, Layouts.E.c0]; rw [toNat_add_ofNat (by simp; omega)]
    rw [toNat_add_ofNat (by omega)]; rfl
  have e1 : (q + BitVec.ofNat 64 (Layouts.E.byteSize * k) + BitVec.ofNat 64 Layouts.E.c1).toNat =
      q.toNat + 16 * k + 8 := by
    simp only [Layouts.E.byteSize, Layouts.E.c1]; rw [toNat_add_ofNat (by simp; omega)]
    rw [toNat_add_ofNat (by omega)]
  by_cases hkt : k = t
  · subst hkt
    simp only [List.getElem_set_self]
    have A0 : q + BitVec.ofNat 64 (Layouts.E.byteSize * k) + BitVec.ofNat 64 Layouts.E.c0 = a :=
      BitVec.eq_of_toNat_eq (by omega)
    have A1 : q + BitVec.ofNat 64 (Layouts.E.byteSize * k) + BitVec.ofNat 64 Layouts.E.c1 = a' :=
      BitVec.eq_of_toNat_eq (by omega)
    unfold EAt
    rw [A0, A1]
    exact ⟨by rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq],
      MachineState.getMem_setMem_eq⟩
  · rw [List.getElem_set_ne (Ne.symm hkt)]
    obtain ⟨g0, g1⟩ := h.2 k hk
    unfold EAt
    have hd : 16 * k + 16 ≤ 16 * t ∨ 16 * t + 16 ≤ 16 * k := by omega
    refine ⟨?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]; exact g0
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]; exact g1

/-- **One step of the inner loop's memory**: the scaled low element `h` (`r10`, `r11`, `Scaler::mul`'s result, the
    buffer kept across it) stored at the high element `t + half` (`x26 - 8`, `x26`), then the low element `t`
    (`x18 - 8`, `x18`) replaced by its sum with `h`; `t = half - j`. -/
theorem elist_step {M m1 : MachineState} {q x18 x26 r10 r11 : Word} {out : List E} {s : Model.Scaler} {h j : Nat}
    (hB : EListAt M q (out.map Model.limbs))
    (hk : ∀ b : Word, q.toNat ≤ b.toNat → b.toNat < q.toNat + 16 * out.length → m1.getMem b = M.getMem b)
    (h18 : x18.toNat + 16 * j = q.toNat + 8 + 16 * h) (h26 : x26.toNat + 16 * j = q.toNat + 8 + 32 * h)
    (hj1 : 1 ≤ j) (hjh : j ≤ h) (h2h : 2 * h ≤ out.length)
    (hr : (r10, r11) = Model.limbs (s.mul (out.getD (h - j) 0))) :
    EListAt ((((m1.setMem (x26 + 18446744073709551608#64) r10).setMem x26 r11).setMem
      (x18 + 18446744073709551608#64) (M.getMem (x18 + 18446744073709551608#64) ^^^ r10)).setMem x18
      (M.getMem x18 ^^^ r11)) q ((Model.eqKernelStep s h out (h - j)).map Model.limbs) := by
  have hb := hB.1
  simp only [List.length_map, Layouts.E.byteSize] at hb
  have hlm : (out.map Model.limbs).length = out.length := List.length_map _
  have h1 : EListAt m1 q (out.map Model.limbs) :=
    hB.keep fun b hb' => hk b hb'.1 (by have := hb'.2; simp only [hlm, Layouts.E.byteSize] at this; omega)
  have e26 : (x26 + 18446744073709551608#64).toNat = x26.toNat - 8 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have e18 : (x18 + 18446744073709551608#64).toNat = x18.toNat - 8 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hm : x18 = x18 + 18446744073709551608#64 + 8#64 := by
    rw [BitVec.add_assoc]; exact (BitVec.add_zero _).symm
  have ht : h - j < out.length := by omega
  obtain ⟨g0, g1⟩ := elist_get hB (by rw [hlm]; exact ht) (a := x18 + 18446744073709551608#64) (by rw [e18]; omega)
  rw [← hm] at g1
  have h2 := elist_set h1 (t := h - j + h) (by rw [hlm]; omega) (a := x26 + 18446744073709551608#64)
    (a' := x26) (by rw [e26]; omega) (by rw [e26]; omega) r10 r11
  have h3 := elist_set h2 (t := h - j) (by rw [List.length_set, hlm]; exact ht)
    (a := x18 + 18446744073709551608#64) (a' := x18) (by rw [e18]; omega) (by rw [e18]; omega)
    (M.getMem (x18 + 18446744073709551608#64) ^^^ r10) (M.getMem x18 ^^^ r11)
  convert h3 using 1
  have hg : out.getD (h - j) 0 = out[h - j] := by simp [ht]
  rw [hg] at hr
  simp only [Model.eqKernelStep, List.map_set, hg]
  rw [← Model.eAdd_eq, ← hr, g0, g1, List.getElem_map]
  rfl

/-! ## The scaler -/

/-- **The scaler at `a` is `Scaler::new(r, h)`**, its tables (for `256 ≤ h`) from `lo` on. -/
def ScV (env : Env) (M : MachineState) (a : Word) (r : E) (h lo : Nat) : Prop :=
  ScalerAt env M a (Model.Scaler.new r h) ∧ (256 ≤ h → lo ≤ (vecPtr M a).toNat)

/-- **`ScV` is kept** by a memory agreeing on the scaler's 24 bytes and on `[lo, NEXT)`, `NEXT` no lower. -/
theorem ScV.keep {env : Env} {M M' : MachineState} {a : Word} {r : E} {h lo : Nat} (hS : ScV env M a r h lo)
    (ha : a.toNat + 24 < 2 ^ 64) (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hk : ∀ b : Word, (a.toNat ≤ b.toNat ∧ b.toNat < a.toNat + 24) ∨
      (lo ≤ b.toNat ∧ b.toNat < (env.next M).toNat) → M'.getMem b = M.getMem b) :
    ScV env M' a r h lo := by
  obtain ⟨hA, hF⟩ := hS
  have hhd : Keeps M M' a Layouts.Vec.byteSize := fun b hb => hk b (.inl hb)
  have e8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
  have hp : vecPtr M' a = vecPtr M a := by
    rw [vecPtr_eq, vecPtr_eq]; exact hk _ (.inl ⟨by omega, by omega⟩)
  refine ⟨?_, fun h2 => hp ▸ hF h2⟩
  unfold Model.Scaler.new at hA ⊢
  split
  · next h256 =>
    simp only [h256, ↓reduceIte] at hA
    obtain ⟨ptr, cap, hv, hl⟩ := hA
    have hpt : vecPtr M a = ptr := hv.ptr_eq
    have hlo := hF h256
    rw [hpt] at hlo
    unfold Env.Live at hl
    refine ⟨ptr, cap, hv.keep (by simp only [Layouts.Vec.byteSize]; omega) hhd fun he => he.keep fun b hb =>
      hk b (.inr ⟨by have := hb.1; omega, by have := hb.2; simp only [Layouts.E.byteSize] at this hl; omega⟩),
      by unfold Env.Live; omega⟩
  · next h256 =>
    simp only [h256, ↓reduceIte] at hA
    obtain ⟨h0, h1, h2⟩ := hA
    have e16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
    exact ⟨by rw [hk a (.inl ⟨le_rfl, by omega⟩), h0], by rw [hk _ (.inl ⟨by omega, by omega⟩), h1],
      by rw [hk _ (.inl ⟨by omega, by omega⟩), h2]⟩

/-- **The scaler's tables in a window**, as `Scaler::mul`'s total contract asks: from `lo`, at least `0x10000000`,
    below `NEXT`; 8-byte aligned by `ScalerOk`. -/
theorem ScV.tabWin {env : Env} {M : MachineState} {a : Word} {r : E} {h lo : Nat} (hS : ScV env M a r h lo)
    (hok : ScalerOk env M a) (hlo : 0x10000000 ≤ lo) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    ScalerMulT.TabWin env M a (Model.Scaler.new r h) := by
  obtain ⟨hA, hF⟩ := hS
  unfold Model.Scaler.new at hA ⊢
  split
  · next h256 =>
    simp only [h256, ↓reduceIte] at hA
    obtain ⟨ptr, cap, hv, hl⟩ := hA
    have hpt : vecPtr M a = ptr := hv.ptr_eq
    have hf := hF h256
    unfold Env.Live at hl
    simp only [ScalerMulT.TabWin]
    simp only [Layouts.E.byteSize] at hl
    refine .inr ⟨.inl ⟨by rw [← vecPtr_eq]; omega, by rw [← vecPtr_eq, hpt]; omega⟩, ?_⟩
    rcases hok with h0 | ⟨hvt, hlen⟩
    · have hc := hv.cap_eq
      rw [vecCap_eq, h0] at hc
      have := hv.cap_lt
      have := congrArg BitVec.toNat hc
      simp at this; omega
    · obtain ⟨hb, -, -⟩ := Layout.FormReprT.vecT_buf hvt
      rcases hb with hb | ⟨-, -, h8⟩
      · omega
      · rw [← vecPtr_eq]; exact h8
  · exact True.intro

end Rv64mc.Proof.Multilinear.EqKernelW
