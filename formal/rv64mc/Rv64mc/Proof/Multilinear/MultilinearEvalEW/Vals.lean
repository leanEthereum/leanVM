/-
  Rv64mc.Proof.Multilinear.MultilinearEvalEW.Vals

  The memory facts `multilinear_eval::<E>`'s values need: an entry of the table read (`elist_get`) and one stored in
  place (`elist_set2`); the scaler `Scaler::new` left, its tables apart from the table being folded (`SV`), kept by the
  folds' stores and by `Scaler::mul`'s frame (`SV.keep`); `Scaler::new`'s and `Scaler::mul`'s functional total
  contracts with the value named by the registers (`newVal`, `mulVal`), so that the executor discharges their
  preconditions as in the total proof.

  ## Main definitions

  * `SV`, `SAtS`, `MulQ`, `NewQ`

  ## Main results

  * `elist_get`, `elist_set2`, `elist_snoc2`, `elist_step`, `step_pair`, `hk_fresh`, `SV.keep`, `newVal`, `mulVal`
-/

import Rv64mc.Proof.Multilinear.MultilinearEvalEW.Model
import Rv64mc.Proof.Multilinear.ScalerMulSafeT
import Rv64mc.Proof.Whir.RingWeightW.Model
import Rv64mc.Spec.Transcript.Repr

namespace Rv64mc.Proof.Multilinear.MultilinearEvalEW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Multilinear.Scaler
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)

/-- **An entry of a table read**: its limbs at `x` and `y`, `16 i` and `16 i + 8` past the table. -/
theorem elist_get {M : MachineState} {q x y : Word} {L : List E} {i : Nat} (h : EListAt M q (L.map Model.limbs))
    (hi : i < L.length) (hx : x.toNat = q.toNat + 16 * i) (hy : y.toNat = q.toNat + 16 * i + 8) :
    M.getMem x = (Model.limbs (L.getD i 0)).1 ∧ M.getMem y = (Model.limbs (L.getD i 0)).2 := by
  have h1 := h.1
  simp only [List.length_map, Layouts.E.byteSize] at h1
  have he := h.2 i (by simpa using hi)
  simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, List.getElem_map] at he
  have e0 : q + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 0 = x := BitVec.eq_of_toNat_eq (by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega), hx]; omega)
  have e8 : q + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 8 = y := BitVec.eq_of_toNat_eq (by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega), hy])
  rw [e0, e8] at he
  rw [List.getD_eq_getElem _ _ hi]
  exact he

/-- **An entry of a table stored in place**: the limbs `v` at `b - 8` and `b`, `16 j + 8` past the table. -/
theorem elist_set2 {M : MachineState} {q b : Word} {L : List E} {j : Nat} {v : E}
    (h : EListAt M q (L.map Model.limbs)) (hj : j < L.length) (hb : b.toNat = q.toNat + 16 * j + 8) :
    EListAt ((M.setMem (b + 18446744073709551608#64) (Model.limbs v).1).setMem b (Model.limbs v).2) q
      ((L.set j v).map Model.limbs) := by
  have h1 := h.1
  simp only [List.length_map, Layouts.E.byteSize] at h1
  have eb : (b + 18446744073709551608#64).toNat = b.toNat - 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨by simpa [Layouts.E.byteSize] using h1, fun k hk => ?_⟩
  simp only [List.length_map, List.length_set] at hk
  have he := h.2 k (by simpa using hk)
  simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, List.getElem_map] at he ⊢
  have ek : (q + BitVec.ofNat 64 (16 * k)).toNat = q.toNat + 16 * k := toNat_add_ofNat (by omega)
  have e0 : (q + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 0).toNat = q.toNat + 16 * k := by
    rw [toNat_add_ofNat (by omega), ek]; rfl
  have e8 : (q + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8).toNat = q.toNat + 16 * k + 8 := by
    rw [toNat_add_ofNat (by omega), ek]
  rw [List.getElem_set]
  by_cases hkj : j = k
  · subst hkj
    simp only [↓reduceIte]
    have a0 : q + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 0 = b + 18446744073709551608#64 :=
      BitVec.eq_of_toNat_eq (by rw [e0, eb]; omega)
    have a8 : q + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8 = b := BitVec.eq_of_toNat_eq (by rw [e8, hb])
    rw [a0, a8, MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_eq]
    exact ⟨rfl, rfl⟩
  · simp only [hkj, ↓reduceIte]
    have n1 : ∀ x : Word, x.toNat = q.toNat + 16 * k ∨ x.toNat = q.toNat + 16 * k + 8 → x ≠ b := fun x hx =>
      Tactic.ne_of_toNat (by
        have : j < k ∨ k < j := by omega
        rcases this with h' | h' <;> rcases hx with hx | hx <;> omega)
    have n2 : ∀ x : Word, x.toNat = q.toNat + 16 * k ∨ x.toNat = q.toNat + 16 * k + 8 →
        x ≠ b + 18446744073709551608#64 := fun x hx =>
      Tactic.ne_of_toNat (by
        rw [eb]
        have : j < k ∨ k < j := by omega
        rcases this with h' | h' <;> rcases hx with hx | hx <;> omega)
    rw [MachineState.getMem_setMem_ne (n1 _ (.inl e0)), MachineState.getMem_setMem_ne (n2 _ (.inl e0)),
      MachineState.getMem_setMem_ne (n1 _ (.inr e8)), MachineState.getMem_setMem_ne (n2 _ (.inr e8))]
    exact he

/-- **An entry appended to a table**: the limbs `v` at `b - 8` and `b`, just past the table. -/
theorem elist_snoc2 {M : MachineState} {q b : Word} {L : List E} {v : E} (h : EListAt M q (L.map Model.limbs))
    (hb : b.toNat = q.toNat + 16 * L.length + 8) (hlt : q.toNat + 16 * (L.length + 1) < 2 ^ 64) :
    EListAt ((M.setMem (b + 18446744073709551608#64) (Model.limbs v).1).setMem b (Model.limbs v).2) q
      ((L ++ [v]).map Model.limbs) := by
  have eb : (b + 18446744073709551608#64).toNat = b.toNat - 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨by simpa [Layouts.E.byteSize] using hlt, fun k hk => ?_⟩
  simp only [List.length_map, List.length_append, List.length_singleton] at hk
  simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, List.getElem_map]
  have ek : (q + BitVec.ofNat 64 (16 * k)).toNat = q.toNat + 16 * k := toNat_add_ofNat (by omega)
  have e0 : (q + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 0).toNat = q.toNat + 16 * k := by
    rw [toNat_add_ofNat (by omega), ek]; rfl
  have e8 : (q + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8).toNat = q.toNat + 16 * k + 8 := by
    rw [toNat_add_ofNat (by omega), ek]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
  · have he := h.2 k (by simpa using hk)
    simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, List.getElem_map] at he
    rw [List.getElem_append_left hk]
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    exact he
  · subst hk
    rw [List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    have a0 : q + BitVec.ofNat 64 (16 * L.length) + BitVec.ofNat 64 0 = b + 18446744073709551608#64 :=
      BitVec.eq_of_toNat_eq (by rw [e0, eb]; omega)
    have a8 : q + BitVec.ofNat 64 (16 * L.length) + BitVec.ofNat 64 8 = b := BitVec.eq_of_toNat_eq (by rw [e8, hb])
    rw [a0, a8, MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_eq]
    exact ⟨rfl, rfl⟩

/-- **One fold stored in place**, as `Model.mleStep`. -/
theorem elist_step {M : MachineState} {q b : Word} {L : List E} {j : Nat} (s : Model.Scaler)
    (h : EListAt M q (L.map Model.limbs)) (hj : j < L.length) (hb : b.toNat = q.toNat + 16 * j + 8) :
    EListAt ((M.setMem (b + 18446744073709551608#64)
        (Model.limbs (L.getD (2 * j) 0 + s.mul (L.getD (2 * j) 0 + L.getD (2 * j + 1) 0))).1).setMem b
        (Model.limbs (L.getD (2 * j) 0 + s.mul (L.getD (2 * j) 0 + L.getD (2 * j + 1) 0))).2) q
      ((Model.mleStep s L j).map Model.limbs) :=
  elist_set2 h hj hb

/-- **One fold's value** from the words the loop reads and `Scaler::mul`'s result: the stored pair is the limbs of
    `a + s.mul(a + z)`. -/
theorem step_pair {s : Model.Scaler} {a z : E} {w0 w1 w2 w3 r0 r1 : Word}
    (h0 : w0 = (Model.limbs a).1) (h1 : w1 = (Model.limbs a).2) (h2 : w2 = (Model.limbs z).1)
    (h3 : w3 = (Model.limbs z).2) (hr0 : r0 = (Model.limbs (s.mul (Model.ofLimbsW (w2 ^^^ w0, w3 ^^^ w1)))).1)
    (hr1 : r1 = (Model.limbs (s.mul (Model.ofLimbsW (w2 ^^^ w0, w3 ^^^ w1)))).2) :
    r0 ^^^ w0 = (Model.limbs (a + s.mul (a + z))).1 ∧ r1 ^^^ w1 = (Model.limbs (a + s.mul (a + z))).2 := by
  have hv : Model.ofLimbsW (w2 ^^^ w0, w3 ^^^ w1) = a + z := by
    rw [h0, h1, h2, h3, ← Whir.RingWeightW.limbs_add, Model.ofLimbsW_limbs]
  rw [Whir.RingWeightW.limbs_add, hr0, hr1, hv, h0, h1]
  exact ⟨rfl, rfl⟩

/-- A store into the heap allocated since `m` keeps `m`'s heap. -/
theorem hk_fresh {env : Env} {m M : MachineState} {b v : Word} (h : Rv64mc.Spec.Transcript.HeapKept env m M)
    (hb : (env.next m).toNat ≤ b.toNat) (hn : b.toNat < env.heapEnd.toNat) :
    Rv64mc.Spec.Transcript.HeapKept env m (M.setMem b v) := by
  have hlay := env.layout
  have hne : b ≠ env.nextAddr := Tactic.ne_of_toNat (by omega)
  refine ⟨by rw [Tactic.next_setMem hne]; exact h.1, fun c hc => ?_⟩
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]; exact h.2 c hc

/-- **The scaler at `a` is `s`**, its tables (if any) at or above `lo`. -/
def SV (env : Env) (M : MachineState) (a : Word) (s : Model.Scaler) (lo : Nat) : Prop :=
  ScalerAt env M a s ∧ ∀ tabs, s = .table tabs → lo ≤ (M.getMem (a + 8#64)).toNat

/-- **The scaler is kept** by a memory agreeing on its 24 bytes and on `[lo, NEXT)`, `NEXT` no lower. -/
theorem SV.keep {env : Env} {M M' : MachineState} {a : Word} {s : Model.Scaler} {lo : Nat} (h : SV env M a s lo)
    (ha : a.toNat + 24 < 2 ^ 64) (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hk : ∀ b : Word, (a.toNat ≤ b.toNat ∧ b.toNat < a.toNat + 24) ∨ (lo ≤ b.toNat ∧ b.toNat < (env.next M).toNat) →
      M'.getMem b = M.getMem b) : SV env M' a s lo := by
  have e8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
  have k8 : M'.getMem (a + 8#64) = M.getMem (a + 8#64) := hk _ (.inl ⟨by omega, by omega⟩)
  obtain ⟨hs, hlo⟩ := h
  refine ⟨?_, fun tabs ht => by rw [k8]; exact hlo tabs ht⟩
  cases s with
  | plain r =>
    obtain ⟨h0, h8, h16⟩ := hs
    exact ⟨by rw [hk a (.inl ⟨le_rfl, by omega⟩), h0], by rw [k8, h8], by
      rw [hk _ (.inl ⟨by omega, by omega⟩), h16]⟩
  | table tabs =>
    obtain ⟨ptr, cap, hv, hl⟩ := hs
    have hlo' := hlo tabs rfl
    have hp : M.getMem (a + 8#64) = ptr := by rw [← hv.ptr_eq, vecPtr_eq]
    rw [hp] at hlo'
    refine ⟨ptr, cap, hv.keep (by simp only [Layouts.Vec.byteSize]; omega) (fun b hb => ?_) (fun he => ?_), ?_⟩
    · unfold InRange at hb; simp only [Layouts.Vec.byteSize] at hb
      exact hk b (.inl ⟨by omega, by omega⟩)
    · refine he.keep fun b hb => ?_
      unfold InRange at hb; unfold Env.Live at hl
      exact hk b (.inr ⟨by omega, by omega⟩)
    · unfold Env.Live at hl ⊢; omega

/-- `ScalerAt`, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def SAtS (env : Env) (s : Model.Scaler) (regs : Reg → Word) (m : MachineState) : Prop :=
  ScalerAt env m (regs .x10) s

theorem sAtS {env : Env} {s : Model.Scaler} {regs : Reg → Word} {m : MachineState} :
    SAtS env s regs m ↔ ScalerAt env m (regs .x10) s := by
  unfold SAtS; rfl

/-- `Scaler::mul`'s result: the product of the value the registers name. -/
def MulQ (s : Model.Scaler) (regs r' : Reg → Word) : Prop :=
  r' .x10 = (Model.limbs (s.mul (Model.ofLimbsW (regs .x11, regs .x12)))).1 ∧
    r' .x11 = (Model.limbs (s.mul (Model.ofLimbsW (regs .x11, regs .x12)))).2

/-- A table scaler's entries in a window, from `Scaler::new`'s safety post. -/
theorem tabWin_of {env : Env} {m : MachineState} {a : Word} {s : Model.Scaler}
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hok : ScalerMulSafeT.ScalerOk env m a) (hs : ScalerAt env m a s) :
    ScalerMulT.TabWin env m a s := by
  cases s with
  | plain r => trivial
  | table tabs =>
    obtain ⟨ptr, cap, hv, -⟩ := hs
    have hc := hv.cap_eq
    have hcl := hv.cap_lt
    have hll := hv.len_le
    rcases hok with h0 | ⟨hvec, -⟩
    · rw [vecCap, show a + BitVec.ofNat 64 Layouts.Vec.cap = a from BitVec.add_zero a, h0] at hc
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp at this; omega
    · obtain ⟨hbuf, -, -⟩ := Layout.FormReprT.vecT_buf hvec
      have hl := hv.len_eq
      rw [hl, hv.ptr_eq] at hbuf
      have hp : m.getMem (a + 8#64) = ptr := by rw [← vecPtr_eq]; exact hv.ptr_eq
      show tabs.length = 0 ∨ (InWin env (m.getMem (a + 8#64)) (16 * tabs.length) ∧ (m.getMem (a + 8#64)).toNat % 8 = 0)
      rw [hp]
      unfold Runtime.VecReprT.BufT at hbuf
      simp only [BitVec.toNat_ofNat] at hbuf
      rw [Nat.mod_eq_of_lt (by omega)] at hbuf
      rcases hbuf with h0 | ⟨hge, hlive, hal⟩
      · exact .inl h0
      · unfold Env.Live at hlive
        exact .inr ⟨.inl ⟨hge, by omega⟩, hal⟩

/-- **`Scaler::mul`'s functional total contract** from its safety precondition and the scaler's value, at the value
    the registers name. -/
theorem mulVal {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : ScalerMulT.mulSpecT env p i need)
    (s : Model.Scaler) :
    HoldsT env p i need (fun regs m => ScalerMulSafeT.SafePre env regs m ∧ SAtS env s regs m)
      (fun regs _ r' _ => MulQ s regs r') (Stop := AbortStop) := by
  intro Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨he, hs, hst, hn, ⟨⟨hw, hal, hok⟩, hsat⟩, ha⟩, hW⟩ := hpre
  have hsat' := sAtS.mp hsat
  have hmp : ScalerMulT.MulPreT env s (Model.ofLimbsW (regs .x11, regs .x12)) regs m :=
    ⟨⟨hsat', (congrArg Prod.fst (Model.limbs_ofLimbsW (regs .x11, regs .x12))).symm,
      (congrArg Prod.snd (Model.limbs_ofLimbsW (regs .x11, regs .x12))).symm⟩, hw, hal, tabWin_of hn hok hsat'⟩
  exact h s _ Q ret top rest regs m ⟨⟨he, hs, hst, hn, hmp, ha⟩, hW⟩ hstop
    fun r' m' ⟨⟨h1, h2, h3, h4⟩, h5⟩ => hk r' m' ⟨⟨h1, h2, h3, h4⟩, h5⟩

/-- `Scaler::new`'s value: the scaler of the coordinate the registers name. -/
def NewQ (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  ScalerNewT.PostS env regs m r' m' ∧ NewPost env (Model.ofLimbsW (regs .x11, regs .x12)) regs m r' m'

/-- **`Scaler::new`'s functional total contract** from its safety precondition, at the coordinate the registers
    name. -/
theorem newVal {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : ScalerNewT.specT env p i need) :
    HoldsT env p i need (ScalerNewT.PreS env) (NewQ env) NewOut (Stop := AbortStop) := by
  intro Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨he, hs, hst, hn, ⟨hw, hal, ho⟩, ha⟩, hW⟩ := hpre
  have hnp : ScalerNewT.NewPreT env (Model.ofLimbsW (regs .x11, regs .x12)) regs m :=
    ⟨⟨ho, (congrArg Prod.fst (Model.limbs_ofLimbsW (regs .x11, regs .x12))).symm,
      (congrArg Prod.snd (Model.limbs_ofLimbsW (regs .x11, regs .x12))).symm⟩, hw, hal⟩
  exact h _ Q ret top rest regs m ⟨⟨he, hs, hst, hn, hnp, ha⟩, hW⟩ hstop
    fun r' m' ⟨⟨h1, h2, h3, h4⟩, h5⟩ => hk r' m' ⟨⟨h1, h2, h3, h4⟩, h5⟩

end Rv64mc.Proof.Multilinear.MultilinearEvalEW
