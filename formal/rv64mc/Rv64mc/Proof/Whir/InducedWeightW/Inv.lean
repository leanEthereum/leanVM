/-
  Rv64mc.Proof.Whir.InducedWeightW.Inv

  `InducedWeightT`'s invariants with values: the three slices' contents (`Ins`) and the subspace at `top - 176`
  (`Vals`), kept by every callee's frame and by the stack stores (`Ins.keep`, `Vals.keep`, `vals_call`); at the
  outer loop's head the total over the queries done (`OInvW`); at the inner loop's head also `what`'s words, the
  pairs' count and the product over the pairs done (`IInvW`); halfway through a pass the factor's two `base_mul`s
  (`MInvW`); at the exit the total over every query (`FinInvW`).

  ## Main definitions

  * `Ins`, `Vals`, `whatAt`, `TotR`, `OInvW`, `IInvW`, `MInvW`, `FinInvW`

  ## Main results

  * `Ins.keep`, `sub_keep`, `Vals.keep`, `vals_call`, `heapKept_stores`, `what_load`, `point_load`, `elist_load`
-/

import Rv64mc.Proof.Whir.InducedWeightT
import Rv64mc.Proof.Whir.InducedWeightW.Model

namespace Rv64mc.Proof.Whir.InducedWeightW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Spec.Transcript (HeapKept keepWords keepEList)
open Rv64mc.Proof.Whir.InducedWeightT (Mem Frm IInv OInv FinInv)

/-- **The three slices' contents**: `queries` at `a2`, `query_weights` at `a4`, `point` at `a6`, each live. -/
def Ins (env : Env) (regs : Reg → Word) (qs : List Word) (qw point : List E) (M : MachineState) : Prop :=
  WordsAt M (regs .x12) qs ∧ env.Live M (regs .x12) (8 * qs.length) ∧
    EListAt M (regs .x14) (qw.map Model.limbs) ∧ env.Live M (regs .x14) (Layouts.E.byteSize * qw.length) ∧
    EListAt M (regs .x16) (point.map Model.limbs) ∧ env.Live M (regs .x16) (Layouts.E.byteSize * point.length)

theorem Ins.keep {env : Env} {regs : Reg → Word} {qs : List Word} {qw point : List E} {M X : MachineState}
    (h : Ins env regs qs qw point M) (hk : HeapKept env M X) : Ins env regs qs qw point X := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨keepWords hk h1 h2, hk.live h2, keepEList hk h3 (by rwa [List.length_map]), hk.live h4,
    keepEList hk h5 (by rwa [List.length_map]), hk.live h6⟩

/-- **The inputs and the subspace `s`**, whose header is at `top - 176`. -/
def Vals (env : Env) (top : Word) (regs : Reg → Word) (qs : List Word) (qw point : List E) (s : Model.SubspaceRust)
    (M : MachineState) : Prop :=
  Ins env regs qs qw point M ∧ Subspace.SubspaceAt env M (top + 18446744073709551440#64) s

/-- **A subspace kept** by a memory agreeing on its header's `48` bytes and keeping the heap below `NEXT`. -/
theorem sub_keep {env : Env} {a : Word} {s : Model.SubspaceRust} {M X : MachineState}
    (hv : Subspace.SubspaceAt env M a s) (hk : HeapKept env M X) (ha : a.toNat + 48 < 2 ^ 64)
    (hs : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 48 → X.getMem b = M.getMem b) :
    Subspace.SubspaceAt env X a s := by
  have e0 : (a + BitVec.ofNat 64 Layouts.Subspace.roots).toNat = a.toNat :=
    toNat_add_ofNat (by simp only [Layouts.Subspace.roots]; omega)
  have e24 : (a + BitVec.ofNat 64 Layouts.Subspace.inverses).toNat = a.toNat + 24 :=
    toNat_add_ofNat (by simp only [Layouts.Subspace.inverses]; omega)
  refine ⟨Spec.Transcript.LiveVecAt.keep' hk hv.1 (by rw [e0]; simp only [Layouts.Vec.byteSize]; omega)
    (fun b hb => ?_) fun _ hl hw => keepWords hk hw hl,
    Spec.Transcript.LiveVecAt.keep' hk hv.2 (by rw [e24]; simp only [Layouts.Vec.byteSize]; omega)
    (fun b hb => ?_) fun _ hl hw => keepWords hk hw hl⟩
  · unfold InRange at hb; rw [e0] at hb; simp only [Layouts.Vec.byteSize] at hb; exact hs b (by omega) (by omega)
  · unfold InRange at hb; rw [e24] at hb; simp only [Layouts.Vec.byteSize] at hb; exact hs b (by omega) (by omega)

theorem Vals.keep {env : Env} {top : Word} {regs : Reg → Word} {qs : List Word} {qw point : List E}
    {s : Model.SubspaceRust} {M X : MachineState} (h : Vals env top regs qs qw point s M) (hk : HeapKept env M X)
    (hlim : env.stackLimit.toNat + 224 ≤ top.toNat)
    (hs : ∀ a : Word, top.toNat - 176 ≤ a.toNat → a.toNat < top.toNat - 128 → X.getMem a = M.getMem a) :
    Vals env top regs qs qw point s X := by
  have e : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact ⟨h.1.keep hk, sub_keep h.2 hk (by rw [e]; omega) fun b h1 h2 => hs b (by omega) (by omega)⟩

/-- **`Vals` across a call** from `sp` (`top - 224`) writing at most stack words from `top - 128` up, which keeps
    every other word from its stack pointer up. -/
theorem vals_call {env : Env} {top : Word} {regs : Reg → Word} {qs : List Word} {qw point : List E}
    {s : Model.SubspaceRust} {M X : MachineState} {out : Word → Prop} (h : Vals env top regs qs qw point s M)
    (hlim : env.stackLimit.toNat + 224 ≤ top.toNat) (hf : env.Frame (top + 18446744073709551392#64) out M X)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hout : ∀ a, out a → top.toNat - 128 ≤ a.toNat)
    (rd : ∀ a : Word, top.toNat - 224 ≤ a.toNat → ¬ out a → X.getMem a = M.getMem a) :
    Vals env top regs qs qw point s X := by
  have hlay := env.layout
  refine h.keep (Spec.Transcript.HeapKept.of_frame hf hnx fun b hb => by have := hout b hb; omega) hlim
    fun a h1 h2 => rd a (by omega) fun ho => by have := hout a ho; omega

/-- A store into the stack keeps the heap below `NEXT`. -/
theorem heapKept_stores {env : Env} {m M : MachineState} {b v : Word} (h : HeapKept env m M)
    (hb : env.stackLimit.toNat ≤ b.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) :
    HeapKept env m (M.setMem b v) :=
  Proof.Transcript.heapKept_store h (Nat.le_refl _) hb hnx

/-- `what` for query `k`: the subspace at the query's word. -/
def whatAt (s : Model.SubspaceRust) (qs : List Word) (k : Nat) : List K := s.at (BF64.ofBitVec (qs.getD k 0))

/-- The total's limbs in `s11`, `s10`. -/
def TotR (R : Reg → Word) (v : E) : Prop := R .x27 = (Model.limbs v).1 ∧ R .x26 = (Model.limbs v).2

/-- The outer loop's head with values: `OInv`, `Vals`, the total over the `c - d` queries done. -/
def OInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (qs : List Word) (qw point : List E)
    (s : Model.SubspaceRust) (c d : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  OInv env ret top regs m c d R M ∧ Vals env top regs qs qw point s M ∧ TotR R (tot s point qw qs (c - d))

/-- The inner loop's head with values, `e` of the `n` pairs left: `IInv`, `Vals`, the total over the queries
    done, `n` the pairs' count, `what`'s first `n` words at `W` live, the product over the `n - e` pairs done in
    `s5`, `s6`. -/
def IInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (qs : List Word) (qw point : List E)
    (s : Model.SubspaceRust) (c d n : Nat) (W : Word) (e : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  IInv env ret top regs m c d n W e R M ∧ Vals env top regs qs qw point s M ∧ TotR R (tot s point qw qs (c - d)) ∧
    n = min point.length (whatAt s qs (c - d)).length ∧ WordsAt M W (kWords ((whatAt s qs (c - d)).take n)) ∧
    env.Live M W (8 * n) ∧
    R .x21 = (Model.limbs (prod point (whatAt s qs (c - d)) (qw.getD (c - d) 0) (n - e))).1 ∧
    R .x22 = (Model.limbs (prod point (whatAt s qs (c - d)) (qw.getD (c - d) 0) (n - e))).2

/-- Halfway through a pass (instruction 154): `IInvW`, the pair's two `base_mul`s in `s9` and `a0`. -/
def MInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (qs : List Word) (qw point : List E)
    (s : Model.SubspaceRust) (c d n : Nat) (W : Word) (e : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  IInvW env ret top regs m qs qw point s c d n W e R M ∧
    R .x25 = Model.baseMul (Model.limbs (point.getD (n - e) 0)).1
      (((whatAt s qs (c - d)).getD (n - e) 0).toBitVec ^^^ 1#64) ∧
    R .x10 = Model.baseMul (Model.limbs (point.getD (n - e) 0)).2
      (((whatAt s qs (c - d)).getD (n - e) 0).toBitVec ^^^ 1#64)

/-- The exit with values: the total over every query. -/
def FinInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (qs : List Word) (qw point : List E)
    (s : Model.SubspaceRust) (R : Reg → Word) (M : MachineState) : Prop :=
  FinInv env ret top regs m R M ∧ TotR R (tot s point qw qs (min qw.length qs.length))

/-- **`what`'s word at the cursor**, `e` of the `n` words left. -/
theorem what_load {M : MachineState} {W x : Word} {ws : List K} {n e : Nat} (h : WordsAt M W (kWords (ws.take n)))
    (hx : x.toNat + 8 * e = W.toNat + 8 * n) (he1 : 1 ≤ e) (hen : e ≤ n) (hn : n ≤ ws.length) :
    M.getMem x = (ws.getD (n - e) 0).toBitVec := by
  have hl : (kWords (ws.take n)).length = n := by simp [kWords]; omega
  have hj : n - e < (kWords (ws.take n)).length := by omega
  have h1 := h.1
  rw [hl] at h1
  have hxe : x = W + BitVec.ofNat 64 (8 * (n - e)) := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat (by omega)]; omega
  rw [hxe, h.2 _ hj, List.getD_eq_getElem _ _ (by omega)]
  simp [kWords]

/-- **The point's two limbs at the cursor** `x` (its second limb's address), `e` of the `n` elements left. -/
theorem point_load {M : MachineState} {a x : Word} {pt : List E} {n e : Nat} (h : EListAt M a (pt.map Model.limbs))
    (hx : x.toNat + 16 * e = a.toNat + 8 + 16 * n) (he1 : 1 ≤ e) (hen : e ≤ n) (hn : n ≤ pt.length) :
    M.getMem (x + 18446744073709551608#64) = (Model.limbs (pt.getD (n - e) 0)).1 ∧
      M.getMem x = (Model.limbs (pt.getD (n - e) 0)).2 := by
  have hj : n - e < (pt.map Model.limbs).length := by simp; omega
  have h1 := h.1
  simp only [List.length_map, Layouts.E.byteSize] at h1
  obtain ⟨e0, e8⟩ := h.2 _ hj
  simp only [Layouts.E.byteSize, Layouts.E.c0, Layouts.E.c1, List.getElem_map] at e0 e8
  rw [List.getD_eq_getElem _ _ (by omega)]
  have hb : (a + BitVec.ofNat 64 (16 * (n - e))).toNat = a.toNat + 16 * (n - e) := toNat_add_ofNat (by omega)
  constructor
  · refine (congrArg M.getMem ?_).trans e0
    rw [BitVec.add_zero]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hb]; omega
  · refine (congrArg M.getMem ?_).trans e8
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat]; omega

/-- **Element `k`'s two limbs** at its address `x`. -/
theorem elist_load {M : MachineState} {a x : Word} {l : List E} {k : Nat} (h : EListAt M a (l.map Model.limbs))
    (hk : k < l.length) (hx : x.toNat = a.toNat + 16 * k) :
    M.getMem x = (Model.limbs (l.getD k 0)).1 ∧ M.getMem (x + 8#64) = (Model.limbs (l.getD k 0)).2 := by
  have h1 := h.1
  simp only [List.length_map, Layouts.E.byteSize] at h1
  obtain ⟨e0, e8⟩ := h.2 k (by simpa using hk)
  simp only [Layouts.E.byteSize, Layouts.E.c0, Layouts.E.c1, List.getElem_map, BitVec.add_zero] at e0 e8
  have hxe : x = a + BitVec.ofNat 64 (16 * k) := BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega)
  rw [List.getD_eq_getElem _ _ hk, hxe]
  exact ⟨e0, e8⟩

end Rv64mc.Proof.Whir.InducedWeightW
