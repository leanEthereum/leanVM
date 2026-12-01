/-
  Rv64mc.Proof.WalkT.S7End

  The last piece of `S7a` (template labels 634 to 661): the placed ring claim's ten words into the box (`box10`), the
  stack claims' vector and the iterator into the frame, `I661` (`fin_ok`, `pb3b`); `s7a`, `S7a` from the pieces.

  ## Main definitions

  * `box10`

  ## Main results

  * `box10_get`, `box10_hdr`, `box10_mem`, `fin_ok`, `pb3b`, `s7a`
-/

import Rv64mc.Proof.WalkT.S7Fin
import Rv64mc.Gen.Tmpl.Verifier.Walk

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {M : MachineState}

/-- Ten word stores from `b`. -/
abbrev box10 (M : MachineState) (b v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Word) : MachineState :=
  (((((((((M.setMem b v0).setMem (b + 8#64) v1).setMem (b + 16#64) v2).setMem (b + 24#64) v3).setMem (b + 32#64)
    v4).setMem (b + 40#64) v5).setMem (b + 48#64) v6).setMem (b + 56#64) v7).setMem (b + 64#64) v8).setMem
    (b + 72#64) v9

/-- Two words of the box at distinct offsets. -/
theorem ne_k {b : Word} {k1 k2 : Nat} (h : b.toNat + 80 < 2 ^ 64) (h1 : k1 ≤ 72) (h2 : k2 ≤ 72) (h12 : k1 ≠ k2) :
    b + BitVec.ofNat 64 k1 ≠ b + BitVec.ofNat 64 k2 :=
  Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]; omega)

/-- A word of the box past its first. -/
theorem ne_k0 {b : Word} {k : Nat} (h : b.toNat + 80 < 2 ^ 64) (h1 : k ≤ 72) (h0 : k ≠ 0) :
    b + BitVec.ofNat 64 k ≠ b := Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)

/-- A box word read at the offset just stored. -/
theorem rd_k {b v : Word} {k1 k2 : Nat} (h : k1 = k2) :
    (M.setMem (b + BitVec.ofNat 64 k2) v).getMem (b + BitVec.ofNat 64 k1) = v := by
  subst h; exact MachineState.getMem_setMem_eq

/-- **The box's stores keep every word outside its 80 bytes.** -/
theorem box10_get {b x v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Word} (h : b.toNat + 80 < 2 ^ 64)
    (hx : x.toNat < b.toNat ∨ b.toNat + 80 ≤ x.toNat) :
    (box10 M b v0 v1 v2 v3 v4 v5 v6 v7 v8 v9).getMem x = M.getMem x := by
  have e : ∀ k, k ≤ 72 → (b + BitVec.ofNat 64 k).toNat = b.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  have n : ∀ k, k ≤ 72 → x ≠ b + BitVec.ofNat 64 k := fun k hk => Tactic.ne_of_toNat (by rw [e k hk]; omega)
  unfold box10
  rw [MachineState.getMem_setMem_ne (n 72 (by omega)), MachineState.getMem_setMem_ne (n 64 (by omega)),
    MachineState.getMem_setMem_ne (n 56 (by omega)), MachineState.getMem_setMem_ne (n 48 (by omega)),
    MachineState.getMem_setMem_ne (n 40 (by omega)), MachineState.getMem_setMem_ne (n 32 (by omega)),
    MachineState.getMem_setMem_ne (n 24 (by omega)), MachineState.getMem_setMem_ne (n 16 (by omega)),
    MachineState.getMem_setMem_ne (n 8 (by omega)), MachineState.getMem_setMem_ne (by simpa using n 0 (by omega))]

/-- **The box's first six words.** -/
theorem box10_hdr {b v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Word} (h : b.toNat + 80 < 2 ^ 64) :
    (box10 M b v0 v1 v2 v3 v4 v5 v6 v7 v8 v9).getMem b = v0 ∧
      (box10 M b v0 v1 v2 v3 v4 v5 v6 v7 v8 v9).getMem (b + 8#64) = v1 ∧
      (box10 M b v0 v1 v2 v3 v4 v5 v6 v7 v8 v9).getMem (b + 16#64) = v2 ∧
      (box10 M b v0 v1 v2 v3 v4 v5 v6 v7 v8 v9).getMem (b + 24#64) = v3 ∧
      (box10 M b v0 v1 v2 v3 v4 v5 v6 v7 v8 v9).getMem (b + 32#64) = v4 ∧
      (box10 M b v0 v1 v2 v3 v4 v5 v6 v7 v8 v9).getMem (b + 40#64) = v5 := by
  unfold box10
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first
      | exact ne_k h (by decide) (by decide) (by decide)
      | exact (ne_k0 h (by decide) (by decide)).symm
      | exact ne_k0 h (by decide) (by decide)
      | decide) only [MachineState.getMem_setMem_ne, rd_k]
  exact MachineState.getMem_setMem_eq

open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.FormReprT (vecT_keep)
open Rv64mc.Proof.Bus.GkrT (VecOk vecT_of)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The box's stores keep `Mem`**: the box allocated since the entry. -/
theorem box10_mem {env : Env} {ret top b v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Word} {regs : Reg → Word}
    {m : MachineState} (hM : Mem env ret top regs m M) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hlo : (env.next m).toNat ≤ b.toNat) (hhi : b.toNat + 80 ≤ (env.next M).toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    Mem env ret top regs m (box10 M b v0 v1 v2 v3 v4 v5 v6 v7 v8 v9) ∧
      env.next (box10 M b v0 v1 v2 v3 v4 v5 v6 v7 v8 v9) = env.next M := by
  have hl := env.layout
  have he := env.heapEnd.isLt
  have e : ∀ k, k ≤ 72 → (b + BitVec.ofNat 64 k).toNat = b.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  obtain ⟨m1, n1⟩ := hM.fresh (K := 104) slots (by omega) hlo (by omega) (v := v0)
  obtain ⟨m2, n2⟩ := m1.fresh (K := 104) slots (by omega) (by rw [e 8 (by omega)]; omega)
    (by rw [n1, e 8 (by omega)]; omega) (v := v1)
  obtain ⟨m3, n3⟩ := m2.fresh (K := 104) slots (by omega) (by rw [e 16 (by omega)]; omega)
    (by rw [n2, n1, e 16 (by omega)]; omega) (v := v2)
  obtain ⟨m4, n4⟩ := m3.fresh (K := 104) slots (by omega) (by rw [e 24 (by omega)]; omega)
    (by rw [n3, n2, n1, e 24 (by omega)]; omega) (v := v3)
  obtain ⟨m5, n5⟩ := m4.fresh (K := 104) slots (by omega) (by rw [e 32 (by omega)]; omega)
    (by rw [n4, n3, n2, n1, e 32 (by omega)]; omega) (v := v4)
  obtain ⟨m6, n6⟩ := m5.fresh (K := 104) slots (by omega) (by rw [e 40 (by omega)]; omega)
    (by rw [n5, n4, n3, n2, n1, e 40 (by omega)]; omega) (v := v5)
  obtain ⟨m7, n7⟩ := m6.fresh (K := 104) slots (by omega) (by rw [e 48 (by omega)]; omega)
    (by rw [n6, n5, n4, n3, n2, n1, e 48 (by omega)]; omega) (v := v6)
  obtain ⟨m8, n8⟩ := m7.fresh (K := 104) slots (by omega) (by rw [e 56 (by omega)]; omega)
    (by rw [n7, n6, n5, n4, n3, n2, n1, e 56 (by omega)]; omega) (v := v7)
  obtain ⟨m9, n9⟩ := m8.fresh (K := 104) slots (by omega) (by rw [e 64 (by omega)]; omega)
    (by rw [n8, n7, n6, n5, n4, n3, n2, n1, e 64 (by omega)]; omega) (v := v8)
  obtain ⟨m10, n10⟩ := m9.fresh (K := 104) slots (by omega) (by rw [e 72 (by omega)]; omega)
    (by rw [n9, n8, n7, n6, n5, n4, n3, n2, n1, e 72 (by omega)]; omega) (v := v9)
  exact ⟨m10, by rw [n10, n9, n8, n7, n6, n5, n4, n3, n2, n1]⟩

/-- **`I661` at the end of `S7`**: from `J634`'s facts, after the box's words (`Y`, agreeing with `M` off the box, its
    first six words the ring weight's vectors' words) and the six frame stores (the stack claims' header, capacity and
    length `1`, pointer the box; the iterator: the claims' pointer, their end, the `Layout`). -/
theorem fin_ok {env : Env} {ret top b n v24 v25 : Word} {regs : Reg → Word} {m M M0 Y : MachineState}
    {R' : Reg → Word} (hR2 : R' .x2 = sp top) (hR8 : R' .x8 = regs .x10) (hB : BaseM env ret top regs m M)
    (h0 : n ≠ 0#64) (ha : b.toNat % 8 = 0) (f1 : (env.next m).toNat ≤ (env.next M0).toNat)
    (f2 : (env.next M0).toNat ≤ b.toNat) (f3 : b.toNat + 80 ≤ (env.next M).toNat)
    (hR7 : R7 env top regs M0 n) (hO0 : OpeningsT env M0 (regs .x13))
    (v1 : VecOk env M0 v24 (M0.getMem (top + 18446744073709551408#64)) (M0.getMem (top + 18446744073709551416#64)))
    (v2 : VecOk env M0 v25 (M0.getMem (top + 18446744073709551392#64)) (M0.getMem (top + 18446744073709551400#64)))
    (hk : ∀ x : Word, (x.toNat < (env.next M0).toNat ∨ top.toNat - 1264 ≤ x.toNat) → M.getMem x = M0.getMem x)
    (hYm : Mem env ret top regs m Y) (hYn : env.next Y = env.next M)
    (hYg : ∀ x : Word, (x.toNat < b.toNat ∨ b.toNat + 80 ≤ x.toNat) → Y.getMem x = M.getMem x)
    (hY0 : Y.getMem b = v24) (hY8 : Y.getMem (b + 8#64) = M.getMem (top + 18446744073709551408#64))
    (hY16 : Y.getMem (b + 16#64) = M.getMem (top + 18446744073709551416#64)) (hY24 : Y.getMem (b + 24#64) = v25)
    (hY32 : Y.getMem (b + 32#64) = M.getMem (top + 18446744073709551392#64))
    (hY40 : Y.getMem (b + 40#64) = M.getMem (top + 18446744073709551400#64))
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hge : 0x10000000 ≤ (env.next m).toNat) (hal : top.toNat % 16 = 0) :
    I661 env ret top regs m R'
      ((((((Y.setMem (top + 18446744073709551464#64) 1#64).setMem (top + 18446744073709551472#64) b).setMem
        (top + 18446744073709551480#64) 1#64).setMem (top + 18446744073709551056#64)
        (Y.getMem (top + 18446744073709551328#64))).setMem (top + 18446744073709551064#64)
        (Y.getMem (top + 18446744073709551328#64) + (n <<< 5 + n <<< 4))).setMem (top + 18446744073709551072#64)
        (top + 18446744073709550864#64)) := by
  have hl := env.layout
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hmM : (env.next m).toNat ≤ (env.next M).toNat := hB.1.1.1
  have hend := env.heapEnd.isLt
  generalize hXd : ((((((Y.setMem (top + 18446744073709551464#64) 1#64).setMem (top + 18446744073709551472#64) b).setMem
        (top + 18446744073709551480#64) 1#64).setMem (top + 18446744073709551056#64)
        (Y.getMem (top + 18446744073709551328#64))).setMem (top + 18446744073709551064#64)
        (Y.getMem (top + 18446744073709551328#64) + (n <<< 5 + n <<< 4))).setMem (top + 18446744073709551072#64)
        (top + 18446744073709550864#64)) = X
  generalize hq : Y.getMem (top + 18446744073709551328#64) = q at hXd
  -- the frame stores
  have kX : ∀ x : Word, (x.toNat < top.toNat - 560 ∨ (top.toNat - 536 ≤ x.toNat ∧ x.toNat < top.toNat - 152) ∨
      top.toNat - 128 ≤ x.toNat) → X.getMem x = Y.getMem x := fun x hx => by
    rw [← hXd]
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)), MachineState.getMem_setMem_ne
      (Tactic.ne_of_toNat (by tn)), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)), MachineState.getMem_setMem_ne
      (Tactic.ne_of_toNat (by tn)), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
  have r458 : X.getMem (top + 18446744073709551464#64) = 1#64 := by
    rw [← hXd]; simp (disch := decide) only [rd_ne, rd_eq]
  have r460 : X.getMem (top + 18446744073709551472#64) = b := by
    rw [← hXd]; simp (disch := decide) only [rd_ne, rd_eq]
  have r468 : X.getMem (top + 18446744073709551480#64) = 1#64 := by
    rw [← hXd]; simp (disch := decide) only [rd_ne, rd_eq]
  have r2c0 : X.getMem (top + 18446744073709551056#64) = q := by
    rw [← hXd]; simp (disch := decide) only [rd_ne, rd_eq]
  have r2c8 : X.getMem (top + 18446744073709551064#64) = q + (n <<< 5 + n <<< 4) := by
    rw [← hXd]; simp (disch := decide) only [rd_ne, rd_eq]
  have r2d0 : X.getMem (top + 18446744073709551072#64) = top + 18446744073709550864#64 := by
    rw [← hXd]; simp (disch := decide) only [rd_eq]
  have hXm : Mem env ret top regs m X ∧ env.next X = env.next M := by
    rw [← hXd]
    obtain ⟨m1, n1⟩ := hYm.slot (K := 104) (F := 1264) slots hlim (by tn) (by tn)
      (a := top + 18446744073709551464#64) (v := 1#64)
    obtain ⟨m2, n2⟩ := m1.slot (K := 104) (F := 1264) slots hlim (by tn) (by tn)
      (a := top + 18446744073709551472#64) (v := b)
    obtain ⟨m3, n3⟩ := m2.slot (K := 104) (F := 1264) slots hlim (by tn) (by tn)
      (a := top + 18446744073709551480#64) (v := 1#64)
    obtain ⟨m4, n4⟩ := m3.slot (K := 104) (F := 1264) slots hlim (by tn) (by tn)
      (a := top + 18446744073709551056#64) (v := q)
    obtain ⟨m5, n5⟩ := m4.slot (K := 104) (F := 1264) slots hlim (by tn) (by tn)
      (a := top + 18446744073709551064#64) (v := q + (n <<< 5 + n <<< 4))
    obtain ⟨m6, n6⟩ := m5.slot (K := 104) (F := 1264) slots hlim (by tn) (by tn)
      (a := top + 18446744073709551072#64) (v := top + 18446744073709550864#64)
    exact ⟨m6, by rw [n6, n5, n4, n3, n2, n1, hYn]⟩
  obtain ⟨hXM, hXn⟩ := hXm
  have hb0 : 0x10000000 ≤ b.toNat := by omega
  have kXM : ∀ x : Word, (x.toNat < b.toNat ∨ (b.toNat + 80 ≤ x.toNat ∧ (x.toNat < top.toNat - 560 ∨
      (top.toNat - 536 ≤ x.toNat ∧ x.toNat < top.toNat - 152) ∨ top.toNat - 128 ≤ x.toNat))) →
      X.getMem x = M.getMem x := fun x hx => by
    rcases hx with hx | ⟨hx1, hx2⟩
    · rw [kX x (.inl (by omega)), hYg x (.inl hx)]
    · rw [kX x hx2, hYg x (.inr hx1)]
  have k0 : ∀ x : Word, x.toNat < (env.next M0).toNat → X.getMem x = M0.getMem x := fun x hx =>
    (kXM x (.inl (by omega))).trans (hk x (.inl hx))
  have kF : ∀ x : Word, (top.toNat - 1184 ≤ x.toNat ∧ x.toNat < top.toNat - 1128) ∨
      (top.toNat - 752 ≤ x.toNat ∧ x.toNat < top.toNat - 560) → X.getMem x = M0.getMem x := fun x hx =>
    (kXM x (.inr ⟨by omega, .inl (by omega)⟩)).trans (hk x (.inr (by omega)))
  have hn0X : (env.next M0).toNat ≤ (env.next X).toNat := by rw [hXn]; omega
  -- the transcript, the proof, the openings
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have tw : ∀ o, o + 8 ≤ 360 → X.getMem (tr top + BitVec.ofNat 64 o) = M.getMem (tr top + BitVec.ofNat 64 o) :=
    fun o ho => by
      have e : (tr top + BitVec.ofNat 64 o).toNat = top.toNat - 1112 + o := by rw [toNat_add_ofNat (by omega), etr]
      exact kXM _ (.inr ⟨by omega, .inl (by omega)⟩)
  have hP1 := hC.pO.1
  have hP2 := hC.pO.2
  simp only [Layouts.Proof.byteSize] at hP1 hP2
  have pw : ∀ k, k < 48 → X.getMem (regs .x13 + BitVec.ofNat 64 k) = M.getMem (regs .x13 + BitVec.ofNat 64 k) :=
    fun k hk' => by
      have e : (regs .x13 + BitVec.ofNat 64 k).toNat = (regs .x13).toNat + k := toNat_add_ofNat (by omega)
      rcases hP1 with h | h
      · exact kXM _ (.inl (by omega))
      · exact kXM _ (.inr ⟨by omega, .inr (.inr (by omega))⟩)
  have pw0 : ∀ k, k < 48 → X.getMem (regs .x13 + BitVec.ofNat 64 k) = M0.getMem (regs .x13 + BitVec.ofNat 64 k) :=
    fun k hk' => by
      have e : (regs .x13 + BitVec.ofNat 64 k).toNat = (regs .x13).toNat + k := toNat_add_ofNat (by omega)
      rw [pw k hk']
      rcases hP1 with h | h
      · exact hk _ (.inl (by omega))
      · exact hk _ (.inr (by omega))
  have k328 : X.getMem (tr top + 328#64) = M.getMem (tr top + 328#64) := tw 328 (by omega)
  obtain ⟨-, hT, hOw, h328⟩ := hB
  have hT' : TranscriptAtT env X (tr top) :=
    hT.of_get (by simpa using tw 0 (by omega)) (tw 320 (by omega)) k328 (by rw [h328]; exact pw 8 (by omega))
      (by rw [h328]; exact pw 16 (by omega))
  have hO' : OpeningsT env X (regs .x13) := openings_keep_b hO0 k0 (pw0 32 (by omega)) (pw0 40 (by omega)) hn0X
  obtain ⟨hL, h3, hCl⟩ := hR7
  -- the box
  have xb : ∀ x : Word, b.toNat ≤ x.toNat → x.toNat < b.toNat + 80 → X.getMem x = Y.getMem x := fun x h1 h2 =>
    kX x (.inl (by omega))
  have e24 : (b + 24#64).toNat = b.toNat + 24 := toNat_add_ofNat (by omega)
  have eb : ∀ k, k ≤ 72 → (b + BitVec.ofNat 64 k).toNat = b.toNat + k := fun k hk' => toNat_add_ofNat (by omega)
  have x0 : X.getMem b = v24 := (xb b (by omega) (by omega)).trans hY0
  have x8 : X.getMem (b + 8#64) = M0.getMem (top + 18446744073709551408#64) :=
    ((xb _ (by rw [eb 8 (by omega)]; omega) (by rw [eb 8 (by omega)]; omega)).trans hY8).trans (hk _ (.inr (by tn)))
  have x16 : X.getMem (b + 16#64) = M0.getMem (top + 18446744073709551416#64) :=
    ((xb _ (by rw [eb 16 (by omega)]; omega) (by rw [eb 16 (by omega)]; omega)).trans hY16).trans
      (hk _ (.inr (by tn)))
  have x24 : X.getMem (b + 24#64) = v25 :=
    (xb _ (by rw [eb 24 (by omega)]; omega) (by rw [eb 24 (by omega)]; omega)).trans hY24
  have x32 : X.getMem (b + 24#64 + 8#64) = M0.getMem (top + 18446744073709551392#64) := by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact ((xb _ (by rw [eb 32 (by omega)]; omega) (by rw [eb 32 (by omega)]; omega)).trans hY32).trans
      (hk _ (.inr (by tn)))
  have x40 : X.getMem (b + 24#64 + 16#64) = M0.getMem (top + 18446744073709551400#64) := by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact ((xb _ (by rw [eb 40 (by omega)]; omega) (by rw [eb 40 (by omega)]; omega)).trans hY40).trans
      (hk _ (.inr (by tn)))
  have w1 := vecT_of (.inl ⟨by omega, by omega⟩) ha x0 x8 x16 (v1.mono hn0X)
  have w2 := vecT_of (.inl ⟨by rw [e24]; omega, by rw [e24]; omega⟩) (by rw [e24]; omega) x24 x32 x40 (v2.mono hn0X)
  have c1 : v24.toNat * 16 < 2 ^ 63 := v1.2.2
  have vc : vecCap X (top + 18446744073709551464#64) = 1#64 := by rw [Runtime.VecHdrT.vecCap_eq]; exact r458
  have vp : vecPtr X (top + 18446744073709551464#64) = b := by
    rw [Runtime.VecHdrT.vecPtr_eq]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact r460
  have vl : vecLen X (top + 18446744073709551464#64) = 1#64 := by
    rw [Runtime.VecHdrT.vecLen_eq]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact r468
  have es : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
  have hV : VecT env X (top + 18446744073709551464#64) 80 := by
    refine ⟨.inr ⟨by omega, by simp only [Layouts.Vec.byteSize]; omega⟩,
      ⟨.inr ⟨by omega, by simp only [Layouts.RawVecInner.byteSize]; omega⟩, by omega, ?_, ?_⟩, by rw [vl, vc]⟩
    · rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecCap_eq,
        ← Runtime.VecHdrT.vecPtr_eq, vc, vp]
      exact .inr ⟨hb0, by unfold Env.Live; rw [hXn]; simp only [BitVec.toNat_ofNat]; omega, ha⟩
    · rw [Runtime.GrowOne.rvCapAt_eq, ← Runtime.VecHdrT.vecCap_eq, vc]; decide
  have hq0 : M0.getMem (top + 18446744073709551328#64) = q := by
    rw [← hq, hYg _ (.inr (by tn)), hk _ (.inr (by tn))]
  have hCl' := claimsV_keep_b hCl hn0X k0
  rw [hq0] at hCl'
  have hcb := hCl'.1
  have hcl := hCl'.2.1
  have hc48 := hCl'.2.2.1
  have hn0 : n.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
  refine ⟨⟨hR2, hR8, ⟨hXM, hT', hOw.of_next (by rw [hXn]) k328, k328.trans h328⟩, hO'⟩,
    layS_keep_b hL hlim hn0X k0 (fun x h1 h2 => kF x (.inr ⟨h1, h2⟩)),
    w3_keep_b h3 hlim hn0X k0 (fun x h1 h2 => kF x (.inl ⟨h1, h2⟩)), ⟨hV, vc, vl, ?_⟩,
    _, q, n, hCl', r2c0, ?_, r2d0, ?_⟩
  · rw [vp]
    refine ⟨.inl ⟨hb0, by omega⟩, ha, ⟨.inl (by rw [hXn]; omega), by omega⟩, fun h => ?_, fun h => ?_,
      fun _ _ => ⟨w1, w2⟩⟩
    · rw [x0] at h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    · rw [x0] at h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
  · rw [r2c8]
    exact congrArg (q + ·) (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, mul48' (by omega)]; omega))
  · unfold Runtime.ExtendDesugaredT.Away
    rw [vp, vc, es]
    have hcb0 := hCl.1
    rw [hq0] at hcb0
    rcases hcb0 with hcb0 | ⟨-, hcb0, -⟩
    · omega
    · unfold Env.Live at hcb0
      simp only [BitVec.toNat_ofNat]
      exact ⟨.inl (by omega), .inl (by omega)⟩

/-- **Labels 634 to 661**: the placed ring claim into the box, the stack claims' vector and the iterator into the
    frame, `I661`. -/
theorem pb3b (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1264 ≤ need) : Part env p i need 1268 J634 [(1322, I661)] := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g661 : Goes env p i Q ret top rest regs m 1322 I661 := houts (1322, I661) (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨hR, hR8, hB, hO⟩, h0, ha, M0, f1, f2, f3, hR7, hO0, v1, v2, hk⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hge : 0x10000000 ≤ (env.next m).toNat := hW.next_ge
  have bw := fun {k : Nat} (hk : k ≤ 72) (hk8 : k % 8 = 0) =>
    box_w (env := env) (b := R .x10) (by omega) f3 hnx hW.heapEnd_le ha hk hk8
  have w0 := bw (k := 0) (by omega) (by omega)
  simp only [BitVec.add_zero] at w0
  have hP := PLift.up (And.intro w0 (fun {k : Nat} (hk : k ≤ 72) (hk8 : k % 8 = 0) => bw hk hk8))
  have hX := PLift.up (And.intro hB (And.intro hO (And.intro hR7 (And.intro hO0 (And.intro v1 (And.intro v2 hk))))))
  clear bw w0 hB hO hR7 hO0 v1 v2 hk
  rv_introT hR'
  rv_symT hp stop [1322] with [hlim]
  obtain ⟨hB, hO, hR7, hO0, v1, v2, hk⟩ := hX.down
  have hb80 : (R .x10).toNat + 80 < 2 ^ 64 := by omega
  have hbm := box10_mem (v0 := R .x24) (v1 := M.getMem (top + 18446744073709551408#64))
    (v2 := M.getMem (top + 18446744073709551416#64)) (v3 := R .x25) (v4 := M.getMem (top + 18446744073709551392#64))
    (v5 := M.getMem (top + 18446744073709551400#64)) (v6 := R .x27) (v7 := R .x26) (v8 := R .x23) (v9 := R .x21)
    hB.1 hlim (by omega) f3 hnx
  obtain ⟨y0, y8, y16, y24, y32, y40⟩ := box10_hdr (M := M) (v0 := R .x24)
    (v1 := M.getMem (top + 18446744073709551408#64)) (v2 := M.getMem (top + 18446744073709551416#64))
    (v3 := R .x25) (v4 := M.getMem (top + 18446744073709551392#64)) (v5 := M.getMem (top + 18446744073709551400#64))
    (v6 := R .x27) (v7 := R .x26) (v8 := R .x23) (v9 := R .x21) hb80
  exact g661 _ _ (fin_ok rfl hR8 hB h0 ha f1 f2 f3 hR7 hO0 v1 v2 hk hbm.1 hbm.2 (fun x hx => box10_get hb80 hx) y0 y8
    y16 y24 y32 y40 hC hlim htop hge hal)

/-- **`S7a`**: from `I541a`, through `grow_one`, the push, `ring_switch`, `committed` and the box, to `I661`, or the
    run ends. `hcm` is `cmSafe` at `committed`'s template. -/
theorem s7a (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG needR needC needB : Nat} (hnG : 1264 + needG ≤ need) (hnR : 1264 + needR ≤ need)
    (hnC : 1264 + needC ≤ need) (hnB : 1264 + needB ≤ need)
    (hgo : Runtime.GrowOneT.GrowOneSpecT env 8 48 p L.rawVecColumnClaim_GrowOne.idx needG)
    (hrs : Whir.RingSwitchT.specT env p L.ringSwitch.idx needR)
    (hcm : HoldsT env p L.committed.idx needC (CmPre env) (fun _ _ _ _ => True) Rv64mc.Spec.Layout.Committed.Out)
    (hbox : Runtime.BoxNewUninitT.BoxNewUninitSpecT env 80 p L.boxNewUninit.idx needB) : S7a env p i need := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts
  have g661 : Goes env p i Q ret top rest regs m 1322 I661 := houts (1322, I661) (by simp)
  have g192 : Goes env p i Q ret top rest regs m 384 X192 := houts (384, X192) (by simp)
  have q634 := pb3b env p i L hp (by omega) hstop hstk hal hW h2 hC
    (List.forall_mem_cons.2 ⟨g661, fun _ h => nomatch h⟩)
  have q632 := pb3a env p i L hp hL hnB hbox hstop hstk hal hW h2 hC
    (List.forall_mem_cons.2 ⟨q634, fun _ h => nomatch h⟩)
  have q606 := pb2 env p i L hp hL hnC hcm hstop hstk hal hW h2 hC
    (List.forall_mem_cons.2 ⟨q632, List.forall_mem_cons.2 ⟨g192, fun _ h => nomatch h⟩⟩)
  have q585 := pb1 env p i L hp hL hnR hrs hstop hstk hal hW h2 hC
    (List.forall_mem_cons.2 ⟨q606, List.forall_mem_cons.2 ⟨g192, fun _ h => nomatch h⟩⟩)
  have q569 := pa2 env p i L hp (by omega) hstop hstk hal hW h2 hC
    (List.forall_mem_cons.2 ⟨q585, fun _ h => nomatch h⟩)
  have q559 := pa1 env p i L hp hL hnG hgo hstop hstk hal hW h2 hC
    (List.forall_mem_cons.2 ⟨q569, List.forall_mem_cons.2 ⟨q585, fun _ h => nomatch h⟩⟩)
  exact pa0 env p i L hp (by omega) hstop hstk hal hW h2 hC
    (List.forall_mem_cons.2 ⟨q559, List.forall_mem_cons.2 ⟨g192, fun _ h => nomatch h⟩⟩)

end Rv64mc.Proof.WalkT

/-- info: 'Rv64mc.Proof.WalkT.s7a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkT.s7a
