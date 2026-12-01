/-
  Rv64mc.Proof.WalkT.S7Push

  The push of the outputs' claim into the column claims (template labels 569 to 582 of `walk`): its six stores at
  `q + 48 n` are in a window and aligned (`push_w`), and they keep `J585`'s memory facts (`push_ok`): the slot is below
  the capacity, in a buffer allocated after `walk`'s entry and after the `Layout`'s and `W3`'s objects (`FreshC`), so
  `walk`'s frame, the transcript, the openings, the `Layout` and `W3` are kept, and the claims are one more, the new
  one's point the outputs' point.

  ## Main definitions

  * `push6`

  ## Main results

  * `push_w`, `push_ok`
-/

import Rv64mc.Proof.WalkT.S7Defs

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.FormReprT (vecT_keep)
open Rv64mc.Proof.Bus.GkrT (VecOk vecT_of)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)

variable {env : Env} {M : MachineState}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- Six word stores from `a`. -/
abbrev push6 (M : MachineState) (a v0 v1 v2 v3 v4 v5 : Word) : MachineState :=
  (((((M.setMem a v0).setMem (a + 8#64) v1).setMem (a + 16#64) v2).setMem (a + 24#64) v3).setMem (a + 32#64) v4).setMem
    (a + 40#64) v5

/-- `n <<< 5 + n <<< 4` is `48 n`. -/
theorem mul48' {n : Word} (h : 48 * n.toNat < 2 ^ 63) : (n <<< 5 + n <<< 4).toNat = 48 * n.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

/-- The slot `q + 48 n` of a buffer of capacity `c > n`, as a number. -/
theorem slot_toNat {c q n : Word} (hb : BufT env M c q 48) (hlt : n.toNat < c.toNat) (hc : c.toNat * 48 < 2 ^ 63)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    (q + (n <<< 5 + n <<< 4)).toNat = q.toNat + 48 * n.toNat ∧ 0x10000000 ≤ q.toNat ∧
      q.toNat + 48 * c.toNat ≤ (env.next M).toNat ∧ q.toNat % 8 = 0 := by
  have hl := env.layout
  have he := env.heapEnd.isLt
  rcases hb with h0 | ⟨h1, h2, h3⟩
  · omega
  unfold Env.Live at h2
  have e := mul48' (n := n) (by omega)
  refine ⟨?_, h1, by omega, h3⟩
  rw [BitVec.toNat_add, e]; omega

/-- **The push's stores** at `q + 48 n + k` are in a window and aligned. -/
theorem push_w {c q n t : Word} {M' : MachineState} (hb : BufT env M c q 48) (hlt : n.toNat < c.toNat)
    (hc : c.toNat * 48 < 2 ^ 63) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hW : Windows env t M') {k : Nat}
    (hk : k ≤ 40) (hk8 : k % 8 = 0) :
    inWindow (q + (n <<< 5 + n <<< 4) + BitVec.ofNat 64 k) 8 = true ∧
      (q + (n <<< 5 + n <<< 4) + BitVec.ofNat 64 k).toNat % 8 = 0 := by
  obtain ⟨e, h1, h2, h3⟩ := slot_toNat hb hlt hc hnx
  have e' : (q + (n <<< 5 + n <<< 4) + BitVec.ofNat 64 k).toNat = q.toNat + 48 * n.toNat + k := by
    rw [toNat_add_ofNat (by omega), e]
  exact ⟨InWin.inWindow (.inl ⟨by rw [e']; omega, by rw [e']; omega⟩) hW, by rw [e']; omega⟩

/-- The push's stores keep every word outside their 48 bytes. -/
theorem push6_get {a b v0 v1 v2 v3 v4 v5 : Word} (ha : a.toNat + 48 < 2 ^ 64)
    (hb : b.toNat < a.toNat ∨ a.toNat + 48 ≤ b.toNat) : (push6 M a v0 v1 v2 v3 v4 v5).getMem b = M.getMem b := by
  have e : ∀ k, k ≤ 40 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  have e8 := e 8 (by omega)
  have e16 := e 16 (by omega)
  have e24 := e 24 (by omega)
  have e32 := e 32 (by omega)
  have e40 := e 40 (by omega)
  unfold push6
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

/-- The push's first three words. -/
theorem push6_hdr {a v0 v1 v2 v3 v4 v5 : Word} (ha : a.toNat + 48 < 2 ^ 64) :
    (push6 M a v0 v1 v2 v3 v4 v5).getMem a = v0 ∧ (push6 M a v0 v1 v2 v3 v4 v5).getMem (a + 8#64) = v1 ∧
      (push6 M a v0 v1 v2 v3 v4 v5).getMem (a + 16#64) = v2 := by
  have e : ∀ k, k ≤ 40 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  have e8 := e 8 (by omega)
  have e16 := e 16 (by omega)
  have e24 := e 24 (by omega)
  have e32 := e 32 (by omega)
  have e40 := e 40 (by omega)
  have ne : ∀ x y : Word, x.toNat ≠ y.toNat → x ≠ y := fun _ _ => Tactic.ne_of_toNat
  unfold push6
  refine ⟨?_, ?_, ?_⟩
  · rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
      MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]

/-- **The push keeps `J585`'s memory facts**: from `J569`'s at `M`, after the six stores of the outputs' claim at
    `q + 48 n` (its point's header, `4`, two words), the frame objects with `n + 1` claims (`n + 1` being the word at
    `sp + 0x70` plus `3`), the point's header at `sp + 0x440`, the slices. -/
theorem push_ok {ret top n v25 v23 v24 r12 r13 : Word} {regs : Reg → Word} {m : MachineState}
    (hB : BaseM env ret top regs m M) (hR7 : R7 env top regs M n)
    (hlt : n.toNat < (M.getMem (top + 18446744073709551320#64)).toNat)
    (hfr : FreshC env top regs m M (M.getMem (top + 18446744073709551328#64)))
    (h70 : n = M.getMem (top + 18446744073709550464#64) + 2#64)
    (hpt : VecOk env M (M.getMem (top + 18446744073709551440#64)) (M.getMem (top + 18446744073709551448#64))
      (M.getMem (top + 18446744073709551456#64)))
    (hs : ∃ c, VecOk env M c r12 r13)
    (hpush : VecOk env M v25 (M.getMem (top + 18446744073709551424#64)) (M.getMem (top + 18446744073709551432#64)))
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) :
    BaseM env ret top regs m (push6 M (M.getMem (top + 18446744073709551328#64) + (n <<< 5 + n <<< 4)) v25
        (M.getMem (top + 18446744073709551424#64)) (M.getMem (top + 18446744073709551432#64)) 4#64 v23 v24) ∧
      OpeningsT env (push6 M (M.getMem (top + 18446744073709551328#64) + (n <<< 5 + n <<< 4)) v25
        (M.getMem (top + 18446744073709551424#64)) (M.getMem (top + 18446744073709551432#64)) 4#64 v23 v24)
        (regs .x13) ∧
      R7 env top regs (push6 M (M.getMem (top + 18446744073709551328#64) + (n <<< 5 + n <<< 4)) v25
        (M.getMem (top + 18446744073709551424#64)) (M.getMem (top + 18446744073709551432#64)) 4#64 v23 v24)
        (n + 1#64) ∧ n + 1#64 ≠ 0#64 ∧
      (push6 M (M.getMem (top + 18446744073709551328#64) + (n <<< 5 + n <<< 4)) v25
        (M.getMem (top + 18446744073709551424#64)) (M.getMem (top + 18446744073709551432#64)) 4#64 v23 v24).getMem
          (top + 18446744073709550464#64) + 3#64 = n + 1#64 ∧
      VecOk env (push6 M (M.getMem (top + 18446744073709551328#64) + (n <<< 5 + n <<< 4)) v25
          (M.getMem (top + 18446744073709551424#64)) (M.getMem (top + 18446744073709551432#64)) 4#64 v23 v24)
        ((push6 M (M.getMem (top + 18446744073709551328#64) + (n <<< 5 + n <<< 4)) v25
          (M.getMem (top + 18446744073709551424#64)) (M.getMem (top + 18446744073709551432#64)) 4#64 v23 v24).getMem
          (top + 18446744073709551440#64))
        ((push6 M (M.getMem (top + 18446744073709551328#64) + (n <<< 5 + n <<< 4)) v25
          (M.getMem (top + 18446744073709551424#64)) (M.getMem (top + 18446744073709551432#64)) 4#64 v23 v24).getMem
          (top + 18446744073709551448#64))
        ((push6 M (M.getMem (top + 18446744073709551328#64) + (n <<< 5 + n <<< 4)) v25
          (M.getMem (top + 18446744073709551424#64)) (M.getMem (top + 18446744073709551432#64)) 4#64 v23 v24).getMem
          (top + 18446744073709551456#64)) ∧
      ∃ c, VecOk env (push6 M (M.getMem (top + 18446744073709551328#64) + (n <<< 5 + n <<< 4)) v25
          (M.getMem (top + 18446744073709551424#64)) (M.getMem (top + 18446744073709551432#64)) 4#64 v23 v24) c r12 r13
    := by
  have hl := env.layout
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hmM : (env.next m).toNat ≤ (env.next M).toNat := hB.1.1.1
  obtain ⟨hL, h3, ⟨hb, hle, hc48, he⟩⟩ := hR7
  obtain ⟨e, hq0, hqL, hqa⟩ := slot_toNat hb hlt hc48 hnM
  obtain ⟨M0, f1, f2, f3, fL, f3', fO, fb, ft, ff⟩ := hfr
  generalize hq : M.getMem (top + 18446744073709551328#64) = q at *
  generalize ha : q + (n <<< 5 + n <<< 4) = a at *
  generalize hX : push6 M a v25 (M.getMem (top + 18446744073709551424#64)) (M.getMem (top + 18446744073709551432#64))
    4#64 v23 v24 = X
  have hal : a.toNat + 48 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
  have kX : ∀ b : Word, b.toNat < a.toNat ∨ a.toNat + 48 ≤ b.toNat → X.getMem b = M.getMem b := fun b hb' => by
    rw [← hX]; exact push6_get hal hb'
  have kS : ∀ b : Word, env.stackLimit.toNat ≤ b.toNat → X.getMem b = M.getMem b := fun b hb' => kX b (.inr (by omega))
  have kN : ∀ b : Word, b.toNat < (env.next M0).toNat → X.getMem b = M.getMem b := fun b hb' => kX b (.inl (by omega))
  -- the memory frame
  have ek : ∀ k, k ≤ 40 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  have hlo : ∀ k, k ≤ 40 → (env.next m).toNat ≤ (a + BitVec.ofNat 64 k).toNat := fun k hk => by rw [ek k hk]; omega
  have hhi : ∀ k, k ≤ 40 → (a + BitVec.ofNat 64 k).toNat + 8 ≤ (env.next M).toNat := fun k hk => by
    rw [ek k hk]; omega
  have hM := hB.1
  obtain ⟨m1, n1⟩ := hM.fresh (K := 104) slots (by omega) (by simpa using hlo 0 (by omega))
    (by simpa using hhi 0 (by omega)) (v := v25)
  obtain ⟨m2, n2⟩ := m1.fresh (K := 104) slots (by omega) (hlo 8 (by omega)) (by rw [n1]; exact hhi 8 (by omega))
    (v := M.getMem (top + 18446744073709551424#64))
  obtain ⟨m3, n3⟩ := m2.fresh (K := 104) slots (by omega) (hlo 16 (by omega))
    (by rw [n2, n1]; exact hhi 16 (by omega)) (v := M.getMem (top + 18446744073709551432#64))
  obtain ⟨m4, n4⟩ := m3.fresh (K := 104) slots (by omega) (hlo 24 (by omega))
    (by rw [n3, n2, n1]; exact hhi 24 (by omega)) (v := 4#64)
  obtain ⟨m5, n5⟩ := m4.fresh (K := 104) slots (by omega) (hlo 32 (by omega))
    (by rw [n4, n3, n2, n1]; exact hhi 32 (by omega)) (v := v23)
  obtain ⟨m6, n6⟩ := m5.fresh (K := 104) slots (by omega) (hlo 40 (by omega))
    (by rw [n5, n4, n3, n2, n1]; exact hhi 40 (by omega)) (v := v24)
  have hXM : Mem env ret top regs m X := by rw [← hX]; exact m6
  have hnX : env.next X = env.next M := by rw [← hX]; unfold push6; rw [n6, n5, n4, n3, n2, n1]
  -- the transcript and the proof
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have tw : ∀ o, o + 8 ≤ 360 → X.getMem (tr top + BitVec.ofNat 64 o) = M.getMem (tr top + BitVec.ofNat 64 o) :=
    fun o ho => kS _ (by rw [toNat_add_ofNat (by omega)]; omega)
  have hP1 := hC.pO.1
  have hP2 := hC.pO.2
  simp only [Layouts.Proof.byteSize] at hP1 hP2
  have pw : ∀ k, k < 48 → X.getMem (regs .x13 + BitVec.ofNat 64 k) = M.getMem (regs .x13 + BitVec.ofNat 64 k) :=
    fun k hk => kX _ (by rw [toNat_add_ofNat (by omega)]; rcases hP1 with h | h <;> omega)
  have k328 : X.getMem (tr top + 328#64) = M.getMem (tr top + 328#64) := tw 328 (by omega)
  obtain ⟨-, hT, hOw, h328⟩ := hB
  have hT' : TranscriptAtT env X (tr top) :=
    hT.of_get (by simpa using tw 0 (by omega)) (tw 320 (by omega)) k328 (by rw [h328]; exact pw 8 (by omega))
      (by rw [h328]; exact pw 16 (by omega))
  have hnX0 : (env.next M0).toNat ≤ (env.next X).toNat := by rw [hnX]; exact f3
  have k0 : ∀ b : Word, b.toNat < (env.next M0).toNat → X.getMem b = M0.getMem b := fun b hb' =>
    (kN b hb').trans (fb b hb')
  have pw0 : ∀ k, k < 48 → X.getMem (regs .x13 + BitVec.ofNat 64 k) = M0.getMem (regs .x13 + BitVec.ofNat 64 k) :=
    fun k hk => by
      have e' : (regs .x13 + BitVec.ofNat 64 k).toNat = (regs .x13).toNat + k := toNat_add_ofNat (by omega)
      rcases hP1 with h | h
      · exact k0 _ (by omega)
      · exact (kS _ (by omega)).trans (ft _ (by omega))
  have hO' : OpeningsT env X (regs .x13) := openings_keep_b fO k0 (pw0 32 (by omega)) (pw0 40 (by omega)) hnX0
  have kF : ∀ b : Word, (top.toNat - 1184 ≤ b.toNat ∧ b.toNat < top.toNat - 1128) ∨
      (top.toNat - 752 ≤ b.toNat ∧ b.toNat < top.toNat - 560) → X.getMem b = M0.getMem b := fun b hb' =>
    (kS b (by omega)).trans (ff b hb')
  have hL' := layS_keep_b fL hlim hnX0 k0 fun b h1 h2 => kF b (.inr ⟨h1, h2⟩)
  have h3'' := w3_keep_b f3' hlim hnX0 k0 fun b h1 h2 => kF b (.inl ⟨h1, h2⟩)
  have k3c8 := kS (top + 18446744073709551320#64) (by tn)
  have k3d0 := kS (top + 18446744073709551328#64) (by tn)
  have k70 := kS (top + 18446744073709550464#64) (by tn)
  rw [hq] at k3d0
  have hc' : (M.getMem (top + 18446744073709551320#64)).toNat * 48 < 2 ^ 63 := hc48
  have en1 : (n + 1#64).toNat = n.toNat + 1 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have eqa : q + BitVec.ofNat 64 (48 * n.toNat) = a := by
    rw [← ha]
    exact congrArg (q + ·) (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, mul48' (by omega)]; omega))
  obtain ⟨x0, x8, x16⟩ := push6_hdr (M := M) (v0 := v25) (v1 := M.getMem (top + 18446744073709551424#64))
    (v2 := M.getMem (top + 18446744073709551432#64)) (v3 := 4#64) (v4 := v23) (v5 := v24) hal
  rw [hX] at x0 x8 x16
  have hcl : ClaimsV env X (X.getMem (top + 18446744073709551320#64)) (X.getMem (top + 18446744073709551328#64))
      (n + 1#64) := by
    rw [k3c8, k3d0]
    refine ⟨hb.mono (by rw [hnX]), by omega, hc', fun j hj => ?_⟩
    rw [en1] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · have ej : (q + BitVec.ofNat 64 (48 * j)).toNat = q.toNat + 48 * j := toNat_add_ofNat (by omega)
      exact vecT_keep (he j hj) (by rw [hnX]) fun b h1 h2 => kX b (.inl (by rw [ej] at h1 h2; omega))
    · rw [eqa]
      exact vecT_of (.inl ⟨by omega, by omega⟩) (by omega) x0 x8 x16 (hpush.mono (by rw [hnX]))
  refine ⟨⟨hXM, hT', hOw.of_next (by rw [hnX]) k328, k328.trans h328⟩, hO', ⟨hL', h3'', hcl⟩,
    fun h0 => by have := congrArg BitVec.toNat h0; rw [en1] at this; simp at this, ?_,
    ?_, hs.imp fun c h => h.mono (by rw [hnX])⟩
  · rw [k70, h70, BitVec.add_assoc]; rfl
  · rw [kS _ (by tn), kS _ (by tn), kS _ (by tn)]; exact hpt.mono (by rw [hnX])

end Rv64mc.Proof.WalkT
