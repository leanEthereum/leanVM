/-
  Rv64mc.Proof.WalkT.Keep

  What keeps the objects `walk`'s cuts name: a memory agreeing with `M` below `NEXT` and on the object's header,
  `NEXT` no lower, keeps the `Layout` (`LayW.keep`): its tables and bus blocks lie in buffers below `NEXT`. Every call
  `walk` makes writes only its result slot, the transcript and what it allocates, so the parts carry the `Layout`
  across calls and stores by this lemma.

  ## Main results

  * `elem_lt`, `BlkW.keep`, `LayW.keep`
-/

import Rv64mc.Proof.WalkT.Cuts
import Rv64mc.Proof.Layout.StateDerivedT

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.FormReprT (vecT_lt vecT_buf vecT_keep)
open Rv64mc.Proof.Layout.FromElemVecFormT (VecFormT VecFormT.keep_below)
open Rv64mc.Proof.Layout.TablesBaseT (TabT)

variable {env : Env} {M X : MachineState}

/-- **An element of a vector lies below `NEXT`**: the `j`-th `s`-byte element, `j` below the length. -/
theorem elem_lt {v : Word} {s j : Nat} (h : VecT env M v s) (hj : j < (vecLen M v).toNat) :
    (vecPtr M v + BitVec.ofNat 64 (s * j)).toNat = (vecPtr M v).toNat + s * j ∧
      (vecPtr M v).toNat + s * j + s ≤ (env.next M).toNat := by
  obtain ⟨hb, -, -⟩ := vecT_buf h
  rcases hb with h0 | ⟨-, hL, -⟩
  · omega
  · unfold Env.Live at hL
    have hjs : s * j + s ≤ (vecLen M v).toNat * s := by
      rw [Nat.mul_comm (vecLen M v).toNat s, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    have hnx := (env.next M).isLt
    exact ⟨toNat_add_ofNat (by omega), by omega⟩

/-- A header's 24 bytes from `a + o` lie in the `n` bytes from `a`. -/
private theorem hdr_in {a : Word} {o n : Nat} (ho : o + 24 ≤ n) (hlt : a.toNat + n < 2 ^ 64) :
    (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_ofNat (by omega)

/-- **A vector of bus blocks kept** by a memory agreeing below `NEXT` and on its header. -/
theorem BlkW.keep {v : Word} (h : BlkW env M v) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b)
    (hs : ∀ b : Word, v.toNat ≤ b.toNat → b.toNat < v.toNat + 24 → X.getMem b = M.getMem b) :
    BlkW env X v := by
  obtain ⟨hv, hj⟩ := h
  have hlt := vecT_lt hv
  have ep : vecPtr X v = vecPtr M v := hs _ (by rw [Layouts.Vec.ptr, toNat_add_ofNat (by omega)]; omega)
    (by rw [Layouts.Vec.ptr, toNat_add_ofNat (by omega)]; omega)
  have el : vecLen X v = vecLen M v := hs _ (by rw [Layouts.Vec.len, toNat_add_ofNat (by omega)]; omega)
    (by rw [Layouts.Vec.len, toNat_add_ofNat (by omega)]; omega)
  refine ⟨vecT_keep hv hn hs, fun j hjl => ?_⟩
  rw [el] at hjl
  rw [ep]
  obtain ⟨e1, e2⟩ := elem_lt (s := 48) hv hjl
  exact VecFormT.keep_below (hj j hjl) (by rw [e1]; omega) hn hk

/-- **The `Layout` kept** by a memory agreeing below `NEXT` and on its 192 bytes, `NEXT` no lower. -/
theorem LayW.keep {a bc lm : Word} {nh : Nat} (h : LayW env M a bc lm nh)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b)
    (hs : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 192 → X.getMem b = M.getMem b)
    (hlt : a.toNat + 192 < 2 ^ 64) : LayW env X a bc lm nh := by
  obtain ⟨⟨hT, hc, hl, hTi⟩, hB1, hB2, hB3, hP, ⟨hH, hHl⟩, h144, h152⟩ := h
  have sub : ∀ o, o + 24 ≤ 192 → ∀ b : Word, (a + BitVec.ofNat 64 o).toNat ≤ b.toNat →
      b.toNat < (a + BitVec.ofNat 64 o).toNat + 24 → X.getMem b = M.getMem b := fun o ho b h1 h2 => by
    rw [hdr_in ho hlt] at h1 h2; exact hs b (by omega) (by omega)
  have w : ∀ o, o + 8 ≤ 192 → X.getMem (a + BitVec.ofNat 64 o) = M.getMem (a + BitVec.ofNat 64 o) := fun o ho =>
    hs _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have s0 : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 24 → X.getMem b = M.getMem b :=
    fun b h1 h2 => hs b h1 (by omega)
  have ep : vecPtr X a = vecPtr M a := by
    simp only [vecPtr, Layouts.Vec.ptr]; exact w 8 (by omega)
  have ec : vecCap X a = vecCap M a := by
    simp only [vecCap, Layouts.Vec.cap]; exact w 0 (by omega)
  have el : vecLen X a = vecLen M a := by
    simp only [vecLen, Layouts.Vec.len]; exact w 16 (by omega)
  refine ⟨⟨vecT_keep hT hn s0, ec ▸ hc, el ▸ hl, fun i hi => ?_⟩, hB1.keep hn hk (sub 24 (by omega)),
    hB2.keep hn hk (sub 48 (by omega)), hB3.keep hn hk (sub 72 (by omega)),
    vecT_keep hP hn (sub 96 (by omega)), ⟨vecT_keep hH hn (sub 120 (by omega)), ?_⟩,
    (w 144 (by omega)).trans h144, (w 152 (by omega)).trans h152⟩
  · rw [ep]
    have hil : i < (vecLen M a).toNat := by rw [hl]; exact hi
    obtain ⟨e1, e2⟩ := elem_lt (s := 80) hT hil
    obtain ⟨t1, t2, t3⟩ := hTi i hi
    have hlo : ∀ k, k ≤ 80 → (vecPtr M a + BitVec.ofNat 64 (80 * i + k)).toNat = (vecPtr M a).toNat + 80 * i + k :=
      fun k hk' => by
        have := (env.next M).isLt
        rw [toNat_add_ofNat (by omega)]; omega
    refine ⟨vecT_keep t1 hn fun b h1 h2 => hk b (by rw [e1] at h1 h2; omega),
      (Layout.StateDerivedT.FlushesFormT.keep t2 hn hk fun b h1 h2 =>
        hk b (by rw [hlo 24 (by omega)] at h1 h2; omega)).1,
      ?_⟩
    rw [hk _ (by rw [hlo 72 (by omega)]; omega)]; exact t3
  · simp only [vecLen, Layouts.Vec.len] at hHl ⊢
    rw [show a + 120#64 + BitVec.ofNat 64 16 = a + BitVec.ofNat 64 136 from by
      rw [BitVec.add_assoc]; rfl, w 136 (by omega)]
    rw [show a + 120#64 + BitVec.ofNat 64 16 = a + BitVec.ofNat 64 136 from by
      rw [BitVec.add_assoc]; rfl] at hHl
    exact hHl

end Rv64mc.Proof.WalkT
