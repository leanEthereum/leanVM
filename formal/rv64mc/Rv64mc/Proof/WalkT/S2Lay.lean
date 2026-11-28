/-
  Rv64mc.Proof.WalkT.S2Lay

  The `Layout` moved: `walk` copies `build_layout`'s result from the slot `sp + 0x2c0` to `sp + 0x200` (`memcpy` of
  its last 168 bytes, three stores of its first three words). `LayW` reads memory only at the `Layout`'s 192 bytes and
  below `NEXT` (its tables', bus blocks' and vectors' buffers), so a memory holding the same 24 words at the new
  address and agreeing below `NEXT` holds the same `Layout` there (`LayW.move`).

  ## Main results

  * `vecT_move`, `addr8`, `vecT_move_at`, `BlkW.move`, `LayW.move`
-/

import Rv64mc.Proof.WalkT.Keep

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormReprT (vecT_lt vecT_keep)
open Rv64mc.Proof.Layout.FromElemVecFormT (VecFormT VecFormT.keep_below)
open Rv64mc.Proof.Layout.TablesBaseT (TabT)

variable {env : Env} {M X : MachineState}

/-- **A vector moved**: its header's three words at `b` those at `a`, `b` in a window and aligned, `NEXT` no
    lower. -/
theorem vecT_move {a b : Word} {s : Nat} (h : VecT env M a s) (hw : InWin env b 24) (hal : b.toNat % 8 = 0)
    (h0 : X.getMem b = M.getMem a) (h8 : X.getMem (b + 8#64) = M.getMem (a + 8#64))
    (h16 : X.getMem (b + 16#64) = M.getMem (a + 16#64)) (hn : (env.next M).toNat ≤ (env.next X).toNat) :
    VecT env X b s := by
  obtain ⟨-, ⟨-, -, h3, h4⟩, h5⟩ := h
  rw [rvCapAt_eq, rvPtrAt_eq] at h3
  rw [rvCapAt_eq] at h4
  rw [vecLen_eq, vecCap_eq] at h5
  refine ⟨hw, ⟨?_, hal, ?_, ?_⟩, ?_⟩
  · unfold InWin at hw ⊢; simp only [Layouts.RawVecInner.byteSize]; omega
  · rw [rvCapAt_eq, rvPtrAt_eq, h0, h8]; exact h3.mono hn
  · rw [rvCapAt_eq, h0]; exact h4
  · rw [vecLen_eq, vecCap_eq, h0, h16]; exact h5

/-- `a + c + 8 = a + (c + 8)`, the offsets as numbers. -/
theorem addr8 {a c d : Word} : a + c + d = a + BitVec.ofNat 64 (c.toNat + d.toNat) := by
  rw [BitVec.add_assoc]; rfl

/-- A vector at the offset `c` of a 192-byte object moved, the object's words at `b` those at `a`. -/
theorem vecT_move_at {a b c : Word} {s : Nat} (hc : c.toNat + 24 ≤ 192) (hc8 : c.toNat % 8 = 0)
    (h : VecT env M (a + c) s) (hb : InWin env b 192) (hal : b.toNat % 8 = 0)
    (hwd : ∀ c : Word, c.toNat + 8 ≤ 192 → c.toNat % 8 = 0 → X.getMem (b + c) = M.getMem (a + c))
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : VecT env X (b + c) s := by
  have hlay := env.layout
  have hbl : b.toNat + 192 < 2 ^ 64 := by unfold InWin at hb; have := env.heapEnd.isLt; omega
  have e : (b + c).toNat = b.toNat + c.toNat := by rw [BitVec.toNat_add]; omega
  refine vecT_move h ?_ (by rw [e]; omega) (hwd c (by omega) hc8) ?_ ?_ hn
  · unfold InWin at hb ⊢; rw [e]; omega
  · rw [addr8, addr8 (a := a)]
    exact hwd _ (by simp; omega) (by simp; omega)
  · rw [addr8, addr8 (a := a)]
    exact hwd _ (by simp; omega) (by simp; omega)

/-- **A vector of bus blocks moved** at the offset `c` of a 192-byte object, agreeing below `NEXT`. -/
theorem BlkW.move {a b c : Word} (hc : c.toNat + 24 ≤ 192) (hc8 : c.toNat % 8 = 0) (h : BlkW env M (a + c))
    (hb : InWin env b 192) (hal : b.toNat % 8 = 0)
    (hwd : ∀ c : Word, c.toNat + 8 ≤ 192 → c.toNat % 8 = 0 → X.getMem (b + c) = M.getMem (a + c))
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ x : Word, x.toNat < (env.next M).toNat → X.getMem x = M.getMem x) : BlkW env X (b + c) := by
  obtain ⟨hv, hj⟩ := h
  have ep : vecPtr X (b + c) = vecPtr M (a + c) := by
    rw [vecPtr_eq, vecPtr_eq, addr8, addr8 (a := a)]
    exact hwd _ (by simp; omega) (by simp; omega)
  have el : vecLen X (b + c) = vecLen M (a + c) := by
    rw [vecLen_eq, vecLen_eq, addr8, addr8 (a := a)]
    exact hwd _ (by simp; omega) (by simp; omega)
  refine ⟨vecT_move_at hc hc8 hv hb hal hwd hn, fun j hjl => ?_⟩
  rw [el] at hjl
  rw [ep]
  obtain ⟨e1, e2⟩ := elem_lt (s := 48) hv hjl
  exact VecFormT.keep_below (hj j hjl) (by rw [e1]; omega) hn hk

/-- **The `Layout` moved** from `a` to `b`: its 24 words at `b` those at `a`, `b` in a window and aligned, the memory
    agreeing below `NEXT`, `NEXT` no lower. -/
theorem LayW.move {a b bc lm : Word} {nh : Nat} (h : LayW env M a bc lm nh) (hb : InWin env b 192)
    (hal : b.toNat % 8 = 0)
    (hwd : ∀ c : Word, c.toNat + 8 ≤ 192 → c.toNat % 8 = 0 → X.getMem (b + c) = M.getMem (a + c))
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ x : Word, x.toNat < (env.next M).toNat → X.getMem x = M.getMem x) : LayW env X b bc lm nh := by
  obtain ⟨⟨hT, hc, hl, hTi⟩, hB1, hB2, hB3, hP, ⟨hH, hHl⟩, h144, h152⟩ := h
  have w0 : ∀ c : Word, c.toNat + 8 ≤ 192 → c.toNat % 8 = 0 → X.getMem (b + c) = M.getMem (a + c) := hwd
  have z : ∀ x : Word, x + 0#64 = x := BitVec.add_zero
  have hT' : VecT env X b 80 := by
    have := vecT_move_at (c := 0#64) (by decide) (by decide) (by rw [z]; exact hT) hb hal hwd hn
    rwa [z] at this
  have ep : vecPtr X b = vecPtr M a := by
    rw [vecPtr_eq, vecPtr_eq]; have := w0 8#64 (by decide) (by decide); exact this
  have ec : vecCap X b = vecCap M a := by
    rw [vecCap_eq, vecCap_eq]; have := w0 0#64 (by decide) (by decide); rwa [z, z] at this
  have el : vecLen X b = vecLen M a := by
    rw [vecLen_eq, vecLen_eq]; exact w0 16#64 (by decide) (by decide)
  refine ⟨⟨hT', ec ▸ hc, el ▸ hl, fun i hi => ?_⟩, hB1.move (by decide) (by decide) hb hal hwd hn hk,
    hB2.move (by decide) (by decide) hb hal hwd hn hk, hB3.move (by decide) (by decide) hb hal hwd hn hk,
    vecT_move_at (by decide) (by decide) hP hb hal hwd hn, ⟨vecT_move_at (by decide) (by decide) hH hb hal hwd hn, ?_⟩,
    (w0 144#64 (by decide) (by decide)).trans h144, (w0 152#64 (by decide) (by decide)).trans h152⟩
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
        hk b (by rw [hlo 24 (by omega)] at h1 h2; omega)).1, ?_⟩
    rw [hk _ (by rw [hlo 72 (by omega)]; omega)]; exact t3
  · rw [vecLen_eq, BitVec.add_assoc]
    rw [vecLen_eq, BitVec.add_assoc] at hHl
    rw [w0 _ (by decide) (by decide)]; exact hHl

end Rv64mc.Proof.WalkT
