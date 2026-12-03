/-
  Rv64mcFaithful.ProofF.Layout.SpecExtend.Start

  **The outer loop's start** (labels 31 to 36, pc 62 to 100): the index `0`, the buffer's pointer saved at `sp + 16`,
  the allocator's static in `s11`, then both loops and the exit (`loops_ok`). With the lemmas the entry needs: the
  count `n` from the multiplicative inverse of 3 (`count_eq`), and an array of `Form`s copied by a grow
  (`arr_copied`).

  ## Main results

  * `count_eq`, `arr_copied`, `start_ok`
-/

import Rv64mcFaithful.ProofF.Layout.SpecExtend.Loop
import Rv64mcFaithful.ProofF.Layout.AddScaled.Bytes

namespace Rv64mc.ProofF.Layout.SpecExtend

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Layout.AddScaled (word_of_bytes addK_addK)
open Rv64mc.GenF.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend (Link tmpl)

/-- **The count of a slice of `Form`s**: `(end - begin) / 24` as the code computes it, a shift by 3 and a product by
the inverse of 3 modulo `2^64`. -/
theorem count_eq {b e : Word} {n : Nat} (he : e.toNat = b.toNat + 24 * n) :
    (e - b) >>> 3 * 12297829382473034411#64 = BitVec.ofNat 64 n := by
  have hlt := e.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ushiftRight, BitVec.toNat_sub, Nat.shiftRight_eq_div_pow,
    show (12297829382473034411#64).toNat = 12297829382473034411 from rfl, BitVec.toNat_ofNat]
  have h1 : (2 ^ 64 - b.toNat + e.toNat) % 2 ^ 64 = 24 * n := by omega
  rw [h1, show 24 * n / 2 ^ 3 = 3 * n by omega]
  omega

/-- **An array of `Form`s copied** byte for byte to a new buffer, its elements' blocks kept, is the same array there. -/
theorem arr_copied {M M' : MachineState} {ptr q : Word} {xs : List Form} {ebs : List (List Hole)} {cap : Nat}
    (h : ArrH 24 FormAtH M ptr xs ebs) (hle : xs.length ≤ cap) (hp8 : ptr.toNat % 8 = 0) (hq8 : q.toNat % 8 = 0)
    (hpn : ptr.toNat + 24 * cap < 2 ^ 64) (hqn : q.toNat + 24 * cap < 2 ^ 64)
    (hc : Copied M M' ptr.toNat q.toNat (24 * cap))
    (hk : ∀ y, InBlocks ebs.flatten y → M'.getMem y = M.getMem y) : ArrH 24 FormAtH M' q xs ebs := by
  have hb : ∀ k, k < 24 * cap → M'.getByte (q + BitVec.ofNat 64 k) = M.getByte (ptr + BitVec.ofNat 64 k) :=
    fun k hk => by
      have e : ∀ w : Word, w.toNat + k < 2 ^ 64 → w + BitVec.ofNat 64 k = BitVec.ofNat 64 (w.toNat + k) :=
        fun w _ => by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [e q (by omega), e ptr (by omega)]
      exact hc k hk
  refine ⟨h.1, fun k hk1 hk2 => formAtH_move (h.2 k hk1 hk2) ?_ ?_ ?_ fun y hy => hk y (inBlocks_flatten hk2 hy)⟩
  · exact word_of_bytes hq8 hp8 (by omega) (by omega) (by omega) (by omega) hb
  · rw [addK_addK, addK_addK]
    exact word_of_bytes hq8 hp8 (by omega) (by omega) (by omega) (by omega) hb
  · rw [addK_addK, addK_addK]
    exact word_of_bytes hq8 hp8 (by omega) (by omega) (by omega) (by omega) hb

set_option rv_sym.heap true in
/-- **From label 31 to the loops**: with the outer state at `k = 0` but for the buffer's slot, which the code
writes here. -/
theorem start_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM needR : Nat} {top ret : Word}
    {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {fs src : List Form}
    {ebsL : List (List Hole)} {sbs : List Hole}
    (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) {Q : State rvIsa → Prop}
    {rest : List Frame}
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (specExtendP fs src (memNat m0 (R0 .x10).toNat)) R0 m0 r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live own τ
        (specExtendP fs src (memNat m (regs .x10).toNat))
        (SpecExtendPost fs src ebsL.flatten live own τ regs m r' m') m')
        (HeapW env live own FormOut) ret top R0 m0 r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (R : Reg → Word) (M : MachineState) {Cp : Nat} {Pd : Word} {bufB : List Hole} {g : LHeap} {lv : List Hole}
    (hOM : OuMem env top ret m0 R0 live own τ (reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) fs src
      ebsL sbs 0 Cp Pd bufB [] g lv (M.setMem (top + 18446744073709551456#64) Pd))
    (h2 : R .x2 = top + 18446744073709551440#64) (h9 : R .x9 = R0 .x10)
    (h19 : R .x19 = BitVec.ofNat 64 fs.length) (hPd : M.getMem (R0 .x10 + 8#64) = Pd)
    (hn : 0 < src.length) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 62, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hw := F.win
  have hA8 := F.hA
  obtain ⟨hs8, hsw⟩ := F.self_where
  have hlay := env.layout
  have htp := hw.top_le
  have hstk := F.stk
  have hx : (R0 .x10).toNat + 24 ≤ 0xc0000000 := by rcases hsw with ⟨-, h⟩ | ⟨-, h, -⟩ <;> omega
  have e8 : (R0 .x10 + 8#64).toNat = (R0 .x10).toNat + 8 := toNat_add_ofNat (k := 8) (by clear hsw hs8; omega)
  have e160 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
  have hcode : M.code = m0.code := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hOM
    simpa only [MachineState.code_setMem] using h
  have hwin : inWindow (top + 18446744073709551456#64) 8 = true :=
    hw.stack (w := 8) (by rw [e160]; omega) (by rw [e160]; omega)
  have hnc := (hw.after hcode).noCodeAt hwin (by decide)
  have hR := And.intro h2 (And.intro h9 h19)
  rv_introT hR
  rv_symTH hp stop [100] with [hL]
  · rcases hsw with ⟨h1, h2'⟩ | ⟨h1, h2', -⟩
    · exact hw.stackObj (by rw [e8]; omega) (by rw [e8]; omega)
    · exact hw.heap (by rw [e8]; omega) (by rw [e8]; omega)
  · refine loops_ok F hstop hk _ _ ⟨Cp, Pd, bufB, [], g, lv, ?_, ?_, ?_, ?_⟩ ?_ hn
    · exact Tactic.rf_get_x2 ..
    · exact Tactic.rf_get_x19 ..
    · rw [hA8]; exact Tactic.rf_get_x27 ..
    · rw [hPd]; exact hOM
    · exact Tactic.rf_get_x25 ..
end Rv64mc.ProofF.Layout.SpecExtend
