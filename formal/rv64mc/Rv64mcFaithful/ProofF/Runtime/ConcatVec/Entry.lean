/-
  Rv64mcFaithful.ProofF.Runtime.ConcatVec.Entry

  **`[Vec<E>; 2]::concat` up to its first copy**: the prologue, the two lengths and their sum, the capacity test
  (unreachable by the `Pre`'s bound), the buffer of `16 S` bytes (none for `S = 0`; the inlined `allocate_first_fit`,
  halting on `Err`), the vector's header in the frame (`stg0`), the reserve's test (never taken: the capacity is the
  total), then `copy1`.

  ## Main results

  * `alloc_ok`, `entry`
-/

import Rv64mcFaithful.ProofF.Runtime.ConcatVec.Copy

namespace Rv64mc.ProofF.Runtime.ConcatVec

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters
open Rv64mc.ProofF.Shared.Concat (Saved memP memP_ok)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr)
open Rv64mc.ProofF.Runtime (VecStg stg0 stop_room)
open Rv64mc.GenF.Alloc.Slice.SliceVecE.AsConcatE.Concat (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC : Nat} {top ret : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live : List Hole} {τ : Nat} {xs ys : List (Word × Word)}
  {bx by' : List Hole}

set_option rv_sym.heap true in
/-- **From the sum to the first copy**: the buffer (none, or the inlined allocation, halting on `Err`), the vector's
header, the reserve's test, then `copy1`. -/
theorem alloc_ok (F : Fx env p i L needC top m0 R0 live τ xs ys bx by') {Q : State rvIsa → Prop}
    {rest : List Frame} (hk : Cont env p live τ xs ys Q ret top rest R0 m0)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (allocP (concatBytes R0 m0)) R0 m0 r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    {R : Reg → Word} {M : MachineState} {g : LHeap}
    (hA : AllocAt env.alloc M g live) (hτ : g.list.hi ≤ τ) (hf : FrameW (StepW env live top) m0 M)
    (hsv : Saved top ret R0 M) (hst : env.Static M) (hcode : M.code = m0.code)
    (h2 : R .x2 = top + 18446744073709551520#64) (h10 : R .x10 = R0 .x10) (h18 : R .x18 = R0 .x11)
    (h19 : R .x19 = BitVec.ofNat 64 xs.length) (h8 : R .x8 = BitVec.ofNat 64 ys.length)
    (h20 : R .x20 = BitVec.ofNat 64 (xs.length + ys.length))
    (h13 : R .x13 = BitVec.ofNat 64 (xs.length + ys.length) <<< 4) (h23 : R .x23 = R0 .x23)
    (h24 : R .x24 = R0 .x24) (h25 : R .x25 = R0 .x25) (h26 : R .x26 = R0 .x26) (h27 : R .x27 = R0 .x27) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 46, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stk
  have hae := F.hae
  have hw := F.win
  obtain ⟨i1, i2, -⟩ := imgFacts hae
  have hA8 := F.hA
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have ha := F.haff.site hae (g := g) (lv := live) hτ eA
  have hA' := AllocAtS.intro hA
  have hH := F.hhalt
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have hwM := F.win.after hcode
  have hS16 := F.total_le
  have hD := F.cD_eq
  have h11M : M.getMem (R0 .x11 + 8#64) = m0.getMem (R0 .x11 + 8#64) := F.hdr_kept hf (c := 8) (by omega)
  have hw11 : inWindow (R0 .x11 + 8#64) 8 = true := F.hdr_win (c := 8) (by omega)
  have eV : (top + 18446744073709551528#64).toNat = top.toNat - 88 := toNat_neg rfl (by omega)
  have eS : (top + 18446744073709551520#64).toNat = top.toNat - 96 := toNat_neg rfl (by omega)
  have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := toNat_neg rfl (by omega)
  have e72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := toNat_neg rfl (by omega)
  have hsh : (BitVec.ofNat 64 (xs.length + ys.length) <<< 4).toNat = 16 * (xs.length + ys.length) := by
    rw [shl4_eq, BitVec.toNat_ofNat]; omega
  have hR := And.intro h2 (And.intro h10 (And.intro h18 (And.intro h19 (And.intro h8 (And.intro h20 h13)))))
  rv_introT hR
  rv_symTH hp stop [88, 174] with [hL] using [ha, hH]
  all_goals try first | exact hw11
  -- `S = 0`: no buffer, both vectors empty
  · have h0 : xs.length + ys.length = 0 := by
      have := congrArg BitVec.toNat hc_1; rw [hsh] at this; have e0 : (0#64 : Word).toNat = 0 := rfl; omega
    have hx0 : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy0 : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx0 hy0
    have hS := stg0 (N := 0) (τ := τ) (by omega) hw (ptr := 8#64) (B := []) hA (by omega) hf hsv hst hcode (BufH.nil _)
      (by decide) (.inl rfl) (List.Perm.refl _) (by simp)
    exact copy1 F hk hS rfl rfl rfl rfl rfl (by rw [Tactic.rf_get_x11]; exact h11M) rfl rfl h23 h24 h25 h26 h27
  -- `S = 0` and `xs` nonempty: impossible
  · exfalso
    apply hc
    have := congrArg BitVec.toNat hc_1; rw [hsh] at this; have e0 : (0#64 : Word).toNat = 0 := rfl
    rw [show xs.length = 0 by omega]
  · rw [hsh]; have : (8#64 : Word).toNat = 8 := rfl; omega
  -- `Err`: no room
  · have hN0 : xs.length + ys.length ≠ 0 := fun h => hc_1 (by apply BitVec.eq_of_toNat_eq; rw [hsh, h]; rfl)
    have hn := AffErr.of_eq hret1_16 (w := top + 18446744073709551536#64) (by rw [e80, eV]; omega) hc
    rw [hsh] at hn
    rw [hD]
    exact stop_room hA hτ hN0 hn
  -- the reserve: never taken, the capacity is the total
  · exfalso
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc
    omega
  -- `Ok`: the buffer
  · have hN0 : xs.length + ys.length ≠ 0 := fun h => hc_1 (by apply BitVec.eq_of_toNat_eq; rw [hsh, h]; rfl)
    obtain ⟨q, g', hNw⟩ := AffNew.of_ne hret1_16 (w := top + 18446744073709551536#64) (by rw [e80, eV]; omega) hc_2
    rw [hsh] at hNw
    obtain ⟨hfA, hS⟩ := VecStg.alloc (by omega) hw hae eA hf hsv hcode hret1_14 hret1_15 hret1_17 hNw hN0
    exact copy1 F hk hS rfl rfl rfl rfl rfl
      (by rw [Tactic.rf_get_x11]; exact F.hdr_kept hfA (c := 8) (by omega)) rfl rfl h23 h24 h25 h26 h27

set_option rv_sym.heap true in
/-- **`concat` from its entry**: the prologue, the two lengths, their sum and the capacity test, then `alloc_ok`. -/
theorem entry (F : Fx env p i L needC top m0 R0 live τ xs ys bx by') {Q : State rvIsa → Prop} {rest : List Frame}
    (hk : Cont env p live τ xs ys Q ret top rest R0 m0)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (allocP (concatBytes R0 m0)) R0 m0 r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (he : R0 .x1 = ret) (hst : env.Static m0) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, R0, m0⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stk
  have hw := F.win
  obtain ⟨f1, -, f3, -⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  obtain ⟨g, hA, hτ⟩ := F.hheap
  obtain ⟨hfP, hsv⟩ := memP_ok (env := env) (top := top) (m0 := m0) (ret := ret) (R0 := R0) (by omega)
  have hf : FrameW (StepW env live top) m0 (memP m0 top ret R0) :=
    hfP.mono fun a ha => StepW.stack ha.1 ha.2
  have hA' : AllocAt env.alloc (memP m0 top ret R0) g live := allocAt_keep hA hfP fun a ha => ⟨by omega, by omega⟩
  have hstM : env.Static (memP m0 top ret R0) :=
    EnvH.static_frameW hst hfP fun a ha => .inr (by have := env.layout; omega)
  have hcM : (memP m0 top ret R0).code = m0.code := by simp only [memP, MachineState.code_setMem]
  have hS16 := F.total_le
  obtain ⟨-, -, hlx, hx64, -⟩ := F.xs_at
  obtain ⟨-, -, hly, hy64, -⟩ := F.ys_at
  have h16 : (memP m0 top ret R0).getMem (R0 .x11 + 16#64) = BitVec.ofNat 64 xs.length := by
    rw [F.hdr_kept hf (c := 16) (by omega)]; exact hlx
  have h40 : (memP m0 top ret R0).getMem (R0 .x11 + 40#64) = BitVec.ofNat 64 ys.length := by
    rw [F.hdr_kept hf (c := 40) (by omega)]; exact hly
  have hw16 : inWindow (R0 .x11 + 16#64) 8 = true := F.hdr_win (c := 16) (by omega)
  have hw40 : inWindow (R0 .x11 + 40#64) 8 = true := F.hdr_win (c := 40) (by omega)
  have hsum : BitVec.ofNat 64 ys.length + BitVec.ofNat 64 xs.length = BitVec.ofNat 64 (xs.length + ys.length) := by
    rw [BitVec.ofNat_add, BitVec.add_comm]
  have hsh : (BitVec.ofNat 64 (xs.length + ys.length) <<< 4).toNat = 16 * (xs.length + ys.length) := by
    rw [shl4_eq, BitVec.toNat_ofNat]; omega
  simp only [memP] at h16 h40
  have hR := And.intro he F.hsp
  rv_introT hR
  rv_symTH hp stop [46] with [hL]
  all_goals try first | exact hw16 | exact hw40
  · exact alloc_ok F hk hstop hA' hτ hf hsv hstM hcM rfl rfl rfl (by rw [Tactic.rf_get_x19, h16])
      (by rw [Tactic.rf_get_x8, h40]) (by rw [Tactic.rf_get_x20, h40, h16, hsum])
      (by rw [Tactic.rf_get_x13, h40, h16, hsum]) rfl rfl rfl rfl rfl
  -- `capacity_overflow`: ruled out by the `Pre`'s bound
  · exfalso
    apply hc
    rw [h40, h16, hsum]
    have h1 : BitVec.ult 0#64 (BitVec.ofNat 64 (xs.length + ys.length) >>> 60) = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        BitVec.toNat_ofNat]
      show ¬ 0 < _
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have h2 : BitVec.ult 9223372036854775800#64 (BitVec.ofNat 64 (xs.length + ys.length) <<< 4) = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not, hsh]; show ¬ 9223372036854775800 < _; omega
    simp [BinOp.eval, h1, h2]

end Rv64mc.ProofF.Runtime.ConcatVec
