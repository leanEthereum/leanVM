/-
  Rv64mcFaithful.ProofF.Runtime.ConcatSlice.Entry

  **`[&[E]]::concat` up to its copy loop**: the prologue, the sum of the slices' lengths (labels 15 to 18, tested at
  the bottom: `ss ≠ []`), the capacity test (unreachable by the `Pre`'s bound), the buffer of `16 S` bytes (none for
  `S = 0`; the inlined `allocate_first_fit`, halting on `Err`), and the vector's header in the frame: the state after
  no slice (`stg0`), then `loop2`.

  ## Main results

  * `stg0`, `alloc_ok`, `loop1`, `memP_ok`, `entry`
-/

import Rv64mcFaithful.ProofF.Runtime.ConcatSlice.Loop

namespace Rv64mc.ProofF.Runtime.ConcatSlice

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters
open Rv64mc.ProofF.Layout.Concat (Saved vOf saved_keep memP)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr)
open Rv64mc.GenF.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC : Nat} {top ret : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live : List Hole} {τ : Nat} {ss : List (List E)}

/-- **The state after no slice**: the vector's header (capacity the total, the buffer `ptr`, length `0`) stored in
the frame's slots over a memory with the buffer `B` in use. -/
theorem stg0 (F : Fx env p i L needC top m0 R0 live τ ss) {M : MachineState} {g : LHeap} {lv B : List Hole}
    {ptr : Word} (hA : AllocAt env.alloc M g lv) (hhi : g.list.hi ≤ τ + allocP (eB * ss.flatten.length))
    (hf : FrameW (StepW env live top) m0 M) (hsv : Saved top ret R0 M) (hst : env.Static M)
    (hcode : M.code = m0.code) (hB : BufH ptr (eB * ss.flatten.length) B)
    (hpt : ptr.toNat + eB * ss.flatten.length < 2 ^ 64) (hp8 : ss.flatten.length = 0 ∨ ptr.toNat % 8 = 0)
    (hperm : lv.Perm (B ++ live)) (hBn : ∀ b ∈ B, b ∉ live ∧ b.stop ≤ τ + allocP (eB * ss.flatten.length)) :
    Stg env top ret R0 m0 live τ ss 0 ptr
      (((M.setMem (vOf top) (BitVec.ofNat 64 ss.flatten.length)).setMem (top + 18446744073709551536#64) ptr).setMem
        (top + 18446744073709551544#64) 0#64) g lv := by
  obtain ⟨f1, -, f3, -⟩ := Rv64mc.ProofF.Auto.allocFacts env F.win
  have hstk := F.stk
  have eV : (vOf top).toNat = top.toNat - 88 := toNat_neg rfl (by omega)
  have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := toNat_neg rfl (by omega)
  have e72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := toNat_neg rfl (by omega)
  have n1 : top + 18446744073709551544#64 ≠ vOf top := Tactic.ne_of_toNat (by omega)
  have n2 : top + 18446744073709551536#64 ≠ vOf top := Tactic.ne_of_toNat (by omega)
  have n3 : top + 18446744073709551544#64 ≠ top + 18446744073709551536#64 := Tactic.ne_of_toNat (by omega)
  have hW : ∀ a : Word, env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat →
      ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
        ¬ (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top) := fun a ha => ⟨by omega, by omega⟩
  refine ⟨?_, ?_, ?_, ⟨B, hB, hperm, hBn⟩, hpt, hp8, ⟨by simp; omega, fun k h => absurd h (by simp)⟩,
    allocAt_keep hA ((((FrameW.refl _ _).setMem (W := fun a =>
      env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem
      ⟨by omega, by omega⟩) hW, hhi,
    ((hf.setMem (StepW.stack (by omega) (by omega))).setMem (StepW.stack (by omega) (by omega))).setMem
      (StepW.stack (by omega) (by omega)),
    saved_keep (by omega) hsv fun a h1 h2 => ?_,
    EnvH.static_setMem_stack (EnvH.static_setMem_stack (EnvH.static_setMem_stack hst (by omega)) (by omega))
      (by omega),
    by simp only [MachineState.code_setMem, hcode]⟩
  · rw [MachineState.getMem_setMem_ne n1.symm, MachineState.getMem_setMem_ne n2.symm, MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne n3.symm, MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_eq]; rfl
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

/-- **No room for the buffer** where the allocator found none (the `HeapStop` side's room arithmetic). -/
theorem stop_room {M : MachineState} {g : LHeap} {S : Nat} (hA : AllocAt env.alloc M g live) (hτ : g.list.hi ≤ τ)
    (hS : S ≠ 0) (hn : galloc g (16 * S) 8 = none) : ¬ Room env.alloc τ (allocP (eB * S)) := by
  have e : allocP (eB * S) = alignSize (16 * S) := by
    unfold allocP; simp only [eB, GenF.Layouts.E.byteSize]; split
    · omega
    · rfl
  rw [e]
  exact galloc_none_not_room hA.1 hτ ⟨1, rfl⟩ hn

/-- **`n << 4` is `16 n`** as a word. -/
theorem shl4_eq {n : Nat} (h : 16 * n < 2 ^ 64) : BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) :=
  BitVec.eq_of_toNat_eq (by rw [shl4 h, BitVec.toNat_ofNat]; omega)

set_option rv_sym.heap true in
/-- **From the sum to the copy loop**: the capacity test, the buffer (none, or the inlined allocation, halting on
`Err`), the vector's header, then `loop2`. -/
theorem alloc_ok (F : Fx env p i L needC top m0 R0 live τ ss) {Q : State rvIsa → Prop} {rest : List Frame}
    (hk : Cont env p live τ ss Q ret top rest R0 m0)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (cD R0 m0) R0 m0 r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    {R : Reg → Word} {M : MachineState} {g : LHeap}
    (hA : AllocAt env.alloc M g live) (hτ : g.list.hi ≤ τ) (hf : FrameW (StepW env live top) m0 M)
    (hsv : Saved top ret R0 M) (hst : env.Static M) (hcode : M.code = m0.code)
    (h2 : R .x2 = top + 18446744073709551520#64) (h20 : R .x20 = BitVec.ofNat 64 ss.flatten.length)
    (h9 : R .x9 = R0 .x11) (h8 : R .x8 = R0 .x10) (h22 : R .x22 = BitVec.ofNat 64 ss.length <<< 4)
    (h23 : R .x23 = R0 .x23) (h24 : R .x24 = R0 .x24) (h25 : R .x25 = R0 .x25)
    (h26 : R .x26 = R0 .x26) (h27 : R .x27 = R0 .x27) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 38, ret, top⟩ :: rest, R, M⟩ := by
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
  have hl := F.arr_lt
  have hS16 := F.total_le
  have hD := F.cD_eq
  have eV : (top + 18446744073709551528#64).toNat = top.toNat - 88 := toNat_neg rfl (by omega)
  have eS : (top + 18446744073709551520#64).toNat = top.toNat - 96 := toNat_neg rfl (by omega)
  have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := toNat_neg rfl (by omega)
  have e72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := toNat_neg rfl (by omega)
  generalize hN : ss.flatten.length = N at h20 hS16 hD
  have hsh : (BitVec.ofNat 64 N <<< 4).toNat = 16 * N := shl4 (by omega)
  have hR := And.intro h2 (And.intro h20 (And.intro h9 (And.intro h8 h22)))
  rv_introT hR
  rv_symTH hp stop [146] with [hL] using [ha, hH]
  -- `S = 0`: no buffer
  · have hN0 : N = 0 := by have := congrArg BitVec.toNat hc; rw [hsh] at this; simp at this; omega
    subst hN0
    have hS := stg0 F (ptr := 8#64) (B := []) hA (by omega) hf hsv hst hcode (by rw [hN]; exact BufH.nil _)
      (by rw [hN]; decide) (.inl hN) (List.Perm.refl _) (by simp)
    rw [hN] at hS
    have hpos : 0 < ss.length := List.length_pos_iff.2 F.pre.1
    exact loop2 F hk 0 _ _ hpos ⟨⟨rfl, rfl, by rw [Tactic.rf_get_x9]; simp,
      by rw [Tactic.rf_get_x22, shl4_eq (by omega)], by rw [hN]; rfl, rfl, by rw [Tactic.rf_get_x18]; simp,
      h23, h24, h25, h26, h27⟩, hS⟩
  -- `Err`: no room
  · have hN0 : N ≠ 0 := fun h => hc_2 (by apply BitVec.eq_of_toNat_eq; rw [hsh, h]; rfl)
    have hn := AffErr.of_eq hret1_16 (w := top + 18446744073709551536#64) (by rw [e80, eV]; omega) hc
    rw [hsh] at hn
    rw [hD]
    exact stop_room hA hτ hN0 hn
  -- `Ok`: the buffer
  · have hN0 : N ≠ 0 := fun h => hc_2 (by apply BitVec.eq_of_toNat_eq; rw [hsh, h]; rfl)
    have hsl := env.stackLimit.isLt
    have s8 : (top + 18446744073709551528#64 + 8).toNat = top.toNat - 80 := by
      rw [BitVec.toNat_add, eV]; simp; omega
    have s16 : (top + 18446744073709551528#64 + 16).toNat = top.toNat - 72 := by
      rw [BitVec.toNat_add, eV]; simp; omega
    obtain ⟨q, g', hNw⟩ := AffNew.of_ne hret1_16 (w := top + 18446744073709551536#64) (by rw [e80, eV]; omega) hc
    rw [hsh] at hNw
    have hq := hNw.ptr (top + 18446744073709551528#64) rfl
    have hD' := hNw.done (top + 18446744073709551544#64) (by rw [e72, eV]; omega)
    have hP : allocP (eB * N) = alignSize (16 * N) := by
      unfold allocP; simp only [eB, GenF.Layouts.E.byteSize]; split
      · omega
      · rfl
    have hfA : FrameW (StepW env live top) m0 (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
        (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (top + 18446744073709551544#64))) := by
      refine (hf.trans hret1_14 fun a ha => ?_).setMem (StepW.static (by rw [eA]) (by rw [eA]; omega))
      rcases ha with h | rfl | rfl | rfl
      · exact h.mono (fun b hb => hb) (by rw [eS]; omega)
      · exact StepW.stack (by omega) (by omega)
      · exact StepW.stack (by rw [s8]; omega) (by rw [s8]; omega)
      · exact StepW.stack (by rw [s16]; omega) (by rw [s16]; omega)
    have hsvA : Saved top ret R0 (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
        (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (top + 18446744073709551544#64))) := by
      refine saved_keep (by omega) hsv fun a h1 h2 => ?_
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA]; omega))]
      refine hret1_14 a ?_
      rintro (h | rfl | rfl | rfl)
      · rcases h with h | h | h | h
        · rw [eS] at h; omega
        · exact h
        · omega
        · omega
      · omega
      · rw [s8] at h1; omega
      · rw [s16] at h1; omega
    have hS := stg0 F (ptr := m1.getMem (top + 18446744073709551528#64)) (B := [⟨q, alignSize (16 * N)⟩])
      hD'.mem (by rw [hN, hP]; exact hD'.top) hfA hsvA
      (EnvH.static_setMem hret1_15 (StepW.static_apart (StepW.static (lv := live) (sp := top) (by rw [eA])
        (by rw [eA]; omega))))
      (by simp only [MachineState.code_setMem, hret1_17, hcode])
      (by rw [hN]; exact .inr ⟨by simp only [eB, GenF.Layouts.E.byteSize]; omega, _, rfl, hq.symm, rfl⟩)
      (by rw [hq, hN]; have := hD'.hi; have := le_alignSize (16 * N); simp only [eB, GenF.Layouts.E.byteSize]; omega)
      (.inr (by rw [hq]; exact hD'.al8)) (List.Perm.refl _)
      (by
        simp only [List.mem_singleton]
        rintro b rfl
        refine ⟨hD'.fresh, ?_⟩
        have := hD'.mem.1.2.2.1.stop_le_hi (List.mem_cons_self ..)
        have := hD'.top
        rw [hN, hP]; omega)
    rw [hN] at hS
    have hpos : 0 < ss.length := List.length_pos_iff.2 F.pre.1
    exact loop2 F hk 0 _ _ hpos ⟨⟨rfl, rfl, by rw [Tactic.rf_get_x9]; simp,
      by rw [Tactic.rf_get_x22, shl4_eq (by omega)], by rw [hN]; rfl, rfl, by rw [Tactic.rf_get_x18]; simp,
      h23, h24, h25, h26, h27⟩, hS⟩
  -- `capacity_overflow`: ruled out by the `Pre`'s bound
  · exfalso
    apply hc
    have h1 : BitVec.ult 0#64 (BitVec.ofNat 64 N >>> 60) = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        BitVec.toNat_ofNat]
      show ¬ 0 < _
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have h2 : BitVec.ult 9223372036854775800#64 (BitVec.ofNat 64 N <<< 4) = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not, hsh]; show ¬ 9223372036854775800 < _; omega
    simp [BinOp.eval, h1, h2]

/-- **The registers at the sum's head** after `j` slices: the frame's `sp`, `sret` in `s0`, the array in `s1`, the
cursor `a0` at slice `j`'s length, the end in `a1`, the sum so far in `s4`, `16 n` in `s6`, `s7` to `s11` as at
entry. -/
def L1R (top : Word) (R0 : Reg → Word) (ss : List (List E)) (j : Nat) (R : Reg → Word) : Prop :=
  R .x2 = top + 18446744073709551520#64 ∧ R .x8 = R0 .x10 ∧ R .x9 = R0 .x11 ∧
    R .x10 = R0 .x11 + BitVec.ofNat 64 (16 * j + 8) ∧ R .x11 = R0 .x11 + 8#64 + R0 .x12 <<< 4 ∧
    R .x20 = BitVec.ofNat 64 (preLen ss j) ∧ R .x22 = R0 .x12 <<< 4 ∧ R .x23 = R0 .x23 ∧ R .x24 = R0 .x24 ∧
    R .x25 = R0 .x25 ∧ R .x26 = R0 .x26 ∧ R .x27 = R0 .x27

set_option rv_sym.heap true in
/-- **The sum of the lengths** (tested at the bottom), from its head after any `j < n` slices, then `alloc_ok`. -/
theorem loop1 (F : Fx env p i L needC top m0 R0 live τ ss) {Q : State rvIsa → Prop} {rest : List Frame}
    (hk : Cont env p live τ ss Q ret top rest R0 m0)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (cD R0 m0) R0 m0 r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    {M : MachineState} {g : LHeap}
    (hA : AllocAt env.alloc M g live) (hτ : g.list.hi ≤ τ) (hf : FrameW (StepW env live top) m0 M)
    (hsv : Saved top ret R0 M) (hst : env.Static M) (hcode : M.code = m0.code) :
    ∀ j R M', j < ss.length → (L1R top R0 ss j R ∧ M' = M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 30, ret, top⟩ :: rest, R, M'⟩ := by
  refine Auto.loopUp _ fun j R M' hj ⟨hR, hM⟩ ih => ?_
  rw [hM]
  obtain ⟨h2, h8, h9, h10, h11, h20, h22, h23, h24, h25, h26, h27⟩ := hR
  have hp := F.hp
  have hL := F.hL
  have hl := F.arr_lt
  have h12 : R0 .x12 = BitVec.ofNat 64 ss.length := F.pre.2.2.1
  have hS16 := F.total_le
  have hpk : preLen ss (j + 1) ≤ ss.flatten.length := preLen_le ss (j + 1)
  have hps : preLen ss (j + 1) = preLen ss j + ss[j].length := preLen_succ hj
  have hlen : M.getMem (R0 .x11 + BitVec.ofNat 64 (16 * j + 8)) = BitVec.ofNat 64 ss[j].length := by
    rw [F.arr_kept hf (by omega)]; exact F.len_at hj
  have hwl : inWindow (R0 .x11 + BitVec.ofNat 64 (16 * j + 8)) 8 = true := F.arr_win (c := 16 * j + 8) (by omega)
  have ha8 : (R0 .x11).toNat % 8 = 0 := F.pre.2.1
  have hal : (R0 .x11 + BitVec.ofNat 64 (16 * j + 8)).toNat % 8 = 0 := by rw [toNat_add_ofNat (by omega)]; omega
  have hsum : BitVec.ofNat 64 ss[j].length + BitVec.ofNat 64 (preLen ss j) = BitVec.ofNat 64 (preLen ss (j + 1)) := by
    rw [hps, BitVec.ofNat_add, BitVec.add_comm]
  have hx : R0 .x11 + BitVec.ofNat 64 (16 * j + 8) + 16#64 = R0 .x11 + BitVec.ofNat 64 (16 * (j + 1) + 8) := by
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, addK_addK]; congr 2
  have hend : R0 .x11 + 8#64 + R0 .x12 <<< 4 = R0 .x11 + BitVec.ofNat 64 (16 * ss.length + 8) := by
    rw [h12, shl4_eq (by omega), show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, addK_addK]; congr 2; omega
  have hiff : R0 .x11 + BitVec.ofNat 64 (16 * j + 8) + 16#64 = R0 .x11 + 8#64 + R0 .x12 <<< 4 ↔
      j + 1 = ss.length := by
    rw [hx, hend]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at this
      omega
    · intro h; rw [← h]
  have hR := And.intro h2 (And.intro h8 (And.intro h9 (And.intro h10 (And.intro h11 (And.intro h20 h22)))))
  rv_introT hR
  rv_symTH hp stop [30, 38] with [hL]
  · exact hwl
  · rw [hlen, hsum, hx]
    exact ih _ _ (by have := hiff.not.1 hc; omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h23, h24, h25, h26, h27⟩, rfl⟩
  · have e := hiff.1 hc
    rw [hlen, hsum, e, preLen_all, h12] at *
    exact alloc_ok F hk hstop hA hτ hf hsv hst hcode rfl rfl rfl rfl rfl h23 h24 h25 h26 h27

/-- **The prologue's memory**: written only in the frame, the saved registers in place (both `concat`s). -/
theorem memP_ok (hstk : env.stackLimit.toNat + 96 ≤ top.toNat) :
    FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) m0 (memP m0 top ret R0) ∧
      Saved top ret R0 (memP m0 top ret R0) := by
  have e8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := toNat_neg rfl (by omega)
  have e16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := toNat_neg rfl (by omega)
  have e24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := toNat_neg rfl (by omega)
  have e32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := toNat_neg rfl (by omega)
  have e40 : (top + 18446744073709551576#64).toNat = top.toNat - 40 := toNat_neg rfl (by omega)
  have e48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := toNat_neg rfl (by omega)
  have e56 : (top + 18446744073709551560#64).toNat = top.toNat - 56 := toNat_neg rfl (by omega)
  have e64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 := toNat_neg rfl (by omega)
  refine ⟨(((((((((FrameW.refl _ _).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem
    ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem
    ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩), ?_⟩
  unfold memP Saved
  simp (disch := (apply Tactic.ne_of_toNat; simp only [e8, e16, e24, e32, e40, e48, e56, e64]; omega)) only
    [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne, and_self]

set_option rv_sym.heap true in
/-- **`concat` from its entry**: the prologue and the sum's setup, then `loop1`. -/
theorem entry (F : Fx env p i L needC top m0 R0 live τ ss) {Q : State rvIsa → Prop} {rest : List Frame}
    (hk : Cont env p live τ ss Q ret top rest R0 m0)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (cD R0 m0) R0 m0 r' m' →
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
  have hpos : 0 < ss.length := List.length_pos_iff.2 F.pre.1
  have hR := And.intro he F.hsp
  rv_introT hR
  rv_symTH hp stop [30] with [hL]
  exact loop1 F hk hstop hA' hτ hf hsv hstM hcM 0 _ _ hpos ⟨⟨rfl, rfl, rfl, rfl, rfl, by rw [Tactic.rf_get_x20]; simp,
    rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

end Rv64mc.ProofF.Runtime.ConcatSlice
