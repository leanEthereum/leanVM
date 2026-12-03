/-
  Rv64mcFaithful.ProofF.Layout.Concat.Entry

  **`concat`'s allocation and first call** (pc 34 to pc 106): the total's capacity test (above `isize::MAX / 24`
  calls `capacity_overflow`, which the window bound rules out), the result's buffer of `24 * N` bytes (none for
  `N = 0`, else the inlined `allocate_first_fit`, `AffSpecT.site`, halting on `Err` where there is no `Room`), the
  vector's header in the frame's slot (`stg0`), then the first `spec_extend` call (`call_ok`) and `mid1_ok`.

  ## Main results

  * `saved_keep`, `stg0`, `entry2`
-/

import Rv64mcFaithful.ProofF.Layout.Concat.Tail

namespace Rv64mc.ProofF.Layout.Concat

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr)
open Rv64mc.GenF.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS : Nat} {top ret : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live : List Hole} {τ : Nat} {ss : List (List Form)}

/-- **The saved registers kept** by a memory equal on the frame's top 64 bytes. -/
theorem saved_keep {M M' : MachineState} (hst : 96 ≤ top.toNat) (hsv : Saved top ret R0 M)
    (hk : ∀ a : Word, top.toNat - 64 ≤ a.toNat → a.toNat < top.toNat → M'.getMem a = M.getMem a) :
    Saved top ret R0 M' := by
  have e8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := toNat_neg rfl (by omega)
  have e16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := toNat_neg rfl (by omega)
  have e24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := toNat_neg rfl (by omega)
  have e32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := toNat_neg rfl (by omega)
  have e40 : (top + 18446744073709551576#64).toNat = top.toNat - 40 := toNat_neg rfl (by omega)
  have e48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := toNat_neg rfl (by omega)
  have e56 : (top + 18446744073709551560#64).toNat = top.toNat - 56 := toNat_neg rfl (by omega)
  have e64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 := toNat_neg rfl (by omega)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hsv
  exact ⟨(hk _ (by omega) (by omega)).trans s1, (hk _ (by omega) (by omega)).trans s2,
    (hk _ (by omega) (by omega)).trans s3, (hk _ (by omega) (by omega)).trans s4,
    (hk _ (by omega) (by omega)).trans s5, (hk _ (by omega) (by omega)).trans s6,
    (hk _ (by omega) (by omega)).trans s7, (hk _ (by omega) (by omega)).trans s8⟩

/-- **The state before the first call**: the vector's header (capacity the total, the buffer `ptr`, length `0`)
stored in the frame's slot over a memory with the buffer `B` in use. -/
theorem stg0 (F : Fx env p i L needS top m0 R0 live τ ss) {M : MachineState} {g : LHeap} {lv B : List Hole}
    {c ptr : Word} (hA : AllocAt env.alloc M g lv) (hhi : g.list.hi ≤ τ + spentC ss 0)
    (hf : FrameW (StepW env live top) m0 M) (hsv : Saved top ret R0 M) (hst : env.Static M)
    (hcode : M.code = m0.code) (hc : c = BitVec.ofNat 64 ss.flatten.length)
    (hB : BufH ptr (24 * ss.flatten.length) B) (hpt : ptr.toNat + 24 * ss.flatten.length < 2 ^ 64)
    (hperm : lv.Perm (B ++ live)) (hBn : ∀ b ∈ B, b ∉ live ∧ b.stop ≤ τ + spentC ss 0) :
    Stg env top ret R0 m0 live τ ss 0
      (((M.setMem (vOf top) c).setMem (top + 18446744073709551536#64) ptr).setMem
        (top + 18446744073709551544#64) 0#64) g lv := by
  obtain ⟨f1, -, f3, -⟩ := Rv64mc.ProofF.Auto.allocFacts env F.win
  have hstk := F.stk
  have hNlt := F.total_lt
  have eV : (vOf top).toNat = top.toNat - 88 := toNat_neg rfl (by omega)
  have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := toNat_neg rfl (by omega)
  have e72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := toNat_neg rfl (by omega)
  have n1 : top + 18446744073709551544#64 ≠ vOf top := Tactic.ne_of_toNat (by omega)
  have n2 : top + 18446744073709551536#64 ≠ vOf top := Tactic.ne_of_toNat (by omega)
  have n3 : top + 18446744073709551544#64 ≠ top + 18446744073709551536#64 := Tactic.ne_of_toNat (by omega)
  have hW : ∀ a : Word, env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat →
      ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
        ¬ (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top) := fun a ha => ⟨by omega, by omega⟩
  refine ⟨?_, ⟨B, ?_, hperm, hBn⟩, allocAt_keep hA ((((FrameW.refl _ _).setMem (W := fun a =>
      env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem
      ⟨by omega, by omega⟩) hW, hhi,
    ((hf.setMem (StepW.stack (by omega) (by omega))).setMem (StepW.stack (by omega) (by omega))).setMem
      (StepW.stack (by omega) (by omega)),
    saved_keep (by omega) hsv fun a h1 h2 => ?_,
    EnvH.static_setMem_stack (EnvH.static_setMem_stack (EnvH.static_setMem_stack hst (by omega)) (by omega))
      (by omega),
    by simp only [MachineState.code_setMem, hcode]⟩
  · rw [MachineState.getMem_setMem_ne n1.symm, MachineState.getMem_setMem_ne n2.symm,
      MachineState.getMem_setMem_eq, hc]
  · simp only [List.take_zero, List.flatten_nil]
    refine ⟨ss.flatten.length, ptr, B, [], ?_, ?_, ?_, Nat.zero_le _, by omega, hpt, hB, rfl,
      fun k h => absurd h (by simp), by simp⟩
    · rw [show vOf top + BitVec.ofNat 64 GenF.Layouts.Vec.cap = vOf top by simp, MachineState.getMem_setMem_ne n1.symm,
        MachineState.getMem_setMem_ne n2.symm, MachineState.getMem_setMem_eq, hc]
    · rw [show vOf top + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = top + 18446744073709551536#64 by
          rw [vOf, BitVec.add_assoc]; rfl,
        MachineState.getMem_setMem_ne n3.symm, MachineState.getMem_setMem_eq]
    · rw [show vOf top + BitVec.ofNat 64 GenF.Layouts.Vec.len = top + 18446744073709551544#64 by
          rw [vOf, BitVec.add_assoc]; rfl,
        MachineState.getMem_setMem_eq]
      rfl
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

/-- **The first slice's pointer** read through a memory that kept the slice array. -/
theorem Fx.arr0 (F : Fx env p i L needS top m0 R0 live τ ss) {M : MachineState}
    (hf : FrameW (StepW env live top) m0 M) :
    M.getMem (R0 .x11) =
      m0.getMem (R0 .x11 + BitVec.ofNat 64 (GenF.Layouts.SliceE.byteSize * 0 + GenF.Layouts.SliceE.ptr)) := by
  have h := F.arr_kept hf (c := 0) (by omega)
  rw [BitVec.add_zero] at h
  rw [show GenF.Layouts.SliceE.byteSize * 0 + GenF.Layouts.SliceE.ptr = 0 from rfl, BitVec.add_zero, h]

set_option rv_sym.heap true in
/-- **From the loads to the end**: the capacity test, the result's buffer (none, or the inlined allocation, halting
on `Err`), the vector's header, the first call, then `mid1_ok`. -/
theorem entry2 (F : Fx env p i L needS top m0 R0 live τ ss) {Q : State rvIsa → Prop} {rest : List Frame}
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ (concatP ss)
        (ConcatPost ss live [] τ regs m r' m') m') (HeapW env live [] FormOut) ret top R0 m0 r' m' →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (concatP ss) R0 m0 r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    {R : Reg → Word} {M : MachineState} {g : LHeap}
    (hA : AllocAt env.alloc M g live) (hτ : g.list.hi ≤ τ) (hf : FrameW (StepW env live top) m0 M)
    (hsv : Saved top ret R0 M) (hst : env.Static M) (hcode : M.code = m0.code)
    (h2 : R .x2 = top + 18446744073709551520#64) (h11 : R .x11 = 0x0555555555555555#64)
    (h21 : R .x21 = BitVec.ofNat 64 ss.flatten.length) (h9 : R .x9 = R0 .x11) (h10 : R .x10 = R0 .x10)
    (h18 : R .x18 = BitVec.ofNat 64 (ss.getD 2 []).length) (h19 : R .x19 = BitVec.ofNat 64 (ss.getD 1 []).length)
    (h20 : R .x20 = BitVec.ofNat 64 (ss.getD 0 []).length)
    (h23 : R .x23 = R0 .x23) (h24 : R .x24 = R0 .x24) (h25 : R .x25 = R0 .x25)
    (h26 : R .x26 = R0 .x26) (h27 : R .x27 = R0 .x27) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 34, ret, top⟩ :: rest, R, M⟩ := by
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
  have hw0 : inWindow (R0 .x11) 8 = true := by simpa using F.arr_win (c := 0) (by omega)
  have hal0 : (R0 .x11).toNat % 8 = 0 := by obtain ⟨-, -, -, ⟨h, -⟩, -⟩ := F.pre; exact h
  have h0 : 0 < ss.length := by obtain ⟨-, h, -⟩ := F.pre; omega
  have eV : (top + 18446744073709551528#64).toNat = top.toNat - 88 := toNat_neg rfl (by omega)
  have eS : (top + 18446744073709551520#64).toNat = top.toNat - 96 := toNat_neg rfl (by omega)
  have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := toNat_neg rfl (by omega)
  have e72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := toNat_neg rfl (by omega)
  generalize hN : ss.flatten.length = N at h21
  have hNlt : N < 2 ^ 29 := hN ▸ F.total_lt
  have hsh : (BitVec.ofNat 64 N <<< 4 + BitVec.ofNat 64 N <<< 3).toNat = 24 * N := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  have hR := And.intro h2 (And.intro h11 (And.intro h21 (And.intro h9 h10)))
  rv_introT hR
  rv_symTH hp stop [105] with [hL] using [ha, hH]
  · exact hw0
  -- `N = 0`: no buffer
  · have hN0 : N = 0 := by
      have := congrArg BitVec.toNat hc
      rw [hsh, BitVec.toNat_ofNat] at this
      omega
    have hS := stg0 F (c := 0#64) (ptr := 8#64) (B := []) hA (by omega) hf hsv hst hcode (by rw [hN, hN0])
      (.inl ⟨by rw [hN, hN0], rfl⟩) (by rw [hN, hN0]; decide) (List.Perm.refl _) (by simp)
    have ha0 := F.arr0 hf
    have hx : (ss.getD 0 []).length = ss[0].length := by rw [List.getD_eq_getElem _ _ h0]
    refine call_ok F (k := 0) h0 rfl hstop hS (callee_site hL.specExtend hL.s2 (Tactic.rf_get_x1 ..))
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x10 ..) (by rw [Tactic.rf_get_x11]; exact ha0)
      (by rw [Tactic.rf_get_x12, Tactic.rf_get_x11, h20, ha0, hx]; exact shl24 (F.len_lt h0) (F.slice_end h0))
      fun r' M' g' lv' hS' habi => ?_
    obtain ⟨a2, a8, a9, a18, a19, -, -, -, a23, a24, a25, a26, a27⟩ := habi
    simp only [Tactic.rf_get_x2, Tactic.rf_get_x8, Tactic.rf_get_x9, Tactic.rf_get_x18, Tactic.rf_get_x19,
      Tactic.rf_get_x23, Tactic.rf_get_x24, Tactic.rf_get_x25, Tactic.rf_get_x26, Tactic.rf_get_x27]
      at a2 a8 a9 a18 a19 a23 a24 a25 a26 a27
    exact mid1_ok F hk hstop hS' a2 a8 a9 (a18.trans h18) (a19.trans h19) (a23.trans h23) (a24.trans h24)
      (a25.trans h25) (a26.trans h26) (a27.trans h27)
  -- `Err`: no room
  · have hN0 : N ≠ 0 := fun h => hc_2 (by apply BitVec.eq_of_toNat_eq; rw [hsh, h]; rfl)
    have hn : galloc g (24 * N) 8 = none := by
      have := AffErr.of_eq hret1_16 (w := top + 18446744073709551536#64) (by rw [e80, eV]; omega) hc
      rwa [hsh] at this
    intro hr
    refine galloc_none_not_room hA.1 hτ ⟨1, rfl⟩ hn ?_
    have hb := spent_le ss 0
    rw [spentC_zero, hN] at hb
    simp only [bufCost, hN0, ↓reduceIte] at hb
    unfold Room at hr ⊢
    omega
  · exact hw0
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
    have hD := hNw.done (top + 18446744073709551544#64) (by rw [e72, eV]; omega)
    have hsp0 : spentC ss 0 = alignSize (24 * N) := by
      rw [spentC_zero, hN]; simp only [bufCost, hN0, ↓reduceIte]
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
    have hS := stg0 F (c := BitVec.ofNat 64 N) (ptr := m1.getMem (top + 18446744073709551528#64))
      (B := [⟨q, alignSize (24 * N)⟩]) hD.mem (by have := hD.top; omega) hfA hsvA
      (EnvH.static_setMem hret1_15 (StepW.static_apart (StepW.static (lv := live) (sp := top) (by rw [eA])
        (by rw [eA]; omega))))
      (by simp only [MachineState.code_setMem, hret1_17, hcode]) (by rw [hN])
      (by rw [hN]; exact .inr ⟨by omega, _, rfl, hq.symm, rfl⟩)
      (by rw [hq, hN]; have := hD.hi; have := le_alignSize (24 * N); omega) (List.Perm.refl _)
      (by
        simp only [List.mem_singleton]
        rintro b rfl
        exact ⟨hD.fresh, by have := hD.mem.1.2.2.1.stop_le_hi (List.mem_cons_self ..); have := hD.top; omega⟩)
    have ha0 := F.arr0 hfA
    have hx : (ss.getD 0 []).length = ss[0].length := by rw [List.getD_eq_getElem _ _ h0]
    refine call_ok F (k := 0) h0 rfl hstop hS (callee_site hL.specExtend hL.s2 (Tactic.rf_get_x1 ..))
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x10 ..) (by rw [Tactic.rf_get_x11]; exact ha0)
      (by rw [Tactic.rf_get_x12, Tactic.rf_get_x11, h20, ha0, hx]; exact shl24 (F.len_lt h0) (F.slice_end h0))
      fun r' M' g' lv' hS' habi => ?_
    obtain ⟨a2, a8, a9, a18, a19, -, -, -, a23, a24, a25, a26, a27⟩ := habi
    simp only [Tactic.rf_get_x2, Tactic.rf_get_x8, Tactic.rf_get_x9, Tactic.rf_get_x18, Tactic.rf_get_x19,
      Tactic.rf_get_x23, Tactic.rf_get_x24, Tactic.rf_get_x25, Tactic.rf_get_x26, Tactic.rf_get_x27]
      at a2 a8 a9 a18 a19 a23 a24 a25 a26 a27
    exact mid1_ok F hk hstop hS' a2 a8 a9 (a18.trans h18) (a19.trans h19) (a23.trans h23) (a24.trans h24)
      (a25.trans h25) (a26.trans h26) (a27.trans h27)
  -- `capacity_overflow`: ruled out
  · exfalso
    simp only [BitVec.lt_def, BitVec.toNat_ofNat] at hc
    omega

/-! ## The prologue -/

/-- **The memory after the prologue**: `ra`, `s0`, `s1`, `s2` to `s6` stored below `top`. -/
abbrev memP (m : MachineState) (top ret : Word) (R0 : Reg → Word) : MachineState :=
  (((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (R0 .x8)).setMem
    (top + 18446744073709551592#64) (R0 .x9)).setMem (top + 18446744073709551584#64) (R0 .x18)).setMem
    (top + 18446744073709551576#64) (R0 .x19)).setMem (top + 18446744073709551568#64) (R0 .x20)).setMem
    (top + 18446744073709551560#64) (R0 .x21)).setMem (top + 18446744073709551552#64) (R0 .x22)

/-- **The prologue's memory**: written only in the frame, the saved registers in place. -/
theorem Fx.memP_ok (F : Fx env p i L needS top m0 R0 live τ ss) :
    FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) m0 (memP m0 top ret R0) ∧
      Saved top ret R0 (memP m0 top ret R0) := by
  have hstk := F.stk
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

/-- **A slice's length** in the array, as the code reads it. -/
theorem Fx.len_at (F : Fx env p i L needS top m0 R0 live τ ss) {M : MachineState}
    (hf : FrameW (StepW env live top) m0 M) {k : Nat} (hk : k < ss.length) :
    M.getMem (R0 .x11 + BitVec.ofNat 64 (16 * k + 8)) = BitVec.ofNat 64 (ss.getD k []).length := by
  obtain ⟨-, h3, -, -, hall⟩ := F.pre
  rw [F.arr_kept hf (by omega), List.getD_eq_getElem _ _ hk]
  exact (hall k hk).1

/-- **The total as the code sums it**, in a word. -/
theorem Fx.total_word (F : Fx env p i L needS top m0 R0 live τ ss) :
    BitVec.ofNat 64 (ss.getD 1 []).length + BitVec.ofNat 64 (ss.getD 0 []).length +
      BitVec.ofNat 64 (ss.getD 2 []).length = BitVec.ofNat 64 ss.flatten.length := by
  obtain ⟨-, h3, -⟩ := F.pre
  have l0 := F.len_lt (k := 0) (by omega)
  have l1 := F.len_lt (k := 1) (by omega)
  have l2 := F.len_lt (k := 2) (by omega)
  obtain ⟨s0, s1, s2, rfl⟩ := List.length_eq_three.1 h3
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at l0 l1 l2
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.length_append]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

set_option rv_sym.heap true in
/-- **`concat` from its entry**: the prologue, the slices' lengths and the bound's constant loaded, the total
summed, then `entry2`. -/
theorem entryA (F : Fx env p i L needS top m0 R0 live τ ss) {Q : State rvIsa → Prop} {rest : List Frame}
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ (concatP ss)
        (ConcatPost ss live [] τ regs m r' m') m') (HeapW env live [] FormOut) ret top R0 m0 r' m' →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (concatP ss) R0 m0 r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (he : R0 .x1 = ret) (hst : env.Static m0) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, R0, m0⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stk
  have hw := F.win
  obtain ⟨f1, -, f3, -⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  obtain ⟨g, hA, hτ⟩ := F.hheap
  obtain ⟨hfP, hsv⟩ := F.memP_ok (ret := ret)
  have hf : FrameW (StepW env live top) m0 (memP m0 top ret R0) :=
    hfP.mono fun a ha => StepW.stack ha.1 ha.2
  have hA' : AllocAt env.alloc (memP m0 top ret R0) g live := allocAt_keep hA hfP fun a ha => ⟨by omega, by omega⟩
  have hstM : env.Static (memP m0 top ret R0) :=
    EnvH.static_frameW hst hfP fun a ha => .inr (by have := env.layout; omega)
  have hcM : (memP m0 top ret R0).code = m0.code := by simp only [memP, MachineState.code_setMem]
  have hd := env.static_data _ hstM _ F.hd
  have hR := And.intro he F.hsp
  rv_introT hR
  rv_symTH hp stop [34] with [hL]
  · exact F.arr_win (c := 8) (by omega)
  · exact F.arr_win (c := 24) (by omega)
  · exact F.arr_win (c := 40) (by omega)
  · exact hw.data F.hd
  · exact (hw.data_ok _ F.hd).2
  · have h3 : 2 < ss.length := by obtain ⟨-, h, -⟩ := F.pre; omega
    have l0 : (memP m0 top ret R0).getMem (R0 .x11 + 8#64) = _ := F.len_at hf (k := 0) (by omega)
    have l1 : (memP m0 top ret R0).getMem (R0 .x11 + 24#64) = _ := F.len_at hf (k := 1) (by omega)
    have l2 : (memP m0 top ret R0).getMem (R0 .x11 + 40#64) = _ := F.len_at hf (k := 2) (by omega)
    refine entry2 F hk hstop hA' hτ hf hsv hstM hcM (Tactic.rf_get_x2 ..) (by rw [Tactic.rf_get_x11]; exact hd)
      (by rw [Tactic.rf_get_x21, l0, l1, l2]; exact F.total_word) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x10 ..)
      (by rw [Tactic.rf_get_x18]; exact l2) (by rw [Tactic.rf_get_x19]; exact l1) (by rw [Tactic.rf_get_x20]; exact l0)
      (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..)
      (Tactic.rf_get_x27 ..)

end Rv64mc.ProofF.Layout.Concat
