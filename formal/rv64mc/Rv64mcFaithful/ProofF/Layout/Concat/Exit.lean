/-
  Rv64mcFaithful.ProofF.Layout.Concat.Exit

  **`concat`'s exit** (labels 69 to 84, pc 138 to the return): from the state after the three calls (`Stg … 3`), the
  vector's header copied from the frame's slot to the result's slot `a0`, the registers restored, the return; the
  contract's postcondition (`VecAtH.move`, `formAtH_congr`).

  ## Main results

  * `exit_post`, `exit_ok`
-/

import Rv64mcFaithful.ProofF.Layout.Concat.Defs

namespace Rv64mc.ProofF.Layout.Concat

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat (Link tmpl)
open Rv64mc.ProofF.Shared.Concat (Saved memP saved_keep)

/-- A store keeps every other word. -/
theorem getMem_setMem_nat' {M : MachineState} {a b v : Word} (h : a.toNat ≠ b.toNat) :
    (M.setMem a v).getMem b = M.getMem b :=
  MachineState.getMem_setMem_ne fun e => by rw [e] at h; exact h rfl

/-- The memory after the header's copy to `s`. -/
abbrev memX (M : MachineState) (s top : Word) : MachineState :=
  ((M.setMem s (M.getMem (top + 18446744073709551528#64))).setMem (s + 8#64)
    (M.getMem (top + 18446744073709551536#64))).setMem (s + 16#64) (M.getMem (top + 18446744073709551544#64))

/-- **The calling convention's registers on return**, from the register file's callee-saved entries. -/
theorem abiRegs_rf' {top : Word} {R0 : Reg → Word}
    {a0 a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30
      a31 : Word}
    (h8 : a8 = R0 .x8) (h9 : a9 = R0 .x9) (h18 : a18 = R0 .x18) (h19 : a19 = R0 .x19) (h20 : a20 = R0 .x20)
    (h21 : a21 = R0 .x21) (h22 : a22 = R0 .x22) (h23 : a23 = R0 .x23) (h24 : a24 = R0 .x24) (h25 : a25 = R0 .x25)
    (h26 : a26 = R0 .x26) (h27 : a27 = R0 .x27) :
    AbiRegs top R0 (Tactic.rf a0 a1 top a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23
      a24 a25 a26 a27 a28 a29 a30 a31) :=
  ⟨rfl, h8, h9, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS : Nat} {top ret : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live : List Hole} {τ : Nat} {ss : List (List Form)}

/-- **The exit's memory and heap**: the header copied to the result's slot; the contract's frame, the static data,
the saved registers, and `HeapPost` with `ConcatPost`. -/
theorem exit_post (F : Fx env p i L needS top m0 R0 live τ ss) {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : Stg env top ret R0 m0 live τ ss 3 M g lv) {r' : Reg → Word} :
    FrameW (HeapW env live [] FormOut R0 m0) m0 (memX M (R0 .x10) top) ∧ env.Static (memX M (R0 .x10) top) ∧
    Saved top ret R0 (memX M (R0 .x10) top) ∧
    HeapPost env.alloc live [] τ (concatP ss) (ConcatPost ss live [] τ R0 m0 r' (memX M (R0 .x10) top))
      (memX M (R0 .x10) top) := by
  obtain ⟨-, ⟨B, hB, hperm, hBl⟩, hA, -, hfr, hsv, hst, -⟩ := hS
  obtain ⟨-, h3, ⟨h8, hd⟩, -⟩ := F.pre
  rw [F.hsp] at hd
  simp only [GenF.Layouts.Vec.byteSize] at hd
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env F.win
  have hstk := F.stk
  have hhe := F.win.heapEnd_le
  have hlay := env.layout
  have hcan := hA.1.2.2.1
  have hlvb : ∀ b ∈ lv, env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top := fun b hb => by
    have hk := hcan.block b hb
    have := hA.1.1
    have := hA.1.2.1
    exact ⟨by omega, by omega⟩
  have hliveL : ∀ b ∈ live, b ∈ lv := fun b hb => hperm.mem_iff.2 (List.mem_append_right _ hb)
  have hBL : ∀ b ∈ B, b ∈ lv := fun b hb => hperm.mem_iff.2 (List.mem_append_left _ hb)
  generalize hs : R0 .x10 = s at *
  have hs24 : s.toNat + 24 < 2 ^ 64 := by
    rcases hd with ⟨-, h⟩ | ⟨b, hb, -, -, h⟩
    · omega
    · have := hlvb b (hliveL b hb); omega
  have e8 : (s + 8#64).toNat = s.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (s + 16#64).toNat = s.toNat + 16 := toNat_add_ofNat (by omega)
  -- where the slot lies, as numbers
  have hwhere : (top.toNat ≤ s.toNat ∧ s.toNat + 24 ≤ 0xc0000000) ∨
      (∃ b0 ∈ live, b0.addr ≤ s.toNat ∧ s.toNat + 24 ≤ b0.stop) := by
    rcases hd with h | ⟨b, hb, -, h1, h2⟩
    · exact .inl h
    · exact .inr ⟨b, hb, h1, h2⟩
  have hfar : ∀ y : Word, (y.toNat + 8 ≤ s.toNat ∨ s.toNat + 24 ≤ y.toNat) →
      (memX M s top).getMem y = M.getMem y := fun y hy => by
    unfold memX
    rw [getMem_setMem_nat' (by rw [e16]; omega), getMem_setMem_nat' (by rw [e8]; omega),
      getMem_setMem_nat' (by omega)]
  -- a word of a block in use that is not the entry's misses the slot
  have hBk : ∀ y, InBlocks B y → (memX M s top).getMem y = M.getMem y := fun y ⟨b, hb, hm⟩ => by
    have hb2 := hlvb b (hBL b hb)
    simp only [Hole.Mem, Hole.stop] at hm hb2
    unfold memX
    have hne : ∀ j, j < 24 → y.toNat ≠ s.toNat + j := fun j hj he => by
      rcases hwhere with ⟨h1, -⟩ | ⟨b0, hb0, h1, h2⟩
      · omega
      · have := hcan.eq_of_mem (List.mem_append_right _ (hBL b hb)) (List.mem_append_right _ (hliveL b0 hb0))
          (x := y.toNat) (by simp only [Hole.Mem, Hole.stop]; omega)
          (by simp only [Hole.Mem, Hole.stop] at h2 ⊢; omega)
        exact (hBl b hb).1 (this ▸ hb0)
    rw [getMem_setMem_nat' (by rw [e16]; exact (hne 16 (by omega)).symm),
      getMem_setMem_nat' (by rw [e8]; exact (hne 8 (by omega)).symm), getMem_setMem_nat' (hne 0 (by omega)).symm]
  have hout : ∀ a : Word, a = s ∨ a = s + 8#64 ∨ a = s + 16#64 → FormOut R0 m0 a := fun a ha => by
    unfold FormOut; rw [hs]; simp only [GenF.Layouts.Form.byteSize]
    rcases ha with rfl | rfl | rfl <;> omega
  have hstatic : ∀ a : Word, a = s ∨ a = s + 8#64 ∨ a = s + 16#64 →
      a.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ a.toNat := fun a ha => by
    rcases hwhere with ⟨h1, -⟩ | ⟨b0, hb0, h1, h2⟩
    · rcases ha with rfl | rfl | rfl <;> omega
    · have := hlvb b0 (hliveL b0 hb0); rcases ha with rfl | rfl | rfl <;> omega
  have hfrX : FrameW (fun a => a = s ∨ a = s + 8#64 ∨ a = s + 16#64) M (memX M s top) :=
    ((((FrameW.refl _ M).setMem (.inl rfl)).setMem (.inr (.inl rfl))).setMem (.inr (.inr rfl)))
  refine ⟨fun a ha => ?_, ?_, ?_, g, lv, ?_, ⟨fun b hb _ => hliveL b hb, fun b hb hbl => ?_⟩, B, ?_, hperm,
    fun b hb => (hBl b hb).1⟩
  · rw [hfrX a fun h => ha (Or.inr (Or.inl (hout a h)))]
    exact hfr a fun h => ha (StepW.heapW h (fun b hb _ => hb) (by rw [F.hsp]))
  · exact EnvH.static_setMem (EnvH.static_setMem (EnvH.static_setMem hst (hstatic _ (.inl rfl)))
      (hstatic _ (.inr (.inl rfl)))) (hstatic _ (.inr (.inr rfl)))
  · obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hsv
    have hk : ∀ c : Word, ∀ n, (top + c).toNat = top.toNat - n → 8 ≤ n → n ≤ 64 →
        (memX M s top).getMem (top + c) = M.getMem (top + c) := fun c n hc h1 h2 => hfar _ (by
      rw [hc]
      rcases hwhere with ⟨h1', -⟩ | ⟨b0, hb0, -, h2'⟩
      · omega
      · have := hlvb b0 (hliveL b0 hb0); omega)
    exact ⟨(hk _ 8 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans s1,
      (hk _ 16 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans s2,
      (hk _ 24 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans s3,
      (hk _ 32 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans s4,
      (hk _ 40 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans s5,
      (hk _ 48 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans s6,
      (hk _ 56 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans s7,
      (hk _ 64 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans s8⟩
  · refine allocAt_keep' hA hfrX fun a ha => ⟨?_, fun g' hg' hm => ?_⟩
    · rcases hwhere with ⟨h1, -⟩ | ⟨b0, hb0, h1, h2⟩
      · rcases ha with rfl | rfl | rfl <;> omega
      · have := hlvb b0 (hliveL b0 hb0); rcases ha with rfl | rfl | rfl <;> omega
    · rcases hwhere with ⟨h1, -⟩ | ⟨b0, hb0, h1, h2⟩
      · have hh := hcan.hole g' hg'
        have ht := hA.1.2.1
        simp only [Hole.Mem, Hole.stop] at hm hh
        rcases ha with rfl | rfl | rfl <;> omega
      · refine (hcan.hole_live hg' (hliveL b0 hb0)).not_mem hm ?_
        simp only [Hole.Mem, Hole.stop] at h2 ⊢
        rcases ha with rfl | rfl | rfl <;> omega
  · have := (hBl b (by
      rcases List.mem_append.1 (hperm.mem_iff.1 hb) with h | h
      · exact h
      · exact absurd h hbl)).2
    rw [spentC_three h3] at this
    exact this
  · -- the vector moved to the slot
    show FormsAtH _ (R0 .x10) _ _
    rw [hs, ← List.take_of_length_le (show ss.length ≤ 3 by omega)]
    have z : ∀ x : Word, x + BitVec.ofNat 64 GenF.Layouts.Vec.cap = x := fun x => BitVec.add_zero x
    refine VecAtH.move (sz := 24) (El := FormAtH) formEl_keep (by decide) hB ?_ ?_ ?_ hBk
    · rw [z, z]
      unfold memX
      rw [getMem_setMem_nat' (by rw [e16]; omega), getMem_setMem_nat' (by rw [e8]; omega),
        MachineState.getMem_setMem_eq]
    · rw [show BitVec.ofNat 64 GenF.Layouts.Vec.ptr = 8#64 from rfl,
        show vOf top + 8#64 = top + 18446744073709551536#64 by rw [BitVec.add_assoc]; rfl]
      unfold memX
      rw [getMem_setMem_nat' (by rw [e16, e8]; omega), MachineState.getMem_setMem_eq]
    · rw [show BitVec.ofNat 64 GenF.Layouts.Vec.len = 16#64 from rfl,
        show vOf top + 16#64 = top + 18446744073709551544#64 by rw [BitVec.add_assoc]; rfl]
      unfold memX
      rw [MachineState.getMem_setMem_eq]

set_option rv_sym.heap true in
/-- **The exit**: the header copied to `a0`, the registers restored, the contract's postcondition. -/
theorem exit_ok (F : Fx env p i L needS top m0 R0 live τ ss) {Q : State rvIsa → Prop} {rest : List Frame}
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ (concatP ss)
        (ConcatPost ss live [] τ regs m r' m') m') (HeapW env live [] FormOut) ret top R0 m0 r' m' →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : Stg env top ret R0 m0 live τ ss 3 M g lv) (h2 : R .x2 = top + 18446744073709551520#64)
    (h8 : R .x8 = R0 .x10) (h23 : R .x23 = R0 .x23) (h24 : R .x24 = R0 .x24) (h25 : R .x25 = R0 .x25)
    (h26 : R .x26 = R0 .x26) (h27 : R .x27 = R0 .x27) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stk
  have hcode := hS.code
  have hw := F.win
  have htp := hw.top_le
  have hhe := hw.heapEnd_le
  have hpost := fun r' => exit_post (r' := r') F hS
  obtain ⟨-, -, ⟨-, hd⟩, -⟩ := F.pre
  rw [F.hsp] at hd
  simp only [GenF.Layouts.Vec.byteSize] at hd
  have hwin : ∀ j, j ≤ 16 → inWindow (R0 .x10 + BitVec.ofNat 64 j) 8 = true := fun j hj => by
    rcases hd with ⟨h1, h3⟩ | ⟨b, hb, -, h1, h3⟩
    · have e : (R0 .x10 + BitVec.ofNat 64 j).toNat = (R0 .x10).toNat + j := toNat_add_ofNat (by omega)
      exact hw.stackObj (by rw [e]; have := hw.stackLimit_ge; omega) (by rw [e]; omega)
    · have := F.live_bound hb
      have e : (R0 .x10 + BitVec.ofNat 64 j).toNat = (R0 .x10).toNat + j := toNat_add_ofNat (by omega)
      exact hw.heap (by rw [e]; omega) (by rw [e]; omega)
  have hw0 : inWindow (R0 .x10) 8 = true := by simpa using hwin 0 (by omega)
  have hw8 : inWindow (R0 .x10 + 8#64) 8 = true := hwin 8 (by omega)
  have hw16 : inWindow (R0 .x10 + 16#64) 8 = true := hwin 16 (by omega)
  clear hwin hd
  have hR := And.intro h2 h8
  rv_introT hR
  rv_symTH hp stop [150] with [hL]
  · exact hw0
  · exact (hw.after hcode).noCodeAt hw0 (by decide)
  · exact hw8
  · exact hw.noCodeAt_of_code (by simp only [MachineState.code_setMem, hcode]) hw8 (by decide)
  · exact hw16
  · exact hw.noCodeAt_of_code (by simp only [MachineState.code_setMem, hcode]) hw16 (by decide)
  have hfr2 := (hpost fun _ => 0).1
  have hst2 := (hpost fun _ => 0).2.1
  have hsv2 := (hpost fun _ => 0).2.2.1
  have hpo2 := fun r' => (hpost r').2.2.2
  have hcd2 : (memX M (R0 .x10) top).code = m0.code := by simp only [memX, MachineState.code_setMem, hcode]
  clear hpost
  simp only [memX] at hfr2 hst2 hsv2 hpo2 hcd2
  generalize ((M.setMem (R0 .x10) (M.getMem (top + 18446744073709551528#64))).setMem (R0 .x10 + 8#64)
    (M.getMem (top + 18446744073709551536#64))).setMem (R0 .x10 + 16#64)
      (M.getMem (top + 18446744073709551544#64)) = M' at *
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩ := hsv2
  rv_symTH hp with [hL]
  · exact abiRegs_rf' w2 w3 w4 w5 w6 w7 w8 h23 h24 h25 h26 h27
  · exact hpo2 _

end Rv64mc.ProofF.Layout.Concat

/--
info: 'Rv64mc.ProofF.Layout.Concat.exit_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Concat.exit_ok
