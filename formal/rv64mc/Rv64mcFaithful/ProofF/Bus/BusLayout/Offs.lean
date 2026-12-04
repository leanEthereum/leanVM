/-
  Rv64mcFaithful.ProofF.Bus.BusLayout.Offs

  **`bus_layout`'s `stack_offsets`** (wave B2), labels 55 to 60: `stack_offsets(&sizes)` (`StackOffsetsC`) into the
  slot at `sp`, its new buffer `O` placed after `S` in the live set; a stop only without `Room`.

  ## Main results

  * `offs`
-/

import Rv64mcFaithful.ProofF.Bus.BusLayout.Loop1

namespace Rv64mc.ProofF.Bus.BusLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending Rv64mc.ProofF.Shared.Contracts
open LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Auto (allocFacts)
open Rv64mc.GenF.Verifier.Bus.BusLayout (Link tmpl)

/-- **A plain vector's blocks are its buffer's.** -/
theorem flatten_nil {ebs : List (List Hole)} (h : ∀ k (hk : k < ebs.length), ebs[k] = []) : ebs.flatten = [] :=
  List.flatten_eq_nil_iff.2 fun l hl => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
    exact h k hk

/-- **The sizes as a slice** for `stack_offsets`. -/
theorem sizes_slice {env : EnvH} {sp ptr : Word} {fl : List Nat} {bl : List BusBlock} {M : MachineState}
    (hfl : ∀ k (h : k < fl.length), fl[k] < 2 ^ 64) (hbl : ∀ k (h : k < bl.length), bl[k].logRows < 2 ^ 64)
    (hz : SzAt M ptr fl bl (fl.length + bl.length)) (hend : ptr.toNat + 8 * (fl.length + bl.length) < 2 ^ 64)
    (hne : fl.length + bl.length ≠ 0 → ptr.toNat % 8 = 0 ∧ inWindow ptr (8 * (fl.length + bl.length)) = true ∧
      ptr.toNat + 8 * (fl.length + bl.length) ≤ env.stackLimit.toNat) :
    UsizeSliceH env sp ptr (BitVec.ofNat 64 (fl.length + bl.length)) (sizes fl bl) M := by
  unfold UsizeSliceH
  simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr]
  refine ⟨by rw [sizes_length], by rw [sizes_length]; exact hend,
    fun t ht => ⟨?_, hz t (by rw [sizes_length] at ht; exact ht) ht⟩, ?_⟩
  · rw [sizes_length] at ht
    rcases Nat.lt_or_ge t fl.length with h | h
    · rw [sizes_get_fl h]; exact hfl t h
    · have e := sizes_get_bl (fl := fl) (bl := bl) (t := t - fl.length) (by omega)
      simp only [Nat.add_sub_cancel' h] at e
      rw [e]; exact hbl _ _
  · by_cases h0 : fl.length + bl.length = 0
    · left; apply List.eq_nil_of_length_eq_zero; rw [sizes_length]; exact h0
    · obtain ⟨h1, h2, h3⟩ := hne h0
      rw [sizes_length]
      exact .inr ⟨h1, h2, .inl h3⟩

/-- **The slot lies in the stack below the saves.** -/
theorem slot_out {a sp : Word} {top sl : Nat} (h : sp.toNat ≤ a.toNat ∧ a.toNat < sp.toNat + (24 + 8))
    (hsp : sp.toNat = top - 128) (hl : sl + 128 ≤ top) : sl ≤ a.toNat ∧ a.toNat < top - 96 := by
  omega

set_option maxHeartbeats 53000 in -- one executor run over the offsets, its branches and their closing
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 55 to 60**: `stack_offsets`. -/
theorem offs {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {fl : List Nat} {bl : List BusBlock}
    (F : Fx env p i L need Q ret top rest regs m live τ fl bl) {S : Word} {bS : List Hole} {R : Reg → Word}
    {M : MachineState} (hC : C55 env live τ top ret regs m fl bl S bS R M)
    (h60 : ∀ O oc bO R M, C60 env live τ top ret regs m fl bl S bS O oc bO R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 120, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 110, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stk
  have hx2 := F.x2
  have hal := F.al
  have hlim := F.lim
  obtain ⟨-, -, -, -, ⟨-, -, hl3, -⟩, -, -, ⟨-, -, hb3⟩, -, -, hb⟩ := F.pre
  simp only [GenF.Layouts.Placement.byteSize] at hb
  obtain ⟨nS, hSO, hnS⟩ := F.hSO
  obtain ⟨hR, hMm, hB, hSz⟩ := hC
  obtain ⟨⟨g, hA, hhi⟩, -, -, hSt, hWn, -⟩ := id hMm
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hWn.winFacts
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWn
  have hlay := env.layout
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have hW' := hWn.callee (top' := top + 18446744073709551488#64) (by rw [e128]; omega)
  -- `S`'s block, for a nonempty list of sizes
  have hS : fl.length + bl.length ≠ 0 → ∃ b, bS = [b] ∧ b.addr = S.toNat ∧ 8 * (fl.length + bl.length) ≤ b.size ∧
      b ∉ live ∧ env.alloc.bottom ≤ S.toNat ∧ S.toNat + b.size ≤ env.alloc.top ∧ S.toNat % 8 = 0 := fun h0 => by
    obtain ⟨b, h1, h2, -, h4, h5, h6, h7, h8⟩ := hB.one (by omega)
    exact ⟨b, h1, h2, h4, h5, h6, h7, h8⟩
  have hSend : S.toNat + 8 * (fl.length + bl.length) < 2 ^ 64 := by
    by_cases h0 : fl.length + bl.length = 0
    · rw [h0]; have := S.isLt; omega
    · obtain ⟨b, -, -, h4, -, -, h7, -⟩ := hS h0; omega
  have hUS : UsizeSliceH env (top + 18446744073709551488#64) S (BitVec.ofNat 64 (fl.length + bl.length))
      (sizes fl bl) M :=
    sizes_slice (fun k h => (hl3 k h).1) (fun k h => (hb3 k h).1) hSz hSend fun h0 => by
      obtain ⟨b, -, -, h4, -, h6, h7, h8⟩ := hS h0
      exact ⟨h8, hWn.heap (by omega) (by omega), by omega⟩
  have hKS : KeptH env (bS ++ live) [] (top + 18446744073709551488#64) S
      (usizeBytes * (sizes fl bl).length) := fun x h1 h2 => by
    simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr, sizes_length] at h2
    obtain ⟨b, rfl, h2', h4, -, h6, h7, h8⟩ := hS (by omega)
    rintro (h | h | h | ⟨-, -, hp⟩)
    · omega
    · exact h
    · rcases f2 with f | f <;> omega
    · exact hp ⟨b, List.mem_cons_self .., by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩
  have hSl : SlotH (bS ++ live) [] (top + 18446744073709551488#64) (top + 18446744073709551488#64)
      (GenF.Layouts.Vec.byteSize + usizeBytes) := by
    simp only [GenF.Layouts.Vec.byteSize, usizeBytes, GenF.Layouts.RawVecInner.ptr]
    refine ⟨by rw [e128]; omega, hWn.stack (by rw [e128]; omega) (by rw [e128]; omega), .inl ⟨le_rfl, by omega⟩⟩
  have hap : sizes fl bl = [] ∨ (top + 18446744073709551488#64).toNat + (GenF.Layouts.Vec.byteSize + usizeBytes) ≤
      S.toNat ∨ S.toNat + usizeBytes * (sizes fl bl).length ≤ (top + 18446744073709551488#64).toNat := by
    simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr, sizes_length]
    by_cases h0 : fl.length + bl.length = 0
    · left; apply List.eq_nil_of_length_eq_zero; rw [sizes_length]; exact h0
    · obtain ⟨b, -, -, h4, -, -, h7, -⟩ := hS h0
      right; right; rw [e128]; omega
  have hHP : HeapPre env.alloc (bS ++ live) [] (τ + allocP (8 * (fl.length + bl.length))) M :=
    ⟨g, hA, by simp, hhi⟩
  have hc := hSO (sizes fl bl) (bS ++ live) [] (τ + allocP (8 * (fl.length + bl.length)))
  rv_introT hR
  rv_symTH hp stop [120] with [hL, hnS, hstk] using [hc]
  all_goals try first | exact hSl.2.2 | exact hUS.2.2.2 | exact hKS | exact hHP
  · intro k hk
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    exact hUS.2.2.1 k hk
  · intro fr st r' m' ⟨h2, hr⟩ hacc
    refine F.hstop fr st r' m' ⟨h2, stop_le hr ?_⟩ hacc
    simp only [busLayoutP, sizes_length, usizeBytes, GenF.Layouts.RawVecInner.ptr]
    omega
  -- the return
  · obtain ⟨g', lv', hA', hPR, bufs, hFB, ⟨oc, O, buf, ebs, hcap, hptr, hlen, hle, hoc, hOend, hbuf, hebl, hel, hbs⟩,
      hd, hUS'⟩ := hret1_16
    rw [flatten_nil (fun k hk => (hel k (by omega) hk).2), List.append_nil] at hbs
    subst hbs
    have hperm : lv'.Perm (bufs ++ bS ++ live) := by
      have := hFB.1; rwa [List.diff_nil, ← List.append_assoc] at this
    have hA2 := Rv64mc.ProofF.BytecodeNew.AllocAt.perm hA' hperm
    have hhi2 := hi_le_of_postRel hA.1 hhi hA'.1 hPR env.alloc_ok.2.1
    rw [sizes_length] at hhi2
    have hl96 : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
    have hsp96 : (top + 18446744073709551488#64).toNat ≤ top.toNat - 96 := by rw [e128]; omega
    have hO : ∀ a, SlotOut (GenF.Layouts.Vec.byteSize + usizeBytes) (Tactic.rf (R .x0) L.s2.hi
        (top + 18446744073709551488#64) (R .x3) (R .x4) (R .x5) (R .x6) (R .x7) (regs .x12) (regs .x10)
        (top + 18446744073709551488#64) S (BitVec.ofNat 64 (fl.length + bl.length)) (R .x13) (R .x14) (R .x15)
        (R .x16) (R .x17) S (BitVec.ofNat 64 (fl.length + bl.length)) (R .x20) (R .x21) (R .x22)
        (BitVec.ofNat 64 (fl.length + bl.length)) (R .x24) (R .x25) (R .x26) (regs .x27) (R .x28) (R .x29) (R .x30)
        (R .x31)) M a → env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 96 := fun a ha => by
      simp only [SlotOut, Tactic.rf, GenF.Layouts.Vec.byteSize, usizeBytes, GenF.Layouts.RawVecInner.ptr] at ha
      exact slot_out ha e128 hlim
    have hMm2 := Mm.call hMm F.x2 hl96 (fun b hb => List.mem_append_right _ hb) hsp96 hO hret1_14 hA2 hhi2
      hret1_15 hret1_17
    have hln : (Model.stackOffsetsRust (sizes fl bl)).1.length = fl.length + bl.length := by
      rw [Model.stackOffsetsRust_length, sizes_length]
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr,
      GenF.Layouts.Vec.len, GenF.Layouts.Vec.byteSize, BitVec.add_zero, hln] at hcap hptr hlen hd hUS' hle
    refine h60 O oc bufs _ _ ⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 ..,
      Tactic.rf_get_x19 .., Tactic.rf_get_x23 .., Tactic.rf_get_x27 ..⟩, hle, hoc, hcap, hptr, hlen, hd, hMm2, hB,
      ⟨hbuf, fun b hb => ?_⟩, fun t ht ht' => ?_, fun u hu => ?_⟩
    · have hb' : b ∈ bufs ++ bS ++ live := List.mem_append_left _ (List.mem_append_left _ hb)
      have hk := hA2.1.2.2.1.mem (List.mem_append_right _ hb')
      rw [hA2.1.1, hA2.1.2.1] at hk
      obtain ⟨-, h8, -, h1, h2⟩ := hk
      simp only [Hole.stop] at h2
      refine ⟨fun hl => ?_, h1, h2, by omega⟩
      rcases hFB.2 b hb with h | h
      · exact h (List.mem_append_right _ hl)
      · simp at h
    · have := (hUS'.2.2.1 t ht').2
      simpa only [usizeBytes, GenF.Layouts.RawVecInner.ptr] using this
    · have := (hel u hu (by omega)).1
      simpa only [GenF.Layouts.K.byteSize] using this

end Rv64mc.ProofF.Bus.BusLayout
