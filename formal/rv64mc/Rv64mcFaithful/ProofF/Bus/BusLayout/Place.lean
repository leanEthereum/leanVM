/-
  Rv64mcFaithful.ProofF.Bus.BusLayout.Place

  **`bus_layout`'s placements' buffer** (wave B2), labels 60 to 91, 100 or 111: the offsets' length read back
  (`min(n, len)`, both `n`), `capacity_overflow` ruled out (`n < 2^59`), the inlined `allocate_first_fit` of `16 n`
  bytes into `P` (`halt` on `Err`, ruled out where there is `Room`); with no size the dangling `P = 8`, to free the
  offsets' buffer or past it.

  ## Main results

  * `alloc_keep_blk`: an allocation keeps the blocks in use.
  * `place`
-/

import Rv64mcFaithful.ProofF.Bus.BusLayout.Offs

namespace Rv64mc.ProofF.Bus.BusLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending Rv64mc.ProofF.Shared.Contracts
open LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocFacts)
open Rv64mc.GenF.Verifier.Bus.BusLayout (Link tmpl)

/-- **An allocation at the slot `top - 128` keeps the words of the blocks in use.** -/
theorem alloc_keep_blk {env : EnvH} {lv : List Hole} {top A v a : Word} {M0 m1 : MachineState} {b : Hole}
    (hf : ∀ a, ¬ (StepW env lv (top + 18446744073709551488#64) a ∨ a = top + 18446744073709551488#64 ∨
      a = top + 18446744073709551488#64 + 8 ∨ a = top + 18446744073709551488#64 + 16) →
      m1.getMem a = M0.getMem a)
    (hlim : env.stackLimit.toNat + 128 ≤ top.toNat) (hw : WindowsH env top M0) (hA : A.toNat = env.alloc.heap)
    (hb : b ∈ lv) (hm : b.Mem a.toNat) (hbb : env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top) :
    (m1.setMem A v).getMem a = M0.getMem a := by
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hw
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hw.winFacts
  have hm' := hm
  simp only [Hole.Mem, Hole.stop] at hm'
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have hsl : ∀ c : Word, c.toNat < 24 → a ≠ top + 18446744073709551488#64 + c := fun c hc he => by
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_add, e128] at this; omega
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rcases f2 with h | h <;> omega))]
  refine hf a ?_
  rintro (h | h | h | h)
  · rcases h with ⟨h1, -⟩ | h | ⟨h1, h2⟩ | ⟨-, -, hp⟩
    · omega
    · exact h
    · rcases f2 with h | h <;> omega
    · exact hp ⟨b, hb, by simp, hm⟩
  · have := congrArg BitVec.toNat h; rw [e128] at this; omega
  · exact hsl 8 (by decide) h
  · exact hsl 16 (by decide) h

set_option maxHeartbeats 81000 in -- one executor run over the allocation, its branches and their closing
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 60 to 91, 100 or 111**: the placements' buffer. -/
theorem place {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {fl : List Nat} {bl : List BusBlock}
    (F : Fx env p i L need Q ret top rest regs m live τ fl bl) {S : Word} {bS : List Hole} {O : Word} {oc : Nat}
    {bO : List Hole} {R : Reg → Word} {M : MachineState} (hC : C60 env live τ top ret regs m fl bl S bS O oc bO R M)
    (h91 : ∀ P bP R M, C91 env live τ top ret regs m fl bl S bS O oc bO P bP 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 182, ret, top⟩ :: rest, R, M⟩)
    (h100 : ∀ P bP R M, C100 env live τ top ret regs m fl bl S bS O oc bO P bP R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩)
    (h111 : ∀ P bP R M, C111 env live τ top ret regs m fl bl S bS P bP R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 222, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 120, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hstk := F.stk
  have hx2 := F.x2
  have hlim := F.lim
  have hH := F.hH
  have hCO := F.hC
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hb⟩ := F.pre
  simp only [GenF.Layouts.Placement.byteSize] at hb
  obtain ⟨hR, hno, hoc, h0, h8, h16, h24, hMm, hBS, hBO, hSz, hOff⟩ := hC
  obtain ⟨⟨g, hA, hτ⟩, -, -, hSt, hWn, -⟩ := id hMm
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hWn.winFacts
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWn
  obtain ⟨i1, i2, -⟩ := imgFacts hae
  have hA8 : L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo = 0xa0002008#64 := hL.d_ALLOCATOR_1.trans F.hD.2.1
  have eA : (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have ha := F.hF.site hae (g := g) (lv := bO ++ bS ++ live) hτ eA
  have hA' := AllocAtS.intro hA
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have e496 : (top + 18446744073709551496#64).toNat = (top + 18446744073709551488#64).toNat + 8 := by
    rw [toNat_neg (k := 120) rfl (by omega), e128]; omega
  have e504 : (top + 18446744073709551504#64).toNat = (top + 18446744073709551488#64).toNat + 16 := by
    rw [toNat_neg (k := 112) rfl (by omega), e128]; omega
  have hn59 : BitVec.ofNat 64 (fl.length + bl.length) >>> 59 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
    simp only [BitVec.toNat_ofNat]; omega
  have hn16 : (BitVec.ofNat 64 (fl.length + bl.length) <<< 4).toNat = 16 * (fl.length + bl.length) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; simp; omega
  have h496 : M.getMem (top + 18446744073709551496#64) = O := by rw [← h8, BitVec.add_assoc]; rfl
  have h504 : M.getMem (top + 18446744073709551504#64) = BitVec.ofNat 64 (fl.length + bl.length) := by
    rw [← h16, BitVec.add_assoc]; rfl
  have h512 : M.getMem (top + 18446744073709551512#64) = BitVec.ofNat 64 (Model.stackOffsetsRust (sizes fl bl)).2 := by
    rw [← h24, BitVec.add_assoc]; rfl
  have e0 : ∀ x, x < 2 ^ 64 → BitVec.ofNat 64 x = 0#64 → x = 0 := fun x hx h => by
    have := congrArg BitVec.toNat h; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
  have hτ0 : fl.length + bl.length = 0 → τ3 τ fl bl = τ + allocP (8 * (fl.length + bl.length)) +
      stackOffsetsP (fl.length + bl.length) := fun h => by
    simp only [τ3]; rw [show allocP (16 * (fl.length + bl.length)) = 0 by rw [h]; rfl, Nat.add_zero]
  rv_introT hR
  rv_symTH hp stop [182, 200, 222] with [hL, hstk] using [ha, hH, hCO]
  -- `n < len` is false
  iterate 6 (· exfalso; rw [h504] at hc_1; exact BitVec.lt_irrefl _ hc_1)
  -- no size, offsets to free
  · rw [h504] at hc_3
    have hn0 := e0 _ (by omega) hc_3
    have hoc0 : oc ≠ 0 := fun h => hc (by rw [h0, h])
    refine h100 8#64 [] _ _ ⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 ..,
      ?_, ?_, ?_, Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., ?_, Tactic.rf_get_x27 ..⟩, hoc0, hoc, ?_, hBS, hBO,
      ⟨by rw [hn0]; exact BufH.nil _, fun b hb => absurd hb (by simp)⟩, fun u hu => absurd hu (by omega)⟩
    · rw [Tactic.rf_get_x19, h504]
    · rw [Tactic.rf_get_x20, h496]
    · rw [Tactic.rf_get_x22, h512]
    · rw [Tactic.rf_get_x25, h0]
    · rw [hτ0 hn0]; exact hMm
  -- no size, no offsets' buffer
  · rw [h504] at hc_3
    have hn0 := e0 _ (by omega) hc_3
    have hoc0 : oc = 0 := e0 _ hoc (by rw [← h0]; exact hc)
    obtain ⟨⟨-, rfl⟩ | ⟨h, -⟩, -⟩ := hBO
    · refine h111 8#64 [] _ _ ⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 ..,
        ?_, ?_, Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x27 ..⟩, ?_, hBS,
        ⟨by rw [hn0]; exact BufH.nil _, fun b hb => absurd hb (by simp)⟩, fun u hu => absurd hu (by omega)⟩
      · rw [Tactic.rf_get_x19, h504]
      · rw [Tactic.rf_get_x22, h512]
      · rw [hτ0 hn0]; exact hMm
    · omega
  -- `allocate_first_fit`'s size
  · rw [h504, hn16]; show _ + 8 ≤ _; omega
  -- `Err`: no room
  · intro fr st r' m' h2 hacc
    rw [h504] at hc_3 hret4_16
    rw [hn16] at hret4_16
    refine F.hstop fr st r' m' ⟨h2, stop_le (galloc_none_not_room hA.1 hτ ⟨1, rfl⟩
      (AffErr.of_eq hret4_16 (w := top + 18446744073709551496#64) e496 hc)) ?_⟩ hacc
    have hn0 : fl.length + bl.length ≠ 0 := fun h => hc_3 (by rw [h])
    have e1 : allocP (GenF.Layouts.Placement.byteSize * (fl.length + bl.length)) =
        alignSize (16 * (fl.length + bl.length)) := allocP_pos (by simp only [GenF.Layouts.Placement.byteSize]; omega)
    unfold busLayoutP
    simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr] at e1 ⊢
    omega
  -- `Ok`: the placements' buffer, to the loop
  · rw [h504] at hc_3 hret4_16
    rw [hn16] at hret4_16
    have hn0 : fl.length + bl.length ≠ 0 := fun h => hc_3 (by rw [h])
    obtain ⟨q, g', hNw⟩ := AffNew.of_ne hret4_16 (w := top + 18446744073709551496#64) e496 hc
    have hN := hNw.done (top + 18446744073709551504#64) e504
    have hq := hNw.ptr (top + 18446744073709551488#64) rfl
    have hMm' := Mm.alloc hMm hx2 hlim (fun b hb => List.mem_append_right _ hb) hret4_14 hret4_15 hret4_17 eA hN
    have eτ : τ + allocP (8 * (fl.length + bl.length)) + stackOffsetsP (fl.length + bl.length) +
        alignSize (16 * (fl.length + bl.length)) = τ3 τ fl bl := by
      simp only [τ3]; rw [allocP_pos (x := 16 * (fl.length + bl.length)) (by omega)]
    rw [eτ] at hMm'
    have hkeep : ∀ (b : Hole) (a : Word), b ∈ bO ++ bS ++ live → b.Mem a.toNat →
        (m4.setMem (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo) (m4.getMem (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo) +
          m4.getMem (top + 18446744073709551504#64))).getMem a = M.getMem a := fun b a hb hm =>
      alloc_keep_blk hret4_14 hlim hWn eA hb hm (hMm.blk hb)
    obtain ⟨bs, rfl, hbs1, -, hbs2, -, -, hbs3, -⟩ := hBS.one (by omega)
    obtain ⟨bo, rfl, hbo1, -, hbo2, -, -, hbo3, -⟩ := hBO.one (by omega)
    refine h91 _ [⟨q, alignSize (16 * (fl.length + bl.length))⟩] _ _ ⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x8 ..,
      Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., ?_, ?_, ?_, Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., ?_, ?_, ?_,
      ?_, ?_, Tactic.rf_get_x27 ..⟩, by omega, hno, hoc, hMm', hBS, hBO, ⟨.inr ⟨by omega, _, rfl, hq.symm, rfl⟩,
      fun b hb => ?_⟩, fun t ht ht' => ?_, fun u hu => ?_, fun u hu => absurd hu (by omega)⟩
    · rw [Tactic.rf_get_x19, h504]
    · rw [Tactic.rf_get_x20, h496]
    · rw [Tactic.rf_get_x22, h512]
    · rw [Tactic.rf_get_x25, h0]
    · rw [Tactic.rf_get_x10]
    · rw [Tactic.rf_get_x11]; simp
    · rw [Tactic.rf_get_x12, h496]; simp
    · have e : (8#64 : Word) + BitVec.ofNat 64 (fl.length + bl.length) <<< 4 =
          BitVec.ofNat 64 (16 * (fl.length + bl.length) + 8) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, hn16]; simp only [BitVec.toNat_ofNat]; omega
      rw [Tactic.rf_get_x21, h504, BitVec.add_assoc, e]
    · rcases List.mem_singleton.1 hb with rfl
      exact ⟨fun h => hN.fresh (List.mem_append_right _ h), hN.lo, hN.hi, hN.al8⟩
    · have ea : (S + BitVec.ofNat 64 (8 * t)).toNat = S.toNat + 8 * t := toNat_add_lt (by omega)
      rw [hkeep bs _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
        (by simp only [Hole.Mem, Hole.stop]; omega)]
      exact hSz t ht ht'
    · have hu' : u < fl.length + bl.length := by
        rw [Model.stackOffsetsRust_length, sizes_length] at hu; exact hu
      have ea : (O + BitVec.ofNat 64 (8 * u)).toNat = O.toNat + 8 * u := toNat_add_lt (by omega)
      rw [hkeep bo _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _)))
        (by simp only [Hole.Mem, Hole.stop]; omega)]
      exact hOff u hu
  · intro fr st r' m' _ _
    rw [h504] at hc
    exact absurd hn59 hc

end Rv64mc.ProofF.Bus.BusLayout
