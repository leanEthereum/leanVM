/-
  Rv64mcFaithful.ProofF.Bus.BusLayout.Entry

  **`bus_layout`'s entry** (wave B2), labels 0 to 49 or 55: twelve saves; for no size the dangling `S = 8`; else the
  inlined `allocate_first_fit` of `8 n` bytes into `sp` (`AffSpecT.site`, `halt` on `Err`, ruled out where there is
  `Room`), `used` raised; the framework's sizes copied into `S` (`memcpy`, none when `k = 0`); to the first loop's
  head (`C49 0`) or, with no block, to `stack_offsets` (`C55`).

  ## Main results

  * `entry`
-/

import Rv64mcFaithful.ProofF.Bus.BusLayout.Cuts

namespace Rv64mc.ProofF.Bus.BusLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending Rv64mc.ProofF.Shared.Contracts
open LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocFacts keepA_out)
open Rv64mc.GenF.Verifier.Bus.BusLayout (Link tmpl)

/-- **The sizes' count and byte length as words**, from `Pre`'s registers. -/
theorem n_words {regs : Reg → Word} {k nb : Nat} (h12 : regs .x12 = BitVec.ofNat 64 k)
    (h14 : regs .x14 = BitVec.ofNat 64 nb) (hb : 16 * (k + nb) ≤ 2 ^ 63 - 1) :
    regs .x14 + regs .x12 = BitVec.ofNat 64 (k + nb) ∧ ((regs .x14 + regs .x12) <<< 3).toNat = 8 * (k + nb) ∧
      regs .x12 <<< 3 = BitVec.ofNat 64 (8 * k) := by
  have e : regs .x14 + regs .x12 = BitVec.ofNat 64 (k + nb) := by
    rw [h12, h14, ← BitVec.ofNat_add, Nat.add_comm]
  refine ⟨e, ?_, ?_⟩
  · rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; simp; omega
  · apply BitVec.eq_of_toNat_eq
    rw [h12, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; simp; omega

set_option maxHeartbeats 250000 in -- one executor run over the entry, its branches and their closing
set_option rv_sym.heap true in
/-- **Labels 0 to 37 or 42**: the saves, the sizes' buffer, to `C37` or `C42`. -/
theorem entry {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {fl : List Nat} {bl : List BusBlock}
    (F : Fx env p i L need Q ret top rest regs m live τ fl bl) {g : LHeap} (hA : AllocAt env.alloc m g live)
    (hτ : g.list.hi ≤ τ) (hx1 : regs .x1 = ret) (hst : env.Static m)
    (h37 : ∀ S bS R M, C37 env live τ top ret regs m fl bl S bS R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 74, ret, top⟩ :: rest, R, M⟩)
    (h42 : ∀ S bS R M, C42 env live τ top ret regs m fl bl S bS R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 84, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hx2 := F.x2
  have hstk := F.stk
  have hw := F.win
  obtain ⟨-, -, -, -, ⟨h12, -⟩, -, h14, -, -, -, hb⟩ := F.pre
  simp only [GenF.Layouts.Placement.byteSize] at hb
  obtain ⟨hn, hn8, hk8⟩ := n_words h12 h14 hb
  obtain ⟨nM, hM, hnM⟩ := F.hM
  obtain ⟨i1, i2, -⟩ := imgFacts hae
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans F.hD.1
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have ha := F.hF.site hae (g := g) (lv := live) hτ eA
  have hA' := AllocAtS.intro hA
  have hH := F.hH
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hw
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  have hM0 := Mm.mem0 (ret := ret) hA hτ hx2 (by omega) hst hw
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have hnlt : fl.length + bl.length < 2 ^ 64 := by omega
  have e496 : (top + 18446744073709551496#64).toNat = (top + 18446744073709551488#64).toNat + 8 := by
    rw [toNat_neg (k := 120) rfl (by omega), e128]; omega
  have e504 : (top + 18446744073709551504#64).toNat = (top + 18446744073709551488#64).toNat + 16 := by
    rw [toNat_neg (k := 112) rfl (by omega), e128]; omega
  have hR := And.intro hx1 hx2
  rv_introT hR
  rv_symTH hp stop [74, 84] with [hL, hnM, hstk] using [ha, hH, hM]
  -- no size: `k ≠ 0` is impossible
  · exfalso
    rw [hn] at hc_1
    have h0 : fl.length + bl.length = 0 := by
      have := congrArg BitVec.toNat hc_1
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnlt] at this
    exact hc (by rw [h12]; simp [show fl.length = 0 by omega])
  -- no size: the dangling `S = 8`
  · have h0 : fl.length + bl.length = 0 := by
      have := congrArg BitVec.toNat hc_1
      rwa [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnlt] at this
    refine h42 8#64 [] _ _ ⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 ..,
      Tactic.rf_get_x19 ..,
      Tactic.rf_get_x20 .., Tactic.rf_get_x21 .., (Tactic.rf_get_x22 ..).trans hk8, (Tactic.rf_get_x23 ..).trans hn,
      Tactic.rf_get_x27 ..⟩, ?_, ⟨by rw [h0]; exact BufH.nil _, fun b hb => absurd hb (by simp)⟩,
      fun t ht _ => absurd ht (by omega)⟩
    rw [h0]
    exact hM0
  -- `allocate_first_fit`'s size
  · rw [hn8]; show _ + 8 ≤ _; omega
  -- `Err`: no room
  · intro fr st r' m' h2 hacc
    refine F.hstop fr st r' m' ⟨h2, stop_le (galloc_none_not_room hA.1 hτ ⟨1, rfl⟩
      (AffErr.of_eq hret1_16 (w := top + 18446744073709551496#64) e496
        ‹MachineState.getMem m1 (top + 18446744073709551496#64) = 0#64›)) ?_⟩ hacc
    have hn0 : fl.length + bl.length ≠ 0 := fun h0 => hc_1 (by rw [hn, h0])
    rw [hn8]
    exact Nat.add_le_add_left (alignSize_le_busLayoutP hn0) _
  -- `Ok`: the block
  all_goals
    obtain ⟨q, g', hNw⟩ := AffNew.of_ne hret1_16 (w := top + 18446744073709551496#64)
      e496 ‹¬MachineState.getMem m1 (top + 18446744073709551496#64) = 0#64›
    have hN := hNw.done (top + 18446744073709551504#64) e504
    have hq := hNw.ptr (top + 18446744073709551488#64) rfl
    rw [hn8] at hN
    have hMm := Mm.alloc hM0 hx2 hlim (fun b hb => hb) hret1_14 hret1_15 hret1_17 eA hN
    have hn0 : fl.length + bl.length ≠ 0 := fun h0 => hc_1 (by rw [hn, h0])
    have hP : allocP (8 * (fl.length + bl.length)) = alignSize (8 * (fl.length + bl.length)) :=
      allocP_pos (by omega)
    rw [show τ + alignSize (8 * (fl.length + bl.length)) = τ + allocP (8 * (fl.length + bl.length)) by
      rw [hP]] at hMm
    have hB : BlkOk env live (m1.getMem (top + 18446744073709551488#64)) (8 * (fl.length + bl.length))
        [⟨q, alignSize (8 * (fl.length + bl.length))⟩] :=
      ⟨.inr ⟨by omega, _, rfl, hq.symm, rfl⟩, fun b hb => by
        rcases List.mem_singleton.1 hb with rfl
        exact ⟨hN.fresh, hN.lo, hN.hi, hN.al8⟩⟩
  -- `k = 0`: nothing to copy
  · refine h42 _ _ _ _ ⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 ..,
      Tactic.rf_get_x19 ..,
      Tactic.rf_get_x20 .., Tactic.rf_get_x21 .., (Tactic.rf_get_x22 ..).trans hk8, (Tactic.rf_get_x23 ..).trans hn,
      Tactic.rf_get_x27 ..⟩, hMm, hB, fun t ht _ => absurd ht (by
        have := congrArg BitVec.toNat hc; rw [h12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        rw [BitVec.toNat_zero] at this; omega)⟩
  -- `k > 0`: to the copy
  · refine h37 _ _ _ _ ⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 ..,
      Tactic.rf_get_x19 ..,
      Tactic.rf_get_x20 .., Tactic.rf_get_x21 .., (Tactic.rf_get_x22 ..).trans hk8, (Tactic.rf_get_x23 ..).trans hn,
      Tactic.rf_get_x27 ..⟩, ?_, hMm, hB⟩
    rcases Nat.eq_zero_or_pos fl.length with h0 | h0
    · exact absurd (by rw [h12, h0]) hc
    · exact h0

end Rv64mc.ProofF.Bus.BusLayout
