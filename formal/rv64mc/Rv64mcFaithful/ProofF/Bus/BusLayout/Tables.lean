/-
  Rv64mcFaithful.ProofF.Bus.BusLayout.Tables

  **`bus_layout`'s tables' buffer** (wave B2), labels 111 to 136: `split_off`'s assertion (`k ≤ n`, so
  `assert_failed` is unreachable), `nb = n - k`, the inlined `allocate_first_fit` of `16 nb` bytes into `T` (`halt` on
  `Err`, ruled out where there is `Room`), or with no table the dangling `T = 8`.

  ## Main definitions

  * `C136`

  ## Main results

  * `Mm.mono`, `tables`
-/

import Rv64mcFaithful.ProofF.Bus.BusLayout.Free

namespace Rv64mc.ProofF.Bus.BusLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending Rv64mc.ProofF.Shared.Contracts
open LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocFacts)
open Rv64mc.GenF.Verifier.Bus.BusLayout (Link tmpl)

/-- **Before copying the tables' placements** (label 136): the registers; `S`, `P` and the tables' buffer `T`, owning
`bS`, `bP`, `bT`; the placements; the top within the whole peak. -/
def C136 (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (fl : List Nat) (bl : List BusBlock) (S : Word) (bS : List Hole) (P : Word) (bP : List Hole) (T : Word)
    (bT : List Hole) (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551488#64 ∧ R .x8 = BitVec.ofNat 64 fl.length ∧ R .x9 = regs .x10 ∧ R .x18 = S ∧
    R .x19 = BitVec.ofNat 64 (fl.length + bl.length) ∧ R .x20 = BitVec.ofNat 64 (16 * bl.length) ∧ R .x21 = T ∧
    R .x22 = BitVec.ofNat 64 (Model.stackOffsetsRust (sizes fl bl)).2 ∧
    R .x23 = BitVec.ofNat 64 (fl.length + bl.length) ∧ R .x24 = P ∧ R .x25 = BitVec.ofNat 64 bl.length ∧
    R .x27 = regs .x27) ∧
  Mm env live (bT ++ bP ++ bS ++ live) (τ + busLayoutP (fl.length + bl.length) fl.length) top ret regs m M ∧
  BlkOk env live S (8 * (fl.length + bl.length)) bS ∧ BlkOk env live P (16 * (fl.length + bl.length)) bP ∧
  BlkOk env (bP ++ bS ++ live) T (16 * bl.length) bT ∧ T.toNat % 8 = 0 ∧ PlAt M P fl bl (fl.length + bl.length)

/-- **`Mm` under a higher top.** -/
theorem Mm.mono {env : EnvH} {live lv : List Hole} {τ' τ'' : Nat} {top ret : Word} {regs : Reg → Word}
    {m M : MachineState} (h : Mm env live lv τ' top ret regs m M) (hle : τ' ≤ τ'') :
    Mm env live lv τ'' top ret regs m M := by
  obtain ⟨⟨g, hA, hhi⟩, hr⟩ := h
  exact ⟨⟨g, hA, hhi.trans hle⟩, hr⟩

/-- **The peak**: the placements' tops then the tables'. -/
theorem τ3_busLayoutP (τ : Nat) (fl : List Nat) (bl : List BusBlock) :
    τ3 τ fl bl + allocP (16 * bl.length) = τ + busLayoutP (fl.length + bl.length) fl.length := by
  unfold τ3 busLayoutP
  rw [Nat.add_sub_cancel_left]
  simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr, GenF.Layouts.Placement.byteSize]
  omega

set_option maxHeartbeats 69000 in -- one executor run over the allocation, its branches and their closing
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 111 to 136**: the tables' buffer. -/
theorem tables {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {fl : List Nat} {bl : List BusBlock}
    (F : Fx env p i L need Q ret top rest regs m live τ fl bl) {S : Word} {bS : List Hole} {P : Word}
    {bP : List Hole} {R : Reg → Word} {M : MachineState} (hC : C111 env live τ top ret regs m fl bl S bS P bP R M)
    (h136 : ∀ T bT R M, C136 env live τ top ret regs m fl bl S bS P bP T bT R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 272, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 222, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hstk := F.stk
  have hx2 := F.x2
  have hlim := F.lim
  have hH := F.hH
  obtain ⟨nA, hAb, hnA⟩ := F.hA
  obtain ⟨-, -, -, -, ⟨h12, -⟩, -, -, -, -, -, hb⟩ := F.pre
  simp only [GenF.Layouts.Placement.byteSize] at hb
  obtain ⟨hR, hMm, hBS, hBP, hPl⟩ := hC
  obtain ⟨⟨g, hA, hτ⟩, -, -, hSt, hWn, -⟩ := id hMm
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hWn.winFacts
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWn
  obtain ⟨i1, i2, -⟩ := imgFacts hae
  have hA8 : L.d_ALLOCATOR_3.hi + L.d_ALLOCATOR_3.lo = 0xa0002008#64 := hL.d_ALLOCATOR_3.trans F.hD.2.2.2.1
  have eA : (L.d_ALLOCATOR_3.hi + L.d_ALLOCATOR_3.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have ha := F.hF.site hae (g := g) (lv := bP ++ bS ++ live) hτ eA
  have hA' := AllocAtS.intro hA
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have e496 : (top + 18446744073709551496#64).toNat = (top + 18446744073709551488#64).toNat + 8 := by
    rw [toNat_neg (k := 120) rfl (by omega), e128]; omega
  have e504 : (top + 18446744073709551504#64).toNat = (top + 18446744073709551488#64).toNat + 16 := by
    rw [toNat_neg (k := 112) rfl (by omega), e128]; omega
  have hnb : BitVec.ofNat 64 (fl.length + bl.length) - BitVec.ofNat 64 fl.length = BitVec.ofNat 64 bl.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hnb16 : BitVec.ofNat 64 bl.length <<< 4 = BitVec.ofNat 64 (16 * bl.length) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; simp; omega
  have hnbT : (BitVec.ofNat 64 (16 * bl.length)).toNat = 16 * bl.length := by
    rw [BitVec.toNat_ofNat]; omega
  have hge : ¬ BitVec.ofNat 64 (fl.length + bl.length) < BitVec.ofNat 64 fl.length := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hne : BitVec.ofNat 64 (fl.length + bl.length) ≠ BitVec.ofNat 64 fl.length ↔ bl.length ≠ 0 := by
    constructor
    · intro h h0; exact h (by rw [h0, Nat.add_zero])
    · intro h he
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega
  rw [h12] at hR
  rv_introT hR
  rv_symTH hp stop [272] with [hL, hnA, hstk] using [ha, hH, hAb]
  -- `n < k` is false
  · exact absurd hc hge
  -- `allocate_first_fit`'s size
  · rw [hnb, hnb16, hnbT]; show _ + 8 ≤ _; omega
  -- `Err`: no room
  · intro fr st r' m' h2 hacc
    rw [hnb, hnb16, hnbT] at hret2_16
    refine F.hstop fr st r' m' ⟨h2, stop_le (galloc_none_not_room hA.1 hτ ⟨1, rfl⟩
      (AffErr.of_eq hret2_16 (w := top + 18446744073709551496#64) e496 hc)) ?_⟩ hacc
    have h0 : bl.length ≠ 0 := hne.1 hc_2
    rw [← τ3_busLayoutP, allocP_pos (by omega)]
  -- `Ok`: the tables' buffer
  · rw [hnb, hnb16, hnbT] at hret2_16
    have h0 : bl.length ≠ 0 := hne.1 hc_2
    obtain ⟨q, g', hNw⟩ := AffNew.of_ne hret2_16 (w := top + 18446744073709551496#64) e496 hc
    have hN := hNw.done (top + 18446744073709551504#64) e504
    have hq := hNw.ptr (top + 18446744073709551488#64) rfl
    have hMm' := Mm.alloc hMm hx2 hlim (fun b hb => by simp [hb]) hret2_14 hret2_15 hret2_17 eA hN
    have eτ : τ3 τ fl bl + alignSize (16 * bl.length) = τ + busLayoutP (fl.length + bl.length) fl.length := by
      rw [← τ3_busLayoutP, allocP_pos (by omega)]
    rw [eτ] at hMm'
    have hPend : P.toNat + 16 * (fl.length + bl.length) < 2 ^ 64 := by
      obtain ⟨bp, -, -, -, h3, -, -, h5, -⟩ := hBP.one (by omega); omega
    refine h136 _ [⟨q, alignSize (16 * bl.length)⟩] _ _ ⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x8 ..,
      Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., ?_, Tactic.rf_get_x21 .., Tactic.rf_get_x22 ..,
      Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., ?_, Tactic.rf_get_x27 ..⟩, hMm', hBS, hBP,
      ⟨.inr ⟨by omega, _, rfl, hq.symm, rfl⟩, fun b hb => ?_⟩, by have := hN.al8; omega,
      PlAt_keep hPl le_rfl hPend fun a h1 h2 => ?_⟩
    · rw [Tactic.rf_get_x20, hnb, hnb16]
    · rw [Tactic.rf_get_x25, hnb]
    · rcases List.mem_singleton.1 hb with rfl
      exact ⟨hN.fresh, hN.lo, hN.hi, hN.al8⟩
    · obtain ⟨bp, rfl, hbp1, -, hbp3, -, hbp4, hbp5, -⟩ := hBP.one (by omega)
      exact alloc_keep_blk hret2_14 hlim hWn eA (b := bp) (by simp) (by simp only [Hole.Mem, Hole.stop]; omega)
        (hMm.blk (by simp))
  -- `n = k`: no table
  · have h0 : bl.length = 0 := Decidable.of_not_not fun h => hne.2 h hc
    refine h136 8#64 [] _ _ ⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 ..,
      Tactic.rf_get_x19 .., ?_, Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., Tactic.rf_get_x23 ..,
      Tactic.rf_get_x24 .., ?_, Tactic.rf_get_x27 ..⟩, hMm.mono ?_, hBS, hBP,
      ⟨by rw [h0]; exact BufH.nil _, fun b hb => absurd hb (by simp)⟩, by decide, hPl⟩
    · rw [Tactic.rf_get_x20, hnb, hnb16]
    · rw [Tactic.rf_get_x25, hnb]
    · rw [← τ3_busLayoutP]; omega

end Rv64mc.ProofF.Bus.BusLayout
