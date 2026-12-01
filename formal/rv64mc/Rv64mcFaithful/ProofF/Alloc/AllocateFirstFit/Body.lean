/-
  Rv64mcFaithful.ProofF.Alloc.AllocateFirstFit.Body

  `allocate_first_fit`'s loop body, from its head (label 23, program counter 47) with `Inv`: the current hole's size
  read and compared with the aligned size, its alignment checked (an 8-aligned hole is aligned for any alignment
  dividing 8: `align_and`), and the fit decided; a hole that `splitHole` rejects leads to the next hole (the head
  again, one hole fewer after the current one) or, after the last, to `Err`; one it accepts to the exact fit
  (`exactT`) or the split (`splitT`).

  ## Main results

  * `splitHole_none`, `step47`, `stepErr`, `body`
-/

import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFit.Err
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFit.Exact
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFit.Split

namespace Rv64mc.ProofF.Alloc.AllocateFirstFit

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.GenF.LinkedListAllocator.Hole.HoleList.AllocateFirstFit (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {hs : List Hole} {regs : Reg → Word}
  {m : MachineState} {top Sw ret : Word} {Q : State rvIsa → Prop} {rest : List Frame}

/-- `splitHole` rejects an aligned hole smaller than the size, or larger by less than a header. -/
theorem splitHole_none {S al : Nat} {c : Hole} (ha : c.addr % al = 0) (h8 : c.addr % 8 = 0) (hS : S % 8 = 0)
    (h : c.size < S ∨ (c.size ≠ S ∧ c.size < S + 16)) : splitHole c S al = none := by
  rw [splitHole_aligned ha h8 hS, Hole.stop]
  split_ifs <;> first | rfl | omega

/-- **The next hole**: past a rejected hole with a successor, the invariant at the head with one hole fewer. -/
theorem step47 {k : Nat} {R : Reg → Word} (hC : Ctx env hs regs m top Sw)
    (ih : ∀ k' R' M', k' < k → Inv hs regs m ret top Sw k' R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 47, ret, top⟩ :: rest, R', M'⟩)
    {pre after : List Hole} {c : Hole} (heq : hs = pre ++ c :: after) (hlen : after.length = k)
    (hseg : Seg (memNat m) ((regs .x11).toNat + 8) pre ((R .x11).toNat + 8))
    (hcur : HolesAt (memNat m) 0 8 ((R .x11).toNat + 8) (c :: after)) (hcw : (R .x16).toNat = c.addr)
    (hff : firstFit pre Sw.toNat (regs .x12).toNat = none) (hsp : splitHole c Sw.toNat (regs .x12).toNat = none)
    (hnz : ¬ m.getMem (R .x16 + 8#64) = 0#64) {R' : Reg → Word}
    (hR : AbiRegs top regs R' ∧ R' .x1 = ret ∧ R' .x10 = regs .x10 ∧ R' .x13 = Sw ∧ R' .x14 = 8#64 ∧
      R' .x15 = regs .x12 ∧ R' .x17 = regs .x12 + 18446744073709551615#64 ∧ R' .x5 = 0#64 - regs .x12 ∧
      R' .x11 = R .x16 ∧ R' .x16 = m.getMem (R .x16 + 8#64)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 47, ret, top⟩ :: rest, R', m⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hR
  have hc0 := hC.hole (g := c) (by rw [heq]; simp)
  obtain ⟨-, -, n3, -⟩ := hC.nums
  have hnx := holesAt_head hcur.2.2
  rw [← hcw, ← toNat_add_ofNat (a := R .x16) (k := 8) (by omega), memNat_word] at hnx
  cases after with
  | nil => exact absurd (BitVec.eq_of_toNat_eq (by simpa using hnx)) hnz
  | cons c' after' =>
    refine ih after'.length R' m (by simp [← hlen]) ⟨rfl, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, pre ++ [c], c', after',
      by rw [heq]; simp, rfl, ?_, ?_, ?_, firstFit_snoc hff hsp⟩
    · rw [h9, hcw]
      exact seg_snoc hseg hcur.1 (by simpa using hcur.2.1)
    · rw [h9, hcw]; exact hcur.2.2
    · rw [h10]; simpa using hnx

/-- **`Err` after the last hole**, every hole rejected. -/
theorem stepErr (hp : p[i]? = some (tmpl L)) {R : Reg → Word} (hC : Ctx env hs regs m top Sw)
    (hk : ∀ r' m', HoldsTH.post env (AffPost hs) (AffW hs) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {pre after : List Hole} {c : Hole} (heq : hs = pre ++ c :: after)
    (hcur : HolesAt (memNat m) 0 8 ((R .x11).toNat + 8) (c :: after)) (hcw : (R .x16).toNat = c.addr)
    (hff : firstFit pre Sw.toNat (regs .x12).toNat = none) (hsp : splitHole c Sw.toNat (regs .x12).toNat = none)
    (hz : m.getMem (R .x16 + 8#64) = 0#64) {R' : Reg → Word}
    (hR : AbiRegs top regs R' ∧ R' .x1 = ret ∧ R' .x10 = regs .x10 ∧ R' .x14 = 8#64) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 128, ret, top⟩ :: rest, R', m⟩ := by
  have hc0 := hC.hole (g := c) (by rw [heq]; simp)
  obtain ⟨-, -, n3, -⟩ := hC.nums
  have hnx := holesAt_head hcur.2.2
  rw [← hcw, ← toNat_add_ofNat (a := R .x16) (k := 8) (by omega), memNat_word] at hnx
  cases after with
  | nil =>
    refine errT hp hC hk ?_ hR
    rw [← hC.size, heq, firstFit_append hff]
    simp [firstFit, hsp]
  | cons c' after' =>
    have := hC.hole (g := c') (by rw [heq]; simp)
    have := hC.nums.2.1
    rw [show BitVec.ofNat 64 8 = 8#64 from rfl, hz] at hnx
    simp at hnx; omega

set_option rv_sym.heap true in
/-- **The loop body**, from the head with `Inv`, given the head with fewer holes left. -/
theorem body (hp : p[i]? = some (tmpl L)) (hC : Ctx env hs regs m top Sw)
    (hk : ∀ r' m', HoldsTH.post env (AffPost hs) (AffW hs) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (k : Nat) (R : Reg → Word) (M : MachineState) (hI : Inv hs regs m ret top Sw k R M)
    (ih : ∀ k' R' M', k' < k → Inv hs regs m ret top Sw k' R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 47, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 47, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hMm, hR, pre, c, after, heq, hlen, hseg, hcur, hcw, hff⟩ := hI
  rw [hMm]; clear hMm
  obtain ⟨n1, n2, n3, -, -, -, -, -, -, -, -, -, -, -, -, -, n17, n18, n19, n20⟩ := hC.nums
  have hc0 := hC.hole (g := c) (by rw [heq]; simp)
  have hca := hC.aligned (g := c) (by rw [heq]; simp)
  have hm1 : (m.getMem (R .x16)).toNat = c.size := by
    have := hcur.2.1; rwa [Nat.add_zero, ← hcw, memNat_word] at this
  have w1 : 0x10000000 ≤ (R .x16).toNat ∧ (R .x16).toNat + 16 ≤ 0x78000000 ∧ (R .x16).toNat % 8 = 0 := by omega
  rv_introT hR
  rv_symT hp stop [60, 86, 116, 128] through [42]
  · exact stepErr hp hC hk heq hcur hcw hff
      (splitHole_none hca hc0.1 n18 (.inl (by rw [BitVec.lt_def, hm1] at hc_1; exact hc_1))) hc
      ⟨by unfold AbiRegs; and_intros <;> rfl, rfl, rfl, rfl⟩
  · exact step47 hC ih heq hlen hseg hcur hcw hff
      (splitHole_none hca hc0.1 n18 (.inl (by rw [BitVec.lt_def, hm1] at hc_1; exact hc_1))) hc
      ⟨by unfold AbiRegs; and_intros <;> rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [align_and _ _ hC.dvd w1.2.2 (by omega)]
  have ea : (R .x16 + Sw).toNat = c.addr + Sw.toNat := by rw [BitVec.toNat_add]; omega
  have es : (R .x16 + m.getMem (R .x16)).toNat = c.addr + c.size := by rw [BitVec.toNat_add]; omega
  have eb : R .x16 + Sw + 7#64 &&& 18446744073709551608#64 = R .x16 + Sw := back_and _ (by omega)
  have e16 : (R .x16 + Sw + 16#64).toNat = c.addr + Sw.toNat + 16 := by rw [BitVec.toNat_add, ea]; simp; omega
  have hD : R .x16 + m.getMem (R .x16) - (R .x16 + Sw) = 0#64 ↔ c.size = Sw.toNat := by
    constructor
    · intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_sub, es, ea] at this; simp at this; omega
    · intro h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, es, ea]; simp; omega
  have hL : R .x16 + m.getMem (R .x16) < R .x16 + Sw ↔ c.size < Sw.toNat := by
    rw [BitVec.lt_def, es, ea]; omega
  have hL2 : R .x16 + m.getMem (R .x16) < (R .x16 + Sw + 7#64 &&& 18446744073709551608#64) + 16#64 ↔
      c.size < Sw.toNat + 16 := by
    rw [eb, BitVec.lt_def, es, e16]; omega
  have hL3 : (R .x16 + Sw + 7#64 &&& 18446744073709551608#64) + 16#64 ≤ R .x16 + m.getMem (R .x16) ↔
      Sw.toNat + 16 ≤ c.size := by
    rw [eb, BitVec.le_def, es, e16]; omega
  rv_symT hp stop [47, 86, 116, 128] through [42]
  all_goals try contradiction
  · exact stepErr hp hC hk heq hcur hcw hff (splitHole_none hca hc0.1 n18 (.inl (hL.1 hc_3))) hc
      ⟨by unfold AbiRegs; and_intros <;> rfl, rfl, rfl, rfl⟩
  · exact step47 hC ih heq hlen hseg hcur hcw hff (splitHole_none hca hc0.1 n18 (.inl (hL.1 hc_3))) hc
      ⟨by unfold AbiRegs; and_intros <;> rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact exactT hp hC hk heq hseg hcur hcw hff (hD.1 hc)
      ⟨by unfold AbiRegs; and_intros <;> rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact stepErr hp hC hk heq hcur hcw hff
      (splitHole_none hca hc0.1 n18 (.inr ⟨fun h => hc_4 (hD.2 h), hL2.1 hc_5⟩)) hc
      ⟨by unfold AbiRegs; and_intros <;> rfl, rfl, rfl, rfl⟩
  · exact step47 hC ih heq hlen hseg hcur hcw hff
      (splitHole_none hca hc0.1 n18 (.inr ⟨fun h => hc_4 (hD.2 h), hL2.1 hc_5⟩)) hc
      ⟨by unfold AbiRegs; and_intros <;> rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact splitT hp hC hk heq hseg hcur hcw hff (hL3.1 hc)
      ⟨by unfold AbiRegs; and_intros <;> rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, eb, rfl⟩

end Rv64mc.ProofF.Alloc.AllocateFirstFit
