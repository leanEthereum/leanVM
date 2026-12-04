/-
  Rv64mcFaithful.ProofF.Multilinear.EqKernel.Latch

  **`eq_kernel`'s pass latch** (labels 110 to 115): the point cursor and `k` stepped from their spills, to the next
  pass's head (`HdAt (k + 1)`) or, past the point's last coordinate, to the epilogue with the Model's result
  (`RetAt`, `outAt_full`).

  ## Main results

  * `latch`
-/

import Rv64mcFaithful.ProofF.Multilinear.EqKernel.Common

namespace Rv64mc.ProofF.Multilinear.EqKernel

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Multilinear.EqKernel.Link}
  {nN nM need : Nat}

/-- The stepped cursor `a + 16 k + 16` meets the end `a + 16 n` exactly at the last coordinate. -/
theorem cur_eq_iff (a : Word) {k n : Nat} (hk : k < n) (hn : n < 64) :
    a + BitVec.ofNat 64 (16 * k) + 16#64 = a + BitVec.ofNat 64 (16 * n) ↔ k + 1 = n := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  have ha := a.isLt
  rw [h64] at ha
  constructor
  · intro h
    have h' := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h64] at h'
    omega
  · rintro rfl
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h64]
    omega

/-- The stepped cursor, `a + 16 (k + 1)`. -/
theorem cur_succ (a : Word) (k : Nat) :
    a + BitVec.ofNat 64 (16 * k) + 16#64 = a + BitVec.ofNat 64 (16 * (k + 1)) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.mul_succ]

set_option rv_sym.heap true in
/-- **The latch**: the next pass's head, or the epilogue after the last coordinate. -/
theorem latch : LatchGoal env p i L nN nM need := by
  intro X Q ret rest bO k r M he F hE hL kH kR
  obtain ⟨⟨hFr, hIn, hFix, hOb, hMk, hk, h40, h48, hel⟩, hH⟩ := hL
  have h30 := hFix.2.2.2.2.2.2.1
  have hcode := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h2 := hFr.1
  have hp := F.hp
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have htop : 0x220 ≤ X.top.toNat := top_ge F
  have hal : X.top.toNat % 16 = 0 := F.al
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomD
  rw [← he] at hroom
  have hn := hE.n_lt
  unfold AtO at kH kR ⊢
  rv_introT h2
  rv_symTH hp stop [1964, 232]
  iterate 6 fr_side htop hwin hcode
  · -- past the last coordinate: the epilogue
    rw [show M.getMem (X.sp + 72#64) = M.getMem (X.at_ 0x48) from rfl, h48,
      show M.getMem (X.sp + 48#64) = M.getMem (X.at_ 0x30) from rfl, h30, cur_eq_iff _ hk hn] at hc
    have hk1 : k + 1 = X.pt.length := hc
    obtain ⟨hsz, hbl, hbs, -, -, hbt, hcap, hptr, hlen⟩ := hOb
    have hlenN : ((Model.eqKernelRust X.pt).map Model.limbs).length = X.N := by
      rw [List.length_map, ← outAt_full, outAt_length, Nat.mod_eq_of_lt (show X.pt.length < 64 from hn)]; rfl
    refine kR _ _ ⟨⟨rfl, hFr.2⟩, hIn, bO, hbl, hbs, hH, evec_of hcap hptr hlen hlenN (Nat.two_pow_pos _)
      (lt_of_le_of_lt (le_trans (Nat.le_of_add_right_le hbt) hwf.2.2.2.2.2.2.1) (by norm_num)) hsz ?_⟩
    rw [← outAt_full, ← hk1]
    exact hel
  · -- the next pass's head
    rw [show M.getMem (X.sp + 72#64) = M.getMem (X.at_ 0x48) from rfl, h48,
      show M.getMem (X.sp + 48#64) = M.getMem (X.at_ 0x30) from rfl, h30, cur_eq_iff _ hk hn] at hc
    refine kH _ _ ⟨⟨rfl, hFr.2⟩, hIn, hFix, hOb, hMk, by omega, ?_, ?_, hel, hH⟩
    · show M.getMem (X.at_ 0x48) + 16#64 = _
      rw [h48, cur_succ]
    · show M.getMem (X.at_ 0x40) + 1#64 = _
      rw [h40, BitVec.ofNat_add_ofNat]

end Rv64mc.ProofF.Multilinear.EqKernel

/-- info: 'Rv64mc.ProofF.Multilinear.EqKernel.latch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.EqKernel.latch
