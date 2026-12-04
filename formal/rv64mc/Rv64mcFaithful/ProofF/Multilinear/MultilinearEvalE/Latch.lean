/-
  Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Latch

  **`multilinear_eval::<E>`'s pass latch** (labels 105 to 110, 962 to 966, the stub 1003 to 1008): the point cursor
  stepped and the next length from their spills, to the next pass's head (`HdAt (k + 1)`) or, past the point's last
  coordinate, to the result's read (`FnAt`); the last length's check (`1 ≠ 0`) is never taken.

  ## Main results

  * `latch`
-/

import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Common

namespace Rv64mc.ProofF.Multilinear.MultilinearEvalE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Multilinear.MultilinearEvalE.Link}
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
/-- **The latch**: the next pass's head, or the result's read after the last coordinate. -/
theorem latch : LatchGoal env p i L nN nM need := by
  intro X Q ret rest bO k r M he F hE hL kH kF
  obtain ⟨hFr, hIn, hSz, hFix, hOb, hk, h48, h58, hel, hH⟩ := hL
  have hcode := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h2 := hFr.1
  have hp := F.hp
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have htop : 0x260 ≤ X.top.toNat := top_ge F
  have hal : X.top.toNat % 16 = 0 := F.al
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomD
  rw [← he] at hroom
  have hn := hSz.1
  unfold AtO at kH kF ⊢
  rv_introT h2
  rv_symTH hp stop [1934, 222, 2006]

  iterate 14 fr_side htop hwin hcode
  all_goals rw [show M.getMem (X.sp + 72#64) = M.getMem (X.at_ 0x48) from rfl, h48,
    show M.getMem (X.sp + 56#64) = M.getMem (X.at_ 0x38) from rfl, hFix.2.2.2.2.2.2.2.1, cur_eq_iff _ hk hn] at *
  · -- the last length's check, never taken
    exfalso
    rw [show M.getMem (X.sp + 88#64) = M.getMem (X.at_ 0x58) from rfl, h58,
      show X.n - k - 1 = 0 by omega] at hc
    exact absurd hc (by decide)
  · -- past the last coordinate: the result's read
    obtain ⟨f0, f8, f10, -, -, f28, f30, -⟩ := hFix
    obtain ⟨g, hA, -⟩ := hH
    refine kF _ _ ⟨⟨rfl, hFr.2⟩, hIn, hSz, bO, hOb, ⟨g, hA⟩, ?_, ?_, ?_, ?_, f30, ?_⟩
    · show M.getMem (X.at_ 0x28) = _; exact f28
    · show M.getMem (X.at_ 0x10) = _; exact f10
    · show M.getMem X.sp = _; rwa [show X.at_ 0x0 = X.sp from BitVec.add_zero _] at f0
    · show M.getMem (X.at_ 0x8) = _; exact f8
    · rw [← hc_1]; exact hel
  · -- the next pass's head
    refine kH _ _ ⟨⟨rfl, hFr.2⟩, hIn, hSz, hFix, hOb, by omega, cur_succ _ _, ?_, hel, hH⟩
    show M.getMem (X.at_ 0x58) = _
    rw [h58, Nat.sub_sub]

end Rv64mc.ProofF.Multilinear.MultilinearEvalE

/--
info: 'Rv64mc.ProofF.Multilinear.MultilinearEvalE.latch' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Multilinear.MultilinearEvalE.latch
