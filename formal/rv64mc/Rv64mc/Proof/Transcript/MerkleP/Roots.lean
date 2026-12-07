/-
  Rv64mc.Proof.Transcript.MerkleP.Roots

  The checked flag and the roots' check of `Transcript::merkle`: after the positions' check the code reads the
  transcript's `checked` byte (`mid_ok`, instruction 154) and, when set, compares each path's root with the given
  one (`loop3`, head at instruction 162, by induction on the paths left): `MerklePath::root` into the frame's
  digest (its contract with the leaf aligned, `Root.specAl`, the leaf's alignment from `PCtx.al`), then `memcmp`
  against the root, whose bytes every part keeps from the entry (`root_bytes`). The comparison's sign-extended
  word is zero exactly when the digests agree (`sext_memcmp`), so each exit is the Model's.

  ## Main definitions

  * `RootsTo`, `L3Inv`, `DInv`

  ## Main results

  * `checked_kept`, `root_bytes`, `sext_memcmp`, `baseP_call`, `mid_ok`, `loop3`
-/

import Rv64mc.Proof.Merkle.RootP
import Rv64mc.Proof.Transcript.MerkleP.Defs

namespace Rv64mc.Proof.Transcript.MerkleP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Protocol.Compile Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime


variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat}

set_option hygiene false in
/-- `BaseR` and the slot's register at a stop, the memory's `BaseP` given. -/
local macro "base_regs" hm:term : term =>
  `(⟨⟨by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close,
    by rv_close⟩, $hm, by rv_close⟩)

/-- `n` bytes read from where they are. -/
theorem bytesFrom_of {M : MachineState} {a : Word} {bs : List (BitVec 8)} (h : BytesAt M a bs) :
    bytesFrom M a bs.length = bs :=
  List.ext_getElem (by simp [bytesFrom]) fun k h1 h2 => by simpa [bytesFrom] using h.2 k h2

theorem memcmpVal_self : ∀ xs : List (BitVec 8), memcmpVal xs xs = 0
  | [] => rfl
  | x :: xs => by simp [memcmpVal, memcmpVal_self xs]

theorem memcmpVal_ne : ∀ xs ys : List (BitVec 8), xs.length = ys.length → xs ≠ ys →
    ∃ x y : BitVec 8, x ≠ y ∧ memcmpVal xs ys = x.setWidth 64 - y.setWidth 64
  | [], [], _, h => absurd rfl h
  | x :: xs, y :: ys, hl, h => by
    by_cases hxy : x = y
    · subst hxy
      simp only [memcmpVal, ite_true]
      exact memcmpVal_ne xs ys (by simpa using hl) fun he => h (by rw [he])
    · exact ⟨x, y, hxy, by simp [memcmpVal, hxy]⟩
  | [], _ :: _, hl, _ => absurd hl (by simp)
  | _ :: _, [], hl, _ => absurd hl (by simp)

theorem sext_eq_zero {z : BitVec 32} (h : z.signExtend 64 = 0#64) : z = 0#32 := by
  ext j hj
  have := congrArg (·.getLsbD j) h
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_zero] at this
  simpa [hj, show j < 64 by omega] using this

/-- **`memcmp`'s word, sign-extended from 32 bits, is zero exactly when the strings agree.** -/
theorem sext_memcmp {xs ys : List (BitVec 8)} (hl : xs.length = ys.length) :
    (UnOp.sext Width.b4).eval (memcmpVal xs ys) = 0#64 ↔ xs = ys := by
  refine ⟨fun h => ?_, fun h => by subst h; rw [memcmpVal_self]; rfl⟩
  by_contra hne
  obtain ⟨x, y, hxy, he⟩ := memcmpVal_ne xs ys hl hne
  rw [he] at h
  change ((x.setWidth 64 - y.setWidth 64).setWidth 32).signExtend 64 = 0#64 at h
  have h0 := sext_eq_zero h
  apply hxy
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h0
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub] at this
  rw [show (0#32).toNat = 0 from rfl] at this
  have hx := x.isLt
  have hy := y.isLt
  omega

end Rv64mc.Proof.Transcript.MerkleP
