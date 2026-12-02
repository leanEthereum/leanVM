/-
  Rv64mcFaithful.ProofF.Layout.AddScaled.Bytes

  **Doublewords from byte-level posts.** `MemcpyGH`, `MemmoveGH` and the grow's `Copied` state their posts per byte;
  a caller reads 8-aligned doublewords. From "the `n` bytes from `d` are the bytes from `s`", every 8-aligned
  doubleword inside is the source's (`word_of_bytes`, `word_of_bytes_nat`), and a doubleword whose bytes are all kept
  is kept (`word_kept`). General: a candidate for `ProofF/Shared/Lemmas`.

  ## Main results

  * `word_of_bytes`, `word_of_bytes_nat`, `word_kept`
-/

import Rv64mc.Proof.Bytecode.CountingSortPairsB

namespace Rv64mc.ProofF.Layout.AddScaled

open RiscvZkvm.Rv64

theorem toNat_addK {a : Word} {k : Nat} (h : a.toNat + k < 2 ^ 64) : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem addK_addK (a : Word) (x y : Nat) : a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]

/-- **An 8-aligned doubleword inside a byte copy is the source's.** -/
theorem word_of_bytes {M M' : MachineState} {d s : Word} {n o : Nat} (hd : d.toNat % 8 = 0) (hs : s.toNat % 8 = 0)
    (hdn : d.toNat + n < 2 ^ 64) (hsn : s.toNat + n < 2 ^ 64) (ho : o % 8 = 0) (hon : o + 8 ≤ n)
    (h : ∀ k, k < n → M'.getByte (d + BitVec.ofNat 64 k) = M.getByte (s + BitVec.ofNat 64 k)) :
    M'.getMem (d + BitVec.ofNat 64 o) = M.getMem (s + BitVec.ofNat 64 o) :=
  Rv64mc.Proof.Bytecode.CountingSortPairsB.dword_of_bytes (by rw [toNat_addK (by omega)]; omega)
    (by rw [toNat_addK (by omega)]; omega) fun k hk => by rw [addK_addK, addK_addK]; exact h _ (by omega)

/-- `word_of_bytes` with the addresses as numbers (the grow's `Copied`). -/
theorem word_of_bytes_nat {M M' : MachineState} {d s n o : Nat} (hd : d % 8 = 0) (hs : s % 8 = 0)
    (hdn : d + n < 2 ^ 64) (hsn : s + n < 2 ^ 64) (ho : o % 8 = 0) (hon : o + 8 ≤ n)
    (h : ∀ k, k < n → M'.getByte (BitVec.ofNat 64 (d + k)) = M.getByte (BitVec.ofNat 64 (s + k))) :
    M'.getMem (BitVec.ofNat 64 (d + o)) = M.getMem (BitVec.ofNat 64 (s + o)) := by
  have e : ∀ x y : Nat, x + y < 2 ^ 64 → BitVec.ofNat 64 (x + y) = BitVec.ofNat 64 x + BitVec.ofNat 64 y :=
    fun x y _ => by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hd' : (BitVec.ofNat 64 d).toNat = d := by rw [BitVec.toNat_ofNat]; omega
  have hs' : (BitVec.ofNat 64 s).toNat = s := by rw [BitVec.toNat_ofNat]; omega
  rw [e d o (by omega), e s o (by omega)]
  exact word_of_bytes (by rw [hd']; exact hd) (by rw [hs']; exact hs) (by rw [hd']; exact hdn)
    (by rw [hs']; exact hsn) ho hon fun k hk => by rw [← e d k (by omega), ← e s k (by omega)]; exact h k hk

/-- **A doubleword whose eight bytes are kept is kept.** -/
theorem word_kept {M M' : MachineState} {a : Word} (ha : a.toNat % 8 = 0)
    (h : ∀ k, k < 8 → M'.getByte (a + BitVec.ofNat 64 k) = M.getByte (a + BitVec.ofNat 64 k)) :
    M'.getMem a = M.getMem a :=
  Rv64mc.Proof.Bytecode.CountingSortPairsB.dword_of_bytes ha ha h

end Rv64mc.ProofF.Layout.AddScaled
