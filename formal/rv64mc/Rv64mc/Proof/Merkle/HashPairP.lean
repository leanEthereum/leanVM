/-
  Rv64mc.Proof.Merkle.HashPairP

  `hash_pair` against its corrected contract (`HashPair.specS`), over `memcpy`'s partial contract and
  `keccak_hash`'s corrected one (`KeccakHash.specS`): the left digest's 32 bytes loaded and packed into four
  doublewords at `sp` (`pk`, the compiler's shift and OR order, `pk_eq`), the right one copied to `sp + 32`, then
  `keccak_hash(a0, sp, 64)` on the 64 bytes `left ‖ right`. Every byte outside the digest and apart from the stack is
  read through `keccak_hash`'s and `memcpy`'s keeps and the frame's stores.

  ## Main definitions

  * `pk`

  ## Main results

  * `pk_eq`, `left_bytes`, `ok`
-/

import Rv64mc.Spec.Merkle.MerkleStack
import Rv64mc.Proof.Hash.XorBlockLanes
import Rv64mc.Proof.Hash.DigestWords
import Rv64mc.Gen.Tmpl.Verifier.Merkle.HashPair
import Rv64mc.Tactic.Sym

namespace Rv64mc.Proof.Merkle.HashPairP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash Rv64mc.Spec.Merkle
open Rv64mc.Gen.Verifier.Merkle.HashPair (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- A doubleword assembled from eight bytes by the compiler's shifts and ORs. -/
def pk (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : Word :=
  (BitVec.zeroExtend 64 b7 <<< 24 ||| BitVec.zeroExtend 64 b6 <<< 16 |||
    (BitVec.zeroExtend 64 b5 <<< 8 ||| BitVec.zeroExtend 64 b4)) <<< 32 |||
    (BitVec.zeroExtend 64 b3 <<< 24 ||| BitVec.zeroExtend 64 b2 <<< 16 |||
      (BitVec.zeroExtend 64 b1 <<< 8 ||| BitVec.zeroExtend 64 b0))

/-- **The assembly is riscv-zkvm's little-endian packing.** -/
theorem pk_eq (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    pk b0 b1 b2 b3 b4 b5 b6 b7 = packBytes [b0, b1, b2, b3, b4, b5, b6, b7] := by
  rw [pk, Hash.XorBlockLanes.asm8, Hash.DigestWords.fromLeBytes_eq_packBytes rfl]

/-- Byte `t` of an assembled doubleword. -/
theorem extractByte_pk (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) {t : Nat} (ht : t < 8) :
    extractByte (pk b0 b1 b2 b3 b4 b5 b6 b7) t = [b0, b1, b2, b3, b4, b5, b6, b7][t] := by
  rw [pk_eq, extractByte_packBytes _ _ ht]

/-- **The left digest packed into four doublewords at `sp`** reads back as its bytes. -/
theorem left_bytes {M m : MachineState} {sp a1 a2 a3 x : Word} {l : List (BitVec 8)} (hl : DigestAt m x l)
    (hsp : sp.toNat % 8 = 0) (hw : sp.toNat + 32 < 2 ^ 64) (h1 : a1 = sp + 8#64) (h2 : a2 = sp + 16#64)
    (h3 : a3 = sp + 24#64) {k : Nat} (hk : k < 32) :
    ((((M.setMem sp (pk (m.getByte x) (m.getByte (x + 1#64)) (m.getByte (x + 2#64)) (m.getByte (x + 3#64))
      (m.getByte (x + 4#64)) (m.getByte (x + 5#64)) (m.getByte (x + 6#64)) (m.getByte (x + 7#64)))).setMem a1
      (pk (m.getByte (x + 8#64)) (m.getByte (x + 9#64)) (m.getByte (x + 10#64)) (m.getByte (x + 11#64))
      (m.getByte (x + 12#64)) (m.getByte (x + 13#64)) (m.getByte (x + 14#64)) (m.getByte (x + 15#64)))).setMem a2
      (pk (m.getByte (x + 16#64)) (m.getByte (x + 17#64)) (m.getByte (x + 18#64)) (m.getByte (x + 19#64))
      (m.getByte (x + 20#64)) (m.getByte (x + 21#64)) (m.getByte (x + 22#64)) (m.getByte (x + 23#64)))).setMem a3
      (pk (m.getByte (x + 24#64)) (m.getByte (x + 25#64)) (m.getByte (x + 26#64)) (m.getByte (x + 27#64))
      (m.getByte (x + 28#64)) (m.getByte (x + 29#64)) (m.getByte (x + 30#64)) (m.getByte (x + 31#64)))).getByte
      (sp + BitVec.ofNat 64 k) = l[k]'(by rw [hl.1]; exact hk) := by
  obtain ⟨hlen, hb⟩ := hl
  simp only [Layouts.Digest.byteSize] at hlen
  have hb' : ∀ c (hc : c < 32), m.getByte (x + BitVec.ofNat 64 c) = l[c]'(by omega) := fun c hc => hb.2 c _
  have hA : ∀ c, c < 32 → (sp + BitVec.ofNat 64 c).toNat = sp.toNat + c := fun c hc => toNat_add_lt (by omega)
  have hal : ∀ j t, t < 8 → j < 4 → alignToDword (sp + BitVec.ofNat 64 (8 * j + t)) = sp + BitVec.ofNat 64 (8 * j) :=
    fun j t ht hj => by
      apply BitVec.eq_of_toNat_eq; rw [toNat_alignToDword, hA _ (by omega), hA _ (by omega)]; omega
  have hne : ∀ j t j', t < 8 → j < 4 → j' < 4 → j' ≠ j →
      sp + BitVec.ofNat 64 (8 * j') ≠ alignToDword (sp + BitVec.ofNat 64 (8 * j + t)) :=
    fun j t j' ht hj hj' hne he => by
      rw [hal j t ht hj] at he; have := congrArg BitVec.toNat he; rw [hA _ (by omega), hA _ (by omega)] at this; omega
  have hs : ∀ j t, t < 8 → j < 4 →
      sp + BitVec.ofNat 64 (8 * j + t) = sp + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 t :=
    fun j t ht hj => by rw [BitVec.add_assoc, BitVec.ofNat_add]
  have hsa : ∀ j, j < 4 → (sp + BitVec.ofNat 64 (8 * j)).toNat % 8 = 0 := fun j hj => by rw [hA _ (by omega)]; omega
  subst h1 h2 h3
  obtain ⟨j, t, ht, rfl⟩ : ∃ j t, t < 8 ∧ k = 8 * j + t := ⟨k / 8, k % 8, Nat.mod_lt _ (by decide), by omega⟩
  have hj : j < 4 := by omega
  have h0 : sp = sp + BitVec.ofNat 64 (8 * 0) := by simp
  interval_cases j
  · rw [getByte_setMem_ne (hne 0 t 3 ht (by decide) (by decide) (by decide)),
      getByte_setMem_ne (hne 0 t 2 ht (by decide) (by decide) (by decide)),
      getByte_setMem_ne (hne 0 t 1 ht (by decide) (by decide) (by decide)), hs 0 t ht (by decide)]
    conv => lhs; arg 1; arg 2; rw [h0]
    rw [getByte_setMem_aligned (hsa 0 (by decide)) ht, extractByte_pk _ _ _ _ _ _ _ _ ht]
    interval_cases t
    · simpa using hb' 0 (by omega)
    all_goals exact hb' _ (by omega)
  · rw [getByte_setMem_ne (hne 1 t 3 ht (by decide) (by decide) (by decide)),
      getByte_setMem_ne (hne 1 t 2 ht (by decide) (by decide) (by decide)), hs 1 t ht (by decide),
      getByte_setMem_aligned (hsa 1 (by decide)) ht, extractByte_pk _ _ _ _ _ _ _ _ ht]
    interval_cases t <;> exact hb' _ (by omega)
  · rw [getByte_setMem_ne (hne 2 t 3 ht (by decide) (by decide) (by decide)), hs 2 t ht (by decide),
      getByte_setMem_aligned (hsa 2 (by decide)) ht, extractByte_pk _ _ _ _ _ _ _ _ ht]
    interval_cases t <;> exact hb' _ (by omega)
  · rw [hs 3 t ht (by decide), getByte_setMem_aligned (hsa 3 (by decide)) ht, extractByte_pk _ _ _ _ _ _ _ _ ht]
    interval_cases t <;> exact hb' _ (by omega)

/-- A doubleword below `top - 80` or at or above `top` is none of the frame's slots `top + c`. -/
theorem ne_align {top b c : Word} (htop : top.toNat % 8 = 0) (h80 : 80 ≤ top.toNat) (hc : 2 ^ 64 - 80 ≤ c.toNat)
    (hb : b.toNat + 80 < top.toNat ∨ top.toNat ≤ b.toNat) : top + c ≠ alignToDword b := fun he => by
  have h := congrArg BitVec.toNat he
  rw [toNat_alignToDword, BitVec.toNat_add] at h
  omega

set_option rv_sym.heap true in
/-- **`hash_pair` keeps its corrected contract**, with its 80-byte frame and its callees' stack. -/
theorem ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needC needK : Nat} (hnC : 80 + needC ≤ need)
    (hnK : 80 + needK ≤ need) (hcpy : MemcpySpec env p L.memcpy.idx needC)
    (hkh : KeccakHash.specS env p L.keccakHash.idx needK) : HashPair.specS env p i need := by
  intro l r
  rv_auto hp with [hL] using [hcpy, hkh (l ++ r)]
  all_goals
    have hly := env.layout
    have h80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hl := hpre_8.1
    have hr := hpre_9.1
    simp only [Layouts.Digest.byteSize] at hl hr hpre_10 hpre_11 hpre_12 hpre_13
    rw [hpre_2] at hpre_10 hpre_12
  · rw [List.length_append, hl, hr]
  · show BytesAt m1 (top + 18446744073709551536#64) (l ++ r)
    refine ⟨by rw [h80, List.length_append, hl, hr]; omega, fun k hk => ?_⟩
    rw [List.length_append, hl, hr] at hk
    by_cases hk32 : k < 32
    · rw [List.getElem_append_left (by omega)]
      have hA : (top + 18446744073709551536#64 + BitVec.ofNat 64 k).toNat = top.toNat - 80 + k := by
        rw [toNat_add_lt (by omega), h80]
      rw [hret1_18 _ (fun h => by unfold InRange at h; rw [hA, h48] at h; simp at h; omega)
        (Or.inr (by rw [hA, h80]; omega))]
      exact left_bytes hpre_8 (by rw [h80]; omega) (by rw [h80]; omega) (by rw [BitVec.add_assoc]; rfl)
        (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) hk32
    · obtain ⟨t, rfl⟩ : ∃ t, k = 32 + t := ⟨k - 32, by omega⟩
      rw [List.getElem_append_right (by omega)]
      have e : top + 18446744073709551536#64 + BitVec.ofNat 64 (32 + t) =
          top + 18446744073709551568#64 + BitVec.ofNat 64 t := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_lt (by omega), h80, toNat_add_lt (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
          BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hx : (regs .x12 + BitVec.ofNat 64 t).toNat = (regs .x12).toNat + t := toNat_add_lt (by omega)
      have hoff : (regs .x12 + BitVec.ofNat 64 t).toNat + 80 < top.toNat ∨
          top.toNat ≤ (regs .x12 + BitVec.ofNat 64 t).toNat := by rw [hx]; omega
      rw [e, hret1_17 t (by simp; omega)]
      repeat rw [getByte_setMem_ne (ne_align (by omega) (by omega) (by decide) hoff)]
      simp only [hl, Nat.add_sub_cancel_left]
      exact hpre_9.2.2 t _
  · show (top + 18446744073709551536#64).toNat + (l ++ r).length < 2 ^ 64
    rw [h80, List.length_append, hl, hr]; omega
  · intro b hb hoff
    unfold OffStack at hoff
    rw [hpre_2] at hoff
    have hoff' : b.toNat + 80 < top.toNat ∨ top.toNat ≤ b.toNat := by omega
    have hoffS : OffStack env (top + 18446744073709551536#64) b 1 := hoff.imp_right fun h => by rw [h80]; omega
    rw [hret2_17 b hb hoffS, hret1_18 b (fun h => by unfold InRange at h; rw [h48] at h; simp at h; omega) hoffS]
    repeat rw [getByte_setMem_ne (ne_align (by omega) (by omega) (by decide) hoff')]

end Rv64mc.Proof.Merkle.HashPairP

/-- info: 'Rv64mc.Proof.Merkle.HashPairP.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Merkle.HashPairP.ok
