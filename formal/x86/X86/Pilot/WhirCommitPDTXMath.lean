module

public import X86.Pilot.WhirCommitPDTCwCol
public import X86.Pilot.TfBModel
public import X86.Pilot.LeafHashDefs
public import X86.Pilot.WhirCommitCuts
public import X86.Spec.Bytes

/-!
# `transform`'s blocks: the codeword and the leaves

`cwM_blk`: word `i` of block `t` of layer `split` (`slab` words) of the codeword `cwM` is `tic` of the layers
`split..log_domain` at index `t` over that block of `cwT` (`tic_split` at depth `split - log_inv_rate`). `leaf_eq`:
`LeafHasher::hash` of a row of the codeword is `Args.leafSt`.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Model.Keccak X86.Pilot.TransformCache
open X86.Pilot.KeccakF (lanesAt)

@[expose] public section

theorem ofNat_idx (b g s : Nat) :
    BitVec.ofNat 64 b * BitVec.ofNat 64 (2 ^ g) + BitVec.ofNat 64 s = BitVec.ofNat 64 (b * 2 ^ g + s) := by
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]

/-- **The codeword by blocks of layer `split`.** -/
theorem cwM_blk (a : Args) (h1 : a.lir ≤ a.split) (h2 : a.split ≤ a.ld) (hrw : 0 < a.rw) {t i : Nat}
    (hi : i < a.slab) :
    a.cwM (t * a.slab + i) = tic (fun L x => twP a.ld L x) a.rw (a.ld - a.split) a.split (BitVec.ofNat 64 t)
      (fun j => a.cwT (t * a.slab + j)) i := by
  have hsl : 0 < a.slab := Nat.mul_pos hrw (Nat.two_pow_pos _)
  have hb : a.blk = a.slab * 2 ^ (a.split - a.lir) := by
    unfold Args.blk Args.slab
    rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  have hpos : 0 < a.blk := by rw [hb]; exact Nat.mul_pos hsl (Nat.two_pow_pos _)
  have hs := Nat.mod_lt t (Nat.two_pow_pos (a.split - a.lir))
  have ht : t = t / 2 ^ (a.split - a.lir) * 2 ^ (a.split - a.lir) + t % 2 ^ (a.split - a.lir) :=
    (Nat.div_add_mod' t _).symm
  have key : ∀ j < a.slab, t * a.slab + j = t / 2 ^ (a.split - a.lir) * a.blk +
      (t % 2 ^ (a.split - a.lir) * a.slab + j) := fun j _ => by
    have e : t / 2 ^ (a.split - a.lir) * (a.slab * 2 ^ (a.split - a.lir)) + t % 2 ^ (a.split - a.lir) * a.slab =
        (t / 2 ^ (a.split - a.lir) * 2 ^ (a.split - a.lir) + t % 2 ^ (a.split - a.lir)) * a.slab := by
      rw [Nat.add_mul, Nat.mul_comm a.slab, Nat.mul_assoc]
    rw [hb, ← Nat.add_assoc, e, ← ht]
  have hlt : ∀ j < a.slab, t % 2 ^ (a.split - a.lir) * a.slab + j < a.blk := fun j hj => by
    rw [hb]
    have := Nat.mul_le_mul_right a.slab (Nat.succ_le_of_lt hs)
    rw [Nat.succ_mul, Nat.mul_comm (2 ^ _)] at this
    omega
  have hd : ∀ j < a.slab, (t * a.slab + j) / a.blk = t / 2 ^ (a.split - a.lir) := fun j hj => by
    rw [key j hj, Nat.mul_comm (t / _), Nat.mul_add_div hpos, Nat.div_eq_of_lt (hlt j hj), Nat.add_zero]
  have hm : ∀ j < a.slab, (t * a.slab + j) % a.blk = t % 2 ^ (a.split - a.lir) * a.slab + j := fun j hj => by
    rw [key j hj, Nat.mul_comm (t / _), Nat.mul_add_mod, Nat.mod_eq_of_lt (hlt j hj)]
  have hR : a.ld - a.lir = (a.split - a.lir) + (a.ld - a.split) := by omega
  have hsl' : a.rw * 2 ^ (a.ld - a.split) = a.slab := rfl
  unfold Args.cwM
  rw [hd i hi, hm i hi, hR, TfB.tic_split _ hrw (a.ld - a.split) (a.split - a.lir) a.lir _ _ _
    (by rw [hsl', ← hb]; exact hlt i hi), hsl']
  have hq : (t % 2 ^ (a.split - a.lir) * a.slab + i) / a.slab = t % 2 ^ (a.split - a.lir) := by
    rw [Nat.mul_comm, Nat.mul_add_div hsl, Nat.div_eq_of_lt hi, Nat.add_zero]
  have hr : (t % 2 ^ (a.split - a.lir) * a.slab + i) % a.slab = i := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  rw [hq, hr, ofNat_idx, ← ht, show a.lir + (a.split - a.lir) = a.split by omega]
  refine tic_congr _ _ _ _ _ _ _ (fun j hj => ?_) _ hi
  unfold Args.cwT
  rw [hd j hj, hm j hj, ticG_tic _ _ _ _ (by omega),
    show a.rw * 2 ^ (a.ld - a.lir - (a.split - a.lir)) = a.slab by unfold Args.slab; congr 2; omega]

/-- The hasher's state from its lanes in the frame. -/
theorem lanes_of {m : MachineData} {d : DataMem} {o : Nat} {S : KeccakState} (h : StAt m d o S) :
    lanesAt d (G m + BitVec.ofNat 64 o) = S := by
  unfold lanesAt
  apply Vector.ext
  intro j hj
  simp only [Vector.getElem_ofFn]
  have := h j hj
  unfold fw at this
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, this]
  show UInt64.ofBitVec (lane S j).toBitVec = S[j]
  simp [lane, Array.getD, hj]

/-- A run of words as bytes. -/
theorem bytes_words {d : DataMem} {a : BitVec 64} {f : Nat → BitVec 64} :
    ∀ n, Mapped d a (8 * n) → (∀ k < n, word d (a + BitVec.ofNat 64 (8 * k)) = f k) →
      bytesOf d a (8 * n) = ((List.range n).map f).flatMap Args.wBytes
  | 0, _, _ => rfl
  | n + 1, hm, hw => by
    rw [show 8 * (n + 1) = 8 * n + 8 by omega, List.range_succ, List.map_append, List.flatMap_append]
    unfold bytesOf
    rw [List.range_add, List.map_append]
    congr 1
    · exact bytes_words n (fun i hi => hm i (by omega)) fun k hk => hw k (by omega)
    · have hm8 : Mapped d (a + BitVec.ofNat 64 (8 * n)) 8 := fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm _ (by omega)
      simp only [List.map_map, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      unfold Args.wBytes
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
      have := byteOf_word hm8 (hw n (by omega)) h1
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
      rw [this]
      unfold byteOf
      rw [show 2 ^ (8 * i) = 256 ^ i by rw [Nat.pow_mul]]

/-- **A leaf of the codeword**: `LeafHasher::hash` of row `i` of the rows at `r` is `leafSt i'`, row `i` being the
codeword's row `i'`. -/
theorem leaf_eq (a : Args) {d : DataMem} {s r : BitVec 64} {i i' : Nat} (hst : lanesAt d s = a.hst)
    (hrb : LeafHash.rbOf d s = 8 * a.rw) (him : LeafHash.imOf d s = a.img)
    (hm : Mapped d (r + BitVec.ofNat 64 (8 * a.rw * i)) (8 * a.rw))
    (hw : ∀ k < a.rw, word d (r + BitVec.ofNat 64 (8 * a.rw * i) + BitVec.ofNat 64 (8 * k)) = a.cwM (a.rw * i' + k)) :
    LeafHash.leafH d s r i = a.leafSt i' := by
  unfold LeafHash.leafH LeafHash.leafL Args.leafSt Args.rowBytes
  rw [hst, hrb, him, bytes_words a.rw hm hw]

end

end X86.Pilot.WhirCommit
