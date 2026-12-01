module

public import X86.Pilot.WhirCommitPDTXE2
public import X86.Pilot.WhirCommitPDTXMath

/-!
# `transform`'s dispatch: the join

`xr_cw`: the blocks' words on the join (`TTA`, `tic` of the layers `split..log_d` over `cwT`) are the codeword `cwM`
(`cwM_blk`, the twiddles from the rows by `twv_eq`). `xr_lv`: the `out`s' digests (`LeafHasher::hash` of the final
rows) are the leaves `nodeW 0` (`leaf_eq`).
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.NC27Fam

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The codeword on the join.** -/
theorem xr_cw {SX : Nat} {m d : MachineData} {p q : BitVec 64} (hpre : Pre SX m) (hq : XQ SX m p d)
    (hac : Acx m d p q) {d' : DataMem}
    (hres : ∀ t < (argsOf m).nbk, ∀ i < (argsOf m).slab,
      word d' (bTA d t + BitVec.ofNat 64 (8 * i)) = TTA d (argsOf m).bR t i) : CwP m p d' (argsOf m).cwM := by
  have xn := xnE hpre
  have cn := cwN hpre
  have hsl0 : 0 < (argsOf m).slab := by rw [xn.sl0]; exact Nat.mul_pos xn.rw0 (Nat.two_pow_pos _)
  have hcl := xn.cl
  intro w hw
  obtain ⟨t, i, hi, rfl⟩ : ∃ t i, i < (argsOf m).slab ∧ w = t * (argsOf m).slab + i :=
    ⟨w / (argsOf m).slab, w % (argsOf m).slab, Nat.mod_lt w hsl0, (Nat.div_add_mod' w _).symm⟩
  have ht : t < (argsOf m).nbk := Classical.byContradiction fun hc => by
    have := Nat.mul_le_mul_right (argsOf m).slab (Nat.le_of_not_lt hc)
    rw [hcl, Nat.mul_comm (argsOf m).slab] at hw
    omega
  have h := hres t ht i hi
  rw [hac.bT t ht, add_add, show 8 * ((argsOf m).slab * t) + 8 * i = 8 * (t * (argsOf m).slab + i) by
    rw [Nat.mul_comm (argsOf m).slab]; omega] at h
  rw [h, cwM_blk _ xn.sl xn.sd xn.rw0 hi]
  unfold TTA
  rw [hac.self, hac.nn, hac.spl]
  have hmf := hq.mf
  have hdm : word d.dmem (G m + BitVec.ofNat 64 112 + BitVec.ofNat 64 24) = BitVec.ofNat 64 (argsOf m).ld := by
    rw [add_add]; exact hmf.dm
  have h8 : word d.dmem (G m + BitVec.ofNat 64 112 + BitVec.ofNat 64 8) = fw m d.dmem 120 := by rw [add_add]; rfl
  have h64 : (argsOf m).ld < 64 := by have := xn.ld; omega
  rw [TransformCache.tic_tw _ (fun L x => twP (argsOf m).ld L x) _ _ _ (fun j hj x => twv_eq hdm h64
    (by unfold Args.bR at hj; omega) (by rw [h8]; exact hmf.rows _ (by unfold Args.bR at hj; omega)) x)]
  refine TransformCache.tic_congr _ _ _ _ _ _ _ (fun j hj => ?_) _ (by rw [← xn.sl0]; exact hi)
  rw [← xn.sl0] at hj
  rw [hac.bT t ht, add_add, show 8 * ((argsOf m).slab * t) + 8 * j = 8 * (t * (argsOf m).slab + j) by
    rw [Nat.mul_comm (argsOf m).slab]; omega]
  refine hq.cw _ ?_
  have := Nat.mul_le_mul_right (argsOf m).slab (Nat.succ_le_of_lt ht)
  rw [Nat.succ_mul] at this
  rw [hcl, Nat.mul_comm (argsOf m).slab]
  omega

/-- **The leaves on the join.** -/
theorem xr_lv {SX : Nat} {m d : MachineData} {p q : BitVec 64} (hpre : Pre SX m) (hac : Acx m d p q)
    {d' : DataMem} (hcw : CwP m p d' (argsOf m).cwM) (hmap : Mapped d' p (32768 * (argsOf m).items))
    (hst : StAt m d' 864 (argsOf m).hst) (hrb : fw m d' 1064 = BitVec.ofNat 64 (8 * (argsOf m).rw))
    (him : fw m d' 1072 = BitVec.ofNat 64 (argsOf m).img)
    (hres : ∀ t < (argsOf m).nbk, ∀ i < 2 ^ (argsOf m).bR, ∀ j < 4,
      word d' (oTA d t + BitVec.ofNat 64 (32 * i + 8 * j)) =
        (X86.Model.Keccak.lane (LeafHash.leafH d' (hsA d) (bTA d t) i) j).toBitVec) :
    ∀ t' < 2 ^ (argsOf m).ld, ∀ j < 4,
      word d' (fw m d.dmem 176 + BitVec.ofNat 64 (32 * t' + 8 * j)) = (argsOf m).nodeW 0 t' j := by
  have xn := xnE hpre
  have cn := cwN hpre
  intro t' ht' j hj
  obtain ⟨t, i, hi, rfl⟩ : ∃ t i, i < 2 ^ (argsOf m).bR ∧ t' = t * 2 ^ (argsOf m).bR + i :=
    ⟨t' / 2 ^ (argsOf m).bR, t' % 2 ^ (argsOf m).bR, Nat.mod_lt t' (Nat.two_pow_pos _), (Nat.div_add_mod' t' _).symm⟩
  have ht : t < (argsOf m).nbk := Classical.byContradiction fun hc => by
    have := Nat.mul_le_mul_right (2 ^ (argsOf m).bR) (Nat.le_of_not_lt hc)
    rw [xn.nb] at this
    omega
  have h := hres t ht i hi j hj
  rw [hac.oT t ht, add_add, show 32 * (t * 2 ^ (argsOf m).bR) + (32 * i + 8 * j) =
    32 * (t * 2 ^ (argsOf m).bR + i) + 8 * j by omega] at h
  rw [h, hac.hs, hac.bT t ht]
  have hlt : (argsOf m).slab * t + (argsOf m).slab ≤ (argsOf m).cwLen := by
    have := Nat.mul_le_mul_left (argsOf m).slab (Nat.succ_le_of_lt ht)
    rw [Nat.mul_succ] at this
    rw [xn.cl, Nat.mul_comm (argsOf m).slab (argsOf m).nbk, Nat.mul_comm (argsOf m).nbk]
    exact this
  have hri : (argsOf m).rw * i + (argsOf m).rw ≤ (argsOf m).slab := by
    have := Nat.mul_le_mul_left (argsOf m).rw (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ] at this
    rw [xn.sl0]; exact this
  have hit := xn.it
  have hrbN : LeafHash.rbOf d' (G m + BitVec.ofNat 64 864) = 8 * (argsOf m).rw := by
    unfold LeafHash.rbOf; rw [add_add]
    show (fw m d' 1064).toNat = _
    rw [hrb, tnl (by have := xn.cb; have := hri; have := hlt; omega)]
  have himN : LeafHash.imOf d' (G m + BitVec.ofNat 64 864) = (argsOf m).img := by
    unfold LeafHash.imOf; rw [add_add]
    show (fw m d' 1072).toNat = _
    rw [him, tnl (by
      have := xn.l63
      have : (argsOf m).img ≤ (argsOf m).img * 2 ^ (argsOf m).bR := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      omega)]
  have hm' : Mapped d' (p + BitVec.ofNat 64 (8 * ((argsOf m).slab * t)) + BitVec.ofNat 64 (8 * (argsOf m).rw * i))
      (8 * (argsOf m).rw) := by
    rw [add_add]; exact hmap.shift (by rw [Nat.mul_assoc 8 (argsOf m).rw i]; omega)
  have hw : ∀ k < (argsOf m).rw, word d' (p + BitVec.ofNat 64 (8 * ((argsOf m).slab * t)) +
      BitVec.ofNat 64 (8 * (argsOf m).rw * i) + BitVec.ofNat 64 (8 * k)) =
        (argsOf m).cwM ((argsOf m).rw * (t * 2 ^ (argsOf m).bR + i) + k) := fun k hk => by
    have e : (argsOf m).rw * (t * 2 ^ (argsOf m).bR + i) + k = (argsOf m).slab * t + (argsOf m).rw * i + k := by
      rw [xn.sl0, Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm t ((argsOf m).rw * 2 ^ (argsOf m).bR)]
    rw [add_add, add_add, e]
    rw [show 8 * ((argsOf m).slab * t) + (8 * (argsOf m).rw * i + 8 * k) =
      8 * ((argsOf m).slab * t + (argsOf m).rw * i + k) by rw [Nat.mul_assoc 8 (argsOf m).rw i]; omega]
    exact hcw _ (by omega)
  rw [leaf_eq (argsOf m) (lanes_of hst) hrbN himN hm' hw]
  rfl

end

end

end X86.Pilot.WhirCommit
