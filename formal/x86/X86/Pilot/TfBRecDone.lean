module

public import X86.Pilot.TfBRecKit

/-!
# `transform_block`: chunk `j` done

After the recursive call for chunk `j` (`RecGeo`, the callee's `Post`): chunks `0..j + 1` final with their digests
(`done150`). Chunk `j`'s words are the callee's `tic` (layer `layer + g`, index `index 2^g + j`), the other chunks and
digests untouched (`RecGeo.missBlk`, `missOut`), their digests kept (`leafH_congr`), chunk `j`'s digests the block's
(`leafH_shift`).
-/

namespace X86.Pilot.TfB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TransformCache X86.Pilot.LeafHash

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **Chunk `j` done.** -/
theorem done150 {m m' : MachineData} {d d2 : DataMem} (hpre : Pre m) {j : Nat} (hR : RecGeo m m' j)
    (hr' : rOf m' = rOf m - gOf m) (hly' : 1 ≤ rOf m - gOf m → layOf m' = layOf m + gOf m)
    (hnnN : nnOf m' = nnOf m) (hself' : selfOf m' = selfOf m)
    (hidx : idxOf m' = idxOf m * BitVec.ofNat 64 (2 ^ gOf m) + BitVec.ofNat 64 j) (hhs : hsOf m' = hsOf m)
    (hblk' : blkOf m' = blkAt m (j * subOf m)) (hout' : outOf m' = outOf m + BitVec.ofNat 64 (32 * (j * rowsC m)))
    (hdone : Done m j d) (hd : SameOutside m.dmem d (Fr m)) (hw : SameOutside d m'.dmem (InRange (Bm m) 40))
    (hT : ∀ i < lenOf m', X86.word d2 (blkAt m' i) = T m' i)
    (hdig : ∀ i < 2 ^ rOf m', ∀ q < 4, X86.word d2 (outOf m' + BitVec.ofNat 64 (32 * i + 8 * q)) =
      (X86.Model.Keccak.lane (leafH d2 (hsOf m') (blkOf m') i) q).toBitVec)
    (hfr2 : SameOutside m'.dmem d2 (Fr m')) : Done m (j + 1) d2 := by
  have g := hpre.geo
  have gs := g.sp
  have gw := g.w
  have gb := g.b
  have gws := g.ws
  have gt := g.top
  obtain ⟨rM, rN, rG, rB, rO⟩ := hpre.bm
  obtain ⟨hW, hsl, hjr⟩ := hR.nums hpre
  have hsub := hpre.sub
  have hs1 := hsub.2.2.2.2
  have hlen := hpre.lenLt
  have hbN := hpre.bNw
  have hoN := hpre.oNw
  unfold NoWrap at hbN hoN
  have rNn : (Bm m).toNat + 216 ≤ 2 ^ 64 := rN
  have rN40 : NoWrap (Bm m) 40 := rN.mono (by omega)
  have rB40 : Apart (blkOf m) (8 * lenOf m) (Bm m) 40 :=
    apart_sub rB.symm (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by omega)
  have rO40 : Apart (outOf m) (oN m) (Bm m) 40 :=
    apart_sub rO.symm (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by omega)
  have hoNm : oN m = 32 * 2 ^ rOf m := rfl
  have hwin : ∀ q, InRange (Bm m) 40 q → Fr m q := fun q h => .inr (.inr (.inl
    (inR_sub (hpre.wNw.mono (by unfold wN; omega)) (by unfold NoWrap; omega) (by omega) (by omega) h)))
  have hf1 : SameOutside m.dmem m'.dmem (Fr m) := (hd.trans hw).mono fun q h => h.elim id (hwin q)
  have hS : SameOutside d d2 (fun q => InRange (Bm m) 40 q ∨ Fr m' q) := hw.trans hfr2
  have hf2 : SameOutside m.dmem d2 (Fr m) := (hf1.trans hfr2).mono fun q h => h.elim id (hR.fr hpre)
  -- block and `out` bytes off chunk `j`
  have keepB : ∀ i, i < 8 * lenOf m → (i < 8 * (j * subOf m) ∨ 8 * (j * subOf m + subOf m) ≤ i) →
      ¬(InRange (Bm m) 40 (blkOf m + BitVec.ofNat 64 i) ∨ Fr m' (blkOf m + BitVec.ofNat 64 i)) := fun i hi hj h =>
    h.elim (fun h => not_inRange_of_apart rB40 hpre.bNw rN40 hi h) (hR.missBlk hpre hi hj)
  have keepO : ∀ i, i < oN m → (i < 32 * (j * rowsC m) ∨ 32 * (j * rowsC m + rowsC m) ≤ i) →
      ¬(InRange (Bm m) 40 (outOf m + BitVec.ofNat 64 i) ∨ Fr m' (outOf m + BitVec.ofNat 64 i)) := fun i hi hj h =>
    h.elim (fun h => not_inRange_of_apart rO40 hpre.oNw rN40 hi h) (hR.missOut hpre hi hj)
  have wB : ∀ t, t < lenOf m → (t + 1 ≤ j * subOf m ∨ j * subOf m + subOf m ≤ t) →
      X86.word d2 (blkAt m t) = X86.word d (blkAt m t) := fun t ht htj => hS.word fun b hb => by
    unfold blkAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact keepB _ (by omega) (by omega)
  have hsubR : subOf m = nnOf m * rowsC m := rfl
  have hrbm : rbOf m.dmem (hsOf m) = 8 * nnOf m := hpre.rb
  have hrbd : rbOf d (hsOf m) = 8 * nnOf m := by
    unfold rbOf; rw [hpre.hs.word hpre hd (o := 200) (by omega)]; exact hrbm
  have hrb2 : rbOf d2 (hsOf m) = 8 * nnOf m := by
    unfold rbOf; rw [hpre.hs.word hpre hf2 (o := 200) (by omega)]; exact hrbm
  refine ⟨fun c hc t ht => ?_, fun i hi hji => ?_, fun i hi q hq => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | rfl
    · have h1 := Nat.mul_le_mul_right (subOf m) (Nat.succ_le_of_lt hc)
      rw [Nat.succ_mul] at h1
      rw [wB _ (by omega) (.inl (by omega))]
      exact hdone.fin c hc t ht
    · have hbt : blkAt m' t = blkAt m (c * subOf m + t) := by
        show blkOf m' + _ = _
        rw [hblk']; unfold blkAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
      rw [← hbt, hT t (by rw [hR.len]; exact ht)]
      unfold T TC
      rw [hnnN, hr', hidx]
      have hin : ∀ i < nnOf m * 2 ^ (rOf m - gOf m), X86.word m'.dmem (blkAt m' i) = F1 m (c * subOf m + i) :=
        fun i hi => by
          have hbi : blkAt m' i = blkAt m (c * subOf m + i) := by
            show blkOf m' + _ = _
            rw [hblk']; unfold blkAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
          have hci : c * subOf m + i < lenOf m := by have : i < subOf m := hi; omega
          rw [hbi, hw.word fun b hb => by
            unfold blkAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            exact fun h => not_inRange_of_apart rB40 hpre.bNw rN40 (by omega) h]
          exact hdone.rest _ hci (by omega)
      have hlay : tic (tw m') (nnOf m) (rOf m - gOf m) (layOf m') (idxOf m * BitVec.ofNat 64 (2 ^ gOf m) +
          BitVec.ofNat 64 c) (fun i => X86.word m'.dmem (blkAt m' i)) t = tic (tw m') (nnOf m) (rOf m - gOf m)
          (layOf m + gOf m) (idxOf m * BitVec.ofNat 64 (2 ^ gOf m) + BitVec.ofNat 64 c)
          (fun i => X86.word m'.dmem (blkAt m' i)) t := by
        rcases Nat.eq_zero_or_pos (rOf m - gOf m) with h0 | h0
        · rw [h0]; rfl
        · rw [hly' h0]
      rw [hlay, TransformCache.tic_tw (tw m') (tw m) (nnOf m) (rOf m - gOf m) (layOf m + gOf m)
        (fun j' hj' x => ?_)]
      · exact TransformCache.tic_congr _ _ _ _ _ _ _ hin t ht
      · unfold tw
        rw [hself']
        have hrj : gOf m + j' < rOf m := by omega
        rw [Nat.add_assoc]
        exact TransformCache.twv_congr hf1 (fun i hi => hpre.self.notFr hpre hi)
          (fun i hi => (hpre.rows (gOf m + j') hrj).notFr hpre hi) x
  · rw [wB _ hi (.inr (by rw [Nat.succ_mul] at hji; omega))]
    exact hdone.rest i hi (by rw [Nat.succ_mul] at hji; omega)
  · have hpr : 2 ^ rOf m < 2 ^ 60 := Nat.pow_lt_pow_right (by omega) (hpre.rLt)
    rcases Nat.lt_or_ge i (j * rowsC m) with hij | hij
    · have e1 : X86.word d2 (outOf m + BitVec.ofNat 64 (32 * i + 8 * q)) =
          X86.word d (outOf m + BitVec.ofNat 64 (32 * i + 8 * q)) := hS.word fun b hb => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact keepO _ (by omega) (.inl (by omega))
      rw [e1, hdone.dig i hij q hq]
      refine congrArg (fun h => (X86.Model.Keccak.lane h q).toBitVec) (leafH_congr hS (fun o ho h => ?_)
        fun o ho => ?_).symm
      · rcases h with h | h
        · exact not_inRange_of_apart (apart_sub hpre.hs.w (Nat.le_refl _) (Nat.le_refl _) (by omega)
            (by unfold wN; omega)) hpre.hs.nw (rN.mono (by omega)) ho h
        · exact (hpre.hs.to hR.k ⟨by rw [hR.b]; omega, by rw [hR.b, hR.len]; omega⟩
            ⟨by rw [hR.o]; omega, by rw [hR.o, hR.oNeq]; omega⟩
            ⟨by have := hR.pre.geo.w; have := hR.wle; rw [hR.sp] at *; omega,
              by have := hR.pre.geo.w; have := hR.pre.geo.sp; rw [hR.sp] at *; unfold wN; omega⟩).notFr
            hR.pre ho h
      · rw [hrbd] at ho ⊢
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have h1 := Nat.mul_le_mul_left (nnOf m) (Nat.succ_le_of_lt hij)
        rw [Nat.mul_succ] at h1
        have h2 : nnOf m * (j * rowsC m) = j * subOf m := by rw [hsubR, Nat.mul_left_comm]
        have h3 : 8 * nnOf m * i = 8 * (nnOf m * i) := Nat.mul_assoc _ _ _
        exact keepB _ (by omega) (.inl (by omega))
    · have hi' : i - j * rowsC m < 2 ^ rOf m' := by
        rw [hr']
        have e : (j + 1) * rowsC m = j * rowsC m + rowsC m := by rw [Nat.add_mul, Nat.one_mul]
        have : rowsC m = 2 ^ (rOf m - gOf m) := rfl
        omega
      have e1 := hdig (i - j * rowsC m) hi' q hq
      rw [hout', BitVec.add_assoc, ← BitVec.ofNat_add,
        show 32 * (j * rowsC m) + (32 * (i - j * rowsC m) + 8 * q) = 32 * i + 8 * q by omega, hhs, hblk'] at e1
      rw [e1]
      unfold blkAt
      have h2 : 8 * (j * subOf m) = rbOf d2 (hsOf m) * (j * rowsC m) := by
        rw [hrb2, hsubR, Nat.mul_assoc, Nat.mul_left_comm j]
      rw [h2, leafH_shift, show j * rowsC m + (i - j * rowsC m) = i by omega]

end

end

end X86.Pilot.TfB
