module

public import X86.Pilot.STEInv5
public import X86.Pilot.STEVapp

/-!
# `Hints::extend`: a turn in the hints' terms

`AH m t i d`: back from turn `t`'s `Hints::stream`, `self` holds `hApp H name []` (`H` the hints after `t` turns,
`name` `other`'s stream `t`'s), its stream `i` the one named. `ag_of`: the two stream headers' geometry (`AG`) for the
append; `hsx_fin`: after the append, the hints after `t + 1` turns.
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model
  X86.Pilot.STHPush X86.Pilot.STKAt

@[expose] public section

variable [AllocModel] (K : Nat) (o : BitVec 64) (hs os : List Strm)

/-- `self` after turn `t`'s `Hints::stream`. -/
def H1 (t : Nat) : List Strm := hApp (hExt hs (os.take t)) (os.getD t ([], [])).1 []

/-- **Back from turn `t`'s `Hints::stream`.** -/
structure AH (m : MachineData) (t i : Nat) (d : DataMem) : Prop where
  ht : t < os.length
  hx : HSx K o hs os m (H1 hs os t) (oAt os t) d
  hi : i < (H1 hs os t).length
  app : ∀ es, hApp (hExt hs (os.take t)) (os.getD t ([], [])).1 es = appI (H1 hs os t) i es

/-- Turn `t`'s entry count. -/
def kOf (t : Nat) : Nat := (os.getD t ([], [])).2.length

variable {K o hs os}

omit [AllocModel] in
theorem getD_eq {t : Nat} (ht : t < os.length) : os.getD t ([], []) = os[t] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
  rfl

omit [AllocModel] in
theorem oAt_getD {t : Nat} (ht : t < os.length) :
    (oAt os t)[t]'(by rw [oAt_length]; exact ht) = os.getD t ([], []) := by
  rw [oAt_get ht, getD_eq ht]

section
variable {m : MachineData} {t i : Nat} {d : DataMem}

/-- **The append's geometry.** -/
theorem ag_of (hsz : 0 < size) (hp : Pre K o hs os m) (ha : AH K o hs os m t i d) :
    AG (sA d (selfOf m) i) (sA d o t) (kOf os t) d (InRange (W K m) (stack + K)) := by
  have F := hp.far hsz
  have hx := ha.hx
  have hi := ha.hi
  have ht : t < (oAt os t).length := by rw [oAt_length]; exact ha.ht
  obtain ⟨-, -, -, hL, h5⟩ := sepx hx.sep
  obtain ⟨-, -, hle, hb, mV, nV, gV, eS⟩ := hgeo hx.self hi
  obtain ⟨-, -, hle', hb', mO, nO, gO, eZ⟩ := hgeo hx.oth ht
  obtain ⟨-, -, hent⟩ := hintsAt_iff.mp hx.self
  obtain ⟨-, -, yst⟩ := hent i hi
  obtain ⟨-, -, oent⟩ := hintsAt_iff.mp hx.oth
  obtain ⟨-, -, zst⟩ := oent t ht
  have wN' : NoWrap (W K m) (stack + K) := hp.stk.wNw.mono (by omega)
  have mY : blkR d (sA d (selfOf m) i) 24 ∈ hBlksOf d (selfOf m) (H1 hs os t) ++ hBlksOf d o (oAt os t) :=
    List.mem_append_left _ (mem_O hi)
  have mZ : blkR d (sA d o t) 24 ∈ hBlksOf d (selfOf m) (H1 hs os t) ++ hBlksOf d o (oAt os t) :=
    List.mem_append_right _ (mem_O ht)
  have mV' : blkR d (selfOf m) 48 ∈ hBlksOf d (selfOf m) (H1 hs os t) ++ hBlksOf d o (oAt os t) :=
    List.mem_append_left _ mem_blk0
  have mO' : blkR d o 48 ∈ hBlksOf d (selfOf m) (H1 hs os t) ++ hBlksOf d o (oAt os t) :=
    List.mem_append_right _ mem_blk0
  have cross : ∀ a ∈ hBlksOf d (selfOf m) (H1 hs os t), ∀ b ∈ hBlksOf d o (oAt os t), SR a b :=
    (List.pairwise_append.mp hL).2.2
  have vo : SR (blkR d (selfOf m) 48) (blkR d o 48) := cross _ mem_blk0 _ mem_blk0
  rw [hb, hb'] at vo
  have offW : ∀ r ∈ hBlksOf d (selfOf m) (H1 hs os t) ++ hBlksOf d o (oAt os t), ∀ u < r.2,
      ¬InRange (W K m) (stack + K) (r.1 + BitVec.ofNat 64 u) := fun r hr u hu => by
    obtain ⟨b1, b2, -, -⟩ := hsx_bk hx hr
    have h0 : r.2 ≠ 0 := by omega
    exact not_inRange_of_apart ((b2 h0 (by omega)).mono (Nat.le_refl _) (by omega)) (b1 h0).2.1 wN' hu
  have zl : lenAt d (sA d o t) = kOf os t := by
    have := zst.2.1
    unfold sA
    rw [this]
    unfold kOf
    rw [oAt_getD ha.ht]
  have sAe : ∀ {w : BitVec 64} {j u : Nat},
      sA d w j + BitVec.ofNat 64 u = ptrAt d w + BitVec.ofNat 64 (48 * j + 24 + u) :=
    fun {w j u} => by
      unfold sA hEnt
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]
  have yG : Apart (sA d (selfOf m) i) 24 base size := by unfold Apart at gV ⊢; omega
  have zG : Apart (sA d o t) 24 base size := by unfold Apart at gO ⊢; omega
  have yz : Apart (sA d (selfOf m) i) 24 (sA d o t) 24 := by
    have := vo (by dsimp only; omega) (by dsimp only; omega)
    unfold Apart at this ⊢
    dsimp only at this
    omega
  refine ⟨yst.1, zst.1, zl, (sub_ok mV nV (by omega) (by omega)).1, sN hx.self hi, yG,
    (sub_ok mO nO (by omega) (by omega)).1, sN hx.oth ht, zG, yz, srS hx.oth ht (cross _ (mem_O hi) _ mem_blk0),
    SR.symm (srS hx.self hi (SR.symm (cross _ mem_blk0 _ (mem_O ht)))), cross _ (mem_O hi) _ (mem_O ht),
    fun u hu h => ?_, fun u hu h => ?_, offW _ mY, offW _ mZ, fun q h => ?_, fun q h hg => ?_⟩
  · have := offW _ mV' (48 * i + 24 + u) (by rw [hb]; dsimp only; omega)
    rw [hb] at this
    exact this (by rw [← sAe]; exact h)
  · have := offW _ mO' (48 * t + 24 + u) (by rw [hb']; dsimp only; omega)
    rw [hb'] at this
    exact this (by rw [← sAe]; exact h)
  · obtain ⟨u, hu, rfl⟩ := PushSiteKit.of_inRange h
    exact winM hp hx u (by omega)
  · exact not_both wN' base_nw (hp.stk.wG.mono (by omega) (Nat.le_refl _)) h hg

/-- **After the append**: the hints after `t + 1` turns. -/
theorem hsx_fin (hsz : 0 < size) (hp : Pre K o hs os m) (ha : AH K o hs os m t i d) {d2 : DataMem}
    (va : VApp (sA d (selfOf m) i) (sA d o t) (kOf os t) d d2 (InRange (W K m) (stack + K))) :
    HSx K o hs os m (hExt hs (os.take (t + 1))) (oAt os (t + 1)) d2 := by
  have ht' : t < (oAt os t).length := by rw [oAt_length]; exact ha.ht
  have va' : VApp (sA d (selfOf m) i) (sA d o t) ((oAt os t)[t]'ht').2.length d d2 (InRange (W K m) (stack + K)) := by
    rw [oAt_getD ha.ht]
    exact va
  have h := hsx_app hsz hp ha.hx ha.hi ht' va'
  rw [oAt_getD ha.ht, ← ha.app] at h
  unfold emp at h
  rw [← oAt_succ ha.ht] at h
  rw [hExt_succ hs os ha.ht, ← getD_eq ha.ht]
  exact h

end

end

end X86.Pilot.STE
