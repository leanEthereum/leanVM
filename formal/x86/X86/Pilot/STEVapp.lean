module

public import X86.Pilot.STERoom2

/-!
# `Hints::extend`: the append from room, the copy and the two lengths

`vapp_of`: room at `memcpy`'s call `d1` (`Room`), the `24 k` bytes of `z`'s block copied after `y`'s entries (`d4`),
then `y`'s length set to `len + k` and `z`'s to zero (`d2`): `VApp y z k d d2 X`.
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model
  X86.Pilot.STHPush X86.Pilot.STKAt

@[expose] public section

variable [AllocModel]

section
variable {y z : BitVec 64} {k : Nat} {d d1 d4 d2 : DataMem} {X : BitVec 64 → Prop}

/-- **The append.** -/
theorem vapp_of (g : AG y z k d X) (hR : Room y k d d1 X)
    (hcp : ∀ u < 24 * k, d4.get? (ptrAt d1 y + BitVec.ofNat 64 (24 * lenAt d y) + BitVec.ofNat 64 u) =
      d1.get? (ptrAt d1 z + BitVec.ofNat 64 u))
    (hso4 : SameOutside d1 d4 (fun a => InRange (ptrAt d1 y + BitVec.ofNat 64 (24 * lenAt d y)) (24 * k) a ∨ X a))
    (hk4 : Kept d1 d4)
    (hso2 : SameOutside d4 d2 (fun a => InRange (y + BitVec.ofNat 64 16) 8 a ∨ InRange (z + BitVec.ofNat 64 16) 8 a ∨
      X a)) (hk2 : Kept d4 d2)
    (hy2 : word d2 (y + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenAt d y + k))
    (hz2 : word d2 (z + BitVec.ofNat 64 16) = 0) : VApp y z k d d2 X := by
  obtain ⟨rV, rL, rC, rE, rN, rLv, rSo, rKo⟩ := hR
  have yle := g.yv.le
  have zle := g.zv.le
  have zl := g.zl
  have hc1 := rV.le
  have c0 : capAt d1 y ≠ 0 ∨ lenAt d y + k = 0 := by omega
  -- the new block's bytes: the old block's or not data memory, so it misses data memory outside the old block
  have nO : ∀ q, (d.get? q).isSome → ¬InRange (ptrAt d y) (blkAt d y 24) q →
      ¬InRange (ptrAt d1 y) (capAt d1 y * 24) q := fun q hq ho hin => by
    obtain ⟨u, hu, rfl⟩ := PushSiteKit.of_inRange hin
    rw [rN u hu ho] at hq
    exact absurd hq (by decide)
  have oN := g.blkN
  have yO : ∀ u < 24, ¬InRange (ptrAt d y) (blkAt d y 24) (y + BitVec.ofNat 64 u) := fun u hu hin => by
    have h0 : blkAt d y 24 ≠ 0 := by unfold InRange at hin; omega
    have hc : capAt d y ≠ 0 := fun h => h0 (by simp [blkAt, h])
    obtain ⟨-, -, -, o4, -, o6⟩ := g.yv.own hc
    simp only [blkAt, hc, ↓reduceIte] at hin
    exact not_both g.yN o4 o6.symm (inRange_self hu) hin
  have zO : ∀ u < 24, ¬InRange (ptrAt d y) (blkAt d y 24) (z + BitVec.ofNat 64 u) :=
    notIn_of_sr g.Yz.symm g.zN oN
  -- `z`'s block's first `24 k` bytes miss the old and new blocks
  have zB : 0 < k → blkR d z 24 = (ptrAt d z, capAt d z * 24) ∧ capAt d z ≠ 0 := fun hk => by
    have hc : capAt d z ≠ 0 := by omega
    exact ⟨blk_of hc, hc⟩
  have zbO : ∀ u < 24 * k, ¬InRange (ptrAt d y) (blkAt d y 24) (ptrAt d z + BitVec.ofNat 64 u) := fun u hu => by
    obtain ⟨e, hc⟩ := zB (by omega)
    have YZ := g.YZ
    rw [e] at YZ
    exact notIn_of_sr YZ.symm (g.zv.own hc).2.2.2.1 oN u (by omega)
  have zbM : ∀ u < 24 * k, (d.get? (ptrAt d z + BitVec.ofNat 64 u)).isSome := fun u hu => by
    obtain ⟨e, hc⟩ := zB (by omega)
    exact (g.zv.own hc).2.2.1 u (by omega)
  have zbK : ∀ u < 24 * k, d1.get? (ptrAt d z + BitVec.ofNat 64 u) = d.get? (ptrAt d z + BitVec.ofNat 64 u) :=
    fun u hu => rSo _ fun h => by
      obtain ⟨e, hc⟩ := zB (by omega)
      obtain ⟨-, -, -, o4, o5, -⟩ := g.zv.own hc
      have yZ := g.yZ
      rw [e] at yZ
      rcases h with h | h | h | h | h
      · exact not_both g.yN o4 ((yZ (by simp) (by dsimp only; omega)).mono (Nat.le_refl _) (Nat.le_refl _))
          h (inRange_self (by omega))
      · exact zbO u hu h
      · exact nO _ (zbM u hu) (zbO u hu) h
      · exact not_inRange_of_apart o5 o4 base_nw (by omega) h
      · have := g.ZX u
        rw [e] at this
        exact this (by dsimp only; omega) h
  -- `z`'s header's first sixteen bytes and `y`'s kept throughout
  have hk1 : ∀ {a : BitVec 64}, (d.get? a).isSome → ¬InRange y 24 a → ¬InRange (ptrAt d y) (blkAt d y 24) a →
      ¬InRange base size a → ¬X a → d1.get? a = d.get? a := fun ha h1 h2 h3 h4 => rSo _ fun h => by
    rcases h with h | h | h | h | h
    · exact h1 h
    · exact h2 h
    · exact nO _ ha h2 h
    · exact h3 h
    · exact h4 h
  have zK1 : ∀ u < 24, d1.get? (z + BitVec.ofNat 64 u) = d.get? (z + BitVec.ofNat 64 u) := fun u hu =>
    hk1 (g.zM u hu) (not_inRange_of_apart g.yz.symm g.zN g.yN hu) (zO u hu)
      (not_inRange_of_apart g.zG g.zN base_nw hu) (g.zX u hu)
  have pz1 : ptrAt d1 z = ptrAt d z := (hdr_at (x := z) (x' := z) zK1 (Nat.le_refl _)).2.1
  rw [pz1] at hcp
  -- bytes of the new block below `24 (len + k)`, and both headers, miss the writes after `d1`
  have nbH : ∀ u < capAt d1 y * 24, ¬InRange y 24 (ptrAt d1 y + BitVec.ofNat 64 u) ∧
      ¬InRange z 24 (ptrAt d1 y + BitVec.ofNat 64 u) ∧ ¬X (ptrAt d1 y + BitVec.ofNat 64 u) := fun u hu => by
    have hc : capAt d1 y ≠ 0 := by omega
    obtain ⟨-, -, -, o4, -, o6⟩ := rV.own hc
    refine ⟨not_inRange_of_apart o6 o4 g.yN hu, fun h => ?_, fun h => ?_⟩
    · obtain ⟨v, hv, e⟩ := PushSiteKit.of_inRange h
      exact nO _ (by rw [e]; exact g.zM v hv) (by rw [e]; exact zO v hv) (inRange_self hu)
    · have hd := g.Xd _ h
      by_cases ho : InRange (ptrAt d y) (blkAt d y 24) (ptrAt d1 y + BitVec.ofNat 64 u)
      · obtain ⟨v, hv, e⟩ := PushSiteKit.of_inRange ho
        have h0 : blkAt d y 24 ≠ 0 := by omega
        rw [e] at h
        exact g.YX v (by simp only [blkR]; exact hv) h
      · rw [rN u hu ho] at hd
        exact absurd hd (by decide)
  -- the copy's destination lies in the new block
  have dIn : ∀ q, InRange (ptrAt d1 y + BitVec.ofNat 64 (24 * lenAt d y)) (24 * k) q →
      ∃ u < capAt d1 y * 24, q = ptrAt d1 y + BitVec.ofNat 64 u := fun q h => by
    have hk0 : 0 < k := by unfold InRange at h; omega
    have hc : capAt d1 y ≠ 0 := by omega
    obtain ⟨-, -, -, o4, -, -⟩ := rV.own hc
    have o4' := o4
    unfold NoWrap at o4'
    have e1 : (ptrAt d1 y + BitVec.ofNat 64 (24 * lenAt d y)).toNat = (ptrAt d1 y).toNat + 24 * lenAt d y :=
      toNat_add_ofNat _ _ (by omega)
    exact PushSiteKit.of_inRange (inR_sub o4 (by unfold NoWrap; omega) (by omega) (by omega) h)
  -- the length words lie in the headers
  have s16 : ∀ {w : BitVec 64} {q : BitVec 64}, NoWrap w 24 → InRange (w + BitVec.ofNat 64 16) 8 q →
      InRange w 24 q := fun {w} {q} hN h => by
    have hN' := hN
    unfold NoWrap at hN'
    exact inR_sub hN (hN.shift (o := 16) (by omega) (by omega)) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by rw [toNat_add_ofNat _ _ (by omega)]; omega) h
  -- what misses the copy and the two writes is as at `d1`
  have k12 : ∀ q, (∀ u < capAt d1 y * 24, q ≠ ptrAt d1 y + BitVec.ofNat 64 u) →
      ¬InRange (y + BitVec.ofNat 64 16) 8 q → ¬InRange (z + BitVec.ofNat 64 16) 8 q → ¬X q →
      d2.get? q = d1.get? q := fun q h1 h2 h3 h4 => by
    rw [hso2 q fun h => ?_, hso4 q fun h => ?_]
    · rcases h with h | h
      · obtain ⟨u, hu, e⟩ := dIn q h
        exact h1 u hu e
      · exact h4 h
    · rcases h with h | h | h
      · exact h2 h
      · exact h3 h
      · exact h4 h
  -- bytes data memory at `d` outside the old block miss the new one
  have offN : ∀ q, (d.get? q).isSome → ¬InRange (ptrAt d y) (blkAt d y 24) q →
      ∀ u < capAt d1 y * 24, q ≠ ptrAt d1 y + BitVec.ofNat 64 u := fun q hq ho u hu e => by
    rw [e] at hq ho
    exact nO _ hq ho (inRange_self hu)
  -- the new block's bytes outside the copy's destination
  have nb12 : ∀ u < capAt d1 y * 24, (∀ v < 24 * k, u ≠ 24 * lenAt d y + v) →
      d2.get? (ptrAt d1 y + BitVec.ofNat 64 u) = d1.get? (ptrAt d1 y + BitVec.ofNat 64 u) := fun u hu hv => by
    obtain ⟨n1, n2, n3⟩ := nbH u hu
    have hc : capAt d1 y ≠ 0 := by omega
    obtain ⟨-, -, -, o4, -, -⟩ := rV.own hc
    have o4' := o4
    unfold NoWrap at o4'
    rw [hso2 _ fun h => ?_, hso4 _ fun h => ?_]
    · rcases h with h | h
      · obtain ⟨v, hv', e⟩ := PushSiteKit.of_inRange h
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at e
        have := congrArg BitVec.toNat e
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
        exact hv v hv' (by omega)
      · exact n3 h
    · rcases h with h | h | h
      · exact n1 (s16 g.yN h)
      · exact n2 (s16 g.zN h)
      · exact n3 h
  have yK : ∀ u < 16, d2.get? (y + BitVec.ofNat 64 u) = d1.get? (y + BitVec.ofNat 64 u) := fun u hu => by
    have yN' := g.yN
    unfold NoWrap at yN'
    refine k12 _ (offN _ (g.yM u (by omega)) (yO u (by omega))) (fun h => ?_)
      (fun h => not_inRange_of_apart g.yz g.yN g.zN (by omega) (s16 g.zN h)) (g.yX u (by omega))
    rw [inRange_iff (g.yN.shift (o := 16) (by omega) (by omega)), toNat_add_ofNat _ _ (by omega),
      toNat_add_ofNat _ _ (by omega)] at h
    omega
  have zK : ∀ u < 16, d2.get? (z + BitVec.ofNat 64 u) = d1.get? (z + BitVec.ofNat 64 u) := fun u hu => by
    have zN' := g.zN
    unfold NoWrap at zN'
    refine k12 _ (offN _ (g.zM u (by omega)) (zO u (by omega)))
      (fun h => not_inRange_of_apart g.yz.symm g.zN g.yN (by omega) (s16 g.yN h)) (fun h => ?_) (g.zX u (by omega))
    rw [inRange_iff (g.zN.shift (o := 16) (by omega) (by omega)), toNat_add_ofNat _ _ (by omega),
      toNat_add_ofNat _ _ (by omega)] at h
    omega
  have cy : word d2 y = word d1 y := by
    have := word_congr (d := d1) (d' := d2) (a := y) fun u hu => yK u (by omega)
    exact this
  have py : ptrAt d2 y = ptrAt d1 y := word_shift fun u hu => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact yK _ (by omega)
  have cz : word d2 z = word d1 z := word_congr fun u hu => zK u (by omega)
  have pz : ptrAt d2 z = ptrAt d1 z := word_shift fun u hu => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact zK _ (by omega)
  have cap2 : capAt d2 y = capAt d1 y := by unfold capAt; rw [cy]
  have hl2 : ∀ a, live d2 a = live d1 a := fun a => by
    rw [live_congr fun i hi => k12 _ (fun u hu e => ?_) (fun h => ?_) (fun h => ?_) fun h => g.XG _ h
      (inRange_self hi)]
    · have hc : capAt d1 y ≠ 0 := by omega
      obtain ⟨-, -, -, o4, o5, -⟩ := rV.own hc
      exact not_inRange_of_apart o5 o4 base_nw hu (by rw [← e]; exact inRange_self hi)
    · exact not_inRange_of_apart g.yG.symm base_nw g.yN hi (s16 g.yN h)
    · exact not_inRange_of_apart g.zG.symm base_nw g.zN hi (s16 g.zN h)
  have len2 : lenAt d2 y = lenAt d y + k := by
    unfold lenAt
    rw [hy2, BitVec.toNat_ofNat]
    have := rV.capOk
    exact Nat.mod_eq_of_lt (by omega)
  have kept : Kept d1 d2 := fun q h => hk2 q (hk4 q h)
  refine ⟨⟨by rw [len2, cap2]; exact rC, by rw [cap2]; exact rV.capOk, fun h0 => ?_⟩, len2, ?_,
    by rw [cap2, py]; exact rN,
    fun a ha hb => ?_, cz.trans (word_congr fun u hu => zK1 u (by omega)), pz.trans pz1, by unfold lenAt; rw [hz2]; rfl,
    fun q hq => ?_, fun q hq h => kept q (rKo q hq h)⟩
  · rw [cap2] at h0 ⊢
    rw [py]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := rV.own h0
    exact ⟨o1, by rw [hl2]; exact o2, o3.of_kept kept, o4, o5, o6⟩
  · rw [py]
    refine elems_app (fun u hu => ?_) (fun u hu => ?_)
    · rw [nb12 u (by omega) (fun v hv => by omega)]
      exact rE u hu
    · obtain ⟨b1, b2, b3⟩ := nbH (24 * lenAt d y + u) (by omega)
      have e : ptrAt d1 y + BitVec.ofNat 64 (24 * lenAt d y) + BitVec.ofNat 64 u =
          ptrAt d1 y + BitVec.ofNat 64 (24 * lenAt d y + u) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hso2 _ fun h => by
        rw [e] at h
        rcases h with h | h | h
        · exact b1 (s16 g.yN h)
        · exact b2 (s16 g.zN h)
        · exact b3 h, hcp u hu, zbK u hu]
  · rw [cap2, py] at hb
    rw [hl2]
    exact rLv a ha hb
  · rw [k12 q (fun u hu e => hq (.inr (.inr (.inr (.inl (by rw [py, cap2, e]; exact inRange_self hu))))))
      (fun h => hq (.inl (s16 g.yN h))) (fun h => hq (.inr (.inl (s16 g.zN h))))
      (fun h => hq (.inr (.inr (.inr (.inr (.inr h))))))]
    refine rSo q fun h => hq ?_
    rcases h with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl (by rw [py, cap2]; exact h))))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr h))))

end

end

end X86.Pilot.STE
