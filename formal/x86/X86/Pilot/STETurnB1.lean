module

public import X86.Pilot.STETurnB0
public import X86.Pilot.Memcpy

/-!
# `Hints::extend`: a turn's `memcpy`

`mc_pre`: at `memcpy`'s call (RDI after `y`'s entries in its block, RSI `z`'s block, RDX `24 k`), with room
(`Room`), its precondition; `mc_post`: its postcondition as `P38`'s copy facts.
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Model X86.Pilot.STHPush X86.Pilot.STKAt

@[expose] public section

theorem bytes_get {d d' : DataMem} {a a' : BitVec 64} {n : Nat} (h : bytesOf d' a' n = bytesOf d a n)
    (hm : Mapped d a n) (hm' : Mapped d' a' n) :
    ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) := by
  intro i hi
  have e := congrArg (fun l => l[i]?) h
  simp only [bytesOf, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq] at e
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i hi)
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp (hm' i hi)
  rw [hb, hb'] at e ⊢
  simp only [Option.getD_some] at e
  rw [e]

variable [AllocModel] {K : Nat} {o : BitVec 64} {hs os : List Strm}

section
variable {m mc : MachineData} {t i : Nat} {d : DataMem}

/-- The facts about the copy's ranges at `memcpy`'s call. -/
theorem mc_geo (g : AG (sA d (selfOf m) i) (sA d o t) (kOf os t) d (InRange (W K m) (stack + K)))
    (hR : Room (sA d (selfOf m) i) (kOf os t) d mc.dmem (InRange (W K m) (stack + K))) (hk0 : 0 < kOf os t) :
    Mapped mc.dmem (ptrAt mc.dmem (sA d (selfOf m) i) + BitVec.ofNat 64 (24 * lenAt d (sA d (selfOf m) i)))
        (24 * kOf os t) ∧
      NoWrap (ptrAt mc.dmem (sA d (selfOf m) i) + BitVec.ofNat 64 (24 * lenAt d (sA d (selfOf m) i))) (24 * kOf os t) ∧
      Mapped mc.dmem (ptrAt d (sA d o t)) (24 * kOf os t) ∧ NoWrap (ptrAt d (sA d o t)) (24 * kOf os t) ∧
      Apart (ptrAt mc.dmem (sA d (selfOf m) i) + BitVec.ofNat 64 (24 * lenAt d (sA d (selfOf m) i))) (24 * kOf os t)
        (ptrAt d (sA d o t)) (24 * kOf os t) ∧
      ptrAt mc.dmem (sA d o t) = ptrAt d (sA d o t) ∧
      (∀ u < 24 * kOf os t, mc.dmem.get? (ptrAt d (sA d o t) + BitVec.ofNat 64 u) =
        d.get? (ptrAt d (sA d o t) + BitVec.ofNat 64 u)) ∧
      (∀ u < 24 * kOf os t, InRange (ptrAt d (sA d (selfOf m) i)) (blkAt d (sA d (selfOf m) i) 24)
        (ptrAt mc.dmem (sA d (selfOf m) i) + BitVec.ofNat 64 (24 * lenAt d (sA d (selfOf m) i)) +
          BitVec.ofNat 64 u) ∨ d.get? (ptrAt mc.dmem (sA d (selfOf m) i) +
          BitVec.ofNat 64 (24 * lenAt d (sA d (selfOf m) i)) + BitVec.ofNat 64 u) = none) := by
  obtain ⟨rV, rL, rC, rE, rN, rLv, rSo, rKo⟩ := hR
  have yle := g.yv.le
  have zle := g.zv.le
  have zl := g.zl
  have hc1 := rV.le
  have hc0 : capAt mc.dmem (sA d (selfOf m) i) ≠ 0 := by omega
  obtain ⟨-, -, o3, o4, -, -⟩ := rV.own hc0
  have o4' := o4
  unfold NoWrap at o4'
  have e1 : (ptrAt mc.dmem (sA d (selfOf m) i) + BitVec.ofNat 64 (24 * lenAt d (sA d (selfOf m) i))).toNat =
      (ptrAt mc.dmem (sA d (selfOf m) i)).toNat + 24 * lenAt d (sA d (selfOf m) i) := toNat_add_ofNat _ _ (by omega)
  obtain ⟨dM, dN⟩ := sub_ok o3 o4 (b := ptrAt mc.dmem (sA d (selfOf m) i) +
    BitVec.ofNat 64 (24 * lenAt d (sA d (selfOf m) i))) (n := 24 * kOf os t) (by omega) (by omega)
  have hzc : capAt d (sA d o t) ≠ 0 := by omega
  obtain ⟨-, -, z3, z4, z5, -⟩ := g.zv.own hzc
  have oN := g.blkN
  have nO : ∀ q, (d.get? q).isSome → ¬InRange (ptrAt d (sA d (selfOf m) i)) (blkAt d (sA d (selfOf m) i) 24) q →
      ¬InRange (ptrAt mc.dmem (sA d (selfOf m) i)) (capAt mc.dmem (sA d (selfOf m) i) * 24) q := fun q hq ho hin => by
    obtain ⟨u, hu, rfl⟩ := PushSiteKit.of_inRange hin
    rw [rN u hu ho] at hq
    exact absurd hq (by decide)
  have YZ := g.YZ
  rw [blk_of (e := 24) hzc] at YZ
  have zbO : ∀ u < 24 * kOf os t, ¬InRange (ptrAt d (sA d (selfOf m) i)) (blkAt d (sA d (selfOf m) i) 24)
      (ptrAt d (sA d o t) + BitVec.ofNat 64 u) := fun u hu => notIn_of_sr YZ.symm z4 oN u (by omega)
  have yZ := g.yZ
  rw [blk_of (e := 24) hzc] at yZ
  have ZX := g.ZX
  rw [blk_of (e := 24) hzc] at ZX
  have zbK : ∀ u < 24 * kOf os t, mc.dmem.get? (ptrAt d (sA d o t) + BitVec.ofNat 64 u) =
      d.get? (ptrAt d (sA d o t) + BitVec.ofNat 64 u) := fun u hu => rSo _ fun h => by
    rcases h with h | h | h | h | h
    · exact not_both g.yN z4 ((yZ (by simp) (by dsimp only; omega)).mono (Nat.le_refl _) (Nat.le_refl _))
        h (inRange_self (by omega))
    · exact zbO u hu h
    · exact nO _ (z3 u (by omega)) (zbO u hu) h
    · exact not_inRange_of_apart z5 z4 base_nw (by omega) h
    · exact ZX u (by dsimp only; omega) h
  have zO : ∀ u < 24, ¬InRange (ptrAt d (sA d (selfOf m) i)) (blkAt d (sA d (selfOf m) i) 24)
      (sA d o t + BitVec.ofNat 64 u) := notIn_of_sr g.Yz.symm g.zN oN
  have zK1 : ∀ u < 24, mc.dmem.get? (sA d o t + BitVec.ofNat 64 u) = d.get? (sA d o t + BitVec.ofNat 64 u) :=
    fun u hu => rSo _ fun h => by
      rcases h with h | h | h | h | h
      · exact not_inRange_of_apart g.yz.symm g.zN g.yN hu h
      · exact zO u hu h
      · exact nO _ (g.zM u hu) (zO u hu) h
      · exact not_inRange_of_apart g.zG g.zN base_nw hu h
      · exact g.zX u hu h
  have pz1 : ptrAt mc.dmem (sA d o t) = ptrAt d (sA d o t) := (hdr_at (x := sA d o t) (x' := sA d o t) zK1
    (Nat.le_refl _)).2.1
  have dB : ∀ u < 24 * kOf os t, InRange (ptrAt d (sA d (selfOf m) i)) (blkAt d (sA d (selfOf m) i) 24)
      (ptrAt mc.dmem (sA d (selfOf m) i) + BitVec.ofNat 64 (24 * lenAt d (sA d (selfOf m) i)) +
        BitVec.ofNat 64 u) ∨ d.get? (ptrAt mc.dmem (sA d (selfOf m) i) +
        BitVec.ofNat 64 (24 * lenAt d (sA d (selfOf m) i)) + BitVec.ofNat 64 u) = none := fun u hu => by
    have e2 : ptrAt mc.dmem (sA d (selfOf m) i) + BitVec.ofNat 64 (24 * lenAt d (sA d (selfOf m) i)) +
        BitVec.ofNat 64 u = ptrAt mc.dmem (sA d (selfOf m) i) +
        BitVec.ofNat 64 (24 * lenAt d (sA d (selfOf m) i) + u) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e2]
    by_cases ho : InRange (ptrAt d (sA d (selfOf m) i)) (blkAt d (sA d (selfOf m) i) 24)
      (ptrAt mc.dmem (sA d (selfOf m) i) + BitVec.ofNat 64 (24 * lenAt d (sA d (selfOf m) i) + u))
    · exact .inl ho
    · exact .inr (rN _ (by omega) ho)
  exact ⟨dM, dN, fun u hu => by rw [zbK u hu]; exact z3 u (by omega), z4.mono (by omega),
    (apart_new (O := (ptrAt d (sA d (selfOf m) i), blkAt d (sA d (selfOf m) i) 24)) (d := d)
      (fun u hu => z3 u (by omega)) (z4.mono (by omega)) (by omega) (by omega) dB zbO).symm, pz1, zbK, dB⟩

end

end

end X86.Pilot.STE
