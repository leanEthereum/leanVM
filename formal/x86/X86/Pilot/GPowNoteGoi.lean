module

public import X86.Pilot.GPowNoteDefs

/-!
# `GPow::note`: `index.get_or_insert` on a `GPow`

`goiStep`: from `get_or_insert`'s contract (`PostNz`) on the index map of a `GPowOk`, a `GPowOk` again, the index map
one step on (`stepM`), the powers and the coarse map kept, `GlN` over the call's window, the new index table made of
the old one and fresh bytes.
-/

namespace X86.Pilot.GPowN

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.RustAllocKit X86.Pilot.GPowX

@[expose] public section

theorem ne_of_apart {a b : BitVec 64} {n k : Nat} (h : Apart a n b k) (hn : 0 < n) (hk : 0 < k) : a ≠ b := by
  intro e
  subst e
  unfold Apart at h
  omega

section
variable [AllocModel]

/-- The bytes `get_or_insert` writes on the index map miss a range of data memory apart from the index header and
table, the registry and its window. -/
theorem outWr {mc mc' : MachineData} {s : BitVec 64} (hs : GetOrInsert.selfOf mc = s + BitVec.ofNat 64 24)
    (hP : GetOrInsert.Pre mc) (hq : GetOrInsert.PostNz mc mc') (hk : MapOk mc.dmem (s + BitVec.ofNat 64 24))
    {b : BitVec 64} {k : Nat} (hb : NoWrap b k) (hk0 : 0 < k) (hm : Mapped mc.dmem b k)
    (h1 : Apart b k (s + BitVec.ofNat 64 24) 32)
    (h2 : mN mc.dmem (s + BitVec.ofNat 64 24) ≠ 0 →
      Apart b k (mP mc.dmem (s + BitVec.ofNat 64 24)) (24 * mN mc.dmem (s + BitVec.ofNat 64 24)))
    (h3 : Apart b k base size) (h4 : Apart b k (WR 160 mc) (stack + 192)) :
    ∀ i < k, ¬GetOrInsert.Wr mc (GetOrInsert.qOut mc mc') (b + BitVec.ofNat 64 i) := by
  have eC : GetOrInsert.ptrW mc = mP mc.dmem (s + BitVec.ofNat 64 24) := by
    unfold GetOrInsert.ptrW mP
    rw [hs]
  have eN : GetOrInsert.nOf mc = mN mc.dmem (s + BitVec.ofNat 64 24) := by
    unfold GetOrInsert.nOf GetOrInsert.nW mN
    rw [hs]
  have hq1 := hq.1
  obtain ⟨⟨-, -, -, -, -, -, -, hnw, -, -, -⟩, -⟩ := hq
  intro i hi hx
  rcases hx with hx | hx | hx | hx | hx
  · rw [hs] at hx
    exact not_inRange_of_apart h1 hb hk.hNw hi hx
  · rw [eC, eN] at hx
    by_cases hn : mN mc.dmem (s + BitVec.ofNat 64 24) = 0
    · rw [hn] at hx
      unfold InRange at hx
      omega
    · exact not_inRange_of_apart (h2 hn) hb (hk.tbl hn).2.1 hi hx
  · exact not_inRange_of_apart (post_apart hP hq1 hm hb hk0 fun hn => by
      rw [eC, eN]; rw [eN] at hn; exact (h2 hn).symm).symm hb hnw hi hx
  · exact not_inRange_of_apart h3 hb base_nw hi hx
  · exact not_inRange_of_apart h4 hb (hP.stk.wNw.mono (by omega)) hi hx

/-- **A `GPowOk` through a change within a window** it is apart from, the registry outside the window: the headers,
the powers and both maps as they were. -/
theorem GPowOk.frame {d d' : DataMem} {s W : BitVec 64} {nW : Nat} (gp : GPowOk d s) (aw : Away d s W nW)
    (hWn : NoWrap W nW) (hG : Apart W nW base size) (hf : SameOutside d d' (InRange W nW)) (hk : Kept d d') :
    GPowOk d' s ∧ ptrW d' s = ptrW d s ∧ capW d' s = capW d s ∧ lenW d' s = lenW d s ∧
      (∀ j < capW d s, pw d' s j = pw d s j) ∧
      MapIs d' (s + BitVec.ofNat 64 24) (stOf d (s + BitVec.ofNat 64 24)) ∧
      mP d' (s + BitVec.ofNat 64 24) = mP d (s + BitVec.ofNat 64 24) ∧
      MapIs d' (s + BitVec.ofNat 64 56) (stOf d (s + BitVec.ofNat 64 56)) ∧
      mP d' (s + BitVec.ofNat 64 56) = mP d (s + BitVec.ofNat 64 56) := by
  have sn := gp.sNw
  have hlv : ∀ q, live d' q = live d q := MallocKit.live_eq hf fun i hi hx =>
    not_inRange_of_apart hG.symm base_nw hWn hi hx
  have hs : ∀ i < 88, ¬InRange W nW (s + BitVec.ofNat 64 i) := fun i hi => not_inRange_of_apart aw.hs sn hWn hi
  have e0 : word d' s = word d s := hf.word fun i hi => hs i (by omega)
  have e8 : ptrW d' s = ptrW d s := hf.word fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs _ (by omega)
  have e16 : lenW d' s = lenW d s := by
    unfold lenW
    rw [hf.word fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs _ (by omega)]
  have hc : capW d' s = capW d s := by unfold capW; rw [e0]
  have hpw : ∀ j < capW d s, pw d' s j = pw d s j := fun j hj => by
    unfold pw
    rw [e8]
    exact hf.word fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact not_inRange_of_apart aw.hp gp.pNw hWn (by omega)
  have hh : ∀ {o : Nat}, o + 32 ≤ 88 → ∀ q, InRange W nW q → ¬InRange (s + BitVec.ofNat 64 o) 32 q :=
    fun ho q hq h => by
      obtain ⟨e, hlt⟩ := inRange_at h
      rw [e, BitVec.add_assoc, ← BitVec.ofNat_add] at hq
      exact hs _ (by omega) hq
  obtain ⟨hidx, hiIs, hiP⟩ := gp.idx.keep hf (fun q hq => ⟨hh (by decide) q hq, fun hn h => by
      obtain ⟨e, hlt⟩ := inRange_at h
      rw [e] at hq
      exact not_inRange_of_apart (aw.hi hn) (gp.idx.tbl hn).2.1 hWn hlt hq⟩) fun _ => hlv _
  obtain ⟨hcrs, hcIs, hcP⟩ := gp.crs.keep hf (fun q hq => ⟨hh (by decide) q hq, fun hn h => by
      obtain ⟨e, hlt⟩ := inRange_at h
      rw [e] at hq
      exact not_inRange_of_apart (aw.hc hn) (gp.crs.tbl hn).2.1 hWn hlt hq⟩) fun _ => hlv _
  have hiN : mN d' (s + BitVec.ofNat 64 24) = mN d (s + BitVec.ofNat 64 24) := hiIs.1
  have hcN : mN d' (s + BitVec.ofNat 64 56) = mN d (s + BitVec.ofNat 64 56) := hcIs.1
  refine ⟨⟨gp.sMap.of_kept hk, sn, gp.sG, by rw [e16]; exact gp.len1, by rw [e16, hc]; exact gp.lenle,
    by rw [hc]; exact gp.capOk, by rw [e8]; exact gp.pNz, by rw [e8, hc, hlv]; exact gp.pLive,
    by rw [e8, hc]; exact gp.pMap.of_kept hk, by rw [e8, hc]; exact gp.pNw, by rw [e8, hc]; exact gp.pG,
    by rw [e8, hc]; exact gp.pS, hidx, hcrs, fun hn => ?_, fun hn => ?_, fun hn => ?_, fun hn => ?_,
    fun hn hn' => ?_⟩, e8, hc, e16, hpw, hiIs, hiP, hcIs, hcP⟩
  · rw [hiN] at hn ⊢
    rw [hiP]
    exact gp.iS hn
  · rw [hcN] at hn ⊢
    rw [hcP]
    exact gp.cS hn
  · rw [hiN] at hn ⊢
    rw [hiP, e8, hc]
    exact gp.pI hn
  · rw [hcN] at hn ⊢
    rw [hcP, e8, hc]
    exact gp.pC hn
  · rw [hiN] at hn ⊢
    rw [hcN] at hn' ⊢
    rw [hiP, hcP]
    exact gp.iC hn hn'

end

end

end X86.Pilot.GPowN
