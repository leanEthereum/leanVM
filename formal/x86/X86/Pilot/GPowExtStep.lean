module

public import X86.Pilot.GPowExtCall

/-!
# `GPow::extend`: the loop's memory steps

`Inv.write`: `pow[k] = mul_by_g(pow[k - 1])`; `Inv.skip`: a turn with `k` not a multiple of 64; `goiPre` and
`Inv.goi`: `coarse.get_or_insert(pow[k], k)` at a multiple of 64.
-/

namespace X86.Pilot.GPowX

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.RustAllocKit X86.Cfg

@[expose] public section

section
variable [AllocModel]

/-- A range of the window: data memory at the entry, not wrapping, outside the freed blocks. -/
theorem win_sub {m : MachineData} (hpre : Pre m) {x : BitVec 64} {n : Nat} (h1 : (WE m).toNat ≤ x.toNat)
    (h2 : x.toNat + n ≤ (WE m).toNat + (stack + 288)) :
    Mapped m.dmem x n ∧ NoWrap x n ∧ ∀ i < n, ¬Fr m.dmem (selfOf m) (x + BitVec.ofNat 64 i) := by
  have wn := hpre.wNw
  unfold NoWrap at wn
  have e : x = WE m + BitVec.ofNat 64 (x.toNat - (WE m).toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega_only [h1, h2, wn])]
    omega_only [h1]
  refine ⟨fun i hi => ?_, by unfold NoWrap; omega_only [h2, wn], fun i hi => ?_⟩
  · have hM := hpre.wMap (x.toNat - (WE m).toNat + i) (by omega_only [h1, h2, hi])
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, ← e] at hM
  · have hF := fWE hpre (x.toNat - (WE m).toNat + i) (by omega_only [h1, h2, hi])
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, ← e] at hF

/-- The powers' buffer apart from the headers. -/
theorem Inv.pS {m : MachineData} (hpre : Pre m) {Kp Kc : Nat} {d : DataMem} (hI : Inv m Kp Kc d) :
    Apart (ptrW d (selfOf m)) (capW d (selfOf m) * 8) (selfOf m) 88 :=
  hI.pNew.apart (by have := hI.cap; omega) (m88 hpre) hpre.gp.sNw (by decide) (f88 hpre)

/-- The coarse table apart from the headers. -/
theorem Inv.cS {m : MachineData} (hpre : Pre m) {Kp Kc : Nat} {d : DataMem} (hI : Inv m Kp Kc d)
    (hn : mN d (selfOf m + BitVec.ofNat 64 56) ≠ 0) :
    Apart (mP d (selfOf m + BitVec.ofNat 64 56)) (24 * mN d (selfOf m + BitVec.ofNat 64 56)) (selfOf m) 88 :=
  hI.cNew.apart (by omega) (m88 hpre) hpre.gp.sNw (by decide) (f88 hpre)

/-- **The store** `pow[K] = mul_by_g(pow[K - 1])`. -/
theorem Inv.write {m : MachineData} (hpre : Pre m) {K : Nat} (hK1 : 1 ≤ K) (hlo : a0 m ≤ K) (hKu : K ≤ upOf m)
    {d d' : DataMem} (hI : Inv m K K d)
    (hf : SameOutside d d' fun q =>
      InRange (ptrW d (selfOf m) + BitVec.ofNat 64 (8 * K)) 8 q ∨ InRange (WE m) (stack + 280) q) (hk : Kept d d')
    (hw : word d' (ptrW d (selfOf m) + BitVec.ofNat 64 (8 * K)) = F128Inv.mulByG (pw d (selfOf m) (K - 1))) :
    Inv m (K + 1) K d' := by
  have hcap := hI.cap
  have pn := hI.pNw
  unfold NoWrap at pn
  have hPS := hI.pS hpre
  have sn := hpre.gp.sNw
  have hc0 : 0 < capW d (selfOf m) * 8 := by omega
  obtain ⟨wM, wN, wF⟩ := win_sub hpre (x := WE m) (n := stack + 288) (Nat.le_refl _) (Nat.le_refl _)
  have wn : NoWrap (WE m) (stack + 280) := wN.mono (Nat.add_le_add_left (by decide) stack)
  have hPW := hI.pNew.apart hc0 wM wN (by omega) wF
  have hX : ∀ {q : BitVec 64}, InRange (ptrW d (selfOf m) + BitVec.ofNat 64 (8 * K)) 8 q →
      InRange (ptrW d (selfOf m)) (capW d (selfOf m) * 8) q := fun hq =>
    hq.widen (by omega) hI.pNw (by decide)
  have hXn : ∀ {b : BitVec 64} {k : Nat}, NoWrap b k →
      Apart b k (ptrW d (selfOf m)) (capW d (selfOf m) * 8) → Apart b k (WE m) (stack + 288) →
      ∀ i < k, ¬(InRange (ptrW d (selfOf m) + BitVec.ofNat 64 (8 * K)) 8 (b + BitVec.ofNat 64 i) ∨
        InRange (WE m) (stack + 280) (b + BitVec.ofNat 64 i)) :=
    fun hb hA hW i hi hx => hx.elim (fun hx => not_inRange_of_apart hA hb hI.pNw hi (hX hx))
      fun hx => not_inRange_of_apart (hW.mono (Nat.le_refl _) (Nat.add_le_add_left (by decide) stack)) hb wn hi hx
  have hs24 := hXn (b := selfOf m) (k := 24) (sn.mono (by decide)) (hPS.mono (Nat.le_refl _) (by decide)).symm
    (hpre.aw.hs.mono (by decide) (Nat.le_refl _))
  have e0 : word d' (selfOf m) = word d (selfOf m) := hf.word fun i hi => hs24 i (by omega)
  have e8 : ptrW d' (selfOf m) = ptrW d (selfOf m) := hf.word fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs24 _ (by omega)
  have e16 : lenW d' (selfOf m) = lenW d (selfOf m) := by
    unfold lenW
    rw [hf.word fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs24 _ (by omega)]
  have hc : capW d' (selfOf m) = capW d (selfOf m) := by unfold capW; rw [e0]
  have hlv : ∀ q, live d' q = live d q := MallocKit.live_eq hf (hXn base_nw hI.pG.symm hpre.wG.symm)
  obtain ⟨hcrs, hcIs, hcP⟩ := hI.crs.keep hf (fun q hq => ⟨fun h => by
      obtain ⟨e, hlt⟩ := inRange_at h
      rw [e] at hq
      exact hXn (sn.shift (o := 56) (n' := 32) (by omega) (by omega))
        (apart_part hPS.symm sn (o := 56) (k := 32) (by omega) (by omega))
        (apart_part hpre.aw.hs sn (o := 56) (k := 32) (by omega) (by omega)) _ hlt hq,
    fun hn h => by
      obtain ⟨-, t2, -⟩ := hI.crs.tbl hn
      obtain ⟨e, hlt⟩ := inRange_at h
      rw [e] at hq
      exact hXn t2 (hI.cP hn) (hI.cNew.apart (by omega) wM wN (by omega) wF) _ hlt hq⟩) fun _ => hlv _
  have hN : mN d' (selfOf m + BitVec.ofNat 64 56) = mN d (selfOf m + BitVec.ofNat 64 56) := hcIs.1
  refine ⟨⟨(hI.gl.so.trans hf).mono fun q hq => ?_, fun q hF hq => hk q (hI.gl.mp q hF hq),
    fun q hF hq => (hlv q).trans (hI.gl.lv q hF hq)⟩, by rw [e16]; exact hI.len, by rw [hc]; exact hcap,
    by rw [hc]; exact hI.capOk, by rw [e8]; exact hI.pNz, by rw [e8, hc, hlv]; exact hI.pLive,
    by rw [e8, hc]; exact hI.pMap.of_kept hk, by rw [e8, hc]; exact hI.pNw, by rw [e8, hc]; exact hI.pG,
    by rw [e8, hc]; exact hI.pNew, fun j hj => ?_, hcrs, MapIs.of_st hcIs hI.cIs, by rw [hcP, hN]; exact hI.cNew,
    by rw [hcIs.2.1]; exact hI.cLen, fun hn => by rw [hcP, hN, e8, hc]; rw [hN] at hn; exact hI.cP hn⟩
  · rcases hq with hq | hq | hq
    · exact hq
    · obtain ⟨e, hlt⟩ := inRange_at (hX hq)
      rw [e]
      exact hI.pNew.chg hlt
    · exact .inr (.inr (.inr (.inr (.inl hq))))
  · rcases Nat.lt_or_ge j K with hjK | hjK
    · rw [← hI.pv j hjK]
      unfold pw
      rw [e8]
      refine hf.word fun i hi hx => ?_
      rcases hx with hx | hx
      · have e1 : (ptrW d (selfOf m) + BitVec.ofNat 64 (8 * j)).toNat = (ptrW d (selfOf m)).toNat + 8 * j :=
          toNat_add_ofNat _ _ (by omega)
        have e2 : (ptrW d (selfOf m) + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i).toNat =
            (ptrW d (selfOf m)).toNat + 8 * j + i := by rw [toNat_add_ofNat _ _ (by omega), e1]
        have e3 : (ptrW d (selfOf m) + BitVec.ofNat 64 (8 * K)).toNat = (ptrW d (selfOf m)).toNat + 8 * K :=
          toNat_add_ofNat _ _ (by omega)
        rw [inRange_iff (hI.pNw.shift (by omega) (by decide)), e2, e3] at hx
        omega
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
        exact not_inRange_of_apart (hPW.mono (Nat.le_refl _) (Nat.add_le_add_left (by decide) stack)) hI.pNw wn
          (by omega_only [hjK, hi, hcap, hKu]) hx
    · have hjK' : j = K := by omega
      subst hjK'
      unfold pw at hw ⊢
      rw [e8, hw]
      rw [show word d (ptrW d (selfOf m) + BitVec.ofNat 64 (8 * (j - 1))) = pw d (selfOf m) (j - 1) from rfl,
        hI.pv (j - 1) (by omega)]
      obtain ⟨K', rfl⟩ : ∃ K', j = K' + 1 := ⟨j - 1, by omega⟩
      simp only [powM, show ¬(K' + 1 < a0 m) by omega, ↓reduceIte, Nat.add_sub_cancel]

/-- **A turn off the multiples of 64**: the coarse map as it was. -/
theorem Inv.skip {m : MachineData} {K : Nat} {d : DataMem} (hI : Inv m (K + 1) K d) (hlo : a0 m ≤ K)
    (hK : K % 64 ≠ 0) : Inv m (K + 1) (K + 1) d := by
  have e : crsM (c0 m) (p0 m) (a0 m) (K + 1 - a0 m) = crsM (c0 m) (p0 m) (a0 m) (K - a0 m) := by
    rw [show K + 1 - a0 m = (K - a0 m) + 1 by omega, crsM, show a0 m + (K - a0 m) = K by omega]
    simp only [hK, ↓reduceIte]
  exact ⟨hI.gl, hI.len, hI.cap, hI.capOk, hI.pNz, hI.pLive, hI.pMap, hI.pNw, hI.pG, hI.pNew, hI.pv, hI.crs,
    by rw [e]; exact hI.cIs, hI.cNew, by have := hI.cLen; omega, hI.cP⟩

/-- `get_or_insert`'s window within the entry's. -/
theorem wr_win {m mc : MachineData} (hpre : Pre m) (hsp : rspOf mc = F m) :
    (WR 160 mc).toNat = (WE m).toNat + 40 ∧ (WE m).toNat + 40 + (stack + 200) ≤ (WE m).toNat + (stack + 288) := by
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have glo := g.lo
  unfold WR
  rw [hsp, toNat_below (by omega_only [gf, glo])]
  omega_only [gf, gw, glo]

/-- **`get_or_insert`'s precondition** at the coarse map, from the loop's invariant. -/
theorem goiPre {m : MachineData} (hpre : Pre m) {Kp Kc : Nat} {mc : MachineData} (hI : Inv m Kp Kc mc.dmem)
    (hs : GetOrInsert.selfOf mc = selfOf m + BitVec.ofNat 64 56) (hsp : rspOf mc = F m) (hdf : mc.df = false) :
    GetOrInsert.Pre mc := by
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have glo := g.lo
  have gal := g.al
  obtain ⟨e1, e2⟩ := wr_win hpre hsp
  obtain ⟨wM, wN, wF⟩ := win_sub hpre (x := WR 160 mc) (n := stack + 200) (by omega) (by omega)
  have wG := hpre.wG
  unfold Apart at wG
  have stk : RStk 160 mc := ⟨by unfold WR at e1; rw [hsp, gf]; omega_only [glo],
    fun i hi => hI.gl.mp _ (wF i hi) (wM i hi), wN, by unfold Apart; omega_only [wG, e1, e2], hdf⟩
  refine MapOk.pre (by rw [hs]; exact hI.crs) ?_ (fun hn => ?_) stk (by rw [hsp, gf]; omega_only [gal, glo])
  · rw [hs]
    exact win_apart (apart_part hpre.aw.hs hpre.gp.sNw (o := 56) (k := 32) (by omega) (by omega)) (by omega)
      (by omega)
  · rw [hs] at hn ⊢
    exact hI.cNew.apart (by omega) wM wN (by omega) wF

end

end

end X86.Pilot.GPowX
