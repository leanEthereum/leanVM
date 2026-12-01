module

public import X86.Auto.ETSEntry
public meta import X86.Auto.ETSWalks
public meta import X86.Sym

/-!
# `Multilinear_eq_table_serial_5b3c2f89`: facts every loop step uses

`leafRegion`: a leaf not writing region `r` keeps its bytes. `heapAt`: a cut's heap ranges, `r` and the table.
`post_of`: the contract's postcondition at a return.
-/

namespace X86.Auto.ETS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Multilinear_eq_table_serial_5b3c2f89 X86.Pilot
open X86.Pilot.MallocKit (Stk)
open X86.Pilot.EqTableSerial (outOf rP nOf rV lenOf szOf blk eqT midT TblAt El mulEl kS_val shlB pow_lt)

@[expose] public section

/-- A leaf's writes inside their regions, none in region `r`. -/
def notIn (A : Cut2H) (r : Nat) (S : SState) : Bool :=
  (limOf S).all fun q => q.1 != r && decide (q.2.2 ≤ sizeAt A.toCut q.1)

section
variable [XHostV] {k : Nat} {m m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A : Cut2H}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}

/-- **Region `r` kept** by a leaf that does not write it. -/
theorem leafRegion (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data) {r : Nat}
    (hok : notIn A r S = true) {b : BitVec 64} {n : Nat} (hb : (A.regions g)[r]? = some (b, n)) :
    ∀ a, InRange b n a → st'.data.dmem.get? a = st.data.dmem.get? a := by
  have hs : (limOf S).all (fun q => decide (q.2.2 ≤ sizeAt A.toCut q.1)) = true :=
    List.all_eq_true.mpr fun q hq => by
      have := List.all_eq_true.mp hok q hq
      simp only [Bool.and_eq_true] at this
      exact this.2
  refine leafApart hA hm hs (hA.wf.noWrap r b n hb) fun q hq b' n' hb' => ?_
  have h1 := List.all_eq_true.mp hok q hq
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
  exact .inr (.inr (hA.wf.disjoint q.1 r b' b n' n h1.1 hb' hb))

/-- A word of region `r` kept. -/
theorem leafRegionWord (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data) {r : Nat}
    (hok : notIn A r S = true) {b : BitVec 64} {n : Nat} (hb : (A.regions g)[r]? = some (b, n)) {o : Nat}
    (ho : o + 8 ≤ n) : word st'.data.dmem (b + BitVec.ofNat 64 o) = word st.data.dmem (b + BitVec.ofNat 64 o) := by
  have hnw := hA.wf.noWrap r b n hb
  refine word_congr fun i hi => leafRegion hA hm hok hb _ ?_
  rw [inRange_iff hnw, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  omega

variable [AllocModel]

/-- The outer ranges: `calloc`'s window, the registry. -/
abbrev O0 (m : MachineData) : List (BitVec 64 × Nat) := allocO m 96 0 ++ []

/-- The heap ranges of a cut after `calloc`: `r`, the table. -/
theorem heapAt (hpre : PreH m) {c : Cut2H} (hc : c.heap = [rH, tH]) {g : Nat → BitVec 64} (hN : Nm m g)
    (d : MachineData) : c.H k g d = [(rP m, 16 * nOf m), (g 23, szOf m)] := by
  obtain ⟨-, h19, h20, h21, -⟩ := hN
  have hn := hpre.n58
  have hl := lenLt hpre
  simp only [Cut2H.H, hc, heapOf, rH, tH, x16, List.map_cons, List.map_nil, ev_var, ev_bin, ev_lit, vars_envAt, h19,
    h20, h21]
  rw [EqTableSerial.ofNatTo (reg m .rdx), shlB _ (by decide)]
  simp only [BitVec.toNat_ofNat]
  unfold szOf lenOf nOf at *
  simp only [List.cons.injEq, Prod.mk.injEq, and_true, true_and, reg] at *
  constructor <;> omega

omit [AllocModel] in
/-- **A table entry kept** by a leaf whose only element region `e` is entry `j0`. -/
theorem tblKeep (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hs : (limOf S).all (fun q => decide (q.2.2 ≤ sizeAt A.toCut q.1)) = true) {x : BitVec 64 × Nat} {q : BitVec 64}
    (hH : A.H k g st.data = [x, (q, szOf m)]) {e j0 : Nat} (hh : A.hregs = [(e, 1)])
    (he : (A.regions g)[e]? = some (q + BitVec.ofNat 64 (16 * j0), 16)) (hj0 : j0 < lenOf m) {j : Nat}
    (hj : j < lenOf m) (hne : j ≠ j0) {o : Nat} (ho : o + 8 ≤ 16) :
    word st'.data.dmem (q + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o) =
      word st.data.dmem (q + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o) := by
  have hqn : q.toNat + 16 * lenOf m ≤ 2 ^ 64 := hA.hnw (q, szOf m) (by rw [hH]; simp)
  have e1 : (q + BitVec.ofNat 64 (16 * j)).toNat = q.toNat + 16 * j := toNat_add_ofNat _ _ (by omega)
  refine word_congr fun i hi => leafApart hA hm hs (x := q + BitVec.ofNat 64 (16 * j)) (l := 16)
    (by unfold NoWrap; omega) (fun r _ b n hb => ?_) _ ?_
  · by_cases hr : r.1 = e
    · rw [hr, he] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      refine .inr (.inr ?_)
      unfold Apart
      rw [e1, toNat_add_ofNat _ _ (by omega)]
      omega
    · have hi : isH A r.1 = false := by
        simp only [isH, hh, List.any_cons, List.any_nil, Bool.or_false, beq_eq_false_iff_ne]
        exact fun h => hr h.symm
      have h1 : SepH b n q (szOf m) := hA.hout r.1 b n hb hi (q, szOf m) (by rw [hH]; simp)
      unfold SepH at h1 ⊢
      unfold Apart at h1 ⊢
      rw [e1]
      unfold szOf at h1
      omega
  · rw [inRange_iff (by rw [e1]; omega), BitVec.add_assoc, ← BitVec.ofNat_add,
      toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega

omit [XHostV] [AllocModel] in
/-- A table word inside the table range. -/
theorem tblIn {q : BitVec 64} (hq : q.toNat + szOf m ≤ 2 ^ 64) {j o : Nat} (hj : j < lenOf m) (ho : o < 16) :
    InRange q (szOf m) (q + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o) := by
  unfold szOf at *
  rw [inRange_iff hq, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **A leaf writing only off the heap and not the header** keeps `Lp` and the table. -/
theorem lp_keep (hA : At2H k m0 fsz (O0 m) A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hH : A.H k g st.data = [(rP m, 16 * nOf m), (g 23, szOf m)])
    (hb1 : (A.regions g)[1]? = some (outOf m, 24)) (hoff : offHeap A (limOf S) = true)
    (hn1 : notIn A 1 S = true) (hL : Lp m g st.data) {g' : Nat → BitVec 64}
    (hg : [18, 19, 20, 21, 22, 23, 37, 38].map g' = [18, 19, 20, 21, 22, 23, 37, 38].map g) {f : Nat → El}
    (hT : TblAt st.data.dmem (g 23) f (lenOf m)) : Lp m g' st'.data ∧ TblAt st'.data.dmem (g' 23) f (lenOf m) := by
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hg
  obtain ⟨e18, e19, e20, e21, e22, e23, e37, e38⟩ := hg
  obtain ⟨⟨⟨n18, n19, n20, n21, n22⟩, h0, hal, hF, hAd, hK⟩, ⟨w0, w8, w16⟩, h37, h38⟩ := hL
  have hk := At2H.keepLeaf hA hm hoff (writesWithin_limOf S)
  rw [hH] at hk
  have hs : (limOf S).all (fun q => decide (q.2.2 ≤ sizeAt A.toCut q.1)) = true :=
    List.all_eq_true.mpr fun q hq => by
      have := List.all_eq_true.mp hoff q hq
      simp only [Bool.and_eq_true] at this
      exact this.2
  have hl := leafLive hA hm hs (by simp [allocO])
  have hkk := hm.kept hA.wf
  have hw : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
      word st.data.dmem (outOf m + BitVec.ofNat 64 o) := fun o ho => leafRegionWord hA hm hn1 hb1 ho
  have hqn : (g 23).toNat + szOf m ≤ 2 ^ 64 := hA.hnw (g 23, szOf m) (by rw [hH]; simp)
  unfold Lp Blk Nm Hdr
  rw [e18, e19, e20, e21, e22, e23, e37, e38]
  refine ⟨⟨⟨⟨n18, n19, n20, n21, n22⟩, h0, hal,
    ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hkk, hF.2.2.2⟩, ⟨by rw [hl]; exact hAd.1, fun q hq => by rw [hl]; exact hAd.2 q hq,
    hAd.3⟩, fun x hx a ha => ?_⟩, ⟨?_, ?_, ?_⟩, h37, h38⟩, fun j hj => ?_⟩
  · rw [List.mem_singleton] at hx
    subst hx
    exact (hk _ (List.mem_cons_self ..) a ha).trans (hK _ (List.mem_singleton_self _) a ha)
  · rw [← BitVec.add_zero (outOf m), hw 0 (by decide), BitVec.add_zero]
    exact w0
  · rw [hw 8 (by decide)]
    exact w8
  · rw [hw 16 (by decide)]
    exact w16
  · have hj' : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (g 23 + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o) =
        word st.data.dmem (g 23 + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o) := fun o ho =>
      word_congr fun i hi => by
        rw [BitVec.add_assoc (g 23 + _), ← BitVec.ofNat_add]
        exact hk _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)) _ (tblIn hqn hj (by omega))
    refine ⟨?_, ?_⟩
    · rw [← BitVec.add_zero (g 23 + _), hj' 0 (by decide), BitVec.add_zero]
      exact (hT j hj).1
    · rw [hj' 8 (by decide)]
      exact (hT j hj).2

/-- **A leaf storing into table elements only** (and the frame) keeps `Lp`. -/
theorem lp_store (hpre : PreH m) (hA : At2H k m0 fsz (O0 m) A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hH : A.H k g st.data = [(rP m, 16 * nOf m), (g 23, szOf m)])
    (hb1 : (A.regions g)[1]? = some (outOf m, 24)) (hh : ∀ q ∈ A.hregs, q.2 = 1)
    (hn1 : notIn A 1 S = true) (hL : Lp m g st.data) {g' : Nat → BitVec 64}
    (hg : [18, 19, 20, 21, 22, 23, 37, 38].map g' = [18, 19, 20, 21, 22, 23, 37, 38].map g) :
    Lp m g' st'.data := by
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hg
  obtain ⟨e18, e19, e20, e21, e22, e23, e37, e38⟩ := hg
  have hs : (limOf S).all (fun q => decide (q.2.2 ≤ sizeAt A.toCut q.1)) = true :=
    List.all_eq_true.mpr fun q hq => by
      have := List.all_eq_true.mp hn1 q hq
      simp only [Bool.and_eq_true] at this
      exact this.2
  have hN : Nm m g' := by
    obtain ⟨n18, n19, n20, n21, n22⟩ := hL.1.1
    exact ⟨e18.trans n18, e19.trans n19, e20.trans n20, e21.trans n21, e22.trans n22⟩
  have hB := blk_leaf hA hm hs (by simp [allocO]) (fun q _ b n hb => regSep hA hH hh hb) hpre.rNw hL.1 e23 hN
  obtain ⟨-, ⟨w0, w8, w16⟩, h37, h38⟩ := hL
  have hw : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
      word st.data.dmem (outOf m + BitVec.ofNat 64 o) := fun o ho => leafRegionWord hA hm hn1 hb1 ho
  refine ⟨hB, ⟨?_, ?_, ?_⟩, by rw [e37, e23, h37], by rw [e38, h38]⟩
  · rw [← BitVec.add_zero (outOf m), hw 0 (by decide), BitVec.add_zero]
    exact w0
  · rw [hw 8 (by decide), e23]
    exact w8
  · rw [hw 16 (by decide)]
    exact w16

omit [AllocModel] in
/-- **A leaf storing into one table entry** `j0` (element region `e`): that entry's new words, the others kept. -/
theorem tbl_store (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hs : (limOf S).all (fun q => decide (q.2.2 ≤ sizeAt A.toCut q.1)) = true) {x : BitVec 64 × Nat} {q : BitVec 64}
    (hH : A.H k g st.data = [x, (q, szOf m)]) {e j0 : Nat} (hh : A.hregs = [(e, 1)])
    (he : (A.regions g)[e]? = some (q + BitVec.ofNat 64 (16 * j0), 16)) (hj0 : j0 < lenOf m)
    (hr : S.regions[e]? = some 16) {f : Nat → El} (hT : TblAt st.data.dmem q f (lenOf m)) {v : El}
    (h0 : (loadSym S.mem e 0 8).eval (A.envAt k g st.data) = v.1)
    (h8 : (loadSym S.mem e 8 8).eval (A.envAt k g st.data) = v.2) :
    TblAt st'.data.dmem q (fun j => if j = j0 then v else f j) (lenOf m) := by
  intro j hj
  by_cases hjj : j = j0
  · subst hjj
    simp only [↓reduceIte]
    show _ ∧ _
    have he' : (A.envAt k g st.data).regions[e]? = some (q + BitVec.ofNat 64 (16 * j), 16) := he
    refine ⟨?_, ?_⟩
    · rw [← BitVec.add_zero (q + _), hm.word hA.wf hr he' (o := 0) (by decide), h0]
    · rw [hm.word hA.wf hr he' (o := 8) (by decide), h8]
  · simp only [hjj, ↓reduceIte]
    have k0 := fun (o : Nat) (ho : o + 8 ≤ 16) => tblKeep hA hm hs hH hh he hj0 hj hjj ho
    refine ⟨?_, ?_⟩
    · rw [← BitVec.add_zero (q + _), k0 0 (by decide), BitVec.add_zero]
      exact (hT j hj).1
    · rw [k0 8 (by decide)]
      exact (hT j hj).2

/-- **The contract's postcondition** at a return: the block, the header, the table at level `n`, the leaf's frame
(the window, the registry, the heap ranges, the header) with `r` kept, `Saved`. -/
theorem post_of (hpre : PreH m) {g : Nat → BitVec 64} {d : MachineData} (hB : Blk m g d) (hH : Hdr m g d)
    (hT : TblAt d.dmem (g 23) (eqT (rV m) (nOf m)) (lenOf m))
    (hf : SameOutside m.dmem d.dmem (fun a => Foot m 96 (allocO m 96 0 ++ [])
      [(rP m, 16 * nOf m), (g 23, szOf m)] a ∨ InRange (outOf m) 24 a)) (hs : Saved m d) : Post m d := by
  obtain ⟨-, h0, hal, hF, hAd, hK⟩ := hB
  obtain ⟨w0, w8, w16⟩ := hH
  have eb : blk m d = g 23 := w8
  refine ⟨w0, w16, by rw [eb]; exact h0, by rw [eb]; exact hal, by rw [eb]; exact hF, by rw [eb]; exact hAd,
    by rw [eb]; exact hT, fun a ha => ?_, hs⟩
  rw [eb] at ha
  by_cases hr : InRange (rP m) (16 * nOf m) a
  · exact hK _ (List.mem_singleton_self _) a hr
  refine hf a fun h => ha ?_
  have hsp := hpre.stk.sp
  have hW : (MallocKit.W 96 m).toNat = (rspOf m).toNat - (stack + 96) := toNat_below (by omega)
  have hwn := hpre.stk.wNw
  unfold NoWrap at hwn
  rcases h with (h | ⟨o, ho, h⟩ | ⟨o, ho, h⟩) | h
  · refine .inr (.inr (.inr ?_))
    have hf96 : (rspOf m - BitVec.ofNat 64 96).toNat = (rspOf m).toNat - 96 := toNat_below (by omega)
    rw [inRange_iff (by rw [hf96]; omega), hf96] at h
    rw [inRange_iff (by omega)]
    omega
  · simp only [allocO, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · refine .inr (.inr (.inr ?_))
      have e : (winBase m 96 0).toNat = (rspOf m).toNat - (stack + 96) := toNat_below (by omega)
      rw [inRange_iff (by rw [e]; omega), e] at h
      rw [inRange_iff (by omega)]
      omega
    · exact .inr (.inr (.inl h))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact absurd h hr
    · exact .inr (.inl h)
  · exact .inl h

end

end

end X86.Auto.ETS
