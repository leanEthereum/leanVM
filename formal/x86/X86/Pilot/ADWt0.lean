module

public import X86.Pilot.ADHigh9

/-!
# `aggregate_deferred_claims`'s weights: the kit

`eq_table_serial` of a point's coordinates from any offset (`eq_pre2`), after it without `sums` (`eq_gen2`), the
weights after a claim (`wts_succ`).
-/

namespace X86.Pilot.ADWt

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.SampleVecModel

@[expose] public section

/-- **The weights after claim `i`**: each element plus `a * e[r]`. -/
theorem wts_succ (g : V) (I : In) (lw : List V) {i : Nat} {d d' : DataMem} {v : BitVec 64}
    (h : vecV d v = wtsTo g I lw i) (hp : ptrAt d' v = ptrAt d v) (hl : lenAt d' v = lenAt d v)
    (hin : ∀ r < lenAt d v, word128 d' (ptrAt d v + BitVec.ofNat 64 (16 * r)) =
      word128 d (ptrAt d v + BitVec.ofNat 64 (16 * r)) ^^^
        mulF128 g (lw.getD i 0) ((eqT g ((I.pt i).drop 10)).getD r 0)) :
    vecV d' v = wtsTo g I lw (i + 1) := by
  have e : wtsTo g I lw (i + 1) = (List.range (wtsTo g I lw i).length).map fun r =>
      (wtsTo g I lw i).getD r 0 ^^^ mulF128 g (lw.getD i 0) ((eqT g ((I.pt i).drop 10)).getD r 0) := by
    simp only [wtsTo, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [e, ← h]
  apply List.ext_getElem
  · simp [vecV_len, hl]
  · intro r h1 h2
    have hr : r < lenAt d v := by rw [vecV_len, hl] at h1; exact h1
    rw [List.getElem_map, List.getElem_range, gd h1, vecV_get (by rw [hl]; exact hr), hp, hin r hr, vecV_get hr]

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- `sums`' header is not the registry's range. -/
theorem sv_ne_base (hpre : Pre K Kc m) : (sv m, 24) ≠ (base, size) := fun he => by
  have h0 : size ≠ 0 := by have := hpre.szPos; omega
  have ab : Apart (sv m) 24 base size :=
    Sep.ap hpre.wSep (i := 3) (j := 5) (by decide) (by simp [wrL]) (by simp [wrL]) h0
  simp only [Prod.mk.injEq] at he
  obtain ⟨e1, e2⟩ := he
  unfold Apart at ab
  rw [e1] at ab
  omega

/-- **`eq_table_serial` of a claim's point**, `c` coordinates from byte `o`, into the frame at 256. -/
theorem eq_pre2 (hpre : Pre K Kc m) {d : MachineData} (h : Env0 K m d) (himg : X86.Code.ImageLoaded d)
    (hsp : rspOf d = R0 m) (hdi : reg d .rdi = fa m 256) {i : Nat} (hi : i < nc m) {o : Nat}
    {c : Nat} (hc0 : c ≠ 0) (hc : c ≤ 58) (ho : o + 16 * c ≤ 16 * vars m)
    (hsi : reg d .rsi = ptP m i + BitVec.ofNat 64 o)
    (hpt : RoPart m d.dmem (ptP m i + BitVec.ofNat 64 o) (16 * c)) (hdx : reg d .rdx = BitVec.ofNat 64 c) :
    EqT.Pre 48 d := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := fa_win hpre (o := 256) (n := 24) (by decide)
  have hW : (MallocKit.W 48 d).toNat = (R0 m).toNat - (stack + 48) := by
    unfold MallocKit.W; rw [hsp, toNat_below (by omega_only [h4, hr0, h1, h2])]
  have hO : EqTS.outOf d = fa m 256 := hdi
  have hR : EqTS.rOf d = ptP m i + BitVec.ofNat 64 o := hsi
  have hK : EqTS.kOf d = c := by
    unfold EqTS.kOf; rw [hdx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have g := hpre.stk.wG
  unfold Apart at g
  have mT : (FieldMul.tableAddr, 16) ∈ roL m := by simp [roL]
  have e1 : (W K m).toNat ≤ (MallocKit.W 48 d).toNat := by omega_only [hW, hw4, hw, h1, h2, hr0, h4]
  have e2 : (MallocKit.W 48 d).toNat + (stack + 48 + 8) ≤ (rspOf m).toNat + 8 := by
    omega_only [hW, hr0, h1, h2, h3, h4]
  have hWp := win_part hpre h.win e1 e2
  -- The point's coordinates apart from the window and the registry.
  have hpN := (hpre.ptMap i hi).2
  have hpl := hpre.ptLen i hi
  have aPW := hpre.ptSep i hi (W K m, stack + K + 8) (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega)
  have aPB := hpre.ptSep i hi (base, size) (by simp [wrL]) (by have := hpre.szPos; dsimp only; omega)
  have hpn := hpt.nw
  dsimp only at aPW aPB
  rw [hpl] at aPW aPB hpN
  unfold Apart at aPW aPB
  unfold NoWrap at hpN hpn
  have eo : (ptP m i + BitVec.ofNat 64 o).toNat = (ptP m i).toNat + o := toNat_add_ofNat _ _ (by omega)
  have hI : ImgApart [(MallocKit.W 48 d, stack + 48 + 8), (base, size), (EqTS.outOf d, 24)] :=
    fun q hb ⟨r, hr', hq⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl <;> dsimp only at hq
      · rw [inRange_iff (by omega_only [hW, hr0, h4, h1, h2])] at hq
        exact hpre.imgSep q hb (win_in hpre (by omega) (by omega))
      · exact hpre.imgSep q hb ⟨(base, size), by simp [wrL], hq⟩
      · rw [hO, inRange_iff (by omega)] at hq
        exact hpre.imgSep q hb (win_in hpre (by omega) (by omega))
  obtain ⟨tn, ta, tg⟩ := hpre.tbls ".LCPI.Leaves_4f5325c5.5" (by simp)
  refine ⟨⟨⟨by rw [hsp]; omega_only [hr0, h1, h2, h4], hWp.1, hWp.2,
    by unfold Apart; omega_only [hW, hw4, hw, h1, h2, h4, hr0, g], h.df⟩, by rw [hsp]; exact hal,
    by rw [hK]; exact hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.map hpre mT, ro_nw hpre mT, by simpa using hpre.tAl,
    ro_apart hpre mT (by simp) e1 e2⟩, himg, hI, tn, ta, tg, ?_⟩ <;>
    simp -failIfUnchanged only [hO, hR, hK]
  · exact (win_part hpre h.win f1 f2).1
  · exact (win_part hpre h.win f1 f2).2
  · unfold Apart; omega_only [hW, hr0, h4, f0, h1, h2]
  · unfold Apart; omega_only [f0, f1, f2, g, hw, hw4, h1, h2, hr0]
  · exact hpt.map
  · exact hpt.nw
  · unfold Apart; rw [eo]; omega_only [aPW, hW, hw4, hw, h1, h2, h3, h4, hr0, ho]
  · unfold Apart; rw [eo]; omega_only [aPW, f0, f1, f2, hw, ho]
  · unfold Apart; rw [eo]; omega_only [aPB, ho]


/-- **After `eq_table_serial`** (from a cut through a walk writing the return slot), `sums` freed. -/
theorem eq_gen2 (hpre : Pre K Kc m) {st st1 st2 : MachineState} (hB : Body K m st) {hs : List (BitVec 64)}
    {ex : List (BitVec 64 × Nat)} (hH : Heap K m st.data.dmem hs ex)
    (hhs : ∀ v ∈ hs, v = sv m ∨ ∃ o, v = fa m o ∧ o + 24 ≤ 256)
    (hexm : ∀ r ∈ ex, r.2 ≠ 0 → Mapped st.data.dmem r.1 r.2 ∧ NoWrap r.1 r.2)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)])) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hdf1 : st1.data.df = st.data.df) (hsp1 : rspOf st1.data = R0 m) (hdi1 : reg st1.data .rdi = fa m 256)
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64) (hq : EqT.Post 48 st1.data st2.data) :
    Body K m st2 ∧ Heap K m st2.data.dmem hs (blkR st2.data.dmem (fa m 256) 16 :: ex) ∧
      (∀ v ∈ hs, vecV st2.data.dmem v = vecV st.data.dmem v) ∧
      (∀ r ∈ ex, ∀ i < r.2,
        st2.data.dmem.get? (r.1 + BitVec.ofNat 64 i) = st.data.dmem.get? (r.1 + BitVec.ofNat 64 i)) ∧
      (∀ q, (R0 m).toNat + 8 ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 →
        ¬((R0 m).toNat + 264 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 288) →
          st2.data.dmem.get? q = st.data.dmem.get? q) := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  obtain ⟨hv, hlen, -, ⟨fnw, ffr, -, fbase⟩, ⟨had1, had2⟩, hso, hsv2⟩ := hq
  have hO : EqTS.outOf st1.data = fa m 256 := hdi1
  rw [hO] at hv hlen fnw ffr fbase had1 had2 hso
  have hc0 : capAt st2.data.dmem (fa m 256) ≠ 0 := by
    have := hv.le; have := Nat.two_pow_pos (EqTS.kOf st1.data); omega
  have hn0 : blkAt st2.data.dmem (fa m 256) 16 ≠ 0 := by unfold blkAt; rw [ite_eq_right hc0]; omega
  generalize hP : ptrAt st2.data.dmem (fa m 256) = p at fnw ffr fbase had1 had2 hso
  generalize hN : blkAt st2.data.dmem (fa m 256) 16 = n at fnw ffr fbase had1 had2 hso hn0
  have hp0 : st1.data.dmem.get? p = none := by have := ffr 0 (by omega); rwa [BitVec.add_zero] at this
  have hW48 : (MallocKit.W 48 st1.data).toNat = (R0 m).toNat - (stack + 48) := by
    unfold MallocKit.W; rw [hsp1, toNat_below (by omega)]
  obtain ⟨f0, -, -⟩ := fa_win hpre (o := 256) (n := 24) (by decide)
  -- The callee's writes, as numbers.
  have hYc : ∀ q, (InRange (fa m 256) 24 q ∨ InRange p n q ∨ InRange base size q ∨
      InRange (MallocKit.W 48 st1.data) (stack + 48) q) →
      ((R0 m).toNat + 264 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 288) ∨ st1.data.dmem.get? q = none ∨
        InRange base size q ∨ ((W K m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat) := fun q h => by
    rcases h with h | h | h | h
    · rw [inRange_iff (by omega), f0] at h; exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inl (fresh_in ffr h))
    · exact .inr (.inr (.inl h))
    · rw [inRange_iff (by omega), hW48] at h; exact .inr (.inr (.inr ⟨by omega, by omega⟩))
  have hko1 := hB.ko.trans hk1
  have hnY : ∀ q, (st1.data.dmem.get? q).isSome → ¬InRange base size q →
      ¬((R0 m).toNat + 264 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 288) →
      ¬((W K m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat) →
      ¬(InRange (fa m 256) 24 q ∨ InRange p n q ∨ InRange base size q ∨
        InRange (MallocKit.W 48 st1.data) (stack + 48) q) := fun q a b c e h => by
    rcases hYc q h with h | h | h | h
    · exact c h
    · rw [h] at a; exact absurd a (by decide)
    · exact b h
    · exact e h
  have hlim : ∀ q, InLim m [(0, 0, 8)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  have hwY : ∀ q, (R0 m).toNat + 8 ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 →
      ¬((R0 m).toNat + 264 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 288) →
      ¬(InLim m [(0, 0, 8)] q ∨ (InRange (fa m 256) 24 q ∨ InRange p n q ∨ InRange base size q ∨
        InRange (MallocKit.W 48 st1.data) (stack + 48) q)) := fun q a b c h => by
    rcases h with h | h
    · have := hlim q h; omega
    · obtain ⟨nb, hm1⟩ := win_ok hpre hko1 (q := q) (by omega) b
      exact hnY q hm1 nb c (by omega) h
  -- The headers.
  have hhd : ∀ v ∈ hs, ∀ i < 24, ¬(InLim m [(0, 0, 8)] (v + BitVec.ofNat 64 i) ∨
      (InRange (fa m 256) 24 (v + BitVec.ofNat 64 i) ∨ InRange p n (v + BitVec.ofNat 64 i) ∨
        InRange base size (v + BitVec.ofNat 64 i) ∨
        InRange (MallocKit.W 48 st1.data) (stack + 48) (v + BitVec.ofNat 64 i))) := fun v hv i hi h => by
    rcases hhs v hv with rfl | ⟨o, rfl, ho⟩
    · have hvn := hpre.sNw
      unfold NoWrap at hvn
      have e : (sv m + BitVec.ofNat 64 i).toNat = (sv m).toNat + i := toNat_add_ofNat _ _ (by omega)
      have hin : InRange (sv m) 24 (sv m + BitVec.ofNat 64 i) := by rw [inRange_iff hvn, e]; omega
      obtain ⟨hm0, -, hnb⟩ := sums_byte hpre (.inl hin)
      have hsm1 : (st1.data.dmem.get? (sv m + BitVec.ofNat 64 i)).isSome :=
        hk1 _ (fix_map hpre hB.ko (sv m, 24) (by simp [fixL]) (sv_ne_base hpre) i hi)
      have aSW : Apart (W K m) (stack + K + 8) (sv m) 24 := Sep.ap hpre.wSep (i := 1) (j := 3) (by decide)
        (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])
      unfold Apart at aSW
      rcases h with h | h
      · have := hlim _ h; omega
      · exact hnY _ hsm1 hnb (by rw [e]; omega) (by rw [e]; omega) h
    · exact hwY _ (by rw [faI_nat hpre (by omega)]; omega) (by rw [faI_nat hpre (by omega)]; omega)
        (by rw [faI_nat hpre (by omega)]; omega) h
  have hH1 : Heap K m st1.data.dmem hs ex := heap_lo hpre hH hf1
    (fun q h => ⟨by have := hlim q h; omega, by have := hlim q h; omega⟩)
    (fun v hv i hi hx => hhd v hv i hi (.inl hx)) hk1
  have hel : ∀ v ∈ hs, ∀ i < 16 * lenAt st1.data.dmem v,
      ¬(InLim m [(0, 0, 8)] (ptrAt st1.data.dmem v + BitVec.ofNat 64 i) ∨
        (InRange (fa m 256) 24 (ptrAt st1.data.dmem v + BitVec.ofNat 64 i) ∨
        InRange p n (ptrAt st1.data.dmem v + BitVec.ofNat 64 i) ∨
        InRange base size (ptrAt st1.data.dmem v + BitVec.ofNat 64 i) ∨
        InRange (MallocKit.W 48 st1.data) (stack + 48) (ptrAt st1.data.dmem v + BitVec.ofNat 64 i))) :=
    fun v hv i hi h => by
    obtain ⟨hm1, nb, hout⟩ := elem_ok hpre hH1 hv hi
    rcases h with h | h
    · have := hlim _ h; omega
    · exact hnY _ hm1 nb (by omega) (by omega) h
  have hexb : ∀ r ∈ ex, ∀ i < r.2, ¬(InLim m [(0, 0, 8)] (r.1 + BitVec.ofNat 64 i) ∨
      (InRange (fa m 256) 24 (r.1 + BitVec.ofNat 64 i) ∨ InRange p n (r.1 + BitVec.ofNat 64 i) ∨
        InRange base size (r.1 + BitVec.ofNat 64 i) ∨
        InRange (MallocKit.W 48 st1.data) (stack + 48) (r.1 + BitVec.ofNat 64 i))) := fun r hr i hi h => by
    obtain ⟨hM, hN⟩ := hexm r hr (by omega)
    obtain ⟨nb, hout⟩ := ex_ok hpre hH hr hN hi
    rcases h with h | h
    · have := hlim _ h; omega
    · exact hnY _ (hk1 _ (hM i hi)) nb (by omega) (by omega) h
  have hf12 := hf1.trans hso
  have hhw1 : ∀ v ∈ hs, ∀ o, o ≤ 16 →
      word st2.data.dmem (v + BitVec.ofNat 64 o) = word st1.data.dmem (v + BitVec.ofNat 64 o) := fun v hv o ho =>
    hso.word fun i hi hx => by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx; exact hhd v hv _ (by omega) (.inr hx)
  have hlvP : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q := fun q hq =>
    had2 q fun he => by rw [he, hp0] at hq; exact absurd hq (by decide)
  have hold : ∀ u ∈ hs, VecAt st2.data.dmem u 16 ∧ blkR st2.data.dmem u 16 = blkR st1.data.dmem u 16 :=
    fun u hu => by
    have hu1 := hH1.vec u hu
    refine vec_keep hu1 (hhw1 u hu) (fun hc0 => hlvP _ ?_) hsv2.2.1
    have := (hu1.own hc0).2.2.1 0 (by have := hu1.capOk; omega)
    rwa [BitVec.add_zero] at this
  have hex1 : ∀ r ∈ ex, r.2 ≠ 0 → Mapped st1.data.dmem r.1 r.2 ∧ live st2.data.dmem r.1 = live st1.data.dmem r.1 :=
    fun r hr h0 => by
    have hM := (hexm r hr h0).1.of_kept hk1
    refine ⟨hM, hlvP _ ?_⟩
    have := hM 0 (by omega)
    rwa [BitVec.add_zero] at this
  have hb2 : blkR st2.data.dmem (fa m 256) 16 = (p, n) := by rw [← hP, ← hN]; rfl
  have hH2 : Heap K m st2.data.dmem hs (blkR st2.data.dmem (fa m 256) 16 :: ex) := by
    rw [hb2]
    exact heap_cons hpre hH1 hko1 hold hex1 ffr fnw (fun _ => fbase) (fun _ => had1)
  have hYb : ∀ q, (InLim m [(0, 0, 8)] q ∨ (InRange (fa m 256) 24 q ∨ InRange p n q ∨ InRange base size q ∨
      InRange (MallocKit.W 48 st1.data) (stack + 48) q)) →
      Lo K m q ∨ InRange base size q ∨ st.data.dmem.get? q = none ∨ m.dmem.get? q = none := fun q h => by
    rcases h with h | h
    · have := hlim q h; exact .inl (lo_nat hpre (by omega) (by omega))
    · rcases hYc q h with h | h | h | h
      · exact .inl (lo_nat hpre (by omega) (by omega))
      · refine .inr (.inr (.inl ?_))
        cases hq : st.data.dmem.get? q with
        | none => rfl
        | some b => have := hk1 q (by rw [hq]; rfl); rw [h] at this; exact absurd this (by decide)
      · exact .inr (.inl h)
      · exact .inl ⟨h.1, by omega⟩
  have hB2 : Body K m st2 := body_alloc (pc := st2.pc) hpre hB hf12 hYb (hk1.trans hsv2.2.1)
    (hsv2.2.2.trans hdf1) (by rw [hsp2, hsp1, ← r0_8]) fun q hq => (hlvP q (hk1 q hq)).trans
      (live_eq hf1 (fun i hi hx => win_reg hpre (by have := hlim _ hx; omega) (by have := hlim _ hx; omega) i hi rfl) q)
  refine ⟨hB2, hH2, fun v hv => ?_, fun r hr i hi => hf12 _ (hexb r hr i hi),
    fun q a b c => hf12 _ (hwY q a b c)⟩
  have e1 : vecV st1.data.dmem v = vecV st.data.dmem v := vecV_keep hf1
    (fun i hi hx => hhd v hv i hi (.inl hx)) fun i hi hx => by
      obtain ⟨-, -, hout⟩ := elem_ok hpre hH hv hi
      have := hlim _ hx; omega
  rw [← e1]
  exact vecV_keep hso (fun i hi hx => hhd v hv i hi (.inr hx)) fun i hi hx => hel v hv i hi (.inr hx)


end

end

end X86.Pilot.ADWt
