module

public import X86.Pilot.ADRows2

/-!
# `aggregate_deferred_claims`'s rows: after `from_iter` into a frame header (`fi_gen`)

The new vector (a fresh block holding the slice's elements) joins the headers; the other vectors, the extra blocks'
bytes and the frame's bytes above the return slot outside the header kept.
-/

namespace X86.Pilot.ADRows

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.SampleVecModel

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- `from_iter`'s writes into the frame at `o`, as numbers. -/
theorem fi_fr (hpre : Pre K Kc m) {d : MachineData} (hsp : rspOf d = R0 m) {o : Nat} (ho : o + 24 ≤ 1000)
    {p : BitVec 64} {n : Nat} {q : BitVec 64}
    (h : InRange (fa m o) 24 q ∨ InRange p n q ∨ InRange base size q ∨ InRange (FromIter4.W d) (stack + 296) q) :
    ((R0 m).toNat + 8 + o ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 32 + o) ∨ InRange p n q ∨ InRange base size q ∨
      ((W K m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat) := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  obtain ⟨f0, -, -⟩ := fa_win hpre (o := o) (n := 24) ho
  have hW : (FromIter4.W d).toNat = (R0 m).toNat - (stack + 296) := by
    unfold FromIter4.W; rw [hsp, toNat_below (by omega_only [hr0, h1, h2])]
  rcases h with h | h | h | h
  · rw [inRange_iff (by omega_only [f0, hr0, h3, h1, h2, ho]), f0] at h
    exact .inl ⟨by omega_only [h], by omega_only [h]⟩
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · rw [inRange_iff (by omega_only [hW, hr0, h1, h2, h3]), hW] at h
    exact .inr (.inr (.inr ⟨by omega_only [h, hw, hw4, hr0, h1, h2], by omega_only [h, hr0, h1, h2]⟩))

/-- **After `from_iter` into the frame at `o`** of a nonempty slice (from a cut through a walk writing the return
slot): the new vector joins the headers, its elements the slice's; the other vectors, the extra blocks' bytes, the
frame's bytes above the return slot outside the header kept. -/
theorem fi_gen (hpre : Pre K Kc m) {st st1 st2 : MachineState} (hB : Body K m st) {hs : List (BitVec 64)}
    {ex : List (BitVec 64 × Nat)} {o : Nat} (ho : o + 24 ≤ 488)
    (hhs : ∀ v ∈ hs, v = sv m ∨ ∃ o', v = fa m o' ∧ o' + 24 ≤ 488 ∧ (o' + 24 ≤ o ∨ o + 24 ≤ o'))
    (hH1 : Heap K m st1.data.dmem hs ex) (hexm : ∀ r ∈ ex, r.2 ≠ 0 → Mapped st1.data.dmem r.1 r.2 ∧ NoWrap r.1 r.2)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df) (hsp1 : rspOf st1.data = R0 m)
    (hdi1 : reg st1.data .rdi = fa m o) (hP1 : FromIter4.Pre st1.data) (hl0 : FromIter4.lenOf st1.data ≠ 0)
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64) (hq : FromIter4.Post st1.data st2.data) :
    Body K m st2 ∧ Heap K m st2.data.dmem (hs ++ [fa m o]) ex ∧
      lenAt st2.data.dmem (fa m o) = FromIter4.cntOf st1.data ∧
      (∀ t < FromIter4.cntOf st1.data, word128 st2.data.dmem (ptrAt st2.data.dmem (fa m o) + BitVec.ofNat 64 (16 * t))
        = word128 st1.data.dmem (FromIter4.srcOf st1.data + BitVec.ofNat 64 (16 * t))) ∧
      (∀ v ∈ hs, vecV st2.data.dmem v = vecV st1.data.dmem v) ∧
      (∀ r ∈ ex, ∀ i < r.2,
        st2.data.dmem.get? (r.1 + BitVec.ofNat 64 i) = st1.data.dmem.get? (r.1 + BitVec.ofNat 64 i)) ∧
      (∀ q, (R0 m).toNat + 8 ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 →
        ¬((R0 m).toNat + 8 + o ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 32 + o) →
          st2.data.dmem.get? q = st1.data.dmem.get? q) ∧
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) ∧ st2.data.df = st1.data.df := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  obtain ⟨hcap2, hlen2, -, hnz, hf2, hsv2⟩ := hq
  obtain ⟨hb0, hF, hA, hmv⟩ := hnz hl0
  have hO : FromIter4.outOf st1.data = fa m o := hdi1
  rw [hO] at hcap2 hlen2 hf2
  generalize hP : FromIter4.blk st1.data st2.data = p at hb0 hF hA hmv hf2
  generalize hL : FromIter4.lenOf st1.data = L at hl0 hF hA hf2
  have hcnt : FromIter4.cntOf st1.data = L / 16 := by unfold FromIter4.cntOf; rw [hL]
  have hpP : ptrAt st2.data.dmem (fa m o) = p := by rw [← hP]; unfold FromIter4.blk ptrAt; rw [hO]
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, hsp1, ← r0_8]
  have hko1 : KeptOut m.dmem st1.data.dmem (InRange (sBlk m).1 (sBlk m).2) := hB.ko.trans hk1
  have hwin1 := win_map hpre hko1
  have hlim : ∀ q, InLim m [(0, 0, 8)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  -- What `from_iter` misses.
  have hnY : ∀ q, (st1.data.dmem.get? q).isSome → ¬InRange base size q →
      ¬((R0 m).toNat + 8 + o ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 32 + o) →
      ¬((W K m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat) →
      ¬(InRange (fa m o) 24 q ∨ InRange p L q ∨ InRange base size q ∨
        InRange (FromIter4.W st1.data) (stack + 296) q) := fun q a b c e h => by
    rcases fi_fr hpre hsp1 (by omega) h with h | h | h | h
    · exact c h
    · rw [fresh_in hF.2.1 h] at a; exact absurd a (by decide)
    · exact b h
    · exact e h
  have hwY : ∀ q, (R0 m).toNat ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 →
      ¬((R0 m).toNat + 8 + o ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 32 + o) →
      ¬(InRange (fa m o) 24 q ∨ InRange p L q ∨ InRange base size q ∨
        InRange (FromIter4.W st1.data) (stack + 296) q) := fun q a b c => by
    obtain ⟨nb, hm1⟩ := win_ok hpre hko1 (q := q) (by omega_only [a, hw4]) b
    exact hnY q hm1 nb c (by omega_only [a])
  have hYb : ∀ q, (InLim m [(0, 0, 8)] q ∨ (InRange (fa m o) 24 q ∨ InRange p L q ∨ InRange base size q ∨
      InRange (FromIter4.W st1.data) (stack + 296) q)) →
      Lo K m q ∨ InRange base size q ∨ st.data.dmem.get? q = none ∨ m.dmem.get? q = none := fun q h => by
    rcases h with h | h
    · have := hlim q h; exact .inl (lo_nat hpre (by omega) (by omega))
    · rcases fi_fr hpre hsp1 (by omega) h with h | h | h | h
      · exact .inl (lo_nat hpre (by omega_only [h]) (by omega_only [h, ho]))
      · refine .inr (.inr (.inl ?_))
        cases hq : st.data.dmem.get? q with
        | none => rfl
        | some b =>
          have := hk1 q (by rw [hq]; rfl); rw [fresh_in hF.2.1 h] at this; exact absurd this (by decide)
      · exact .inr (.inl h)
      · exact .inl ⟨h.1, by omega_only [h, hs', hr0]⟩
  have hlvP : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q := fun q hq1 => by
    refine hA.keep q fun he => ?_
    have := hF.2.1 0 (by omega)
    rw [BitVec.add_zero, ← he] at this
    rw [this] at hq1
    exact absurd hq1 (by decide)
  have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := fun q =>
    live_eq hf1 (fun i hi hx => win_reg hpre (by have := hlim _ hx; omega) (by have := hlim _ hx; omega) i hi rfl) q
  have hlvB : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q hq =>
    (hlvP q (hk1 q hq)).trans (hlv1 q)
  have hf12 := hf1.trans hf2
  have hB2 : Body K m st2 :=
    body_alloc (pc := st2.pc) hpre hB hf12 hYb (hk1.trans hsv2.2.1) (hsv2.2.2.trans hdf1) hsp2' hlvB
  -- The new vector.
  obtain ⟨f0', f1', f2'⟩ := fa_win hpre (o := o) (n := 24) (by omega)
  have hMo := (win_part hpre hwin1 f1' f2').1
  have hl16 := hP1.l16
  have hl63 := hP1.l63
  rw [hL] at hl16 hl63
  have hcntL : L / 16 * 16 = L := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hl16)
  have hc64 : L / 16 < 2 ^ 64 := by omega
  have hcapA : capAt st2.data.dmem (fa m o) = L / 16 := by
    unfold capAt; rw [hcap2, hcnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64]
  have hlenA : lenAt st2.data.dmem (fa m o) = L / 16 := by
    unfold lenAt; rw [hlen2, hcnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64]
  have hc0 : capAt st2.data.dmem (fa m o) ≠ 0 := by rw [hcapA]; omega
  have hvo : VecAt st2.data.dmem (fa m o) 16 := by
    refine ⟨by rw [hlenA, hcapA]; exact Nat.le_refl _, by rw [hcapA, hcntL]; omega, fun _ => ?_⟩
    rw [hpP, hcapA, hcntL]
    exact ⟨hb0, hA.new, hF.2.2.1, hF.1, hF.2.2.2, apart_fresh hF.2.1 hF.1 hMo (by omega) (by decide)⟩
  have hblk : blkR st2.data.dmem (fa m o) 16 = (p, L) := by
    unfold blkR blkAt; rw [ite_eq_right hc0, hpP, hcapA, hcntL]
  -- The headers.
  have hhd : ∀ v ∈ hs, ∀ i < 24, ¬(InRange (fa m o) 24 (v + BitVec.ofNat 64 i) ∨
      InRange p L (v + BitVec.ofNat 64 i) ∨ InRange base size (v + BitVec.ofNat 64 i) ∨
      InRange (FromIter4.W st1.data) (stack + 296) (v + BitVec.ofNat 64 i)) := fun v hv i hi h => by
    rcases hhs v hv with rfl | ⟨o', rfl, ho', hoo⟩
    · have hvn := hpre.sNw
      unfold NoWrap at hvn
      have e : (sv m + BitVec.ofNat 64 i).toNat = (sv m).toNat + i := toNat_add_ofNat _ _ (by omega)
      have hin : InRange (sv m) 24 (sv m + BitVec.ofNat 64 i) := by rw [inRange_iff hvn, e]; omega
      obtain ⟨hm0, -, hnb⟩ := sums_byte hpre (.inl hin)
      have hsm1 : (st1.data.dmem.get? (sv m + BitVec.ofNat 64 i)).isSome :=
        fix_map hpre hko1 (sv m, 24) (by simp [fixL]) (X86.Pilot.ADWt.sv_ne_base hpre) i hi
      have aSW : Apart (W K m) (stack + K + 8) (sv m) 24 := Sep.ap hpre.wSep (i := 1) (j := 3) (by decide)
        (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])
      unfold Apart at aSW
      exact hnY _ hsm1 hnb (by rw [e]; omega) (by rw [e]; omega) h
    · have e := faI_nat hpre (o := o') (i := i) (by omega)
      exact hwY _ (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega) h
  have hel : ∀ v ∈ hs, ∀ i < 16 * lenAt st1.data.dmem v,
      ¬(InRange (fa m o) 24 (ptrAt st1.data.dmem v + BitVec.ofNat 64 i) ∨
        InRange p L (ptrAt st1.data.dmem v + BitVec.ofNat 64 i) ∨
        InRange base size (ptrAt st1.data.dmem v + BitVec.ofNat 64 i) ∨
        InRange (FromIter4.W st1.data) (stack + 296) (ptrAt st1.data.dmem v + BitVec.ofNat 64 i)) :=
    fun v hv i hi h => by
    obtain ⟨hm1, nb, hout⟩ := elem_ok hpre hH1 hv hi
    exact hnY _ hm1 nb (by omega) (by omega) h
  have hexb : ∀ r ∈ ex, ∀ i < r.2, ¬(InRange (fa m o) 24 (r.1 + BitVec.ofNat 64 i) ∨
      InRange p L (r.1 + BitVec.ofNat 64 i) ∨ InRange base size (r.1 + BitVec.ofNat 64 i) ∨
      InRange (FromIter4.W st1.data) (stack + 296) (r.1 + BitVec.ofNat 64 i)) := fun r hr i hi h => by
    obtain ⟨hM, hN⟩ := hexm r hr (by omega)
    obtain ⟨nb, hout⟩ := ex_ok hpre hH1 hr hN hi
    exact hnY _ (hM i hi) nb (by omega) (by omega) h
  have hhw : ∀ v ∈ hs, ∀ o, o ≤ 16 →
      word st2.data.dmem (v + BitVec.ofNat 64 o) = word st1.data.dmem (v + BitVec.ofNat 64 o) := fun v hv o ho =>
    hf2.word fun i hi hx => by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx; exact hhd v hv _ (by omega) hx
  have hold : ∀ u ∈ hs, VecAt st2.data.dmem u 16 ∧ blkR st2.data.dmem u 16 = blkR st1.data.dmem u 16 :=
    fun u hu => by
    have hu1 := hH1.vec u hu
    refine vec_keep hu1 (hhw u hu) (fun hc0 => hlvP _ ?_) hsv2.2.1
    have := (hu1.own hc0).2.2.1 0 (by have := hu1.capOk; omega)
    rwa [BitVec.add_zero] at this
  have hex1 : ∀ r ∈ ex, r.2 ≠ 0 → Mapped st1.data.dmem r.1 r.2 ∧ live st2.data.dmem r.1 = live st1.data.dmem r.1 :=
    fun r hr h0 => by
    have hM := (hexm r hr h0).1
    refine ⟨hM, hlvP _ ?_⟩
    have := hM 0 (by omega)
    rwa [BitVec.add_zero] at this
  have hfro : ∀ i < (blkR st2.data.dmem (fa m o) 16).2,
      st1.data.dmem.get? ((blkR st2.data.dmem (fa m o) 16).1 + BitVec.ofNat 64 i) = none := by
    rw [hblk]; exact hF.2.1
  have hH2 : Heap K m st2.data.dmem (hs ++ [fa m o]) ex := heap_snocX hpre hH1 hko1 hold hex1 hvo hfro
  refine ⟨hB2, hH2, by rw [hlenA, hcnt], fun t ht => ?_, fun v hv => vecV_keep hf2 (hhd v hv) (hel v hv),
    fun r hr i hi => hf2 _ (hexb r hr i hi), fun q a b c => hf2 q (hwY q (by omega) b c), hsv2.1, hsv2.2.2⟩
  rw [hcnt] at ht
  have m0 := hmv t (by rw [hcnt]; exact ht) 0 (by decide)
  have m1 := hmv t (by rw [hcnt]; exact ht) 1 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at m0 m1
  unfold word128
  rw [hpP, BitVec.add_assoc, ← BitVec.ofNat_add, m1, BitVec.add_assoc (FromIter4.srcOf st1.data),
    ← BitVec.ofNat_add, m0]

end

end

end X86.Pilot.ADRows
