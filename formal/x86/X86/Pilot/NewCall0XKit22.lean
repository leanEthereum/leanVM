module

public import X86.Pilot.NewCall0XKit21

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's `Hints::push` call, another vector kept

`ph_callV`: `NewCall0XKit13.ph_callO` with another vector at frame `ow` (its block apart from the entry's and the
hints' blocks): back at the return, that vector kept and its block apart from the new hints' blocks. `hat_nil`: the
empty hints from their header.
-/

namespace X86.Pilot.NewCall0XKit22

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XPacked X86.Pilot.NewCall0XKit6 X86.Pilot.STHPush
  X86.Pilot.NewCall0XKit21

@[expose] public section

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [XHostV] in
/-- **The empty hints** at `v`: capacity and length zero. -/
theorem hat_nil {d : DataMem} {v : BitVec 64} (hc : capAt d v = 0) (hl : lenAt d v = 0) : HAt d0 d v [] := by
  have hb : hBlksOf d v [] = [(ptrAt d v, 0)] := by
    simp only [hBlksOf, hBlks, blkR, blkAt, hc, ↓reduceIte, List.length_nil, List.range_zero, List.flatMap_nil]
  refine ⟨⟨⟨Nat.le_of_eq (hl.trans hc.symm), by rw [hc]; decide, fun h => absurd hc h⟩, hl,
    fun i hi => absurd hi (Nat.not_lt_zero _)⟩, ?_, ?_⟩
  · rw [hb]
    exact List.pairwise_pair.mpr fun _ h => absurd rfl h
  · rw [hb]
    intro x hx hne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact absurd rfl hne

/-- **A `Hints::push` call** from a walk's leaf, the entry at frame `ov`, another vector at `ow` kept. -/
theorem ph_callV {k ret : Nat} {env : Env} (hph : STHLv.PH 328) (hpre : Pre m) (hx : PX m)
    (h0 : NewCall0XComp.M0 m i d0) {st st1 : MachineState} (hB : XB m i d0 st) {hs : List Strm} {es : List V}
    (hH : HAt d0 st.data.dmem (SP m + BitVec.ofNat 64 176) hs) (hfit : Fit 1 hs)
    {ov : Nat} (hovA : 200 ≤ ov) (hovB : ov + 40 ≤ 3392) (hV : VAt d0 st.data.dmem (SP m + BitVec.ofNat 64 ov) es)
    (hD : DSep st.data.dmem (SP m + BitVec.ofNat 64 176) (SP m + BitVec.ofNat 64 ov) hs)
    {ow : Nat} (howA : 200 ≤ ow) (howB : ow + 40 ≤ 3392) {es' : List V}
    (hW : VAt d0 st.data.dmem (SP m + BitVec.ofNat 64 ow) es')
    (hDW : DSep st.data.dmem (SP m + BitVec.ofNat 64 176) (SP m + BitVec.ofNat 64 ow) hs)
    (hVW : VSep st.data.dmem (SP m + BitVec.ofNat 64 ov) (SP m + BitVec.ofNat 64 ow))
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
      ∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat))], (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) (hrdi : reg st1.data .rdi = SP m + BitVec.ofNat 64 176)
    {l : Label} {n : Nat} {bs : List UInt8} (hz : ((X86.Code.image.find l).map fun p => usizes p.1) = some n)
    (hbs : BytesAt m.dmem (Labels.label l).toBitVec bs) (hl : bs.length = n) (hn0 : 0 < n) (hn32 : n < 2 ^ 32)
    (hlab : (Labels.label l).toBitVec.toNat < 2 ^ 32)
    (hrsi : reg st1.data .rsi = (Labels.label l).toBitVec) (hrdx : reg st1.data .rdx = BitVec.ofNat 64 n)
    (hrcx : reg st1.data .rcx = SP m + BitVec.ofNat 64 ov)
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Push_e369d0fd.sym ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → XB m i d0 st2 →
      HAt d0 st2.data.dmem (SP m + BitVec.ofNat 64 176) (hPush hs bs es) →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) → FK m st.data.dmem st2.data.dmem →
      VAt d0 st2.data.dmem (SP m + BitVec.ofNat 64 ow) es' →
      DSep st2.data.dmem (SP m + BitVec.ofNat 64 176) (SP m + BitVec.ofNat 64 ow) (hPush hs bs es) →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hv : (SP m + BitVec.ofNat 64 176).toNat = (R m).toNat + 192 := by rw [sp_r]; exact r_off hpre (by decide)
  have he : (SP m + BitVec.ofNat 64 ov).toNat = (R m).toNat + (16 + ov) := by
    rw [sp_r]; exact r_off hpre (by omega_only [hovB])
  have hW1 : (MallocKit.W 328 st1.data).toNat = (R m).toNat + 8 - (stack + 328) := by
    unfold MallocKit.W
    rw [hsp1]
    rw [toNat_below (by rw [hR8]; omega_only [g0, g3, hK]), hR8]
  have kG := hpre.kG
  unfold Apart at kG
  have hk01 : Kept d0 st1.data.dmem := hB.kp.trans hk1
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans hk01
  have hlv1 : live st1.data.dmem = live st.data.dmem := live_walk hpre hf1 (by decide)
  have hfr0 : ∀ q, (R m).toNat ≤ q.toNat → q.toNat < (R m).toNat + 3392 → (d0.get? q).isSome :=
    fun q h1 h2 => STKAt.mapped_in (z_d0 hpre hB) (r_in_Z hpre h1 h2)
  have hY0 : ∀ q, (∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat))],
      (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2) → (d0.get? q).isSome :=
    fun q ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      exact hfr0 q (by omega_only [h1]) (by omega_only [h2])
  have hlvq : ∀ q, d0.get? q = none → live st1.data.dmem q = live st.data.dmem q := fun q _ => by rw [hlv1]
  have H1 := hat_walk hpre hB hH hf1 (by decide) hlv1
  obtain ⟨V1, hp1, hc1⟩ := vat_move hV hf1 (fun k hk ⟨p, hp, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    dsimp only at h1 h2
    rw [sp_add, r_off hpre (by omega)] at h1 h2
    omega) hY0 hlvq
  have hbl := blks_move hH hf1 (fun k hk ⟨p, hp, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    dsimp only at h1 h2
    rw [sp_add, r_off hpre (by omega)] at h1 h2
    omega) hY0 hlvq
  have D1 : DSep st1.data.dmem (SP m + BitVec.ofNat 64 176) (SP m + BitVec.ofNat 64 ov) hs :=
    fun x hx hne hc => by
      rw [hbl] at hx
      rw [hc1] at hc
      rw [hp1, hc1]
      exact hD x hx hne hc
  have hi := hB.rng
  have hWd0 := part_ok (z_d0 hpre hB) hpre.kNw (Kept.refl _) (b := MallocKit.W 328 st1.data)
    (n := stack + 328 + 8) (by omega_only [hW1, g0, g2, g3, hK]) (by omega_only [hW1, g0, g2, g3, hK])
  have hnM : Mapped m.dmem (Labels.label l).toBitVec n := hl ▸ Mapped.of_bytesAt hbs
  have hZn := ADEqT.apart_img hz hn0 (by omega_only [hn32]) hx.imgA (r := (Z m, stack + KS + 8))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hpre.kNw
    (by show 0 < stack + KS + 8; omega_only [hK])
  unfold Apart at hZn
  have hdx : (reg st1.data .rdx).toNat = n := by rw [hrdx, BitVec.toNat_ofNat]; omega_only [hn32]
  have hfr1 : Fr m d0 st1.data.dmem := (hB.fr.trans hf1).mono fun q hq => by
    rcases hq with hq | ⟨p, hp, h1, h2⟩
    · exact hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      exact .inl (r_in_Z hpre (by omega_only [h1]) (by omega_only [h2]))
  have hbs1 := name_st hx hfr1 h0 hz (by omega_only [hn32]) hbs hl
  have h8 : 0 < stack + 328 + 8 := Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 8 _)
  have hvM0 : Mapped d0 (SP m + BitVec.ofNat 64 176) 24 :=
    (part_ok (z_d0 hpre hB) hpre.kNw (Kept.refl _) (by rw [hv]; omega_only [g0, g2, g3, hK])
      (by rw [hv]; omega_only [g0, g2, g3, hK])).1
  have heM0 : Mapped d0 (SP m + BitVec.ofNat 64 ov) 24 :=
    (part_ok (z_d0 hpre hB) hpre.kNw (Kept.refl _) (by rw [he]; omega_only [g0, g2, g3, hK, hovA, hovB])
      (by rw [he]; omega_only [g0, g2, g3, hK, hovA, hovB])).1
  have hnM0 : Mapped d0 (Labels.label l).toBitVec n := hnM.of_kept hB.k0
  have hsep : Sep ((SP m + BitVec.ofNat 64 176, 24) :: (SP m + BitVec.ofNat 64 ov, 24) ::
      ((Labels.label l).toBitVec, n) :: blkR st1.data.dmem (SP m + BitVec.ofNat 64 ov) 16 ::
      hBlksOf st1.data.dmem (SP m + BitVec.ofNat 64 176) hs ++
      [(MallocKit.W 328 st1.data, stack + 328 + 8), (base, size)]) := by
    refine sep_mk (List.pairwise_cons.mp H1.2.1).2
      (fun _ _ => by unfold Apart; dsimp only; rw [hv, he]; omega_only [hovA, hovB])
      (fun _ _ => by unfold Apart; dsimp only; rw [hv]; omega_only [hZn, g0, g2, g3, hK])
      (vat_sr (x := (SP m + BitVec.ofNat 64 176, 24)) fun _ h0 => vat_fresh V1 hvM0 (by show 0 < 24; decide) h0).symm
      (fun x hx => (List.pairwise_cons.mp H1.2.1).1 x hx)
      (fun _ _ => by unfold Apart; dsimp only; rw [hv]; omega_only [hW1, g0, g3, hK])
      (fun _ _ => by unfold Apart; dsimp only; rw [hv]; omega_only [kG, g0, g2, g3, hK])
      (fun _ _ => by unfold Apart; dsimp only; rw [he]; omega_only [hZn, g0, g2, g3, hK, hovA, hovB])
      (vat_sr (x := (SP m + BitVec.ofNat 64 ov, 24)) fun _ h0 => vat_fresh V1 heM0 (by show 0 < 24; decide) h0).symm
      (fun x hx _ hne => by
        have fb := H1.2.2 x hx hne
        exact (apart_fresh fb.pos (by decide) fb.nw fb.fresh heM0).symm)
      (fun _ _ => by unfold Apart; dsimp only; rw [he]; omega_only [hW1, g0, g3, hK, hovA, hovB])
      (fun _ _ => by unfold Apart; dsimp only; rw [he]; omega_only [kG, g0, g2, g3, hK, hovA, hovB])
      (vat_sr (x := ((Labels.label l).toBitVec, n)) fun _ h0 => vat_fresh V1 hnM0 hn0 h0).symm
      (fun x hx _ hne => by
        have fb := H1.2.2 x hx hne
        exact (apart_fresh fb.pos hn0 fb.nw fb.fresh hnM0).symm)
      (fun _ _ => by unfold Apart; dsimp only; omega_only [hZn, hW1, g0, g2, g3, hK])
      (fun _ hs0 => ADEqT.apart_img hz hn0 (by omega_only [hn32]) hx.imgA (r := (base, size))
        (List.mem_cons_of_mem _ List.mem_cons_self) base_nw (Nat.pos_of_ne_zero hs0))
      (fun x hx => vat_sr fun hne h0 => D1 x hx hne h0)
      (vat_sr (x := (MallocKit.W 328 st1.data, stack + 328 + 8)) fun _ h0 => vat_fresh V1 hWd0.1 h8 h0)
      (vat_sr (x := (base, size)) fun _ h0 => (V1.2.2 h0).rg)
      (fun x hx hne _ => by
        have fb := H1.2.2 x hx hne
        exact apart_fresh fb.pos h8 fb.nw fb.fresh hWd0.1)
      (fun x hx hne _ => (H1.2.2 x hx hne).rg)
      (fun _ _ => by unfold Apart; dsimp only; omega_only [hW1, kG, g0, g2, g3, hK])
  have hpre1 : HPush.Pre 328 hs st1.data := by
    refine ⟨⟨by rw [hsp1, hR8]; omega_only [g0, g3, hK], ?_, ?_, ?_, hdf1.trans (hB.cf.df.trans hpre.df)⟩,
      by rw [hsp1, hR8]; omega_only [g5], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (part_ok hpre.kMap hpre.kNw hkm1 (by omega_only [hW1, g0, g2, g3, hK])
        (by omega_only [hW1, g0, g2, g3, hK])).1
    · exact (part_ok hpre.kMap hpre.kNw hkm1 (by omega_only [hW1, g0, g2, g3, hK])
        (by omega_only [hW1, g0, g2, g3, hK])).2
    · unfold Apart; omega_only [hW1, kG, g0, g2, g3, hK]
    · show HintsAt st1.data.dmem (reg st1.data .rdi) hs
      rw [hrdi]; exact H1.1
    · simp only [HPush.hOf, HPush.eOf, HPush.nmOf, HPush.nlOf]
      rw [hrdi, hrcx, hrsi, hdx]
      exact hsep
    · show Mapped st1.data.dmem (reg st1.data .rdi) 24 ∧ NoWrap (reg st1.data .rdi) 24
      rw [hrdi]
      exact part_ok hpre.kMap hpre.kNw hkm1 (by rw [hv]; omega_only [g0, g2, g3, hK])
        (by rw [hv]; omega_only [g0, g2, g3, hK])
    · show Mapped st1.data.dmem (reg st1.data .rcx) 24 ∧ NoWrap (reg st1.data .rcx) 24
      rw [hrcx]
      exact part_ok hpre.kMap hpre.kNw hkm1 (by rw [he]; omega_only [g0, g2, g3, hK, hovA, hovB])
        (by rw [he]; omega_only [g0, g2, g3, hK, hovA, hovB])
    · show Mapped st1.data.dmem (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
        NoWrap (reg st1.data .rsi) (reg st1.data .rdx).toNat
      rw [hrsi, hdx]
      exact ⟨hnM.of_kept hkm1, by unfold NoWrap; omega_only [hlab, hn32]⟩
    · show VecAt st1.data.dmem (reg st1.data .rcx) 16
      rw [hrcx]
      exact V1.1
    · refine ⟨show (reg st1.data .rdx).toNat < 2 ^ 32 by rw [hdx]; exact hn32, by have := hfit.1; omega,
        fun s hs' => by have := hfit.2 s hs'; omega⟩
  refine call_leaf hpc (hph hs) hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨⟨hH2, hS2, hpv2, hf2, hcs, hk2, hdf2⟩, hlb2, hlv2⟩ := hQ
  have hname : HPush.nameOf st1.data = bs := by
    unfold HPush.nameOf HPush.nmOf HPush.nlOf
    rw [hrsi, hdx, ← hl]
    exact bytesAt_of hbs1
  simp only [hname, HPush.hOf, HPush.eOf] at hH2 hS2 hpv2 hlb2 hlv2 hf2 hk2
  rw [hrdi] at hH2 hS2 hpv2 hlb2 hlv2 hf2 hk2
  rw [hrcx] at hH2 hS2 hpv2 hlb2
  rw [V1.2.1] at hH2 hS2 hpv2 hlb2
  have hb2 := fun r hr hne => have l := hlb2 r hr hne; And.intro l.1 (And.intro l.2.1 (And.intro l.2.2.1
    (And.intro l.2.2.2 (hpv2 r hr))))
  -- An old block's byte, or the entry block's, is fresh since the head.
  have hold : ∀ q, InAny (hBlksOf st1.data.dmem (SP m + BitVec.ofNat 64 176) hs) q → d0.get? q = none :=
    fun q ⟨r, hr, hin⟩ => by
      have hr0 : r.2 ≠ 0 := fun e => by unfold InRange at hin; omega
      exact fresh_at (H1.2.2 r hr hr0).fresh hin
  have holdB : ∀ q, InAny (blkR st1.data.dmem (SP m + BitVec.ofNat 64 ov) 16 ::
      hBlksOf st1.data.dmem (SP m + BitVec.ofNat 64 176) hs) q → d0.get? q = none :=
    fun q ⟨r, hr, hin⟩ => by
      rcases List.mem_cons.mp hr with rfl | hr
      · have hr0 : (blkR st1.data.dmem (SP m + BitVec.ofNat 64 ov) 16).2 ≠ 0 := fun e => by
          unfold InRange at hin; omega
        have h0 : capAt st1.data.dmem (SP m + BitVec.ofNat 64 ov) ≠ 0 := fun h0 =>
          hr0 (by simp only [blkR, blkAt, h0, ↓reduceIte])
        have fb := V1.2.2 h0
        rw [blk_of h0] at hin
        exact fresh_at fb.fresh hin
      · exact hold q ⟨r, hr, hin⟩
  have hvN : NoWrap (SP m + BitVec.ofNat 64 176) 24 := by unfold NoWrap; rw [hv]; omega_only [g0, g6]
  have hWN : NoWrap (MallocKit.W 328 st1.data) (stack + 328) := by
    unfold NoWrap; omega_only [hW1, g0, g3, g6, hK]
  have hbnw := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbnw
  have hsp2' : rspOf st2.data = SP m := by rw [hsp2, hsp1, BitVec.add_assoc]; rfl
  have hB2 : XB m i d0 st2 := by
    refine xb_move hpre hB (hf1.trans hf2) (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_) (hdf2.trans hdf1)
      hsp2' (fun q hq => ?_)
    · rcases hq with ⟨p, hp, h1, h2⟩ | hq | hq | hq | hq | hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        dsimp only at h1 h2
        exact .inl (r_in_Z hpre (by omega_only [h1]) (by omega_only [h2]))
      · rw [inRange_iff hvN, hv] at hq
        exact .inl (r_in_Z hpre (by omega_only [hq]) (by omega_only [hq]))
      · exact .inr (.inr (hold q hq))
      · exact .inr (.inl hq)
      · rw [inRange_iff hWN, hW1] at hq
        exact .inl (by rw [inRange_iff g4]; omega_only [hq, g0, g2, g3, hK])
      · exact .inr (.inr (STPush.none_of_kept hk01 hq))
    · intro o' ho'
      have h832 : 832 ≤ o' ∧ o' + 8 ≤ 3392 := by
        simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho'; omega
      rcases hq with ⟨p, hp, h1, h2⟩ | hq | ⟨r, hr, hin⟩ | hq | hq | hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        dsimp only at h1 h2
        exact .inl (by omega_only [h2, h832])
      · rw [inRange_iff hvN, hv] at hq
        exact .inl (by omega_only [hq, h832])
      · have hr0 : r.2 ≠ 0 := fun e => by unfold InRange at hin; omega
        have fb := H1.2.2 r hr hr0
        exact fresh_xbO hpre hB fb.pos fb.nw fb.fresh hin o' ho'
      · rw [inRange_iff hbnw] at hq
        omega_only [hq, kG, g0, g2, g3, hK, h832]
      · rw [inRange_iff hWN, hW1] at hq
        exact .inl (by omega_only [hq, h832, g0, g3, hK])
      · rcases Nat.lt_or_ge q.toNat ((R m).toNat + o') with h | h
        · exact .inl h
        · refine .inr (Classical.byContradiction fun hc => ?_)
          have := hk01 q (hfr0 q (by omega_only [h]) (by omega_only [hc, h832]))
          rw [hq] at this
          exact absurd this (by decide)
    · have h1 := hk01 q hq
      by_cases hin : InAny (hBlksOf st1.data.dmem (SP m + BitVec.ofNat 64 176) hs) q
      · rw [hold q hin] at hq; exact absurd hq (by decide)
      · exact hk2 q hin h1
    · rw [hlv2 q (hk01 q hq) fun hin => by rw [hold q hin] at hq; exact absurd hq (by decide), hlv1]
  have hFK : FK m st.data.dmem st2.data.dmem := fun o' h16 h3 hh => by
    have hq : (R m + BitVec.ofNat 64 o').toNat = (R m).toNat + o' := r_off hpre h3
    have hs0 := hfr0 (R m + BitVec.ofNat 64 o') (by omega_only [hq]) (by omega_only [hq, h3])
    have e1 : st1.data.dmem.get? (R m + BitVec.ofNat 64 o') = st.data.dmem.get? (R m + BitVec.ofNat 64 o') :=
      hf1 _ fun ⟨p, hp, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        dsimp only at h1 h2
        omega_only [h2, hq, h16]
    refine (hf2 _ fun h => ?_).trans e1
    rcases h with h | h | h | h | h
    · rw [inRange_iff hvN, hv, hq] at h
      omega_only [h, hh]
    · rw [hold _ h] at hs0; exact absurd hs0 (by decide)
    · rw [inRange_iff hbnw, hq] at h
      omega_only [h, kG, g0, g2, g3, hK, h3]
    · rw [inRange_iff hWN, hW1, hq] at h
      omega_only [h, h16, g0, g3, hK]
    · have := hk01 _ hs0
      rw [h] at this
      exact absurd this (by decide)
  -- The other vector: its header in the frame, its block apart from the push's writes.
  obtain ⟨W1, hpw1, hcw1⟩ := vat_move hW hf1 (fun k hk ⟨p, hp, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    dsimp only at h1 h2
    rw [sp_add, r_off hpre (by omega)] at h1 h2
    omega) hY0 hlvq
  have hd0none : ∀ q, (d0.get? q).isSome → d0.get? q = none → False := fun q h1 h2 => by
    rw [h2] at h1; exact absurd h1 (by decide)
  have hBK : BK st.data.dmem st2.data.dmem (blkR st.data.dmem (SP m + BitVec.ofNat 64 ow) 16) := fun hne => by
    have h0 : capAt st.data.dmem (SP m + BitVec.ofNat 64 ow) ≠ 0 := fun h0 =>
      hne (by simp only [blkR, blkAt, h0, ↓reduceIte])
    rw [blk_of h0]
    have fb := hW.2.2 h0
    have h01 : capAt st1.data.dmem (SP m + BitVec.ofNat 64 ow) ≠ 0 := by rw [hcw1]; exact h0
    have fb1 := W1.2.2 h01
    rw [hpw1, hcw1] at fb1
    have hout : ∀ k < capAt st.data.dmem (SP m + BitVec.ofNat 64 ow) * 16,
        ¬InAny (hBlksOf st1.data.dmem (SP m + BitVec.ofNat 64 176) hs)
          (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 ow) + BitVec.ofNat 64 k) := fun k hk ⟨r, hr, hin⟩ => by
      have hr0 : r.2 ≠ 0 := fun e => by unfold InRange at hin; omega
      have := hDW r (by rw [← hbl]; exact hr) hr0 h0
      exact not_inRange_of_apart this fb.nw (H1.2.2 r hr hr0).nw hk hin
    refine ⟨fun k hk => (hf2 _ fun hq => ?_).trans (hf1 _ fun hy => hd0none _ (hY0 _ hy) (fb.fresh k hk)), ?_⟩
    · rcases hq with hq | hq | hq | hq | hq
      · rw [inRange_iff hvN, hv] at hq
        exact hd0none _ (hfr0 _ (by omega_only [hq]) (by omega_only [hq])) (fb.fresh k hk)
      · exact hout k hk hq
      · exact not_inRange_of_apart fb.rg fb.nw base_nw hk hq
      · exact not_inRange_of_apart (apart_fresh fb.pos h8 fb.nw fb.fresh hWd0.1) fb.nw hWd0.2 hk
          (PushSiteKit.inRange_le hq (by omega))
      · dsimp only at hq
        have h2 := fb1.map k hk
        rw [hq] at h2
        exact absurd h2 (by decide)
    · rw [hlv2 _ (by have := fb1.map 0 fb.pos; rwa [BitVec.add_zero] at this) fun hin => by
        have := hout 0 fb.pos
        rw [BitVec.add_zero] at this
        exact this hin, hlv1]
  obtain ⟨W2, hpw2, hcw2⟩ := vat_kb hW (fun k hk => by
    rw [sp_add]; exact hFK _ (by omega) (by omega) (by omega)) hBK
  refine cont st2 hpc2 hB2 (hat_push2 holdB hk01 hH2 hS2 hb2) hcs hFK W2 fun x hx hne hc => ?_
  rw [hcw2] at hc
  rw [hpw2, hcw2]
  have fb := hW.2.2 hc
  obtain ⟨xn, -, -, -, xb⟩ := hb2 x hx hne
  refine (apart_of_out xn (Nat.pos_of_ne_zero hne) fb.pos fun k hk hin => ?_).symm
  obtain ⟨j, hj, he⟩ := PushSiteKit.of_inRange hin
  rcases xb j hj with ⟨r, hr, hin'⟩ | hn
  · rw [← he] at hin'
    rcases List.mem_cons.mp hr with rfl | hr
    · have hc0 : capAt st1.data.dmem (SP m + BitVec.ofNat 64 ov) ≠ 0 := fun h0 => by
        simp only [blkR, blkAt, h0, ↓reduceIte] at hin'
        exact PushLoopKit.not_in0 hin'
      rw [blk_of hc0] at hin'
      have hc0' : capAt st.data.dmem (SP m + BitVec.ofNat 64 ov) ≠ 0 := by rw [← hc1]; exact hc0
      rw [hp1, hc1] at hin'
      exact not_inRange_of_apart (hVW hc0' hc).symm fb.nw (hV.2.2 hc0').nw hk hin'
    · have hr0 : r.2 ≠ 0 := fun e => by unfold InRange at hin'; omega
      have := hDW r (by rw [← hbl]; exact hr) hr0 hc
      exact not_inRange_of_apart this fb.nw (H1.2.2 r hr hr0).nw hk hin'
  · rw [← he] at hn
    have := W1.2.2 (by rw [hcw1]; exact hc)
    rw [hpw1, hcw1] at this
    have h2 := this.map k hk
    rw [hn] at h2
    exact absurd h2 (by decide)
end

end X86.Pilot.NewCall0XKit22
