module

public import X86.Pilot.NewCall0XKit4
public import X86.Pilot.STKAt

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's `push_packed` calls

`hat_push`: the hints `HAt` through `push_packed`'s stream-level postcondition. `pp_call`: from a walk's call to
`push_packed(&hints, name, &tuple[o..])` (the walk writing only the return address), given `NewCall0XPacked.PPk`:
back at the return with `XB`, the hints `hPush hs name [16 bytes]` (`HAt`), the callee-saved registers and the frame
outside the hints' header (`FK`).
-/

namespace X86.Pilot.NewCall0XKit5

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XPacked

@[expose] public section

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **The hints through a push**: blocks live, allocated, each byte an old block's or not data memory. -/
theorem hat_push {d d' : DataMem} {v : BitVec 64} {hs hs' : List Strm} (h : HAt d0 d v hs) (hk : Kept d0 d)
    (hH : HintsAt d' v hs') (hS : Sep ((v, 24) :: hBlksOf d' v hs'))
    (hb : ∀ r ∈ hBlksOf d' v hs', r.2 ≠ 0 →
      NoWrap r.1 r.2 ∧ Mapped d' r.1 r.2 ∧ Apart r.1 r.2 base size ∧ live d' r.1 = some r.2 ∧
      ∀ j < r.2, InAny (hBlksOf d v hs) (r.1 + BitVec.ofNat 64 j) ∨ d.get? (r.1 + BitVec.ofNat 64 j) = none) :
    HAt d0 d' v hs' := by
  refine ⟨hH, hS, fun x hx hne => ?_⟩
  obtain ⟨nw, mp, rg, lv, bt⟩ := hb x hx hne
  refine ⟨Nat.pos_of_ne_zero hne, nw, mp, rg, fun j hj => ?_, lv⟩
  rcases bt j hj with ⟨r, hr, hin⟩ | hn
  · have hr0 : r.2 ≠ 0 := fun e => by unfold InRange at hin; omega
    exact fresh_at (h.2.2 r hr hr0).fresh hin
  · exact STPush.none_of_kept hk hn

variable [XHostV]

/-- **A `push_packed` call** from a walk's leaf. -/
theorem pp_call {k ret : Nat} {env : Env} (hpp : PPk) (hpre : Pre m) (hx : PX m) (h0 : NewCall0XComp.M0 m i d0)
    {st st1 : MachineState} (hB : XB m i d0 st) {hs : List Strm}
    (hH : HAt d0 st.data.dmem (SP m + BitVec.ofNat 64 176) hs) (hfit : Fit 1 hs)
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
      ∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat))], (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) (hrdi : reg st1.data .rdi = SP m + BitVec.ofNat 64 176)
    {l : Label} {n : Nat} {bs : List UInt8} (hz : ((X86.Code.image.find l).map fun p => usizes p.1) = some n)
    (hbs : BytesAt m.dmem (Labels.label l).toBitVec bs) (hl : bs.length = n) (hn0 : 0 < n) (hn32 : n < 2 ^ 32)
    (hlab : (Labels.label l).toBitVec.toNat < 2 ^ 32)
    (hrsi : reg st1.data .rsi = (Labels.label l).toBitVec) (hrdx : reg st1.data .rdx = BitVec.ofNat 64 n)
    {o : Nat} (ho : o + 16 ≤ 2468) (hrcx : reg st1.data .rcx = xT m i + BitVec.ofNat 64 o)
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Push_packed_e3db89c8.sym ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → XB m i d0 st2 →
      HAt d0 st2.data.dmem (SP m + BitVec.ofNat 64 176) (hPush hs bs [word128 m.dmem (xT m i + BitVec.ofNat 64 o)]) →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) → FK m st.data.dmem st2.data.dmem →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hKW : KW = 392 := rfl
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hv : (SP m + BitVec.ofNat 64 176).toNat = (R m).toNat + 192 := by rw [sp_r]; exact r_off hpre (by decide)
  have hW1 : (MallocKit.W KW st1.data).toNat = (R m).toNat + 8 - (stack + KW) := by
    unfold MallocKit.W
    rw [hsp1]
    rw [toNat_below (by rw [hR8]; omega_only [g0, g3, hK, hKW]), hR8]
  have kG := hpre.kG
  unfold Apart at kG
  have hk01 : Kept d0 st1.data.dmem := hB.kp.trans hk1
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans hk01
  have hlv1 : live st1.data.dmem = live st.data.dmem := live_walk hpre hf1 (by decide)
  have H1 := hat_walk hpre hB hH hf1 (by decide) hlv1
  have hi := hB.rng
  obtain ⟨tM, tN, tZ, tG, -⟩ := hx.tM i hi.1 hi.2
  have tN' := tN
  unfold NoWrap at tN'
  unfold Apart at tZ tG
  have hxo : (xT m i + BitVec.ofNat 64 o).toNat = (xT m i).toNat + o := toNat_add_ofNat _ _ (by omega_only [tN', ho])
  have hWd0 := part_ok (z_d0 hpre hB) hpre.kNw (Kept.refl _) (b := MallocKit.W KW st1.data) (n := stack + KW + 8)
    (by omega_only [hW1, g0, g2, g3, hK, hKW]) (by omega_only [hW1, g0, g2, g3, hK, hKW])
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
  have h8 : 0 < stack + KW + 8 := Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 8 _)
  have hpre1 : NewCall0XPacked.Pre hs st1.data := by
    refine ⟨⟨by rw [hsp1, hR8]; omega_only [g0, g3, hK, hKW], ?_, ?_, ?_, hdf1.trans (hB.cf.df.trans hpre.df)⟩,
      by rw [hsp1, hR8]; omega_only [g5],
      ?_, ?_, ?_, ?_, by rw [hrdi]; exact H1.1, ?_, by unfold hR; rw [hrdi]; exact H1.2.1, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ⟨by rw [hdx]; exact hn32, hfit⟩⟩
    · exact (part_ok hpre.kMap hpre.kNw hkm1 (by omega_only [hW1, g0, g2, g3, hK, hKW])
        (by omega_only [hW1, g0, g2, g3, hK, hKW])).1
    · exact (part_ok hpre.kMap hpre.kNw hkm1 (by omega_only [hW1, g0, g2, g3, hK, hKW])
        (by omega_only [hW1, g0, g2, g3, hK, hKW])).2
    · unfold Apart; omega_only [hW1, kG, g0, g2, g3, hK, hKW]
    · rw [hrcx]; exact (part_ok tM tN hkm1 (by rw [hxo]; omega_only []) (by rw [hxo]; omega_only [ho])).1
    · rw [hrcx]; unfold NoWrap; rw [hxo]; omega_only [ho, tN']
    · rw [hrcx]; unfold Apart; rw [hxo]; omega_only [ho, tZ, hW1, g0, g2, g3, hK, hKW]
    · rw [hrcx]; unfold Apart; rw [hxo]; omega_only [ho, tG]
    · rw [hrdi]; exact part_ok hpre.kMap hpre.kNw hkm1 (by rw [hv]; omega_only [g0, g2, g3, hK])
        (by rw [hv]; omega_only [g0, g2, g3, hK])
    · intro x hx' hne
      rw [hR, hrdi] at hx'
      rcases List.mem_cons.mp hx' with rfl | hx'
      · unfold NoWrap; dsimp only; rw [hv]; omega_only [g0, g6]
      · exact (H1.2.2 x hx' hne).nw
    · intro x hx' hne
      rw [hR, hrdi] at hx'
      rcases List.mem_cons.mp hx' with rfl | hx'
      · unfold Apart; dsimp only; rw [hv]; omega_only [hW1, g0, g3, hK, hKW]
      · have fb := H1.2.2 x hx' hne
        exact apart_fresh fb.pos h8 fb.nw fb.fresh hWd0.1
    · intro x hx' hne _
      rw [hR, hrdi] at hx'
      rcases List.mem_cons.mp hx' with rfl | hx'
      · unfold Apart; dsimp only; rw [hv]; omega_only [kG, g0, g2, g3, hK]
      · exact (H1.2.2 x hx' hne).rg
    · rw [hrsi, hdx]
      exact ⟨hnM.of_kept hkm1, by unfold NoWrap; omega_only [hlab, hn32]⟩
    · intro _ x hx' hne
      rw [hrsi, hdx]
      rw [hR, hrdi] at hx'
      rcases List.mem_cons.mp hx' with rfl | hx'
      · unfold Apart; dsimp only; rw [hv]; omega_only [hZn, g0, g2, g3, hK]
      · have fb := H1.2.2 x hx' hne
        exact (apart_fresh fb.pos hn0 fb.nw fb.fresh (hnM.of_kept hB.k0)).symm
    · intro _
      rw [hrsi, hdx]
      unfold Apart; omega_only [hZn, hW1, g0, g2, g3, hK, hKW]
    · intro _ hs0
      rw [hrsi, hdx]
      exact ADEqT.apart_img hz hn0 (by omega_only [hn32]) hx.imgA (r := (base, size))
        (List.mem_cons_of_mem _ List.mem_cons_self) base_nw (Nat.pos_of_ne_zero hs0)
  refine call_leaf hpc (hpp hs) hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hH2, hS2, hb2, hlv2, hf2, hcs, hk2, hdf2⟩ := hQ
  have hname : NewCall0XPacked.nameOf st1.data = bs := by
    unfold NewCall0XPacked.nameOf
    rw [hrsi, hdx, ← hl]
    exact bytesAt_of hbs1
  have hval : word128 st1.data.dmem (reg st1.data .rcx) = word128 m.dmem (xT m i + BitVec.ofNat 64 o) := by
    rw [hrcx]
    exact tup128 hpre hx hi hfr1 h0 ho
  rw [hrdi] at hH2 hS2 hb2 hlv2 hf2 hk2
  unfold hsP at hH2 hS2 hb2
  rw [hname, hval] at hH2 hS2 hb2
  -- An old block's byte is fresh since the head.
  have hold : ∀ q, InAny (hBlksOf st1.data.dmem (SP m + BitVec.ofNat 64 176) hs) q → d0.get? q = none :=
    fun q ⟨r, hr, hin⟩ => by
      have hr0 : r.2 ≠ 0 := fun e => by unfold InRange at hin; omega
      exact fresh_at (H1.2.2 r hr hr0).fresh hin
  have hfr0 : ∀ q, (R m).toNat ≤ q.toNat → q.toNat < (R m).toNat + 3392 → (d0.get? q).isSome :=
      fun q h1 h2 => by
    exact STKAt.mapped_in (z_d0 hpre hB) (r_in_Z hpre h1 h2)
  have hvN : NoWrap (SP m + BitVec.ofNat 64 176) 24 := by unfold NoWrap; rw [hv]; omega_only [g0, g6]
  have hWN : NoWrap (MallocKit.W KW st1.data) (stack + KW) := by unfold NoWrap; omega_only [hW1, g0, g3, g6, hK, hKW]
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
        exact .inl (by rw [inRange_iff g4]; omega_only [hq, g0, g2, g3, hK, hKW])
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
        exact .inl (by omega_only [hq, h832, g0, g3, hK, hKW])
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
  refine cont st2 hpc2 hB2 (hat_push H1 hk01 hH2 hS2 hb2) hcs fun o' h16 h3 hh => ?_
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
    omega_only [h, h16, g0, g3, hK, hKW]
  · have := hk01 _ hs0
    rw [h] at this
    exact absurd this (by decide)

end

end X86.Pilot.NewCall0XKit5
