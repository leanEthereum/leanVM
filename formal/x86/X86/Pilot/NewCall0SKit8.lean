module

public import X86.Pilot.NewCall0XKit7
public import X86.Pilot.NewCall0SKit6

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanSPHINCS slot's `Hints::push` call from a walk

`ph_callS`: as `NewCall0XKit7.ph_call` for `SH` (the hints at 96) and the entry the vector at frame `e`: back at the
return with `SH` of `hPush hs name es`, the callee-saved registers and the frame outside the hints' header (`FKs`).
-/

namespace X86.Pilot.NewCall0SKit8

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XPacked X86.Pilot.NewCall0XKit6 X86.Pilot.STHPush
  X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SSteps9

@[expose] public section

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **The frame's bytes from offset 16 outside the hints' header kept.** -/
def FKs (m : MachineData) (d d' : DataMem) : Prop :=
  ∀ o, 16 ≤ o → o < 3392 → (o < 112 ∨ 136 ≤ o) →
    d'.get? (R m + BitVec.ofNat 64 o) = d.get? (R m + BitVec.ofNat 64 o)

/-- **An item of the image through a frame walk**, as at the entry. -/
theorem name_walk (hpre : Pre m) (hP : PS m) {st : MachineState} (hB : SB m i d0 st) {d : DataMem}
    (hf : SameOutside st.data.dmem d fun q =>
      ∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat))], (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2)
    {l : Label} {n : Nat} (hz : ((X86.Code.image.find l).map fun p => usizes p.1) = some n) {bs : List UInt8}
    (hn : n < 2 ^ 64) (hb : BytesAt m.dmem (Labels.label l).toBitVec bs) (hl : bs.length = n) :
    BytesAt d (Labels.label l).toBitVec bs := fun j hj => by
  have hI := ADEqT.imgByte_of hz (by omega) (i := j) (by omega)
  have hq : ¬∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat))], (R m).toNat + p.2.1 ≤ ((Labels.label l).toBitVec +
      BitVec.ofNat 64 j).toNat ∧ ((Labels.label l).toBitVec + BitVec.ofNat 64 j).toNat < (R m).toNat + p.2.2 :=
    fun ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      exact hP.imgK _ hI ⟨(Z m, stack + KS + 8), List.mem_cons_self, r_in_Z hpre (by omega) (by omega)⟩
  rw [hf _ hq, img_get hP hB hI (by rw [hb j hj]; rfl)]
  exact hb j hj

/-- **A `Hints::push` call** from a walk's leaf: the hints at 96, the entry the vector at `e`. -/
theorem ph_callS {k ret e : Nat} {env : Env} (hph : STHLv.PH 328) (hpre : Pre m) (hP : PS m)
    {st st1 : MachineState} {hs : List Strm} {es : List V} (hsh : SH m i d0 hs st) (hfit : Fit 1 hs)
    (he1 : 120 ≤ e) (he2 : e + 24 ≤ 3376)
    (hV : VAt d0 st.data.dmem (SP m + BitVec.ofNat 64 e) es)
    (hD : DSep st.data.dmem (SP m + BitVec.ofNat 64 96) (SP m + BitVec.ofNat 64 e) hs)
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
      ∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat))], (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) (hrdi : reg st1.data .rdi = SP m + BitVec.ofNat 64 96)
    {l : Label} {n : Nat} {bs : List UInt8} (hz : ((X86.Code.image.find l).map fun p => usizes p.1) = some n)
    (hbs : BytesAt m.dmem (Labels.label l).toBitVec bs) (hl : bs.length = n) (hn0 : 0 < n) (hn32 : n < 2 ^ 32)
    (hlab : (Labels.label l).toBitVec.toNat < 2 ^ 32)
    (hrsi : reg st1.data .rsi = (Labels.label l).toBitVec) (hrdx : reg st1.data .rdx = BitVec.ofNat 64 n)
    (hrcx : reg st1.data .rcx = SP m + BitVec.ofNat 64 e)
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Push_e369d0fd.sym ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → SH m i d0 (hPush hs bs es) st2 →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) → FKs m st.data.dmem st2.data.dmem →
      (∀ q, (st.data.dmem.get? q).isSome → d0.get? q = none →
        ¬InAny (hBlksOf st.data.dmem (SP m + BitVec.ofNat 64 96) hs) q → ¬InRange base size q →
        st2.data.dmem.get? q = st.data.dmem.get? q ∧ live st2.data.dmem q = live st.data.dmem q) →
      (∀ r ∈ hBlksOf st2.data.dmem (SP m + BitVec.ofNat 64 96) (hPush hs bs es), ∀ j < r.2,
        InAny (blkR st.data.dmem (SP m + BitVec.ofNat 64 e) 16 :: hBlksOf st.data.dmem (SP m + BitVec.ofNat 64 96) hs)
          (r.1 + BitVec.ofNat 64 j) ∨ st.data.dmem.get? (r.1 + BitVec.ofNat 64 j) = none) →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  have hB := hsh.sb
  have hH := hsh.h
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hv : (SP m + BitVec.ofNat 64 96).toNat = (R m).toNat + 112 := by rw [sp_r]; exact r_off hpre (by decide)
  have he : (SP m + BitVec.ofNat 64 e).toNat = (R m).toNat + 16 + e := by
    rw [sp_r, r_off hpre (o := 16 + e) (by omega)]
    omega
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
    fun q h1 h2 => STKAt.mapped_in (NewCall0SKit.z_d0 hpre hB) (r_in_Z hpre h1 h2)
  have hY0 : ∀ q, (∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat))],
      (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2) → (d0.get? q).isSome :=
    fun q ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      exact hfr0 q (by omega_only [h1]) (by omega_only [h2])
  have hlvq : ∀ q, d0.get? q = none → live st1.data.dmem q = live st.data.dmem q := fun q _ => by rw [hlv1]
  have H1 := NewCall0SKit.hat_walk hpre hB hH hf1 (by decide) hlv1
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
  have D1 : DSep st1.data.dmem (SP m + BitVec.ofNat 64 96) (SP m + BitVec.ofNat 64 e) hs :=
    fun x hx hne hc => by
      rw [hbl] at hx
      rw [hc1] at hc
      rw [hp1, hc1]
      exact hD x hx hne hc
  have hi := hB.rng
  have hWd0 := part_ok (NewCall0SKit.z_d0 hpre hB) hpre.kNw (Kept.refl _) (b := MallocKit.W 328 st1.data)
    (n := stack + 328 + 8) (by omega_only [hW1, g0, g2, g3, hK]) (by omega_only [hW1, g0, g2, g3, hK])
  have hnM : Mapped m.dmem (Labels.label l).toBitVec n := hl ▸ Mapped.of_bytesAt hbs
  have hZn := ADEqT.apart_img hz hn0 (by omega_only [hn32]) hP.imgK (r := (Z m, stack + KS + 8))
    List.mem_cons_self hpre.kNw
    (by show 0 < stack + KS + 8; omega_only [hK])
  unfold Apart at hZn
  have hdx : (reg st1.data .rdx).toNat = n := by rw [hrdx, BitVec.toNat_ofNat]; omega_only [hn32]
  have hbs1 := name_walk hpre hP hB hf1 hz (by omega_only [hn32]) hbs hl
  have h8 : 0 < stack + 328 + 8 := Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 8 _)
  have hvM0 : Mapped d0 (SP m + BitVec.ofNat 64 96) 24 :=
    (part_ok (NewCall0SKit.z_d0 hpre hB) hpre.kNw (Kept.refl _) (by rw [hv]; omega_only [g0, g2, g3, hK])
      (by rw [hv]; omega_only [g0, g2, g3, hK])).1
  have heM0 : Mapped d0 (SP m + BitVec.ofNat 64 e) 24 :=
    (part_ok (NewCall0SKit.z_d0 hpre hB) hpre.kNw (Kept.refl _) (by rw [he]; omega_only [g0, g2, g3, hK, he1, he2])
      (by rw [he]; omega_only [g0, g2, g3, hK, he1, he2])).1
  have hnM0 : Mapped d0 (Labels.label l).toBitVec n := hnM.of_kept hB.k0
  have hsep : Sep ((SP m + BitVec.ofNat 64 96, 24) :: (SP m + BitVec.ofNat 64 e, 24) ::
      ((Labels.label l).toBitVec, n) :: blkR st1.data.dmem (SP m + BitVec.ofNat 64 e) 16 ::
      hBlksOf st1.data.dmem (SP m + BitVec.ofNat 64 96) hs ++
      [(MallocKit.W 328 st1.data, stack + 328 + 8), (base, size)]) := by
    refine sep_mk (List.pairwise_cons.mp H1.2.1).2
      (fun _ _ => by unfold Apart; dsimp only; rw [hv, he]; omega_only [he1, he2])
      (fun _ _ => by unfold Apart; dsimp only; rw [hv]; omega_only [hZn, g0, g2, g3, hK])
      (vat_sr (x := (SP m + BitVec.ofNat 64 96, 24)) fun _ h0 => vat_fresh V1 hvM0 (by show 0 < 24; decide) h0).symm
      (fun x hx => (List.pairwise_cons.mp H1.2.1).1 x hx)
      (fun _ _ => by unfold Apart; dsimp only; rw [hv]; omega_only [hW1, g0, g3, hK])
      (fun _ _ => by unfold Apart; dsimp only; rw [hv]; omega_only [kG, g0, g2, g3, hK])
      (fun _ _ => by unfold Apart; dsimp only; rw [he]; omega_only [hZn, g0, g2, g3, hK, he1, he2])
      (vat_sr (x := (SP m + BitVec.ofNat 64 e, 24)) fun _ h0 => vat_fresh V1 heM0 (by show 0 < 24; decide) h0).symm
      (fun x hx _ hne => by
        have fb := H1.2.2 x hx hne
        exact (apart_fresh fb.pos (by decide) fb.nw fb.fresh heM0).symm)
      (fun _ _ => by unfold Apart; dsimp only; rw [he]; omega_only [hW1, g0, g3, hK, he1, he2])
      (fun _ _ => by unfold Apart; dsimp only; rw [he]; omega_only [kG, g0, g2, g3, hK, he1, he2])
      (vat_sr (x := ((Labels.label l).toBitVec, n)) fun _ h0 => vat_fresh V1 hnM0 hn0 h0).symm
      (fun x hx _ hne => by
        have fb := H1.2.2 x hx hne
        exact (apart_fresh fb.pos hn0 fb.nw fb.fresh hnM0).symm)
      (fun _ _ => by unfold Apart; dsimp only; omega_only [hZn, hW1, g0, g2, g3, hK])
      (fun _ hs0 => ADEqT.apart_img hz hn0 (by omega_only [hn32]) hP.imgK (r := (base, size))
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
      exact part_ok hpre.kMap hpre.kNw hkm1 (by rw [he]; omega_only [g0, g2, g3, hK, he1, he2])
        (by rw [he]; omega_only [g0, g2, g3, hK, he1, he2])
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
  have hold : ∀ q, InAny (hBlksOf st1.data.dmem (SP m + BitVec.ofNat 64 96) hs) q → d0.get? q = none :=
    fun q ⟨r, hr, hin⟩ => by
      have hr0 : r.2 ≠ 0 := fun e => by unfold InRange at hin; omega
      exact fresh_at (H1.2.2 r hr hr0).fresh hin
  have holdB : ∀ q, InAny (blkR st1.data.dmem (SP m + BitVec.ofNat 64 e) 16 ::
      hBlksOf st1.data.dmem (SP m + BitVec.ofNat 64 96) hs) q → d0.get? q = none :=
    fun q ⟨r, hr, hin⟩ => by
      rcases List.mem_cons.mp hr with rfl | hr
      · have hr0 : (blkR st1.data.dmem (SP m + BitVec.ofNat 64 e) 16).2 ≠ 0 := fun e => by
          unfold InRange at hin; omega
        have h0 : capAt st1.data.dmem (SP m + BitVec.ofNat 64 e) ≠ 0 := fun h0 =>
          hr0 (by simp only [blkR, blkAt, h0, ↓reduceIte])
        have fb := V1.2.2 h0
        rw [blk_of h0] at hin
        exact fresh_at fb.fresh hin
      · exact hold q ⟨r, hr, hin⟩
  have hvN : NoWrap (SP m + BitVec.ofNat 64 96) 24 := by unfold NoWrap; rw [hv]; omega_only [g0, g6]
  have hWN : NoWrap (MallocKit.W 328 st1.data) (stack + 328) := by
    unfold NoWrap; omega_only [hW1, g0, g3, g6, hK]
  have hbnw := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbnw
  have hsp2' : rspOf st2.data = SP m := by rw [hsp2, hsp1, BitVec.add_assoc]; rfl
  have hB2 : SB m i d0 st2 := by
    refine NewCall0SKit.sb_move hpre hB (hf1.trans hf2) (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_)
      (hdf2.trans hdf1) hsp2' (fun q hq => ?_)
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
        exact fresh_sbO hpre hB fb.pos fb.nw fb.fresh hin o' ho'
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
      by_cases hin : InAny (hBlksOf st1.data.dmem (SP m + BitVec.ofNat 64 96) hs) q
      · rw [hold q hin] at hq; exact absurd hq (by decide)
      · exact hk2 q hin h1
    · rw [hlv2 q (hk01 q hq) fun hin => by rw [hold q hin] at hq; exact absurd hq (by decide), hlv1]
  have hZd : ∀ q, InRange (Z m) (stack + KS + 8) q → (d0.get? q).isSome := fun q hq =>
    STKAt.mapped_in (NewCall0SKit.z_d0 hpre hB) hq
  have hblkR : blkR st1.data.dmem (SP m + BitVec.ofNat 64 e) 16 = blkR st.data.dmem (SP m + BitVec.ofNat 64 e) 16 := by
    unfold blkR blkAt
    rw [hp1, hc1]
  refine cont st2 hpc2 ⟨hB2, hat_push2 holdB hk01 hH2 hS2 hb2⟩ hcs (fun o' h16 h3 hh => ?_)
    (fun q hq hq0 hnin hnb => ?_) (fun r hr j hj => ?_)
  rotate_left
  · have hq1 : (st1.data.dmem.get? q).isSome := hk1 q hq
    have hfq : st1.data.dmem.get? q = st.data.dmem.get? q := hf1 q fun ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      have := hfr0 q (by omega_only [h1]) (by omega_only [h2])
      rw [hq0] at this
      exact absurd this (by decide)
    have hnin1 : ¬InAny (hBlksOf st1.data.dmem (SP m + BitVec.ofNat 64 96) hs) q := by rw [hbl]; exact hnin
    refine ⟨(hf2 q fun h => ?_).trans hfq, (hlv2 q hq1 hnin1).trans (by rw [hlv1])⟩
    rcases h with h | h | h | h | h
    · rw [inRange_iff hvN, hv] at h
      have := hfr0 q (by omega_only [h]) (by omega_only [h])
      rw [hq0] at this
      exact absurd this (by decide)
    · exact hnin1 h
    · exact hnb h
    · rw [inRange_iff hWN, hW1] at h
      have := hZd q (by rw [inRange_iff g4]; omega_only [h, g0, g2, g3, hK])
      rw [hq0] at this
      exact absurd this (by decide)
    · rw [h] at hq1
      exact absurd hq1 (by decide)
  · rcases hpv2 r hr j hj with h | h
    · rw [hblkR, hbl] at h
      exact .inl h
    · refine .inr ?_
      rcases h0 : st.data.dmem.get? (r.1 + BitVec.ofNat 64 j) with _ | x
      · rfl
      · have := hk1 _ (by rw [h0]; rfl)
        rw [h] at this
        exact absurd this (by decide)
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

end

end X86.Pilot.NewCall0SKit8
