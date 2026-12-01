module

public import X86.Pilot.NewCall0XKit10
public import X86.Pilot.WotsMessageDigest

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's `message_digest` calls

`md_call`: from a walk (writing the frame away from `XB`'s words and the hints' header, the message's length at the
stack argument) to a call of `message_digest(out, pp, layer, e, randomizer, message)`, the output in the frame, the
public parameter and the randomizer the tuple's: back at the return with `XB`, the hints, the callee-saved registers,
the frame outside the output kept, and the output's 16 bytes `thD` of the hash input.
-/

namespace X86.Pilot.NewCall0XKit14

open X86 X86.Sym X86.Model X86.Model.Keccak X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XKit10
  X86.Pilot.HasherModel
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)

@[expose] public section

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **A `message_digest` call** from a walk's leaf: the output at frame `oo`, the randomizer at tuple offset `ord`, `n`
bytes of message at `ms`. -/
theorem md_call {k ret : Nat} {env : Env}
    (hmd : Spec (Labels.label X86.Code.F.Wots_message_digest_73f34978.sym) WotsMessageDigest.Pre WotsMessageDigest.Post)
    (hpre : Pre m) (hx : PX m) (h0 : NewCall0XComp.M0 m i d0) {st st1 : MachineState} (hB : XB m i d0 st)
    {hs : List Strm}
    (hH : HAt d0 st.data.dmem (SP m + BitVec.ofNat 64 176) hs) {lim : List (Nat × Nat × Nat)}
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
      ∃ p ∈ lim, (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2)
    (hl : xbLim lim = true) (hh : hdLim lim = true) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hdf1 : st1.data.df = st.data.df) (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8)
    {oo ord n : Nat} {ms : BitVec 64} (hoo : 200 ≤ oo) (hoo' : oo + 32 ≤ 832 ∨ (1168 ≤ oo ∧ oo + 32 ≤ 3336))
    (hord : ord + 16 < 2468)
    (hrdi : reg st1.data .rdi = SP m + BitVec.ofNat 64 oo) (hrsi : reg st1.data .rsi = xT m i + BitVec.ofNat 64 16)
    (hr8 : reg st1.data .r8 = xT m i + BitVec.ofNat 64 ord) (hr9 : reg st1.data .r9 = ms)
    (hml : word st1.data.dmem (R m + BitVec.ofNat 64 16) = BitVec.ofNat 64 n) (hn : n < 3376)
    (hmM : Mapped st1.data.dmem ms n) (hmN : ms.toNat + n < 2 ^ 64)
    (hmF : (R m).toNat + 24 ≤ ms.toNat ∨ ms.toNat + n + 1320 ≤ (R m).toNat)
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Wots_message_digest_73f34978.sym ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → XB m i d0 st2 →
      HAt d0 st2.data.dmem (SP m + BitVec.ofNat 64 176) hs →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      (∀ o, 16 ≤ o → o < 3392 → (o < 16 + oo ∨ 32 + oo ≤ o) →
        st2.data.dmem.get? (R m + BitVec.ofNat 64 o) = st1.data.dmem.get? (R m + BitVec.ofNat 64 o)) →
      word128 st2.data.dmem (SP m + BitVec.ofNat 64 oo) =
        thD (ppB m.dmem (xT m i) ++ WotsMessageDigest.addrMsg (WotsMessageDigest.layerHi (reg st1.data .rdx))
          (reg st1.data .rcx) ++ bytesOf st1.data.dmem ms n ++ bytesOf m.dmem (xT m i + BitVec.ofNat 64 ord) 16) →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hso : ∀ o, o + 16 < 3392 → (SP m + BitVec.ofNat 64 o).toNat = (R m).toNat + (16 + o) :=
    fun o ho => by rw [sp_r]; exact r_off hpre (by omega)
  have hl' : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 3392 ∧ ∀ o ∈ xbO, q.2.2 ≤ o ∨ o + 8 ≤ q.2.1 :=
      fun q hq => by
    have := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hF : inF lim = true := List.all_eq_true.mpr fun q hq => by
    have := hl' q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨this.1, this.2.1⟩
  have hF1 : (WotsMessageDigest.F st1.data).toNat = (R m).toNat + 8 - 1328 := by
    unfold WotsMessageDigest.F
    rw [hsp1, toNat_below (by rw [hR8]; omega_only [g0, g3, hK]), hR8]
  have kG := hpre.kG
  unfold Apart at kG
  have hk01 : Kept d0 st1.data.dmem := hB.kp.trans hk1
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans hk01
  have hlv1 : live st1.data.dmem = live st.data.dmem := live_walk hpre hf1 hF
  have H1 := hat_walk hpre hB hH hf1 hh hlv1
  have hi := hB.rng
  obtain ⟨tM, tN, tZ, -, -⟩ := hx.tM i hi.1 hi.2
  have tN' := tN
  unfold NoWrap at tN'
  unfold Apart at tZ
  have hxo : (xT m i + BitVec.ofNat 64 16).toNat = (xT m i).toNat + 16 := toNat_add_ofNat _ _ (by omega_only [tN'])
  have hfr1 : Fr m d0 st1.data.dmem := (hB.fr.trans hf1).mono fun q hq => by
    rcases hq with hq | ⟨p, hp, h1, h2⟩
    · exact hq
    · exact .inl (r_in_Z hpre (by omega_only [h1]) (by have := (hl' p hp).2.1; omega_only [h2, this]))
  have hrcZ : Apart (tbl rcL) 192 (Z m) (stack + KS + 8) :=
    ADEqT.apart_img rcImg (by decide) (by decide) hx.imgA (r := (Z m, stack + KS + 8))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hpre.kNw
      (by show 0 < stack + KS + 8; omega_only [hK])
  unfold Apart at hrcZ
  have hout : WotsMessageDigest.outOf st1.data = SP m + BitVec.ofNat 64 oo := hrdi
  have hpp : HashHasher.ppOf st1.data = xT m i + BitVec.ofNat 64 16 := hrsi
  have hrd : WotsMessageDigest.rdOf st1.data = xT m i + BitVec.ofNat 64 ord := hr8
  have hms : WotsMessageDigest.msOf st1.data = ms := hr9
  have hn64 : n < 2 ^ 64 := by omega_only [hn]
  have hR16 : (R m + BitVec.ofNat 64 16).toNat = (R m).toNat + 16 := r_off hpre (by decide)
  have hmln : WotsMessageDigest.mlOf st1.data = n := by
    unfold WotsMessageDigest.mlOf
    rw [hsp1, BitVec.add_assoc, show BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = BitVec.ofNat 64 16 from rfl, hml,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hxr : (xT m i + BitVec.ofNat 64 ord).toNat = (xT m i).toNat + ord :=
    toNat_add_ofNat _ _ (by omega_only [tN', hord])
  have hoN := hso oo (by omega_only [hoo'])
  have hfr : ∀ {b : BitVec 64} {o : Nat}, b.toNat = (R m).toNat + o → o ≤ 3392 →
      Mapped st1.data.dmem b (3392 - o) ∧ NoWrap b (3392 - o) := fun hb ho =>
    part_ok hpre.kMap hpre.kNw hkm1 (by rw [hb]; omega_only [g0, g2, g3, hK])
      (by rw [hb]; omega_only [g0, g2, g3, hK, ho])
  have hsub : ∀ {b : BitVec 64} {N n' : Nat}, Mapped st1.data.dmem b N ∧ NoWrap b N → n' ≤ N →
      Mapped st1.data.dmem b n' ∧ NoWrap b n' := fun h hn =>
    ⟨fun j hj => h.1 j (by omega), by have := h.2; unfold NoWrap at this ⊢; omega⟩
  have hpre1 : WotsMessageDigest.Pre st1.data := by
    refine ⟨by rw [hsp1, hR8]; omega_only [g0, g3, hK], ?_, ?_, by rw [hsp1, hR8]; omega_only [g5],
      hdf1.trans (hB.cf.df.trans hpre.df), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      name_st hx hfr1 h0 rcImg (by decide) (ImageFacts.keccakF_tables hx.img).1 rcBytes_length, hx.rcN, ?_⟩
    · exact (part_ok hpre.kMap hpre.kNw hkm1 (by rw [hF1]; omega_only [g0, g2, g3, hK])
        (by rw [hF1]; omega_only [g0, g2, g3, hK])).1
    · exact (part_ok hpre.kMap hpre.kNw hkm1 (by rw [hF1]; omega_only [g0, g2, g3, hK])
        (by rw [hF1]; omega_only [g0, g2, g3, hK])).2
    · rw [hout]; exact (hsub (hfr hoN (by omega_only [hoo'])) (by omega_only [hoo'])).1
    · rw [hout]; exact (hsub (hfr hoN (by omega_only [hoo'])) (by omega_only [hoo'])).2
    · rw [hout]; unfold Apart; rw [hoN, hF1]; omega_only [g0, g3, hK, hoo]
    · rw [hpp]; exact (part_ok tM tN hkm1 (by rw [hxo]; omega_only []) (by rw [hxo]; omega_only [])).1
    · rw [hpp, hxo]; omega_only [tN']
    · rw [hpp]; unfold Apart; rw [hxo, hF1]; omega_only [tZ, g0, g2, g3, hK]
    · rw [hrd]; exact (part_ok tM tN hkm1 (by rw [hxr]; omega_only []) (by rw [hxr]; omega_only [hord])).1
    · rw [hrd, hxr]; omega_only [tN', hord]
    · rw [hrd]; unfold Apart; rw [hxr, hF1]; omega_only [tZ, g0, g2, g3, hK, hord]
    · rw [hms, hmln]; exact hmM
    · rw [hms, hmln]; exact hmN
    · rw [hms, hmln]; unfold Apart; rw [hF1]; omega_only [hmF, g0, g3, hK]
    · unfold Apart; rw [hF1]; omega_only [hrcZ, g0, g2, g3, hK]
  refine call_leaf hpc hmd hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hw0, hw8, hf2, hcs, hk2, hdf2⟩ := hQ
  rw [hout] at hw0 hw8 hf2
  have hoNW : NoWrap (SP m + BitVec.ofNat 64 oo) 16 := by unfold NoWrap; rw [hoN]; omega_only [g0, g6, hoo']
  have hFNW : NoWrap (WotsMessageDigest.F st1.data) 1328 := by unfold NoWrap; rw [hF1]; omega_only [g0, g3, g6, hK]
  have hbnw := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbnw
  -- The changes: the walk's (frame), the output (frame), the callee's stack (the window below the frame).
  have hfm : ∀ q, (R m).toNat ≤ q.toNat → q.toNat < (R m).toNat + 3392 → (d0.get? q).isSome :=
    fun q h1 h2 => STKAt.mapped_in (z_d0 hpre hB) (r_in_Z hpre h1 h2)
  have hY2 : ∀ q, (InRange (SP m + BitVec.ofNat 64 oo) 16 q ∨ InRange (WotsMessageDigest.F st1.data) 1328 q) →
      InRange (Z m) (stack + KS + 8) q ∧
        (q.toNat < (R m).toNat + 832 ∨ ((R m).toNat + 1184 ≤ q.toNat ∧ q.toNat < (R m).toNat + 3336)) ∧
        (q.toNat < (R m).toNat + 192 ∨ (R m).toNat + 216 ≤ q.toNat) := fun q hq => by
    rcases hq with hq | hq
    · rw [inRange_iff hoNW, hoN] at hq
      exact ⟨r_in_Z hpre (by omega_only [hq]) (by omega_only [hq, hoo']), by omega_only [hq, hoo'],
        .inr (by omega_only [hq, hoo])⟩
    · rw [inRange_iff hFNW, hF1] at hq
      exact ⟨by rw [inRange_iff g4]; omega_only [hq, g0, g2, g3, hK], .inl (by omega_only [hq, g0, g3, hK]),
        .inl (by omega_only [hq, g0, g3, hK])⟩
  have hlv2 : live st2.data.dmem = live st1.data.dmem := live_congr fun j hj => hf2 _ fun hq => by
    obtain ⟨hz, -, -⟩ := hY2 _ hq
    rw [inRange_iff g4, toNat_add_ofNat _ _ (by omega_only [hbnw, hj])] at hz
    omega_only [hz, kG, hj]
  have hB2 : XB m i d0 st2 := by
    refine xb_move hpre hB (hf1.trans hf2) (fun q hq => ?_) (fun q hq => ?_) (hk01.trans hk2)
      (hdf2.trans hdf1) (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl) (fun q _ => by rw [hlv2, hlv1])
    · rcases hq with ⟨p, hp, h1, h2⟩ | hq
      · exact .inl (r_in_Z hpre (by omega_only [h1]) (by have := (hl' p hp).2.1; omega_only [h2, this]))
      · exact .inl (hY2 q hq).1
    · intro o' ho'
      have h832 : o' = 832 ∨ (1072 ≤ o' ∧ o' + 8 ≤ 1184) ∨ 3336 ≤ o' := by
        simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho'; omega
      rcases hq with ⟨p, hp, h1, h2⟩ | hq
      · rcases (hl' p hp).2.2 o' ho' with h | h
        · exact .inl (by omega_only [h2, h])
        · exact .inr (by omega_only [h1, h])
      · have := (hY2 q hq).2.1
        omega_only [this, h832]
  have H2 : HAt d0 st2.data.dmem (SP m + BitVec.ofNat 64 176) hs := by
    refine hat_move H1 hf2 (fun k hk hq => ?_) (fun q hq => ?_) fun q _ => by rw [hlv2]
    · have := (hY2 _ hq).2.2
      rw [sp_add, r_off hpre (by omega_only [hk])] at this
      omega_only [this, hk]
    · exact STKAt.mapped_in (z_d0 hpre hB) (hY2 q hq).1
  have hkf : ∀ o, 16 ≤ o → o < 3392 → (o < 16 + oo ∨ 32 + oo ≤ o) →
      st2.data.dmem.get? (R m + BitVec.ofNat 64 o) = st1.data.dmem.get? (R m + BitVec.ofNat 64 o) :=
    fun o h16 h3 hh' => hf2 _ fun hq => by
      have hq' : (R m + BitVec.ofNat 64 o).toNat = (R m).toNat + o := r_off hpre h3
      rcases hq with hq | hq
      · rw [inRange_iff hoNW, hoN, hq'] at hq
        omega_only [hq, hh']
      · rw [inRange_iff hFNW, hF1, hq'] at hq
        omega_only [hq, h16, g0, g3, hK]
  have hppB : HashHasher.ppB st1.data = ppB m.dmem (xT m i) := by
    unfold HashHasher.ppB ppB bytesOf
    rw [hpp]
    refine List.map_congr_left fun j hj => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      tup_st hpre hx hi hfr1 h0 (by have := List.mem_range.mp hj; omega_only [this])]
  have hrdB : bytesOf st1.data.dmem (xT m i + BitVec.ofNat 64 ord) 16 =
      bytesOf m.dmem (xT m i + BitVec.ofNat 64 ord) 16 := by
    unfold bytesOf
    refine List.map_congr_left fun j hj => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      tup_st hpre hx hi hfr1 h0 (by have := List.mem_range.mp hj; omega_only [this, hord])]
  have hthb : word128 st2.data.dmem (SP m + BitVec.ofNat 64 oo) = thD (WotsMessageDigest.inp st1.data) := by
    unfold word128 thD
    rw [hw0, hw8]
  unfold WotsMessageDigest.inp at hthb
  rw [hppB, hms, hmln, hrd, hrdB] at hthb
  exact cont st2 hpc2 hB2 H2 hcs hkf hthb


end

end X86.Pilot.NewCall0XKit14
