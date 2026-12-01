module

public import X86.Pilot.NewCall0XKit10
public import X86.Pilot.WotsCodeword

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's `codeword` calls

`cw_call`: from a walk writing only the return address to a call of `codeword(out, digest)`, the output (59 bytes) in
the frame: back at the return with `XB`, the hints, the callee-saved registers, the frame outside the output kept, the
tag at the output and, for a codeword, its digits after it (`CwAt`).
-/

namespace X86.Pilot.NewCall0XKit12

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4

@[expose] public section

theorem wordN1_eq {d : DataMem} {a : BitVec 64} (hm : Mapped d a 1) :
    ∃ y : UInt8, d.get? (a + BitVec.ofNat 64 0) = some y ∧ wordN d a 1 = BitVec.ofNat 64 y.toNat := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm 0 (by decide))
  have hl := loadInt_of_get? d a 1 (fun _ => y) (fun i hi => by (obtain rfl : i = 0 := by omega); exact hy)
  refine ⟨y, hy, ?_⟩
  unfold wordN
  rw [hl, Option.getD_some, ofBytes_natCast, BitVec.ofInt_natCast]
  simp [Nat.ofBytes]

/-- A byte from a one-byte word below 256. -/
theorem get_of_wordN1 {d : DataMem} {a : BitVec 64} (hm : Mapped d a 1) {v : Nat} (hv : v < 256)
    (h : wordN d a 1 = BitVec.ofNat 64 v) : d.get? a = some (UInt8.ofNat v) := by
  obtain ⟨y, hy, he⟩ := wordN1_eq hm
  rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at hy
  rw [h] at he
  have := congrArg BitVec.toNat he
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le y.toNat_lt (by decide))] at this
  rw [hy, this, UInt8.ofNat_toNat]

theorem digit_lt4 (x : BitVec 128) (j : Nat) : WotsCodeword.digit x j < 4 := by
  unfold WotsCodeword.digit
  rw [BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **A `codeword` call** from a walk's leaf: the output at frame `oo`, the digest `x`. -/
theorem cw_call {k ret : Nat} {env : Env}
    (hcw : Spec (Labels.label X86.Code.F.Wots_codeword_4f51722f.sym) WotsCodeword.Pre WotsCodeword.Post) (hpre : Pre m)
    {st st1 : MachineState} (hB : XB m i d0 st) {hs : List Strm}
    (hH : HAt d0 st.data.dmem (SP m + BitVec.ofNat 64 176) hs)
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
      ∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat))], (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) {oo : Nat} (hoo : 1168 ≤ oo) (hoo' : oo + 75 ≤ 3336)
    (hrdi : reg st1.data .rdi = SP m + BitVec.ofNat 64 oo) {x : BitVec 128} (hx : WotsCodeword.dOf st1.data = x)
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Wots_codeword_4f51722f.sym ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → XB m i d0 st2 →
      HAt d0 st2.data.dmem (SP m + BitVec.ofNat 64 176) hs →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      (∀ o, 16 ≤ o → o < 3392 → (o < 16 + oo ∨ 75 + oo ≤ o) →
        st2.data.dmem.get? (R m + BitVec.ofNat 64 o) = st1.data.dmem.get? (R m + BitVec.ofNat 64 o)) →
      st2.data.dmem.get? (SP m + BitVec.ofNat 64 oo) = some (if WotsCodeword.isCodeword x then 1 else 0) →
      (WotsCodeword.isCodeword x = true → CwAt st2.data.dmem (SP m + BitVec.ofNat 64 (oo + 1)) x) →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  obtain ⟨g0, -, g2, g3, g4, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hZ1 : (WotsCodeword.zOf st1.data).toNat = (R m).toNat + 8 - 58 := by
    unfold WotsCodeword.zOf
    rw [hsp1, toNat_below (by rw [hR8]; omega_only [g0, g3, hK]), hR8]
  have kG := hpre.kG
  unfold Apart at kG
  have hk01 : Kept d0 st1.data.dmem := hB.kp.trans hk1
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans hk01
  have hlv1 : live st1.data.dmem = live st.data.dmem := live_walk hpre hf1 (by decide)
  have H1 := hat_walk hpre hB hH hf1 (by decide) hlv1
  have hout : WotsCodeword.outOf st1.data = SP m + BitVec.ofNat 64 oo := hrdi
  have hoN : (SP m + BitVec.ofNat 64 oo).toNat = (R m).toNat + (16 + oo) := by
    rw [sp_r]; exact r_off hpre (by omega_only [hoo'])
  have hpre1 : WotsCodeword.Pre st1.data := by
    refine ⟨?_, ?_, by rw [hsp1, hR8]; omega_only [g0, g3, hK], ?_, ?_, ?_⟩
    · rw [hout]
      exact (part_ok hpre.kMap hpre.kNw hkm1 (by rw [hoN]; omega_only [g0, g2, g3, hK])
        (by rw [hoN]; omega_only [g0, g2, g3, hK, hoo'])).1
    · rw [hout]
      exact (part_ok hpre.kMap hpre.kNw hkm1 (by rw [hoN]; omega_only [g0, g2, g3, hK])
        (by rw [hoN]; omega_only [g0, g2, g3, hK, hoo'])).2
    · exact (part_ok hpre.kMap hpre.kNw hkm1 (by rw [hZ1]; omega_only [g0, g2, g3, hK])
        (by rw [hZ1]; omega_only [g0, g2, g3, hK])).1
    · exact (part_ok hpre.kMap hpre.kNw hkm1 (by rw [hZ1]; omega_only [g0, g2, g3, hK])
        (by rw [hZ1]; omega_only [g0, g2, g3, hK])).2
    · rw [hout]; unfold Apart; rw [hoN, hZ1]; omega_only [g0, g3, hK, hoo]
  refine call_leaf hpc hcw hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨htag, hdig, hf2, hcs, hk2, hdf2⟩ := hQ
  rw [hout] at htag hdig hf2
  rw [hx] at htag hdig
  have hoNW : NoWrap (SP m + BitVec.ofNat 64 oo) 59 := by unfold NoWrap; rw [hoN]; omega_only [g0, g6, hoo']
  have hZNW : NoWrap (WotsCodeword.zOf st1.data) 58 := by unfold NoWrap; rw [hZ1]; omega_only [g0, g3, g6, hK]
  have hbnw := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbnw
  have hY2 : ∀ q, (InRange (SP m + BitVec.ofNat 64 oo) 59 q ∨ InRange (WotsCodeword.zOf st1.data) 58 q) →
      InRange (Z m) (stack + KS + 8) q ∧
        (q.toNat < (R m).toNat + 832 ∨ ((R m).toNat + 1184 ≤ q.toNat ∧ q.toNat < (R m).toNat + 3336)) ∧
        (q.toNat < (R m).toNat + 192 ∨ (R m).toNat + 216 ≤ q.toNat) := fun q hq => by
    rcases hq with hq | hq
    · rw [inRange_iff hoNW, hoN] at hq
      exact ⟨r_in_Z hpre (by omega_only [hq]) (by omega_only [hq, hoo']), .inr ⟨by omega_only [hq, hoo],
        by omega_only [hq, hoo']⟩, .inr (by omega_only [hq, hoo])⟩
    · rw [inRange_iff hZNW, hZ1] at hq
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
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        exact .inl (r_in_Z hpre (by omega_only [h1]) (by omega_only [h2]))
      · exact .inl (hY2 q hq).1
    · intro o' ho'
      have h832 : o' = 832 ∨ (1072 ≤ o' ∧ o' + 8 ≤ 1184) ∨ 3336 ≤ o' := by
        simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho'; omega
      rcases hq with ⟨p, hp, h1, h2⟩ | hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        exact .inl (by dsimp only at h2; omega_only [h2, h832])
      · have := (hY2 q hq).2.1
        omega_only [this, h832]
  have H2 : HAt d0 st2.data.dmem (SP m + BitVec.ofNat 64 176) hs := by
    refine hat_move H1 hf2 (fun k hk hq => ?_) (fun q hq => ?_) fun q _ => by rw [hlv2]
    · have := (hY2 _ hq).2.2
      rw [sp_add, r_off hpre (by omega_only [hk])] at this
      omega_only [this, hk]
    · exact STKAt.mapped_in (z_d0 hpre hB) (hY2 q hq).1
  have hkf : ∀ o, 16 ≤ o → o < 3392 → (o < 16 + oo ∨ 75 + oo ≤ o) →
      st2.data.dmem.get? (R m + BitVec.ofNat 64 o) = st1.data.dmem.get? (R m + BitVec.ofNat 64 o) :=
    fun o h16 h3 hh' => hf2 _ fun hq => by
      have hq' : (R m + BitVec.ofNat 64 o).toNat = (R m).toNat + o := r_off hpre h3
      rcases hq with hq | hq
      · rw [inRange_iff hoNW, hoN, hq'] at hq
        omega_only [hq, hh']
      · rw [inRange_iff hZNW, hZ1, hq'] at hq
        omega_only [hq, h16, g0, g3, hK]
  have hm2 : Mapped st2.data.dmem (SP m + BitVec.ofNat 64 oo) 59 := fun j hj =>
    hk2 _ ((part_ok hpre.kMap hpre.kNw hkm1 (b := SP m + BitVec.ofNat 64 oo) (n := 59)
      (by rw [hoN]; omega_only [g0, g2, g3, hK]) (by rw [hoN]; omega_only [g0, g2, g3, hK, hoo'])).1 j hj)
  have hm1' : ∀ j < 59, Mapped st2.data.dmem (SP m + BitVec.ofNat 64 oo + BitVec.ofNat 64 j) 1 :=
    fun j hj t ht => by
      obtain rfl : t = 0 := by omega
      rw [show SP m + BitVec.ofNat 64 oo + BitVec.ofNat 64 j + BitVec.ofNat 64 0 =
        SP m + BitVec.ofNat 64 oo + BitVec.ofNat 64 j from BitVec.add_zero _]
      exact hm2 j hj
  refine cont st2 hpc2 hB2 H2 hcs hkf ?_ fun hc j hj => ?_
  · have := get_of_wordN1 (by
        have := hm1' 0 (by decide)
        rwa [show SP m + BitVec.ofNat 64 oo + BitVec.ofNat 64 0 = SP m + BitVec.ofNat 64 oo from
          BitVec.add_zero _] at this)
      (v := if WotsCodeword.isCodeword x then 1 else 0) (by split <;> decide) (by rw [htag])
    rw [this]
    split <;> rfl
  · have h := hdig hc j hj
    have hl := digit_lt4 x j
    rw [Nat.zero_add, show SP m + BitVec.ofNat 64 (oo + 1) + BitVec.ofNat 64 j =
        SP m + BitVec.ofNat 64 oo + BitVec.ofNat 64 (j + 1)
      by rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 2; omega]
    exact get_of_wordN1 (hm1' (j + 1) (by omega)) (by omega) h

end

end X86.Pilot.NewCall0XKit12
