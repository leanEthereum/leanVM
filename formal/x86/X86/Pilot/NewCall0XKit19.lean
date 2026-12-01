module

public import X86.Pilot.NewCall0XKit10
public import X86.Pilot.Memcpy

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's tuple bytes copied into the frame

`tmc_call`: from a walk (writing the frame away from `XB`'s words and the hints' header) to `memcpy(SP + od, T + os,
n)`, the destination in the frame above the index, the source in the tuple: back at the return with `XB`, the hints,
the callee-saved registers, the frame outside the destination kept, and the destination the tuple's bytes at the entry.
-/

namespace X86.Pilot.NewCall0XKit19

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XKit10

@[expose] public section

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **A `memcpy` from the tuple into the frame** from a walk's leaf. -/
theorem tmc_call {k ret : Nat} {env : Env} (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hpre : Pre m) (hx : PX m) (h0 : NewCall0XComp.M0 m i d0) {st st1 : MachineState} (hB : XB m i d0 st)
    {hs : List Strm} (hH : HAt d0 st.data.dmem (SP m + BitVec.ofNat 64 176) hs) {lim : List (Nat × Nat × Nat)}
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
      ∃ p ∈ lim, (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2)
    (hl : xbLim lim = true) (hh : hdLim lim = true) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hdf1 : st1.data.df = st.data.df) (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8)
    {od os n : Nat} (hod : 1168 ≤ od) (hod' : od + n ≤ 3320) (hos : os + n < 2468)
    (hrdi : reg st1.data .rdi = SP m + BitVec.ofNat 64 od) (hrsi : reg st1.data .rsi = xT m i + BitVec.ofNat 64 os)
    (hrdx : (reg st1.data .rdx).toNat = n)
    (hpc : Stop.Ok env k st1 (.call "memcpy" ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → XB m i d0 st2 →
      HAt d0 st2.data.dmem (SP m + BitVec.ofNat 64 176) hs →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      (∀ o, 16 ≤ o → o < 3392 → (o < 16 + od ∨ 16 + od + n ≤ o) →
        st2.data.dmem.get? (R m + BitVec.ofNat 64 o) = st1.data.dmem.get? (R m + BitVec.ofNat 64 o)) →
      bytesOf st2.data.dmem (SP m + BitVec.ofNat 64 od) n = bytesOf m.dmem (xT m i + BitVec.ofNat 64 os) n →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hl' : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 3392 ∧ ∀ o ∈ xbO, q.2.2 ≤ o ∨ o + 8 ≤ q.2.1 :=
      fun q hq => by
    have := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hF : inF lim = true := List.all_eq_true.mpr fun q hq => by
    have := hl' q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨this.1, this.2.1⟩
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
  have hfr1 : Fr m d0 st1.data.dmem := (hB.fr.trans hf1).mono fun q hq => by
    rcases hq with hq | ⟨p, hp, h1, h2⟩
    · exact hq
    · exact .inl (r_in_Z hpre (by omega_only [h1]) (by have := (hl' p hp).2.1; omega_only [h2, this]))
  have hD : (SP m + BitVec.ofNat 64 od).toNat = (R m).toNat + 16 + od := by
    rw [sp_r, r_off hpre (by omega)]
    omega
  have hS : (xT m i + BitVec.ofNat 64 os).toNat = (xT m i).toNat + os := toNat_add_ofNat _ _ (by omega_only [tN', hos])
  have hzone : (Memcpy.zone st1.data).toNat = (R m).toNat - 32 := by
    unfold Memcpy.zone
    rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat]
    omega_only [g0, g3, hK]
  have hdst : Memcpy.dst st1.data = SP m + BitVec.ofNat 64 od := hrdi
  have hsrc : Memcpy.src st1.data = xT m i + BitVec.ofNat 64 os := hrsi
  have hlen : Memcpy.len st1.data = n := hrdx
  have hpre1 : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdf1.trans (hB.cf.df.trans hpre.df)⟩
    · rw [hdst, hlen]
      exact (part_ok hpre.kMap hpre.kNw hkm1 (by rw [hD]; omega_only [g0, g2, g3, hK])
        (by rw [hD]; omega_only [g0, g2, g3, hK, hod'])).1
    · rw [hdst, hlen]
      unfold NoWrap
      rw [hD]
      omega_only [g0, g6, hod']
    · rw [hsrc, hlen]
      exact (part_ok tM tN hkm1 (by rw [hS]; omega_only []) (by rw [hS]; omega_only [hos])).1
    · rw [hsrc, hlen]
      unfold NoWrap
      rw [hS]
      omega_only [tN', hos]
    · rw [hdst, hsrc, hlen]
      unfold Apart
      rw [hD, hS]
      omega_only [tZ, g0, g2, g3, hK, hod', hos]
    · exact (part_ok hpre.kMap hpre.kNw hkm1 (by rw [hzone]; omega_only [g0, g2, g3, hK])
        (by rw [hzone]; omega_only [g0, g2, g3, hK])).1
    · unfold NoWrap
      rw [hzone]
      omega_only [g0, g6]
    · rw [hdst, hlen]
      unfold Apart
      rw [hD, hzone]
      omega_only [g0, g3, hK]
    · rw [hsrc, hlen]
      unfold Apart
      rw [hS, hzone]
      omega_only [tZ, g0, g2, g3, hK, hos]
    · rw [hsp1, hR8]
      omega_only [g5]
  refine call_leaf hpc hmc hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hb, -, hf2, hcs, hk2, hdf2⟩ := hQ
  rw [hdst, hsrc, hlen] at hb
  rw [hdst, hlen] at hf2
  have hDNW : NoWrap (SP m + BitVec.ofNat 64 od) n := by unfold NoWrap; rw [hD]; omega_only [g0, g6, hod']
  have hZNW : NoWrap (Memcpy.zone st1.data) 40 := by unfold NoWrap; rw [hzone]; omega_only [g0, g6]
  have hbnw := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbnw
  have hY2 : ∀ q, (InRange (SP m + BitVec.ofNat 64 od) n q ∨ InRange (Memcpy.zone st1.data) 40 q) →
      InRange (Z m) (stack + KS + 8) q ∧
        (q.toNat < (R m).toNat + 832 ∨ ((R m).toNat + 1184 ≤ q.toNat ∧ q.toNat < (R m).toNat + 3336)) ∧
        (q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 216 ≤ q.toNat) := fun q hq => by
    rcases hq with hq | hq
    · rw [inRange_iff hDNW, hD] at hq
      exact ⟨r_in_Z hpre (by omega_only [hq]) (by omega_only [hq, hod']), .inr (by omega_only [hq, hod, hod']),
        .inr (by omega_only [hq, hod])⟩
    · rw [inRange_iff hZNW, hzone] at hq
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
  have hkf : ∀ o, 16 ≤ o → o < 3392 → (o < 16 + od ∨ 16 + od + n ≤ o) →
      st2.data.dmem.get? (R m + BitVec.ofNat 64 o) = st1.data.dmem.get? (R m + BitVec.ofNat 64 o) :=
    fun o h16 h3 hh' => hf2 _ fun hq => by
      have hq' : (R m + BitVec.ofNat 64 o).toNat = (R m).toNat + o := r_off hpre h3
      rcases hq with hq | hq
      · rw [inRange_iff hDNW, hD, hq'] at hq
        omega_only [hq, hh']
      · rw [inRange_iff hZNW, hzone, hq'] at hq
        omega_only [hq, h16, g0, g3, hK]
  have hsb : bytesOf st1.data.dmem (xT m i + BitVec.ofNat 64 os) n =
      bytesOf m.dmem (xT m i + BitVec.ofNat 64 os) n := by
    unfold bytesOf
    refine List.map_congr_left fun j hj => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      tup_st hpre hx hi hfr1 h0 (by have := List.mem_range.mp hj; omega_only [this, hos])]
  exact cont st2 hpc2 hB2 H2 hcs hkf (hb.trans hsb)

end

end X86.Pilot.NewCall0XKit19
