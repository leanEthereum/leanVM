module

public import X86.Pilot.ReplayScThrough

/-!
# `transcript::replay_sumcheck`: `skip_scalars` and `Sponge::sample`

At a call from the frame's base (RSP `B m`): the callee's precondition from the replay's memory (`skipPre`,
`samplePre`), and the memory it returns (`skipStep`, `sampleStep`): `skip_scalars` reads `count - 1` scalars from the
offset, or what is left with its error; `sample` takes the model's step (`SpongeModel.sample_spec`). Every callee
writes only in `XC`: the transcript and the stack below the frame.
-/

namespace X86.Pilot.ReplaySc

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf len_pending)
open X86.Pilot.SkipScalars (absN elemAt)
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes tbl)

@[expose] public section

/-- The stream scalars read through equal words. -/
theorem absN_congr {d d' : DataMem} {b : BitVec 64} {s : Sponge} {i : Nat} : ∀ t,
    (∀ j < t, word d' (elemAt b (i + j)) = word d (elemAt b (i + j)) ∧
      word d' (elemAt b (i + j) + BitVec.ofNat 64 8) = word d (elemAt b (i + j) + BitVec.ofNat 64 8)) →
    absN d' b s i t = absN d b s i t
  | 0, _ => rfl
  | t + 1, h => by
    show absorb _ _ _ _ = absorb _ _ _ _
    rw [absN_congr t fun j hj => h j (by omega), (h t (by omega)).1, (h t (by omega)).2]

variable [AllocModel]

/-- What a callee may write: the transcript, the stack below the frame. -/
def XC (m : MachineData) (q : BitVec 64) : Prop := InRange (selfOf m) 344 q ∨ InRange (W m) (stack + 1064) q

variable [XHostV]

/-- A callee's window below the frame's base lies in the stack below the frame. -/
theorem win_in {m d1 : MachineData} (hpre : Pre m) (hsp : rspOf d1 = B m) {k n : Nat} (hk : k ≤ 1064) (hn : n ≤ k)
    {q : BitVec 64} (h : InRange (rspOf d1 - BitVec.ofNat 64 k) n q) : InRange (W m) (stack + 1064) q := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have e : (rspOf d1 - BitVec.ofNat 64 k).toNat = (rspOf m).toNat - 64 - k := by
    rw [hsp, toNat_below (by omega), hB]
  unfold InRange at h ⊢
  rw [BitVec.toNat_sub] at h ⊢
  rw [e] at h
  have := q.isLt
  omega_only [h, e, hW, h0, w0, hk, hn, this]

/-- What is apart from the stack is apart from a callee's window. -/
theorem win_apart {m d1 : MachineData} (hpre : Pre m) (hsp : rspOf d1 = B m) {k n : Nat} (hk : k ≤ 1064)
    (hn : n ≤ k + 8) {a : BitVec 64} {N : Nat} (h : Apart a N (W m) (stack + 1136)) :
    Apart a N (rspOf d1 - BitVec.ofNat 64 k) n := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have e : (rspOf d1 - BitVec.ofNat 64 k).toNat = (rspOf m).toNat - 64 - k := by
    rw [hsp, toNat_below (by omega), hB]
  exact apart_in h (by rw [e, hW]; omega) (by rw [e, hW]; omega)

theorem win_map {m d1 : MachineData} (hpre : Pre m) {s : Sponge} {o : Nat} {chs : List (List (BitVec 64))}
    (hM : Mem m s o chs d1.dmem) (hsp : rspOf d1 = B m) {k n : Nat} (hk : k ≤ 1064) (hn : n ≤ k + 8) :
    Mapped d1.dmem (rspOf d1 - BitVec.ofNat 64 k) n ∧ NoWrap (rspOf d1 - BitVec.ofNat 64 k) n := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have e : (rspOf d1 - BitVec.ofNat 64 k).toNat = (rspOf m).toNat - 64 - k := by
    rw [hsp, toNat_below (by omega), hB]
  have hwm : Mapped d1.dmem (W m) (stack + 1136) := fun i hi => hM.ko _ (w_ob hpre i hi) (wMap hpre.stk i hi)
  exact part_ok hwm (wNw hpre.stk) (Kept.refl _) (by rw [e, hW]; omega) (by rw [e, hW]; omega)

theorem al_B {m d1 : MachineData} (hpre : Pre m) (hsp : rspOf d1 = B m) : (rspOf d1).toNat % 16 = 8 := by
  obtain ⟨hB, -, h0, -⟩ := geo hpre
  have := hpre.al
  rw [hsp, hB]
  omega

theorem self_in {m : MachineData} (hpre : Pre m) {o n : Nat} (hn : o + n ≤ 344) (hn0 : 0 < n) {q : BitVec 64}
    (h : InRange (selfOf m + BitVec.ofNat 64 o) n q) : InRange (selfOf m) 344 q := by
  have s0 := hpre.sN
  unfold NoWrap at s0
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
  rw [inRange_iff s0]
  omega

theorem self_in0 {m : MachineData} (hpre : Pre m) {n : Nat} (hn : n ≤ 344) {q : BitVec 64}
    (h : InRange (selfOf m) n q) : InRange (selfOf m) 344 q := by
  have s0 := hpre.sN
  unfold NoWrap at s0
  rw [inRange_iff (by omega)] at h
  rw [inRange_iff s0]
  omega

omit [XHostV] in
theorem wY {m : MachineData} {q : BitVec 64} (h : InRange (W m) (stack + 1064) q) : Y m q := by
  refine .inr (.inr (.inr (.inl ?_)))
  unfold InRange at *
  omega

/-- The proof record's header words at a point. -/
theorem prw {m : MachineData} (hpre : Pre m) {s : Sponge} {o : Nat} {chs : List (List (BitVec 64))} {d : DataMem}
    (hM : Mem m s o chs d) {k : Nat} (hk : k + 8 ≤ 24) :
    word d (word d (selfOf m + BitVec.ofNat 64 328) + BitVec.ofNat 64 k) =
      word m.dmem (prOf m + BitVec.ofNat 64 k) := by
  rw [pr_at hpre hM.vec hM.fr]
  exact (ro_pr hpre).word hpre hM.vec hM.fr hk

theorem elw {m : MachineData} (hpre : Pre m) {s : Sponge} {o : Nat} {chs : List (List (BitVec 64))} {d : DataMem}
    (hM : Mem m s o chs d) {i : Nat} (hi : i < lenN m) :
    word d (elemAt (baseOf m) i) = word m.dmem (elemAt (baseOf m) i) ∧
      word d (elemAt (baseOf m) i + BitVec.ofNat 64 8) = word m.dmem (elemAt (baseOf m) i + BitVec.ofNat 64 8) := by
  have h0 := (ro_el hpre hi).word hpre hM.vec hM.fr (o := 0) (by decide)
  rw [BitVec.add_zero] at h0
  exact ⟨h0, (ro_el hpre hi).word hpre hM.vec hM.fr (o := 8) (by decide)⟩

/-- **`skip_scalars`' precondition** at its call. -/
theorem skipPre {m d1 : MachineData} (hpre : Pre m) {s : Sponge} {o : Nat} {chs : List (List (BitVec 64))}
    (hM : Mem m s o chs d1.dmem) (hdi : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = B m) (hdf : d1.df = false) :
    SkipScalars.Pre d1 := by
  have hs : SkipScalars.selfOf d1 = selfOf m := hdi
  have hpr : SkipScalars.prOf d1 = prOf m := by
    unfold SkipScalars.prOf; rw [hs]; exact pr_at hpre hM.vec hM.fr
  have hlen : SkipScalars.lenN d1 = lenN m := by
    unfold SkipScalars.lenN lenN; rw [hpr, (ro_pr hpre).word hpre hM.vec hM.fr (o := 16) (by decide)]
  have hbase : SkipScalars.baseOf d1 = baseOf m := by
    unfold SkipScalars.baseOf baseOf; rw [hpr, (ro_pr hpre).word hpre hM.vec hM.fr (o := 8) (by decide)]
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have hG : SkipScalars.G d1 = rspOf d1 - BitVec.ofNat 64 1064 := rfl
  obtain ⟨gM, gN⟩ := win_map hpre hM hsp (k := 1064) (n := 1072) (by decide) (by decide)
  refine { ground := by rw [hs]; exact hM.ground
           n4 := by rw [hs, ← len_pending, hM.sp]; exact hM.pend
           sMap := by rw [hs]; exact fun i hi => hM.ko _ (self_ob hpre i hi) (hpre.sM i hi)
           sNw := by rw [hs]; exact hpre.sN
           pMap := by rw [hpr]; exact (ro_pr hpre).mapped hpre hM.ko
           pNw := by rw [hpr]; exact hpre.pN
           pS := by rw [hpr, hs]; exact hpre.pS
           pG := by rw [hpr, hG]; exact win_apart hpre hsp (by decide) (by decide) hpre.pW
           eMap := fun i _ hi => by
             rw [hlen] at hi; rw [hbase]; exact (ro_el hpre hi).mapped hpre hM.ko
           eNw := fun i _ hi => by rw [hlen] at hi; rw [hbase]; exact hpre.eN i hi
           eS := fun i _ hi => by rw [hlen] at hi; rw [hbase, hs]; exact hpre.eS i hi
           eG := fun i _ hi => by
             rw [hlen] at hi; rw [hbase, hG]; exact win_apart hpre hsp (by decide) (by decide) (hpre.eW i hi)
           eP := fun i _ hi => by rw [hlen] at hi; rw [hbase, hpr]; exact hpre.eP i hi
           sp := by rw [hsp, hB]; omega_only [h0]
           gMap := gM
           gNw := gN
           al := al_B hpre hsp
           df := hdf
           sG := by rw [hs, hG]; exact win_apart hpre hsp (by decide) (by decide) hpre.sW
           rcAt := (ro_rc hpre).bytes hpre hM.vec hM.fr hpre.rcAt KeccakF.rcBytes_length
           rcNw := hpre.rcNw
           rcLo := hpre.rcLo
           rcG := by rw [hG]; exact win_apart hpre hsp (by decide) (by decide) hpre.rcW
           rcS := by rw [hs]; exact hpre.rcS
           rhoAt := (ro_rho hpre).bytes hpre hM.vec hM.fr hpre.rhoAt KeccakF.rhoBytes_length
           rhoNw := hpre.rhoNw
           rhoG := by rw [hG]; exact win_apart hpre hsp (by decide) (by decide) hpre.rhoW
           rhoS := by rw [hs]; exact hpre.rhoS
           piAt := (ro_pi hpre).bytes hpre hM.vec hM.fr hpre.piAt KeccakF.piBytes_length
           piNw := hpre.piNw
           piG := by rw [hG]; exact win_apart hpre hsp (by decide) (by decide) hpre.piW
           piS := by rw [hs]; exact hpre.piS
           rhoPi := hpre.rhoPi }

/-- **Back from `skip_scalars`**: `count - 1` scalars read, or what is left and the error; its writes in `XC`. -/
theorem skipStep {m d1 d2 : MachineData} (hpre : Pre m) {s : Sponge} {o : Nat} {chs : List (List (BitVec 64))}
    (hM : Mem m s o chs d1.dmem) (hdi : reg d1 .rdi = selfOf m) (hsi : reg d1 .rsi = BitVec.ofNat 64 (c1Of m))
    (hsp : rspOf d1 = B m) (hq : SkipScalars.Post d1 d2) :
    (c1Of m ≤ lenN m - o → reg d2 .rax = 18446744073709551615#64 ∧
      Mem m (absN m.dmem (baseOf m) s o (c1Of m)) (o + c1Of m) chs d2.dmem) ∧
    (¬c1Of m ≤ lenN m - o → reg d2 .rax = 2#64 ∧
      Mem m (absN m.dmem (baseOf m) s o (lenN m - o)) (o + (lenN m - o)) chs d2.dmem) ∧
    SameOutside d1.dmem d2.dmem (XC m) ∧ Saved d1 d2 := by
  have hs : SkipScalars.selfOf d1 = selfOf m := hdi
  have hpr : SkipScalars.prOf d1 = prOf m := by
    unfold SkipScalars.prOf; rw [hs]; exact pr_at hpre hM.vec hM.fr
  have hlen : SkipScalars.lenN d1 = lenN m := by
    unfold SkipScalars.lenN lenN; rw [hpr, (ro_pr hpre).word hpre hM.vec hM.fr (o := 16) (by decide)]
  have hbase : SkipScalars.baseOf d1 = baseOf m := by
    unfold SkipScalars.baseOf baseOf; rw [hpr, (ro_pr hpre).word hpre hM.vec hM.fr (o := 8) (by decide)]
  have hoff : SkipScalars.offN d1 = o := by
    unfold SkipScalars.offN; rw [hs, hM.off, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hM.olt]
  have hc1 : c1Of m < 2 ^ 64 := by have := (reg m .rsi).isLt; unfold c1Of cntOf; omega
  have hcnt : SkipScalars.cntOf d1 = c1Of m := by
    unfold SkipScalars.cntOf; rw [show d1.regs.get64 .rsi = reg d1 .rsi from rfl, hsi, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hc1]
  have hL : lenN m < 2 ^ 64 := (word m.dmem (prOf m + BitVec.ofNat 64 16)).isLt
  have hspN : ∀ t, t ≤ lenN m - o → SkipScalars.spN d1 t = absN m.dmem (baseOf m) s o t := fun t ht => by
    unfold SkipScalars.spN
    rw [hbase, hoff, hs, hM.sp]
    exact absN_congr t fun j hj => elw hpre hM (by omega)
  obtain ⟨hok, hex, hgr, hfr, hsv⟩ := hq
  rw [hs] at hgr
  have hX : ∀ q, SkipScalars.Fr d1 q → XC m q := fun q h => by
    unfold SkipScalars.Fr at h
    rw [hs] at h
    rcases h with h | h | h
    · exact .inl (self_in0 hpre (by decide) h)
    · exact .inl (self_in hpre (by decide) (by decide) h)
    · exact .inr (win_in hpre hsp (k := 1064) (n := 1064) (by decide) (by decide) h)
  have hY : ∀ q, SkipScalars.Fr d1 q → Y m q := fun q h => by
    unfold SkipScalars.Fr at h
    rw [hs] at h
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact wY (win_in hpre hsp (k := 1064) (n := 1064) (by decide) (by decide) h)
  have hthr := fun {s' : Sponge} {o' : Nat} => hM.through hpre (s' := s') (o' := o') hfr (fun q h => (hX q h).elim
    .inl fun h' => .inr (by unfold InRange at *; omega)) hY hsv.2.1 hgr
  refine ⟨fun hc => ?_, fun hc => ?_, hfr.mono hX, hsv⟩
  · obtain ⟨hax, hof, hsg⟩ := hok (by rw [hcnt, hlen, hoff]; exact hc)
    rw [hs, hoff, hcnt] at hof
    rw [hs, hcnt] at hsg
    refine ⟨hax, hthr (by rw [hsg, hspN _ (by omega)]) (SkipScalars.absN_len hM.pend _) hof
      (by have := hM.olt; omega)⟩
  · obtain ⟨hax, hof, hsg⟩ := hex (by rw [hcnt, hlen, hoff]; omega)
    rw [hs, hoff, hlen] at hof
    rw [hs, hoff, hlen] at hsg
    refine ⟨hax, hthr (by rw [hsg, hspN _ (by omega)]) (SkipScalars.absN_len hM.pend _) hof
      (by have := hM.olt; omega)⟩

/-- **`sample`'s precondition** at its call. -/
theorem samplePre {m d1 : MachineData} (hpre : Pre m) {s : Sponge} {o : Nat} {chs : List (List (BitVec 64))}
    (hM : Mem m s o chs d1.dmem) (hdi : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = B m) (hdf : d1.df = false) :
    SpongeSample.Pre d1 := by
  have hs : Duplex.selfOf d1 = selfOf m := hdi
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have hF : SpongeSample.F d1 = rspOf d1 - BitVec.ofNat 64 936 := rfl
  obtain ⟨fM, fN⟩ := win_map hpre hM hsp (k := 936) (n := 944) (by decide) (by decide)
  have hsF : Apart (selfOf m) 328 (rspOf d1 - BitVec.ofNat 64 936) 944 :=
    (win_apart hpre hsp (k := 936) (n := 944) (by decide) (by decide) hpre.sW).mono (by decide) (Nat.le_refl _)
  refine { n4 := by unfold Duplex.nOf; rw [hs, ← len_pending, hM.sp]; exact hM.pend
           sMap := by rw [hs]; exact fun i hi => hM.ko _ (self_ob hpre i (by omega)) (hpre.sM i (by omega))
           sNw := by rw [hs]; exact hpre.sN.mono (by decide)
           sp := by rw [hsp, hB]; omega_only [h0]
           fMap := fM
           fNw := fN
           al := al_B hpre hsp
           df := hdf
           sF := by rw [hs, hF]; exact hsF
           rcAt := (ro_rc hpre).bytes hpre hM.vec hM.fr hpre.rcAt KeccakF.rcBytes_length
           rcNw := hpre.rcNw
           rcLo := hpre.rcLo
           rcF := by rw [hF]; exact win_apart hpre hsp (by decide) (by decide) hpre.rcW
           rhoAt := (ro_rho hpre).bytes hpre hM.vec hM.fr hpre.rhoAt KeccakF.rhoBytes_length
           rhoNw := hpre.rhoNw
           rhoF := by rw [hF]; exact win_apart hpre hsp (by decide) (by decide) hpre.rhoW
           piAt := (ro_pi hpre).bytes hpre hM.vec hM.fr hpre.piAt KeccakF.piBytes_length
           piNw := hpre.piNw
           piF := by rw [hF]; exact win_apart hpre hsp (by decide) (by decide) hpre.piW
           rhoPi := hpre.rhoPi
           rcS := by rw [hs]; exact hpre.rcS.mono (Nat.le_refl _) (by decide)
           rhoS := by rw [hs]; exact hpre.rhoS.mono (Nat.le_refl _) (by decide)
           piS := by rw [hs]; exact hpre.piS.mono (Nat.le_refl _) (by decide) }

/-- **Back from `sample`**: the model's step, the challenge in RAX:RDX; its writes in `XC`. -/
theorem sampleStep {m d1 d2 : MachineData} (hpre : Pre m) {s : Sponge} {o : Nat} {chs : List (List (BitVec 64))}
    (hM : Mem m s o chs d1.dmem) (hdi : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = B m) (hdf : d1.df = false)
    (hq : SpongeSample.Post d1 d2) :
    Mem m (sample s).1 o chs d2.dmem ∧ (reg d2 .rax, reg d2 .rdx) = (sample s).2 ∧
      SameOutside d1.dmem d2.dmem (XC m) ∧ Saved d1 d2 := by
  have hs : Duplex.selfOf d1 = selfOf m := hdi
  obtain ⟨hsg, hrr⟩ := SpongeModel.sample_spec (samplePre hpre hM hdi hsp hdf) hq
  rw [hs, hM.sp] at hsg hrr
  obtain ⟨hgr, hodd, hev, hsv⟩ := hq
  rw [hs] at hgr
  have hfr : SameOutside d1.dmem d2.dmem fun q => InRange (selfOf m) 328 q ∨ InRange (SpongeSample.F d1) 936 q := by
    rcases Nat.mod_two_eq_zero_or_one (SpongeSample.tagOf d1) with ht | ht
    · have := (hev ht).2.2.2.2
      rw [hs] at this
      exact this
    · have := (hodd ht).2.2
      rw [hs] at this
      exact this.mono fun q h => .inl (by unfold InRange at *; omega)
  have hX : ∀ q, (InRange (selfOf m) 328 q ∨ InRange (SpongeSample.F d1) 936 q) → XC m q := fun q h => by
    rcases h with h | h
    · exact .inl (self_in0 hpre (by decide) h)
    · exact .inr (win_in hpre hsp (k := 936) (n := 936) (by decide) (by decide) h)
  have hY : ∀ q, (InRange (selfOf m) 328 q ∨ InRange (SpongeSample.F d1) 936 q) → Y m q := fun q h => by
    rcases h with h | h
    · exact .inl h
    · exact wY (win_in hpre hsp (k := 936) (n := 936) (by decide) (by decide) h)
  have hoff : word d2.dmem (selfOf m + BitVec.ofNat 64 336) = BitVec.ofNat 64 o := by
    rw [hfr.word fun i hi h => ?_]
    · exact hM.off
    · have s0 := hpre.sN
      unfold NoWrap at s0
      have hW := geo hpre
      rcases h with h | h
      · rw [inRange_iff (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at h
        omega
      · have h' := win_in hpre hsp (k := 936) (n := 936) (by decide) (by decide) h
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h'
        exact nin0 (n := 344) hpre.sN (wNw hpre.stk) hpre.sW (by omega) (by omega) h'
  exact ⟨hM.through hpre hfr (fun q h => (hX q h).elim .inl fun h' => .inr (by unfold InRange at *; omega)) hY
    hsv.2.1 hgr hsg (Nat.le_trans (sample_len _) hM.pend) hoff hM.olt, hrr, hfr.mono hX, hsv⟩

end

end X86.Pilot.ReplaySc
