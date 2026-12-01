module

public import X86.Pilot.NewCall0CLyK
public import X86.Pilot.Tab19ImgProgram
public import X86.Pilot.RVKcCallsB

/-!
# `New_call`: a layer's `replay_sumcheck` call

`rs_call`: from a walk's call to `replay_sumcheck(&mut transcript, c, n, _, Some(&mut x))` on the transcript `T`
(state `x`) with the challenges' vector empty at frame 592, the walk writing the frame below 832: back at the return
with `CB`, the callee-saved registers, the frame from 16 to the transcript but the vector's header as it was, `HL` and
the point (frame 480) kept, the two blocks apart; `rsc`'s result: `Ok` (RAX `-1`) with the transcript at its state and
the vector its challenges, else RAX not `-1` and some vector.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Model.Sponge X86.Pilot.NewCall0Model X86.Pilot.NewCall0CModel
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CKit
open X86.Pilot.SpongeModel (spongeOf len_pending)
open X86.Pilot.PushKit (capAt ptrAt lenAt elems elem)

@[expose] public section

theorem mapped_some {d : DataMem} {p q : BitVec 64} {n : Nat} (hM : Mapped d p n) (hi : InRange p n q) :
    (d.get? q).isSome := by
  obtain ⟨j, hj, rfl⟩ := PushLoopKit.in_split hi
  exact hM j hj

/-- The words of `n` elements of two words, as field elements and back. -/
theorem ews_elems (d : DataMem) (p : BitVec 64) (n : Nat) :
    ews ((elems d p 2 n).map fun l => (l.getD 0 0, l.getD 1 0)) = elems d p 2 n := by
  unfold ews elems elem
  simp only [List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp [List.range_succ]

theorem rsc_len {z : RVKc.Strm} {c n : Nat} {x : WS} {r : List E × WS} (h : rsc z c n x = some r) :
    r.1 = (RVKc.rsIter z c n ⟨x.1, x.2.1, [], false⟩).chs.map fun l => (l.getD 0 0, l.getD 1 0) := by
  unfold rsc at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    rfl

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [AllocModel] [XHostV] in
theorem in_add {p : BitVec 64} {n j : Nat} (hj : j < n) (hn : n ≤ 2 ^ 64) : InRange p n (p + BitVec.ofNat 64 j) := by
  show ((p + BitVec.ofNat 64 j) - p).toNat < n
  rw [BitVec.add_comm p, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

omit [XHostV] in
/-- **Not in a block** fresh since the head and mapped at `d1`: a stack byte, a registry byte or one unmapped at
`d1`. -/
theorem nin_blk (hpre : Pre m) {st : MachineState} (hB : CB m i d0 st) {d1 : DataMem} {p q : BitVec 64} {n : Nat}
    (hF : FB d0 d1 p n)
    (hq : ((Z m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392) ∨ InRange base size q ∨ d1.get? q = none) :
    ¬InRange p n q := fun hi => by
  rcases hq with hq | hq | hq
  · exact fresh_Z hpre hB hF.fresh hi hq
  · have hrg := hF.rg
    have hnw := hF.nw
    have hbn := base_nw (self := ‹AllocModel›)
    unfold Apart at hrg
    unfold NoWrap at hnw hbn
    rw [inRange_iff hnw] at hi
    rw [inRange_iff hbn] at hq
    omega
  · have := mapped_some hF.map hi
    rw [hq] at this
    exact absurd this (by decide)

omit [XHostV] in
/-- **Not in the frame**: a registry byte or one unmapped where the frame is mapped. -/
theorem nin_fr (hpre : Pre m) {d1 : DataMem} (hmR : Mapped d1 (R m) 3392) {q : BitVec 64}
    (hq : InRange base size q ∨ d1.get? q = none) :
    ¬((R m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392) := fun h => by
  obtain ⟨g0, -, g2, g3, g4, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  rcases hq with hq | hq
  · have kG := hpre.kG
    have hbn := base_nw (self := ‹AllocModel›)
    unfold Apart at kG
    unfold NoWrap at hbn
    rw [inRange_iff hbn] at hq
    omega
  · have := mapped_some hmR (by rw [inRange_iff (by omega)]; omega)
    rw [hq] at this
    exact absurd this (by decide)

/-- **A `replay_sumcheck` call** with the challenges' vector, from a walk's leaf. -/
theorem rs_call {k ret c n : Nat} {env : Env}
    (hrs : Spec (Labels.label X86.Code.F.Transcript_replay_sumcheck_d20929a6.sym) ReplaySc.PreImg ReplaySc.Post)
    (hpre : Pre m) (hc : PC m) (h0 : i < eOf m ∧ SameOutside m.dmem d0 (XT m i)) {st st1 : MachineState}
    (hB : CB m i d0 st) {lim : List (Nat × Nat × Nat)} (hl : LimT lim = true)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m lim))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hs1 : HL m i d0 st1) {x : WS} (hT1 : TM m i x st1.data.dmem) {pt : List E} (hV1 : VF m d0 480 pt st1)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) (hrdi : reg st1.data .rdi = T m)
    (hrsi : reg st1.data .rsi = BitVec.ofNat 64 c) (hc1 : 1 ≤ c) (hc64 : c < 2 ^ 64)
    (hrdx : reg st1.data .rdx = BitVec.ofNat 64 n) (hn : n ≤ 2 ^ 20)
    (hrcx : reg st1.data .rcx = R m + BitVec.ofNat 64 592)
    (hcap : word st1.data.dmem (R m + BitVec.ofNat 64 592) = 0)
    (hlen : word st1.data.dmem (R m + BitVec.ofNat 64 608) = 0)
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Transcript_replay_sumcheck_d20929a6.sym ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → CB m i d0 st2 →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      (∀ o, 16 ≤ o → o + 8 ≤ 1232 → o + 8 ≤ 592 ∨ 616 ≤ o →
        word st2.data.dmem (R m + BitVec.ofNat 64 o) = word st1.data.dmem (R m + BitVec.ofNat 64 o)) →
      HL m i d0 st2 → VF m d0 480 pt st2 → VA m 480 592 st2 →
      (∀ r, rsc (cIn m i).z c n x = some r →
        st2.data.regs.get64 .rax = BitVec.ofNat 64 18446744073709551615 ∧ TM m i r.2 st2.data.dmem ∧
          VF m d0 592 r.1 st2) →
      (rsc (cIn m i).z c n x = none →
        st2.data.regs.get64 .rax ≠ BitVec.ofNat 64 18446744073709551615 ∧ ∃ xs, VF m d0 592 xs st2) →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hi := hB.rng
  replace hrdi : st1.data.regs.get64 .rdi = T m := hrdi
  replace hrsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 c := hrsi
  replace hrdx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 n := hrdx
  replace hrcx : st1.data.regs.get64 .rcx = R m + BitVec.ofNat 64 592 := hrcx
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hTn : (T m).toNat = (R m).toNat + 1232 := r_off hpre (by decide)
  have hVn : (R m + BitVec.ofNat 64 592).toNat = (R m).toNat + 592 := r_off hpre (by decide)
  have hk01 : Kept d0 st1.data.dmem := hB.kp.trans hk1
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans hk01
  have hY1 : ∀ q, InLim m lim q → (R m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 832 := fun q h => limT_in hl h
  have hfr1 : NewCall0XKit4.Fr m d0 st1.data.dmem := (hB.fr.trans hf1).mono fun q hq =>
    hq.elim id fun h => .inl (r_in_Z hpre (by have := hY1 q h; omega) (by have := hY1 q h; omega))
  have hmR1 : Mapped st1.data.dmem (R m) 3392 := (mapR hpre (hB.cf.kept.trans hk1)).1
  have hpr : RC m (prA m i) 24 := (hc.chE i hi).sub (o := 112) (k := 24) (by decide) (by decide)
  have prN := hpr.N
  have prK := hpr.K (by decide)
  unfold NoWrap at prN
  unfold Apart at prK
  have hs : ReplaySc.selfOf st1.data = T m := hrdi
  have hv : ReplaySc.vOf st1.data = R m + BitVec.ofNat 64 592 := hrcx
  have hv0 : ReplaySc.vOf st1.data ≠ 0 := by
    intro h
    rw [hv] at h
    have := congrArg BitVec.toNat h
    rw [hVn] at this
    simp at this
  have hp : ReplaySc.prOf st1.data = prA m i := by unfold ReplaySc.prOf; rw [hs]; exact hT1.pr
  have hL : ReplaySc.lenN st1.data = (cIn m i).z.L := by
    unfold ReplaySc.lenN
    rw [hp]
    exact congrArg BitVec.toNat (rc_word hpre hfr1 h0.2 h0.1 hpr (o := 16) (by decide))
  have hb : ReplaySc.baseOf st1.data = (cIn m i).z.b := by
    unfold ReplaySc.baseOf
    rw [hp]
    exact rc_word hpre hfr1 h0.2 h0.1 hpr (o := 8) (by decide)
  have hoff : ReplaySc.offN st1.data = x.2.1 := by
    unfold ReplaySc.offN
    rw [hs, hT1.off, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hT1.olt
  have hcnt : ReplaySc.cntOf st1.data = c := by
    unfold ReplaySc.cntOf
    rw [show reg st1.data .rsi = _ from hrsi, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hc64
  have hrnd : ReplaySc.rndOf st1.data = n := by
    unfold ReplaySc.rndOf
    rw [show reg st1.data .rdx = _ from hrdx, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hcap0 : ReplaySc.capM st1.data = 0 := by
    unfold ReplaySc.capM capAt
    rw [hv, hcap]
    rfl
  have hlen0 : ReplaySc.lenM st1.data = 0 := by
    unfold ReplaySc.lenM lenAt
    rw [hv, BitVec.add_assoc, ← BitVec.ofNat_add, hlen]
    rfl
  have hWn : (ReplaySc.W st1.data).toNat = (R m).toNat + 8 - (stack + 1128) := by
    unfold ReplaySc.W MallocKit.W
    rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat]
    omega
  have tab : ∀ {a : BitVec 64} {N : Nat}, RC m a N → N ≤ 2 ^ 20 → 0 < N →
      Apart a N (ReplaySc.W st1.data) (stack + 1136) ∧ Apart a N (T m) 344 ∧
        Apart (R m + BitVec.ofNat 64 592) 24 a N := fun h hN hN0 => by
    have := h.K hN0
    unfold Apart at this ⊢
    rw [hWn, hTn, hVn]
    omega
  have kG := hpre.kG
  unfold Apart at kG
  have hbn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbn
  have hpre1 : ReplaySc.PreImg st1.data := by
    have pM := mapped_sub hpre.kMap hpre.kNw (b := T m) (n' := 344) (by rw [hTn]; omega) (by rw [hTn]; omega)
    have wM := mapped_sub hpre.kMap hpre.kNw (b := ReplaySc.W st1.data) (n' := stack + 1128 + 8) (by rw [hWn]; omega)
      (by rw [hWn]; omega)
    have vM := mapped_sub hpre.kMap hpre.kNw (b := R m + BitVec.ofNat 64 592) (n' := 24) (by rw [hVn]; omega)
      (by rw [hVn]; omega)
    have hvec : PushKit.VecAt st1.data.dmem (ReplaySc.vOf st1.data) 16 := by
      have hc0 : capAt st1.data.dmem (ReplaySc.vOf st1.data) = 0 := hcap0
      have hl0 : lenAt st1.data.dmem (ReplaySc.vOf st1.data) = 0 := hlen0
      exact ⟨by rw [hc0, hl0]; omega, by rw [hc0]; decide, fun h => absurd hc0 h⟩
    have hnc : ¬ReplaySc.capM st1.data ≠ 0 := fun h => h hcap0
    have hWn' : (MallocKit.W 1128 st1.data).toNat = (R m).toNat + 8 - (stack + 1128) := hWn
    refine { stk := ⟨by rw [hsp1, hR8]; omega, wM.of_kept hkm1, by unfold NoWrap; rw [hWn']; omega,
               by unfold Apart; rw [hWn']; omega, hdf1.trans (hB.cf.df.trans hpre.df)⟩
             al := by rw [hsp1, hR8]; omega
             c1 := by rw [hcnt]; exact hc1
             ground := by rw [hs]; exact hT1.gnd
             n4 := by rw [hs, ← len_pending, hT1.sp]; exact hT1.pend
             sM := by rw [hs]; exact pM.of_kept hkm1
             sN := by rw [hs]; unfold NoWrap; omega
             sW := by rw [hs]; unfold Apart; rw [hWn, hTn]; omega
             sG := by rw [hs]; unfold Apart; rw [hTn]; omega
             pM := by rw [hp]; exact hpr.M.of_kept hkm1
             pN := by rw [hp]; exact hpr.N
             pS := by rw [hp, hs]; unfold Apart; omega
             pW := by rw [hp]; unfold Apart; rw [hWn]; omega
             pG := by rw [hp]; exact hpr.G (by decide)
             eM := fun j h => by rw [hL] at h; rw [hb]; exact (hc.sE i hi _ h).M.of_kept hkm1
             eN := fun j h => by rw [hL] at h; rw [hb]; exact (hc.sE i hi _ h).N
             eS := fun j h => by rw [hL] at h; rw [hb, hs]; exact (tab (hc.sE i hi _ h) (by decide) (by decide)).2.1
             eW := fun j h => by rw [hL] at h; rw [hb]; exact (tab (hc.sE i hi _ h) (by decide) (by decide)).1
             eP := fun j h => by
               rw [hL] at h; rw [hb, hp]; exact (hc.sP i hi _ h).mono (Nat.le_refl _) (by decide)
             eG := fun j h => by rw [hL] at h; rw [hb]; exact (hc.sE i hi _ h).G (by decide)
             rcNw := hc.rc.N
             rcLo := hc.rcLo
             rcW := (tab hc.rc (by decide) (by decide)).1
             rcS := by rw [hs]; exact (tab hc.rc (by decide) (by decide)).2.1
             rcG := hc.rc.G (by decide)
             rhoNw := hc.rho.N
             rhoW := (tab hc.rho (by decide) (by decide)).1
             rhoS := by rw [hs]; exact (tab hc.rho (by decide) (by decide)).2.1
             rhoG := hc.rho.G (by decide)
             piNw := hc.pi.N
             piW := (tab hc.pi (by decide) (by decide)).1
             piS := by rw [hs]; exact (tab hc.pi (by decide) (by decide)).2.1
             piG := hc.pi.G (by decide)
             rhoPi := hc.rhoPi
             vM := fun _ => by rw [hv]; exact vM.of_kept hkm1
             vN := fun _ => by rw [hv]; unfold NoWrap; omega
             vG := fun _ => by rw [hv]; unfold Apart; rw [hVn]; omega
             vW := fun _ => by rw [hv]; unfold Apart; rw [hVn, hWn]; omega
             vS := fun _ => by rw [hv, hs]; unfold Apart; rw [hVn, hTn]; omega
             vP := fun _ => by rw [hv, hp]; unfold Apart; rw [hVn]; omega
             vE := fun _ j h => by
               rw [hL] at h; rw [hv, hb]; exact (tab (hc.sE i hi _ h) (by decide) (by decide)).2.2
             vRc := fun _ => by rw [hv]; exact (tab hc.rc (by decide) (by decide)).2.2
             vRho := fun _ => by rw [hv]; exact (tab hc.rho (by decide) (by decide)).2.2
             vPi := fun _ => by rw [hv]; exact (tab hc.pi (by decide) (by decide)).2.2
             vec := fun _ => hvec
             bW := fun _ h => absurd h hnc
             bS := fun _ h => absurd h hnc
             bP := fun _ h => absurd h hnc
             bE := fun _ h => absurd h hnc
             bRc := fun _ h => absurd h hnc
             bRho := fun _ h => absurd h hnc
             bPi := fun _ h => absurd h hnc
             fit := fun _ => by rw [hlen0, hrnd]; omega
             img := img_st hc hfr1 h0.2 h0.1 }
  refine call_leaf hpc hrs hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hax, hsg, hof, hgr, hvec, hfr, hsv⟩ := hQ
  have hrun : ∀ t, ReplaySc.runRS st1.data t = RVKc.rsIter (cIn m i).z c t ⟨x.1, x.2.1, [], false⟩ := by
    intro t
    induction t with
    | zero =>
      show ReplaySc.RS.mk (spongeOf st1.data.dmem (ReplaySc.selfOf st1.data)) (ReplaySc.offN st1.data) [] false = _
      rw [hs, hT1.sp, hoff]
      rfl
    | succ t ih =>
      show ReplaySc.stepRS st1.data.dmem (ReplaySc.baseOf st1.data) (ReplaySc.lenN st1.data)
        (ReplaySc.c1Of st1.data) _ = ReplaySc.stepRS (cIn m i).z.d (cIn m i).z.b (cIn m i).z.L (c - 1) _
      rw [ih, hb, hL, show ReplaySc.c1Of st1.data = c - 1 by unfold ReplaySc.c1Of; rw [hcnt]]
      refine RVKc.stepRS_congr (fun j hj => ?_) _
      have e0 := rc_word hpre hfr1 h0.2 h0.1 (hc.sE i hi _ hj) (o := 0) (by decide)
      rw [BitVec.add_zero] at e0
      exact ⟨e0, rc_word hpre hfr1 h0.2 h0.1 (hc.sE i hi _ hj) (o := 8) (by decide)⟩
  rw [hrnd, hrun] at hax hsg hof
  rw [hs] at hsg hof hgr
  obtain ⟨hrel, hel⟩ := hvec hv0
  rw [hv] at hrel hel
  have hblk0 : ReplaySc.blkM st1.data = 0 := by
    unfold ReplaySc.blkM PushKit.blkAt
    rw [show capAt st1.data.dmem (ReplaySc.vOf st1.data) = 0 from hcap0]
    rfl
  have hk12 : Kept st1.data.dmem st2.data.dmem := fun q hq =>
    hsv.2.1 q (fun h => by unfold ReplaySc.obR at h; rw [hblk0] at h; exact PushLoopKit.not_in0 h.2) hq
  have hfresh2 : ∀ q, InRange (ptrAt st2.data.dmem (R m + BitVec.ofNat 64 592))
      (capAt st2.data.dmem (R m + BitVec.ofNat 64 592) * 16) q → st1.data.dmem.get? q = none := fun q hq => by
    obtain ⟨j, hj, rfl⟩ := PushLoopKit.in_split hq
    exact hrel.nb j hj (by rw [hblk0]; exact PushLoopKit.not_in0)
  have hcls : ∀ q, ReplaySc.Fr st1.data st2.data.dmem q →
      ((Z m).toNat ≤ q.toNat ∧ (q.toNat < (R m).toNat + 16 ∨
        (R m).toNat + 592 ≤ q.toNat ∧ q.toNat < (R m).toNat + 616 ∨
        (R m).toNat + 1232 ≤ q.toNat ∧ q.toNat < (R m).toNat + 1560 ∨
        (R m).toNat + 1568 ≤ q.toNat ∧ q.toNat < (R m).toNat + 1576)) ∨
      InRange base size q ∨ st1.data.dmem.get? q = none := fun q h => by
    unfold ReplaySc.Fr ReplaySc.Y at h
    rcases h with h | h | h
    · rcases h with h | h | h | h | ⟨-, h⟩
      · rw [hs, inRange_iff (by omega), hTn] at h
        exact .inl ⟨by omega, by omega⟩
      · rw [hs, inRange_iff (by rw [t_off hpre (by decide)]; omega), t_off hpre (by decide)] at h
        exact .inl ⟨by omega, by omega⟩
      · exact .inr (.inl h)
      · rw [inRange_iff (by rw [hWn]; omega), hWn] at h
        exact .inl ⟨by omega, by omega⟩
      · rw [hv, inRange_iff (by rw [hVn]; omega), hVn] at h
        exact .inl ⟨by omega, by omega⟩
    · unfold ReplaySc.obR at h
      rw [hblk0] at h
      exact absurd h.2 PushLoopKit.not_in0
    · unfold ReplaySc.cuR at h
      rw [hv] at h
      exact .inr (.inr (hfresh2 q h.2))
  have hcls' : ∀ q, ReplaySc.Fr st1.data st2.data.dmem q →
      ((Z m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392) ∨ InRange base size q ∨
        st1.data.dmem.get? q = none := fun q h => (hcls q h).elim (fun h => .inl ⟨h.1, by omega⟩) .inr
  have hw : ∀ o, 16 ≤ o → o + 8 ≤ 1232 → o + 8 ≤ 592 ∨ 616 ≤ o →
      word st2.data.dmem (R m + BitVec.ofNat 64 o) = word st1.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o h1 h2 h3 => keepW hfr (by rw [r_off hpre (by omega)]; omega) fun q hq => by
      rw [r_off hpre (by omega)]
      rcases hcls q hq with h | h | h
      · omega
      · have := nin_fr hpre hmR1 (.inl h)
        omega
      · have := nin_fr hpre hmR1 (.inr h)
        omega
  have hlv01 : live st1.data.dmem = live st.data.dmem := fw_lv hpre hl hf1
  have hlv12 : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q := fun q hq => by
    have hne : capAt st2.data.dmem (R m + BitVec.ofNat 64 592) ≠ 0 →
        q ≠ ptrAt st2.data.dmem (R m + BitVec.ofNat 64 592) := fun h0 he => by
      have h0' : InRange (ptrAt st2.data.dmem (R m + BitVec.ofNat 64 592))
          (capAt st2.data.dmem (R m + BitVec.ofNat 64 592) * 16) (ptrAt st2.data.dmem (R m + BitVec.ofNat 64 592)) := by
        have := in_add (p := ptrAt st2.data.dmem (R m + BitVec.ofNat 64 592)) (j := 0)
          (n := capAt st2.data.dmem (R m + BitVec.ofNat 64 592) * 16) (by omega) (by have := hrel.vec.capOk; omega)
        rwa [BitVec.add_zero] at this
      have := hfresh2 q (by rw [he]; exact h0')
      rw [this] at hq
      exact absurd hq (by decide)
    rcases hrel.lv q (fun h => absurd hblk0 h) hne with h | ⟨-, h | h⟩
    · exact h
    · rw [h] at hq
      exact absurd hq (by decide)
    · rw [hblk0] at h
      exact absurd h PushLoopKit.not_in0
  have hxb : ∀ o ∈ xbO, 832 ≤ o ∧ o + 8 ≤ 3392 ∧ (o + 8 ≤ 1232 ∨ 1576 ≤ o) := by decide
  have hnone0 : ∀ q, st1.data.dmem.get? q = none → d0.get? q = none := fun q h => by
    cases e : d0.get? q with
    | none => rfl
    | some _ =>
      have := hk01 q (by rw [e]; rfl)
      rw [h] at this
      exact absurd this (by decide)
  have hB2 : CB m i d0 st2 := cb_move hpre hB (hf1.trans hfr) (fun q hq => by
      rcases hq with hq | hq
      · exact .inl (r_in_Z hpre (by have := hY1 q hq; omega) (by have := hY1 q hq; omega))
      · rcases hcls q hq with h | h | h
        · exact .inl (by rw [inRange_iff g4]; omega)
        · exact .inr (.inl h)
        · exact .inr (.inr (hnone0 q h)))
    (fun q hq o ho => by
      have := hxb o ho
      rcases hq with hq | hq
      · have := hY1 q hq
        omega
      · rcases hcls q hq with h | h | h
        · omega
        · have := nin_fr hpre hmR1 (.inl h)
          omega
        · have := nin_fr hpre hmR1 (.inr h)
          omega)
    (hk01.trans hk12) (hsv.2.2.trans hdf1) (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl)
    (fun q hq => (hlv12 q (hk01 q hq)).trans (congrFun hlv01 q))
  have hbx2 : st2.data.regs.get64 .rbx = st1.data.regs.get64 .rbx := hsv.1 .rbx rfl
  have h32 := hw 32 (by decide) (by decide) (by decide)
  have hHL : HL m i d0 st2 := hs1.keep hpre hfr (fun q hq => by
      refine ⟨nin_blk hpre hB hs1.blk (hcls' q hq), nin_blk hpre hB hs1.hb (hcls' q hq), ?_⟩
      rcases hcls q hq with h | h | h
      · omega
      · have := nin_fr hpre hmR1 (.inl h)
        omega
      · have := nin_fr hpre hmR1 (.inr h)
        omega) hk12 hlv12 hbx2 (hsv.1 .r12 rfl)
  have nh : ∀ q, ReplaySc.Fr st1.data st2.data.dmem q → ∀ a b, 16 ≤ a → b ≤ 1232 → b ≤ 592 ∨ 616 ≤ a →
      ¬((R m).toNat + a ≤ q.toNat ∧ q.toNat < (R m).toNat + b) := fun q hq a b h1 h2 h3 => by
    rcases hcls q hq with h | h | h
    · omega
    · have := nin_fr hpre hmR1 (.inl h)
      omega
    · have := nin_fr hpre hmR1 (.inr h)
      omega
  have hV2p : VF m d0 480 pt st2 := hV1.keep hpre (by decide) hfr (fun q hq => ⟨nh q hq 480 504 (by decide)
    (by decide) (by decide), by have := nh q hq 32 40 (by decide) (by decide) (by decide); omega,
    fun h0 => nin_blk hpre hB (hV1.blk h0) (hcls' q hq)⟩) hk12 hlv12 hbx2
  have hd480 := hdr_keep hpre (o := 480) (by decide) hfr fun q hq => by
    have := nh q hq 480 504 (by decide) (by decide) (by decide)
    omega
  have hva := hrel.vec
  have hfr2 : ∀ j < capAt st2.data.dmem (R m + BitVec.ofNat 64 592) * 16,
      st1.data.dmem.get? (ptrAt st2.data.dmem (R m + BitVec.ofNat 64 592) + BitVec.ofNat 64 j) = none :=
    fun j hj => hfresh2 _ (in_add hj (by have := hva.capOk; omega))
  have hVA : VA m 480 592 st2 := fun h1 h2 => by
    rw [hd480.1] at h1 ⊢
    rw [hd480.2.1]
    have h2' : capAt st2.data.dmem (R m + BitVec.ofNat 64 592) ≠ 0 := h2
    obtain ⟨-, -, -, hnw, -⟩ := hva.own h2'
    exact (apart_fresh (by omega) (by omega) hnw hfr2 (hV1.blk h1).map).symm
  have hV2 : VF m d0 592 ((elems st2.data.dmem (ptrAt st2.data.dmem (R m + BitVec.ofNat 64 592)) 2
      (lenAt st2.data.dmem (R m + BitVec.ofNat 64 592))).map fun l => (l.getD 0 0, l.getD 1 0)) st2 := by
    have hlen' : ((elems st2.data.dmem (ptrAt st2.data.dmem (R m + BitVec.ofNat 64 592)) 2
        (lenAt st2.data.dmem (R m + BitVec.ofNat 64 592))).map fun l => (l.getD 0 0, l.getD 1 0)).length =
        lenAt st2.data.dmem (R m + BitVec.ofNat 64 592) := by
      simp only [List.length_map, elems, List.length_range]
    refine ⟨⟨hlen'.symm, by rw [hlen']; exact hva.le, hva.capOk, fun h0 => ?_, fun h0 => (hva.own h0).1,
      fun h0 => ?_, fun h0 => ?_⟩, ?_⟩
    · obtain ⟨-, hlv, hmp, hnw, hrg, -⟩ := hva.own h0
      exact ⟨by omega, hnw, hmp, hrg, fun j hj => hnone0 _ (hfr2 j hj), hlv⟩
    · obtain ⟨-, -, -, hnw, -⟩ := hva.own h0
      rw [hbx2]
      exact apart_fresh (by omega) (by decide) hnw hfr2 hs1.blk.map
    · obtain ⟨-, -, -, hnw, -⟩ := hva.own h0
      show Apart _ _ (word st2.data.dmem (R m + BitVec.ofNat 64 32)) 48
      rw [h32]
      exact apart_fresh (by omega) (by decide) hnw hfr2 hs1.hb.map
    · rw [hlen']
      exact (ews_elems _ _ _).symm
  have hxs : elems st2.data.dmem (ptrAt st2.data.dmem (R m + BitVec.ofNat 64 592)) 2
      (lenAt st2.data.dmem (R m + BitVec.ofNat 64 592)) =
      (RVKc.rsIter (cIn m i).z c n ⟨x.1, x.2.1, [], false⟩).chs := by
    rw [hel, hrnd, hrun]
    unfold ReplaySc.xsOf
    rw [hlen0]
    rfl
  have kT : ∀ o, 328 ≤ o → (o + 8 ≤ 336 ∨ 344 ≤ o) → o + 8 ≤ 360 →
      word st2.data.dmem (T m + BitVec.ofNat 64 o) = word st1.data.dmem (T m + BitVec.ofNat 64 o) :=
    fun o h1 h2 h3 => keepW hfr (by rw [t_off hpre (by omega)]; omega) fun q hq => by
      rw [t_off hpre (by omega)]
      rcases hcls q hq with h | h | h
      · omega
      · have := nin_fr hpre hmR1 (.inl h)
        omega
      · have := nin_fr hpre hmR1 (.inr h)
        omega
  have hL64 : (cIn m i).z.L < 2 ^ 64 := (word _ _).isLt
  refine cont st2 hpc2 hB2 hsv.1 hw hHL hV2p hVA (fun r hr => ?_) fun hno => ?_
  · have hr' := hr
    unfold rsc at hr'
    dsimp only at hr'
    split at hr'
    · cases hr'
    · rename_i herr
      cases hr'
      rw [Bool.not_eq_true] at herr
      simp only [herr, Bool.false_eq_true, ↓reduceIte] at hax
      refine ⟨hax, ⟨hsg, RVKc.rsIter_pend _ _ hT1.pend n, hgr,
        (kT 328 (by decide) (by decide) (by decide)).trans hT1.pr, hof, ?_,
        (kT 344 (by decide) (by decide) (by decide)).trans hT1.oo, hT1.oolt, ?_⟩, ?_⟩
      · have := RVKc.rsIter_off (cIn m i).z c ⟨x.1, x.2.1, [], false⟩ n
        dsimp only at this
        have := hT1.olt
        show (RVKc.rsIter (cIn m i).z c n ⟨x.1, x.2.1, [], false⟩).off < 2 ^ 64
        omega
      · rw [← hT1.chk]
        refine hfr _ fun hq => ?_
        have e := t_off hpre (o := 352) (by decide)
        rcases hcls _ hq with h | h | h
        · omega
        · have := nin_fr hpre hmR1 (.inl h)
          omega
        · have := nin_fr hpre hmR1 (.inr h)
          omega
      · rw [← hxs]
        exact hV2
  · refine ⟨fun h => ?_, _, hV2⟩
    have hax' : st2.data.regs.get64 .rax = _ := hax
    cases herr : (RVKc.rsIter (cIn m i).z c n ⟨x.1, x.2.1, [], false⟩).err with
    | false =>
      simp only [rsc, herr, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hno
    | true =>
      rw [hax', herr] at h
      exact absurd h (by decide)

end

end X86.Pilot.NewCall0CCuts
