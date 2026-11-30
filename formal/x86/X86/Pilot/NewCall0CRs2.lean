module

public import X86.Pilot.NewCall0CRs
public import X86.Pilot.NewCall0CSteps26

/-!
# `New_call`: the bytecode's `replay_sumcheck` call

`rs_call2`: from a walk's call to `replay_sumcheck(&mut transcript, c, n, _, Some(&mut point))` on the transcript `T`
(state `x`) with the point's vector at frame 480 (`pt`), the walk writing the frame below 832: back at the return with
`CB`, the callee-saved registers, the frame from 16 to the transcript but the point's header as it was, `HL`; `rsc`'s
result: `Ok` (RAX `-1`) with the transcript at its state and the point `pt` with the challenges appended (its block may
have moved), else RAX not `-1` and some vector. `fb_out`: a block missed by a change.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Model.Sponge X86.Pilot.NewCall0Model X86.Pilot.NewCall0CModel
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CKit X86.Pilot.NewCall0CSteps23
open X86.Pilot.SpongeModel (spongeOf len_pending)
open X86.Pilot.PushKit (capAt ptrAt lenAt elems elem)

@[expose] public section

/-- Field elements to words and back. -/
theorem ews_map (xs : List E) : (ews xs).map (fun l => (l.getD 0 0, l.getD 1 0)) = xs := by
  unfold ews
  rw [List.map_map]
  exact List.map_id'' (fun _ => rfl) xs

variable [AllocModel]

/-- **A block fresh since the head missed by a change**, its registry entry kept. -/
theorem fb_out {d0 d d' : DataMem} {p : BitVec 64} {n : Nat} (h : FB d0 d p n) {Y : BitVec 64 → Prop}
    (hf : SameOutside d d' Y) (hY : ∀ q, Y q → ¬InRange p n q) (hlv : live d' p = live d p) : FB d0 d' p n := by
  have hnw := h.nw
  unfold NoWrap at hnw
  refine ⟨h.pos, h.nw, fun j hj => ?_, h.rg, h.fresh, hlv.trans h.lv⟩
  rw [hf _ fun hq => hY _ hq (in_add hj (by omega))]
  exact h.map j hj

variable [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **A `replay_sumcheck` call** appending to the point (frame 480), from a walk's leaf. -/
theorem rs_call2 {k ret c n : Nat} {env : Env}
    (hrs : Spec (Labels.label X86.Code.F.Transcript_replay_sumcheck.sym) ReplaySc.PreImg ReplaySc.Post)
    (hpre : Pre m) (hc : PC m) (h0 : i < eOf m ∧ SameOutside m.dmem d0 (XT m i)) {st st1 : MachineState}
    (hB : CB m i d0 st) {lim : List (Nat × Nat × Nat)} (hl : LimT lim = true)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m lim))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hs1 : HL m i d0 st1) {x : WS} (hT1 : TM m i x st1.data.dmem) {pt : List E} (hV1 : VF m d0 480 pt st1)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) (hrdi : reg st1.data .rdi = T m)
    (hrsi : reg st1.data .rsi = BitVec.ofNat 64 c) (hc1 : 1 ≤ c) (hc64 : c < 2 ^ 64)
    (hrdx : reg st1.data .rdx = BitVec.ofNat 64 n) (hn : pt.length + n ≤ 2 ^ 20)
    (hrcx : reg st1.data .rcx = R m + BitVec.ofNat 64 480)
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Transcript_replay_sumcheck.sym ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → CB m i d0 st2 →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      (∀ o, 16 ≤ o → o + 8 ≤ 1232 → o + 8 ≤ 480 ∨ 504 ≤ o →
        word st2.data.dmem (R m + BitVec.ofNat 64 o) = word st1.data.dmem (R m + BitVec.ofNat 64 o)) →
      HL m i d0 st2 →
      (∀ r, rsc (cIn m i).z c n x = some r →
        st2.data.regs.get64 .rax = BitVec.ofNat 64 18446744073709551615 ∧ TM m i r.2 st2.data.dmem ∧
          VF m d0 480 (pt ++ r.1) st2) →
      (rsc (cIn m i).z c n x = none →
        st2.data.regs.get64 .rax ≠ BitVec.ofNat 64 18446744073709551615 ∧ ∃ l, VH m d0 480 l st2) →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hi := hB.rng
  replace hrdi : st1.data.regs.get64 .rdi = T m := hrdi
  replace hrsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 c := hrsi
  replace hrdx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 n := hrdx
  replace hrcx : st1.data.regs.get64 .rcx = vA m 480 := hrcx
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hTn : (T m).toNat = (R m).toNat + 1232 := r_off hpre (by decide)
  have hVn : (vA m 480).toNat = (R m).toNat + 480 := r_off hpre (by decide)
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
  have hv : ReplaySc.vOf st1.data = vA m 480 := hrcx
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
  have hWn : (ReplaySc.W st1.data).toNat = (R m).toNat + 8 - (stack + 1128) := by
    unfold ReplaySc.W MallocKit.W
    rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat]
    omega
  -- the point's vector
  have hlenV : lenAt st1.data.dmem (vA m 480) = pt.length := hV1.len
  have hcV := hV1.cap
  have hleV := hV1.le
  have tab : ∀ {a : BitVec 64} {N : Nat}, RC m a N → N ≤ 2 ^ 20 → 0 < N →
      Apart a N (ReplaySc.W st1.data) (stack + 1136) ∧ Apart a N (T m) 344 ∧ Apart (vA m 480) 24 a N :=
    fun h hN hN0 => by
      have := h.K hN0
      unfold Apart at this ⊢
      rw [hWn, hTn, hVn]
      omega
  have kG := hpre.kG
  unfold Apart at kG
  have hbn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbn
  have pM := mapped_sub hpre.kMap hpre.kNw (b := T m) (n' := 344) (by rw [hTn]; omega) (by rw [hTn]; omega)
  have wM := mapped_sub hpre.kMap hpre.kNw (b := ReplaySc.W st1.data) (n' := stack + 1128 + 8) (by rw [hWn]; omega)
    (by rw [hWn]; omega)
  have vM := mapped_sub hpre.kMap hpre.kNw (b := vA m 480) (n' := 24) (by rw [hVn]; omega) (by rw [hVn]; omega)
  have bap : ∀ {a : BitVec 64} {N : Nat}, Mapped m.dmem a N → 0 < N → capAt st1.data.dmem (vA m 480) ≠ 0 →
      Apart (ptrAt st1.data.dmem (vA m 480)) (capAt st1.data.dmem (vA m 480) * 16) a N := fun hM hN h0 =>
    apart_fresh (by omega) hN (hV1.blk h0).nw (hV1.blk h0).fresh (hM.of_kept hB.k0)
  have hvec1 : PushKit.VecAt st1.data.dmem (vA m 480) 16 :=
    ⟨by rw [hlenV]; exact hleV, hcV, fun h0 => ⟨hV1.nz h0, (hV1.blk h0).lv, (hV1.blk h0).map, (hV1.blk h0).nw,
      (hV1.blk h0).rg, bap vM (by decide) h0⟩⟩
  have hpM : ReplaySc.ptrM st1.data = ptrAt st1.data.dmem (vA m 480) := by unfold ReplaySc.ptrM; rw [hv]
  have hcM : ReplaySc.capM st1.data = capAt st1.data.dmem (vA m 480) := by unfold ReplaySc.capM; rw [hv]
  have hbB : ∀ {a : BitVec 64} {N : Nat}, Mapped m.dmem a N → 0 < N → ReplaySc.vOf st1.data ≠ 0 →
      ReplaySc.capM st1.data ≠ 0 → Apart (ReplaySc.ptrM st1.data) (ReplaySc.capM st1.data * 16) a N :=
    fun hM hN _ h0 => by rw [hpM, hcM] at *; exact bap hM hN h0
  have hWn' : (MallocKit.W 1128 st1.data).toNat = (R m).toNat + 8 - (stack + 1128) := hWn
  have hpre1 : ReplaySc.PreImg st1.data := by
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
             vec := fun _ => by rw [hv]; exact hvec1
             bW := hbB wM (by omega)
             bS := fun h1 h2 => by rw [hs]; exact hbB pM (by decide) h1 h2
             bP := fun h1 h2 => by rw [hp]; exact hbB hpr.M (by decide) h1 h2
             bE := fun h1 h2 j h => by
               rw [hL] at h; rw [hb]; exact hbB (hc.sE i hi _ h).M (by decide) h1 h2
             bRc := hbB hc.rc.M (by decide)
             bRho := hbB hc.rho.M (by decide)
             bPi := hbB hc.pi.M (by decide)
             fit := fun _ => by
               unfold ReplaySc.lenM
               rw [hv, hlenV, hrnd]
               omega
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
  have hbM : ReplaySc.blkM st1.data = capAt st1.data.dmem (vA m 480) * 16 := by
    unfold ReplaySc.blkM
    rw [hv, PushLoopKit.blkAt_eq]
  rw [hv, hpM, hbM] at hrel
  have hxs1 : ReplaySc.xsOf st1.data = ews pt := by
    unfold ReplaySc.xsOf ReplaySc.lenM
    rw [hpM, hv, hlenV]
    exact hV1.el
  rw [hv, hxs1, hrnd, hrun] at hel
  have hold0 : ∀ q, capAt st1.data.dmem (vA m 480) ≠ 0 →
      InRange (ptrAt st1.data.dmem (vA m 480)) (capAt st1.data.dmem (vA m 480) * 16) q → d0.get? q = none :=
    fun q h0 h => fresh_at (hV1.blk h0).fresh h
  have hnone0 : ∀ q, st1.data.dmem.get? q = none → d0.get? q = none := fun q h => by
    cases e : d0.get? q with
    | none => rfl
    | some _ =>
      have := hk01 q (by rw [e]; rfl)
      rw [h] at this
      exact absurd this (by decide)
  have hnew : ∀ q, InRange (ptrAt st2.data.dmem (vA m 480)) (capAt st2.data.dmem (vA m 480) * 16) q →
      st1.data.dmem.get? q = none ∨ (capAt st1.data.dmem (vA m 480) ≠ 0 ∧
        InRange (ptrAt st1.data.dmem (vA m 480)) (capAt st1.data.dmem (vA m 480) * 16) q) := fun q hq => by
    obtain ⟨j, hj, rfl⟩ := PushLoopKit.in_split hq
    by_cases ho : InRange (ptrAt st1.data.dmem (vA m 480)) (capAt st1.data.dmem (vA m 480) * 16)
      (ptrAt st2.data.dmem (vA m 480) + BitVec.ofNat 64 j)
    · refine .inr ⟨fun h => ?_, ho⟩
      rw [h, Nat.zero_mul] at ho
      exact PushLoopKit.not_in0 ho
    · exact .inl (hrel.nb j hj ho)
  have hcls : ∀ q, ReplaySc.Fr st1.data st2.data.dmem q →
      ((Z m).toNat ≤ q.toNat ∧ (q.toNat < (R m).toNat + 16 ∨
        (R m).toNat + 480 ≤ q.toNat ∧ q.toNat < (R m).toNat + 504 ∨
        (R m).toNat + 1232 ≤ q.toNat ∧ q.toNat < (R m).toNat + 1560 ∨
        (R m).toNat + 1568 ≤ q.toNat ∧ q.toNat < (R m).toNat + 1576)) ∨
      InRange base size q ∨ st1.data.dmem.get? q = none ∨ (capAt st1.data.dmem (vA m 480) ≠ 0 ∧
        InRange (ptrAt st1.data.dmem (vA m 480)) (capAt st1.data.dmem (vA m 480) * 16) q) := fun q h => by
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
      rw [hpM, hbM] at h
      refine .inr (.inr (.inr ⟨fun h0 => ?_, h.2⟩))
      have h2 := h.2
      rw [h0, Nat.zero_mul] at h2
      exact PushLoopKit.not_in0 h2
    · unfold ReplaySc.cuR at h
      rw [hv] at h
      exact .inr (.inr (hnew q h.2))
  have nh : ∀ q, ReplaySc.Fr st1.data st2.data.dmem q → ∀ a b, 16 ≤ a → b ≤ 1232 → b ≤ 480 ∨ 504 ≤ a →
      ¬((R m).toNat + a ≤ q.toNat ∧ q.toNat < (R m).toNat + b) := fun q hq a b h1 h2 h3 => by
    rcases hcls q hq with h | h | h | ⟨h0, h⟩
    · omega
    · have := nin_fr hpre hmR1 (.inl h)
      omega
    · have := nin_fr hpre hmR1 (.inr h)
      omega
    · have := fresh_Z hpre hB (hV1.blk h0).fresh h
      omega
  have hw : ∀ o, 16 ≤ o → o + 8 ≤ 1232 → o + 8 ≤ 480 ∨ 504 ≤ o →
      word st2.data.dmem (R m + BitVec.ofNat 64 o) = word st1.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o h1 h2 h3 => keepW hfr (by rw [r_off hpre (by omega)]; omega) fun q hq => by
      have := nh q hq o (o + 8) h1 h2 (by omega)
      rw [r_off hpre (by omega)]
      omega
  have nb : ∀ {p : BitVec 64} {N : Nat}, FB d0 st1.data.dmem p N → (capAt st1.data.dmem (vA m 480) ≠ 0 →
      Apart (ptrAt st1.data.dmem (vA m 480)) (capAt st1.data.dmem (vA m 480) * 16) p N) →
      ∀ q, ReplaySc.Fr st1.data st2.data.dmem q → ¬InRange p N q := fun hF hA q hq => by
    rcases hcls q hq with h | h | h | ⟨h0, h⟩
    · exact nin_blk hpre hB hF (.inl ⟨h.1, by omega⟩)
    · exact nin_blk hpre hB hF (.inr (.inl h))
    · exact nin_blk hpre hB hF (.inr (.inr h))
    · exact apart_nin (hA h0) (hV1.blk h0).nw hF.nw h
  have self_in : ∀ {p : BitVec 64} {N : Nat}, 0 < N → N ≤ 2 ^ 64 → InRange p N p := fun {p} {_} hN hN' => by
    have := in_add (p := p) (j := 0) hN hN'
    rwa [BitVec.add_zero] at this
  have nold : ∀ {p : BitVec 64} {N : Nat}, FB d0 st1.data.dmem p N → (capAt st1.data.dmem (vA m 480) ≠ 0 →
      Apart (ptrAt st1.data.dmem (vA m 480)) (capAt st1.data.dmem (vA m 480) * 16) p N) →
      ¬(capAt st1.data.dmem (vA m 480) ≠ 0 ∧
        InRange (ptrAt st1.data.dmem (vA m 480)) (capAt st1.data.dmem (vA m 480) * 16) p) := fun hF hA h => by
    have hnw := hF.nw
    unfold NoWrap at hnw
    exact apart_nin (hA h.1) (hV1.blk h.1).nw hF.nw h.2 (self_in hF.pos (by omega))
  have hva := hrel.vec
  have lv2 : ∀ q, (st1.data.dmem.get? q).isSome → ¬(capAt st1.data.dmem (vA m 480) ≠ 0 ∧
      InRange (ptrAt st1.data.dmem (vA m 480)) (capAt st1.data.dmem (vA m 480) * 16) q) →
      live st2.data.dmem q = live st1.data.dmem q := fun q hq hno => by
    have hc2 := hva.capOk
    have e1 : capAt st1.data.dmem (vA m 480) * 16 ≠ 0 → q ≠ ptrAt st1.data.dmem (vA m 480) := fun h he =>
      hno ⟨fun h0 => h (by rw [h0, Nat.zero_mul]), by rw [he]; exact self_in (by omega) (by omega)⟩
    have e2 : capAt st2.data.dmem (vA m 480) ≠ 0 → q ≠ ptrAt st2.data.dmem (vA m 480) := fun h he => by
      rcases hnew _ (@self_in (ptrAt st2.data.dmem (vA m 480)) _ (by omega) (by omega)) with h' | h'
      · rw [← he] at h'
        rw [h'] at hq
        exact absurd hq (by decide)
      · exact hno (by rw [he]; exact h')
    rcases hrel.lv q e1 e2 with h | ⟨-, h | h⟩
    · exact h
    · rw [h] at hq
      exact absurd hq (by decide)
    · refine absurd ⟨fun h0 => ?_, h⟩ hno
      rw [h0, Nat.zero_mul] at h
      exact PushLoopKit.not_in0 h
  have nold0 : ∀ q, (d0.get? q).isSome → ¬(capAt st1.data.dmem (vA m 480) ≠ 0 ∧
      InRange (ptrAt st1.data.dmem (vA m 480)) (capAt st1.data.dmem (vA m 480) * 16) q) := fun q hq h => by
    rw [hold0 q h.1 h.2] at hq
    exact absurd hq (by decide)
  have hk02 : Kept d0 st2.data.dmem := fun q hq => hsv.2.1 q (fun h => by
      unfold ReplaySc.obR at h
      rw [hpM, hbM] at h
      refine nold0 q hq ⟨fun h0 => ?_, h.2⟩
      have h2 := h.2
      rw [h0, Nat.zero_mul] at h2
      exact PushLoopKit.not_in0 h2) (hk01 q hq)
  have hlv01 : live st1.data.dmem = live st.data.dmem := fw_lv hpre hl hf1
  have hxb : ∀ o ∈ xbO, 832 ≤ o ∧ o + 8 ≤ 3392 ∧ (o + 8 ≤ 1232 ∨ 1576 ≤ o) := by decide
  have hB2 : CB m i d0 st2 := cb_move hpre hB (hf1.trans hfr) (fun q hq => by
      rcases hq with hq | hq
      · exact .inl (r_in_Z hpre (by have := hY1 q hq; omega) (by have := hY1 q hq; omega))
      · rcases hcls q hq with h | h | h | ⟨h0, h⟩
        · exact .inl (by rw [inRange_iff g4]; omega)
        · exact .inr (.inl h)
        · exact .inr (.inr (hnone0 q h))
        · exact .inr (.inr (hold0 q h0 h)))
    (fun q hq o ho => by
      have := hxb o ho
      rcases hq with hq | hq
      · have := hY1 q hq
        omega
      · rcases hcls q hq with h | h | h | ⟨h0, h⟩
        · omega
        · have := nin_fr hpre hmR1 (.inl h)
          omega
        · have := nin_fr hpre hmR1 (.inr h)
          omega
        · have := fresh_Z hpre hB (hV1.blk h0).fresh h
          omega)
    hk02 (hsv.2.2.trans hdf1) (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl)
    (fun q hq => (lv2 q (hk01 q hq) (nold0 q hq)).trans (congrFun hlv01 q))
  have hbx2 : st2.data.regs.get64 .rbx = st1.data.regs.get64 .rbx := hsv.1 .rbx rfl
  have h32 := hw 32 (by decide) (by decide) (by decide)
  have hHL : HL m i d0 st2 := hs1.blocks hpre hfr (fun q hq => by
      have := nh q hq 32 48 (by decide) (by decide) (by decide)
      have := nh q hq 48 56 (by decide) (by decide) (by decide)
      have := nh q hq 64 80 (by decide) (by decide) (by decide)
      have := nh q hq 96 104 (by decide) (by decide) (by decide)
      omega)
    ⟨fb_out hs1.blk hfr (nb hs1.blk hV1.apR) (lv2 _ (fb_base hs1.blk) (nold hs1.blk hV1.apR)), nb hs1.blk hV1.apR⟩
    ⟨fb_out hs1.hb hfr (nb hs1.hb hV1.apH) (lv2 _ (fb_base hs1.hb) (nold hs1.hb hV1.apH)), nb hs1.hb hV1.apH⟩
    hbx2 (hsv.1 .r12 rfl)
  have hfresh2 : ∀ j < capAt st2.data.dmem (vA m 480) * 16,
      d0.get? (ptrAt st2.data.dmem (vA m 480) + BitVec.ofNat 64 j) = none := fun j hj => by
    rcases hnew _ (in_add hj (by have := hva.capOk; omega)) with h | h
    · exact hnone0 _ h
    · exact hold0 _ h.1 h.2
  have hapB : ∀ {p : BitVec 64} {N : Nat}, FB d0 st1.data.dmem p N → (capAt st1.data.dmem (vA m 480) ≠ 0 →
      Apart (ptrAt st1.data.dmem (vA m 480)) (capAt st1.data.dmem (vA m 480) * 16) p N) →
      capAt st2.data.dmem (vA m 480) ≠ 0 →
      Apart (ptrAt st2.data.dmem (vA m 480)) (capAt st2.data.dmem (vA m 480) * 16) p N := fun hF hA h0 => by
    have hnw := hF.nw
    unfold NoWrap at hnw
    refine PushKit.apart_of_out (hva.own h0).2.2.2.1 (by omega) hF.pos fun j hj hin => ?_
    rcases hnew _ hin with h | h
    · have := hF.map j hj
      rw [h] at this
      exact absurd this (by decide)
    · exact apart_nin (hA h.1) (hV1.blk h.1).nw hF.nw h.2 (in_add hj (by omega))
  have hV2 : VF m d0 480 ((elems st2.data.dmem (ptrAt st2.data.dmem (vA m 480)) 2
      (lenAt st2.data.dmem (vA m 480))).map fun l => (l.getD 0 0, l.getD 1 0)) st2 := by
    have hlen' : ((elems st2.data.dmem (ptrAt st2.data.dmem (vA m 480)) 2
        (lenAt st2.data.dmem (vA m 480))).map fun l => (l.getD 0 0, l.getD 1 0)).length =
        lenAt st2.data.dmem (vA m 480) := by
      simp only [List.length_map, elems, List.length_range]
    refine ⟨⟨hlen'.symm, by rw [hlen']; exact hva.le, hva.capOk, fun h0 => ?_, fun h0 => (hva.own h0).1,
      fun h0 => ?_, fun h0 => ?_⟩, ?_⟩
    · obtain ⟨-, hlv, hmp, hnw, hrg, -⟩ := hva.own h0
      exact ⟨by omega, hnw, hmp, hrg, hfresh2, hlv⟩
    · rw [hbx2]
      exact hapB hs1.blk hV1.apR h0
    · show Apart _ _ (word st2.data.dmem (R m + BitVec.ofNat 64 32)) 48
      rw [h32]
      exact hapB hs1.hb hV1.apH h0
    · rw [hlen']
      exact (ews_elems _ _ _).symm
  have kT : ∀ o, 328 ≤ o → (o + 8 ≤ 336 ∨ 344 ≤ o) → o + 8 ≤ 360 →
      word st2.data.dmem (T m + BitVec.ofNat 64 o) = word st1.data.dmem (T m + BitVec.ofNat 64 o) :=
    fun o h1 h2 h3 => keepW hfr (by rw [t_off hpre (by omega)]; omega) fun q hq => by
      rw [t_off hpre (by omega)]
      rcases hcls q hq with h | h | h | ⟨h0, h⟩
      · omega
      · have := nin_fr hpre hmR1 (.inl h)
        omega
      · have := nin_fr hpre hmR1 (.inr h)
        omega
      · have := fresh_Z hpre hB (hV1.blk h0).fresh h
        omega
  have hL64 : (cIn m i).z.L < 2 ^ 64 := (word _ _).isLt
  refine cont st2 hpc2 hB2 hsv.1 hw hHL (fun r hr => ?_) fun hno => ?_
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
        rcases hcls _ hq with h | h | h | ⟨h0, h⟩
        · omega
        · have := nin_fr hpre hmR1 (.inl h)
          omega
        · have := nin_fr hpre hmR1 (.inr h)
          omega
        · have := fresh_Z hpre hB (hV1.blk h0).fresh h
          omega
      · have e : ((elems st2.data.dmem (ptrAt st2.data.dmem (vA m 480)) 2
            (lenAt st2.data.dmem (vA m 480))).map fun l => (l.getD 0 0, l.getD 1 0)) =
            pt ++ (RVKc.rsIter (cIn m i).z c n ⟨x.1, x.2.1, [], false⟩).chs.map fun l => (l.getD 0 0, l.getD 1 0) := by
          rw [hel, List.map_append, ews_map]
        rw [← e]
        exact hV2
  · refine ⟨fun h => ?_, _, hV2.toVH⟩
    have hax' : st2.data.regs.get64 .rax = _ := hax
    cases herr : (RVKc.rsIter (cIn m i).z c n ⟨x.1, x.2.1, [], false⟩).err with
    | false =>
      simp only [rsc, herr, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hno
    | true =>
      rw [hax', herr] at h
      exact absurd h (by decide)

end

end X86.Pilot.NewCall0CCuts
