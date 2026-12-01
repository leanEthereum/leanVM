module

public import X86.Pilot.ConstraintsProveArpAt

/-!
# `constraints::prove`: through `sample`

`smp_pre`: `sample`'s precondition at a call from the frame (`self` the prover state). `SmpAt`: writes below the saves
from a cut `st` to the call's entry `d1`, the call returned at `d2`. Nothing held, so the call permutes: it writes
`self`'s first 232 bytes and its stack below the frame, keeps all data memory; the cut's facts carry over
(`SmpAt.body`, `SmpAt.rounds`, `SmpAt.word`), and the transcript moves by one sample (`SmpAt.runs`).
-/

namespace X86.Pilot.ConstraintsProveKit

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProvePs
open X86.Pilot.StackOpenDefs (PSOk PsBytes psOf at')
open X86.Pilot.StackOpenHead (MkBytes)
open X86.Model.Keccak (lane)

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- `sample`'s stack: 304 bytes below RSP 24 into the region, below the frame. -/
theorem f304 (hpre : Pre K Kc D m) {d1 : MachineData} (hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24) :
    (Sample.F d1).toNat + 304 = (R0 m).toNat + 24 ∧ (W K m).toNat ≤ (Sample.F d1).toNat ∧
      (R0 m).toNat + 32 = (G m).toNat ∧ 304 ≤ (rspOf d1).toNat := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, -⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hdl := hpre.dLo
  have e24 : (rspOf d1).toNat = (R0 m).toNat + 24 := by
    rw [hsp1]; exact toNat_add_ofNat _ _ (by omega_only [r2, gs, g3])
  have hle : 304 ≤ (rspOf d1).toNat := by rw [e24]; omega_only [g1, g2, g3, gw, gs, gg, gr, hdl, r1]
  have eF : (Sample.F d1).toNat = (rspOf d1).toNat - 304 := by unfold Sample.F; exact toNat_below hle
  refine ⟨by omega_only [eF, e24, hle], by rw [eF, e24]; omega_only [g1, g2, g3, gw, gs, gg, gr, hdl], ?_, hle⟩
  omega_only [gr, gg, gs, g1, g2, hdl]

theorem f_bel (hpre : Pre K Kc D m) {d1 : MachineData} (hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24)
    {q : BitVec 64} (hq : InRange (Sample.F d1) 304 q) : Bel K m q := by
  obtain ⟨a, b, c, -⟩ := f304 hpre hsp1
  obtain ⟨-, r2⟩ := r0_in hpre
  obtain ⟨-, -, g3, -, gs, -⟩ := geo hpre
  rw [inRange_iff (by omega_only [a, r2, gs, g3])] at hq
  obtain ⟨h2, h3⟩ := hq
  exact ⟨by omega_only [b, h2], by omega_only [a, c, h3]⟩

/-- **`sample`'s precondition** with `self` the prover state, after writes below the saves (RSP 8 below the frame). -/
theorem smp_pre (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st) {d1 : MachineData}
    {X : BitVec 64 → Prop} (hf1 : SameOutside st.data.dmem d1.dmem X) (hX : ∀ q, X q → Lo K m q)
    (hk1 : Kept st.data.dmem d1.dmem) (hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24) (hdi : reg d1 .rdi = psP m) :
    Sample.Pre d1 := by
  obtain ⟨a, b, c, hle⟩ := f304 hpre hsp1
  obtain ⟨-, r2⟩ := r0_in hpre
  obtain ⟨g1, -, g3, gw, gs, gg, -⟩ := geo hpre
  have hko1 : KeptOut m.dmem d1.dmem (PsBlocks m) := hB.ko.trans hk1
  have hs : Sample.selfOf d1 = psP m := hdi
  have pM : Mapped m.dmem (psP m) 280 := (hpre.wMap (psP m, 280) (by simp)).1
  obtain ⟨pA, pN⟩ := ps_stack hpre
  have pN' := pN
  unfold NoWrap at pN'
  obtain ⟨wM, wN, -, wR⟩ := ConstraintsProveSetupPre.win hpre hko1 (b := Sample.F d1) (n := 312) b
    (by omega_only [a, c])
  have rcR : (KeccakF.tbl KeccakF.rcL, 192) ∈ roL m := by simp [roL]
  have rN : NoWrap (KeccakF.tbl KeccakF.rcL) 192 := (hpre.roMap _ rcR).2
  have rS : Apart (KeccakF.tbl KeccakF.rcL) 192 (psP m) 280 :=
    hpre.roSep _ rcR (psP m, 280) (by simp [wrL]) (by show (192 : Nat) ≠ 0; decide)
      (by show (280 : Nat) ≠ 0; decide)
  have hfr := fr_lo hpre hB hf1 hX
  refine ⟨?_, ?_, hle, wM, wN, ?_, fun i hi => ?_, rN, ?_, wR _ rcR (by show (192 : Nat) ≠ 0; decide) (by decide)⟩
  · rw [hs]; exact mapped_ko hko1 (pM.mono (by decide)) fun i hi hp => (hpre.psBlk _ hp).1 (psP m, 280)
      (by simp [wrL]) (StackOpenPs.inR (by omega))
  · rw [hs]; unfold NoWrap; omega
  · rw [hs]; unfold Apart at pA ⊢; omega
  · rw [← (ImageFacts.keccakF_tables hpre.img).1 i hi]
    exact ro_keep hpre hfr rcR (by
      have hl : KeccakF.rcBytes.length = 192 := by decide +kernel
      rw [inRange_iff rN, toNat_add_ofNat _ _ (by unfold NoWrap at rN; omega)]; omega)
  · rw [hs]; exact rS.mono (Nat.le_refl _) (by decide)

/-- **`sample` called and returned**: writes `X` below the saves from the cut `st` to the call's entry `d1`, its
postcondition at the return `d2`. -/
structure SmpAt (K : Nat) (m : MachineData) (st : MachineState) (X : BitVec 64 → Prop) (d1 d2 : MachineData) :
    Prop where
  hf : SameOutside st.data.dmem d1.dmem X
  hX : ∀ q, X q → Lo K m q
  hk : Kept st.data.dmem d1.dmem
  sp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24
  df1 : d1.df = st.data.df
  bp1 : reg d1 .rbp = reg st.data .rbp
  di : reg d1 .rdi = psP m
  sp2 : rspOf d2 = rspOf d1 + 8#64
  post : Sample.Post d1 d2

variable {st : MachineState} {X : BitVec 64 → Prop} {d1 d2 : MachineData}

omit [XHostV] in
theorem SmpAt.h280 (hB : Body K m st) (h : SmpAt K m st X d1 d2) :
    ∀ q, InRange (psP m) 280 q → d1.dmem.get? q = st.data.dmem.get? q :=
  fun q hq => h.hf q fun hx => hB.psSt q (.inl hq) (h.hX q hx)

theorem SmpAt.m8 (hpre : Pre K Kc D m) (hB : Body K m st) (h : SmpAt K m st X d1 d2) :
    Mapped d1.dmem (psP m) 8 := by
  have pM : Mapped m.dmem (psP m) 280 := (hpre.wMap (psP m, 280) (by simp)).1
  exact mapped_ko (hB.ko.trans h.hk) (pM.mono (by decide)) fun i hi hp => (hpre.psBlk _ hp).1 (psP m, 280)
    (by simp [wrL]) (StackOpenPs.inR (by omega))

/-- Nothing held at the call. -/
theorem SmpAt.tag (hpre : Pre K Kc D m) (hB : Body K m st) (h : SmpAt K m st X d1 d2) : Sample.tagOf d1 % 2 = 0 := by
  have hw : word d1.dmem (psP m) = 0 := by
    have e : word d1.dmem (psP m) = word st.data.dmem (psP m) :=
      word_congr fun i hi => h.h280 hB _ (StackOpenPs.inR (by omega))
    rw [e]; exact hB.gw
  have hg := StackOpenHead.ground_none (h.m8 hpre hB) hw
  have hs : Sample.selfOf d1 = psP m := h.di
  unfold Sample.tagOf
  rw [hs]
  simpa [psOf] using hg

theorem SmpAt.post0 (hpre : Pre K Kc D m) (hB : Body K m st) (h : SmpAt K m st X d1 d2) :
    reg d2 .rax = (lane (Sample.L d1) 0).toBitVec ∧ reg d2 .rdx = (lane (Sample.L d1) 1).toBitVec ∧
      word d2.dmem (psP m + BitVec.ofNat 64 224) = 0 ∧
      SameOutside d1.dmem d2.dmem (fun p => InRange (psP m) 232 p ∨ InRange (Sample.F d1) 304 p) := by
  obtain ⟨a, b, -, -, e, f⟩ := h.post.2.2.1 (h.tag hpre hB)
  have hs : Sample.selfOf d1 = psP m := h.di
  rw [hs] at e f
  exact ⟨a, b, e, f⟩

theorem SmpAt.same (hpre : Pre K Kc D m) (hB : Body K m st) (h : SmpAt K m st X d1 d2) :
    SameOutside st.data.dmem d2.dmem fun q => X q ∨ InRange (psP m) 232 q ∨ InRange (Sample.F d1) 304 q :=
  h.hf.trans (h.post0 hpre hB).2.2.2

omit [XHostV] in
theorem SmpAt.kept (h : SmpAt K m st X d1 d2) : Kept st.data.dmem d2.dmem :=
  fun q hq => h.post.2.2.2.2.1 q (h.hk q hq)

/-- The bytes of the prover state outside `self`'s first 232, kept. -/
theorem SmpAt.keepPs (hpre : Pre K Kc D m) (hB : Body K m st) (h : SmpAt K m st X d1 d2) {q : BitVec 64}
    (hq : PsBytes st.data.dmem (psP m) q) (h232 : ¬InRange (psP m) 232 q) : d2.dmem.get? q = st.data.dmem.get? q :=
  h.same hpre hB q fun hx => by
    rcases hx with hx | hx | hx
    · exact hB.psSt q hq (h.hX q hx)
    · exact h232 hx
    · exact hB.psSt q hq (bel_lo hpre (f_bel hpre h.sp1 hx))

theorem SmpAt.lv (hpre : Pre K Kc D m) (hB : Body K m st) (h : SmpAt K m st X d1 d2) :
    ∀ q, live d2.dmem q = live st.data.dmem q :=
  live_eq (h.same hpre hB) fun i hi hx => by
    rcases hx with hx | hx | hx
    · exact lo_reg hpre (h.hX _ hx) i hi rfl
    · exact (hB.psD _ (.inl (StackOpenPs.inR_shift (o := 0) (by rwa [BitVec.add_zero]) (by decide)))).2
        (StackOpenPs.inR hi)
    · exact lo_reg hpre (bel_lo hpre (f_bel hpre h.sp1 hx)) i hi rfl

/-- The prover state's bytes from 232 to 280 (the vectors' headers) kept. -/
theorem SmpAt.hdr (hpre : Pre K Kc D m) (hB : Body K m st) (h : SmpAt K m st X d1 d2) :
    ∀ q, InRange (at' (psP m) 232) 48 q → d2.dmem.get? q = st.data.dmem.get? q := fun q hq => by
  have pN : NoWrap (psP m) 280 := (hpre.wMap (psP m, 280) (by simp)).2
  unfold NoWrap at pN
  have h280 : InRange (psP m) 280 q := StackOpenPs.inR_shift hq (by decide)
  refine h.keepPs hpre hB (.inl h280) fun h2 => ?_
  rw [inRange_iff (by omega)] at h2
  rw [show at' (psP m) 232 = psP m + BitVec.ofNat 64 232 from rfl,
    inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hq
  omega

theorem SmpAt.words (hpre : Pre K Kc D m) (hB : Body K m st) (h : SmpAt K m st X d1 d2) {o : Nat}
    (ho : o + 8 ≤ 48) : word d2.dmem (at' (psP m) (232 + o)) = word st.data.dmem (at' (psP m) (232 + o)) := by
  rw [← at_at']
  exact StackOpenPs.word_in ho (h.hdr hpre hB)

theorem SmpAt.mkK (hpre : Pre K Kc D m) (hB : Body K m st) (h : SmpAt K m st X d1 d2) :
    ∀ q, MkBytes st.data.dmem (psP m) q → d2.dmem.get? q = st.data.dmem.get? q := fun q hq =>
  h.keepPs hpre hB (mk_ps hq) fun h2 => hB.mkO q hq (by unfold InRange at h2 ⊢; omega)

theorem SmpAt.hdrEq (hpre : Pre K Kc D m) (hB : Body K m st) (h : SmpAt K m st X d1 d2) :
    (∀ q, SBk d2.dmem (psP m) q ↔ SBk st.data.dmem (psP m) q) ∧
      (∀ q, MBk d2.dmem (psP m) q ↔ MBk st.data.dmem (psP m) q) ∧
      (∀ q, PsCap d2.dmem (psP m) q ↔ PsCap st.data.dmem (psP m) q) := by
  have s0 := h.words hpre hB (o := 0) (by decide)
  have m0 := h.words hpre hB (o := 24) (by decide)
  have s8 : word d2.dmem (at' (psP m) 232 + BitVec.ofNat 64 8) =
      word st.data.dmem (at' (psP m) 232 + BitVec.ofNat 64 8) := by
    have := h.words hpre hB (o := 8) (by decide)
    rw [← at_at'] at this
    exact this
  have m8 : word d2.dmem (at' (psP m) 256 + BitVec.ofNat 64 8) =
      word st.data.dmem (at' (psP m) 256 + BitVec.ofNat 64 8) := by
    have := h.words hpre hB (o := 32) (by decide)
    rw [show 232 + 32 = 256 + 8 from rfl, ← at_at'] at this
    exact this
  have e1 : ∀ q, SBk d2.dmem (psP m) q ↔ SBk st.data.dmem (psP m) q := fun q => by
    unfold SBk capAt ptrAt; rw [s0, s8]
  have e2 : ∀ q, MBk d2.dmem (psP m) q ↔ MBk st.data.dmem (psP m) q := fun q => by
    unfold MBk capAt ptrAt; rw [m0, m8]
  exact ⟨e1, e2, fun q => or_congr (e1 q) (e2 q)⟩

theorem SmpAt.ok (hpre : Pre K Kc D m) (hB : Body K m st) (h : SmpAt K m st X d1 d2) : PSOk d2.dmem (psP m) := by
  have hv : ∀ {o e : Nat}, o + 24 ≤ 48 → VecAt st.data.dmem (at' (psP m) (232 + o)) e →
      VecAt d2.dmem (at' (psP m) (232 + o)) e := fun {o e} ho hV => by
    have w0 := h.words hpre hB (o := o) (by omega)
    have w8 := h.words hpre hB (o := o + 8) (by omega)
    have w16 := h.words hpre hB (o := o + 16) (by omega)
    rw [← Nat.add_assoc, ← at_at'] at w8 w16
    exact hV.keep w0 w8 (congrArg BitVec.toNat w16) (h.lv hpre hB) h.kept
  exact ⟨hv (o := 0) (by decide) hB.psOk.stream, hv (o := 24) (by decide) hB.psOk.merkle⟩

/-- **What every cut keeps, at the return.** -/
theorem SmpAt.body (hpre : Pre K Kc D m) (hB : Body K m st) (h : SmpAt K m st X d1 d2) (pc : Int64) :
    Body K m ⟨d2, pc⟩ := by
  have hsv := h.post.2.2.2
  obtain ⟨-, -, h224, -⟩ := h.post0 hpre hB
  obtain ⟨e1, e2, e3⟩ := h.hdrEq hpre hB
  have hmk : ∀ q, MkBytes d2.dmem (psP m) q ↔ MkBytes st.data.dmem (psP m) q := mkBytes_congr' (h.mkK hpre hB)
  have hgw : word d2.dmem (psP m) = 0 := by
    have := h.post.1
    have hs : Sample.selfOf d1 = psP m := h.di
    rwa [hs] at this
  have hn4 : (psOf d2.dmem (psP m)).t.n ≤ 4 := by
    show (word d2.dmem (psP m + BitVec.ofNat 64 224)).toNat ≤ 4
    rw [h224]; decide
  refine tr_body hpre hB (h.same hpre hB) (fun q hq => ?_) (KeptOut.of_kept h.kept _)
    (fun q _ _ => h.lv hpre hB q) (hsv.2.2.trans h.df1)
    (by rw [h.sp2, h.sp1, BitVec.add_assoc, show BitVec.ofNat 64 24 + 8#64 = BitVec.ofNat 64 32 by decide]
        exact r0_32 m)
    ((hsv.1 .rbp rfl).trans (h.bp1.trans hB.rbp)) (h.ok hpre hB) hgw hn4 (fun q hq => .inl ((e3 q).mp hq))
    (fun q hq => (hmk q).mp hq) (fun q hq => ?_)
  · rcases hq with hx | hx | hx
    · exact .inl (h.hX q hx)
    · exact .inr (.inr (.inr (.inl (by unfold InRange at hx ⊢; omega))))
    · exact .inl (bel_lo hpre (f_bel hpre h.sp1 hx))
  · obtain ⟨a, b⟩ := hB.sm q ((e1 q).mp hq)
    exact ⟨fun hm => a ((hmk q).mp hm), fun hb => b ((e2 q).mp hb)⟩

theorem SmpAt.heap (hpre : Pre K Kc D m) (hB : Body K m st) (h : SmpAt K m st X d1 d2) {bs : List (BitVec 64 × Nat)}
    (hH : Heap K m st.data.dmem bs) : Heap K m d2.dmem bs :=
  tr_heap hH (KeptOut.of_kept h.kept _) (fun q _ _ => h.lv hpre hB q) (h.ok hpre hB)
    (fun q hq => .inl (((h.hdrEq hpre hB).2.2 q).mp hq)) (fun q hq => (mkBytes_congr' (h.mkK hpre hB) q).mp hq)

/-- **A frame word through the call.** -/
theorem SmpAt.word (hpre : Pre K Kc D m) (hB : Body K m st) (h : SmpAt K m st X d1 d2) {o : Nat}
    (ho : o + 8 ≤ 800) : word d2.dmem (fa m o) = word d1.dmem (fa m o) :=
  tr_word hpre hB (h.post0 hpre hB).2.2.2 (fun _ hq => hq.elim
    (fun hx => .inr (.inr (.inr (.inl (by unfold InRange at hx ⊢; omega))))) fun hx => .inl (f_bel hpre h.sp1 hx)) ho

theorem SmpAt.rounds (hpre : Pre K Kc D m) (hB : Body K m st) (h : SmpAt K m st X d1 d2)
    (hP : ∀ q, X q → ¬InP m q) {tp : BitVec 64} {ts : List Tab} {kj rows : Nat → Nat} {eqr chi : List V}
    (hR : InRounds K m tp st.data.dmem ts kj rows eqr chi) (h8 : ∀ i, 8 < rows i → 8 ∣ rows i) :
    InRounds K m tp d2.dmem ts kj rows eqr chi := by
  have hH := hR.hp
  refine inRounds_keepB hR h8 (fun o ho => ?_) (fun r hr => tr_keepB hpre hH (h.same hpre hB) (fun q hq => ?_) hr)
    (fun r _ _ => h.lv hpre hB r.1) (h.heap hpre hB hH)
  · obtain ⟨r, hr, a, b⟩ := ho
    have := protR_le r hr
    exact (h.word hpre hB (by omega)).trans (prot_word hpre h.hf hP ⟨r, hr, a, b⟩)
  · rcases hq with hx | hx | hx
    · exact .inl (h.hX q hx)
    · exact .inr (.inr (.inr (.inl (by unfold InRange at hx ⊢; omega))))
    · exact .inl (bel_lo hpre (f_bel hpre h.sp1 hx))

/-- **The transcript after the call**: one sample, the challenge in RDX:RAX. -/
theorem SmpAt.runs (hpre : Pre K Kc D m) (hB : Body K m st) (h : SmpAt K m st X d1 d2) :
    Runs Mv.sampleE (psAt m st.data.dmem) (pair (reg d2 .rdx) (reg d2 .rax)) (psAt m d2.dmem) := by
  have e1 : psOf d1.dmem (psP m) = psOf st.data.dmem (psP m) := ps_lo hB h.hf h.hX
  have hN : NoWrap (psP m) 232 := by
    have : NoWrap (psP m) 280 := (hpre.wMap (psP m, 280) (by simp)).2
    unfold NoWrap at this ⊢
    omega
  have hS : (psOf d2.dmem (psP m)).stream = (psOf d1.dmem (psP m)).stream := by
    rw [e1]
    refine StackOpenHead.stream_congr fun q hq => ?_
    rcases hq with hq | hq
    · exact h.hdr hpre hB q (by unfold InRange at hq ⊢; omega)
    · refine h.keepPs hpre hB (.inr (.inl hq)) fun h2 => ?_
      have h280 : InRange (psP m) 280 q := by unfold InRange at h2 ⊢; omega
      exact oldFree_not (ps280_facts hpre h280).1 (ps280_facts hpre h280).2.1
        (hB.pcO q (.inl (len_cap hB.psOk.stream.le hq)))
  have hM : (psOf d2.dmem (psP m)).merkle = (psOf d1.dmem (psP m)).merkle := by
    rw [e1]; exact StackOpenHead.merkle_congr (h.mkK hpre hB)
  have := StackOpenHead.sample_runs2 h.di (h.m8 hpre hB) hN h.post hS hM
  unfold psAt
  rw [← e1]
  exact this

end

end

end X86.Pilot.ConstraintsProveKit
