module

public import X86.Pilot.ConstraintsProvePolyArp

/-!
# `constraints::prove`: through `add_round_poly`

`ArpAt`: writes below the saves from a cut `st` to the call's entry `d1`, the call returned at `d2`. What the call
writes lies in `TrX` (`ArpAt.fr`: `self`'s last 232 bytes, the stream's block, the registry, its stack below the frame,
bytes not data memory), so the cut's facts carry over (`ArpAt.body`, `ArpAt.heap`, `ArpAt.word`), and the transcript is
the entry's after the three sends (`ArpAt.ps`).
-/

namespace X86.Pilot.ConstraintsProveKit

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProvePs
open X86.Pilot.StackOpenDefs (PSOk PsBytes psOf at')
open X86.Pilot.StackOpenHead (MkBytes)

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **`add_round_poly` called and returned**: writes `X` below the saves from the cut `st` to the call's entry `d1`,
its precondition there, its postcondition at the return `d2`. -/
structure ArpAt (K : Nat) (m : MachineData) (st : MachineState) (X : BitVec 64 → Prop) (d1 d2 : MachineData) :
    Prop where
  hf : SameOutside st.data.dmem d1.dmem X
  hX : ∀ q, X q → Lo K m q
  hk : Kept st.data.dmem d1.dmem
  sp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24
  df1 : d1.df = st.data.df
  bp1 : reg d1 .rbp = reg st.data .rbp
  di : reg d1 .rdi = psP m
  pre : RoundPoly.Pre d1
  sp2 : rspOf d2 = rspOf d1 + 8#64
  post : RoundPoly.Post d1 d2

/-- The call's window, RSP 24 into the region. -/
theorem w648 (hpre : Pre K Kc D m) {d1 : MachineData} (hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24) :
    (W 648 d1).toNat + (stack + 648) = (R0 m).toNat + 24 ∧ (W K m).toNat ≤ (W 648 d1).toNat ∧
      (R0 m).toNat + 32 = (G m).toNat := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, -⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hdl := hpre.dLo
  have e24 : (rspOf d1).toNat = (R0 m).toNat + 24 := by
    rw [hsp1]; exact toNat_add_ofNat _ _ (by omega_only [r2, gs, g3])
  have hle : stack + 648 ≤ (rspOf d1).toNat := by rw [e24]; omega_only [g1, g2, g3, gw, gs, gg, gr, hdl, r1]
  have eW : (W 648 d1).toNat = (rspOf d1).toNat - (stack + 648) := by unfold W; exact toNat_below hle
  refine ⟨by omega_only [eW, e24, hle], by rw [eW, e24]; omega_only [g1, g2, g3, gw, gs, gg, gr, hdl], ?_⟩
  omega_only [gr, gg, gs, g1, g2, hdl]

/-- The call's window lies below the frame. -/
theorem win_bel (hpre : Pre K Kc D m) {d1 : MachineData} (hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24)
    {q : BitVec 64} (hq : InRange (W 648 d1) (stack + 648) q) : Bel K m q := by
  obtain ⟨a, b, c⟩ := w648 hpre hsp1
  obtain ⟨-, r2⟩ := r0_in hpre
  obtain ⟨-, -, g3, -, gs, -⟩ := geo hpre
  rw [inRange_iff (by omega_only [a, r2, gs, g3])] at hq
  obtain ⟨h2, h3⟩ := hq
  exact ⟨by omega_only [b, h2], by omega_only [a, c, h3]⟩

theorem bel_lo (hpre : Pre K Kc D m) {q : BitVec 64} (h : Bel K m q) : Lo K m q := by
  obtain ⟨g1, g2, -, -, gs, gg, -⟩ := geo hpre
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1, by omega_only [h2, gg, gs, g1, g2]⟩

variable {st : MachineState} {X : BitVec 64 → Prop} {d1 d2 : MachineData}

theorem ArpAt.h280 (hB : Body K m st) (h : ArpAt K m st X d1 d2) :
    ∀ q, InRange (psP m) 280 q → d1.dmem.get? q = st.data.dmem.get? q :=
  fun q hq => h.hf q fun hx => hB.psSt q (.inl hq) (h.hX q hx)

/-- The stream's header at the entry, as at the cut. -/
theorem ArpAt.hdr (hB : Body K m st) (h : ArpAt K m st X d1 d2) :
    RoundPoly.vOf d1 = at' (psP m) 232 ∧ RoundPoly.ptrM d1 = ptrAt st.data.dmem (at' (psP m) 232) ∧
      RoundPoly.capM d1 = capAt st.data.dmem (at' (psP m) 232) ∧
      RoundPoly.blkM d1 = blkAt st.data.dmem (at' (psP m) 232) 16 := by
  have h280 := h.h280 hB
  have hs : RoundPoly.selfOf d1 = psP m := h.di
  have hvv : RoundPoly.vOf d1 = at' (psP m) 232 := by unfold RoundPoly.vOf; rw [hs]
  obtain ⟨sp, -⟩ := StackOpenPs.hdr_in (o := 232) (by decide) h280
  have sc : capAt d1.dmem (at' (psP m) 232) = capAt st.data.dmem (at' (psP m) 232) := by
    unfold capAt; rw [StackOpenPs.word_in (o := 232) (by decide) h280]
  refine ⟨hvv, by unfold RoundPoly.ptrM; rw [hvv, sp], by unfold RoundPoly.capM; rw [hvv, sc], ?_⟩
  unfold RoundPoly.blkM blkAt; rw [hvv, sc]

/-- The entry's stream block is the cut's. -/
theorem ArpAt.sbk (hB : Body K m st) (h : ArpAt K m st X d1 d2) {q : BitVec 64}
    (hq : InRange (RoundPoly.ptrM d1) (RoundPoly.blkM d1) q) : SBk st.data.dmem (psP m) q := by
  obtain ⟨-, hp, -, hb⟩ := h.hdr hB
  rw [hp, hb] at hq
  unfold blkAt at hq
  split at hq
  · unfold InRange at hq; omega
  · unfold SBk; rwa [Nat.mul_comm] at hq

theorem ArpAt.nn (h : ArpAt K m st X d1 d2) {q : BitVec 64} (h1 : d1.dmem.get? q = none) :
    st.data.dmem.get? q = none := by
  cases hd : st.data.dmem.get? q with
  | none => rfl
  | some _ =>
    have := h.hk q (by rw [hd]; rfl)
    rw [h1] at this
    exact absurd this (by simp)

/-- **What the call writes**, in the cut's terms. -/
theorem ArpAt.fr (hpre : Pre K Kc D m) (hB : Body K m st) (h : ArpAt K m st X d1 d2) {q : BitVec 64}
    (hq : RoundPoly.Fr d1 q) : Bel K m q ∨ InRange base size q ∨ st.data.dmem.get? q = none ∨
      InRange (psP m) 280 q ∨ SBk st.data.dmem (psP m) q := by
  rcases hq with h1 | h1 | h1 | h1 | h1
  · have hs : RoundPoly.selfOf d1 = psP m := h.di
    rw [hs] at h1
    exact .inr (.inr (.inr (.inl (StackOpenPs.inR_shift h1 (by decide)))))
  · exact .inr (.inr (.inr (.inr (h.sbk hB h1))))
  · exact .inr (.inl h1)
  · exact .inl (win_bel hpre h.sp1 h1)
  · exact .inr (.inr (.inl (h.nn h1)))

theorem ArpAt.trx (hpre : Pre K Kc D m) (hB : Body K m st) (h : ArpAt K m st X d1 d2) {q : BitVec 64}
    (hq : X q ∨ RoundPoly.Fr d1 q) : TrX K m st.data.dmem q := by
  rcases hq with hx | hq
  · exact .inl (h.hX q hx)
  · rcases h.fr hpre hB hq with b | b | b | b | b
    · exact .inl (bel_lo hpre b)
    · exact .inr (.inl b)
    · exact .inr (.inr (.inl b))
    · exact .inr (.inr (.inr (.inl b)))
    · exact .inr (.inr (.inr (.inr b)))

theorem ArpAt.same (h : ArpAt K m st X d1 d2) :
    SameOutside st.data.dmem d2.dmem fun q => X q ∨ RoundPoly.Fr d1 q :=
  h.hf.trans h.post.2.2.2.2.2.2.1

theorem ArpAt.ko (hB : Body K m st) (h : ArpAt K m st X d1 d2) :
    KeptOut st.data.dmem d2.dmem (SBk st.data.dmem (psP m)) :=
  fun q hq hs => h.post.2.2.2.2.2.2.2.2.1 q (fun hi => hq (h.sbk hB hi)) (h.hk q hs)

theorem ArpAt.lv (hpre : Pre K Kc D m) (hB : Body K m st) (h : ArpAt K m st X d1 d2) :
    ∀ q, (st.data.dmem.get? q).isSome → ¬SBk st.data.dmem (psP m) q → live d2.dmem q = live st.data.dmem q :=
  fun q hs hn => by
    rw [h.post.2.2.2.2.2.1 q (h.hk q hs) (fun hi => hn (h.sbk hB hi))]
    exact live_eq h.hf (fun i hi hx => lo_reg hpre (h.hX _ hx) i hi rfl) q

/-- **The hints' bytes kept** from the cut to the return. -/
theorem ArpAt.mkK (hpre : Pre K Kc D m) (hB : Body K m st) (h : ArpAt K m st X d1 d2) :
    ∀ q, MkBytes st.data.dmem (psP m) q → d2.dmem.get? q = st.data.dmem.get? q := fun q hq =>
  h.same q fun hx => by
    have hp := mk_ps hq
    rcases hx with hx | h1 | h1 | h1 | h1 | h1
    · exact hB.psSt q hp (h.hX q hx)
    · have hs : RoundPoly.selfOf d1 = psP m := h.di
      rw [hs] at h1
      exact hB.mkO q hq (StackOpenPs.inR_shift h1 (by decide))
    · exact (hB.sm q (h.sbk hB h1)).1 hq
    · exact (hB.psD q hp).2 h1
    · exact hB.psSt q hp (bel_lo hpre (win_bel hpre h.sp1 h1))
    · have := (hB.psD q hp).1
      rw [h.nn h1] at this
      exact absurd this (by simp)

/-- **The state's first 24 bytes kept** from the cut to the return. -/
theorem ArpAt.keep24 (hpre : Pre K Kc D m) (hB : Body K m st) (h : ArpAt K m st X d1 d2) :
    ∀ q, InRange (psP m) 24 q → d2.dmem.get? q = st.data.dmem.get? q := fun q hq => by
  have pN : NoWrap (psP m) 280 := (hpre.wMap (psP m, 280) (by simp)).2
  unfold NoWrap at pN
  have h280 : InRange (psP m) 280 q := StackOpenPs.inR_shift (o := 0) (by rwa [BitVec.add_zero]) (by decide)
  refine h.same q fun hx => ?_
  have hd := (hB.psD q (.inl h280)).1
  rcases hx with hx | h1 | h1 | h1 | h1 | h1
  · exact hB.psSt q (.inl h280) (h.hX q hx)
  · have hs : RoundPoly.selfOf d1 = psP m := h.di
    rw [hs] at h1
    rw [inRange_iff (by omega)] at hq
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h1
    omega
  · exact oldFree_not (ps280_facts hpre h280).1 (ps280_facts hpre h280).2.1 (hB.pcO q (.inl (h.sbk hB h1)))
  · exact (hB.psD q (.inl h280)).2 h1
  · exact hB.psSt q (.inl h280) (bel_lo hpre (win_bel hpre h.sp1 h1))
  · rw [h.nn h1] at hd; exact absurd hd (by simp)

/-- The hints' header kept: its three words. -/
theorem ArpAt.mw (hpre : Pre K Kc D m) (hB : Body K m st) (h : ArpAt K m st X d1 d2) :
    word d2.dmem (at' (psP m) 256) = word st.data.dmem (at' (psP m) 256) ∧
      word d2.dmem (at' (psP m) 256 + BitVec.ofNat 64 8) = word st.data.dmem (at' (psP m) 256 + BitVec.ofNat 64 8) ∧
      word d2.dmem (at' (psP m) 256 + BitVec.ofNat 64 16) =
        word st.data.dmem (at' (psP m) 256 + BitVec.ofNat 64 16) := by
  have mh : ∀ q, InRange (at' (psP m) 256) 24 q → d2.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => h.mkK hpre hB q (.inl hq)
  have w0 := StackOpenPs.word_in (o := 0) (by decide) mh
  rw [at', BitVec.add_zero] at w0
  exact ⟨w0, StackOpenPs.word_in (o := 8) (by decide) mh, StackOpenPs.word_in (o := 16) (by decide) mh⟩

/-- The hints' block as at the cut. -/
theorem ArpAt.mbk (hpre : Pre K Kc D m) (hB : Body K m st) (h : ArpAt K m st X d1 d2) {q : BitVec 64} :
    MBk d2.dmem (psP m) q ↔ MBk st.data.dmem (psP m) q := by
  obtain ⟨w0, w8, -⟩ := h.mw hpre hB
  have hc : capAt d2.dmem (at' (psP m) 256) = capAt st.data.dmem (at' (psP m) 256) := by unfold capAt; rw [w0]
  have hp : ptrAt d2.dmem (at' (psP m) 256) = ptrAt st.data.dmem (at' (psP m) 256) := w8
  unfold MBk
  rw [hc, hp]

/-- The stream's block after the call: the cut's, or bytes that were not data memory. -/
theorem ArpAt.sbk2 (hB : Body K m st) (h : ArpAt K m st X d1 d2) {q : BitVec 64} (hq : SBk d2.dmem (psP m) q) :
    SBk st.data.dmem (psP m) q ∨ st.data.dmem.get? q = none := by
  have hold := h.post.2.2.2.2.1
  obtain ⟨hv, -⟩ := h.hdr hB
  unfold RoundPoly.Old at hold
  rw [hv] at hold
  unfold SBk InRange at hq
  have e : ptrAt d2.dmem (at' (psP m) 232) +
      BitVec.ofNat 64 (q - ptrAt d2.dmem (at' (psP m) 232)).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rcases hold _ (by rw [Nat.mul_comm]; exact hq) with a | a
  · rw [e] at a; exact .inl (h.sbk hB a)
  · rw [e] at a; exact .inr (h.nn a)

theorem ArpAt.mkS (hpre : Pre K Kc D m) (hB : Body K m st) (h : ArpAt K m st X d1 d2) {q : BitVec 64}
    (hq : MkBytes d2.dmem (psP m) q) : MkBytes st.data.dmem (psP m) q :=
  (mkBytes_congr' (h.mkK hpre hB) q).mp hq

/-- The transcript's vectors after the call. -/
theorem ArpAt.ok (hpre : Pre K Kc D m) (hB : Body K m st) (h : ArpAt K m st X d1 d2) : PSOk d2.dmem (psP m) := by
  obtain ⟨hv, -⟩ := h.hdr hB
  obtain ⟨w0, w8, w16⟩ := h.mw hpre hB
  have hs := h.post.2.1
  rw [hv] at hs
  have hM := hB.psOk.merkle
  refine ⟨hs, vec_keep' hM w0 w8 w16 (fun hc => ?_) (fun hc => ?_)⟩
  · obtain ⟨-, -, oM, -, -, -⟩ := hM.own hc
    have hin : MBk st.data.dmem (psP m) (ptrAt st.data.dmem (at' (psP m) 256)) := by
      have := StackOpenPs.inR (a := ptrAt st.data.dmem (at' (psP m) 256)) (o := 0)
        (n := 24 * capAt st.data.dmem (at' (psP m) 256)) (by omega)
      rwa [BitVec.add_zero] at this
    have hd := oM 0 (by omega)
    rw [BitVec.add_zero] at hd
    exact h.lv hpre hB _ hd fun hs' => (hB.sm _ hs').2 hin
  · obtain ⟨-, -, oM, -, -, -⟩ := hM.own hc
    exact mapped_ko (h.ko hB) oM fun i hi hs' => (hB.sm _ hs').2 (StackOpenPs.inR (by rw [Nat.mul_comm]; exact hi))

/-- The transcript's vectors' blocks after the call: the cut's, or bytes that were not data memory. -/
theorem ArpAt.new (hpre : Pre K Kc D m) (hB : Body K m st) (h : ArpAt K m st X d1 d2) :
    ∀ q, PsCap d2.dmem (psP m) q → PsCap st.data.dmem (psP m) q ∨ st.data.dmem.get? q = none := by
  rintro q (hq | hq)
  · rcases h.sbk2 hB hq with a | a
    · exact Or.inl (Or.inl a)
    · exact .inr a
  · exact Or.inl (Or.inr ((h.mbk hpre hB).mp hq))

theorem ArpAt.sm (hpre : Pre K Kc D m) (hB : Body K m st) (h : ArpAt K m st X d1 d2) :
    ∀ q, SBk d2.dmem (psP m) q → ¬MkBytes d2.dmem (psP m) q ∧ ¬MBk d2.dmem (psP m) q := fun q hq => by
  refine ⟨fun hm => ?_, fun hb => ?_⟩
  · have hm' := h.mkS hpre hB hm
    rcases h.sbk2 hB hq with a | a
    · exact (hB.sm q a).1 hm'
    · have := (hB.psD q (mk_ps hm')).1
      rw [a] at this; exact absurd this (by simp)
  · have hb' := (h.mbk hpre hB).mp hb
    rcases h.sbk2 hB hq with a | a
    · exact (hB.sm q a).2 hb'
    · have hc : capAt st.data.dmem (at' (psP m) 256) ≠ 0 := by
        intro h0; unfold MBk InRange at hb'; rw [h0] at hb'; omega
      obtain ⟨-, -, oM, -, -, -⟩ := hB.psOk.merkle.own hc
      have := mapped_in oM (by unfold MBk at hb'; rwa [Nat.mul_comm] at hb')
      rw [a] at this; exact absurd this (by simp)

/-- **What every cut keeps, at the return.** -/
theorem ArpAt.body (hpre : Pre K Kc D m) (hB : Body K m st) (h : ArpAt K m st X d1 d2) (pc : Int64) :
    Body K m ⟨d2, pc⟩ := by
  have hsv := h.post.2.2.2.2.2.2.2
  have hsp : rspOf d2 = G m := by
    rw [h.sp2, h.sp1]
    unfold R0
    rw [BitVec.add_assoc, show BitVec.ofNat 64 24 + 8#64 = 32#64 by decide, BitVec.sub_add_cancel]
  have hgw : word d2.dmem (psP m) = 0 := by
    rw [word_congr fun i hi => h.keep24 hpre hB _ (StackOpenPs.inR (by omega))]
    exact hB.gw
  have hn4 : (psOf d2.dmem (psP m)).t.n ≤ 4 := by
    have hT := h.post.1.2
    have hs : RoundPoly.selfOf d1 = psP m := h.di
    rw [hs] at hT
    show (word d2.dmem (psP m + BitVec.ofNat 64 224)).toNat ≤ 4
    rw [hT, BitVec.toNat_ofNat]
    exact Nat.le_trans (Nat.mod_le _ _) (ProverTr.observeAll_n h.pre.n4 _)
  exact tr_body hpre hB h.same (fun q hq => h.trx hpre hB hq) (h.ko hB) (h.lv hpre hB) (hsv.2.2.trans h.df1) hsp
    ((hsv.1 .rbp rfl).trans (h.bp1.trans hB.rbp)) (h.ok hpre hB) hgw hn4 (h.new hpre hB) (fun _ => h.mkS hpre hB)
    (h.sm hpre hB)

/-- **The owned blocks, at the return.** -/
theorem ArpAt.heap (hpre : Pre K Kc D m) (hB : Body K m st) (h : ArpAt K m st X d1 d2) {bs : List (BitVec 64 × Nat)}
    (hH : Heap K m st.data.dmem bs) : Heap K m d2.dmem bs :=
  tr_heap hH (h.ko hB) (h.lv hpre hB) (h.ok hpre hB) (h.new hpre hB) (fun _ => h.mkS hpre hB)

/-- **A frame word through the call.** -/
theorem ArpAt.word (hpre : Pre K Kc D m) (hB : Body K m st) (h : ArpAt K m st X d1 d2) {o : Nat}
    (ho : o + 8 ≤ 800) : word d2.dmem (fa m o) = word d1.dmem (fa m o) :=
  tr_word hpre hB h.post.2.2.2.2.2.2.1 (fun _ hq => h.fr hpre hB hq) ho

/-- **What the rounds keep, through the walk to the call and the call**, the walk's writes off the protected words. -/
theorem ArpAt.rounds (hpre : Pre K Kc D m) (hB : Body K m st) (h : ArpAt K m st X d1 d2)
    (hP : ∀ q, X q → ¬InP m q) {tp : BitVec 64} {ts : List Tab} {kj rows : Nat → Nat} {eqr chi : List V}
    (hR : InRounds K m tp st.data.dmem ts kj rows eqr chi) (h8 : ∀ i, 8 < rows i → 8 ∣ rows i) :
    InRounds K m tp d2.dmem ts kj rows eqr chi := by
  have hH := hR.hp
  refine inRounds_keepB hR h8 (fun o ho => ?_) (fun r hr => tr_keepB hpre hH h.same
    (fun q hq => h.trx hpre hB hq) hr) (fun r hr h0 => ?_) (h.heap hpre hB hH)
  · obtain ⟨r, hr, a, b⟩ := ho
    have := protR_le r hr
    exact (h.word hpre hB (by omega)).trans (prot_word hpre h.hf hP ⟨r, hr, a, b⟩)
  · have hd := (hH.map r hr).1 0 (Nat.pos_of_ne_zero h0)
    rw [BitVec.add_zero] at hd
    refine h.lv hpre hB _ hd fun hs => hH.pc r hr _ (Or.inl hs) ?_
    have := StackOpenPs.inR (a := r.1) (o := 0) (n := r.2) (Nat.pos_of_ne_zero h0)
    rwa [BitVec.add_zero] at this

/-- **The transcript after the call**: the entry's (the cut's) after the three coefficients `0`, `2`, `3` at `RSI`. -/
theorem ArpAt.ps (hpre : Pre K Kc D m) (hB : Body K m st) (h : ArpAt K m st X d1 d2) {x y z : V}
    (hn4 : RoundPoly.nOf d1 = 4) (heq : RoundPoly.eqOf d1 = 0)
    (he0 : RoundPoly.elemAt d1 0 = [FieldPowers.lo x, FieldPowers.hi x])
    (he2 : RoundPoly.elemAt d1 2 = [FieldPowers.lo y, FieldPowers.hi y])
    (he3 : RoundPoly.elemAt d1 3 = [FieldPowers.lo z, FieldPowers.hi z]) :
    psAt m d2.dmem = [x, y, z].foldl PS.send (psAt m st.data.dmem) := by
  have e1 : psOf d1.dmem (psP m) = psOf st.data.dmem (psP m) := ps_lo hB h.hf h.hX
  have hn : (ProverTr.tOf d1.dmem (psP m)).n ≤ 4 := by
    have := hB.n4
    rw [← e1] at this
    exact this
  have h24 : ∀ q, InRange (psP m) 24 q → d2.dmem.get? q = d1.dmem.get? q := fun q hq =>
    (h.keep24 hpre hB q hq).trans (h.h280 hB q (StackOpenPs.inR_shift (o := 0) (by rwa [BitVec.add_zero])
      (by decide))).symm
  have hmk : (psOf d2.dmem (psP m)).merkle = (psOf d1.dmem (psP m)).merkle := by
    rw [StackOpenHead.merkle_congr (h.mkK hpre hB), ← StackOpenHead.merkle_congr fun q hq =>
      h.hf q fun hx => hB.psSt q (mk_ps hq) (h.hX q hx)]
  unfold psAt
  rw [← e1]
  exact ConstraintsProvePolyKit.arp_ps h.di hn4 heq he0 he2 he3 h.post hn h24 hmk

end

end

end X86.Pilot.ConstraintsProveKit
