module

public import X86.Pilot.WitPSvPre
public import X86.Pilot.WitPNps
public import X86.Pilot.SVzStep

/-!
# `Witness::prove`'s `sample_vec` calls: back from the callee

From a call site (`SvAt`) and `sample_vec`'s postcondition: what every cut keeps (`Body`), the stream and hints
apart (`Sep`), the run of `Mv.sampleN n` from the cut's state, the vector at the result slot (its elements the
challenges, its block fresh), the frame words outside the slot, the fresh bytes and the registry's entries at data
bytes kept, the stream's and hints' bytes kept, the new block apart from the transcript, the tag's word zero
(`SvOut`, `svPost`).
-/

namespace X86.Pilot.WitPChal

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPSmp
open X86.Pilot.StackOpenDefs (at' vecE psOf PSOk)
open X86.Pilot.StackOpenModel (Runs Mv)
open X86.Pilot.SampleVecModel (fsOf)
open X86.Pilot.StackOpenHead (StBytes MkBytes)
open X86.Pilot.WitPHead (NPs vb nps_fresh nps_sm)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **Back from `sample_vec`.** -/
structure SvOut (K : Nat) (m : MachineData) (o n : Nat) (st st1 st2 : MachineState) : Prop where
  bd : Body K m st2
  sep : ∃ dg, Sep K m dg st2.data.dmem
  run : Runs (Mv.sampleN n) (psOf st.data.dmem (psP m)) (chals (fsOf st1.data.dmem (psP m)) n)
    (psOf st2.data.dmem (psP m))
  psok : PSOk st2.data.dmem (psP m)
  vec : VecAt st2.data.dmem (G m + BitVec.ofNat 64 o) 16
  els : vecE st2.data.dmem (G m + BitVec.ofNat 64 o) = chals (fsOf st1.data.dmem (psP m)) n
  fresh : FreshV m st2.data.dmem (G m + BitVec.ofNat 64 o)
  kw : ∀ o', 32 ≤ o' → o' + 8 ≤ 87936 → (o' + 8 ≤ o ∨ o + 24 ≤ o') →
    word st2.data.dmem (G m + BitVec.ofNat 64 o') = word st1.data.dmem (G m + BitVec.ofNat 64 o')
  kf : ∀ q, (st1.data.dmem.get? q).isSome → (m.dmem.get? q = none ∨ PsBlocks m q) → ¬InRange base size q →
    st2.data.dmem.get? q = st1.data.dmem.get? q
  lv : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q
  k12 : Kept st1.data.dmem st2.data.dmem
  hdr : ∀ i, 232 ≤ i → i < 256 →
    st2.data.dmem.get? (psP m + BitVec.ofNat 64 i) = st.data.dmem.get? (psP m + BitVec.ofNat 64 i)
  sk : ∀ q, (StBytes st.data.dmem (psP m) q ∨ MkBytes st.data.dmem (psP m) q) →
    st2.data.dmem.get? q = st.data.dmem.get? q
  nps : NPs m st2.data.dmem (vb st2.data.dmem (G m + BitVec.ofNat 64 o)).1
    (vb st2.data.dmem (G m + BitVec.ofNat 64 o)).2
  tg : n ≠ 0 → word st2.data.dmem (psP m) = 0

omit [XHostV] in
/-- The registry's entries at data bytes through `sample_vec`. -/
theorem sv_lv {st1 st2 : MachineState} (hq : SampleVec.Post st1.data st2.data) :
    ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q := by
  obtain ⟨-, -, -, hz0, hnz, -, -⟩ := hq
  intro q hq1
  rcases Nat.eq_zero_or_pos (SampleVec.nOf st1.data) with hz | hz
  · exact (hz0 hz).2 q
  · obtain ⟨-, -, ⟨-, fz, -, -⟩, -, hAd⟩ := hnz (by omega)
    refine hAd.2 q fun he => ?_
    subst he
    have := fz 0 (by omega)
    rw [BitVec.add_zero] at this
    rw [this] at hq1
    exact absurd hq1 (by decide)

/-- The walk to a call site keeps the registry. -/
theorem svWalkLive {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {o L n : Nat} (h : SvAt K m o L n st st1) :
    ∀ q, live st1.data.dmem q = live st.data.dmem q := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have gA := (stackPart hpre (b := G m) (n := 87936) (by omega) (by omega)).2.2
  unfold Apart at gA
  have bn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at bn
  have hL := h.L1
  have ho := h.o2
  have e24 : (G m + BitVec.ofNat 64 24).toNat = (G m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  refine live_eq h.f1 fun i hi hx => ?_
  rw [inRange_iff (by rw [e24]; omega), e24, toNat_add_ofNat _ _ (by omega)] at hx
  omega

/-- **What every cut keeps**, back from `sample_vec`. -/
theorem svBody {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} (bd : Body K m st) {o L n : Nat} (h : SvAt K m o L n st st1)
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64) (hq : SampleVec.Post st1.data st2.data)
    (hcf2 : CallFrame st.data (PB m) (svWs m) st2.data) : Body K m st2 := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have hk12 : Kept st1.data.dmem st2.data.dmem := hq.2.2.2.2.2.2.2.1
  have hf12 := h.f1.trans (svX_frame h hq)
  have cls := svX_cls hK hpre h
  have toWr : ∀ q, (InRange (G m + BitVec.ofNat 64 24) L q ∨ SvX m o st1.data q) → Wr K m q := fun q hx => by
    rcases cls q hx with h' | h' | h' | h'
    · exact .inr (.inr (.inl h'))
    · exact .inr (.inr (.inr (.inl h')))
    · exact .inr (.inl (by unfold InRange at h' ⊢; omega))
    · rcases bd_gone bd (none_of_kept h.k1 h') with h'' | h''
      · exact .inr (.inr (.inr (.inr (.inl h''))))
      · exact .inr (.inr (.inr (.inr (.inr h''))))
  have hlv1 := svWalkLive hK hpre h
  refine ⟨?_, cfo_then bd.cf hcf2, (bd.fr.trans hf12).mono fun q hx => hx.elim id (toWr q), fun q hq1 hb => ?_⟩
  · rw [hsp2, h.sp, BitVec.add_assoc, show BitVec.ofNat 64 24 + 8#64 = BitVec.ofNat 64 32 by decide]
    exact below_add (B m) 32
  · rw [sv_lv hq q (h.k1 q (bd.cf.kept q hb hq1)), hlv1 q]
    exact bd.lv q hq1 hb

/-- **The transcript back from `sample_vec`**: `Sep`, the run of `Mv.sampleN n` from the cut's state, the state's
vectors. -/
theorem svTr {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} (bd : Body K m st) (sep : ∃ dg, Sep K m dg st.data.dmem)
    (pok : PSOk st.data.dmem (psP m)) {o L n : Nat} (h : SvAt K m o L n st st1)
    (hq : SampleVec.Post st1.data st2.data) :
    (∃ dg, Sep K m dg st2.data.dmem) ∧
      Runs (Mv.sampleN n) (psOf st.data.dmem (psP m)) (chals (fsOf st1.data.dmem (psP m)) n)
        (psOf st2.data.dmem (psP m)) ∧ PSOk st2.data.dmem (psP m) ∧
      (∀ i, 232 ≤ i → i < 256 →
        st2.data.dmem.get? (psP m + BitVec.ofNat 64 i) = st.data.dmem.get? (psP m + BitVec.ofNat 64 i)) ∧
      ∀ q, (StBytes st.data.dmem (psP m) q ∨ MkBytes st.data.dmem (psP m) q) →
        st2.data.dmem.get? q = st.data.dmem.get? q := by
  have gm := geo hpre (by omega)
  have hs1 := gm.s1
  have hs2 := gm.s2
  have h0 := gm.h0
  have h8 := gm.h8
  have hk12 : Kept st1.data.dmem st2.data.dmem := hq.2.2.2.2.2.2.2.1
  have hf12 := h.f1.trans (svX_frame h hq)
  have cls := svX_cls hK hpre h
  have psS := hpre.psS
  have psN := hpre.psN
  unfold Apart at psS
  unfold NoWrap at psN
  rw [hs1, hs2] at psS
  have bn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at bn
  have psG := hpre.psG
  unfold Apart at psG
  obtain ⟨dg, hdg⟩ := sep
  have stk : ∀ q, InRange (G m + BitVec.ofNat 64 24) L q →
      InRange (Stack K m).1 (Stack K m).2 q ∨ InRange base size q ∨ InRange (psP m) 232 q ∨
        st.data.dmem.get? q = none := fun q hx => by
    rcases cls q (.inl hx) with h' | h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl h'))
    · exact .inr (.inr (.inr (none_of_kept h.k1 h')))
  have sep1 := Sep.keep hdg h.f1 stk
  have sep2 := Sep.keep hdg hf12 fun q hx => by
    rcases cls q hx with h' | h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl h'))
    · exact .inr (.inr (.inr (none_of_kept h.k1 h')))
  -- the state's bytes from 232 to 280 kept
  have hps : ∀ q, InRange (psP m) 280 q → ¬InRange (psP m) 232 q →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq1 hq2 => hf12 q fun hx => by
    rcases cls q hx with h' | h' | h' | h'
    · rw [inRange_iff (by omega)] at hq1
      rw [inRange_iff (by rw [hs1, hs2]; omega), hs1, hs2] at h'
      omega
    · rw [inRange_iff (by omega)] at hq1
      rw [inRange_iff base_nw] at h'
      omega
    · exact hq2 h'
    · have := mapped_get ((bd_ps hpre bd).of_kept h.k1) hq1
      rw [h'] at this
      exact absurd this (by decide)
  -- the state's first 232 bytes through the walk
  have h232 : ∀ q, InRange (psP m) 232 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq1 =>
    h.f1 q fun hx => by
      have hg := gm.g
      have a1 := gm.al1
      have a2 := gm.al2
      have hL := h.L1
      have ho := h.o2
      have e24 : (G m + BitVec.ofNat 64 24).toNat = (G m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff (by rw [e24]; omega), e24] at hx
      rw [inRange_iff (by omega)] at hq1
      omega
  have e1 : psOf st1.data.dmem (psP m) = psOf st.data.dmem (psP m) :=
    StackOpenHead.psOf_eq h232 ((Sep.stream sep1).trans (Sep.stream hdg).symm)
      ((Sep.merkle sep1).trans (Sep.merkle hdg).symm)
  have hr := sampleVec_runs h.si hq ((Sep.stream sep2).trans (Sep.stream sep1).symm)
    ((Sep.merkle sep2).trans (Sep.merkle sep1).symm)
  rw [e1, h.dx] at hr
  refine ⟨⟨dg, sep2⟩, hr, StackOpenHead.psOk_keep2 pok (fun q hq1 => ?_) (h.k1.trans hk12) fun q hq1 => ?_,
    fun i h1 h2 => hps _ (StackOpenPs.inR (by omega)) (notIn_ge h1 (by omega)), fun q hx => ?_⟩
  · have hpn : (psP m).toNat + 280 ≤ 2 ^ 64 := psN
    unfold at' at hq1
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hq1
    refine hps q ?_ ?_
    · rw [inRange_iff (by omega)]; omega
    · rw [inRange_iff (by omega)]; omega
  · rw [sv_lv hq q (h.k1 q hq1), svWalkLive hK hpre h q]
  · have hg : MkBytes dg (psP m) q ∨ StBytes dg (psP m) q := hx.elim
      (fun h2 => .inr ((Prove2BodyKit.st_congr (fun q h => (hdg q (.inr h)).1) q).mp h2))
      (fun h2 => .inl ((Prove2BodyKit.mk_congr (fun q h => (hdg q (.inl h)).1) q).mp h2))
    exact (sep2 q hg).1.trans (hdg q hg).1.symm

/-- **The vector back from `sample_vec`**: its elements the challenges, its block fresh. -/
theorem svVec {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} (bd : Body K m st) {o L n : Nat} (h : SvAt K m o L n st st1)
    (hq : SampleVec.Post st1.data st2.data) :
    VecAt st2.data.dmem (G m + BitVec.ofNat 64 o) 16 ∧
      vecE st2.data.dmem (G m + BitVec.ofNat 64 o) = chals (fsOf st1.data.dmem (psP m)) n ∧
      FreshV m st2.data.dmem (G m + BitVec.ofNat 64 o) := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have ho := h.o2
  have hn5 := h.n5
  have eo : (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := toNat_add_ofNat _ _ (by omega)
  obtain ⟨oM, -, -⟩ := bd_stk hpre (by omega) bd (b := G m + BitVec.ofNat 64 o) (n := 24) (by rw [eo]; omega)
    (by rw [eo]; omega)
  have hel := sampleVec_elems hq
  obtain ⟨hw0, hw16, -, -, hnz, -, -⟩ := hq
  rw [h.di] at hw0 hw16 hel
  rw [h.si, h.dx] at hel
  have hcap : capAt st2.data.dmem (G m + BitVec.ofNat 64 o) = n := by
    unfold capAt; rw [hw0]; exact h.dx
  have hlen : lenAt st2.data.dmem (G m + BitVec.ofNat 64 o) = n := by
    unfold lenAt; rw [hw16]; exact h.dx
  have hptr : ptrAt st2.data.dmem (G m + BitVec.ofNat 64 o) = SampleVec.blk st1.data st2.data := by
    unfold ptrAt SampleVec.blk; rw [h.di]
  refine ⟨⟨by rw [hcap, hlen]; exact Nat.le_refl _, by rw [hcap]; omega, fun hc => ?_⟩, hel, fun hc i hi => ?_⟩
  · rw [hcap] at hc ⊢
    rw [hptr]
    obtain ⟨b0, -, ⟨fN, fz, fM, fG⟩, -, hAd⟩ := hnz (by rw [h.dx]; exact hc)
    rw [h.dx] at fN fz fM fG hAd
    rw [Nat.mul_comm] at fN fz fM fG hAd
    refine ⟨b0, hAd.1, fM, fN, fG, apart_fresh fN fz (oM.of_kept h.k1) (by omega) (by decide)⟩
  · rw [hcap] at hc hi
    rw [hptr]
    obtain ⟨-, -, ⟨-, fz, -, -⟩, -, -⟩ := hnz (by rw [h.dx]; exact hc)
    exact bd_gone bd (none_of_kept h.k1 (fz i (by rw [h.dx]; omega)))

/-- **What `sample_vec` keeps**: the frame words above the call outside the result slot, the bytes that were not
data memory at the entry. -/
theorem svKeep {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} (bd : Body K m st) {o L n : Nat} (h : SvAt K m o L n st st1)
    (hq : SampleVec.Post st1.data st2.data) :
    (∀ o', 32 ≤ o' → o' + 8 ≤ 87936 → (o' + 8 ≤ o ∨ o + 24 ≤ o') →
      word st2.data.dmem (G m + BitVec.ofNat 64 o') = word st1.data.dmem (G m + BitVec.ofNat 64 o')) ∧
    (∀ q, (st1.data.dmem.get? q).isSome → (m.dmem.get? q = none ∨ PsBlocks m q) → ¬InRange base size q →
      st2.data.dmem.get? q = st1.data.dmem.get? q) := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have hs1 := gm.s1
  have hs2 := gm.s2
  have ho := h.o2
  obtain ⟨hWR, hT⟩ := sv_nums hK hpre h
  have hf2 := svX_frame h hq
  have eo : (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := toNat_add_ofNat _ _ (by omega)
  obtain ⟨gM, -, gA⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  refine ⟨fun o' h1 h2 h3 => hf2.word fun j hj hx => ?_, fun q hq1 hm hb => hf2 q fun hx => ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    have eo' : (G m + BitVec.ofNat 64 (o' + j)).toNat = (G m).toNat + (o' + j) := toNat_add_ofNat _ _ (by omega)
    rcases hx with h' | h' | h' | h' | h' | h'
    · rw [inRange_iff (by rw [eo]; omega), eo, eo'] at h'
      omega
    · have := (gM.of_kept h.k1) (o' + j) (by omega)
      rw [h'] at this
      exact absurd this (by decide)
    · rw [inRange_iff base_nw, eo'] at h'
      unfold Apart at gA
      omega
    · rw [inRange_iff (by omega), hWR, eo'] at h'
      omega
    · rw [inRange_iff (by omega), hT, eo'] at h'
      omega
    · have psS := hpre.psS
      have psN := hpre.psN
      unfold Apart at psS
      unfold NoWrap at psN
      rw [hs1, hs2] at psS
      rw [inRange_iff (by omega), eo'] at h'
      omega
  · have sM := (stackPart hpre (b := (Stack K m).1) (n := (Stack K m).2) (by omega) (by omega)).1
    have noS : InRange (Stack K m).1 (Stack K m).2 q → False := fun hs => hm.elim
      (fun h' => by have := mapped_get sM hs; rw [h'] at this; exact absurd this (by decide))
      (hpre.stkB q hs)
    rcases hx with h' | h' | h' | h' | h' | h'
    · exact noS (stack_in hpre (by omega) (by rw [eo]; omega) (by rw [eo]; omega) h')
    · rw [h'] at hq1; exact absurd hq1 (by decide)
    · exact hb h'
    · exact noS (stack_in hpre (by omega) (by rw [hWR]; omega) (by rw [hWR]; omega) h')
    · exact noS (stack_in hpre (by omega) (by rw [hT]; omega) (by rw [hT]; omega) h')
    · have hp : InRange (psP m) 280 q := Nat.lt_of_lt_of_le h' (by decide)
      exact hm.elim (fun h0 => by have := mapped_get hpre.psM hp; rw [h0] at this; exact absurd this (by decide))
        (hpre.psB q hp)

/-- **The new block apart from the transcript** back from `sample_vec`. -/
theorem svNps {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} (bd : Body K m st) (sep : ∃ dg, Sep K m dg st.data.dmem)
    (pok : PSOk st.data.dmem (psP m)) {o L n : Nat} (h : SvAt K m o L n st st1)
    (hq : SampleVec.Post st1.data st2.data)
    (sk : ∀ q, (StBytes st.data.dmem (psP m) q ∨ MkBytes st.data.dmem (psP m) q) →
      st2.data.dmem.get? q = st.data.dmem.get? q) :
    NPs m st2.data.dmem (vb st2.data.dmem (G m + BitVec.ofNat 64 o)).1
      (vb st2.data.dmem (G m + BitVec.ofNat 64 o)).2 := by
  obtain ⟨hw0, -, -, -, hnz, -, -⟩ := hq
  rw [h.di] at hw0
  have hcap : capAt st2.data.dmem (G m + BitVec.ofNat 64 o) = n := by
    unfold capAt; rw [hw0]; exact h.dx
  have hptr : ptrAt st2.data.dmem (G m + BitVec.ofNat 64 o) = SampleVec.blk st1.data st2.data := by
    unfold ptrAt SampleVec.blk; rw [h.di]
  show NPs m st2.data.dmem (ptrAt st2.data.dmem _) (capAt st2.data.dmem _ * 16)
  rw [hcap, hptr]
  rcases Nat.eq_zero_or_pos n with hz | hz
  · intro i hi
    rw [hz] at hi
    exact absurd hi (Nat.not_lt_zero _)
  · obtain ⟨-, -, ⟨-, fz, -, -⟩, -, -⟩ := hnz (by rw [h.dx]; omega)
    exact nps_sm sk (nps_fresh hpre bd sep pok h.k1 fun i hi => fz i (by rw [h.dx]; omega))

/-- **Back from `sample_vec`.** -/
theorem svPost {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} (bd : Body K m st) (sep : ∃ dg, Sep K m dg st.data.dmem)
    (pok : PSOk st.data.dmem (psP m)) {o L n : Nat} (h : SvAt K m o L n st st1)
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64) (hqz : SVz.PostZ st1.data st2.data)
    (hcf2 : CallFrame st.data (PB m) (svWs m) st2.data) : SvOut K m o n st st1 st2 := by
  have hq := hqz.1
  obtain ⟨s1, s2, s3, s4, s5⟩ := svTr hK hpre bd sep pok h hq
  obtain ⟨v1, v2, v3⟩ := svVec hK hpre bd h hq
  obtain ⟨k1, k2⟩ := svKeep hK hpre bd h hq
  refine ⟨svBody hK hpre bd h hsp2 hq hcf2, s1, s2, s3, v1, v2, v3, k1, k2, sv_lv hq, hq.2.2.2.2.2.2.2.1, s4, s5,
    svNps hpre bd sep pok h hq s5, fun hn => ?_⟩
  have := hqz.2 (by rw [h.dx]; exact hn)
  rwa [h.si] at this

/-- **A call of `sample_vec`** from its call site, by its contract. -/
theorem svCall {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K)
    (hsv : Spec (Labels.label svL) SampleVec.Pre SVz.PostZ) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} (bd : Body K m st) (sep : ∃ dg, Sep K m dg st.data.dmem)
    (pok : PSOk st.data.dmem (psP m)) {o L n i : Nat} (h : SvAt K m o L n st st1) {env : Env}
    (hpc1 : Stop.Ok env k st1 (.call svL i)) {Q : MachineState → Prop}
    (cont : ∀ st2, st2.pc = Host.addrOf (k + i) → SvOut K m o n st st1 st2 →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) → Eventually stepX Q st2) :
    Eventually stepX Q st1 :=
  CallFrame.step (svCf hK hpre bd h) hpc1 hsv (svPre hK hpre bd h) (X := SvX m o st1.data)
    (fun _ hq => ⟨svX_frame h hq.1, hq.1.2.2.2.2.2.2⟩) (svX_ws hK hpre bd h)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => cont st2 hpc2 (svPost hK hpre bd sep pok h hsp2 hq hcf2) hcs2

end

end

end X86.Pilot.WitPChal
