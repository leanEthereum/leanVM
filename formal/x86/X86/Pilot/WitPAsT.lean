module

public import X86.Pilot.WitPAsK

/-!
# `Witness::prove`'s `add_scalar` call: the transcript after it

`as_send`: the prover state's model after the call is the cut's with the value sent; `as_psok`: its vectors well
formed; `as_mks`: the hints apart; `as_fz`: `FsZ` again; `nps_as`: a block apart from the transcript at the cut and
data memory there stays apart.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' psOf PSOk PsBytes vecE esAt)
open X86.Pilot.StackOpenHead (MkBytes StBytes)
open X86.Pilot.ConstraintsProveCuts (SBk MBk PsCap)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_ps bd_gone aG stkR nb2 mapped_get none_of_kept)

@[expose] public section

/-- A byte of the prover state's first 24 or last 24 lies outside `add_scalar`'s writes. -/
theorem ps_out {p q : BitVec 64} (hn : NoWrap p 280) {o n : Nat} (ho : o + n ≤ 280) (h0 : 0 < n)
    (h : 256 ≤ o ∨ o + n ≤ 24) (hq : InRange (p + BitVec.ofNat 64 o) n q) :
    InRange p 280 q ∧ ¬InRange (p + BitVec.ofNat 64 24) 232 q := by
  unfold NoWrap at hn
  have eo : (p + BitVec.ofNat 64 o).toNat = p.toNat + o := toNat_add_ofNat _ _ (by omega)
  have e24 : (p + BitVec.ofNat 64 24).toNat = p.toNat + 24 := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [eo]; omega), eo] at hq
  refine ⟨by rw [inRange_iff (by omega)]; omega, fun hx => ?_⟩
  rw [inRange_iff (by rw [e24]; omega), e24] at hx
  omega

section
variable [XHostV] [AllocModel]

/-- The transcript's bytes at the call site are the cut's. -/
theorem as_ps1 {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {d2 : MachineData} (bd : Body K m st) (sep : ∃ dg, Sep K m dg st.data.dmem)
    (h : AsC m st st1 d2) :
    ∀ q, PsBytes st.data.dmem (psP m) q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
  h.cs.f1 q fun hx => hcPs hK hpre bd sep h.cs (o := 32) (n := 0) (w := stack + 384)
    ⟨by decide, by decide, by omega_only [hK]⟩ hq (.inl hx)

/-- A byte outside the stream's old block stays data memory. -/
theorem as_kept {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {d2 : MachineData} (h : AsC m st st1 d2) {q : BitVec 64} (hS : ¬SBk st.data.dmem (psP m) q)
    (hd : (st.data.dmem.get? q).isSome) : (d2.dmem.get? q).isSome := by
  obtain ⟨-, -, -, -, -, -, hsv⟩ := h.post
  exact hsv.2.1 q (fun hx => hS (as_old hK hpre h hx)) (h.cs.k1 q hd)

/-- **The prover state's model after the call**: the value sent. -/
theorem as_send {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {d2 : MachineData} (bd : Body K m st) (sep : ∃ dg, Sep K m dg st.data.dmem)
    (fz : FsZ m st.data.dmem)
    (h : AsC m st st1 d2) {x : V} (hlo : FieldPowers.lo x = reg st1.data .rsi)
    (hhi : FieldPowers.hi x = reg st1.data .rdx) :
    psOf d2.dmem (psP m) = (psOf st.data.dmem (psP m)).send x := by
  have hk1 := as_ps1 hK hpre bd sep h
  have e1 : psOf st1.data.dmem (psP m) = psOf st.data.dmem (psP m) := StackOpenPs.psOf_congr hk1
  have pn := hpre.psN
  have hps := StackOpenHead.addScalar_ps (m := st1.data) (m' := d2) (p := psP m) (x := x) h.rdi
    (by rw [e1]; exact fz.1) h.post hlo hhi (fun q hq => ?_) (fun q hq => ?_)
  · rw [hps, e1]
  · have h0 : InRange (psP m + BitVec.ofNat 64 0) 24 q := by rwa [BitVec.add_zero]
    obtain ⟨h1, h2⟩ := ps_out pn (by decide) (by decide) (.inr (by decide)) h0
    rw [as_ps hK hpre bd fz h h1 h2, hk1 q (.inl h1)]
  · have hm := (ConstraintsProvePs.mkBytes_congr hk1 q).mp hq
    rw [as_mk hK hpre sep fz h hm, hk1 q (SOCKit.mk_sub hm)]

/-- **The prover state's vectors** after the call. -/
theorem as_psok {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {d2 : MachineData} (bd : Body K m st) (fz : FsZ m st.data.dmem) (pok : PSOk st.data.dmem
    (psP m))
    (h : AsC m st st1 d2) : PSOk d2.dmem (psP m) := by
  obtain ⟨-, -, hvec, -, -, -, -⟩ := h.post
  rw [as_v h] at hvec
  have hz := fz.2.2.2.2
  have hM : ∀ q, InRange (ptrAt st.data.dmem (at' (psP m) 256)) (capAt st.data.dmem (at' (psP m) 256) * 24) q →
      ¬SBk st.data.dmem (psP m) q := fun q hq hs => (hz.1 q hs).2 (by unfold MBk; rwa [Nat.mul_comm])
  refine ⟨hvec, WitPChal.vec_keepR pok.merkle (fun q hq => ?_) (fun hc0 => ?_) fun hc0 i hi => ?_⟩
  · obtain ⟨h1, h2⟩ := ps_out hpre.psN (by decide) (by decide) (.inl (by decide)) hq
    exact as_ps hK hpre bd fz h h1 h2
  · obtain ⟨-, -, oM, -, -, -⟩ := pok.merkle.own hc0
    have hpos : 0 < capAt st.data.dmem (at' (psP m) 256) * 24 := Nat.mul_pos (Nat.pos_of_ne_zero hc0) (by decide)
    have hs := oM 0 hpos
    rw [BitVec.add_zero] at hs
    exact as_live hK hpre h hs (hM _ (inR_self hpos))
  · obtain ⟨-, -, oM, -, -, -⟩ := pok.merkle.own hc0
    exact as_kept hK hpre h (hM _ (StackOpenPs.inR hi)) (oM i hi)

/-- A byte of the new stream block that was data memory at the cut lay in the old block. -/
theorem as_newS {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {d2 : MachineData} (h : AsC m st st1 d2) {q : BitVec 64} (hs : SBk d2.dmem (psP m) q)
    (hd : (st.data.dmem.get? q).isSome) : SBk st.data.dmem (psP m) q := by
  unfold SBk at hs
  rw [Nat.mul_comm] at hs
  rcases as_new hK hpre h hs with h' | h'
  · exact h'
  · have := h.cs.k1 q hd
    rw [h'] at this
    exact absurd this (by decide)

/-- **The hints apart** after the call. -/
theorem as_mks {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {d2 : MachineData} (sep : ∃ dg, Sep K m dg st.data.dmem) (fz : FsZ m st.data.dmem)
    (pok : PSOk st.data.dmem (psP m)) (h : AsC m st st1 d2) : MkS m d2.dmem := by
  have hz := fz.2.2.2.2
  have hmk : ∀ q, MkBytes st.data.dmem (psP m) q → d2.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    as_mk hK hpre sep fz h hq
  have hk := Prove2BodyKit.mk_congr hmk
  have hb := mbk_congr (d := st.data.dmem) (d' := d2.dmem) (p := psP m) fun q hq => hmk q (.inl hq)
  have hmd : ∀ q, MkBytes st.data.dmem (psP m) q → (st.data.dmem.get? q).isSome := fun q hq => by
    obtain ⟨dg, hs⟩ := sep
    have hg : MkBytes dg (psP m) q ∨ StBytes dg (psP m) q :=
      .inl ((Prove2BodyKit.mk_congr (fun q h => (hs q (.inl h)).1) q).mp hq)
    obtain ⟨e, s1, -⟩ := hs q hg
    rw [e]; exact s1
  refine ⟨fun q hs => ⟨fun hx => ?_, fun hx => ?_⟩, fun q hx => hz.2 q ((hk q).mp hx)⟩
  · have hm := (hk q).mp hx
    exact (hz.1 q (as_newS hK hpre h hs (hmd q hm))).1 hm
  · have hm := (hb q).mp hx
    exact (hz.1 q (as_newS hK hpre h hs (WitPHead.cap_some pok (.inr hm)))).2 hm

/-- **The stream's block** after the call: the call's or the entry's. -/
theorem as_sfr {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {d2 : MachineData} (bd : Body K m st) (fz : FsZ m st.data.dmem) (h : AsC m st st1 d2) :
    SFr m d2.dmem := fun hc i hi => by
  rcases as_new hK hpre h (StackOpenPs.inR hi) with h' | h'
  · exact sbk_sfr fz.2.2.1 h'
  · exact bd_gone bd (none_of_kept h.cs.k1 h')

/-- **`FsZ`** after the call. -/
theorem as_fz {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {d2 : MachineData} (bd : Body K m st) (sep : ∃ dg, Sep K m dg st.data.dmem)
    (fz : FsZ m st.data.dmem)
    (pok : PSOk st.data.dmem (psP m)) (h : AsC m st st1 d2) {x : V}
    (hps : psOf d2.dmem (psP m) = (psOf st.data.dmem (psP m)).send x) : FsZ m d2.dmem := by
  refine fz_send fz hps (as_sfr hK hpre bd fz h) ((word_congr fun i hi => ?_).trans fz.2.2.2.1)
    (as_mks hK hpre sep fz pok h)
  obtain ⟨h1, h2⟩ := ps_out hpre.psN (o := i) (n := 1) (by omega) (by decide) (.inr (by omega))
    (by have := StackOpenPs.inR (a := psP m + BitVec.ofNat 64 i) (o := 0) (n := 1) (by decide)
        rwa [BitVec.add_zero] at this)
  exact as_ps hK hpre bd fz h h1 h2

/-- **A block apart from the transcript**, data memory at the cut, stays apart after the call. -/
theorem nps_as {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {d2 : MachineData} (sep : ∃ dg, Sep K m dg st.data.dmem) (fz : FsZ m st.data.dmem)
    (h : AsC m st st1 d2) {p : BitVec 64} {n : Nat} (hn : NPs m st.data.dmem p n)
    (hd : ∀ i < n, (st.data.dmem.get? (p + BitVec.ofNat 64 i)).isSome) : NPs m d2.dmem p n := by
  have hmk : ∀ q, MkBytes st.data.dmem (psP m) q → d2.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    as_mk hK hpre sep fz h hq
  have hk := Prove2BodyKit.mk_congr hmk
  have hb := mbk_congr (d := st.data.dmem) (d' := d2.dmem) (p := psP m) fun q hq => hmk q (.inl hq)
  obtain ⟨-, -, hvec, -, -, -, -⟩ := h.post
  rw [as_v h] at hvec
  intro i hi
  have hnew : ¬SBk d2.dmem (psP m) (p + BitVec.ofNat 64 i) := fun hs =>
    (hn i hi).2 (.inl (as_newS hK hpre h hs (hd i hi)))
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rcases ps_cases hx with h1 | h1 | h1
    · exact (hn i hi).1 (.inl h1)
    · unfold StBytes at h1
      rcases h1 with h1 | h1
      · exact (hn i hi).1 (.inl (StackOpenPs.inR_shift (o := 232) h1 (by decide)))
      refine hnew ?_
      have hle := hvec.le
      unfold SBk
      unfold InRange at h1 ⊢
      have := Nat.mul_le_mul_left 16 hle
      omega
    · exact (hn i hi).1 (SOCKit.mk_sub ((hk _).mp h1))
  · rcases hx with h1 | h1
    · exact hnew h1
    · exact (hn i hi).2 (.inr ((hb _).mp h1))

end

end

end X86.Pilot.WitPHead
