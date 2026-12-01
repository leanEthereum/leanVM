module

public import X86.Pilot.WitPGrNPost

/-!
# `Witness::prove`'s grind at nonzero bits: the transcript after the push

The hints kept from the entry (`mkN`); the stream and hints apart over the memory after the push (`sepN`); the
grind's run (`runN`); the state's vectors (`pokN`); the frame words above the call (`hwN`).
-/

namespace X86.Pilot.WitPChal

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' PsBytes psOf PSOk)
open X86.Pilot.StackOpenHead (MkBytes StBytes)
open X86.Pilot.StackOpenModel (Runs Mv)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The hints**, from the entry to the grind's return. -/
theorem mkN {C : Callees} {R : Rep C} {K k KG : Nat} (hKG : KG + 64 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st2 : MachineState} (a : At73 k m st) (hq : GrindN.Post KG st.data st2.data) :
    ∀ q, MkBytes m.dmem (psP m) q → st2.data.dmem.get? q = m.dmem.get? q := by
  have hK : 32 ≤ K := by omega
  intro q h
  obtain ⟨i1, i2, i3⟩ := hpre.psR q (mk_ps h)
  refine f2N hpre hK a hq q fun hx => ?_
  rcases hx with hx | hx | hx | hx | hx | hx
  · exact i2 hx
  · rw [show AddScalar.selfOf st.data = psP m from a.rdi] at hx
    exact (hpre.mkA q h).1 hx
  · exact (hpre.mkA q h).2 (blkS hpre hK a hx)
  · exact i3 hx
  · exact i2 (winS hpre hKG a hx)
  · have := a.cf.kept q i1
    rw [hx] at this
    exact absurd this (by decide)

/-- **The stream and hints apart** over the memory after the push. -/
theorem sepN {C : Callees} {R : Rep C} {K k KG : Nat} (hKG : KG + 64 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st2 : MachineState} (a : At73 k m st) (hq : GrindN.Post KG st.data st2.data) (bd2 : Body K m st2) :
    ∃ dg, Sep K m dg st2.data.dmem := by
  have hK : 32 ≤ K := by omega
  have hk := a.cf.kept
  obtain ⟨sM, sN, -⟩ := stkR hpre hK
  have hmk := mkN hKG hpre a hq
  obtain ⟨hvec, -⟩ := capN hpre hK a hq
  refine ⟨st2.data.dmem, fun q hq' => ?_⟩
  rcases hq' with hq' | hq' | hq'
  · have hm := (LeafBalancePsKit.mk_congr hmk q).mp hq'
    obtain ⟨i1, i2, i3⟩ := hpre.psR q (mk_ps hm)
    exact ⟨rfl, by rw [hmk q hm]; exact i1, i2, i3,
      fun h => (hpre.mkA q hm).1 (Nat.lt_of_lt_of_le h (by decide))⟩
  · have hp : InRange (psP m) 280 q := StackOpenPs.inR_shift hq' (by decide)
    exact ⟨rfl, mapped_get (bd_ps hpre bd2) hp, nb2 hpre.psS hpre.psN sN hp, nb2 hpre.psG hpre.psN base_nw hp,
      hdr_lo hpre.psN (by decide) (by decide) hq'⟩
  · have hin : InRange (ptrAt st2.data.dmem (at' (psP m) 232)) (capAt st2.data.dmem (at' (psP m) 232) * 16) q :=
      Nat.lt_of_lt_of_le hq' (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right 16 hvec.le)
    have hc0 : capAt st2.data.dmem (at' (psP m) 232) ≠ 0 := fun h0 => by
      rw [h0] at hin; unfold InRange at hin; omega
    obtain ⟨-, -, oM, oN, oG, -⟩ := hvec.own hc0
    have hnew := newB hpre hK a hq (by rw [v73 a]; exact hin)
    refine ⟨rfl, mapped_get oM hin, fun hs => ?_, nb2 oG oN base_nw hin, fun hp => ?_⟩
    · rcases hnew with h | h
      · exact hpre.stkB q hs (sbPs h)
      · have := mapped_get (sM.of_kept hk) hs
        rw [h] at this
        exact absurd this (by decide)
    · have hp' : InRange (psP m) 280 q := Nat.lt_of_lt_of_le hp (by decide)
      rcases hnew with h | h
      · exact hpre.psB q hp' (sbPs h)
      · have := mapped_get (hpre.psM.of_kept hk) hp'
        rw [h] at this
        exact absurd this (by decide)

/-- **The hints apart** after the push: the new block the entry's stream block or not data memory at the call. -/
theorem mksN {C : Callees} {R : Rep C} {K k KG : Nat} (hKG : KG + 64 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st2 : MachineState} (a : At73 k m st) (hq : GrindN.Post KG st.data st2.data) : MkS m st2.data.dmem := by
  have hK : 32 ≤ K := by omega
  have hmk := mkN hKG hpre a hq
  have hk := LeafBalancePsKit.mk_congr hmk
  have hb := mbk_congr (d := m.dmem) (d' := st2.data.dmem) (p := psP m) fun q hq => hmk q (.inl hq)
  refine ⟨fun q hs => ⟨fun hx => ?_, fun hx => ?_⟩, fun q hx => (hpre.mkA q ((hk q).mp hx)).1⟩
  · have hm := (hk q).mp hx
    rcases newB hpre hK a hq (by rw [v73 a]; unfold ConstraintsProveCuts.SBk at hs; rwa [Nat.mul_comm] at hs)
      with h | h
    · exact (hpre.mkA q hm).2 h
    · have := a.cf.kept q (hpre.psR q (mk_ps hm)).1
      rw [h] at this
      exact absurd this (by decide)
  · have hm := (hb q).mp hx
    rcases newB hpre hK a hq (by rw [v73 a]; unfold ConstraintsProveCuts.SBk at hs; rwa [Nat.mul_comm] at hs)
      with h | h
    · exact ((mks_entry hpre).1 q (by unfold ConstraintsProveCuts.SBk; rwa [Nat.mul_comm])).2 hm
    · have hm' := hm
      unfold ConstraintsProveCuts.MBk at hm'
      have c2 : capAt m.dmem (at' (psP m) 256) ≠ 0 := fun h0 => by rw [h0] at hm'; unfold InRange at hm'; omega
      obtain ⟨-, -, oM, -, -, -⟩ := hpre.psOk.merkle.own c2
      have := a.cf.kept q (mapped_get oM (by rwa [Nat.mul_comm] at hm'))
      rw [h] at this
      exact absurd this (by decide)

/-- **The grind's run** from the entry's state. -/
theorem runN {C : Callees} {R : Rep C} {K k KG : Nat} (hKG : KG + 64 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st2 : MachineState} (a : At73 k m st) (hb : Prove2Model.grindBits ((shapeOf m).segLog + laneBits) = 1)
    (hq : GrindN.Post KG st.data st2.data) (bd2 : Body K m st2) :
    Runs (Mv.grindE (Prove2Model.grindBits ((shapeOf m).segLog + laneBits))) (psOf m.dmem (psP m)) ()
      (psOf st2.data.dmem (psP m)) := by
  have hK : 32 ≤ K := by omega
  have hk := a.cf.kept
  have hsel : AddScalar.selfOf st.data = psP m := a.rdi
  have h1 : ∀ q, MkBytes m.dmem (psP m) q → st.data.dmem.get? q = m.dmem.get? q := fun q h =>
    a73_same hpre hK a q (hpre.psR q (mk_ps h)).2.1
  have hmk2 := mkN hKG hpre a hq
  have hmk : ∀ q, MkBytes st.data.dmem (psP m) q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q h => by
    have hm := (LeafBalancePsKit.mk_congr h1 q).mp h
    rw [hmk2 q hm, h1 q hm]
  have hm8 : Mapped st2.data.dmem (psP m) 8 := (bd_ps hpre bd2).mono (by decide)
  have hm8' : Mapped st.data.dmem (psP m) 8 := (hpre.psM.mono (by decide)).of_kept hk
  have hw0 : word st.data.dmem (psP m) = 0 := by
    have := StackOpenPs.word_in (a := psP m) (o := 0) (by decide) (ps73 hpre hK a)
    simp only [at', BitVec.add_zero] at this
    rw [this]
    exact hpre.ground
  have hbits : GrindN.bitsOf st.data = Prove2Model.grindBits ((shapeOf m).segLog + laneBits) := by
    unfold GrindN.bitsOf; rw [a.bits]
  have hrun := StackOpenHead.grind_runs hsel hm8 hq hmk (by rw [hbits, hb]; decide) (by rw [hbits, hb]; decide)
    (StackOpenHead.ground_none hm8' hw0)
  rw [hbits, psd73 hpre hK a] at hrun
  exact hrun

/-- **The state's vectors** after the push. -/
theorem pokN {C : Callees} {R : Rep C} {K k KG : Nat} (hKG : KG + 64 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st2 : MachineState} (a : At73 k m st) (hq : GrindN.Post KG st.data st2.data)
    (hcf2 : CallFrameOut m (PB m) (svWs m) (InRange (AddScalar.ptrM st.data) (AddScalar.blkM st.data)) st2.data) :
    PSOk st2.data.dmem (psP m) := by
  have hK : 32 ≤ K := by omega
  have hk := a.cf.kept
  obtain ⟨-, sN, -⟩ := stkR hpre hK
  have hF := f2N hpre hK a hq
  obtain ⟨hvec, hc2⟩ := capN hpre hK a hq
  have hq0 := hq
  obtain ⟨n, -, -, -, -, hre, -, -⟩ := hq0
  have hM := hpre.psOk.merkle
  have hS := hpre.psOk.stream
  refine ⟨hvec, ?_⟩
  have h24 : ∀ q, InRange (at' (psP m) 256) 24 q → st2.data.dmem.get? q = m.dmem.get? q := fun q hq2 => by
    have hp : InRange (psP m) 280 q := StackOpenPs.inR_shift hq2 (by decide)
    refine hF q fun hx => ?_
    rcases hx with hx | hx
    · exact nb2 hpre.psS hpre.psN sN hp hx
    · rcases xcls hpre hKG a hx with h | h | h | h | h
      · exact hdr_lo hpre.psN (by decide) (by decide) hq2 h
      · exact hpre.psB q hp h
      · exact nb2 hpre.psG hpre.psN base_nw hp h
      · exact nb2 hpre.psS hpre.psN sN hp h
      · have := mapped_get hpre.psM hp
        rw [h] at this
        exact absurd this (by decide)
  -- the stream's block at the entry misses the hints' block
  have miss : capAt m.dmem (at' (psP m) 256) ≠ 0 → ∀ q,
      InRange (ptrAt m.dmem (at' (psP m) 232)) (capAt m.dmem (at' (psP m) 232) * 16) q →
      InRange (ptrAt m.dmem (at' (psP m) 256)) (capAt m.dmem (at' (psP m) 256) * 24) q → False := fun hc q h1 h2 => by
    have hs0 : capAt m.dmem (at' (psP m) 232) ≠ 0 := fun h0 => by rw [h0] at h1; unfold InRange at h1; omega
    obtain ⟨-, -, -, sN', -, -⟩ := hS.own hs0
    exact nb2 (hpre.sbH hs0 hc) sN' (hM.own hc).2.2.2.1 h1 h2
  refine vec_keepR hM h24 (fun hc => ?_) (fun hc i hi => ?_)
  · obtain ⟨-, -, mM, mN, -, -⟩ := hM.own hc
    have hpos : 0 < capAt m.dmem (at' (psP m) 256) * 24 := Nat.mul_pos (Nat.pos_of_ne_zero hc) (by decide)
    have hmi : InRange (ptrAt m.dmem (at' (psP m) 256)) (capAt m.dmem (at' (psP m) 256) * 24)
        (ptrAt m.dmem (at' (psP m) 256)) := by
      have := StackOpenPs.inR (a := ptrAt m.dmem (at' (psP m) 256)) (o := 0) hpos
      rwa [BitVec.add_zero] at this
    have hm0 : (m.dmem.get? (ptrAt m.dmem (at' (psP m) 256))).isSome := mapped_get mM hmi
    rw [hre.2.2 _ (fun hn0 he => ?_) (fun he => ?_), live_stk hpre hK (a73_same hpre hK a)]
    · have h1 : InRange (AddScalar.ptrM st.data) (AddScalar.blkM st.data) (ptrAt m.dmem (at' (psP m) 256)) := by
        rw [he]
        have := StackOpenPs.inR (a := AddScalar.ptrM st.data) (o := 0) (Nat.pos_of_ne_zero hn0)
        rwa [BitVec.add_zero] at this
      exact miss hc _ (blkS hpre hK a h1) hmi
    · have hin : InRange (ptrAt st2.data.dmem (AddScalar.vOf st.data))
          (capAt st2.data.dmem (AddScalar.vOf st.data) * 16) (ptrAt m.dmem (at' (psP m) 256)) := by
        rw [he, v73 a]
        have := StackOpenPs.inR (a := ptrAt st2.data.dmem (at' (psP m) 232)) (o := 0)
          (Nat.mul_pos (Nat.pos_of_ne_zero hc2) (by decide) : 0 < capAt st2.data.dmem (at' (psP m) 232) * 16)
        rwa [BitVec.add_zero] at this
      rcases newB hpre hK a hq hin with h | h
      · exact miss hc _ h hmi
      · have := hk _ hm0
        rw [h] at this
        exact absurd this (by decide)
  · obtain ⟨-, -, mM, mN, -, -⟩ := hM.own hc
    exact hcf2.kept _ (fun h => miss hc _ (blkS hpre hK a h) (inRange_add mN hi)) (mM i hi)

/-- **The frame words above the call**, through the grind. -/
theorem hwN {C : Callees} {R : Rep C} {K k KG : Nat} (hKG : KG + 64 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st2 : MachineState} (a : At73 k m st) (hq : GrindN.Post KG st.data st2.data) :
    ∀ o, 56 ≤ o → o + 8 ≤ 87936 → word st2.data.dmem (G m + BitVec.ofNat 64 o) =
      word st.data.dmem (G m + BitVec.ofNat 64 o) := by
  have hK : 32 ≤ K := by omega
  have gm := geo hpre hK
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  obtain ⟨-, hW, w1, w2, w3⟩ := stk73 hpre hKG a
  intro o h1 h2
  refine (grFr hq).word fun j hj hx => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
  have e : (G m + BitVec.ofNat 64 (o + j)).toNat = (G m).toNat + (o + j) := toNat_add_ofNat _ _ (by omega)
  have hs : InRange (Stack K m).1 (Stack K m).2 (G m + BitVec.ofNat 64 (o + j)) :=
    stack_in hpre hK (b := G m + BitVec.ofNat 64 (o + j)) (n := 1) (by rw [e]; omega) (by rw [e]; omega)
      (by have := StackOpenPs.inR (a := G m + BitVec.ofNat 64 (o + j)) (o := 0) (n := 1) (by decide)
          rwa [BitVec.add_zero] at this)
  have hw := xn_stk hpre hKG a hs hx
  rw [inRange_iff (by rw [hW]; omega), hW, e] at hw
  omega

end

end

end X86.Pilot.WitPChal
