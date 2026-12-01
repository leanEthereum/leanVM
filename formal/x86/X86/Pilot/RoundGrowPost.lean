module

public import X86.Pilot.RoundGrowPre

/-!
# `Sumcheck::round`: back from `grow_one`

`St` again after `point`'s block moved, now with room (`afterGrow`).
-/

namespace X86.Pilot.Round

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr

@[expose] public section

variable [AllocModel] [XHostV]

/-- `grow_one`'s frame at the store, `point` as at the entry before the call. -/
def Gr (m d1 d2 : MachineData) (q : BitVec 64) : Prop :=
  InRange (selfOf m) 16 q ∨ InRange (ptrP m) (blkP m) q ∨ InRange (ptrAt d2.dmem (selfOf m)) (ncap 16 (capP m) * 16) q ∨
    InRange base size q ∨ InRange (GrowOne.W d1) (stack + 216) q

omit [XHostV] in
/-- A moved block keeps the registry's entries of data bytes outside the old block. -/
theorem live_moved {d1 d2 : DataMem} {p0 p : BitVec 64} {n0 n : Nat} (hM : GrowKit.Moved d1 d2 p0 n0 p n 8)
    (hn : 0 < n) {q : BitVec 64} (hq : (d1.get? q).isSome) (h0 : ¬InRange p0 n0 q) : live d2 q = live d1 q := by
  refine hM.2.2.2.2.2.2.2.2.2.2 q (fun hn0 he => h0 ?_) (fun he => hM.not_new hq h0 ?_)
  · rw [he]; unfold InRange; rw [BitVec.sub_self]; simp only [BitVec.toNat_zero]; omega
  · rw [he]; unfold InRange; rw [BitVec.sub_self]; simp only [BitVec.toNat_zero]; exact hn

omit [AllocModel] [XHostV] in
/-- The transcript and the tag through writes missing the prover state's first 232 bytes. -/
theorem tr_keep {s : BitVec 64} {t : T} {d d' : DataMem} (ht : TAt d s t) (hg : word d s = 0) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ i < 232, ¬X (s + BitVec.ofNat 64 i)) : TAt d' s t ∧ word d' s = 0 := by
  have ho : ∀ o i, o + i < 232 → ¬X (s + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o i hi h => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    exact hX (o + i) hi h
  refine ⟨⟨fun j hj => (hf.word fun i hi => ho _ i (by omega_only [hj, hi])).trans (ht.1 j hj),
    (hf.word fun i hi => ho _ i (by omega_only [hi])).trans ht.2⟩, ?_⟩
  rw [← BitVec.add_zero s, hf.word fun i hi => ho 0 i (by omega_only [hi]), BitVec.add_zero]
  exact hg

/-- **Back from `grow_one`**: `St`, `point`'s block moved and with room. -/
theorem afterGrow {m : MachineData} (hpre : Pre m) {st1 : MachineState} (hS : St m st1)
    (hcap1 : capAt st1.data.dmem (selfOf m) = capP m) (hptr1 : ptrAt st1.data.dmem (selfOf m) = ptrP m)
    (hfull : lenP m = capP m) (hrdi : reg st1.data .rdi = selfOf m) (hsp1 : rspOf st1.data = B m)
    {st2 : MachineState} (hq : GrowOne.Post 8 16 st1.data st2.data) :
    St m st2 ∧ lenP m < capAt st2.data.dmem (selfOf m) := by
  obtain ⟨hB, hW, h0, w0, wG, b0, p0, pW, pG, q0, qW, qG, qP, hv⟩ := geo hpre
  have hg := gwR hpre hsp1
  have hblk1 : blkAt st1.data.dmem (selfOf m) 16 = blkP m := by unfold blkP blkAt; rw [hcap1]; rfl
  have hvN : NoWrap (selfOf m) 24 := hpre.qN.mono (by decide)
  have hvM : Mapped st1.data.dmem (selfOf m) 24 := fun i hi =>
    hS.ko _ (q_notBlk hpre (by omega_only [hi])) (hpre.qM i (by omega_only [hi]))
  have hvG : Apart (selfOf m) 24 base size := hpre.qG.mono (by decide) (Nat.le_refl _)
  have hvW : Apart (selfOf m) 24 (GrowOne.W st1.data) (stack + 224) := by
    unfold Apart; omega_only [hg, hW, h0, w0, qW]
  have hwN : NoWrap (GrowOne.W st1.data) (stack + 224) := by unfold NoWrap; omega_only [hg, hW, h0, w0]
  have hfit : ncap 16 (capP m) * 16 ≤ 2 ^ 63 - 8 := hpre.fitP hfull
  obtain ⟨hV2, hcap2, hlen2, hel2, hM, hF0, hSv⟩ := growPost (w := 2) hrdi hS.vecP
    (by rw [hS.lenQ, hcap1]; exact hfull) (by rw [hcap1]; exact hfit) (by decide) rfl (by decide) hvM hvN hvG hvW hwN hq
  rw [hcap1] at hcap2
  rw [hptr1, hblk1, hcap1] at hM hF0
  have hF : SameOutside st1.data.dmem st2.data.dmem (Gr m st1.data st2.data) := hF0
  rw [hptr1, hblk1] at hSv
  rw [hS.lenQ, hS.xs] at hel2
  have hlen2' := hlen2.trans hS.lenQ
  have hpos : 0 < ncap 16 (capP m) * 16 := Nat.mul_pos (by unfold ncap; omega_only []) (by decide)
  -- Data bytes outside the old block, `point`'s header, the registry and the window: kept.
  have hold : ∀ q, ¬Blk0 m q → ¬InRange (ptrP m) (blkP m) q := fun q hb h => hb (.inr h)
  have hent : ∀ q, (m.dmem.get? q).isSome → ¬Blk0 m q → (st1.data.dmem.get? q).isSome := fun q hq hb => hS.ko q hb hq
  have hps : ∀ i < 256, ¬Gr m st1.data st2.data (psOf m + BitVec.ofNat 64 i) := fun i hi =>
    notG hM (hent _ (hpre.pM i hi) (ps_notBlk hpre hi)) (hold _ (ps_notBlk hpre hi)) (ps_notG hpre hsp1 hi).1
      (ps_notG hpre hsp1 hi).2.1 (ps_notG hpre hsp1 hi).2.2
  have hps' : ∀ o, o + 8 ≤ 256 → ∀ i < 8, ¬Gr m st1.data st2.data (psOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
      fun o ho i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hps (o + i) (by omega_only [ho, hi])
  -- The stream's header and block.
  have hvS : ∀ o, o + 8 ≤ 24 → word st2.data.dmem (vS m + BitVec.ofNat 64 o) =
      word st1.data.dmem (vS m + BitVec.ofNat 64 o) := fun o ho => by
    rw [vS_add]; exact hF.word (hps' (232 + o) (by omega_only [ho]))
  have hs0 : word st2.data.dmem (vS m) = word st1.data.dmem (vS m) := by
    have := hvS 0 (by decide); rwa [BitVec.add_zero] at this
  have hs8 : ptrAt st2.data.dmem (vS m) = ptrAt st1.data.dmem (vS m) := hvS 8 (by decide)
  have hs16 : lenAt st2.data.dmem (vS m) = lenAt st1.data.dmem (vS m) := by unfold lenAt; rw [hvS 16 (by decide)]
  have hsc : capAt st2.data.dmem (vS m) = capAt st1.data.dmem (vS m) := by unfold capAt; rw [hs0]
  have hsOut : ∀ q, InRange (ptrAt st1.data.dmem (vS m)) (capAt st1.data.dmem (vS m) * 16) q →
      (st1.data.dmem.get? q).isSome ∧ ¬InRange (ptrP m) (blkP m) q := fun q h => by
    have hc : capAt st1.data.dmem (vS m) ≠ 0 := by intro h0; unfold InRange at h; rw [h0] at h; omega
    obtain ⟨i, hi, rfl⟩ := in_off h
    refine ⟨(hS.vec.own hc).2.2.1 i hi, fun h2 => hS.sp _ h ?_⟩
    rw [hcap1, hptr1]
    exact blk_in h2
  have hsG : ∀ q, InRange (ptrAt st1.data.dmem (vS m)) (capAt st1.data.dmem (vS m) * 16) q →
      ¬Gr m st1.data st2.data q := fun q h =>
    notG hM (hsOut q h).1 (hsOut q h).2 (stream_notG hpre hsp1 hS h).1 (stream_notG hpre hsp1 hS h).2.1
      (stream_notG hpre hsp1 hS h).2.2
  have hVS : VecAt st2.data.dmem (vS m) 16 := VecAt.keep' hS.vec hs0 hs8 hs16
    (fun hc => by
      have hin : InRange (ptrAt st1.data.dmem (vS m)) (capAt st1.data.dmem (vS m) * 16)
          (ptrAt st1.data.dmem (vS m)) := by
        have := inRange_self (p := ptrAt st1.data.dmem (vS m)) (n := capAt st1.data.dmem (vS m) * 16) (i := 0)
          (by omega_only [hc])
          (by have := hS.vec.capOk; omega_only [this])
        rwa [BitVec.add_zero] at this
      exact live_moved hM hpos (hsOut _ hin).1 (hsOut _ hin).2)
    (fun hc i hi => hSv.2.1 _ (hsOut _ (inRange_self hi (by have := hS.vec.capOk; omega_only [this]))).2
      ((hS.vec.own hc).2.2.1 i hi))
  -- `point`'s new block: not data memory before the call, so not at the entry unless in its blocks.
  have hnew : ∀ q, InRange (ptrAt st2.data.dmem (selfOf m)) (ncap 16 (capP m) * 16) q →
      Blk0 m q ∨ m.dmem.get? q = none := fun q h => by
    by_cases hb : Blk0 m q
    · exact .inl hb
    · refine .inr ?_
      cases e : m.dmem.get? q with
      | none => rfl
      | some x =>
        exact absurd h (hM.not_new (hent q (by rw [e]; rfl) hb) (hold q hb))
  -- The frame's words and `value`.
  obtain ⟨hBm0, hBn, hBs⟩ := frameS hpre
  have hBnb : ∀ j < 144, ¬Blk0 m (B m + BitVec.ofNat 64 j) := fun j hj h => h.elim
    (sOut hpre hBn hBs j hj) (pOut hpre hBn (frameP hpre) j hj)
  have hws : WordsAt st2.data.dmem (B m) (wsC m) := hS.words.keep hF fun p hp j hj => by
    have ho := offs hp (lo := 16) (hi := 112) (by rw [wsC_fst]; decide)
    obtain ⟨a1, a2, a3⟩ := frame_notG hpre hsp1 (o := p.1) (i := j) ho.1 (by omega_only [ho, hj])
    have hb := hBnb (p.1 + j) (by omega_only [ho, hj])
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at hb
    refine notG hM (hent _ ?_ hb) (hold _ hb) a1 a2 a3
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hBm0 _ (by omega_only [ho, hj])
  have hself : ∀ o, 16 ≤ o → o + 8 ≤ 40 → word st2.data.dmem (selfOf m + BitVec.ofNat 64 o) =
      word st1.data.dmem (selfOf m + BitVec.ofNat 64 o) := fun o h1 h2 => hF.word fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain ⟨a1, a2, a3⟩ := self_notG hpre hsp1 (i := o + i) (by omega_only [h1]) (by omega_only [h2, hi])
    exact notG hM (hent _ (hpre.qM _ (by omega_only [h2, hi])) (q_notBlk hpre (by omega_only [h2, hi])))
      (hold _ (q_notBlk hpre (by omega_only [h2, hi]))) a1 a2 a3
  have htg := tr_keep hS.tr hS.gr hF fun i hi => hps i (by omega_only [hi])
  refine ⟨⟨(hSv.1 _ rfl).trans hS.rbx, (hSv.1 _ rfl).trans hS.r12, (hSv.1 _ rfl).trans hS.r14,
    (hSv.1 _ rfl).trans hS.r15, hws, hSv.2.2.trans hS.df, (hself 24 (by decide) (by decide)).trans hS.v24,
    (hself 32 (by decide) (by decide)).trans hS.v32, hV2, hlen2', hel2, fun i hi => ?_, fun q h1 h2 => ?_, htg.1,
    htg.2, hVS, hs16.trans hS.len, ?_, fun i hi => ?_, fun q hq hb => ?_, ?_, fun q hb hq => ?_⟩, ?_⟩
  · rw [hcap2] at hi
    exact hnew _ (inRange_self hi (by omega_only [hfit]))
  · rw [hs8, hsc] at h1
    rw [hcap2] at h2
    exact hM.not_new (hsOut q h1).1 (hsOut q h1).2 h2
  · rw [hs8, ← hS.el]
    refine elems_keep hF fun i hi => hsG _ ?_
    have hle := hS.vec.le
    have hcp := hS.vec.capOk
    rw [hS.len] at hle
    exact inRange_self (by omega_only [hi, hle]) (by omega_only [hcp])
  · rw [hsc] at hi
    rw [hs8]
    exact hS.oldS i hi
  · exact (live_moved hM hpos (hent q hq hb) (hold q hb)).trans (hS.live q hq hb)
  · refine (hS.fr.trans hF).mono fun q h => ?_
    rcases h with h | h | h | h | h | h
    · exact h
    · exact .inr (.inl (AddScalar.inRange_le h (by decide)))
    · exact .inr (.inr (.inl (.inr h)))
    · rcases hnew q h with h' | h'
      · exact .inr (.inr (.inl h'))
      · exact .inr (.inr (.inr (.inr (.inr h'))))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl (gW_in hpre hsp1 h)))))
  · exact hSv.2.1 q (hold q hb) (hS.ko q hb hq)
  · rw [hcap2]; unfold ncap; omega_only [hfull]

end

end X86.Pilot.Round
