module

public import X86.Pilot.EqTabRec

/-!
# `multilinear::eq_table`: through the recursive call

The callee's contract (`hself`, the measure `n - 10` below `n`) from `AtRec` to `At85`: `high` fresh and live, its
entries `eqTab (r[10..]) (n - 10)`; `low` and the frame's words kept.
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks X86.Code.F.Multilinear_eq_table
open X86.Pilot.EqTableSerial (El eqT TblAt outOf rP nOf rV lenOf szOf blk)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The recursive call**: from `AtRec`, given the contract below the measure, to its return. -/
theorem recStep {D k n : Nat} (hself : Spec (Labels.label selfL) (fun m => Pre D m ∧ nOf m < n) (Post D))
    {m : MachineData} (hpre : Pre D m) (hn : nOf m = n) (h16 : 15 < nOf m) {q : BitVec 64} (st : MachineState)
    (hR : AtRec D k m q st) : Eventually (stepX) (fun st' => ∃ h, At85 D k m q h st') st := by
  obtain ⟨hBN, hBm, hBn, hBG, hBo, hBr⟩ := frame hpre
  have hN := nums hpre
  have zR := hN.zR
  have kN := hN.kN
  have zS := hN.zS
  have hz := z_rec D (n := nOf m) (by omega)
  have hc := hR.com
  have hk := hc.cf.kept
  have hBn' := hBn
  unfold NoWrap at hBn'
  obtain ⟨hP, hnd, hK⟩ := recPre hpre h16 hR
  have hO : outOf st.data = B m + BitVec.ofNat 64 56 := hR.rdi
  have hrP : rP st.data = rP m + BitVec.ofNat 64 160 := hR.rsi
  have hBk : ∀ o, o < 120 → (st.data.dmem.get? (B m + BitVec.ofNat 64 o)).isSome := fun o ho => hk _ (hBm o ho)
  /- The callee's frame misses the frame's words, `low` and the entry's data memory outside the window. -/
  have hX : ∀ x : BitVec 64, (st.data.dmem.get? x).isSome → ¬InRange (B m + BitVec.ofNat 64 56) 24 x →
      ¬InRange (K D m) (Z D (nOf m - 10)) x → ¬InRange base size x →
      ¬(InRange (outOf st.data) 24 x ∨ Fr D st.data x) := by
    intro x hx h1 h2 h3 h
    rcases h with h | h | h | h
    · rw [hO] at h
      exact h1 h
    · rw [hK, hnd] at h
      exact h2 h
    · exact h3 h
    · rw [h] at hx
      exact absurd hx (by decide)
  have hfw : ∀ p ∈ ws m, ∀ j < 8, ¬(InRange (outOf st.data) 24 (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∨
      Fr D st.data (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)) := by
    intro p hp j hj
    have ho : 80 ≤ p.1 ∧ p.1 ≤ 112 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hx : (B m + BitVec.ofNat 64 (p.1 + j)).toNat = (B m).toNat + (p.1 + j) := toNat_add_ofNat _ _ (by omega)
    refine hX _ (hBk _ (by omega)) ?_ ?_ ?_
    · rw [inRange_iff (frame_part hBm hBn hk (o := 56) (n := 24) (by decide) (by decide)).2, hx,
        toNat_add_ofNat _ _ (by omega)]
      omega
    · rw [inRange_iff (by have := hpre.wNw; unfold NoWrap at this; omega), hx, kN]
      omega
    · exact not_inRange_of_apart hBG hBn base_nw (by omega)
  refine CallFrame.step (env := Env.ofMachine st.data [] (fun _ => 0) 0) (k := k) (i := 85) hc.cf ⟨hR.pc, hR.ret⟩ hself
    ⟨hP, by rw [hnd]; omega⟩
    (X := fun a => InRange (outOf st.data) 24 a ∨ Fr D st.data a)
    (fun d' hq => ⟨hq.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2⟩) hfw
    (fun st' hpc' hsp' hq hcf' hcs' => .done _ ⟨blk st.data st'.data, ?_⟩)
  obtain ⟨p0, p16, pb, -, pfr, plv, plv2, ptb, psf, psv⟩ := hq
  have hlen : lenOf st.data = 2 ^ (nOf m - 10) := by unfold lenOf; rw [hnd]
  have hsz : szOf st.data = 16 * 2 ^ (nOf m - 10) := by unfold szOf; rw [hlen]
  rw [hO, hlen] at p0 p16
  rw [hsz] at pfr plv
  rw [hlen, hnd] at ptb
  have hq0 : (st.data.dmem.get? q).isSome := by
    have := hc.fresh.2.2.1 0 (by decide)
    rwa [BitVec.add_zero] at this
  have hqb : q ≠ blk st.data st'.data := fun he => by
    have := pfr.2.1 0 (by have := Nat.two_pow_pos (nOf m - 10); omega)
    rw [BitVec.add_zero, ← he] at this
    rw [this] at hq0
    exact absurd hq0 (by decide)
  /- `low`'s words through the callee. -/
  have hFq := hc.fresh
  have aqB : Apart q 16384 (B m) 120 := hc.apart hBm (by decide) hBn
  have aqK : Apart q 16384 (K D m) (Z D (nOf m) + 8) := hc.apart hpre.wMap (by omega) hpre.wNw
  have hFqn := hFq.1
  unfold NoWrap at hFqn
  have hqw : ∀ o, o + 8 ≤ 16384 → word st'.data.dmem (q + BitVec.ofNat 64 o) =
      word st.data.dmem (q + BitVec.ofNat 64 o) := fun o ho => psf.word fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hx : (q + BitVec.ofNat 64 (o + j)).toNat = q.toNat + (o + j) := toNat_add_ofNat _ _ (by omega)
    refine hX _ (hFq.2.2.1 _ (by omega)) ?_ ?_ ?_
    · rw [inRange_iff (frame_part hBm hBn hk (o := 56) (n := 24) (by decide) (by decide)).2, hx,
        toNat_add_ofNat _ _ (by omega)]
      unfold Apart at aqB
      omega
    · rw [inRange_iff (by have := hpre.wNw; unfold NoWrap at this; omega), hx]
      unfold Apart at aqK
      omega
    · exact not_inRange_of_apart hFq.2.2.2 hFq.1 base_nw (by omega)
  have hrv : ∀ j < nOf st.data, rV st.data j = rV m (j + 10) := fun j hj => by
    rw [hnd] at hj
    obtain ⟨e0, e8⟩ := rWords hpre hc.frame (k := j + 10) (by omega)
    have ea : rP st.data + BitVec.ofNat 64 (16 * j) = rP m + BitVec.ofNat 64 (16 * (j + 10)) := by
      rw [hrP, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
    show (word st.data.dmem (rP st.data + BitVec.ofNat 64 (16 * j)),
      word st.data.dmem (rP st.data + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8)) = rV m (j + 10)
    rw [ea]
    exact Prod.ext e0 e8
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at p16
  refine ⟨hpc', by rw [hsp', hR.rsp], (hcs' .rbx rfl).trans hR.rbx, (hcs' .r12 rfl).trans hR.r12,
    (hcs' .r14 rfl).trans hR.r14, (hcs' .r15 rfl).trans hR.r15,
    ⟨hc.q0, ⟨hFq.1, hFq.2.1, hFq.2.2.1.of_kept psv.2.1, hFq.2.2.2⟩, by rw [plv2 q hqb hq0]; exact hc.lq,
      ⟨pfr.1, fun i hi => ?_, pfr.2.2.1, pfr.2.2.2⟩, plv, fun p hpq hph hpm => ?_, ?_, hcf', fun r hr => ?_,
      p0, ?_, p16, fun j hj => ?_, fun j hj => ?_, pb,
      (AllocZeroed.fresh_apart pfr (by have := Nat.two_pow_pos (nOf m - 10); omega) hFq.2.2.1 (by decide)
        hFq.1).symm⟩⟩
  · exact none_of_kept hk (pfr.2.1 i hi)
  · rw [plv2 p hph (hk p hpm)]
    exact hc.lv p hpq
  · refine (hc.frame.trans psf).mono fun a ha => ?_
    rcases ha with ha | ha | ha | ha | ha
    · exact .inr ha
    · rw [hO] at ha
      refine .inr (.inl ?_)
      rw [inRange_iff (frame_part hBm hBn hk (o := 56) (n := 24) (by decide) (by decide)).2,
        toNat_add_ofNat _ _ (by omega)] at ha
      rw [inRange_iff (by have := hpre.wNw; unfold NoWrap at this; omega), kN]
      omega
    · rw [hK, hnd] at ha
      refine .inr (.inl ?_)
      have w0 := hpre.wNw
      unfold NoWrap at w0
      rw [inRange_iff (x := K D m) (n := Z D (nOf m - 10)) (by omega)] at ha
      rw [inRange_iff (x := K D m) (n := Z D (nOf m)) (by omega)]
      omega
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr (none_of_kept hk ha)))
  · exact (hcs' r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> rfl)).trans
      (hc.cs r hr)
  · show word st'.data.dmem (B m + BitVec.ofNat 64 64) = word st'.data.dmem (outOf st.data + BitVec.ofNat 64 8)
    rw [hO, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [← eqTab_congr (nOf m - 10) (fun i hi => hrv i (by rw [hnd]; exact hi))]
    exact ptb j hj
  · obtain ⟨e0, e8⟩ := hR.tbl j hj
    have e0' := hqw (16 * j) (by omega)
    have e8' := hqw (16 * j + 8) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ⟨e0'.trans e0, e8'.trans (by rw [← e8, BitVec.add_assoc, ← BitVec.ofNat_add])⟩

end

end

end X86.Pilot.EqTab
