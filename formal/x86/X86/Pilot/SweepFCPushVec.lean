module

public import X86.Pilot.SweepFCPushMem

/-!
# `cpu::finish_claims`: the vector after a push

`pushMem`: from `Mem` at a call of `push_claim` from the frame's base and its `PostQ`, `Mem` with the claim
`ceOf m0 d1` and its copy appended; the callee's writes in `Zp`, what it keeps (`SavedOut` outside the old block, the
registry at data memory outside it).
-/

namespace X86.Pilot.SweepFC

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ColKappa

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The memory after a push.** -/
theorem pushMem {m0 d1 d2 : MachineData} (hpre : Pre m0) {ps : List (CE × BitVec 64)}
    (hk1 : Kept m0.dmem d1.dmem) (hM : Mem m0 ps d1.dmem) (hdi : reg d1 .rdi = hv m0)
    (hsi : reg d1 .rsi = plOf m0) (hsp : rspOf d1 = B m0)
    (hinb : PushClaim.slotOf (reg d1 .rcx) = none → (reg d1 .rcx).toNat < plenOf m0)
    (hq : PostQ d1 d2) :
    ∃ q, Mem m0 (ps ++ [(ceOf m0 d1, q)]) d2.dmem ∧ SameOutside d1.dmem d2.dmem (Zp m0 d1.dmem) ∧
      Alloc.SavedOut d1 d2 (InRange (ptrAt d1.dmem (hv m0)) (blkAt d1.dmem (hv m0) 32)) ∧
      (∀ a, (d1.dmem.get? a).isSome → ¬InRange (ptrAt d1.dmem (hv m0)) (blkAt d1.dmem (hv m0) 32) a →
        live d2.dmem a = live d1.dmem a) ∧
      (∀ i < capAt d2.dmem (hv m0) * 32, ¬InRange (ptrAt d1.dmem (hv m0)) (blkAt d1.dmem (hv m0) 32)
        (ptrAt d2.dmem (hv m0) + BitVec.ofNat 64 i) → d1.dmem.get? (ptrAt d2.dmem (hv m0) + BitVec.ofNat 64 i) = none) ∧
      ((reg d1 .r9).toNat ≠ 0 → ∀ i < 16 * (reg d1 .r9).toNat, d1.dmem.get? (q + BitVec.ofNat 64 i) = none) := by
  obtain ⟨hW, hB, h0, w0, wG, b0⟩ := geo hpre
  obtain ⟨q, ⟨hq0, hq1, hvec, hxs, hnb, hol, hlv, hfr, hsv⟩, hqa⟩ := hq
  have hvO : PushClaim.vOf d1 = hv m0 := hdi
  have eP : PushClaim.ptrM d1 = ptrAt d1.dmem (hv m0) := by unfold PushClaim.ptrM; rw [hvO]
  have eB : PushClaim.blkM d1 = blkAt d1.dmem (hv m0) 32 := by unfold PushClaim.blkM; rw [hvO]
  have eL : PushClaim.lenM d1 = ps.length := by unfold PushClaim.lenM; rw [hvO]; exact hM.ok.len
  have eX : PushClaim.xsOf d1 = ps.map elemOf := by unfold PushClaim.xsOf; rw [eP, eL]; exact hM.ok.xs
  rw [hvO] at hvec hxs hqa hnb hlv
  rw [eP, eB] at hnb hlv hsv
  rw [eP, eB] at hol
  rw [eX] at hxs
  -- the names of the blocks
  have hOld : ∀ a, InRange (ptrAt d1.dmem (hv m0)) (blkAt d1.dmem (hv m0) 32) a → m0.dmem.get? a = none :=
    fun a ha => old_none hM.ok ha
  have hd0 : ∀ a, d1.dmem.get? a = none → m0.dmem.get? a = none := fun a ha => by
    cases hx : m0.dmem.get? a with
    | none => rfl
    | some x =>
      have := hk1 a (by rw [hx]; rfl)
      rw [ha] at this
      exact absurd this (by decide)
  have hlen2 : lenAt d2.dmem (hv m0) = ps.length + 1 := by
    have := congrArg List.length hxs
    simp only [elems, List.length_map, List.length_range, List.length_append, List.length_singleton] at this
    exact this
  have hc2 : capAt d2.dmem (hv m0) ≠ 0 := by have := hvec.le; omega
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hvec.own hc2
  have hNew : ∀ i < capAt d2.dmem (hv m0) * 32,
      m0.dmem.get? (ptrAt d2.dmem (hv m0) + BitVec.ofNat 64 i) = none := fun i hi => by
    by_cases ho : InRange (ptrAt d1.dmem (hv m0)) (blkAt d1.dmem (hv m0) 32) (ptrAt d2.dmem (hv m0) +
      BitVec.ofNat 64 i)
    · exact hOld _ ho
    · exact hd0 _ (hnb i hi ho)
  have hNew1 : ∀ i < capAt d2.dmem (hv m0) * 32, ¬InRange (ptrAt d1.dmem (hv m0)) (blkAt d1.dmem (hv m0) 32)
      (ptrAt d2.dmem (hv m0) + BitVec.ofNat 64 i) → d1.dmem.get? (ptrAt d2.dmem (hv m0) + BitVec.ofNat 64 i) = none :=
    hnb
  -- the callee's frame as the caller sees it
  have hZ : SameOutside d1.dmem d2.dmem (Zp m0 d1.dmem) := fun a ha => hfr a fun h => by
    unfold PushClaim.Fr at h
    rw [hvO, eP, eB] at h
    rcases h with h | h | h | h | h | h
    · exact ha (.inl h)
    · exact ha (.inr (.inr (.inr (.inr h))))
    · obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange h
      by_cases ho : InRange (ptrAt d1.dmem (hv m0)) (blkAt d1.dmem (hv m0) 32) a
      · exact ha (.inr (.inr (.inr (.inr ho))))
      · rw [e] at ho
        exact ha (.inr (.inr (.inr (.inl (by rw [e]; exact hnb j hj ho)))))
    · obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange h
      have hn : PushClaim.nOf d1 ≠ 0 := by intro hn; rw [hn] at hj; omega
      exact ha (.inr (.inr (.inr (.inl (by rw [e]; exact (hq1 hn).1.2.1 j hj)))))
    · exact ha (.inr (.inr (.inl h)))
    · refine ha (.inr (.inl ?_))
      have hs1 : (PushClaim.W d1).toNat = (rspOf m0).toNat - 176 - (stack + 280) := by
        show (MallocKit.W 280 d1).toNat = _
        unfold MallocKit.W
        rw [hsp, toNat_below (by rw [hB]; omega_only [h0]), hB]
      rw [inRange_iff (by omega_only [hs1, h0, w0])] at h
      rw [inRange_iff (by omega_only [w0])]
      omega_only [h, hs1, hW, h0]
  refine ⟨q, ⟨⟨hvec, by rw [hlen2, List.length_append, List.length_singleton], ?_, fun _ => hNew, ?_, ?_⟩, ?_, ?_⟩,
    hZ, hsv, ?_, hNew1, fun hn => (hq1 hn).1.2.1⟩
  · -- the elements
    rw [List.length_append, List.length_singleton, ← hlen2, hxs, List.map_append, List.map_singleton]
    congr 2
    unfold elemOf ceOf PushClaim.capW PushClaim.nOf
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq,
      show PushClaim.offOf d1 = offC d1.dmem (reg d1 .rsi) (reg d1 .rcx) (reg d1 .r9) from rfl, hsi,
      offC_keep hpre hM.fr hinb]
  · -- the copies
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨hz, hnz⟩ := hM.ok.cps c hc
      refine ⟨hz, fun hn => ?_⟩
      obtain ⟨f0, fM, fN, fG, fL, fA, fB, fP⟩ := hnz hn
      have hcN := fN
      unfold NoWrap at hcN
      have cOld : ∀ i < 16 * c.1.n, ¬InRange (ptrAt d1.dmem (hv m0)) (blkAt d1.dmem (hv m0) 32)
          (c.2 + BitVec.ofNat 64 i) := fun i hi => by
        unfold blkAt
        split
        · unfold InRange; omega
        · rename_i hc0
          exact (fP (by omega)).symm.notIn0 (hM.ok.vec.own hc0).2.2.2.1 fN (Nat.le_refl _) hi
      have hp1 : blkAt d1.dmem (hv m0) 32 ≠ 0 → c.2 ≠ ptrAt d1.dmem (hv m0) := fun hb he => by
        have := cOld 0 (by omega)
        rw [BitVec.add_zero, he] at this
        exact this (by unfold InRange; rw [BitVec.sub_self]; simp only [BitVec.toNat_zero]; omega)
      have hp2 : c.2 ≠ ptrAt d2.dmem (hv m0) := fun he => by
        have h0' := cOld 0 (by omega)
        rw [BitVec.add_zero] at h0'
        have := fM 0 (by omega)
        rw [BitVec.add_zero] at this
        have hn0 := hNew1 0 (by omega)
        rw [BitVec.add_zero, ← he] at hn0
        rw [hn0 h0'] at this
        exact absurd this (by decide)
      have hpq : PushClaim.nOf d1 ≠ 0 → c.2 ≠ q := fun hn' he => by
        have := fM 0 (by omega)
        rw [BitVec.add_zero, he] at this
        have h1 := (hq1 hn').1.2.1 0 (by omega)
        rw [BitVec.add_zero] at h1
        rw [h1] at this
        exact absurd this (by decide)
      refine ⟨f0, fun i hi => hsv.2.1 _ (cOld i hi) (fM i hi), fN, fG, by rw [hlv _ hp1 hp2 hpq]; exact fL, fA,
        ?_, fun _ => ?_⟩
      · rw [hZ.bytesOf fun i hi => notZp hpre (f0 i hi) (fM i hi) (fG.symm.notIn0 base_nw fN (Nat.le_refl _) hi)
          (cOld i hi)]
        exact fB
      · refine apart_of_out fN (by omega) (by omega) fun i hi hin => ?_
        obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange hin
        have hd := fM j hj
        rw [← e] at hd
        have := cOld j hj
        rw [← e] at this
        rw [hNew1 i hi this] at hd
        exact absurd hd (by decide)
    · rw [List.mem_singleton] at hc
      subst hc
      refine ⟨hq0, fun hn => ?_⟩
      obtain ⟨hF, hal, hlq, hby⟩ := hq1 hn
      exact ⟨fun i hi => hd0 _ (hF.2.1 i hi), hF.2.2.1, hF.1, hF.2.2.2, hlq, hal, hby,
        fun _ => (hqa hn).symm⟩
  · -- pairwise apart
    refine List.pairwise_append.mpr ⟨hM.ok.pw, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    intro han hbn
    obtain ⟨-, aM, -⟩ := (hM.ok.cps a ha).2 han
    have hbn' : PushClaim.nOf d1 ≠ 0 := hbn
    exact (PushClaim.fresh_apart (hq1 hbn').1 (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hbn'))
      aM (by omega)).symm
  · -- the frame
    intro a ha
    rw [hZ a fun hz => ha (zp_y hpre hM hk1 hz)]
    exact hM.fr a ha
  · -- the registry
    intro a h8 ha
    have hd1 := hk1 a ha
    rw [hlv a (fun hb he => by
        rw [he] at ha
        have := hOld _ (by unfold InRange; rw [BitVec.sub_self]; simp only [BitVec.toNat_zero]; omega)
        rw [this] at ha
        exact absurd ha (by decide))
      (fun he => by
        rw [he] at ha
        have := hNew 0 (by omega)
        rw [BitVec.add_zero] at this
        rw [this] at ha
        exact absurd ha (by decide))
      (fun hn he => by
        rw [he] at hd1
        have := (hq1 hn).1.2.1 0 (by omega)
        rw [BitVec.add_zero] at this
        rw [this] at hd1
        exact absurd hd1 (by decide))]
    exact hM.lv a h8 ha
  · -- the registry outside the old block
    intro a ha ho
    refine hlv a (fun hb he => ho (by
        rw [he]; unfold InRange; rw [BitVec.sub_self]; simp only [BitVec.toNat_zero]; omega))
      (fun he => ?_) (fun hn he => ?_)
    · rw [he] at ha ho
      have := hNew1 0 (by omega)
      rw [BitVec.add_zero] at this
      rw [this ho] at ha
      exact absurd ha (by decide)
    · rw [he] at ha
      have := (hq1 hn).1.2.1 0 (by omega)
      rw [BitVec.add_zero] at this
      rw [this] at ha
      exact absurd ha (by decide)

end

end X86.Pilot.SweepFC
