module

public import X86.Pilot.RdStrGrow

/-!
# `bytes::Reader::string`: back from `grow_amortized`

`growMem`: from `PostNN` (by `growPostA`), the loop memory `SM` after `i` bytes again (the bytes moved to the new
block), the frame's words kept, room for byte `i`, `SavedOut`.
-/

namespace X86.Pilot.RdStr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.RdStrWalks X86.Code.F.String_078c388f

@[expose] public section

variable [AllocModel]

/-- **Back from `grow_amortized`**: the loop memory, the frame's words, room. -/
theorem growMem {m d1 d2 : MachineData} (hpre : Pre m) {i : Nat} {d : DataMem} (hM : SM m i d)
    (hfull : i = capAt d (hv m)) (hws : WordsAt d (B m) (ws m)) (hrsp : rspOf d1 = B m) (hdi : reg d1 .rdi = hv m)
    (hr8 : reg d1 .r8 = BitVec.ofNat 64 1) (hf : SameOutside d d1.dmem (InRange (B m) 8)) (hk : Kept d d1.dmem)
    (hpreG : GrowAmortized.PreNN d1) (hq : GrowAmortized.PostNN d1 d2) :
    SM m i d2.dmem ∧ WordsAt d2.dmem (B m) (ws m) ∧ i < capAt d2.dmem (hv m) ∧
      SavedOut d1 d2 (InRange (ptrAt d1.dmem (hv m)) (capAt d1.dmem (hv m) * 1)) := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have hGW := gW hpre hrsp
  have hvn := hv_nat hpre
  have g := wG hpre
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at g
  unfold NoWrap at b0
  have hk0 : Kept m.dmem d1.dmem := hM.kept.trans hk
  obtain ⟨hBm0, -⟩ := B_ok hpre (Kept.refl m.dmem)
  have hc0 := hdr_keep hpre hf (o := 0) (by decide)
  rw [add_ofNat_zero] at hc0
  have hp1 : ptrAt d1.dmem (hv m) = ptrAt d (hv m) := hdr_keep hpre hf (by decide)
  have hl1 : lenAt d1.dmem (hv m) = lenAt d (hv m) := by unfold lenAt; rw [hdr_keep hpre hf (by decide)]
  have hcap1 : capAt d1.dmem (hv m) = capAt d (hv m) := by unfold capAt; rw [hc0]
  have hR1 : VecRel m.dmem d1.dmem (hv m) 1 1 0 :=
    hM.vr.keep hc0 hp1 (by rw [hl1]; exact hM.vr.vec.le) (live_B hpre hf) hk
  have hvM := part_ok (wMap hpre) (wNw hpre) hk0 (b := hv m) (n := 24) (by omega_only [hvn, hW, h0])
    (by omega_only [hvn, hW, h0, w0])
  obtain ⟨hR2, hcap2, hlen2, hlt2, hMv, hF, hS⟩ := RdStrKit.growPostA (v := hv m) hdi
    (show GrowAmortized.elemOf d1 = 1 by unfold GrowAmortized.elemOf; rw [hr8]; rfl) (by decide) hR1 hpreG hvM.1
    hvM.2 (by unfold Apart; omega_only [g, hvn, hW, h0, w0]) (by rw [hGW]; unfold Apart; omega_only [hvn, hW, h0]) hq
  rw [hcap1, hp1] at hMv
  rw [hcap1] at hlt2
  rw [hcap1, hp1, hGW] at hF
  have hblk : ∀ {q : BitVec 64}, (m.dmem.get? q).isSome → ¬InRange (ptrAt d (hv m)) (capAt d (hv m) * 1) q :=
    blk_not hM
  -- A byte of data memory at the entry outside the header's first 24 bytes of the frame, the registry and the window.
  have keep2 : ∀ q, (m.dmem.get? q).isSome → ¬InRange (B m) 24 q → ¬InRange base size q →
      ¬InRange (W m) (stack + 200) q → d2.dmem.get? q = d.get? q := fun q hs h1 h2 h3 =>
    (hf.trans hF) q fun h => by
      have hB24 : ∀ {lo n : Nat}, lo + n ≤ 24 → InRange (B m + BitVec.ofNat 64 lo) n q → InRange (B m) 24 q :=
        fun {lo n} hle hq => by
          have e0 : (B m + BitVec.ofNat 64 lo).toNat = (B m).toNat + lo :=
            toNat_add_ofNat _ _ (by omega_only [hB, h0, w0, hW, hle])
          rw [inRange_iff (by rw [e0]; omega_only [hB, h0, w0, hW, hle]), e0] at hq
          rw [inRange_iff (by omega_only [hB, h0, w0, hW])]
          omega_only [hq, hle]
      rcases h with h | h | h | h | h | h
      · exact h1 (hB24 (lo := 0) (n := 8) (by decide) (by rw [add_ofNat_zero]; exact h))
      · exact h1 (hB24 (lo := 8) (n := 16) (by decide) h)
      · exact hblk hs h
      · exact hMv.not_new (hk0 q hs) (hblk hs) h
      · exact h2 h
      · exact h3 h
  have hs0 : word d2.dmem (selfOf m) = word d (selfOf m) := by
    refine word_congr fun j hj => ?_
    have sN := hpre.sN
    have sW := hpre.sW
    have sG := hpre.sG
    unfold NoWrap at sN
    unfold Apart at sW sG
    have e : (selfOf m + BitVec.ofNat 64 j).toNat = (selfOf m).toNat + j := toNat_add_ofNat _ _ (by omega_only [sN, hj])
    refine keep2 _ (by have := hpre.sM j (by omega_only [hj]); exact this) ?_ ?_ ?_
    · rw [inRange_iff (by omega_only [hB, h0, w0, hW]), e]; omega_only [sW, hB, hW, h0, hj]
    · rw [inRange_iff b0, e]; omega_only [sG, hj]
    · rw [inRange_iff (by omega_only [w0]), e]; omega_only [sW, hj]
  have hs8 : word d2.dmem (selfOf m + BitVec.ofNat 64 8) = word d (selfOf m + BitVec.ofNat 64 8) := by
    refine word_congr fun j hj => ?_
    have sN := hpre.sN
    have sW := hpre.sW
    have sG := hpre.sG
    unfold NoWrap at sN
    unfold Apart at sW sG
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have e : (selfOf m + BitVec.ofNat 64 (8 + j)).toNat = (selfOf m).toNat + (8 + j) :=
      toNat_add_ofNat _ _ (by omega_only [sN, hj])
    refine keep2 _ (by have := hpre.sM (8 + j) (by omega_only [hj]); exact this) ?_ ?_ ?_
    · rw [inRange_iff (by omega_only [hB, h0, w0, hW]), e]; omega_only [sW, hB, hW, h0, hj]
    · rw [inRange_iff b0, e]; omega_only [sG, hj]
    · rw [inRange_iff (by omega_only [w0]), e]; omega_only [sW, hj]
  -- The new block's bytes were not data memory at the entry.
  have hnew : ∀ q, InRange (ptrAt d2.dmem (hv m)) (capAt d2.dmem (hv m) * 1) q → m.dmem.get? q = none :=
    fun q hq => by
      cases h : m.dmem.get? q with
      | none => rfl
      | some x =>
        exact absurd hq (hMv.not_new (hk0 q (by rw [h]; rfl)) (hblk (by rw [h]; rfl)))
  have hold : ∀ q, InRange (ptrAt d (hv m)) (capAt d (hv m) * 1) q → m.dmem.get? q = none := fun q hq => by
    cases h : m.dmem.get? q with
    | none => rfl
    | some x => exact absurd hq (hblk (by rw [h]; rfl))
  refine ⟨⟨hR2, by rw [hlen2, hl1]; exact hM.len, ?_, hM.asc, hs0.trans hM.s0, hs8.trans hM.s8,
    (hM.fr.trans (hf.trans hF)).mono fun q h => ?_⟩, hws.keep (hf.trans hF) fun p hp j hj h => ?_,
    by rw [hfull]; exact hlt2, hS⟩
  · -- the bytes moved
    rw [← hM.byt]
    unfold bytesOf
    refine List.map_congr_left fun j hj => ?_
    have hj' := List.mem_range.mp hj
    have o4 := (hM.vr.vec.own (by omega_only [hj', hfull])).2.2.2.1
    have hmv := hMv.2.2.2.2.2.1 j (by omega_only [hj', hfull, hlt2])
    rw [hmv, hf _ fun hin => ?_]
    obtain ⟨j', hj'', e⟩ := in_split hin
    have hin' := inRange_add o4 (show j < capAt d (hv m) * 1 by omega_only [hj', hfull])
    rw [e] at hin'
    exact hblk (hBm0 j' (by omega_only [hj''])) hin'
  · rcases h with (h | h | h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · rcases h with h | h | h | h | h | h
      · exact .inr (.inr (.inl (B_in hpre (lo := 0) (n := 8) (by decide) (by rw [add_ofNat_zero]; exact h))))
      · exact .inr (.inr (.inl (B_in hpre (lo := 8) (n := 16) (by decide) h)))
      · exact .inr (.inr (.inr (hold q h)))
      · exact .inr (.inr (.inr (hnew q h)))
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl (h.mono (by omega_only []))))
  · -- the frame's words
    have hp' : 32 ≤ p.1 ∧ p.1 ≤ 80 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have e : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (B m).toNat + (p.1 + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [hB, h0, w0, hW, hp', hj])]
    have hs : (m.dmem.get? (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)).isSome := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hBm0 _ (by omega_only [hp', hj])
    have h' := h
    rcases h' with h' | h' | h' | h' | h' | h'
    · rw [inRange_iff (by omega_only [hB, h0, w0, hW]), e] at h'
      omega_only [h', hp']
    · rw [inRange_iff (by omega_only [hvn, h0, w0, hW]), e] at h'
      omega_only [h', hp', hvn, hB, h0]
    · exact hblk hs h'
    · exact hMv.not_new (hk0 _ hs) (hblk hs) h'
    · rw [inRange_iff b0, e] at h'
      omega_only [h', g, hB, hW, h0, hp', hj]
    · rw [inRange_iff (by omega_only [w0]), e] at h'
      omega_only [h', hB, hW, h0, hp', hj]

end

end X86.Pilot.RdStr
