module

public import X86.Pilot.PBCuts

/-!
# `coverage::Region::plan`: carrying the cuts' facts

Writes whose bytes were data memory at the entry (the frame, a caller's word) miss every block the function
allocates; the vectors (`WVec`, `CVec`) and buffers (`Buf`) keep through them when they miss the headers
(`WVec.keep`, `Buf.keep`). `Core.walk`: a walk writing only frame bytes `[lo, hi)` below `out`'s spill keeps `Core`'s
frame, spill, memory and `raw_order`.
-/

namespace X86.Pilot.PB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.PBModel X86.Pilot.MallocKit X86.Cfg

@[expose] public section

variable [AllocModel]

omit [AllocModel] in
/-- A word's bytes outside `X`. -/
theorem word_keep {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {a : BitVec 64}
    (h : ∀ j < 8, ¬X (a + BitVec.ofNat 64 j)) : word d' a = word d a := hf.word h

/-- **A vector through writes** that miss its header, the registry kept at data memory. -/
theorem VecOf.keep {m d d' : MachineData} {v : BitVec 64} {e : Nat} (h : VecOf m d v e) (he : 0 < e)
    {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X) (hv : ∀ j < 24, ¬X (v + BitVec.ofNat 64 j))
    (hl : ∀ q, (d.dmem.get? q).isSome → live d'.dmem q = live d.dmem q) (hk : Kept d.dmem d'.dmem) :
    VecOf m d' v e ∧ ptrAt d'.dmem v = ptrAt d.dmem v ∧ lenAt d'.dmem v = lenAt d.dmem v ∧
      capAt d'.dmem v = capAt d.dmem v := by
  have hw : ∀ o, o + 8 ≤ 24 → word d'.dmem (v + BitVec.ofNat 64 o) = word d.dmem (v + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hv _ (by omega)
  have hc : word d'.dmem v = word d.dmem v := by
    have := hw 0 (by decide)
    rwa [BitVec.add_zero] at this
  have hp : ptrAt d'.dmem v = ptrAt d.dmem v := hw 8 (by decide)
  have hn : lenAt d'.dmem v = lenAt d.dmem v := by unfold lenAt; rw [hw 16 (by decide)]
  have hcap : capAt d'.dmem v = capAt d.dmem v := by unfold capAt; rw [hc]
  refine ⟨⟨⟨by rw [hn, hcap]; exact h.1.le, by rw [hcap]; exact h.1.capOk, fun h0 => ?_⟩, fun i hi => ?_⟩, hp, hn,
    hcap⟩
  · rw [hcap] at h0 ⊢
    rw [hp]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := h.1.own h0
    have h0' : (d.dmem.get? (ptrAt d.dmem v)).isSome := by
      have := o3 0 (Nat.mul_pos (Nat.pos_of_ne_zero h0) he)
      rwa [BitVec.add_zero] at this
    exact ⟨o1, by rw [hl _ h0']; exact o2, o3.of_kept hk, o4, o5, o6⟩
  · rw [hcap] at hi
    rw [hp]
    exact h.2 i hi

/-- A byte of a vector's block is not one `X` (entry data memory) may hold. -/
theorem VecOf.notX {m d : MachineData} {v : BitVec 64} {e : Nat} (h : VecOf m d v e) {X : BitVec 64 → Prop}
    (hX : ∀ q, X q → (m.dmem.get? q).isSome ∨ d.dmem.get? q = none ∨ InRange base size q) {i : Nat}
    (hi : i < capAt d.dmem v * e) : ¬X (ptrAt d.dmem v + BitVec.ofNat 64 i) := fun hq => by
  have hc : capAt d.dmem v ≠ 0 := fun h0 => by rw [h0, Nat.zero_mul] at hi; omega
  obtain ⟨-, -, o3, o4, o5, -⟩ := h.1.own hc
  rcases hX _ hq with h1 | h1 | h1
  · rw [h.2 i hi] at h1
    exact absurd h1 (by decide)
  · have := o3 i hi
    rw [h1] at this
    exact absurd this (by decide)
  · exact X86.Pilot.ReplaySc.nin0 o4 base_nw o5 (Nat.le_refl _) hi h1

/-- **A vector of words through writes of entry data memory** that miss its header. -/
theorem WVec.keep {m d d' : MachineData} {v : BitVec 64} {ws : List Nat} (h : WVec m d v ws) {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ q, X q → (m.dmem.get? q).isSome ∨ d.dmem.get? q = none ∨ InRange base size q)
    (hv : ∀ j < 24, ¬X (v + BitVec.ofNat 64 j))
    (hl : ∀ q, (d.dmem.get? q).isSome → live d'.dmem q = live d.dmem q) (hk : Kept d.dmem d'.dmem) :
    WVec m d' v ws := by
  obtain ⟨hV, hp, hn, hc⟩ := h.1.keep (by decide) hf hv hl hk
  refine ⟨hV, ?_⟩
  rw [← h.2, hp, hn]
  unfold words
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.mp hi
  have hle := h.1.1.le
  rw [hf.word fun j hj => ?_]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.1.notX hX (by unfold lenAt capAt at *; omega)

/-- **A vector of claims through writes of entry data memory** that miss its header. -/
theorem CVec.keep {m d d' : MachineData} {v : BitVec 64} {cs : List (List UInt8)} (h : CVec m d v cs)
    {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ q, X q → (m.dmem.get? q).isSome ∨ d.dmem.get? q = none ∨ InRange base size q)
    (hv : ∀ j < 24, ¬X (v + BitVec.ofNat 64 j))
    (hl : ∀ q, (d.dmem.get? q).isSome → live d'.dmem q = live d.dmem q) (hk : Kept d.dmem d'.dmem) :
    CVec m d' v cs := by
  obtain ⟨hV, hp, hn, hc⟩ := h.1.keep (by decide) hf hv hl hk
  refine ⟨hV, ?_⟩
  rw [← h.2, hp, hn]
  unfold PB.claims bytesOf
  refine List.map_congr_left fun i hi => List.map_congr_left fun j hj => ?_
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  have hle := h.1.1.le
  rw [hf _ fun hq => ?_]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hq
  exact h.1.notX hX (by unfold lenAt capAt at *; omega) hq

/-- **A buffer through writes of entry data memory.** -/
theorem Buf.keep {m d d' : MachineData} {p : BitVec 64} {c len : Nat} {cs : List (List UInt8)} (h : Buf m d p c len cs)
    {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ q, X q → (m.dmem.get? q).isSome ∨ d.dmem.get? q = none ∨ InRange base size q)
    (hl : ∀ q, (d.dmem.get? q).isSome → live d'.dmem q = live d.dmem q)
    (hk : Kept d.dmem d'.dmem) : Buf m d' p c len cs := by
  have hn : ∀ i < c * 64, ¬X (p + BitVec.ofNat 64 i) := fun i hi hq => by
    have hc : c ≠ 0 := fun h0 => by rw [h0, Nat.zero_mul] at hi; omega
    obtain ⟨-, -, o3, o4, o5⟩ := h.own hc
    rcases hX _ hq with h1 | h1 | h1
    · rw [h.born i hi] at h1
      exact absurd h1 (by decide)
    · have := o3 i hi
      rw [h1] at this
      exact absurd this (by decide)
    · exact X86.Pilot.ReplaySc.nin0 o4 base_nw o5 (Nat.le_refl _) hi h1
  refine ⟨h.le, h.cap, fun hc => ?_, h.born, ?_⟩
  · obtain ⟨o1, o2, o3, o4, o5⟩ := h.own hc
    have h0' : (d.dmem.get? p).isSome := by
      have := o3 0 (Nat.mul_pos (Nat.pos_of_ne_zero hc) (by decide))
      rwa [BitVec.add_zero] at this
    exact ⟨o1, by rw [hl _ h0']; exact o2, o3.of_kept hk, o4, o5⟩
  · rw [← h.cl]
    unfold PB.claims bytesOf
    refine List.map_congr_left fun i hi => List.map_congr_left fun j hj => ?_
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    have hle := h.le
    rw [hf _ fun hq => ?_]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hq
    exact hn _ (by
      have : 64 * i + j < 64 * len := by omega
      have : 64 * len ≤ 64 * c := Nat.mul_le_mul_left _ hle
      omega) hq

/-- A frame byte from 8 on is entry data memory. -/
theorem frame_some {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (B m) 320 q) :
    (m.dmem.get? q).isSome := by
  obtain ⟨hBm, hBn, -⟩ := B_ok hpre
  obtain ⟨j, hj, rfl⟩ := PushSiteKit.of_inRange h
  exact hBm j hj

/-- A frame range's byte is a frame byte. -/
theorem in_frame {m : MachineData} (hpre : Pre m) {lo hi : Nat} (hlh : lo ≤ hi) (hhi : hi < 320) {q : BitVec 64}
    (h : InRange (B m + BitVec.ofNat 64 lo) (hi - lo) q) : InRange (B m) 320 q := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  rw [inRange_iff (by rw [fa0 hpre (by omega_only [hlh, hhi])]; omega_only [hlh, hhi, h0, h1]),
    fa0 hpre (by omega_only [hlh, hhi])] at h
  rw [inRange_iff (by omega_only [hB, h0, h1]), hB]
  omega_only [h, hlh, hhi, h0, h1]

/-- A frame byte outside a frame range. -/
theorem nin_frame {m : MachineData} (hpre : Pre m) {lo hi o j : Nat} (hlh : lo ≤ hi) (hhi : hi < 320)
    (h : hi ≤ o + j ∨ o + j < lo) (hoj : o + j < 320) :
    ¬InRange (B m + BitVec.ofNat 64 lo) (hi - lo) (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun hq => by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  rw [inRange_iff (by rw [fa0 hpre (by omega_only [hlh, hhi])]; omega_only [hlh, hhi, h0, h1]),
    fa0 hpre (by omega_only [hlh, hhi]), fa hpre hoj] at hq
  omega_only [hq, h, hlh, hhi, h0, h1]

/-- What every body cut keeps but its program point and registers. -/
structure Fix (m d : MachineData) : Prop where
  cf : CallFrame m (B m) (ws m) d
  out : fw d m 232 = outOf m
  mem : Mem m d
  ro : WVec m d (B m + BitVec.ofNat 64 240) (F0 m)

/-- The registry through frame writes. -/
theorem live_frame {m : MachineData} (hpre : Pre m) {d d' : DataMem} {lo hi : Nat} (hlh : lo ≤ hi) (hhi : hi < 320)
    (hf : SameOutside d d' (InRange (B m + BitVec.ofNat 64 lo) (hi - lo))) : ∀ q, live d' q = live d q :=
  live_eq hf fun i hi' h => by
    obtain ⟨-, hBn, hBg⟩ := B_ok hpre
    exact X86.Pilot.ReplaySc.nin0 base_nw hBn hBg.symm (Nat.le_refl _) hi' (in_frame hpre hlh hhi h)

/-- **Through a walk** writing frame bytes `[lo, hi)` below `out`'s spill. -/
theorem Fix.walk {m d d' : MachineData} (hpre : Pre m) (h : Fix m d) {lo hi : Nat} (h8 : 8 ≤ lo) (hlh : lo ≤ hi)
    (hhi : hi ≤ 232) (hf : SameOutside d.dmem d'.dmem (InRange (B m + BitVec.ofNat 64 lo) (hi - lo)))
    (hdf : d'.df = d.df) (hk : Kept d.dmem d'.dmem) : Fix m d' := by
  have hl := live_frame hpre hlh (by omega_only [hhi]) hf
  have hX : ∀ q, InRange (B m + BitVec.ofNat 64 lo) (hi - lo) q → (m.dmem.get? q).isSome ∨ d.dmem.get? q = none ∨
      InRange base size q :=
    fun q hq => .inl (frame_some hpre (in_frame hpre hlh (by omega_only [hhi]) hq))
  refine ⟨h.cf.keep hf (fun p hp j hj => nin_frame hpre hlh (by omega_only [hhi]) (.inl ?_) ?_) hdf hk, ?_,
    h.mem.walk hf (fun q hq => frame_in hpre ?_) hl, h.ro.keep hf hX (fun j hj => ?_) (fun q _ => hl q) hk⟩
  · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega_only [hhi]
  · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega_only [hj]
  · unfold fw
    rw [hf.word fun j hj => nin_frame hpre hlh (by omega_only [hhi]) (.inl (by omega_only [hhi])) (by omega_only [hj])]
    exact h.out
  · have := in_frame hpre hlh (by omega_only [hhi]) hq
    obtain ⟨hB, hW, h0, h1⟩ := geo hpre
    rw [inRange_iff (by omega_only [hB, h0, h1]), hB] at this ⊢
    rw [inRange_iff (by rw [fa0 hpre (by omega_only [hlh, hhi])]; omega_only [hlh, hhi, h0, h1]),
      fa0 hpre (by omega_only [hlh, hhi])] at hq
    omega_only [hq, h8, hlh, hhi, h0, h1]
  · exact nin_frame hpre hlh (by omega_only [hhi]) (.inl (by omega_only [hhi])) (by omega_only [hj])

/-- **Through a callee** whose frame is the registry, the window and what was not data memory before it. -/
theorem Mem.call {m d d' : MachineData} (h : Mem m d) (hk : Kept m.dmem d.dmem) {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ q, X q → InRange base size q ∨ InRange (W m) (stack + 600) q ∨ d.dmem.get? q = none)
    (hkp : Keep d d') : Mem m d' := by
  refine ⟨(h.fr.trans hf).mono fun q hq => ?_, fun q hq => (hkp q (hk q hq)).trans (h.keep q hq)⟩
  rcases hq with hq | hq
  · exact hq
  · rcases hX q hq with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (born_of hk h1))

/-- A window byte is entry data memory. -/
theorem win_some {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (W m) (stack + 600) q) :
    (m.dmem.get? q).isSome := by
  obtain ⟨j, hj, rfl⟩ := PushSiteKit.of_inRange h
  exact hpre.stk.wMap j (by omega)

/-- `frame_miss` without `out`. -/
theorem frame_miss0 {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) {j : Nat} (h16 : 16 ≤ j)
    (hj2 : j < 320) {X : BitVec 64 → Prop}
    (hX : ∀ q, X q → InRange base size q ∨ InRange (W m) (stack + 296) q ∨ d.dmem.get? q = none) :
    ¬X (B m + BitVec.ofNat 64 j) := by
  by_cases h24 : 24 ≤ j
  · exact frame_miss hpre hk (o := 0) (.inl (by omega_only [h24])) h16 hj2 (by decide) fun q hq => .inr (hX q hq)
  · exact frame_miss hpre hk (o := 296) (.inr (by omega_only [h24])) h16 hj2 (by decide) fun q hq => .inr (hX q hq)

/-- A callee frame of the registry, the window and fresh bytes, as `keep`'s side condition. -/
theorem callX {m d : MachineData} (hpre : Pre m) {X : BitVec 64 → Prop}
    (hX : ∀ q, X q → InRange base size q ∨ InRange (W m) (stack + 296) q ∨ d.dmem.get? q = none) :
    ∀ q, X q → (m.dmem.get? q).isSome ∨ d.dmem.get? q = none ∨ InRange base size q := fun q hq => by
  rcases hX q hq with h | h | h
  · exact .inr (.inr h)
  · refine .inl (win_some hpre ?_)
    unfold InRange at h ⊢
    omega
  · exact .inr (.inl h)

end

end X86.Pilot.PB
