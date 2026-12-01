module

public import X86.Pilot.DigHDefs

/-!
# `hints::digit_hints`: what every point keeps

`DigM m g d`: the vector at the frame's header against the entry (`VecRel` from no block), its elements the first
`g` groups', every byte outside the registry, the stack and the current block the entry's. `RO m a n`: a range the
function only reads (the codeword, the tables), whose bytes stay the entry's (`RO.get`). The frame's environment
(`E1`), and a walk writing only the call slot (`DigM.slot`, `words_slot`).
-/

namespace X86.Pilot.DigH

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.DigHWalks

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The memory after `g` groups**. -/
structure DigM (m : MachineData) (g : Nat) (d : DataMem) : Prop where
  vr : VecRel m.dmem d (hv m) 16 8 0
  els : elems d (ptrAt d (hv m)) 2 (lenAt d (hv m)) = pre m g
  fr : SameOutside m.dmem d fun q => InRange base size q ∨ InRange (W m) (stack + 312) q ∨
    InRange (ptrAt d (hv m)) (capAt d (hv m) * 16) q

theorem DigM.kept {m : MachineData} {g : Nat} {d : DataMem} (h : DigM m g d) : Kept m.dmem d :=
  fun q hq => h.vr.ko q not_in0 hq

theorem DigM.len {m : MachineData} {g : Nat} {d : DataMem} (h : DigM m g d) : lenAt d (hv m) = g := by
  have := congrArg List.length h.els
  simpa [elems, pre] using this

/-- A range the function only reads. -/
structure RO (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  M : Mapped m.dmem a n
  N : NoWrap a n
  G : Apart a n base size
  W : Apart a n (W m) (stack + 320)

omit [AllocModel] [XHostV] in
theorem nin0' {a b : BitVec 64} {n N k i : Nat} (ha : NoWrap a n) (hb : NoWrap b N) (hA : Apart a n b N)
    (hk : k ≤ N) (hi : i < n) : ¬InRange b k (a + BitVec.ofNat 64 i) :=
  not_inRange_of_apart (hA.mono (Nat.le_refl _) hk) ha (hb.mono hk) hi

theorem geo {m : MachineData} (hpre : Pre m) : (B m).toNat = (rspOf m).toNat - 96 ∧
    (W m).toNat = (rspOf m).toNat - (stack + 312) ∧ stack + 312 ≤ (rspOf m).toNat ∧
    (W m).toNat + (stack + 320) ≤ 2 ^ 64 := by
  have h0 := hpre.stk.sp
  have w0 := hpre.stk.wNw
  unfold NoWrap at w0
  exact ⟨toNat_below (by omega), toNat_below h0, h0, w0⟩

theorem wNw {m : MachineData} (hpre : Pre m) : NoWrap (W m) (stack + 320) := by
  have := hpre.stk.wNw
  unfold NoWrap at this ⊢
  unfold W
  omega

theorem wMap {m : MachineData} (hpre : Pre m) : Mapped m.dmem (W m) (stack + 320) :=
  fun i hi => hpre.stk.wMap i (by omega)

theorem wG {m : MachineData} (hpre : Pre m) : Apart (W m) (stack + 320) base size := by
  have := hpre.stk.wG
  unfold Apart at this ⊢
  unfold W
  omega

/-- A byte of data memory at the entry is not in the current block. -/
theorem cur_not {m : MachineData} {g : Nat} {d : DataMem} (h : DigM m g d) {q : BitVec 64}
    (hs : (m.dmem.get? q).isSome) : ¬InRange (ptrAt d (hv m)) (capAt d (hv m) * 16) q := fun hin => by
  obtain ⟨j, hj, rfl⟩ := in_split hin
  rw [h.vr.nb j hj not_in0] at hs
  exact absurd hs (by decide)

theorem RO.get {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hr : RO m a n) {g : Nat} {d : DataMem}
    (h : DigM m g d) : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = m.dmem.get? (a + BitVec.ofNat 64 i) :=
  fun i hi => h.fr _ fun hq => by
    rcases hq with hq | hq | hq
    · exact nin0' hr.N base_nw hr.G (Nat.le_refl _) hi hq
    · exact nin0' hr.N (wNw hpre) hr.W (by omega) hi hq
    · exact cur_not h (hr.M i hi) hq

theorem RO.word {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hr : RO m a n) {g : Nat} {d : DataMem}
    (h : DigM m g d) {o : Nat} (ho : o + 8 ≤ n) : X86.word d (a + BitVec.ofNat 64 o) =
      X86.word m.dmem (a + BitVec.ofNat 64 o) :=
  word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hr.get hpre h (o + i) (by omega)

theorem ro_cw {m : MachineData} (hpre : Pre m) : RO m (cwOf m) (lenOf m) := ⟨hpre.cM, hpre.cN, hpre.cG, hpre.cW⟩
theorem ro_lo {m : MachineData} (hpre : Pre m) : RO m GPow.loT 524288 := ⟨hpre.lMap, hpre.lNw, hpre.lG, hpre.lW⟩
theorem ro_hi {m : MachineData} (hpre : Pre m) : RO m GPow.hiT 524288 := ⟨hpre.hMap, hpre.hNw, hpre.hG, hpre.hW⟩
theorem ro_m {m : MachineData} (hpre : Pre m) : RO m GPow.mT 8 :=
  ⟨fun i hi => by rw [hpre.mAt i (by simpa [GPow.mBytes] using hi)]; rfl, hpre.mNw, hpre.mG, hpre.mW⟩

/-- `g_pow` reads the entry's tables. -/
theorem gpE_at {m : MachineData} (hpre : Pre m) {g : Nat} {d : DataMem} (h : DigM m g d) (x : BitVec 64) :
    gpE d x = gpE m.dmem x := by
  have he : x.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  unfold gpE
  split
  · next hc => rw [(ro_lo hpre).word hpre h (by omega)]
  · rw [(ro_lo hpre).word hpre h (by omega), (ro_hi hpre).word hpre h (by omega)]

/-- The frame: data memory at every point, not wrapping. -/
theorem B_ok {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (B m) 104 ∧ NoWrap (B m) 104 := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  exact part_ok (wMap hpre) (wNw hpre) hk (by omega) (by omega)

/-- The frame inside the stack. -/
theorem B_in {m : MachineData} (hpre : Pre m) {q : BitVec 64} {lo n : Nat} (hn : lo + n ≤ 96)
    (h : InRange (B m + BitVec.ofNat 64 lo) n q) : InRange (W m) (stack + 312) q := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  unfold InRange at h ⊢
  rw [BitVec.toNat_sub] at h ⊢
  rw [toNat_add_ofNat _ _ (by omega_only [hB, h0, hW, w0, hn])] at h
  have := q.isLt
  omega_only [h, hB, hW, h0, w0, this, hn]

theorem B_in0 {m : MachineData} (hpre : Pre m) {q : BitVec 64} {n : Nat} (hn : n ≤ 96) (h : InRange (B m) n q) :
    InRange (W m) (stack + 312) q :=
  B_in hpre (lo := 0) (n := n) (by omega) (by rw [BitVec.add_zero]; exact h)

/-- **A walk writing only the call slot** keeps the memory. -/
theorem DigM.slot {m : MachineData} (hpre : Pre m) {g : Nat} {d d' : DataMem} (h : DigM m g d)
    (hf : SameOutside d d' (InRange (B m) 8)) (hk : Kept d d') : DigM m g d' := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have hhw : ∀ o, o + 8 ≤ 24 → X86.word d' (hv m + BitVec.ofNat 64 o) = X86.word d (hv m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun i hi hq => by
      unfold hv at hq
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        inRange_iff (by omega_only [hB, h0, hW, w0]), toNat_add_ofNat _ _ (by omega_only [hB, h0, hW, w0, ho, hi])]
        at hq
      omega_only [hq, ho, hi]
  have hc : X86.word d' (hv m) = X86.word d (hv m) := by
    have := hhw 0 (by decide)
    rwa [BitVec.add_zero] at this
  have hp : ptrAt d' (hv m) = ptrAt d (hv m) := hhw 8 (by decide)
  have hl : lenAt d' (hv m) = lenAt d (hv m) := by unfold lenAt; rw [hhw 16 (by decide)]
  have hcap : capAt d' (hv m) = capAt d (hv m) := by unfold capAt; rw [hc]
  have hlv : ∀ q, live d' q = live d q := MallocKit.live_eq hf fun i hi hq =>
    nin0' (n := size) base_nw (wNw hpre) (wG hpre).symm (by omega_only []) hi (B_in0 hpre (by decide) hq)
  refine ⟨h.vr.keep hc hp (by rw [hl]; exact h.vr.vec.le) hlv hk, ?_, (h.fr.trans hf).mono fun q hq => ?_⟩
  · rw [hp, hl, elems_keep hf fun i hi hq => ?_]
    · exact h.els
    have hle := h.vr.vec.le
    have hc0 : capAt d (hv m) ≠ 0 := by omega
    obtain ⟨-, -, -, o4, -, -⟩ := h.vr.vec.own hc0
    obtain ⟨j, hj, hj'⟩ := in_split (B_in0 hpre (by decide) hq)
    have hs : (m.dmem.get? (ptrAt d (hv m) + BitVec.ofNat 64 i)).isSome := by
      rw [hj']; exact wMap hpre j (by omega)
    exact cur_not h hs (inRange_add o4 (by omega))
  · rcases hq with (hq | hq | hq) | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (by rw [hp, hcap]; exact hq))
    · exact .inr (.inl (B_in0 hpre (by decide) hq))

end

end X86.Pilot.DigH
