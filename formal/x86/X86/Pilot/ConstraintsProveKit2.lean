module

public import X86.Pilot.ConstraintsProveKit

/-!
# `constraints::prove`: the steps' kit, part 2

What every cut keeps through writes inside one of the owned blocks (`body_blk`, `heap_blk`), an owned block apart from
the read-only ranges (`apart_new`), and the airs' heights below `n` (`le_maxTau`).
-/

namespace X86.Pilot.ConstraintsProveKit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs X86.Pilot.ConstraintsProveCuts
open X86.Pilot.StackOpenDefs (PSOk PsBytes at')
open X86.Pilot.ConstraintsProvePs (psBytes_congr)

@[expose] public section

/-- A height is at most the maximum. -/
theorem le_maxTau {l : List Air} {a : Air} (h : a ∈ l) : a.tau ≤ maxTau l := by
  unfold maxTau
  suffices key : ∀ (xs : List Nat) (acc : Nat), ∀ x ∈ xs, x ≤ xs.foldl max acc by
    exact key _ 0 _ (List.mem_map_of_mem h)
  intro xs
  induction xs with
  | nil => intro _ _ h; simp at h
  | cons y ys ih =>
    intro acc x hx
    have hmono : ∀ (zs : List Nat) (c : Nat), c ≤ zs.foldl max c := by
      intro zs
      induction zs with
      | nil => intro c; exact Nat.le_refl _
      | cons z zs ihz => intro c; exact Nat.le_trans (Nat.le_max_left c z) (ihz _)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_right acc x) (hmono ys _)
    · exact ih _ x hx

/-- **A block not data memory at the entry is apart from a range that was**, the block not wrapping, neither empty. -/
theorem apart_new {d : DataMem} {r : BitVec 64 × Nat} (hn : NewBlk d 0 0 r) (hrn : NoWrap r.1 r.2) {a : BitVec 64}
    {n : Nat} (hm : Mapped d a n) (hr0 : r.2 ≠ 0) (ha0 : n ≠ 0) : Apart r.1 r.2 a n := by
  unfold NoWrap at hrn
  have han := a.isLt
  unfold Apart
  by_cases hc1 : r.1.toNat + r.2 ≤ a.toNat
  · exact .inl hc1
  by_cases hc2 : a.toNat + n ≤ r.1.toNat
  · exact .inr hc2
  exfalso
  replace hr0 : 0 < r.2 := Nat.pos_of_ne_zero hr0
  replace ha0 : 0 < n := Nat.pos_of_ne_zero ha0
  by_cases h : r.1.toNat ≤ a.toNat
  · have hq := hn (a.toNat - r.1.toNat) (by omega) (by unfold InRange; simp)
    rw [show r.1 + BitVec.ofNat 64 (a.toNat - r.1.toNat) = a + BitVec.ofNat 64 0 by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega] at hq
    have := hm 0 ha0
    rw [hq] at this
    exact absurd this (by simp)
  · have hq := hn 0 hr0 (by unfold InRange; simp)
    have := hm (r.1.toNat - a.toNat) (by omega)
    rw [show a + BitVec.ofNat 64 (r.1.toNat - a.toNat) = r.1 + BitVec.ofNat 64 0 by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega,
      hq] at this
    exact absurd this (by simp)

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [XHost] in
/-- A byte of an owned block is not data memory at the entry. -/
theorem blk_new {d : DataMem} {bs : List (BitVec 64 × Nat)} (hH : Heap K m d bs) {r : BitVec 64 × Nat}
    (hr : r ∈ bs) {q : BitVec 64} (hq : InRange r.1 r.2 q) : m.dmem.get? q = none := by
  have hnw := (hH.map r hr).2
  unfold NoWrap at hnw
  have e : r.1 + BitVec.ofNat 64 (q - r.1).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have := hH.new r hr (q - r.1).toNat hq (by unfold InRange; simp)
  rwa [e] at this

omit [XHost] in
/-- An owned block apart from the writable ranges where both are nonempty. -/
theorem blk_wr {d : DataMem} {bs : List (BitVec 64 × Nat)} (hH : Heap K m d bs) {r w : BitVec 64 × Nat}
    (hr : r ∈ bs) (hw : w ∈ wrL K m) (h1 : r.2 ≠ 0) (h2 : w.2 ≠ 0) : Apart r.1 r.2 w.1 w.2 := by
  have hs := hH.sep
  unfold ADCallees.Sep at hs
  rw [List.pairwise_append] at hs
  exact hs.2.2 r hr w hw h1 h2

/-- **What every cut keeps, through writes inside an owned block.** -/
theorem body_blk (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st) {bs : List (BitVec 64 × Nat)}
    (hH : Heap K m st.data.dmem bs) {r : BitVec 64 × Nat} (hr : r ∈ bs) {d' : MachineData} {pc : Int64}
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d'.dmem X) (hX : ∀ q, X q → InRange r.1 r.2 q)
    (hk : Kept st.data.dmem d'.dmem) (hdf : d'.df = st.data.df) (hsp : rspOf d' = G m)
    (hbp : reg d' .rbp = SA m + 40#64) : Body K m ⟨d', pc⟩ := by
  obtain ⟨h1, h2, h3, hw, hs, -⟩ := geo hpre
  have hnw := (hH.map r hr).2
  unfold NoWrap at hnw
  -- The block misses every writable range.
  have miss : ∀ w ∈ wrL K m, w.1.toNat + w.2 ≤ 2 ^ 64 → ∀ q, X q → ¬InRange w.1 w.2 q := by
    intro w hw' hwn q hq hin
    have hq' := hX q hq
    have hr0 : r.2 ≠ 0 := by intro h0; unfold InRange at hq'; omega
    have hw0 : w.2 ≠ 0 := by intro h0; unfold InRange at hin; omega
    have hA := blk_wr hH hr hw' hr0 hw0
    unfold Apart at hA
    rw [inRange_iff (by omega)] at hq' hin
    omega
  have hst : (W K m).toNat + (stack + K + 8) ≤ 2 ^ 64 := (hpre.wMap (Stack K m) (by simp)).2
  have hps : (psP m).toNat + 280 ≤ 2 ^ 64 := (hpre.wMap (psP m, 280) (by simp)).2
  have hlv : ∀ q, live d'.dmem q = live st.data.dmem q :=
    live_eq hf fun i hi hx => miss (base, size) (by simp [wrL]) AllocModel.base_nw _ hx
      (by rw [inRange_iff AllocModel.base_nw]; have := AllocModel.base_nw; unfold NoWrap at this
          rw [toNat_add_ofNat _ _ (by omega)]; omega)
  have hpw : ∀ o, o + 8 ≤ 280 → word d'.dmem (psP m + BitVec.ofNat 64 o) =
      word st.data.dmem (psP m + BitVec.ofNat 64 o) := fun o ho => hf.word fun i hi hx => by
    refine miss (psP m, 280) (by simp [wrL]) hps _ hx ?_
    show InRange (psP m) 280 _
    rw [inRange_iff hps, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
    omega
  have hv : ∀ o e, o + 24 ≤ 280 → VecAt st.data.dmem (at' (psP m) o) e → VecAt d'.dmem (at' (psP m) o) e :=
    fun o _ ho h => h.keep (hpw o (by omega))
      (by unfold ptrAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hpw (o + 8) (by omega))
      (by unfold lenAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add, hpw (o + 16) (by omega)]) hlv hk
  have hps : ∀ q, PsBytes st.data.dmem (psP m) q → d'.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => hf q fun hx => hH.ps r hr q hq (hX q hx)
  refine ⟨hsp, hbp, hB.saves.keep hf fun p hp i hi hx => ?_, hdf.trans hB.df, ?_, hB.ko.trans hk, ?_,
    ⟨hv 232 16 (by decide) hB.psOk.stream, hv 256 24 (by decide) hB.psOk.merkle⟩,
    fun q hq => hB.psSt q ((psBytes_congr hps q).mp hq)⟩
  · have hp1 : p.1 ≤ 48 := by
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    refine miss (Stack K m) (by simp [wrL]) hst _ hx ?_
    show InRange (W K m) (stack + K + 8) _
    rw [inRange_iff hst, toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
      toNat_add_ofNat _ _ (by omega)]
    omega
  · exact (hB.fr.trans hf).mono fun q h => h.elim id fun hx => .inr (.inl (blk_new hH hr (hX q hx)))
  · intro q hq hn
    rw [hlv q]
    exact hB.lv q hq hn

omit [XHost] in
/-- **The owned blocks, through writes inside one of them.** -/
theorem heap_blk {d d' : DataMem} {bs : List (BitVec 64 × Nat)} (hH : Heap K m d bs) {r : BitVec 64 × Nat}
    (hr : r ∈ bs) {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ q, X q → InRange r.1 r.2 q)
    (hk : Kept d d') : Heap K m d' bs := by
  have hnw := (hH.map r hr).2
  unfold NoWrap at hnw
  have hlv : ∀ q, live d' q = live d q := live_eq hf fun i hi hx => by
    have hq' := hX _ hx
    have hr0 : r.2 ≠ 0 := by intro h0; unfold InRange at hq'; omega
    have hA := blk_wr hH hr (w := (base, size)) (by simp [wrL]) hr0 (by show size ≠ 0; omega)
    have bn := AllocModel.base_nw
    unfold Apart at hA
    unfold NoWrap at bn
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hq'
    simp only at hA
    omega
  have hps : ∀ q, PsBytes d (psP m) q → d'.get? q = d.get? q := fun q hq => hf q fun hx => hH.ps r hr q hq (hX q hx)
  exact ⟨hH.sep, hH.new, fun r hr => ⟨(hH.map r hr).1.of_kept hk, (hH.map r hr).2⟩,
    fun r hr hn => (hlv _).trans (hH.live r hr hn), fun r' hr' q hq => hH.ps r' hr' q ((psBytes_congr hps q).mp hq)⟩

end

end

end X86.Pilot.ConstraintsProveKit
