module

public import ProverAsm.Bus.X64.Products.Slots.Effect
public import ProverAsm.Runtime.Footprint

/-!
# A slot job is admissible: disjoint per-slot writes

`drain`'s return on a job without data races (`DrainReturnAt`) asks of a job's effect that it
be confined to footprints (`Confined`), that concurrent claims not race (`RaceFree`) and that the
invariant read no footprint (`InvFrame`), for every claim, also those no dispatch makes. A slot job's
effect (`slotJobEff`) writes its worker's slot, which for a worker past the slots is no slot at all,
so the dispatch takes it on the claims a dispatch makes alone (`slotGEff`): `JobSpec` cannot tell the
two apart (`jobSpec_congr`).

A claim of a dispatch writes its worker's slot and its tasks' outputs (`slotGW`). Two concurrent
claims run on different workers, whose slots are apart in the slots' array (`slotB_apart`), and on
different tasks, whose outputs are apart (`OutsApart`); the outputs miss the slots. So they do not
race (`slot_raceFree`) and commute (`slot_commute`). The job's invariant reads the environment's
words, the `tls_index`, the constants and the inputs, none of which a claim writes (`slot_invFrame`).
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit LeanVM.Parameters

@[expose] public section

/-- A slot job's claim, on the claims a dispatch of `n` tasks makes; nothing on the others. -/
def slotGEff (y : SlotView) (n : Nat) (val : Nat → List E) (out : Nat → DataMem → DataMem)
    (c : Claim) (d : DataMem) : DataMem :=
  if c.start < c.stop ∧ c.stop ≤ n ∧ c.worker < y.T then slotJobEff y val out c d else d

/-- The bytes a claim of a dispatch of `n` tasks writes. -/
def slotGW (y : SlotView) (n : Nat) (outW : Nat → BitVec 64 → Prop) (c : Claim) (p : BitVec 64) :
    Prop :=
  ClaimOf y.T n c ∧ slotW y outW c p

/-- The tasks' outputs are apart from each other and from the slots. -/
structure OutsApart (y : SlotView) (outW : Nat → BitVec 64 → Prop) : Prop where
  slots : ∀ i p, outW i p → ¬ y.Slots p
  apart : ∀ i j p, i ≠ j → outW i p → ¬ outW j p

end

public section

/-- **`JobSpec` sees an effect only on the claims a dispatch makes.** -/
theorem jobSpec_congr [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {job : Job}
    {cell : BitVec 64} {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {Ready : Claim → DataMem → Prop}
    {eff eff' : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
    {H : DataMem → List (BitVec 64 × Nat)} (h : JobSpec rt S T tbs off job cell Inv J Ready eff Same H)
    (he : ∀ c, ClaimOf T job.tasks c → eff c = eff' c) :
    JobSpec rt S T tbs off job cell Inv J Ready eff' Same H := by
  intro hcg c hc σ lines
  have := h hcg c hc σ lines
  simpa only [ClaimPost, he c hc] using this

namespace SlotView

variable {y : SlotView}

/-- A slot's bytes are in the slots' array. -/
theorem slotB_in (hst : 8 + 24 * y.k ≤ y.stride) {w : Nat} (hw : w < y.T) {p : BitVec 64} (h : y.SlotB w p) : y.Slots p := by
  have : y.stride * w + y.stride ≤ y.stride * y.T := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hw
  unfold SlotB slot InRange off at h
  unfold Slots InRange
  bv_omega

/-- Two workers' slots are apart. -/
theorem slotB_apart (hst : 8 + 24 * y.k ≤ y.stride) (hnw : y.slots.toNat + y.stride * y.T < 2 ^ 64)
    {w w' : Nat} (hw : w < y.T) (hw' : w' < y.T) (hne : w ≠ w') {p : BitVec 64}
    (h : y.SlotB w p) : ¬ y.SlotB w' p := by
  intro h'
  unfold SlotB slot InRange off at h h'
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have : y.stride * w + y.stride ≤ y.stride * w' := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hl
    have : y.stride * w' + y.stride ≤ y.stride * y.T := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hw'
    bv_omega
  · have : y.stride * w' + y.stride ≤ y.stride * w := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hl
    have : y.stride * w + y.stride ≤ y.stride * y.T := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hw
    bv_omega

end SlotView

section
variable {y : SlotView} {n : Nat} {val : Nat → List E} {out : Nat → DataMem → DataMem}
  {outW : Nat → BitVec 64 → Prop}

/-- A byte a claim of a dispatch writes is a slot's or an output's. -/
theorem slotGW_cases (hst : 8 + 24 * y.k ≤ y.stride)
    {c : Claim} {p : BitVec 64} (h : slotGW y n outW c p) :
    y.Slots p ∨ ∃ i < n, outW i p := by
  obtain ⟨hc, h | ⟨i, -, hi, hw⟩⟩ := h
  · exact .inl (SlotView.slotB_in hst hc.2.2 h)
  · exact .inr ⟨i, by have := hc.2.1; omega, hw⟩

theorem slotGEff_of {c : Claim} (hc : ClaimOf y.T n c) (d : DataMem) :
    slotGEff y n val out c d = slotJobEff y val out c d :=
  ite_eq_left hc

theorem slotGEff_not {c : Claim} (hc : ¬ ClaimOf y.T n c) (d : DataMem) :
    slotGEff y n val out c d = d :=
  ite_eq_right hc

theorem k_lt (hst : 8 + 24 * y.k ≤ y.stride) (hnw : y.slots.toNat + y.stride * y.T < 2 ^ 64)
    {w : Nat} (hw : w < y.T) : 8 + 24 * y.k < 2 ^ 64 := by
  have : y.stride ≤ y.stride * y.T := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- **A dispatch's claims are confined** to their slots and their tasks' outputs, and leave the
thread's `WORKER_ID` word. -/
theorem slot_confined (hst : 8 + 24 * y.k ≤ y.stride) (hnw : y.slots.toNat + y.stride * y.T < 2 ^ 64)
    (h : OutLocal out outW) (ha : OutsApart y outW) {cell : BitVec 64}
    (hcell : ∀ i < 8, ¬ y.Slots (cell + BitVec.ofNat 64 i) ∧ ∀ j < n, ¬ outW j (cell + BitVec.ofNat 64 i)) :
    Confined (slotGEff y n val out) (slotGW y n outW) (slotGW y n outW) cell := by
  refine ⟨fun c d p hp ↦ ?_, fun c d d' hdd p hp ↦ ?_, fun c i hi ↦ ?_⟩
  · by_cases hc : ClaimOf y.T n c
    · rw [slotGEff_of hc]
      exact slotJobEff_same (k_lt hst hnw hc.2.2) h c d fun hw ↦ hp ⟨hc, hw⟩
    · rw [slotGEff_not hc]
  · rw [slotGEff_of hp.1, slotGEff_of hp.1]
    exact slotJobEff_agree (k_lt hst hnw hp.1.2.2) h c
      (fun i q hw hs ↦ ha.slots i q hw (SlotView.slotB_in hst hp.1.2.2 hs))
      (fun q hq ↦ hdd q (.inr ⟨hp.1, hq⟩)) hp.2
  · have hn : ¬ slotGW y n outW c (cell + BitVec.ofNat 64 i) := fun hw ↦ by
      rcases slotGW_cases hst hw with hs | ⟨j, hj, hw⟩
      · exact (hcell i hi).1 hs
      · exact (hcell i hi).2 j hj hw
    exact ⟨hn, hn⟩

/-- **Concurrent claims of a dispatch do not race**: different workers' slots are apart, different
tasks' outputs are apart, and no output is a slot. -/
theorem slot_raceFree (hst : 8 + 24 * y.k ≤ y.stride) (hnw : y.slots.toNat + y.stride * y.T < 2 ^ 64)
    (ha : OutsApart y outW) :
    RaceFree (slotGW y n outW) (slotGW y n outW) (fun _ ↦ False) := by
  intro c c' hcc p ⟨hc, hp⟩ hp'
  have ⟨hc', hp'⟩ : slotGW y n outW c' p := hp'.elim id id
  rcases hp with hs | ⟨i, hi1, hi2, hoi⟩ <;> rcases hp' with hs' | ⟨j, hj1, hj2, hoj⟩
  · exact SlotView.slotB_apart hst hnw hc.2.2 hc'.2.2 hcc.1 hs hs'
  · exact ha.slots j p hoj (SlotView.slotB_in hst hc.2.2 hs)
  · exact ha.slots i p hoi (SlotView.slotB_in hst hc'.2.2 hs')
  · exact ha.apart i j p (by rcases hcc.2 with h | h <;> omega) hoi hoj

/-- **Concurrent claims of a dispatch commute.** -/
theorem slot_commute (hst : 8 + 24 * y.k ≤ y.stride) (hnw : y.slots.toNat + y.stride * y.T < 2 ^ 64)
    (h : OutLocal out outW) (ha : OutsApart y outW) {cell : BitVec 64}
    (hcell : ∀ i < 8, ¬ y.Slots (cell + BitVec.ofNat 64 i) ∧ ∀ j < n, ¬ outW j (cell + BitVec.ofNat 64 i)) :
    Commute (slotGEff y n val out) :=
  commute_of_raceFree (slot_confined hst hnw h ha hcell) (slot_raceFree hst hnw ha)

theorem slotGEff_kept (h : OutLocal out outW) (c : Claim) (d : DataMem) :
    Kept d (slotGEff y n val out c d) := by
  by_cases hc : ClaimOf y.T n c
  · rw [slotGEff_of hc]; exact slotJobEff_kept h c d
  · rw [slotGEff_not hc]; exact fun _ hp ↦ hp

/-- **The job's invariant reads no byte a claim of a dispatch writes**: the outputs are in `W`, and
neither the environment's words nor the `tls_index` are. -/
theorem slot_invFrame [Kraken.Labels] {P : DataMem → Prop} {inputs W : BitVec 64 → Prop}
    (hW : ∀ i < n, ∀ p, outW i p → W p)
    (hwW : ∀ w ∈ y.words, ∀ i < 8, ¬ W (w.1 + BitVec.ofNat 64 i))
    (htW : ∀ i < 16, ¬ W (addrOf tlsIndex + BitVec.ofNat 64 i)) :
    InvFrame (fun d ↦ y.Inv d ∧ RodataIn d ∧ Reads inputs P d ∧
      (∀ p, inputs p ∨ RodataBytes p → ¬ y.Slots p ∧ ¬ W p) ∧ (∀ p, W p → ¬ y.Slots p) ∧
      ∀ p, inputs p ∨ W p → (d.get? p).isSome) (slotGW y n outW) := by
  intro d d' ⟨hI, hR, hRd, hap, hWs, hm⟩ hk hs
  obtain ⟨hwords, hsm, hsnw, hst, htls, htlsS, hnw16, hnw24⟩ := hI
  have hout : ∀ p, ¬ y.Slots p → ¬ W p → d'.get? p = d.get? p := fun p h1 h2 ↦
    hs p fun ⟨c, hc⟩ ↦ (slotGW_cases hst hc).elim h1 fun ⟨i, hi, hw⟩ ↦ h2 (hW i hi p hw)
  refine ⟨⟨fun w hw ↦ ⟨(hwords w hw).1.of_agree fun i hi ↦
      hout _ ((hwords w hw).2.2 i hi) (hwW w hw i hi), (hwords w hw).2.1, (hwords w hw).2.2⟩,
    fun i hi ↦ hk _ (hsm i hi), hsnw, hst,
    ⟨fun i hi ↦ hk _ (htls.1 i hi), htls.2.1, htls.2.2.of_agree fun i hi ↦ ?_⟩, htlsS, hnw16, hnw24⟩,
    fun t ht ↦ ?_, fun d'' hd'' ↦ hRd d'' fun p hp ↦
      (hd'' p hp).trans (hout p (hap p (.inl hp)).1 (hap p (.inl hp)).2),
    hap, hWs, fun p hp ↦ hk p (hm p hp)⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hout _ (htlsS (8 + i) (by omega)) (htW (8 + i) (by omega))
  · obtain ⟨hb, hnw', hal⟩ := hR t ht
    refine ⟨fun i hi ↦ ?_, hnw', hal⟩
    have hr : RodataBytes ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) :=
      ⟨_, List.mem_map.mpr ⟨t, ht, rfl⟩, inRange_off_self hi⟩
    rw [hout _ (hap _ (.inr hr)).1 (hap _ (.inr hr)).2]
    exact hb i hi

end

end

end ProverAsm.Bus.X64.Products
