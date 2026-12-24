module

public import ProverAsm.Layout.FillJob.Inv
public import ProverAsm.Heavy

/-!
# A fill's claim's postcondition

`fill_claimPost`: a fill trampoline's claim, which leaves the claim's rows of the windows the
effect's (`fillEff`), the other windows' bytes as they were, `TABLES` in place (built or not, its
buffers off the job's bytes and the windows, as built if it was), and every other byte as it was
outside `RtFrame`, meets `ClaimPost` with `FillSame`.

The memory `JobSpec` asks for (`d`, `FillSame`-related to the effect, equal to the end's outside
`RtFrame`) is `mixMem K m0 m'`: the end's bytes on `TABLES`' 56, its buffers and the windows, the
start's elsewhere.
-/

namespace ProverAsm.Contract.Layout

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Witness.Tables (TableKind)

@[expose] public section

/-- The bytes of `d2` where `K` holds, of `d1` elsewhere. -/
noncomputable def mixMem (K : BitVec 64 → Prop) (d1 d2 : DataMem) : DataMem :=
  open Classical in d1.filter (fun p _ ↦ !decide (K p)) ∪ d2.filter (fun p _ ↦ decide (K p))

theorem get?_mixMem (K : BitVec 64 → Prop) (d1 d2 : DataMem) (p : BitVec 64) :
    (mixMem K d1 d2).get? p = open Classical in if K p then d2.get? p else d1.get? p := by
  classical
  unfold mixMem
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_filter']
  by_cases h : K p
  · simp only [h, decide_true, Bool.not_true, ite_true]
    cases d2[p]? <;> cases d1[p]? <;> rfl
  · simp only [h, decide_false, Bool.not_false, ite_false]
    cases d2[p]? <;> cases d1[p]? <;> rfl

section
variable [Kraken.Labels] {kind : TableKind} {y : FillEnv} {a : FillArgs} {Fresh : BitVec 64 → Prop} {d0 : DataMem}

/-- **`TABLES` with its buffers' property**: a `TABLES` in place whose buffers (`gPowBlocks`) each
have `L`. -/
theorem gPowTablesMem_of_blocks {d : DataMem} {L : BitVec 64 × Nat → Prop} (h : GPowTablesMem (fun _ ↦ True) d)
    (hL : ∀ b ∈ gPowBlocks d, L b) : GPowTablesMem L d := by
  obtain ⟨h1, h2, h3, h4 | ⟨h0, hk⟩⟩ := h
  · exact ⟨h1, h2, h3, .inl h4⟩
  · refine ⟨h1, h2, h3, .inr ⟨h0, fun k hk2 ↦ ?_⟩⟩
    obtain ⟨buf, cap, a1, a2, a3, a4, -, a6⟩ := hk k hk2
    exact ⟨buf, cap, a1, a2, a3, a4, hL _ (vec_mem_gPowBlocks h0 hk2 a1 a2), a6⟩

/-- `TABLES` in place, its buffers' property weakened. -/
theorem gPowTablesMem_mono {d : DataMem} {L L' : BitVec 64 × Nat → Prop} (h : GPowTablesMem L d)
    (hL : ∀ b, L b → L' b) : GPowTablesMem L' d := by
  obtain ⟨h1, h2, h3, h4 | ⟨h0, hk⟩⟩ := h
  · exact ⟨h1, h2, h3, .inl h4⟩
  · refine ⟨h1, h2, h3, .inr ⟨h0, fun k hk2 ↦ ?_⟩⟩
    obtain ⟨buf, cap, a1, a2, a3, a4, a5, a6⟩ := hk k hk2
    exact ⟨buf, cap, a1, a2, a3, a4, hL _ a5, a6⟩

/-- The bytes the end's memory gives the witness: `TABLES`' 56, its buffers at the end, the
windows. -/
def EndBytes (kind : TableKind) (a : FillArgs) (d : DataMem) (p : BitVec 64) : Prop :=
  T56 p ∨ InRegions (gPowBlocks d) p ∨ InRegions (fillColRegions kind a) p

/-- **A fill's claim's postcondition.** -/
theorem fill_claimPost {S : Nat} {σ0 σ' : RtState} {T : Nat} {lines : Nat → BitVec 64 × Nat} {cl : Claim}
    {m0 m' : MachineData} (hinv : FillInv kind y a Fresh d0 m0.dmem) (hl : FillLayout kind a)
    (htab : GPowTablesMem (fun _ ↦ True) m'.dmem)
    (hap : ∀ b ∈ gPowBlocks m'.dmem, ∀ i < b.2, ¬ FillJ kind y a (b.1 + BitVec.ofNat 64 i) ∧
      ¬ InRegions (fillColRegions kind a) (b.1 + BitVec.ofNat 64 i))
    (hbuilt : gPowBlocks m0.dmem ≠ [] → gPowBlocks m'.dmem = gPowBlocks m0.dmem)
    (hkeep : gPowBlocks m0.dmem ≠ [] → ∀ p, T56 p ∨ InRegions (gPowBlocks m0.dmem) p →
      m'.dmem.get? p = m0.dmem.get? p)
    (hnewF : ∀ b ∈ gPowBlocks m'.dmem, b ∈ gPowBlocks m0.dmem ∨ ∀ i < b.2, Fresh (b.1 + BitVec.ofNat 64 i))
    (hrows : ∀ p, fillW kind a cl p → m'.dmem.get? p = (fillEff kind a cl m0.dmem).get? p)
    (hwin : ∀ p, InRegions (fillColRegions kind a) p → ¬ fillW kind a cl p → m'.dmem.get? p = m0.dmem.get? p)
    (hout : ∀ p, ¬ EndBytes kind a m'.dmem p → ¬ RtFrame S σ0 σ' T lines lines m0 p →
      m'.dmem.get? p = m0.dmem.get? p)
    (hsv : Saved m0 m') (hdf : m'.df = false)
    -- TEMPORARY (decision 11): discharged by FillJobHK. The claim leaves the hole alone.
    (hHole : HoleKept m0 m') :
    ClaimPost S (fillEff kind a) (FillSame kind y a Fresh d0) σ0 σ' T lines lines cl m0 m' := by
  classical
  let K := EndBytes kind a m'.dmem
  let d := mixMem K m0.dmem m'.dmem
  have hd : ∀ p, d.get? p = if K p then m'.dmem.get? p else m0.dmem.get? p := get?_mixMem K _ _
  have hrel0 : FillRel kind y a Fresh d0 m0.dmem := hinv.2.2.2.2.2.2.2.2.1
  have hK : ∀ p, T56 p ∨ InRegions (gPowBlocks m'.dmem) p → d.get? p = m'.dmem.get? p := fun p hp ↦ by
    rw [hd, ite_eq_left (hp.elim .inl fun h ↦ .inr (.inl h))]
  have hb : gPowBlocks d = gPowBlocks m'.dmem := gPowBlocks_agree fun p hp ↦ hK p (.inl hp)
  -- the windows of the height are off `TABLES`' 56 bytes and its buffers
  have winNot56 : ∀ p, InRegions (fillColRegions kind a) p → ¬ T56 p := fun p hp h ↦
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hp (.inr (.inr h))
  have winNotB0 : ∀ p, InRegions (fillColRegions kind a) p → ¬ InRegions (gPowBlocks m0.dmem) p :=
    fun p hp hb ↦ (hrel0.not_blocks hb).2 hp
  have effNot : ∀ p, ¬ fillW kind a cl p → (fillEff kind a cl m0.dmem).get? p = m0.dmem.get? p :=
    fun p h ↦ fillEff_get?_not hl cl m0.dmem h
  have hrelE : FillRel kind y a Fresh d0 (fillEff kind a cl m0.dmem) :=
    hrel0.transfer (fun p hp ↦ effNot p fun hw ↦ by
        have hw' := fillW_windows hw
        rw [show fillWindows kind a = fillColRegions kind a from rfl] at hw'
        exact hp.elim (winNot56 p hw') (winNotB0 p hw'))
      fun q _ _ h3 ↦ effNot q fun hw ↦ h3 (fillW_windows hw)
  have hrelD : FillRel kind y a Fresh d0 d := by
    refine ⟨gPowTablesMem_agree (gPowTablesMem_of_blocks htab hap) hK, fun q h1 h2 h3 ↦ ?_, fun hb0 q h3 ↦ ?_,
      fun hnb b hb' ↦ ?_⟩
    rotate_left
    · -- `TABLES` built at the dispatch's start: built at the claim's, and the claim keeps it and its buffers
      have hag : ∀ p, ¬ InRegions (fillColRegions kind a) p → m0.dmem.get? p = d0.get? p := hrel0.2.2.1 hb0
      have hb0m : TablesBuilt m0.dmem :=
        (tablesBuilt_congr fun p hp ↦ (hag p fun hw ↦ winNot56 p hw hp).symm).mp hb0
      have hkb : ∀ p, T56 p ∨ InRegions (gPowBlocks m0.dmem) p → m'.dmem.get? p = m0.dmem.get? p :=
        hkeep (gPowBlocks_ne_nil hb0m)
      have hbm : gPowBlocks m'.dmem = gPowBlocks m0.dmem := gPowBlocks_agree fun p hp ↦ hkb p (.inl hp)
      rw [← hag q h3, hd]
      split
      · rename_i hK'
        rcases hK' with h | h | h
        · exact hkb q (.inl h)
        · rw [hbm] at h; exact hkb q (.inr h)
        · exact absurd h h3
      · rfl
    · -- `TABLES` not built at the dispatch's start: each buffer is the claim's entry's or new, `Fresh` either way
      rw [hb] at hb'
      exact (hnewF b hb').elim (hrel0.2.2.2 hnb b) id
    rw [hb] at h2
    rw [hd, ite_eq_right (by rintro (h | h | h) <;> contradiction)]
    refine hrel0.2.1 q h1 (fun h ↦ ?_) h3
    by_cases h0 : gPowBlocks m0.dmem = []
    · rw [h0] at h; obtain ⟨_, h, _⟩ := h; cases h
    · rw [← hbuilt h0] at h; exact h2 h
  refine ⟨⟨d, .inr ⟨hrelD, hrelE, fun q hq ↦ ?_⟩, fun p hp ↦ ?_⟩, hsv, hdf, hHole⟩
  · rw [hd, ite_eq_left (.inr (.inr hq))]
    by_cases hw : fillW kind a cl q
    · exact hrows q hw
    · rw [hwin q hq hw, effNot q hw]
  · rw [hd]
    split
    · rfl
    · exact hout p ‹_› hp

/-- **`fill_claimPost`'s hypotheses are satisfiable**: the machine whose memory is the claim's
effect (`fillEff`) and whose registers are the start's meets them, so the postcondition is no
vacuous one. -/
theorem fill_claimPost_witness {S : Nat} {σ0 σ' : RtState} {T : Nat} {lines : Nat → BitVec 64 × Nat}
    {cl : Claim} {m0 : MachineData} (hinv : FillInv kind y a Fresh d0 m0.dmem) (hl : FillLayout kind a) :
    ClaimPost S (fillEff kind a) (FillSame kind y a Fresh d0) σ0 σ' T lines lines cl m0
      { m0 with dmem := fillEff kind a cl m0.dmem, df := false } := by
  have hrel0 : FillRel kind y a Fresh d0 m0.dmem := hinv.2.2.2.2.2.2.2.2.1
  have effNot : ∀ p, ¬ fillW kind a cl p → (fillEff kind a cl m0.dmem).get? p = m0.dmem.get? p :=
    fun p h ↦ fillEff_get?_not hl cl m0.dmem h
  have hwin : ∀ p, fillW kind a cl p → InRegions (fillColRegions kind a) p := fun p h ↦ fillW_windows h
  have hT : ∀ p, T56 p ∨ InRegions (gPowBlocks m0.dmem) p →
      (fillEff kind a cl m0.dmem).get? p = m0.dmem.get? p := fun p hp ↦ effNot p fun hw ↦
    hp.elim (fun h ↦ hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p (hwin p hw) (.inr (.inr h)))
      fun h ↦ (hrel0.not_blocks h).2 (hwin p hw)
  have hb : gPowBlocks (fillEff kind a cl m0.dmem) = gPowBlocks m0.dmem :=
    gPowBlocks_agree fun p hp ↦ hT p (.inl hp)
  refine fill_claimPost (m' := { m0 with dmem := fillEff kind a cl m0.dmem, df := false }) hinv hl
    (gPowTablesMem_mono (gPowTablesMem_agree hrel0.1 hT) fun _ _ ↦ trivial) (fun b hb' i hi ↦ ?_) (fun _ ↦ hb)
    (fun _ ↦ hT) (fun b hb' ↦ .inl (hb ▸ hb'))
    (fun _ _ ↦ rfl) (fun p _ hn ↦ effNot p hn) (fun p hK _ ↦ effNot p fun hw ↦ hK (.inr (.inr (hwin p hw))))
    ⟨fun _ _ ↦ rfl, fun p hp ↦ ?_⟩ rfl (fun p _ hn ↦ ?_)
  · rw [hb] at hb'
    exact gPowBlocks_live hrel0.1 b hb' i hi
  · by_cases hw : fillW kind a cl p
    · obtain ⟨kk, hk⟩ := hw
      show ((fillEff kind a cl m0.dmem).get? p).isSome
      rw [fillEff_eq, get?_wordsEff_of hl.noWrap hl.apart cl m0.dmem hk]; rfl
    · show ((fillEff kind a cl m0.dmem).get? p).isSome
      rw [effNot p hw]; exact hp
  · -- the effect writes only the windows, data memory at the entry
    show ((fillEff kind a cl m0.dmem).get? p).isNone
    by_cases hw : fillW kind a cl p
    · have := hinv.windows_mapped (hwin p hw)
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this
    · rw [effNot p hw]; exact hn

end

#guard_axioms fill_claimPost
#guard_axioms fill_claimPost_witness

end

end ProverAsm.Contract.Layout
