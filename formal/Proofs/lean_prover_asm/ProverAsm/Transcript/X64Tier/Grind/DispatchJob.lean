module

public import ProverAsm.Transcript.X64Tier.Grind.DispatchIface
public import ProverAsm.Runtime.Footprint
public import ProverAsm.Runtime.Hole
import ProverAsm.Heavy

/-!
# `grind`'s window job, for `drain`

The job a window's dispatch publishes (`grindJob data`, the closure's environment at `data`) runs
`find_first`'s claims: a claim's effect (`grindEff`) puts in `best`'s 8 bytes the claim's scan
`findClaim` of its tasks from `best`'s word. Claims write only `best`, read its word and the job's
other bytes (`GrindJ`), so concurrent claims race only on `best`, an aligned 8-byte word that the
closure accesses by its `lock cmpxchg` and aligned loads; they
commute because their scans do (`findClaim_commute`, `grindEff_commute`).

- `word_runClaims`: the claims run in any order leave in `best` their scans from its word.

`ClaimSafe` proves that each claim is safe on the machine, `ClaimDispatch` that a dispatch of the job runs all of them.
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Transcript
  ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Keccak LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Runtime (inRange_add not_inRange_of_apart StackOk.mono rtStep_of_offRt)

@[expose] public section

/-! ## The effect -/

/-- **A claim's effect**: `best`'s 8 bytes take the claim's scan of its tasks from `best`'s word. -/
def grindEff (pred : Nat → Bool) (best : BitVec 64) (c : Claim) (d : DataMem) : DataMem :=
  writeBytes d best (fun i ↦ UInt8.ofNat (findClaim pred c (wordOf d best 8) / 256 ^ i)) 8

/-- A claim's footprint: `best`'s 8 bytes. -/
def grindW (best : BitVec 64) (_ : Claim) (q : BitVec 64) : Prop := InRange best 8 q

end

public section

theorem findScan_le (pred : Nat → Bool) :
    ∀ (l : List Nat) (b : Nat), ProverAsm.Runtime.findScan pred l b ≤ b
  | [], _ => Nat.le_refl _
  | i :: is, b => by
    unfold ProverAsm.Runtime.findScan
    split
    · exact Nat.le_refl _
    · split
      · exact Nat.min_le_left _ _
      · exact findScan_le pred is b

/-- The closure's scan (`TranscriptTier.findScan`) is `find_first`'s (`Runtime.findScan`). -/
theorem findScan_eq_tier (pred : Nat → Bool) :
    ∀ (l : List Nat) (b : Nat), TranscriptTier.findScan pred l b = ProverAsm.Runtime.findScan pred l b
  | [], _ => rfl
  | i :: is, b => by
    simp only [TranscriptTier.findScan, ProverAsm.Runtime.findScan, findScan_eq_tier pred is b]

theorem get?_grindEff (pred : Nat → Bool) (best : BitVec 64) (c : Claim) (d : DataMem)
    (q : BitVec 64) : (grindEff pred best c d).get? q =
      if (q - best).toNat < 8 then
        some (UInt8.ofNat (findClaim pred c (wordOf d best 8) / 256 ^ (q - best).toNat))
      else d.get? q := by
  unfold grindEff
  rw [get?_writeBytes _ _ _ _ _ (by omega)]

theorem get?_grindEff_in (pred : Nat → Bool) (best : BitVec 64) (c : Claim) (d : DataMem)
    {q : BitVec 64} (hq : InRange best 8 q) : (grindEff pred best c d).get? q =
      some (UInt8.ofNat (findClaim pred c (wordOf d best 8) / 256 ^ (q - best).toNat)) := by
  rw [get?_grindEff]
  split
  · rfl
  · exact absurd hq ‹_›

theorem get?_grindEff_out (pred : Nat → Bool) (best : BitVec 64) (c : Claim) (d : DataMem)
    {q : BitVec 64} (hq : ¬ InRange best 8 q) : (grindEff pred best c d).get? q = d.get? q := by
  rw [get?_grindEff]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hq

theorem sub_self_add (a : BitVec 64) {i : Nat} (hi : i < 8) : (a + BitVec.ofNat 64 i - a).toNat = i := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- **The effect's word**: `best` holds the claim's scan from its word. -/
theorem wordAt_grindEff (pred : Nat → Bool) (best : BitVec 64) (c : Claim) (d : DataMem) :
    WordAt (grindEff pred best c d) best 8 (findClaim pred c (wordOf d best 8)) := by
  refine wordAt_of_digits (Nat.lt_of_le_of_lt (findScan_le _ _ _)
    (ProverX64V3Clmul.Trace.wordOf_lt' _ _ _)) fun i hi ↦ ?_
  rw [get?_grindEff_in _ _ _ _ (inRange_add (by decide) hi), sub_self_add best hi]

theorem sameOutside_grindEff (pred : Nat → Bool) (best : BitVec 64) (c : Claim) (d : DataMem) :
    SameOutside d (grindEff pred best c d) (InRange best 8) := fun _ hq ↦
  get?_grindEff_out _ _ _ _ hq

theorem kept_grindEff (pred : Nat → Bool) (best : BitVec 64) (c : Claim) (d : DataMem) :
    Kept d (grindEff pred best c d) :=
  kept_writeBytes _ _ _ _

/-- Two memories that agree outside `best` and hold the same word there are the same. -/
theorem eq_of_best {best : BitVec 64} {d d' : DataMem} {v : Nat}
    (hs : SameOutside d d' (InRange best 8)) (hd : WordAt d best 8 v) (hd' : WordAt d' best 8 v) :
    d' = d :=
  Std.ExtHashMap.ext_getElem? fun q ↦ by
    rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    by_cases hq : InRange best 8 q
    · obtain ⟨i, hi, rfl⟩ : ∃ i < 8, q = best + BitVec.ofNat 64 i :=
        ⟨_, hq, (ProverX64V3Clmul.Runtime.addr_of_sub' _ _).symm⟩
      rw [hd'.byte hi, hd.byte hi]
    · exact hs q hq

/-- **Concurrent claims commute**: both write `best`, and their scans commute. -/
theorem grindEff_commute (pred : Nat → Bool) (best : BitVec 64) : Commute (grindEff pred best) := by
  intro c c' hc d
  have w1 := wordAt_grindEff pred best c' (grindEff pred best c d)
  have w2 := wordAt_grindEff pred best c (grindEff pred best c' d)
  rw [(wordAt_grindEff pred best c d).2] at w1
  rw [(wordAt_grindEff pred best c' d).2, ← findClaim_commute pred c c' hc] at w2
  refine (eq_of_best (d := grindEff pred best c (grindEff pred best c' d)) ?_ w2 w1)
  intro q hq
  rw [sameOutside_grindEff _ _ _ _ q hq, sameOutside_grindEff _ _ _ _ q hq,
    sameOutside_grindEff _ _ _ _ q hq, sameOutside_grindEff _ _ _ _ q hq]

/-- **The claims' run on `best`**: in any order, `best` holds the claims' scans from its word,
and nothing else changes. -/
theorem word_runClaims (pred : Nat → Bool) (best : BitVec 64) :
    ∀ (π : List Claim) (d : DataMem), Mapped d best 8 →
      WordAt (runClaims (grindEff pred best) π d) best 8
          (runClaims (findClaim pred) π (wordOf d best 8)) ∧
        SameOutside d (runClaims (grindEff pred best) π d) (InRange best 8) ∧
        Kept d (runClaims (grindEff pred best) π d) := by
  -- Unfold `runClaims` by its equations only, so that the kernel compares no `runClaims` heads.
  intro π
  induction π with
  | nil =>
    intro d hm
    rw [runClaims.eq_1, runClaims.eq_1]
    exact ⟨⟨hm, rfl⟩, fun _ _ ↦ rfl, fun _ h ↦ h⟩
  | cons c π ih =>
    intro d hm
    have hw := wordAt_grindEff pred best c d
    obtain ⟨h1, h2, h3⟩ := ih _ hw.1
    rw [hw.2] at h1
    rw [runClaims.eq_2, runClaims.eq_2]
    exact ⟨h1, fun q hq ↦ (h2 q hq).trans (sameOutside_grindEff _ _ _ _ q hq),
      fun q h ↦ h3 q (kept_grindEff _ _ _ _ q h)⟩

end

/-! ## The job's invariant across a claim -/

public section

variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- Byte `i` of `n` bytes from `a`, for `n` up to `2^64`. -/
theorem inRange_add' {a : BitVec 64} {n i : Nat} (hi : i < n) (hn : n ≤ 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- **The job's invariant survives a change of memory** that keeps data memory mapped and the bytes
of what the closure reads and of the tables. -/
theorem grindInv_of_agree {data : BitVec 64} {e : GrindEnv} {tmpl : KeccakState} {pos bits w : Nat}
    {d d' : DataMem} (h : GrindInv data e tmpl pos bits w d) (hk : Kept d d')
    (hag : ∀ r ∈ e.reads data ++ tableRegions firstNonceTables, ∀ i < r.2,
      d'.get? (r.1 + BitVec.ofNat 64 i) = d.get? (r.1 + BitVec.ofNat 64 i)) :
    GrindInv data e tmpl pos bits w d' := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, hb, ht, hp, hbi, hw, hd⟩ := h
  -- A word of one of the closure's reads, at offset `o`, or at its start.
  have R : ∀ (a : BitVec 64) (n : Nat), (a, n) ∈ e.reads data → ∀ (o k v : Nat), o + k ≤ n →
      WordAt d (a + BitVec.ofNat 64 o) k v → WordAt d' (a + BitVec.ofNat 64 o) k v :=
    fun a n ha o k v hok hw ↦ hw.of_agree fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hag _ (List.mem_append_left _ ha) _ (by omega)
  have R0 : ∀ (a : BitVec 64) (n : Nat), (a, n) ∈ e.reads data → ∀ (k v : Nat), k ≤ n →
      WordAt d a k v → WordAt d' a k v := fun a n ha k v hok hw ↦ by
    have := R a n ha 0 k v (by omega) (by rw [BitVec.add_zero]; exact hw)
    rwa [BitVec.add_zero] at this
  have hl : (lanesBytes tmpl).length = 200 := by simp [lanesBytes, wordBytes]
  refine ⟨⟨R0 data 16 (by simp [GrindEnv.reads]) _ _ (by decide) h1,
      R data 16 (by simp [GrindEnv.reads]) 8 8 _ (by decide) h2,
      R0 e.ctx 16 (by simp [GrindEnv.reads]) _ _ (by decide) h3,
      R e.ctx 16 (by simp [GrindEnv.reads]) 8 8 _ (by decide) h4,
      R0 e.window 8 (by simp [GrindEnv.reads]) _ _ (by decide) h5,
      R0 e.inner 24 (by simp [GrindEnv.reads]) _ _ (by decide) h6,
      R e.inner 24 (by simp [GrindEnv.reads]) 8 8 _ (by decide) h7,
      R e.inner 24 (by simp [GrindEnv.reads]) 16 8 _ (by decide) h8,
      fun i hi ↦ (hag (e.template, 200) (List.mem_append_left _ (by simp [GrindEnv.reads])) i
        (by rw [hl] at hi; exact hi)).trans (h9 i hi),
      R0 e.lane 8 (by simp [GrindEnv.reads]) _ _ (by decide) h10,
      R0 e.bits 1 (by simp [GrindEnv.reads]) _ _ (by decide) h11⟩,
    fun i hi ↦ hk _ (hb i hi), fun t htt ↦ ?_, hp, hbi, hw, hd⟩
  obtain ⟨hby, hnw, hal⟩ := ht t htt
  exact ⟨fun i hi ↦ (hag _ (List.mem_append_right _ (List.mem_map.mpr ⟨t, htt, rfl⟩)) i hi).trans
    (hby i hi), hnw, hal⟩

end

/-! ## The closure's stack -/

public section

/-- The closure's scratch stack is within a larger one's. -/
theorem scratchRet_mono {m : MachineData} {S S' : Nat} (hst : StackOk m S) (hle : S' ≤ S)
    {q : BitVec 64} (h : scratchRet m S' q) : scratchRet m S q := by
  have h1 := hst.1
  have hr := (rspOf m).isLt
  unfold scratchRet InRange at *
  have e : ∀ X, X ≤ S → (rspOf m - BitVec.ofNat 64 X).toNat = (rspOf m).toNat - X := fun X hX ↦ by
    have hX : X < 2 ^ 64 := by omega
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hX]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hX]
  rw [BitVec.toNat_sub, e S' hle] at h
  rw [BitVec.toNat_sub, e S le_rfl]
  have := q.isLt
  omega

end

#guard_axioms word_runClaims

end ProverAsm.Transcript.X64Tier.Grind
