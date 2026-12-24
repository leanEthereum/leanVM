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
closure accesses by its `lock cmpxchg` and aligned loads (`RaceFree` with `A` `best`'s bytes); they
commute because their scans do (`findClaim_commute`, `grindEff_commute`).

- `grind_jobSpec`: the closure's contract (`GrindClaimSpec`) gives the pool's `JobSpec` of the job,
  the runtime unchanged.
- `grind_drain`: `DrainSpecRaceFree` gives `drain`'s return on the job (`DrainPost`), with every
  side condition discharged.
- `word_runClaims`: the claims run in any order leave in `best` their scans from its word.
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

/-- **The job's invariant reads no byte of `best`**: a claim's write keeps it. -/
theorem grindInv_frame {data : BitVec 64} {e : GrindEnv} {tmpl : KeccakState} {pos bits w : Nat} :
    InvFrame (GrindInv data e tmpl pos bits w) (grindW e.best) := by
  intro d d' h hk hs'
  refine grindInv_of_agree h hk fun r hr i hi ↦ hs' _ fun hc ↦ ?_
  obtain ⟨_, hin⟩ := hc
  have hdr : Disjoint [(e.best, 8), r] := h.2.2.2.2.2.2 r hr
  have hap : Apart e.best 8 r.1 r.2 := List.rel_of_pairwise_cons hdr.2 (List.mem_singleton_self _)
  have hnw : NoWrap r.1 r.2 := hdr.1 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  exact not_inRange_of_apart hap (hdr.1 _ (List.mem_cons_self ..)) hnw
    (inRange_add' hi (by unfold NoWrap at hnw; omega)) hin

end

/-! ## The job's contract -/

public section

variable [Host]

omit [Host] in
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

omit [Host] in
theorem scratch_mono {m : MachineData} {S S' : Nat} (hst : StackOk m S) (hle : S' ≤ S)
    {q : BitVec 64} (h : scratch m S' q) : scratch m S q := by
  have h1 := hst.1
  have hr := (rspOf m).isLt
  unfold scratch InRange at *
  have e : ∀ X, X ≤ S → (rspOf m - BitVec.ofNat 64 X).toNat = (rspOf m).toNat - X := fun X hX ↦ by
    have hX : X < 2 ^ 64 := by omega
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hX]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hX]
  rw [BitVec.toNat_sub, e S' hle] at h
  rw [BitVec.toNat_sub, e S le_rfl]
  have := q.isLt
  omega

/-- **The grind job's trampoline meets the pool's contract**: the closure's contract, with a
stack of `S ≥ grindClaimStack` bytes, gives `JobSpec` for the job at `data` with the invariant
`GrindInv`, the job's bytes `GrindJ` and the effect `grindEff`; the runtime is unchanged. -/
theorem grind_jobSpec (hcl : GrindClaimSpec) {rt : Runtime} {S : Nat} (hS : grindClaimStack ≤ S)
    (T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (cell : BitVec 64) (data : BitVec 64)
    (e : GrindEnv) (tmpl : KeccakState) (pos bits w : Nat) :
    JobSpec rt S T tbs off (grindJob data) cell (GrindInv data e tmpl pos bits w) (GrindJ e data)
      (fun _ _ ↦ True) (grindEff (windowPred tmpl pos bits w) e.best) Eq (fun _ ↦ []) := by
  rintro c ⟨-, hcn, -⟩ σ lines m ⟨⟨hrdi, hrsi, hrdx, hst, -, hJ, -, hinv, -, hdf⟩, -, hrt, htls, hoff⟩
  have hdata : reg m .rdi = data := hrdi
  have hpre : GrindClaimPre e tmpl pos bits w (wordOf m.dmem e.best 8) c.start c.stop m := by
    refine ⟨hdf, hrsi, hrdx, hcn, StackOk.mono hst hS, fun p hp ↦ ?_, ?_, ⟨hinv.2.1, rfl⟩⟩
    · rw [hdata]; exact hJ p (scratchRet_mono hst hS hp)
    · rw [hdata]; exact hinv
  refine (hcl e tmpl pos bits w _ c.start c.stop m hpre).mono fun st ⟨hpc, hrsp, hw, hso, hsv, hdf'⟩ ↦
    .inl ⟨hpc, hrsp, σ, lines, ⟨⟨_, rfl, fun q hq ↦ ?_⟩, hsv, hdf',
      HoleKept.of_sameOutside hso fun q hq ↦ hq.elim hinv.2.1.isSome_of_inRange (hst.isSome_of_scratch hS)⟩,
      ?_, jobHeap_nil⟩
  · -- Outside the scratch stack, memory is the effect's.
    have hns : ¬ scratch m grindClaimStack q := fun h ↦ hq (.inl (scratch_mono hst hS h))
    by_cases hb : InRange e.best 8 q
    · obtain ⟨i, hi, rfl⟩ : ∃ i < 8, q = e.best + BitVec.ofNat 64 i :=
        ⟨_, hb, (ProverX64V3Clmul.Runtime.addr_of_sub' _ _).symm⟩
      rw [hw.byte hi, (wordAt_grindEff _ _ c m.dmem).byte hi, findClaim, ← findScan_eq_tier]
      rfl
    · rw [hso q fun h ↦ h.elim hb hns, sameOutside_grindEff _ _ _ _ q hb]
  · refine rtStep_of_offRt hrt htls hsv.2 (W := fun p ↦ GrindJ e data p ∨ scratchRet m S p)
      (fun q hq ↦ hso q fun h ↦ hq (h.elim (fun h ↦ .inl ⟨_, List.mem_cons_self .., h⟩)
        fun h ↦ .inr (scratchRet_mono hst hS (ProverX64V3Clmul.Trace.scratchRet_of_scratch h))))
      hoff

end

/-! ## `drain` on the job -/

public section

variable [Host]

/-- **`drain` on a window's job**: under the pool's contract for race-free jobs and the closure's,
with `best` 8-aligned, the job's bytes off the dispatcher's `WORKER_ID`, `drain` entered as
`DrainPre` with the job's invariant, the runtime's state and the scratches in place, the job's
bytes and the stack off the runtime's state, and the stack apart from the job's bytes, returns with
`DrainPost` or stops. -/
theorem grind_drain {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt S cell off) (hcl : GrindClaimSpec) (hS : grindClaimStack ≤ S)
    {T w0 : Nat} {data : BitVec 64} {e : GrindEnv} {tmpl : KeccakState} {pos bits w : Nat}
    (hal : e.best.toNat % 8 = 0) (hcell : ∀ i < 8, ¬ GrindJ e data (cell + BitVec.ofNat 64 i))
    {σ : RtState} {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (grindJob data) cell 0 w0 m ∧ GrindInv data e tmpl pos bits w m.dmem ∧
        RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, GrindJ e data p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ GrindJ e data p)
      (DrainPost S T (grindJob data) 0 (grindEff (windowPred tmpl pos bits w) e.best) Eq
        (fun _ ↦ False) rt σ tbs off lines (fun _ ↦ [])
        (KeepsLiveJob rt S T tbs off (grindJob data) cell (GrindInv data e tmpl pos bits w) (GrindJ e data)
          (fun _ _ ↦ True) (grindEff (windowPred tmpl pos bits w) e.best) Eq (fun _ ↦ []))) := by
  intro m ⟨hpre, hinv, hrt, htls, hoff, hJ⟩
  have hbJ : ∀ q, InRange e.best 8 q → GrindJ e data q := fun q hq ↦ ⟨_, List.mem_cons_self .., hq⟩
  refine hd T (grindJob data) 0 w0 _ Eq _ _ (grindW e.best) (fun _ ↦ GrindJ e data)
    (InRange e.best 8) _ _ (fun _ _ ↦ True) (fun _ ↦ False) σ tbs lines (fun _ ↦ []) (fun _ ↦ True)
    (upToBlocks_eq _) ((grind_jobSpec hcl hS T tbs off cell data e tmpl pos bits w).in (fun _ ↦ rfl) _)
    (fun _ _ _ ↦ rfl)
    ⟨fun c d ↦ sameOutside_grindEff _ _ c d, fun c d d' hdd q hq ↦ ?_,
      fun c i hi ↦ ⟨fun h ↦ hcell i hi (hbJ _ h), hcell i hi⟩⟩
    grindInv_frame (readyFrame_true _) (invSame_eq _) (readySame_eq _) (freeFrame_none _ _ _)
    (fun c c' _ q hq _ ↦ hq)
    (fun q hq ↦ ⟨e.best, hal, hq, fun i hi ↦ inRange_add (by decide) hi⟩)
    (grindEff_commute _ _).upTo m
    ⟨hpre, hinv, allReady_true _ _ _ _, heapPre_nil, hrt, htls, hoff, hJ, fun _ _ ↦ trivial⟩
  rw [get?_grindEff_in _ _ _ _ hq, get?_grindEff_in _ _ _ _ hq,
    wordOf_congr (d' := d') fun i hi ↦ hdd _ (.inr (inRange_add (by decide) hi))]

end

#guard_axioms word_runClaims
#guard_axioms grind_jobSpec
#guard_axioms grind_drain

end ProverAsm.Transcript.X64Tier.Grind
