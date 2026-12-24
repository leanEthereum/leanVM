module

public import ProverAsm.Layout.FillJob.Inv
import ProverAsm.Heavy

/-!
# The fills' jobs are admissible for the pool's linearizable route

`fillJob_admissible`: for each table's fill (`tableKinds`), under the trampolines' contract (`FillJobSpec`), the job
`fillJob kind y.data vt a.height` in the dispatch from `d0` meets every premise of `DrainSpecLinearizable`
(`Runtime/Pool.lean`) with the effect `fillEff`, the `Same` `FillSame kind y a d0`, the invariant
`FillInv kind y a d0`, the bytes `FillJ`, every claim ready, the heap `TABLES`' buffers (`gPowBlocks`), no `Free`
memory, and the aligned atomic word `TABLES`' `Once` word. A fill's walk applies `DrainSpecLinearizable` to it.

The claims' effect allocates no block (`B` empty, so `ConfinedB` and `InvFrameB` are `Confined` and `InvFrame`); the
bytes where two memories that `Same` relates can differ are `TABLES`' 56 bytes and the memory the runtime could hand
out at the dispatch's start, `Fresh`, where a claim that builds `TABLES` puts its buffers (`P`): `FillSame` relates two
memories of the dispatch from `d0` (`FillRel`) with the same windows, so it is an equivalence that the claims respect
(they write only the windows, apart from `TABLES` and its buffers), and two memories it relates agree but at `P`.
Each claim is one step: the claims share no byte but `TABLES`, which they read only after its `Once` word reads
complete, so every interleaving of whole claims is their run in some order (`linearizable_whole`).
-/

namespace ProverAsm.Contract.Layout

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Witness.Tables (TableKind)

@[expose] public section

section
variable [Kraken.Labels] {kind : TableKind} {y : FillEnv} {a : FillArgs} {Fresh : BitVec 64 → Prop} {d0 : DataMem}

/-- **A claim keeps a memory of the dispatch one**: it writes only the windows, apart from `TABLES` and its
buffers. -/
theorem fillRel_eff (hl : FillLayout kind a) (hT56 : RegionsApart (fillWindows kind a) [(addrOf gPowTablesLabel, 56)])
    {d : DataMem} (h : FillRel kind y a Fresh d0 d) (c : Claim) : FillRel kind y a Fresh d0 (fillEff kind a c d) := by
  have hout : ∀ p, ¬ InRegions (fillColRegions kind a) p → (fillEff kind a c d).get? p = d.get? p :=
    fun p hp ↦ fillEff_get?_not hl c d fun hw ↦ hp (fillW_windows hw)
  refine h.transfer (fun p hp ↦ hout p ?_) fun q _ _ h3 ↦ hout q h3
  rcases hp with hp | hp
  · exact fun hw ↦ hT56 p hw ⟨_, List.mem_singleton_self _, hp⟩
  · exact (h.not_blocks hp).2

/-- **A memory of the dispatch from `d0` holds `d0`'s bytes** but at `TABLES`' 56 bytes, the memory `Fresh` the
runtime could hand out and the windows: with `TABLES` built in `d0`, all but the windows' are `d0`'s; else its
buffers are in `Fresh`. -/
theorem FillRel.get?_d0 {d : DataMem} (h : FillRel kind y a Fresh d0 d) {p : BitVec 64} (hT : ¬ T56 p)
    (hF : ¬ Fresh p)
    (hw : ¬ InRegions (fillColRegions kind a) p) : d.get? p = d0.get? p := by
  by_cases hb : TablesBuilt d0
  · exact h.2.2.1 hb p hw
  · refine h.2.1 p hT (fun ⟨b, hb', hin⟩ ↦ hF ?_) hw
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
    exact h.2.2.2 hb b hb' i hi

/-- **`FillSame` is equality up to `TABLES`' build** (`UpToBlocks`): no block that the claims' effect allocates
(`B` empty); `P` `TABLES`' 56 bytes and the memory `Fresh` that the runtime could hand out, where the build puts its
buffers. -/
theorem fillSame_upToBlocks (hl : FillLayout kind a)
    (hT56 : RegionsApart (fillWindows kind a) [(addrOf gPowTablesLabel, 56)]) :
    UpToBlocks (fillEff kind a) (FillSame kind y a Fresh d0) (fun _ _ ↦ False) (fun p ↦ T56 p ∨ Fresh p) where
  refl _ := .inl rfl
  symm _ _ h := h.elim (fun e ↦ .inl e.symm) fun ⟨r1, r2, hw⟩ ↦ .inr ⟨r2, r1, fun q hq ↦ (hw q hq).symm⟩
  trans _ _ _ h h' := by
    rcases h with rfl | ⟨r1, r2, hw⟩
    · exact h'
    rcases h' with rfl | ⟨-, r3, hw'⟩
    · exact .inr ⟨r1, r2, hw⟩
    · exact .inr ⟨r1, r3, fun q hq ↦ (hw q hq).trans (hw' q hq)⟩
  congr c _ _ h := by
    rcases h with rfl | ⟨r1, r2, hw⟩
    · exact .inl rfl
    refine .inr ⟨fillRel_eff hl hT56 r1 c, fillRel_eff hl hT56 r2 c, fun q hq ↦ ?_⟩
    by_cases hW : fillW kind a c q
    · exact fillEff_get?_congr hl c (.inl hW)
    · exact fillEff_get?_congr hl c (.inr (hw q hq))
  agree d d' h p _ _ hP := by
    rcases h with rfl | ⟨r1, r2, hw⟩
    · rfl
    by_cases hwin : InRegions (fillColRegions kind a) p
    · exact hw p hwin
    · rw [r1.get?_d0 (fun h ↦ hP (.inl h)) (fun h ↦ hP (.inr h)) hwin,
        r2.get?_d0 (fun h ↦ hP (.inl h)) (fun h ↦ hP (.inr h)) hwin]

/-- **The claims' writes keep the invariant** (`InvFrame`). -/
theorem fill_invFrame (hT56 : RegionsApart (fillWindows kind a) [(addrOf gPowTablesLabel, 56)]) :
    InvFrame (FillInv kind y a Fresh d0) (fillW kind a) := by
  intro d d' h hk hs
  have hout : ∀ p, ¬ InRegions (fillColRegions kind a) p → d'.get? p = d.get? p :=
    fun p hp ↦ hs p fun ⟨c, hc⟩ ↦ hp (fillW_windows hc)
  have hrel := h.2.2.2.2.2.2.2.2.1
  refine fillInv_transfer h (hrel.transfer (fun p hp ↦ hout p ?_) fun q _ _ h3 ↦ hout q h3)
    (fun p _ hp ↦ hout p fun hw ↦ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hw hp)
    fun p hp ↦ hk p (h.windows_mapped hp)
  rcases hp with hp | hp
  · exact fun hw ↦ hT56 p hw ⟨_, List.mem_singleton_self _, hp⟩
  · exact (hrel.not_blocks hp).2

/-- **`FillSame` keeps the invariant** (`InvSame`). -/
theorem fill_invSame : InvSame (FillSame kind y a Fresh d0) (FillInv kind y a Fresh d0) := by
  rintro d d' (rfl | ⟨r1, r2, hw⟩) h
  · exact h
  refine fillInv_transfer h r2 (fun p h56 hp ↦ ?_) fun p hp ↦ by rw [← hw p hp]; exact h.windows_mapped hp
  have hJ : FillJ kind y a p := .inr hp
  have hwin : ¬ InRegions (fillColRegions kind a) p := fun hwp ↦ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hwp hp
  rw [r2.2.1 p h56 (fun hb ↦ (r2.not_blocks hb).1 hJ) hwin, r1.2.1 p h56 (fun hb ↦ (r1.not_blocks hb).1 hJ) hwin]

/-- A fill's claim is one step, its effect, on no local state. -/
abbrev fillSteps (kind : TableKind) (a : FillArgs) (c : Claim) : List (DataMem × Unit → DataMem × Unit) :=
  [fun s ↦ (fillEff kind a c s.1, s.2)]

/-- The fills' atomic word in every memory: `TABLES`' `Once` word, 8 bytes. -/
abbrev fillWords (_ : DataMem) : List (BitVec 64 × Nat) := [(addrOf gPowTablesLabel + 48#64, 8)]

end

/-- **The fills' jobs meet `DrainSpecLinearizable`'s premises.** For a table's fill whose trampoline meets its
contract (`FillJobSpec`), on `T` workers with thread blocks `tbs`, the environment `y`, the vtable `vt`, the
arguments `a`, in the dispatch from `d0`, with the windows of the height laid out apart (`FillLayout`, from
`FillInv`'s `ColumnsOut`), apart from `TABLES`' 56 bytes and off the dispatcher's `WORKER_ID` word, and `TABLES`
8-byte aligned: there are a renaming's blocks `B` and pointer words `P` and footprints `W` and `R` with every premise
of `DrainSpecLinearizable` (no `Free` memory, every claim ready), the claims'
steps `fillSteps` from the unit state, the aligned atomic words `fillWords`, linearizable from the invariant. -/
theorem fillJob_admissible [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hspec : FillJobSpec rt S off cell) {v : TableVtable} {kind : TableKind} (hk : (v, kind) ∈ tableKinds)
    (T : Nat) (tbs : Nat → BitVec 64) (y : FillEnv) (vt : BitVec 64) (a : FillArgs) (Fresh : BitVec 64 → Prop) (d0 : DataMem)
    (hl : FillLayout kind a) (hT56 : RegionsApart (fillWindows kind a) [(addrOf gPowTablesLabel, 56)])
    (hcell : ∀ i < 8, ¬ InRegions (fillWindows kind a) (cell + BitVec.ofNat 64 i))
    (halign : (addrOf gPowTablesLabel).toNat % 8 = 0) :
    let job := fillJob kind y.data vt a.height
    let Inv := FillInv kind y a Fresh d0
    let Same := FillSame kind y a Fresh d0
    let Ready : Claim → DataMem → Prop := fun _ _ ↦ True
    let Free : BitVec 64 → Prop := fun _ ↦ False
    ∃ (B : DataMem → BitVec 64 → Prop) (P : BitVec 64 → Prop) (W R : Claim → BitVec 64 → Prop),
      UpToBlocks (fillEff kind a) Same B P ∧
        JobSpecInLive rt S T tbs off job cell Inv (FillJ kind y a) Ready (fillEff kind a) Same gPowBlocks Fresh
          (LiveInHeap T gPowBlocks) ∧
        HeapReads (FillJ kind y a) gPowBlocks ∧ ConfinedB (fillEff kind a) W R B cell ∧ InvFrameB Inv W B ∧
        ReadySteps Inv Inv (fun _ ↦ ()) Ready (fillSteps kind a) job.tasks ∧ InvSame Same Inv ∧
        ReadySame Same Ready ∧ FreeFrame (fillEff kind a) Inv Ready Free ∧ (∀ d, AlignedWords (fillWords d)) ∧
        Linearizable Inv Same (fillSteps kind a) (fun _ ↦ ()) (fillEff kind a) T := by
  intro job Inv Same Ready Free
  refine ⟨_, _, fillW kind a, fun _ _ ↦ False,
    fillSame_upToBlocks hl hT56, hspec v kind hk T tbs y vt a Fresh d0 Ready, fill_heapReads kind y a,
    (let ⟨h1, h2, h3⟩ := fill_confined hl hcell; ⟨fun c d p hp ↦ h1 c d p fun h ↦ hp (.inl h), h2, h3⟩),
    fun d d' h hk hs ↦ fill_invFrame hT56 d d' h hk fun p hp ↦ hs p fun h ↦ hp (h.resolve_right id),
    ⟨fun s ↦ Inv s.1, fun _ h ↦ h, fun _ h ↦ h, fun c _ f hf s hs ↦ ?_, fun _ _ _ _ _ _ _ _ _ _ ↦ trivial⟩,
    fill_invSame,
    fun _ _ _ _ _ ↦ trivial, ⟨fun d d' h _ hs ↦ ?_, fun _ _ _ _ _ _ ↦ trivial, fun c d d' hs p _ ↦
      fillEff_get?_congr hl c (.inr (hs p id).symm)⟩, fun _ w hw ↦ ?_,
    ⟨(linearizable_whole (Same := Same) (fun _ ↦ .inl rfl) (fillEff kind a) (fun _ ↦ ()) T).1, fun c n cs ht ι hι d _ ↦
      (linearizable_whole (Same := Same) (fun _ ↦ .inl rfl) (fillEff kind a) (fun _ ↦ ()) T).2 c n cs ht ι hι d trivial⟩⟩
  · -- a claim's step keeps the invariant: it writes only its rows (`fill_confined`), which the invariant
    -- does not read (`fill_invFrame`)
    obtain rfl := List.mem_singleton.mp hf
    show Inv (fillEff kind a c s.1)
    refine fill_invFrame hT56 _ _ hs (fun p hp ↦ ?_) fun p hp ↦ (fill_confined hl hcell).1 c s.1 p fun hw ↦ hp ⟨c, hw⟩
    by_cases hw : fillW kind a c p
    · obtain ⟨k, hk⟩ := hw
      rw [fillEff_eq, get?_wordsEff_of hl.noWrap hl.apart c s.1 hk]
      rfl
    · rw [fillEff_get?_not hl c s.1 hw]
      exact hp
  · have he : ∀ p, d'.get? p = d.get? p := fun p ↦ hs p id
    exact fillInv_transfer h (h.2.2.2.2.2.2.2.2.1.transfer (fun p _ ↦ he p) fun q _ _ _ ↦ he q)
      (fun p _ _ ↦ he p) fun p hp ↦ by rw [he p]; exact h.windows_mapped hp
  · obtain rfl := List.mem_singleton.mp hw
    refine ⟨.inr (.inr (.inr rfl)), ?_⟩
    show (addrOf gPowTablesLabel + 48#64).toNat % 8 = 0
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega

#guard_axioms fillJob_admissible

end

end ProverAsm.Contract.Layout
