module

public import Bridge.ProverAsm.Statement.Runtime.Pool
public import ProverAsm.Runtime.Order

/-!
# A dispatch runs its claims in index order

`drain`'s postcondition (`DrainPost`) runs the claims of a tiling in some order that keeps each
worker's claims in order, up to the job's renaming `Same` of the blocks that the allocator hands out
during the dispatch. If concurrent claims commute up to `Same`, that is the run in index order up to
`Same` (`DrainPost.inOrder`, from `runClaims_reorder_upTo`), and a call site's model that does not
depend on where the blocks are sees exactly that run (`DrainPost.inOrder_model`). For claims that do
not allocate, `Same` is equality (`upToBlocks_eq`). The job's invariant, which the trampoline's
contract assumes, holds at the start of every claim (`InvFrame.runClaims`). For a linearizable job,
`drain` runs the claims in some order (`DrainPostAnyOrder`), and a model that does not depend on
that order sees the run in index order (`DrainPost.ofLinearizable`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- **The job's invariant holds at the start of every claim**: claims that write only their
footprints and keep mapped memory mapped keep an invariant that reads none of those footprints,
whatever claims run before. -/
theorem InvFrame.runClaims {Inv : DataMem → Prop} {W : Claim → BitVec 64 → Prop}
    {eff : Claim → DataMem → DataMem} (h : InvFrame Inv W)
    (hw : ∀ c d, SameOutside d (eff c d) (W c)) (hk : ∀ c d, Kept d (eff c d)) :
    ∀ (cs : List Claim) (d : DataMem), Inv d → Inv (runClaims eff cs d)
  | [], _, hd => hd
  | c :: cs, d, hd =>
    InvFrame.runClaims h hw hk cs (eff c d)
      (h d _ hd (hk c d) fun p hp ↦ hw c d p fun h' ↦ hp ⟨c, h'⟩)

/-- `JobSpec` gives `JobSpecIn` for every `Fresh` when the job's heap is empty: its precondition is the
weaker, and an empty heap gains nothing (`HeapOld`). -/
theorem JobSpec.in [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {job : Job}
    {cell : BitVec 64} {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {Ready : Claim → DataMem → Prop}
    {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
    {H : DataMem → List (BitVec 64 × Nat)} (h : JobSpec rt S T tbs off job cell Inv J Ready eff Same H)
    (hH : ∀ d, H d = []) (Fresh : BitVec 64 → Prop) :
    JobSpecIn rt S T tbs off job cell Inv J Ready eff Same H Fresh :=
  fun hcg c hc σ lines m hm ↦ (h hcg c hc σ lines m hm.1).mono fun _ h' ↦ h'.imp_left
    fun ⟨hpc, hrsp, σ', lines', h1, h2, h3⟩ ↦
      ⟨hpc, hrsp, σ', lines', h1, h2, h3, fun _ hb ↦ absurd (hH _ ▸ hb) List.not_mem_nil⟩

/-- **What the runtime could hand out after a claim it could hand out before**: a claim's runtime
step (`RtStep`) that keeps mapped memory mapped hands out only what the runtime owned, unmapped
memory or an old scratch line. So `JobSpecIn`'s precondition carries from `drain`'s entry to every
claim's, in the sequential view. -/
theorem RtStep.rtMem_back [Kraken.Labels] {rt : Runtime} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (h : RtStep rt T tbs off σ lines σ' lines' m m') (hk : Kept m.dmem m'.dmem) {p : BitVec 64}
    (hp : RtMem σ' T lines' m'.dmem p) : RtMem σ T lines m.dmem p := by
  rcases hp with ho | hu | ⟨i, hi, hl⟩
  · rcases h.2.2.2.2.1 p ho with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr h1)
  · refine .inr (.inl ?_)
    cases hd : m.dmem.get? p with
    | none => rfl
    | some v =>
      have := hk p (by rw [hd]; rfl)
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
  · exact h.2.2.1 i hi p hl

/-- **`RtFreshAt` carries across a claim's runtime step**: what the runtime could hand out after a claim
(`RtStep`, mapped memory kept) it could hand out before, so `JobSpecIn`'s `Fresh` clause at `drain`'s entry holds
at every claim's start. -/
theorem RtFreshAt.of_drain [Kraken.Labels] {rt : Runtime} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData} {Fresh : BitVec 64 → Prop}
    (h : RtStep rt T tbs off σ lines σ' lines' m m') (hk : Kept m.dmem m'.dmem)
    (hf : RtFreshAt Fresh σ T lines m.dmem) : RtFreshAt Fresh σ' T lines' m'.dmem :=
  fun _ hp ↦ hf _ (h.rtMem_back hk hp)

/-! A job whose claims need no readiness of their own takes `Ready := fun _ _ ↦ True`: its
obligations hold outright. -/

theorem readyFrame_true (W : Claim → BitVec 64 → Prop) : ReadyFrame (fun _ _ ↦ True) W :=
  fun _ _ _ _ _ _ ↦ trivial

theorem readySteps_true {L : Type} (Pre : DataMem → Prop) (l0 : Claim → L)
    (steps : Claim → List (DataMem × L → DataMem × L)) (n : Nat) :
    ReadySteps Pre (fun _ ↦ True) l0 (fun _ _ ↦ True) steps n :=
  ⟨fun _ ↦ True, fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ _ _ _ _ ↦ trivial,
    fun _ _ _ _ _ _ _ _ _ _ ↦ trivial⟩

/-- An invariant that holds of every memory is framed by any footprints and blocks. -/
theorem invFrameB_true (W : Claim → BitVec 64 → Prop) (B : DataMem → BitVec 64 → Prop) :
    InvFrameB (fun _ ↦ True) W B :=
  fun _ _ _ _ _ ↦ trivial

/-- Equality keeps every invariant and every readiness. -/
theorem invSame_eq (Inv : DataMem → Prop) : InvSame Eq Inv := fun _ _ h hi ↦ h ▸ hi

theorem readySame_eq (Ready : Claim → DataMem → Prop) : ReadySame Eq Ready :=
  fun _ _ _ h hr ↦ h ▸ hr

theorem readySame_true (Same : DataMem → DataMem → Prop) : ReadySame Same (fun _ _ ↦ True) :=
  fun _ _ _ _ _ ↦ trivial

theorem allReady_true (T : Nat) (job : Job) (c : Nat) (d : DataMem) :
    AllReady T job c (fun _ _ ↦ True) d :=
  fun _ _ _ ↦ trivial

/-- A job that keeps no heap block meets `HeapPre`. -/
theorem heapPre_nil [Kraken.Labels] {S : Nat} {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64}
    {off : Nat} {lines : Nat → BitVec 64 × Nat} {m : MachineData} :
    HeapPre S σ T tbs off lines (fun _ ↦ []) m :=
  ⟨fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h)⟩

/-- A job that keeps no heap block meets `JobHeap`. -/
theorem jobHeap_nil [Kraken.Labels] {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {d : DataMem} : JobHeap σ T tbs off lines (fun _ ↦ []) d :=
  fun _ h ↦ (nomatch h)

/-- Memory that agrees everywhere is the same memory. -/
theorem eq_of_sameOutside_none {d d' : DataMem} (h : SameOutside d d' (fun _ ↦ False)) : d' = d :=
  Std.ExtHashMap.ext_getElem? fun p ↦ by
    rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    exact h p id

/-- A job without thread-local memory leaves nothing unstated (`Free := fun _ ↦ False`): its
obligations hold outright. -/
theorem freeFrame_none (eff : Claim → DataMem → DataMem) (Inv : DataMem → Prop)
    (Ready : Claim → DataMem → Prop) : FreeFrame eff Inv Ready (fun _ ↦ False) :=
  ⟨fun _ _ h _ hs ↦ eq_of_sameOutside_none hs ▸ h, fun _ _ _ h _ hs ↦ eq_of_sameOutside_none hs ▸ h,
    fun _ _ _ hs _ _ ↦ by rw [eq_of_sameOutside_none hs]⟩

/-- Equality is a renaming of no block, for claims that do not allocate. -/
theorem upToBlocks_eq (eff : Claim → DataMem → DataMem) :
    UpToBlocks eff Eq (fun _ _ ↦ False) (fun _ ↦ False) :=
  ⟨fun _ ↦ rfl, fun _ _ h ↦ h.symm, fun _ _ _ h h' ↦ h.trans h', fun _ _ _ h ↦ h ▸ rfl,
    fun _ _ h _ _ _ _ ↦ h ▸ rfl⟩

/-- **A dispatch runs its claims in index order**, up to the renaming of the blocks it allocates:
if concurrent claims commute up to it, `drain`'s postcondition holds of the tiling's own order. -/
theorem DrainPost.inOrder {S T : Nat} {job : Job} {c : Nat} {eff : Claim → DataMem → DataMem}
    {Same : DataMem → DataMem → Prop} {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop}
    {Free : BitVec 64 → Prop} [Kraken.Labels] {rt : Runtime} {σ : RtState} {tbs : Nat → BitVec 64}
    {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {H : DataMem → List (BitVec 64 × Nat)} {Keep : Prop}
    {m m' : MachineData}
    (hu : UpToBlocks eff Same B P) (he : CommuteUpTo Same eff)
    (h : DrainPost S T job c eff Same Free rt σ tbs off lines H Keep m m') :
    (∃ cs d, Tiles T c job.tasks cs ∧ Same d (runClaims eff cs m.dmem) ∧
      SameOutside d m'.dmem
        (fun q ↦ scratch m (S + drainFrame) q ∨
          (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts (reg m .rdi) q) ∨ Free q ∨
          RtMem σ T lines m.dmem q)) ∧
      SavedOff (RtMem σ T lines m.dmem) m m' ∧ m'.df = false := by
  obtain ⟨⟨cs, π, d, _σ', _l, ht, hr, hs, hso, -⟩, hsv⟩ := h
  exact ⟨⟨cs, d, ht, hu.trans _ _ _ hs (runClaims_reorder_upTo hu.refl hu.trans hu.congr he
    ht.pairwise hr _),
    fun q hq ↦ hso q fun h ↦ hq (h.imp_right (·.imp_right (·.imp_right And.left)))⟩, hsv⟩

/-- **A call site's model of memory sees the claims run in index order**: a model `abs` that does
not depend on where the allocator put the blocks (it is the same on states that `Same` relates)
takes the memory that `drain` leaves, outside the scratch stack, the counter, `Free` and `RtMem`, to
its value on the claims' run in index order. -/
theorem DrainPost.inOrder_model {M : Type} {S T : Nat} {job : Job} {c : Nat}
    {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
    {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop} {Free : BitVec 64 → Prop}
    [Kraken.Labels] {rt : Runtime} {σ : RtState} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {H : DataMem → List (BitVec 64 × Nat)} {Keep : Prop}
    {m m' : MachineData} (hu : UpToBlocks eff Same B P) (he : CommuteUpTo Same eff)
    (abs : DataMem → M) (habs : ∀ d d', Same d d' → abs d = abs d')
    (h : DrainPost S T job c eff Same Free rt σ tbs off lines H Keep m m') :
    ∃ cs d, Tiles T c job.tasks cs ∧ abs d = abs (runClaims eff cs m.dmem) ∧
      SameOutside d m'.dmem
        (fun q ↦ scratch m (S + drainFrame) q ∨
          (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts (reg m .rdi) q) ∨ Free q ∨
          RtMem σ T lines m.dmem q) := by
  obtain ⟨⟨cs, d, ht, hs, hso⟩, -⟩ := h.inOrder hu he
  exact ⟨cs, d, ht, habs _ _ hs, hso⟩

/-- **A linearizable dispatch's model is the run in index order**: a model `abs` of memory that does
not depend on where the allocator put the blocks, and that gives the same value on the claims of a
tiling run in any order, takes the memory that `drain` leaves for a linearizable job, outside the
scratch stack, the counter, `Free` and `RtMem`, to its value on the claims' run in index order. -/
theorem DrainPost.ofLinearizable {M : Type} {S T : Nat} {job : Job} {c : Nat}
    {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop} {Free : BitVec 64 → Prop}
    [Kraken.Labels] {rt : Runtime} {σ : RtState} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {H : DataMem → List (BitVec 64 × Nat)}
    {m m' : MachineData} (abs : DataMem → M) (habs : ∀ d d', Same d d' → abs d = abs d')
    (hord : ∀ cs π, Tiles T c job.tasks cs → π.Perm cs →
      abs (runClaims eff π m.dmem) = abs (runClaims eff cs m.dmem))
    (h : DrainPostAnyOrder S T job c eff Same Free rt σ tbs off lines H m m') :
    ∃ cs d, Tiles T c job.tasks cs ∧ abs d = abs (runClaims eff cs m.dmem) ∧
      SameOutside d m'.dmem
        (fun q ↦ scratch m (S + drainFrame) q ∨
          (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts (reg m .rdi) q) ∨ Free q ∨
          RtMem σ T lines m.dmem q) := by
  obtain ⟨⟨cs, π, d, _σ', _l, ht, hp, hs, hso, -⟩, -⟩ := h
  exact ⟨cs, d, ht, (habs _ _ hs).trans (hord cs π ht hp),
    fun q hq ↦ hso q fun h ↦ hq (h.imp_right (·.imp_right (·.imp_right And.left)))⟩

end

end ProverAsm.Runtime
