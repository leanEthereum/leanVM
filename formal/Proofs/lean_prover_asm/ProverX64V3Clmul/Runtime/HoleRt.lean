module

public import Elf.X64.Sym.Cfg.RtKeep
public import ProverAsm.Runtime.Mono
public import ProverX64V3Clmul.Runtime.Common

/-!
# The hole, as memory the runtime owns

A run's `HoleKept` (it maps no byte of the hole that was unmapped) follows from the contracts of the
runtime calls it makes, each of which states it. Instead of carrying it through a proof beside the
run's `Frame`, this module makes it part of the runtime's state: `withHole σ d0` owns, besides `σ`'s
memory, the hole's bytes that are unmapped in `d0` (`HoleFree`), and `holeRt rt d0` is the runtime `rt`
whose invariant also says that they are still unmapped. The runtime owns them, so nothing else writes
them (`Runtime.inv_frame`), and the calls' `HoleKept` keeps them unmapped.

- `malloc_hole`, `posix_memalign_hole`, `free_hole`: the allocator's contracts for `rt` are its
  contracts for `holeRt rt d0`.
- `rtPre_withHole`: at `m`, the runtime's precondition for `rt` gives it for `holeRt rt m.dmem`.
- `rtPre_hole`: back, with the state it comes from.

So a function proved from the allocator's contracts for every runtime, applied at `holeRt rt m.dmem`,
returns with the runtime's invariant there: its run left the hole alone.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- The hole's bytes that are unmapped in `d0`. -/
def HoleFree (d0 : DataMem) (p : BitVec 64) : Prop := InHole p ∧ (d0.get? p).isNone

/-- The runtime's state `σ`, owning the hole's unmapped bytes too. -/
def withHole (σ : RtState) (d0 : DataMem) : RtState :=
  { σ with own := fun p ↦ σ.own p ∨ HoleFree d0 p }

/-- The runtime `rt`, whose invariant also says that the hole's bytes unmapped in `d0` still are. -/
def holeRt (rt : Runtime) (d0 : DataMem) : Runtime where
  budget := rt.budget
  current := rt.current
  pre := rt.pre
  Inv σ d := ∃ σ0, σ = withHole σ0 d0 ∧ rt.Inv σ0 d ∧ ∀ p, HoleFree d0 p → (d.get? p).isNone
  inv_frame := by
    rintro _ d d' ⟨σ0, rfl, hi, hn⟩ h
    refine ⟨σ0, rfl, rt.inv_frame σ0 d d' hi fun p hp ↦ h p (Or.inl hp), fun p hp ↦ ?_⟩
    rw [h p (Or.inr hp)]
    exact hn p hp
  inv_rec := by
    rintro _ d ⟨σ0, rfl, hi, -⟩ i h0 hn
    obtain ⟨o, v, hw, h1, h2⟩ := rt.inv_rec σ0 d hi i h0 hn
    exact ⟨fun q hq ↦ .inl (o q hq), v, hw, h1, fun hv ↦ ⟨fun q hq ↦ .inl ((h2 hv).1 q hq), (h2 hv).2⟩⟩
  inv_tls := by
    rintro _ _ d ⟨σ0, rfl, hi, -⟩ ⟨σ1, rfl, hi', -⟩
    exact rt.inv_tls σ0 σ1 d hi hi'

end

public section

variable {rt : Runtime} {σ σ0 σ1 : RtState} {d d0 : DataMem} {S : Nat} {m m' : MachineData}
  {G : BitVec 64 → Prop} {p : BitVec 64} {n : Nat}

theorem own_withHole : (withHole σ d0).own p ↔ σ.own p ∨ HoleFree d0 p := Iff.rfl

/-- A byte of data memory is none of the hole's unmapped bytes. -/
theorem not_holeFree (hn : ∀ q, HoleFree d0 q → (d.get? q).isNone) (hm : (d.get? p).isSome) :
    ¬ HoleFree d0 p := fun h ↦ by
  have h0 := hn p h
  rw [Option.isNone_iff_eq_none] at h0
  rw [h0] at hm
  cases hm

/-- A byte of data memory that `σ` does not own, `withHole σ` does not own. -/
theorem not_own_withHole (hn : ∀ q, HoleFree d0 q → (d.get? q).isNone) (hm : (d.get? p).isSome)
    (ho : ¬ σ.own p) : ¬ (withHole σ d0).own p := fun h ↦
  (own_withHole.mp h).elim ho (not_holeFree hn hm)

/-- A call's `Handed` with the hole owned. -/
theorem handed_hole (h : Handed S σ0 σ1 G m m' p n) (hn : ∀ q, HoleFree d0 q → (m'.dmem.get? q).isNone) :
    Handed S (withHole σ0 d0) (withHole σ1 d0) G m m' p n :=
  ⟨h.1, h.2.1, fun i hi ↦ ⟨(h.2.2 i hi).1.imp_left fun ho ↦ own_withHole.mpr (Or.inl ho),
    not_own_withHole hn (h.1 i hi) (h.2.2 i hi).2.1, (h.2.2 i hi).2.2⟩⟩

/-- `NoGift` with the hole owned. -/
theorem noGift_hole (h : NoGift σ0 σ1 m) : NoGift (withHole σ0 d0) (withHole σ1 d0) m := fun q hq ↦
  (own_withHole.mp hq).elim (fun ho ↦ (h q ho).imp_left fun ho ↦ own_withHole.mpr (Or.inl ho))
    fun hf ↦ Or.inl (own_withHole.mpr (Or.inr hf))

variable [Kraken.Labels]

/-- The live blocks and the GOT slots, data memory, are none of the hole's unmapped bytes. -/
theorem live_got_hole (hl : LiveApart σ d) (hg : GotSlots σ d)
    (hn : ∀ q, HoleFree d0 q → (d.get? q).isNone) :
    LiveApart (withHole σ d0) d ∧ GotSlots (withHole σ d0) d :=
  ⟨⟨fun b hb i hi ↦ not_own_withHole hn ((hl.2.2 b hb).1 i hi) (hl.1 b hb i hi), hl.2⟩,
    fun l h ↦ ⟨(hg.1 l h).1, (hg.1 l h).2.1, fun i hi ↦
      not_own_withHole hn ((hg.1 l h).1.1 i hi) ((hg.1 l h).2.2 i hi)⟩, hg.2⟩

/-- Back, without the hole. -/
theorem live_got_unhole (hl : LiveApart (withHole σ d0) d) (hg : GotSlots (withHole σ d0) d) :
    LiveApart σ d ∧ GotSlots σ d :=
  ⟨⟨fun b hb i hib h ↦ hl.1 b hb i hib (own_withHole.mpr (Or.inl h)), hl.2⟩,
    fun l h ↦ ⟨(hg.1 l h).1, (hg.1 l h).2.1, fun i hi h' ↦
      (hg.1 l h).2.2 i hi (own_withHole.mpr (Or.inl h'))⟩, hg.2⟩

/-- **The runtime's precondition for `holeRt` is `rt`'s**, at the state it owns the hole with. -/
theorem rtPre_hole (h : RtPre (holeRt rt d0) S σ m) :
    ∃ σ0, σ = withHole σ0 d0 ∧ RtPre rt S σ0 m ∧ ∀ q, HoleFree d0 q → (m.dmem.get? q).isNone := by
  obtain ⟨hs, ⟨σ0, rfl, hi, hn⟩, hl, ho, hg, hgo⟩ := h
  have hlg := live_got_unhole hl hg
  exact ⟨σ0, rfl, ⟨hs, hi, hlg.1, fun q hq h ↦ ho q hq (own_withHole.mpr (Or.inl h)), hlg.2, hgo⟩, hn⟩

/-- **At `m`, the runtime's precondition with the hole owned.** -/
theorem rtPre_withHole (h : RtPre rt S σ m) : RtPre (holeRt rt m.dmem) S (withHole σ m.dmem) m := by
  obtain ⟨hs, hi, hl, ho, hg, hgo⟩ := h
  have hn : ∀ q, HoleFree m.dmem q → (m.dmem.get? q).isNone := fun _ h ↦ h.2
  have hlg := live_got_hole hl hg hn
  exact ⟨hs, ⟨σ, rfl, hi, hn⟩, hlg.1, fun q hq ↦ not_own_withHole hn (mapped_of_scratchRet hs hq) (ho q hq),
    hlg.2, hgo⟩

/-- **A runtime call's postcondition that leaves the hole alone**, with the hole owned: `RtPost`'s, and that of a call that may release `Gr`. -/
theorem rtPost_hole {Gr : BitVec 64 → Prop} (h : RtPostRel rt S σ0 σ1 G Gr m m') (hn : ∀ q, HoleFree d0 q → (m.dmem.get? q).isNone)
    (hk : HoleKept m m') : RtPostRel (holeRt rt d0) S (withHole σ0 d0) (withHole σ1 d0) G Gr m m' := by
  obtain ⟨hsv, hi, hl, hso, ho, hg, ht⟩ := h
  have hn' : ∀ q, HoleFree d0 q → (m'.dmem.get? q).isNone := fun q h ↦ hk q h.1 (hn q h)
  have hlg := live_got_hole hl hg hn'
  refine ⟨hsv.mono fun _ h ↦ h.imp_left fun h ↦ own_withHole.mpr (Or.inl h),
    ⟨σ1, rfl, hi, hn'⟩, hlg.1, fun q hq ↦ hso q fun h ↦ hq ?_, fun q hq ↦ ?_, hlg.2, ht⟩
  · rcases h with h | h
    · exact Or.inl (own_withHole.mpr (Or.inl h))
    · exact Or.inr h
  · rcases own_withHole.mp hq with h | h
    · rcases ho q h with h | h
      · exact Or.inl (own_withHole.mpr (Or.inl h))
      · exact Or.inr h
    · exact Or.inl (own_withHole.mpr (Or.inr h))

end

public section

variable [Host] {rt : Runtime} {d0 : DataMem} {S : Nat}

/-- **`malloc`'s contract with the hole owned.** -/
theorem malloc_hole (h : MallocSpec rt S) : MallocSpec (holeRt rt d0) S := by
  intro σ m hm
  obtain ⟨hpre, hpos, hdf⟩ := hm
  obtain ⟨σ0, rfl, hpre0, hn⟩ := rtPre_hole hpre
  refine (h σ0 m ⟨hpre0, hpos, hdf⟩).mono fun st hst ↦ ?_
  obtain ⟨hpc, hrsp, ⟨σ1, hrt, hres, hk⟩, hdf'⟩ := hst
  refine ⟨hpc, hrsp, ⟨withHole σ1 d0, rtPost_hole hrt hn hk, ?_, hk⟩, hdf'⟩
  rcases hres with ⟨h0, hl⟩ | ⟨h0, hh, ha, hl⟩
  · exact Or.inl ⟨h0, hl⟩
  · exact Or.inr ⟨h0, handed_hole hh fun q hq ↦ hk q hq.1 (hn q hq), ha, hl⟩

/-- **`posix_memalign`'s contract with the hole owned.** -/
theorem posix_memalign_hole (h : PosixMemalignSpec rt S) : PosixMemalignSpec (holeRt rt d0) S := by
  intro σ m hm
  obtain ⟨⟨hpre, ha, hm, hnw, hout, hg, hpos⟩, hdf⟩ := hm
  obtain ⟨σ0, rfl, hpre0, hn⟩ := rtPre_hole hpre
  refine (h σ0 m ⟨⟨hpre0, ha, hm, hnw, fun i hi ↦ ⟨fun ho ↦ (hout i hi).1 (own_withHole.mpr (Or.inl ho)),
    (hout i hi).2⟩, hg, hpos⟩, hdf⟩).mono fun st hst ↦ ?_
  obtain ⟨hpc, hrsp, ⟨σ1, hres, hk⟩, hdf'⟩ := hst
  refine ⟨hpc, hrsp, ⟨withHole σ1 d0, ?_, hk⟩, hdf'⟩
  rcases hres with ⟨h0, q, hrt, hng, hw, hh, hal, hl⟩ | ⟨h0, hrt, hl⟩
  · exact Or.inl ⟨h0, q, rtPost_hole hrt hn hk, noGift_hole hng, hw,
      handed_hole hh fun q hq ↦ hk q hq.1 (hn q hq), hal, hl⟩
  · exact Or.inr ⟨h0, rtPost_hole hrt hn hk, hl⟩

/-- **`free`'s contract with the hole owned.** -/
theorem free_hole (h : FreeSpec rt S) : FreeSpec (holeRt rt d0) S := by
  intro σ n m hm
  obtain ⟨⟨hpre, hp⟩, hdf⟩ := hm
  obtain ⟨σ0, rfl, hpre0, hn⟩ := rtPre_hole hpre
  refine (h σ0 n m ⟨⟨hpre0, hp⟩, hdf⟩).mono fun st hst ↦ ?_
  obtain ⟨hpc, hrsp, ⟨σ1, hres, hk⟩, hdf'⟩ := hst
  refine ⟨hpc, hrsp, ⟨withHole σ1 d0, ?_, hk⟩, hdf'⟩
  rcases hres with ⟨h0, hrt, hl⟩ | ⟨h0, hrt, hl⟩
  · exact Or.inl ⟨h0, rtPost_hole hrt hn hk, hl⟩
  · exact Or.inr ⟨h0, rtPost_hole hrt hn hk, hl⟩

end

end ProverX64V3Clmul.Runtime
