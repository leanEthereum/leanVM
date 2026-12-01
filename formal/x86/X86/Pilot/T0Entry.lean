module

public import X86.Pilot.T0Rel
public import X86.Cfg.EndConcLibcKit

/-!
# Thread 0's relation at the end statement's entry

At the entry thread 0 is alone. Its bytes `V0`: data memory off the pool's bytes (`usesFn`: `POOL`'s words, its
`IN_TASK` byte and `errno`), `NUM_THREADS` and the registry. Its view `d0`: memory on `V0` and the registry.
`rel0_entry`: `Rel0` holds there for the entry's memory (`mtInv_entry`, `mtInv_idleOwn`). `v0_region`: a region of
the entry's arguments (data memory, apart from the statics, the registry and `errno`) is in `V0`; `v0_or`: every other
byte of data memory is a static's, `errno`'s or the registry's.
-/

namespace X86.Pilot.T0Entry

open Std X86 X86.End X86.EndMT X86.Conc X86.Conc.Rel X86.Pilot.PoolEnd X86.Pilot.T0Rel

@[expose] public section

section
variable [Host] [AllocModel]

/-- **Thread 0's bytes at the entry.** -/
def V0 (e : Env) (σ : CState) (p : BitVec 64) : Prop :=
  (σ.mem.get? p).isSome ∧ ¬ usesFn e σ p ∧ ¬ InRange numThreadsAddr 8 p ∧ ¬ Alloc.Reg p

/-- **Thread 0's view at the entry**: memory on `V0` and the registry. -/
noncomputable def d0 (e : Env) (σ : CState) : DataMem := restrictTo σ.mem fun p ↦ V0 e σ p ∨ Alloc.Reg p

theorem viewOf_entry {e : Env} {σ : CState} (hlive : ∀ q, AllocModel.live σ.mem q = σ.live q) :
    ViewOf σ (V0 e σ) (d0 e σ) where
  mem p hr := by
    by_cases hv : V0 e σ p
    · rw [d0, rget_of (.inl hv), rget_of hv]
    · rw [d0, rget_not (fun h ↦ h.elim hv hr), rget_not hv]
  live q := by
    rw [AllocModel.live_congr fun i hi ↦ ?_, hlive]
    exact rget_of (.inr (DispatchKit.inRange_self AllocModel.base_nw hi))

omit [AllocModel] in
/-- The pool's bytes with thread 0 alone. -/
theorem usesFn_single {e : Env} {σ : CState} {t : Thread} (hs : Single σ t) (h0 : e.i0 = 0) {p : BitVec 64}
    (hu : usesFn e σ p) : poolB p ∨ p = inTaskOf t.fs ∨ e.errno t.fs p := by
  rcases hu with hb | ⟨u, hu, hp⟩ | ⟨j, u, o, hj, hu, -⟩
  · exact .inl hb
  · rw [h0, hs.1] at hu
    cases hu
    exact .inr hp
  · rw [hs.2.2 j (h0 ▸ hj)] at hu
    cases hu

omit [AllocModel] in
theorem pool72 {p : BitVec 64} (hb : poolB p) : InRange poolAddr 72 p := Nat.lt_of_lt_of_le hb (by decide)

omit [AllocModel] in
theorem inTask1 {t : Thread} {m : DataMem} : InRange (inTaskAddr (tdata t m)) 1 (inTaskOf t.fs) := by
  show (inTaskOf t.fs - inTaskOf t.fs).toNat < 1
  rw [BitVec.sub_self]
  decide

/-- **`Rel0` at the entry**: thread 0 alone at its view of `V0`, `%fs` base its own. -/
theorem rel0_entry {T : Target} {stk : Nat} {img : List UInt8} {errno : BitVec 64 → BitVec 64 → Prop}
    {stack : Nat} {σ : CState} {t : Thread} (hpre : PreMT T errno σ t) (hs : Single σ t) :
    ∃ g, Rel0 (endEnv stk img errno stack) t.fs σ.mem (V0 (endEnv stk img errno stack) σ)
      (t.view (d0 (endEnv stk img errno stack) σ)) (σ, g) := by
  have hmt := mtInv_entry (stk := stk) (img := img) (stack := stack) hpre hs
  obtain ⟨g, hg⟩ := mtInv_idleOwn hmt
  have hnm := (hpre.pre.1.statics numThreadsAddr 8 (by simp [staticsOf])).1
  have ha := hpre.pre.1
  have hst : ∀ b k, (b, k) ∈ staticsOf (tdata t σ.mem) → ∀ p, InRange b k p → ¬ Alloc.Reg p := fun b k h p hp ↦
    notReg (ha.statics b k h).2.2.2.1 (ha.statics b k h).2.1 hp
  refine ⟨g, t, _, hs.1, hs.2.1, rfl, viewOf_entry hpre.live,
    ⟨rfl, hmt, hg, fun _ hp ↦ hp, ⟨fun p hp ↦ ⟨rfl, mapped_inR hnm hp⟩, fun _ _ h ↦ h⟩, fun p hr _ hu ↦ ?_⟩⟩
  rcases usesFn_single hs rfl hu with h | h | h
  · exact hst _ _ (by simp [staticsOf]) p (pool72 h) hr
  · exact hst _ _ (by simp [staticsOf]) p (h ▸ inTask1 (m := σ.mem)) hr
  · exact (hpre.errno p h).2.2.1 hr

/-- **A byte of data memory at the entry outside `V0`**: `POOL`'s, `IN_TASK`'s, `errno`'s, `NUM_THREADS`' or the
registry's. -/
theorem v0_or {e : Env} {σ : CState} {t : Thread} (hs : Single σ t) (h0 : e.i0 = 0) {p : BitVec 64}
    (hm : (σ.mem.get? p).isSome) (hv : ¬ V0 e σ p) :
    poolB p ∨ p = inTaskOf t.fs ∨ e.errno t.fs p ∨ InRange numThreadsAddr 8 p ∨ Alloc.Reg p := by
  by_cases hu : usesFn e σ p
  · rcases usesFn_single hs h0 hu with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  by_cases hn : InRange numThreadsAddr 8 p
  · exact .inr (.inr (.inr (.inl hn)))
  by_cases hr : Alloc.Reg p
  · exact .inr (.inr (.inr (.inr hr)))
  exact absurd ⟨hm, hu, hn, hr⟩ hv

/-- **A region of the entry's arguments is in `V0`**: data memory, apart from the statics, the registry and
`errno`. -/
theorem v0_region {T : Target} {errno : BitVec 64 → BitVec 64 → Prop} {e : Env} {σ : CState} {t : Thread}
    (hpre : PreMT T errno σ t) (hs : Single σ t) (h0 : e.i0 = 0) (he : e.errno = errno) {a : BitVec 64} {n : Nat}
    (hm : Mapped σ.mem a n) (hnw : NoWrap a n)
    (hst : ∀ b k, (b, k) ∈ staticsOf (tdata t σ.mem) → Apart b k a n)
    (hreg : Apart a n AllocModel.base AllocModel.size) (herr : ∀ p, errno t.fs p → ¬ InRange a n p) {p : BitVec 64}
    (hp : InRange a n p) : V0 e σ p := by
  have ha := hpre.pre.1
  have hnwS : ∀ b k, (b, k) ∈ staticsOf (tdata t σ.mem) → NoWrap b k := fun b k h ↦ (ha.statics b k h).2.1
  have hout : ∀ b k, (b, k) ∈ staticsOf (tdata t σ.mem) → ¬ InRange b k p := fun b k h ↦
    PoolEnd.not_inRange_of_apart (hst b k h).symm hnw (hnwS b k h) hp
  refine ⟨mapped_inR hm hp, fun hu ↦ ?_, hout _ _ (by simp [staticsOf]), notReg hreg hnw hp⟩
  rcases usesFn_single hs h0 hu with h | h | h
  · exact hout _ _ (by simp [staticsOf]) (pool72 h)
  · exact hout _ _ (by simp [staticsOf]) (h ▸ inTask1 (m := σ.mem))
  · exact herr p (he ▸ h) hp

end

end

end X86.Pilot.T0Entry
