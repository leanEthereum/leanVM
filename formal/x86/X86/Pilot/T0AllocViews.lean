module

public import X86.Pilot.T0AllocKit

/-!
# Thread 0's allocator call: its views (gap G4)

Thread 0's view `d` of `σ` on the bytes `V` (`ViewOf`) and a view `d'` after a call to `σ'` on the bytes `vAfter`
(`V` still data memory, and the blocks the call makes live), its registry's bytes encoding `σ'`'s live blocks, are
`Views` of the call without the bytes `xOut` (outside `V`, the registry and the new blocks): `views_of`. The registry's
encoding is `RegEnc`, a named hypothesis on the allocator model: from a memory, any registry whose new entries lie in
user space (`AllocGuard`'s) is encoded by a memory equal off the registry, keeping the registry's data-memory bytes. It
holds of `EndMTGateModel.slots` (one 8-byte slot per user-space address). New blocks apart from the registry come from
`AllocGuard` with the registry above user space.
-/

namespace X86.Pilot.T0AllocViews

open Std X86 X86.End X86.Conc X86.Conc.Rel X86.Pilot.PoolEnd X86.Pilot.T0Lift X86.Pilot.T0Rel

@[expose] public section

section
variable [Host] [AllocModel]

/-- **The registry holds every registry an allocator call makes** (named hypothesis on the allocator model, gap G4):
from a memory `d`, a registry `L` whose entries not in `d`'s lie in user space, above the null page (`AllocGuard`'s
blocks), is encoded by a memory equal to `d` off the registry, whose registry keeps `d`'s data-memory bytes. -/
def RegEnc : Prop :=
  ∀ (d : DataMem) (L : BitVec 64 → Option Nat),
    (∀ q n, L q = some n → AllocModel.live d q ≠ some n → 4096 ≤ q.toNat ∧ q.toNat + n < 2 ^ 47) →
    ∃ d', (∀ p, ¬ Alloc.Reg p → d'.get? p = d.get? p) ∧
      (∀ p, Alloc.Reg p → (d.get? p).isSome → (d'.get? p).isSome) ∧ ∀ q, AllocModel.live d' q = L q

omit [Host] in
/-- The bytes of thread 0's view after a call from `σ` to `σ'`: data memory off the registry, in `V` or new. -/
def vAfter (σ σ' : CState) (V : BitVec 64 → Prop) (p : BitVec 64) : Prop :=
  ¬ Alloc.Reg p ∧ (σ'.mem.get? p).isSome ∧ (V p ∨ X86.Conc.NewIn σ σ' p)

omit [Host] in
/-- The bytes the views leave out: outside `V`, the registry and the new blocks. -/
def xOut (σ σ' : CState) (V : BitVec 64 → Prop) (p : BitVec 64) : Prop :=
  ¬ V p ∧ ¬ Alloc.Reg p ∧ ¬ X86.Conc.NewIn σ σ' p

omit [Host] in
theorem not_xOut {σ σ' : CState} {V : BitVec 64 → Prop} {p : BitVec 64} (hr : ¬ Alloc.Reg p)
    (hx : ¬ xOut σ σ' V p) : V p ∨ X86.Conc.NewIn σ σ' p := by
  by_cases hv : V p
  · exact .inl hv
  by_cases hn : X86.Conc.NewIn σ σ' p
  · exact .inr hn
  exact absurd ⟨hv, hr, hn⟩ hx

omit [Host] in
/-- **The views of a call**: thread 0's view before, and after the memory on `vAfter` with the registry's bytes
encoding the new registry. -/
theorem views_of {σ σ' : CState} {V : BitVec 64 → Prop} {d d' : DataMem} (hvw : ViewOf σ V d)
    (hVm : ∀ p, V p → (σ.mem.get? p).isSome)
    (hN : ∀ p, X86.Conc.NewIn σ σ' p → ¬ V p → σ.mem.get? p = none)
    (henc : (∀ p, ¬ Alloc.Reg p → d'.get? p = (restrictTo σ'.mem (vAfter σ σ' V) ∪ restrictTo d Alloc.Reg).get? p) ∧
      (∀ p, Alloc.Reg p →
        ((restrictTo σ'.mem (vAfter σ σ' V) ∪ restrictTo d Alloc.Reg).get? p).isSome → (d'.get? p).isSome) ∧
      ∀ q, AllocModel.live d' q = σ'.live q)
    (hap : ∀ q n, σ'.live q = some n → σ.live q ≠ some n → Apart q n AllocModel.base AllocModel.size) :
    Views (xOut σ σ' V) σ σ' d d' := by
  have hoff : ∀ p, ¬ Alloc.Reg p → d'.get? p = (restrictTo σ'.mem (vAfter σ σ' V)).get? p := fun p hr ↦ by
    rw [henc.1 p hr, get_union, rget_not hr, Option.none_or]
  have hd : ∀ p, ¬ Alloc.Reg p → d.get? p = (restrictTo σ.mem V).get? p := hvw.mem
  refine ⟨hvw.live, henc.2.2, fun p hr hx ↦ ?_, fun p hr hx _ ↦ ?_, fun p hr hn hnn ↦ ?_, fun p hx ↦ ?_,
    fun p hx ↦ hx.2.2, fun p hr ↦ ?_, hap⟩
  · rw [hd p hr, ← get_eq]
    rcases not_xOut hr hx with hv | hn
    · exact rget_of hv
    · by_cases hv : V p
      · exact rget_of hv
      · rw [rget_not hv, hN p hn hv]
  · rw [hoff p hr, ← get_eq]
    by_cases hs : (σ'.mem.get? p).isSome
    · exact rget_of ⟨hr, hs, not_xOut hr hx⟩
    · rw [rget_not fun h ↦ hs h.2.1]
      cases h : σ'.mem.get? p with
      | none => rfl
      | some _ => rw [h] at hs; exact absurd rfl hs
  · rw [hoff p hr]
    refine rget_not fun h ↦ h.2.2.elim (fun hv ↦ ?_) hnn
    have := hVm p hv
    rw [get_eq, hn] at this
    cases this
  · obtain ⟨hv, hr, hn⟩ := hx
    exact ⟨by rw [hd p hr, rget_not hv], by rw [hoff p hr, rget_not fun h ↦ h.2.2.elim hv hn]⟩
  · intro hp
    refine henc.2.1 p hr ?_
    rw [get_union, rget_of (A := Alloc.Reg) hr]
    revert hp
    cases d.get? p <;> simp

omit [Host] in
/-- **New blocks apart from the registry**, the registry above user space. -/
theorem apart_of_guard {i : Nat} {σ σ' : CState} (hg : AllocGuard i σ σ') (hreg : 2 ^ 47 ≤ AllocModel.base.toNat)
    (q : BitVec 64) (n : Nat) (h1 : σ'.live q = some n) (h2 : σ.live q ≠ some n) :
    Apart q n AllocModel.base AllocModel.size := by
  have := hg q n h1 h2
  exact .inl (by omega)

end

end

end X86.Pilot.T0AllocViews
