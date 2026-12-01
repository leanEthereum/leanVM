module

public import X86.Cfg.TsoRed3Kit4

/-!
# A thread's TSO view against the replay's end

At a coupling `(x, l, y)` of `τ`: every view has the replay end's domain (`Coupled3.view_mem_iff`), and a byte `ro`
under the ghost, with the replayed entries disciplined, is the replay end's in every view (`Coupled3.view_ro`): no
buffered or replayed entry stores it. A thread's own bytes are `Coupled3.view`.
-/

namespace X86.Conc

open Std

@[expose] public section

variable [Host]

/-- **Every view has the replay end's domain.** -/
theorem Coupled3.view_mem_iff (hK : TsoReduction.KrakenKeeps) (hS : KrakenStores) {O : Oracle} {τ : TState}
    {x y : CState × Ghost} {l : List (Nat × Entry)} (hc : Coupled3 O τ x l y) (i : Nat) (p : BitVec 64) :
    p ∈ y.1.mem ↔ p ∈ τ.view i := by
  rw [hc.replay.mem_iff hK hS p, hc.mem_iff p]
  exact ⟨mem_bufMem_of_mem, mem_of_mem_bufMem fun e he p hp ↦ hc.mapped i e he p hp⟩

/-- **A read-only byte is the replay end's in every view**, the replayed entries disciplined. -/
theorem Coupled3.view_ro (hK : TsoReduction.KrakenKeeps) (hS : KrakenStores) {O : Oracle} {τ : TState}
    {x y : CState × Ghost} {l : List (Nat × Entry)} (hc : Coupled3 O τ x l y)
    (hok : ∀ i e, (i, e) ∈ l → OkEntry x.2 i e) {p : BitVec 64} (hp : x.2.own p = .ro) (i : Nat) :
    y.1.mem[p]? = (τ.view i)[p]? := by
  have hnl : ∀ ie ∈ l, p ∉ ie.2.bytes := fun ie hie hb ↦ by
    rcases (hok ie.1 ie.2 hie).bytes hb with h | h <;> rw [hp] at h <;> cases h
  have hnb : ∀ e ∈ τ.buf i, p ∉ e.bytes := fun e he hb ↦ by
    rw [hc.buf i] at he
    rcases List.mem_append.mp he with he | he
    · have h := ownedEntry_of_mem_ownedPrefix he p hb
      rw [hp] at h
      cases h
    · exact hnl (i, e) (mem_lagOf he) hb
  rw [hc.replay.getElem?_of_not_mem hK hS hnl, hc.mem p, TState.view, getElem?_bufMem, bufGet_eq_none hnb,
    Option.none_or]
  simp [hp]

end

end X86.Conc
