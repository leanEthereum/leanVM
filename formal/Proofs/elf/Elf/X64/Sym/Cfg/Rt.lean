module

public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverAsm.Statement.Runtime.Alloc

/-!
# Calls into the runtime in a cut proof

The prover's code calls the C library (`memcpy`, the allocator) under contracts that frame the
runtime's memory, not a list of ranges (`ProverAsm.Runtime.RtPre`, `RtPost`, `Handed`). Here:

- `CallEff.of_rtpost`: a call's `RtPost` is a `CallEff` whose footprint is the runtime's memory
  `σ.own`, the scratch stack, the caller's gift `G` and the bytes that were not data memory. The
  function's outer memory `Out` holds the runtime's memory at the entry, the scratch stack and the
  gift; what the runtime owns later is in it or was not data memory at the entry (the last clause
  of `RtPost`), which is the proof's own invariant.
- `fresh2_handed`: the block a call handed out (`Handed`) as the new born region of the cut after
  the call.
-/

namespace NativeRustcX64.Sym.Cfg

open ProverAsm.Runtime

@[expose] public section

variable [Kraken.Labels]

/-- **A call into the runtime is a `CallEff`.** `hown`, `hscr` and `hG` put the runtime's memory, the
scratch stack and the gift in the outer memory or where the entry had no data memory; the caller's
regions are data memory before the call and apart from all three (`hmapped`, `happ`). -/
theorem CallEff.of_rtpost {rt : Runtime} {S : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop}
    {d1 d2 m0 : MachineData} {E : Env} {Out : BitVec 64 → Prop} {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)}
    (hpost : RtPost rt S σ σ' G d1 d2) (hk0 : Kept m0.dmem d1.dmem)
    (hown : ∀ a, σ.own a → Out a ∨ Unm m0 a) (hscr : ∀ a, scratch d1 S a → Out a ∨ Unm m0 a)
    (hG : ∀ a, G a → Out a ∨ Unm m0 a)
    (hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (happ : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, ¬(σ.own (b + BitVec.ofNat 64 i) ∨ scratch d1 S (b + BitVec.ofNat 64 i) ∨
        G (b + BitVec.ofNat 64 i))) :
    CallEff E Out m0 B g' p clim
      (fun a => σ.own a ∨ scratch d1 S a ∨ G a ∨ (d1.dmem.get? a).isNone) d1 d2 where
  frame := hpost.2.2.2.1.mono fun a h => .inr (.inl h)
  rc a h := by
    rcases h with h | h | h | h
    · exact hown a h
    · exact hscr a h
    · exact hG a h
    · refine .inr ?_
      unfold Unm
      cases h0 : m0.dmem.get? a with
      | none => rfl
      | some _ =>
        have := hk0 a (by rw [h0]; rfl)
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
  apart r b n hr i hi h := by
    rcases h with h | h | h | h
    · exact happ r b n hr i hi (.inl h)
    · exact happ r b n hr i hi (.inr (.inl h))
    · exact happ r b n hr i hi (.inr (.inr h))
    · have := hmapped r b n hr i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  kept := hpost.1.2
  saved := hpost.1.1

/-- **The block a call handed out** is the new born region of the cut after the call (`B`'s region
`p`, the only new one): the runtime handed it out as `Handed` says, and `B`'s other regions are
data memory before the call and not the runtime's. -/
theorem fresh2_handed {S : Nat} {σ σ' : RtState} {d1 d2 m0 : MachineData}
    {Out : BitVec 64 → Prop} {B : Cut2} {g' : Nat → BitVec 64} {p : Nat}
    (hlen : B.rs.length = p + 1) (hborn : p ∈ B.born) (hk0 : Kept m0.dmem d1.dmem)
    (hown : ∀ a, σ.own a → Out a ∨ Unm m0 a) {b : BitVec 64} {n : Nat}
    (hb : (B.regions g')[p]? = some (b, n)) (hn : 0 < n)
    (hH : Handed S σ σ' (fun _ ↦ False) d1 d2 b n)
    (hreg : ∀ (r2 : Nat) (b2 : BitVec 64) (n2 : Nat), r2 ≠ p →
      (B.regions g')[r2]? = some (b2, n2) →
      0 < n2 ∧ Mapped d1.dmem b2 n2 ∧ ∀ j < n2, ¬σ.own (b2 + BitVec.ofNat 64 j)) :
    Fresh2 m0 d2 Out B g' p := by
  refine fresh2_new hlen hborn hb hH.1 hH.2.1 (fun r2 b2 n2 hne hb2 _ => ?_) (fun i hi => ?_)
  · obtain ⟨hn2, hmap2, hnotown⟩ := hreg r2 b2 n2 hne hb2
    refine Classical.byContradiction fun hap => ?_
    obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
    obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
    obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
    rcases (hH.2.2 i hi).1 with h | h | h
    · rw [hj'] at h
      exact hnotown j hj h
    · have := hmap2 j hj
      rw [← hj', Option.isNone_iff_eq_none.mp h] at this
      cases this
    · exact h
  · rcases (hH.2.2 i hi).1 with h | h | h
    · rcases hown _ h with h | h
      · exact .inl h
      · exact .inr (Option.isNone_iff_eq_none.mp h)
    · refine .inr ?_
      cases h0 : m0.dmem.get? (b + BitVec.ofNat 64 i) with
      | none => rfl
      | some _ =>
        have := hk0 _ (by rw [h0]; rfl)
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
    · exact h.elim

end

end NativeRustcX64.Sym.Cfg
