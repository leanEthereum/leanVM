module

public import Elf.X64.Sym.Cfg.Rt

/-!
# A call into the runtime with a gift partly in the caller's regions

`CallEff.of_rtpost_mix`: as `CallEff.of_rtpost` and `CallEff.of_rtpost_in` together. The caller's gift `G` lies
partly in the callee's ranges `clim` of the caller's regions and partly in `Gx`, outside them, in the outer memory
or where the entry had no data memory: a `Vec`'s `RawVecInner` in the caller's frame and its block, which no region
of the cut covers, as `do_reserve_and_handle` and `grow_one` take them.
-/

namespace NativeRustcX64.Sym.Cfg

open ProverAsm.Runtime

@[expose] public section

/-- **A call into the runtime whose gift is partly the caller's** is a `CallEff`: the gift `G` lies in the callee's
ranges `clim` of the caller's regions or in `Gx`, which lies in the outer memory or where the entry had no data memory
and is apart from the caller's regions; the footprint is the runtime's memory, the scratch stack, `Gx` and the bytes
that were not data memory. -/
theorem CallEff.of_rtpost_mix [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {G Gx : BitVec 64 → Prop}
    {d1 d2 m0 : MachineData} {E : Env} {Out : BitVec 64 → Prop} {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)}
    (hpost : RtPost rt S σ σ' G d1 d2) (hk0 : Kept m0.dmem d1.dmem)
    (hown : ∀ a, σ.own a → Out a ∨ Unm m0 a) (hscr : ∀ a, scratch d1 S a → Out a ∨ Unm m0 a)
    (hG : ∀ a, G a → InLim E clim a ∨ Gx a) (hGx : ∀ a, Gx a → Out a ∨ Unm m0 a)
    (hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (happ : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, ¬(σ.own (b + BitVec.ofNat 64 i) ∨ scratch d1 S (b + BitVec.ofNat 64 i) ∨
        Gx (b + BitVec.ofNat 64 i))) :
    CallEff E Out m0 B g' p clim
      (fun a => σ.own a ∨ scratch d1 S a ∨ Gx a ∨ (d1.dmem.get? a).isNone) d1 d2 where
  frame := hpost.2.2.2.1.mono fun a h => by
    rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · rcases hG a h with h | h
      · exact .inl h
      · exact .inr (.inl (.inr (.inr (.inl h))))
    · exact .inr (.inl (.inr (.inr (.inr h))))
  rc a h := by
    rcases h with h | h | h | h
    · exact hown a h
    · exact hscr a h
    · exact hGx a h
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

end

end NativeRustcX64.Sym.Cfg
