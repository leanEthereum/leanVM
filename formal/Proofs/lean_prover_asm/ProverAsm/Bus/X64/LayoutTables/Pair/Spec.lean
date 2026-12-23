module

public import ProverAsm.Bus.X64.LayoutTables.Pair.Entry
public import ProverAsm.Bus.X64.LayoutTables.Pair.Slot
public import ProverAsm.Bus.X64.LayoutTables.Pair.Exit

/-!
# `Flushes::pair` meets its contract

The cuts in order: the entry and `push`'s `grow_one` to `j1` (`entry_step`), `push`'s slot (`j1_step`),
`push`'s store and `pull`'s `grow_one` to `j2` (`t1_step`), `pull`'s slot (`j2_step`), `pull`'s store and
the return (`t2_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Pair

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime
open ProverX64V3Clmul.Verifier.FlushesPair

set_option Elab.async false

@[expose] public section

/-- **`<verifier::layout::Flushes>::pair` meets its contract**, with `grow_one`'s contract for `Sg` bytes
of stack and `Sg + 48` bytes for `pair`. -/
theorem pair_spec [Host] {k : Nat} {rt : Runtime} {S Sg : Nat} (hp : Placed code k)
    (hgrow : Statement.RawVec.GrowOneSpecFor formsGrowOneLabel 24 8 rt Sg) (hSg : Sg + 48 ≤ S) :
    PairSpec rt S := by
  intro σ0 bP bL lP lL m0 hpre
  have hS : 48 ≤ S := by omega
  have hl : Kraken.label! pairLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp hgrow hSg hpre) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inr h)
  refine Eventually.bind (j1_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (t1_step hp hgrow hSg hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inr h)
  refine Eventually.bind (j2_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  exact t2_step hp hpre hS hA

end

/-- info: 'ProverAsm.Bus.X64.LayoutTables.Pair.pair_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pair_spec

end ProverAsm.Bus.X64.LayoutTables.Pair
