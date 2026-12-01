module

public import X86.Pilot.WitPHEqt
public import X86.Pilot.WitPHOwnKit
public import X86.Pilot.WitPWalks01
public import X86.Cfg.Tac2
public import X86.Code.F.Prove_a5ef7a26
public import X86.Sym

/-!
# `Witness::prove`'s head: `eq_table(instance[..4])` (walk `w90`, cut 90 to 96)

Walk `w90` (`instance.len() > 3`, else the `ud2`; `eq_table`'s arguments: the slot at frame 33856, the instance's
pointer, 4), then `eq_table` by its contract. The instance is read-only (`roSame`).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove_a5ef7a26
open X86.Pilot.StackOpenDefs (at' esAt vecE)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept stkR nb2 run_ok)

@[expose] public section

theorem esAt_take (d : DataMem) (p : BitVec 64) {n k : Nat} (h : k ≤ n) : (esAt d p n).take k = esAt d p k := by
  unfold esAt
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

section
variable [XHostV] [AllocModel]

/-- **A read-only range outside the prover state's blocks** holds the entry's bytes at a cut. -/
theorem roSame {C : Callees} {R : Rep C} {K : Nat} (hK : 32 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st : MachineState} (bd : Body K m st) {a : BitVec 64} {n : Nat} (hro : RO K m a n)
    (hb : ∀ q, InRange a n q → ¬PsBlocks m q) : ∀ q, InRange a n q → st.data.dmem.get? q = m.dmem.get? q := by
  obtain ⟨tM, tN, tS, tG, tO, tP⟩ := hro
  intro q hq
  refine bd.fr q fun hw => ?_
  rcases hw with h' | h' | h' | h' | h' | h'
  · exact nb2 tO tN hpre.oN hq h'
  · exact nb2 tP tN hpre.psN hq h'
  · exact nb2 tS tN (stkR hpre hK).2.1 hq h'
  · exact nb2 tG tN base_nw hq h'
  · have := mapped_get tM hq; rw [h'] at this; exact absurd this (by decide)
  · exact hb q hq h'

end

end

end X86.Pilot.WitPHead
