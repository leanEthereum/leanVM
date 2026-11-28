/-
  Rv64mc.Proof.Layout.StackedBlocksBF

  `stacked_blocks` (186) with no abort and its value (`SpecBF`): `StackedBlocksB.SpecB`'s precondition, track P5b's
  functional postcondition (`StackedBlocksW.PostF`: the blocks are `Model.stackedBlocksRust n`, so each below `n`).
  From the no-abort contract at a heap end `e₀.lowerHeap h` and P5b's functional contract at `e₀`, whose heap end is
  at most `HEAP_END` (`HoldsT.of_holds_lower`): P5b's proof takes `alloc`'s total contract, which holds only at the
  image's heap end, so it cannot be instantiated at the lower ends `within` needs, while this combination can.

  ## Main definitions

  * `SpecBF`

  ## Main results

  * `combine`, `within`
-/

import Rv64mc.Proof.Layout.StackedBlocksB
import Rv64mc.Proof.Layout.StackedBlocksW
import Rv64mc.Proof.Runtime.RaiseB

namespace Rv64mc.Proof.Layout.StackedBlocksBF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Layout.StackedBlocksB (PreB SpecB sbBudget)

/-- **`stacked_blocks` with no abort, returning `Model.stackedBlocksRust n`.** -/
def SpecBF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (StackedBlocksW.PostF env) SretVecOut

/-- **The combination**: the no-abort contract at `e₀.lowerHeap h`, P5b's functional one at `e₀`. -/
theorem combine {e₀ : Env} {h : Word} {p : Lprog (Op Reg) Reg} {i need : Nat} (hb : SpecB (e₀.lowerHeap h) p i need)
    (hf : StackedBlocksW.SpecF e₀ p i need) (he : e₀.heapEnd.toNat ≤ 0x78000000) :
    SpecBF (e₀.lowerHeap h) p i need :=
  Isa.TContract.mono (hb.of_holds_lower hf.holds_abort fun _ _ ⟨⟨hs, hw, ha⟩, _⟩ hW =>
      ⟨⟨hs, Runtime.MemsetT.InWin.raise hw, ha⟩, hW.raise he⟩)
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hq, ⟨_, hl, hu⟩⟩, hc⟩ => ⟨⟨ha, hf, hs, hq, hl, hu⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- **Its heap use**: `NEXT` at most `sbBudget` higher. -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecBF env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => StackedBlocksW.PostF env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + sbBudget regs m) SretVecOut :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => StackedBlocksB.preB_lower h hE

end Rv64mc.Proof.Layout.StackedBlocksBF

/-- info: 'Rv64mc.Proof.Layout.StackedBlocksBF.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.StackedBlocksBF.combine
