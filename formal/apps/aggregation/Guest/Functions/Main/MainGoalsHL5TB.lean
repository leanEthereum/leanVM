/-
  Guest.Functions.Main.MainGoalsHL5TB

  `main`'s honest children loop's words bound before the memory.
-/

module

public import Guest.Data.NameStrings
import Guest.ValRef
import Guest.Data.ValNames.main_loop4
public import Guest.Memory.Alloc
public import Guest.Statement.LeanVmGuest
import Guest.Functions.Da.AtBase
import Guest.Functions.Main.KidsT
import Guest.Limits
import Guest.CompletenessBounds.Bounded

/-!
# The children loop, bounded

`l5K SB Bx Bs Bv`: an iteration's words but its frame and its tail call's: its claim lists'
digests (`Bx`, `Bs`), `statement_digest` (`SB`), `verify_sub` (`Bv`). `l5ChainB`: the chain's words.
`l5B`: the loop's words over the honest children.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node
open Common.Parameters
open Common.Parameters (gen)
open LeanVM.Guest.Functions.Digest LeanVM.Guest.Functions.ForwardEval
open LeanVM.Guest (GuestLimits)
open LeanVM.Guest.Functions.Da (SlOk slEvs_holds regionL_of_mem limb0_gen_pow_mul exists_of_length_succ)
open LeanVM.Guest.Functions (CompleteAtD CompleteAtDT CompleteAtDTB CompleteAtL completeAtL_tail KidsDTB
  kidsBoundL Returns Kid OutsOk CallsMatch RegionsOk outRegion
  DisjL Within disj_append disj_nil kidsFromIn_of_kidsD regionsOk_of within_append bufL bufL_within
  bufL_disj bufL_region LowDef)

@[expose] public section

/-- **An iteration's words but its frame and its tail call's.** -/
def l5K (SB : FnId → ℕ) (Bx Bs Bv : ℕ) : ℕ := Bx + Bs + SB fn_idx% «statement_digest» + Bv

/-- **`main_loop4`'s words over its last `t + 1` iterations from child `c`**: each iteration's frame
and constant part `K c`, the last one's phantom tail call's tail. -/
def l5ChainB (fs : FnId → ℕ) (K : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, c => fs fn_idx% «main_loop4» + fs (tailKey fn_idx% «main_loop4») + K c
  | t + 1, c => fs fn_idx% «main_loop4» + l5ChainB fs K t (c + 1) + K c

/-- **The honest children loop's words bound**: `l5ChainB` over the `nc` children, child `c`'s
iteration within its frame and its callees' bounds (`l5K`). -/
def l5B (fs : FnId → ℕ) (SB : FnId → ℕ) (Bxs Bss Bv : ℕ → ℕ) (w : NodeWitness) : ℕ :=
  l5ChainB fs (fun c => l5K SB (Bxs c) (Bss c) (Bv c)) (w.children.length - 1) 0

end
end LeanVM.Guest.Functions.Main
