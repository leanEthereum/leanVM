/-
  LeanVM.Guest.B1.Main.MainGoalsHL5TB

  `main`'s honest children loop's words bound before the memory.
-/

module

public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop6
public import LeanVM.Guest.Memory.Alloc
public import Security.GuestSoundness
import LeanVM.Guest.B1.Da.AtBase
import LeanVM.Guest.B1.Main.KidsT
import LeanVM.Guest.Limits
import LeanVM.Guest.Budget.Bounded

/-!
# The children loop, bounded

`l5K SB Bx Bs Bp`: an iteration's words but its frame and its tail call's: its three claim lists' digests (`Bx`, `Bs`, `Bp`) and `statement_digest` (`SB`). `loopChainB`: a loop's chain's words. `l5B`: the loop's words over the honest children.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Digest LeanVM.Guest.B1.Fwd
open LeanVM.Guest (GuestLimits)
open LeanVM.Guest.B1.Da (SlOk slEvs_holds regionL_of_mem limb0_gen_pow_mul exists_of_length_succ)
open LeanVM.Guest.B1 (CompleteAtD CompleteAtDT CompleteAtDTB CompleteAtL completeAtL_tail KidsDTB
  kidsBoundL Returns Kid OutsOk CallsMatch RegionsOk outRegion
  DisjL Within disj_append disj_nil kidsFromIn_of_kidsD regionsOk_of within_append bufL bufL_within
  bufL_disj bufL_region LowDef)

@[expose] public section

/-- **An iteration's words but its frame and its tail call's.** -/
def l5K (SB : FnId → ℕ) (Bx Bs Bp : ℕ) : ℕ := Bx + Bs + Bp + SB fn_idx% «statement_digest»

/-- **The loop `g`'s words over its last `t + 1` iterations from child `c`**: each iteration's frame
and constant part `K c`, the last one's phantom tail call's tail. -/
def loopChainB (fs : FnId → ℕ) (g : FnId) (K : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, c => fs g + fs (tailKey g) + K c
  | t + 1, c => fs g + loopChainB fs g K t (c + 1) + K c

/-- **The honest children loop's words bound**: `loopChainB` over the `nc` children, child `c`'s
iteration within its frame and its callees' bounds (`l5K`). -/
def l5B (fs : FnId → ℕ) (SB : FnId → ℕ) (Bxs Bss Bps : ℕ → ℕ) (w : NodeWitness) : ℕ :=
  loopChainB fs fn_idx% «main_loop6» (fun c => l5K SB (Bxs c) (Bss c) (Bps c)) (w.children.length - 1) 0

end
end LeanVM.Guest.B1.Main
