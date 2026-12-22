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
public import LeanVM.Guest.Budget.BoundedL
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# The children loop, bounded

`l5K SB Bx Bs Bp`: an iteration's words but its frame and its tail call's: its three claim lists' digests (`Bx`, `Bs`, `Bp`) and `statement_digest` (`SB`). `loopChainB`: a loop's chain's words; `loopChain_complete`: a loop complete within them from each iteration given the rest; `loopChain_le`: they are linear in the iterations. `l5B`: the loop's words over the honest children.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Digest LeanVM.Guest.B1.Fwd
open LeanVM.Guest (GuestLimits)
open LeanVM.Guest.B1.Da (SlOk slEvs_holds regionL_of_mem limb0_gen_pow_mul exists_of_length_succ)
open LeanVM.Guest.B1 (CompleteAtD CompleteAtDT CompleteAtDTB CompleteAtDTBR CompleteAtL CompleteAtLR completeAtL_tail KidsDTB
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

/-- **A loop `g` complete from every counter within its chain's words**, from each iteration complete given the rest of the loop: `T t c` on its trees over the `t` iterations from `c`. -/
theorem loopChain_complete (fs : FnId → ℕ) (cert : FnId → V → ℕ) {k : ℕ} {g : FnId} {Lin : Layout} {argsOf : ℕ → List E}
    {T : ℕ → ℕ → Reader → Tree → Prop} {K : ℕ → ℕ} {nk : ℕ}
    (hstep : ∀ t c Bt, c + 1 + t = nk →
      (c + 1 < nk → CompleteAtLR fs cert k g Lin (argsOf (c + 1)) (Returns []) (T t (c + 1)) (· ≤ Bt)) →
      CompleteAtLR fs cert k g Lin (argsOf c) (Returns []) (T (t + 1) c)
        (· ≤ fs g + (if c + 1 < nk then Bt else fs (tailKey g)) + K c)) :
    ∀ c < nk, CompleteAtDTBR fs cert k g Lin (argsOf c) (Returns []) (T (nk - c) c)
      (loopChainB fs g K (nk - c - 1) c) := by
  have key : ∀ t c, c + 1 + t = nk →
      CompleteAtLR fs cert k g Lin (argsOf c) (Returns []) (T (t + 1) c) (· ≤ loopChainB fs g K t c) := by
    intro t
    induction t with
    | zero =>
      intro c hc
      refine (hstep 0 c 0 hc fun h => absurd h (by omega)).mono (fun x hx => le_of_le_of_eq hx ?_)
        fun _ _ ht => ht
      simp only [loopChainB, show ¬ c + 1 < nk by omega, ↓reduceIte]
    | succ t ih =>
      intro c hc
      refine (hstep (t + 1) c _ hc fun _ => ih (c + 1) (by omega)).mono (fun x hx => le_of_le_of_eq hx ?_)
        fun _ _ ht => ht
      simp only [loopChainB, show c + 1 < nk by omega, ↓reduceIte]
  intro c hc
  rw [show nk - c = nk - c - 1 + 1 by omega]
  exact (key (nk - c - 1) c (by omega)).toDTBR

/-- **A loop's chain's words**: its iterations' frames, its last call's phantom, and each iteration's constant part. -/
theorem loopChain_le (fs : FnId → ℕ) (g : FnId) (K : ℕ → ℕ) : ∀ t c, loopChainB fs g K t c ≤
    (t + 1) * fs g + fs (tailKey g) + ∑ i ∈ Finset.range (t + 1), K (c + i)
  | 0, c => by simp [loopChainB]
  | t + 1, c => by
    have ih := loopChain_le fs g K t (c + 1)
    rw [loopChainB, Finset.sum_range_succ']
    have e : ∑ i ∈ Finset.range (t + 1), K (c + 1 + i) = ∑ i ∈ Finset.range (t + 1), K (c + (i + 1)) :=
      Finset.sum_congr rfl fun i _ => by rw [Nat.add_right_comm, Nat.add_assoc]
    rw [e] at ih
    have e2 : (t + 1 + 1) * fs g = fs g + (t + 1) * fs g := by ring
    simp only [Nat.add_zero]
    omega

/-- **The honest children loop's words bound**: `loopChainB` over the `nc` children, child `c`'s
iteration within its frame and its callees' bounds (`l5K`). -/
def l5B (fs : FnId → ℕ) (SB : FnId → ℕ) (Bxs Bss Bps : ℕ → ℕ) (w : NodeWitness) : ℕ :=
  loopChainB fs fn_idx% «main_loop6» (fun c => l5K SB (Bxs c) (Bss c) (Bps c)) (w.children.length - 1) 0

end
end LeanVM.Guest.B1.Main
