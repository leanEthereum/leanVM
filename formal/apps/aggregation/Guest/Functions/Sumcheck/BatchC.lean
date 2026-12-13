/-
  Guest.Functions.Sumcheck.BatchC

  `batch_sumcheck__L23` complete, placed, within its frame: from a run of the sponge's state it
  returns a pointer to the run of the final state and the final claim.
-/

module

public import Guest.Functions.Sumcheck.Batch
public import Guest.Functions.FiatShamir.LeafPlaced
import Guest.Functions.Common.Find
import Common.KernelRfl

/-!
# `batch_sumcheck`, placed

Its body is a straight leaf (`bs_ok`, by the kernel) loading the input run, the rounds' words at
`msgs` and the challenges' slots at `point`, its one frame run the last permutation's outputs, its
pointer returned first. Its relation holds on a memory holding them and the output run
(`batch_sumcheck_holds`), so `completeAtDTB_of_runLeafOk` places it.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open Common.Parameters
open Common

@[expose] public section

theorem bs_ok : RunLeafOk fn_idx% «batch_sumcheck__L23» [(0, 13), (1, 46), (3, 23)] 613 593 614 0 13 :=
  runLeafOk_of (coreProgram_find?_at (j := idx% «batch_sumcheck__L23») (f := Fn.«batch_sumcheck__L23».core)
    (by kernel_rfl) (by decide +kernel)) (by decide +kernel)

private theorem bsRun_length : ∀ (rounds : List (E × E)) (claim : E) (s : Fs),
    (bsRun rounds claim s).1.1.length = rounds.length
  | [], _, _ => rfl
  | (_, _) :: rest, claim, s => by simp [bsRun, bsRun_length rest]

private theorem pairs_length : ∀ gs : List (E × E), (gs.flatMap fun g ↦ [g.1, g.2]).length = 2 * gs.length
  | [] => rfl
  | _ :: gs => by simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
      pairs_length gs]; omega

/-- **`batch_sumcheck__L23` is complete, placed, within its frame**: on a memory holding the run of
`S`'s cells at `g^fsE`, the rounds' words at `g^mE` and their challenges from `⟨S, []⟩` at `g^ptE`,
it returns a pointer to the run of the final state and the final claim of `bsRun`. -/
theorem batch_sumcheck_completeAt (fs : FnId → ℕ) (cert : FnId → V → ℕ) (hfit : Lift.RunsFit fs cert)
    (κ : ℕ) (S : KeccakState) (rounds : List (E × E)) (hl : rounds.length = 23) (running tabs : E)
    (fsE mE ptE : ℕ) :
    CompleteAtDTB fs cert κ fn_idx% «batch_sumcheck__L23»
      [(fsE, cellsList S), (mE, rounds.flatMap fun g ↦ [g.1, g.2]), (ptE, (bsRun rounds running ⟨S, []⟩).1.1)]
      [ofK (addressOfIndex fsE), ofK (addressOfIndex mE), running, ofK (addressOfIndex ptE), tabs]
      (RunOut (bsRun rounds running ⟨S, []⟩).2.state [] [(bsRun rounds running ⟨S, []⟩).1.2])
      (fun _ => True) (fs fn_idx% «batch_sumcheck__L23») := by
  obtain ⟨g, rest, rfl⟩ : ∃ g rest, rounds = g :: rest :=
    match rounds, hl with
    | g :: rest, _ => ⟨g, rest, rfl⟩
  have hsim := (sim_ofWords S).bsRun_cons g rest running
  refine completeAtDTB_of_runLeafOk bs_ok κ le_rfl (fun q hq t ht => ?_) hfit fun fp =>
    ⟨_, _, ⟨_, rfl, rfl⟩, by simp [cellsList], rfl, fun rd _ hm => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨fsE + t, Main.addr_ofK _ _, ⟨_, .head _, by simp,
        by simp only [cellsList, List.length_cons, List.length_nil]; omega⟩⟩
    · exact ⟨mE + t, Main.addr_ofK _ _, ⟨_, .tail _ (.head _), by simp, by rw [pairs_length, hl]; omega⟩⟩
    · exact ⟨ptE + t, Main.addr_ofK _ _, ⟨_, .tail _ (.tail _ (.head _)), by simp,
        by rw [bsRun_length, hl]; omega⟩⟩
  · refine (batch_sumcheck_holds rd _ _).mpr ?_
    simp only [MeaningBatchSumcheck]
    refine ⟨g :: rest, hl, hm (mE, _) (.tail _ (.tail _ (.head _))), capOf S,
      (ptrAt_of_readsCells (hm (fsE, cellsList S) (.tail _ (.head _)))).capAt, ?_⟩
    rw [hsim]
    exact ⟨hm (ptE, _) (.tail _ (.tail _ (.tail _ (.head _)))), _, stateAt_of_readsCells (hm (_, _) (.head _)), rfl⟩

end
end LeanVM.Guest.Functions
