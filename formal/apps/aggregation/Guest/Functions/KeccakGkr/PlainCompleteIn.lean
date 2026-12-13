/-
  Guest.Functions.KeccakGkr.PlainCompleteIn

  `keccak_plain_rounds` complete, placed, within its frame: from a run of the sponge's state it
  returns a pointer to the run of the last round's state, the cursor and the final claim.
-/

module

public import Guest.Functions.KeccakGkr.PlainComplete
public import Guest.Functions.FiatShamir.LeafPlaced
import Guest.Functions.KeccakGkr.Plain

/-!
# `keccak_plain_rounds`, placed

Both specializations are straight leaves (`plain_ok`, by the kernel) loading the cursor below `2n`,
the input state's run and the point below `n`, their one frame run the last permutation's outputs,
its pointer returned first. Their relation holds on a memory holding the input run, the stream
words, the challenges and the output run (`keccak_plain_rounds_complete`), so
`completeAtDTB_of_runLeafOk` places them.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Functions Common.Parameters
open LeanVM.Guest.Memory
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open Common

@[expose] public section

/-- Both specializations are straight leaves loading the cursor below `2n`, the input run and the
point below `n`, returning the run of their last permutation from `.n (24n - 3)` first. -/
theorem plain_ok : ∀ n ∈ [4, 6], RunLeafOk (plainName n) [(1, 2 * n), (0, 13), (3, n)] (24 * n + 15)
    (24 * n - 3) (24 * n + 16) 0 13 := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl
  · exact runLeafOk_of find_plain4 (by decide +kernel)
  · exact runLeafOk_of find_plain6 (by decide +kernel)

private theorem plain_run_length : ∀ (ms : List (E × E)) (v : E) (s : Fs), (plainRun ms v s).1.length = ms.length
  | [], _, _ => rfl
  | (_, _) :: ms, v, s => by simp [plainRun, plain_run_length ms]

private theorem pairs_length : ∀ ms : List (E × E), (ms.flatMap fun m ↦ [m.1, m.2]).length = 2 * ms.length
  | [] => rfl
  | _ :: ms => by simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
      pairs_length ms]; omega

/-- **`keccak_plain_rounds__L{n}` is complete, placed, within its frame**: on a memory holding the run
of `S`'s cells at `g^fsE`, the rounds' stream words `ms` at `g^curE` and their challenges from
`⟨S, []⟩` at `g^ptE`, it returns a pointer to the run of the last round's state, the cursor `2n`
words on and the final claim. -/
theorem keccak_plain_rounds_completeAt (fs : FnId → ℕ) (cert : FnId → V → ℕ) (hfit : Lift.RunsFit fs cert)
    (κ : ℕ) {n : ℕ} (hn : n ∈ [4, 6]) (S : KeccakState) (ms : List (E × E)) (hm : ms.length = n)
    (v tabs : E) (fsE curE ptE : ℕ) :
    CompleteAtDTB fs cert κ (plainName n)
      [(fsE, cellsList S), (curE, ms.flatMap fun m ↦ [m.1, m.2]), (ptE, (plainRun ms v ⟨S, []⟩).1)]
      [ofK (addressOfIndex fsE), ofK (addressOfIndex curE), v, ofK (addressOfIndex ptE), tabs]
      (RunOut (plainRun ms v ⟨S, []⟩).2.2.state []
        [ofK (addressOfIndex curE) * gen ^ (2 * n), (plainRun ms v ⟨S, []⟩).2.1])
      (fun _ => True) (fs (plainName n)) := by
  refine completeAtDTB_of_runLeafOk (plain_ok n hn) κ le_rfl (fun q hq t ht => ?_) hfit fun fp =>
    ⟨_, _, ⟨_, rfl, rfl⟩, by simp [cellsList], rfl, fun rd _ hmem => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨curE + t, Main.addr_ofK _ _, ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by simp,
        by rw [pairs_length, hm]; omega⟩⟩
    · exact ⟨fsE + t, Main.addr_ofK _ _, ⟨_, List.mem_cons_self .., by simp,
        by simp only [cellsList, List.length_cons, List.length_nil]; omega⟩⟩
    · exact ⟨ptE + t, Main.addr_ofK _ _, ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_singleton_self _)), by simp, by rw [plain_run_length, hm]; omega⟩⟩
  · exact keccak_plain_rounds_complete hn hm (hmem (curE, _) (.tail _ (.tail _ (.head _))))
      (ptrAt_of_readsCells (hmem (fsE, cellsList S) (.tail _ (.head _)))) (hmem (ptE, _) (.tail _ (.tail _ (.tail _ (.head _)))))
      (stateAt_of_readsCells (hmem (_, _) (List.mem_cons_self ..)))

end
end LeanVM.Guest.Functions.VerifySub
