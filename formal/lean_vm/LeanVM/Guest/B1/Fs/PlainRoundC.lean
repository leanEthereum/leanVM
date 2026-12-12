/-
  LeanVM.Guest.B1.Fs.PlainRoundC

  `plain_round` complete, placed, within its frame: from a run of the sponge's state and the
  round's two stream words, it returns a pointer to the run of the state after its squeeze.
-/

module

public import LeanVM.Guest.B1.Fs.PlainRound
public import LeanVM.Guest.B1.Fs.LeafPlaced

/-!
# `plain_round`, placed

Its body is straight, without a `HeapBuf`, its one frame run the permutation's thirteen outputs
from `.n 31`, its pointer `.n 47` returned first through `.n 48`. Its relation is its meaning
(`plain_round_holds`), which a memory holding the input state's run, the two words and the output
run satisfies, so `completeAtDTB_of_runLeaf` places it.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-- **What `plain_round` returns** after the squeeze `s` (its challenge `s.1`), from the
cursor `cur` at the round's words `c0`, `c2` and the claim: a pointer to the run of the state
`s.2.state`, the cursor two words on, `c0 + r (claim + (1 + r) c2)` and `r`. -/
def PlainRoundOut (s : E × Fs) (cur claim c0 c2 : E) : List E → Main.Layout → Prop := fun rets L =>
  ∃ q, rets = [ofK (addressOfIndex q), cur * gen ^ 2, c0 + s.1 * (claim + (1 + s.1) * c2), s.1] ∧
    L = [(q, cellsList s.2.state)]

/-- `plain_round`'s atoms. -/
noncomputable def prAtoms : List Atom := ((straightBody (fn% «plain_round»).body).getD ([], [])).1

theorem pr_straight : straightBody (fn% «plain_round»).body =
    some (prAtoms, [.n 48, .n 51, .n 57, .n 58]) := rfl

theorem pr_params : (fn% «plain_round»).params = [.n 0, .n 1, .n 2] := rfl

theorem pr_runs : runs (prAtoms.map Ev.atom) = [(.n 31, 13)] := rfl

theorem pr_addrs : addrs (prAtoms.map Ev.atom) = [(.n 47, .n 31)] := rfl

theorem pr_copy : prAtoms[35]? = some (.copy (.n 48) (.n 47)) := rfl

theorem pr_frame : Atom.frameAddr (.n 47) [.n 31, .n 32, .n 33, .n 34, .n 35, .n 36, .n 37, .n 38, .n 39,
    .n 40, .n 41, .n 42, .n 43] ∈ Lift.blockAtoms (fn% «plain_round»).body :=
  List.mem_of_getElem? (i := 34) (by rfl)

theorem pr_loads (σ : Val) : loadAddrs σ (prAtoms.map Ev.atom) =
    [(σ (.n 1)).limb 0 * addressOfIndex 0, (σ (.n 1)).limb 0 * addressOfIndex 1,
      (σ (.n 0)).limb 0 * addressOfIndex 8, (σ (.n 0)).limb 0 * addressOfIndex 9,
      (σ (.n 0)).limb 0 * addressOfIndex 10, (σ (.n 0)).limb 0 * addressOfIndex 11,
      (σ (.n 0)).limb 0 * addressOfIndex 12] := rfl

/-- **`plain_round` is complete, placed, within its frame**: on a memory holding the run of
`S`'s cells at `g^fsE` and the round's words `c0`, `c2` at `g^curE`, it returns a pointer to the run
of the state after the round's squeeze, which lies in its frame (`PlainRoundOut`). -/
theorem plain_round_completeAt (fs : FnId → ℕ) (cert : FnId → V → ℕ) (hfit : Lift.RunsFit fs cert)
    (κ : ℕ) (S : KeccakState) (c0 c2 claim : E) (fsE curE : ℕ) :
    CompleteAtDTB fs cert κ fn_idx% «plain_round» [(fsE, cellsList S), (curE, [c0, c2])]
      [ofK (addressOfIndex fsE), ofK (addressOfIndex curE), claim]
      (PlainRoundOut (((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze) (ofK (addressOfIndex curE)) claim c0 c2)
      (fun _ => True) (fs fn_idx% «plain_round») := by
  have hf := hfit _ _ find_plain_round _ _ _ pr_frame
  simp only [List.length_cons, List.length_nil] at hf
  have hsim := ((sim_ofWords S).absorbAll [c0, c2] dsObserve).squeeze
  refine completeAtDTB_of_runLeaf find_plain_round pr_straight rfl κ le_rfl fun fp => ?_
  have hreg : ∀ b xs k, (b, xs) ∈ [(fsE, cellsList S), (curE, [c0, c2])] → k < xs.length →
      RegionL [(fsE, cellsList S), (curE, [c0, c2])] (b + k) :=
    fun b xs k hm hk => ⟨(b, xs), hm, by simp, by simp [hk]⟩
  refine ⟨[ofK (addressOfIndex (fp + cert fn_idx% «plain_round» (.n 31))),
    ofK (addressOfIndex curE) * gen ^ 2, c0 + (((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze).1 *
      (claim + (1 + (((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze).1) * c2),
    (((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze).1],
    [(fp + cert fn_idx% «plain_round» (.n 31),
    cellsList ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.2.state)], ⟨_, rfl, rfl⟩,
    fun q hq => ?_, List.pairwise_singleton _ _, fun i hi => ?_, fun rd _ hm => ⟨?_, ?_⟩⟩
  · rw [List.mem_singleton] at hq
    subst hq
    simp only [cellsList, List.length_cons, List.length_nil]
    omega
  · obtain ⟨q, hq, h1, h2⟩ := hi
    rw [List.mem_singleton] at hq
    subst hq
    rw [pr_runs]
    exact ⟨_, List.mem_singleton_self _, h1, by simpa [cellsList] using h2⟩
  · refine (plain_round_holds rd _ _).mpr ?_
    simp only [MeaningPlainRound]
    refine ⟨c0, c2, hm (curE, [c0, c2]) (by simp), capOf S,
      (ptrAt_of_readsCells (hm (fsE, cellsList S) (by simp))).capAt, ?_⟩
    rw [hsim]
    exact ⟨_, stateAt_of_readsCells (hm (_, _) (List.mem_cons_self ..)), rfl⟩
  · intro σ hp hr has
    rw [pr_params] at hp
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at hp hr
    have hc : σ (.n 48) = σ (.n 47) := has _ (List.mem_of_getElem? pr_copy)
    refine ⟨fun q hq => ?_, fun A hA => ?_⟩
    · rw [pr_addrs, List.mem_singleton] at hq
      subst hq
      show σ (.n 47) = _
      rw [← hc]
      exact hr.1
    · rw [pr_loads, hp.1, hp.2.1] at hA
      simp only [Main.addr_ofK, List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, rfl, hreg curE [c0, c2] 0 (by simp) (by simp)⟩
      · exact ⟨_, rfl, hreg curE [c0, c2] 1 (by simp) (by simp)⟩
      all_goals exact ⟨_, rfl, hreg fsE (cellsList S) _ (by simp) (by simp [cellsList])⟩

/-- `plain_round_completeAt` without its trees' predicate. -/
theorem plain_round_completeAtB (fs : FnId → ℕ) (cert : FnId → V → ℕ) (hfit : Lift.RunsFit fs cert)
    (κ : ℕ) (S : KeccakState) (c0 c2 claim : E) (fsE curE : ℕ) :
    CompleteAtB fs cert κ fn_idx% «plain_round» [(fsE, cellsList S), (curE, [c0, c2])]
      [ofK (addressOfIndex fsE), ofK (addressOfIndex curE), claim]
      (PlainRoundOut (((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze) (ofK (addressOfIndex curE)) claim c0 c2)
      (fs fn_idx% «plain_round») :=
  (plain_round_completeAt fs cert hfit κ S c0 c2 claim fsE curE).toCompleteAtB

end
end LeanVM.Guest.B1
