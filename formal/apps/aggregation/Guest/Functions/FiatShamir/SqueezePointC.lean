/-
  Guest.Functions.FiatShamir.SqueezePointC

  `squeeze_point_from` and `opening_message` complete, placed, within their frames: from a run of
  the sponge's state they return a pointer to the run of the last permutation's state.
-/

module

public import Guest.Functions.FiatShamir.MessageComplete
public import Guest.Functions.FiatShamir.LeafPlaced
import Guest.Functions.Common.Find
import Common.KernelRfl
import Mathlib.Tactic.IntervalCases

/-!
# `squeeze_point_from` and `opening_message`, placed

Both bodies are straight, without a `HeapBuf`, their one frame run the last permutation's thirteen
outputs, its pointer returned. Their relations are their meanings (`squeeze_point_from_holds`,
`opening_message_holds`), which a memory holding the input state's run, the words they read and
store and the output run satisfies, so `completeAtDTB_of_runLeaf` places them.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open Common.Parameters Common.Transcript
open Common

@[expose] public section

/-- Each deployed `squeeze_point_from__L{i + 6}` is a straight leaf loading `point[0 .. i + 6)` and
`fs0[0 .. 13)`, returning the run of its last permutation from `.n (13 (i + 5))`. -/
theorem spf_ok : ∀ i < 25, RunLeafOk (spfName (i + 6)) [(2, i + 6), (0, 13)] (13 * (i + 6)) (13 * (i + 5))
    (13 * (i + 6) + 1) 0 13 := by
  intro i hi
  interval_cases i
  · exact runLeafOk_of (coreProgram_find?_at (n := spfName 6) (j := idx% «squeeze_point_from__L6»)
      (f := Fn.«squeeze_point_from__L6».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := spfName 7) (j := idx% «squeeze_point_from__L7»)
      (f := Fn.«squeeze_point_from__L7».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := spfName 8) (j := idx% «squeeze_point_from__L8»)
      (f := Fn.«squeeze_point_from__L8».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := spfName 9) (j := idx% «squeeze_point_from__L9»)
      (f := Fn.«squeeze_point_from__L9».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := spfName 10) (j := idx% «squeeze_point_from__L10»)
      (f := Fn.«squeeze_point_from__L10».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := spfName 11) (j := idx% «squeeze_point_from__L11»)
      (f := Fn.«squeeze_point_from__L11».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := spfName 12) (j := idx% «squeeze_point_from__L12»)
      (f := Fn.«squeeze_point_from__L12».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := spfName 13) (j := idx% «squeeze_point_from__L13»)
      (f := Fn.«squeeze_point_from__L13».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := spfName 14) (j := idx% «squeeze_point_from__L14»)
      (f := Fn.«squeeze_point_from__L14».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := spfName 15) (j := idx% «squeeze_point_from__L15»)
      (f := Fn.«squeeze_point_from__L15».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := spfName 16) (j := idx% «squeeze_point_from__L16»)
      (f := Fn.«squeeze_point_from__L16».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := spfName 17) (j := idx% «squeeze_point_from__L17»)
      (f := Fn.«squeeze_point_from__L17».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := spfName 18) (j := idx% «squeeze_point_from__L18»)
      (f := Fn.«squeeze_point_from__L18».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := spfName 19) (j := idx% «squeeze_point_from__L19»)
      (f := Fn.«squeeze_point_from__L19».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := spfName 20) (j := idx% «squeeze_point_from__L20»)
      (f := Fn.«squeeze_point_from__L20».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := spfName 21) (j := idx% «squeeze_point_from__L21»)
      (f := Fn.«squeeze_point_from__L21».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := spfName 22) (j := idx% «squeeze_point_from__L22»)
      (f := Fn.«squeeze_point_from__L22».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := spfName 23) (j := idx% «squeeze_point_from__L23»)
      (f := Fn.«squeeze_point_from__L23».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := spfName 24) (j := idx% «squeeze_point_from__L24»)
      (f := Fn.«squeeze_point_from__L24».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := spfName 25) (j := idx% «squeeze_point_from__L25»)
      (f := Fn.«squeeze_point_from__L25».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := spfName 26) (j := idx% «squeeze_point_from__L26»)
      (f := Fn.«squeeze_point_from__L26».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := spfName 27) (j := idx% «squeeze_point_from__L27»)
      (f := Fn.«squeeze_point_from__L27».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := spfName 28) (j := idx% «squeeze_point_from__L28»)
      (f := Fn.«squeeze_point_from__L28».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := spfName 29) (j := idx% «squeeze_point_from__L29»)
      (f := Fn.«squeeze_point_from__L29».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := spfName 30) (j := idx% «squeeze_point_from__L30»)
      (f := Fn.«squeeze_point_from__L30».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)

private theorem spf_squeezeN_length : ∀ (n : ℕ) (s : Fs), (s.squeezeN n).1.length = n
  | 0, _ => rfl
  | n + 1, s => by simp only [Fs.squeezeN, List.length_cons, spf_squeezeN_length n]

/-- **`squeeze_point_from__L{n}` is complete, placed, within its frame**: on a memory holding the run
of `S`'s cells at `g^fsE` and, at `g^ptE`, `first` and the `n - 1` challenges squeezed from `⟨S, []⟩`,
it returns a pointer to the run of the last squeeze's state. -/
theorem squeeze_point_from_completeAt (fs : FnId → ℕ) (cert : FnId → V → ℕ) (hfit : Lift.RunsFit fs cert)
    (κ : ℕ) {n : ℕ} (hn : n ∈ spfDeployed) (S : KeccakState) (first : E) (fsE ptE : ℕ) :
    CompleteAtDTB fs cert κ (spfName n)
      [(fsE, cellsList S), (ptE, first :: ((⟨S, []⟩ : Fs).squeezeN (n - 1)).1)]
      [ofK (addressOfIndex fsE), first, ofK (addressOfIndex ptE)]
      (RunOut ((⟨S, []⟩ : Fs).squeezeN (n - 1)).2.state [] []) (fun _ => True) (fs (spfName n)) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
  rw [List.mem_range] at hi
  have hsq := (sim_ofWords S).squeezeN_succ (i + 4)
  have hl := spf_squeezeN_length (i + 4 + 1) ⟨S, []⟩
  rw [show i + 6 - 1 = i + 4 + 1 by omega]
  refine completeAtDTB_of_runLeafOk (spf_ok i hi) κ le_rfl (fun q hq t ht => ?_) hfit fun fp =>
    ⟨_, _, ⟨_, rfl, rfl⟩, by simp [cellsList], rfl, fun rd _ hm => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨ptE + t, Main.addr_ofK _ _, ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by simp,
        by simp only [List.length_cons, hl]; omega⟩⟩
    · exact ⟨fsE + t, Main.addr_ofK _ _, ⟨_, List.mem_cons_self .., by simp,
        by simp only [cellsList, List.length_cons, List.length_nil]; omega⟩⟩
  · refine (squeeze_point_from_holds (i + 6) hn rd _ _).mpr ?_
    simp only [MeaningSqueezePointFrom]
    rw [show i + 6 - 1 = i + 4 + 1 by omega]
    refine ⟨capOf S, (ptrAt_of_readsCells (hm (fsE, cellsList S) (.tail _ (.head _)))).capAt, ?_⟩
    rw [hsq]
    exact ⟨hm (ptE, _) (.tail _ (.tail _ (.head _))), _, stateAt_of_readsCells (hm (_, _) (.head _)), rfl⟩

/-- The pointer of `opening_message__L{n}_L1`'s returned run. -/
def omRunP : ℕ → ℕ
  | 1 => 34
  | 6 => 66
  | 8 => 81
  | 12 => 106
  | 20 => 156
  | _ => 256

/-- Each deployed `opening_message__L{n}_L1` is a straight leaf loading the cursor below `n + 1`, the
output below `n` and the input run, returning the run of its last permutation third. -/
theorem om_ok : ∀ n, (n, 1) ∈ omDeployed → RunLeafOk (omName (n, 1)) [(1, n + 1), (2, n), (0, 13)] (omRunP n)
    (omRunP n - 15) (omRunP n + 1) 2 13 := by
  intro n hn
  simp only [omDeployed, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, and_true] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · exact runLeafOk_of (coreProgram_find?_at (n := omName (1, 1)) (j := idx% «opening_message__L1_L1»)
      (f := Fn.«opening_message__L1_L1».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := omName (6, 1)) (j := idx% «opening_message__L6_L1»)
      (f := Fn.«opening_message__L6_L1».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := omName (8, 1)) (j := idx% «opening_message__L8_L1»)
      (f := Fn.«opening_message__L8_L1».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := omName (12, 1)) (j := idx% «opening_message__L12_L1»)
      (f := Fn.«opening_message__L12_L1».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := omName (20, 1)) (j := idx% «opening_message__L20_L1»)
      (f := Fn.«opening_message__L20_L1».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)
  · exact runLeafOk_of (coreProgram_find?_at (n := omName (36, 1)) (j := idx% «opening_message__L36_L1»)
      (f := Fn.«opening_message__L36_L1».core) (by kernel_rfl) (by decide +kernel)) (by decide +kernel)

private theorem readsAt_append_one {rd : Reader} {p x : E} {xs : List E} (h : ReadsAt rd p (xs ++ [x])) :
    ReadsAt rd p xs ∧ LoadHolds rd p xs.length x := by
  refine ⟨fun k hk => ?_, ?_⟩
  · have := h k (by simp; omega)
    rwa [List.getElem_append_left hk] at this
  · simpa using h xs.length (by simp)

/-- **`opening_message__L{n}_L1` is complete, placed, within its frame**: on a memory holding the run
of `S`'s cells at `g^fsE`, the `n` words `xs` then the nonce `nn` at `g^curE` and `xs` at `g^outE`,
it returns the challenge and the pow cell of the last state `omState ⟨S, []⟩ xs (some nn)`, a pointer
to its run and the cursor past the nonce. -/
theorem opening_message_completeAt (fs : FnId → ℕ) (cert : FnId → V → ℕ) (hfit : Lift.RunsFit fs cert)
    (κ : ℕ) {n : ℕ} (hn : (n, 1) ∈ omDeployed) (S : KeccakState) (xs : List E) (hl : xs.length = n) (nn : E)
    (fsE curE outE : ℕ) :
    CompleteAtDTB fs cert κ (omName (n, 1)) [(fsE, cellsList S), (curE, xs ++ [nn]), (outE, xs)]
      [ofK (addressOfIndex fsE), ofK (addressOfIndex curE), ofK (addressOfIndex outE)]
      (RunOut (omState ⟨S, []⟩ xs (some nn))
        [challengeOf (omState ⟨S, []⟩ xs (some nn)), powCell (omState ⟨S, []⟩ xs (some nn))]
        [ofK (addressOfIndex curE) * gen ^ (n + 1)])
      (fun _ => True) (fs (omName (n, 1))) := by
  have hsim := (sim_ofWords S).omState xs (some nn)
  refine completeAtDTB_of_runLeafOk (om_ok n hn) κ le_rfl (fun q hq t ht => ?_) hfit fun fp =>
    ⟨_, _, ⟨_, rfl, rfl⟩, by simp [cellsList], rfl, fun rd _ hm => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨curE + t, Main.addr_ofK _ _, ⟨_, .tail _ (.head _), by simp, by simp [hl]; omega⟩⟩
    · exact ⟨outE + t, Main.addr_ofK _ _, ⟨_, .tail _ (.tail _ (.head _)), by simp, by simp [hl]; omega⟩⟩
    · exact ⟨fsE + t, Main.addr_ofK _ _, ⟨_, .head _, by simp,
        by simp only [cellsList, List.length_cons, List.length_nil]; omega⟩⟩
  · refine (opening_message_holds (n, 1) hn rd _ _).mpr ?_
    obtain ⟨hcur, hnn⟩ := readsAt_append_one (hm (curE, _) (.tail _ (.tail _ (.head _))))
    simp only [MeaningOpeningMessage, ↓reduceIte]
    refine ⟨xs, hl, hcur, hm (outE, _) (.tail _ (.tail _ (.tail _ (.head _)))), nn, fun _ => hl ▸ hnn, capOf S,
      (ptrAt_of_readsCells (hm (fsE, cellsList S) (.tail _ (.head _)))).capAt, ?_⟩
    rw [hsim]
    exact ⟨_, stateAt_of_readsCells (hm (_, _) (.head _)), rfl⟩

end
end LeanVM.Guest.Functions
