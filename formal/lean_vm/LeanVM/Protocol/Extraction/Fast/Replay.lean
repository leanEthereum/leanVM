module

public import LeanVM.Protocol.Extraction.Extractor
import LeanVM.Protocol.Rpm.Paths
import Common.Sponge
public import Common.Defs
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad
import Statement.LeanVm
public import LeanVM.Protocol.Extraction.Fast.SortedMap

open EthLib.Cryptography.Hash.Keccak (State keccakF Lanes4)

-- LeanVM/Protocol/Extraction/Fast/Unpad.lean
section

/-!
# Unpadding in one pass

The statement's `keccakUnpadded bs` tries the `136` prefixes of `bs` short of `1` to `136` bytes,
padding each and comparing with `bs`: about `3·136·|bs|` byte operations. `keccakUnpaddedFast`
strips the padding once (`Common.stripPad`: the trailing zeros and the padding's two bytes), pads
the result and compares: about `3·|bs|`.

* **`keccakUnpaddedFast_eq`**: `keccakUnpaddedFast bs = keccakUnpadded bs`, on every input, from
  the statement's decoder (`Rpm.unpad_eq_some_iff`, `Protocol/Rpm/Paths.lean`).
-/

namespace LeanVM.Extraction.Fast

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile Common

public section

/-- **`keccakUnpadded`, in one pass**: strip the padding, pad the result back, compare. -/
@[expose] def keccakUnpaddedFast (bs : Bytes) : Option Bytes :=
  let m := stripPad bs
  if keccakPadded m = bs then some m else none

/-- Stripping the padding of `keccakPadded m` gives `m`. -/
theorem stripPad_keccakPadded (m : Bytes) : stripPad (keccakPadded m) = m := by
  rw [← Rpm.keccakPadBytes_eq_padded, stripPad_keccakPadBytes]

/-- **One pass unpads as the statement does.** -/
theorem keccakUnpaddedFast_eq (bs : Bytes) : keccakUnpaddedFast bs = keccakUnpadded bs := by
  rw [keccakUnpaddedFast]
  split <;> rename_i h
  · exact ((Rpm.unpad_eq_some_iff _ _).mpr h).symm
  · -- no message pads to `bs`: if one did, stripping `bs` would give it.
    refine (Option.eq_none_iff_forall_ne_some.mpr fun m hm ↦ h ?_).symm
    rw [← (Rpm.unpad_eq_some_iff _ _).mp hm, stripPad_keccakPadded]

theorem keccakUnpaddedFast_eq_fun : keccakUnpaddedFast = keccakUnpadded :=
  funext keccakUnpaddedFast_eq

end

end LeanVM.Extraction.Fast

end

-- LeanVM/Protocol/Extraction/Fast/Replay.lean
section

/-!
# The transcript's replay, indexed and bounded

The statement's replay (`TranscriptReplay.step`, `Statement/LeanVm.lean`) looks up each query's
edge in the list of edges and the path to extend in the list of paths, and copies a path's bytes
to extend it: for `N` queries, `N²` state comparisons and up to `N²·136` bytes. `ReplayFast`
keeps the edges' inputs and outputs and the newest path of each capacity in sorted maps
(`SortedMap`: `O(log² N)` comparisons per lookup, worst-case), and stops recording a path's bytes past a bound `B` (`cut`): the extractor reads only byte
strings of length at most `L` (`64` and `8·width`, `Fast/Lookup.lean`), and a path of more than
`L + 136` bytes unpads to more than `L` bytes, as do its extensions.

* `ReplayFast.Sim`: the fast state simulates the statement's (the same edges' inputs and outputs,
  the same paths with their bytes `cut`, the same newest path per capacity), preserved by a step
  (`Sim.step`);
* the paths unpadded in one pass (`keccakUnpaddedFast`, `Fast/Replay.lean`);
* **`keccakEvaluationsFast_eq`**: `keccakEvaluationsFast T L` is the statement's
  `keccakEvaluationsOfTranscript T` without the evaluations of more than `L` bytes.
-/

namespace LeanVM.Extraction.Fast

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile Common

public section

/-- A path's bytes if there are at most `B` of them. -/
@[expose] def cut (B : ℕ) (bs : Bytes) : Option Bytes := if bs.length ≤ B then some bs else none

/-- The block that takes the state `s` to the state `x`: the bytes of their rates' XOR. -/
@[expose] def blockBytes (s x : State) : Bytes :=
  (List.range 17).flatMap fun i ↦ wordBytes (State.getD s i ^^^ State.getD x i)

/-- The replay's state, indexed: the edges' inputs and outputs, the newest path of each
capacity, and the paths, newest first, with their bytes `cut`. -/
structure ReplayFast where
  /-- The inputs of the edges. -/
  fwd : SortedMap (List UInt64) Unit
  /-- The outputs of the edges. -/
  inv : SortedMap (List UInt64) Unit
  /-- The newest path of each capacity (lanes `17 … 24`). -/
  caps : SortedMap (List UInt64) (State × Option Bytes)
  /-- The paths, newest first. -/
  paths : List (State × Option Bytes)

/-- `TranscriptReplay.step`, indexed, the paths' bytes cut at `B`. -/
@[expose] def ReplayFast.step (B : ℕ) (τ : ReplayFast) :
    PermutationQuery State × State → ReplayFast
  | (.forward x, y) =>
    if τ.fwd.contains (List.ofFn x.get) then τ
    else
      match τ.caps.get? ((List.ofFn x.get).drop 17) with
      | some (s, obs) =>
        let p := (y, obs.bind fun bs ↦ cut B (bs ++ blockBytes s x))
        ⟨τ.fwd.insert (List.ofFn x.get) (), τ.inv.insert (List.ofFn y.get) (),
          τ.caps.insert ((List.ofFn y.get).drop 17) p,
          p :: τ.paths⟩
      | none =>
        ⟨τ.fwd.insert (List.ofFn x.get) (), τ.inv.insert (List.ofFn y.get) (), τ.caps, τ.paths⟩
  | (.inverse y, x) =>
    if τ.inv.contains (List.ofFn y.get) then τ
    else ⟨τ.fwd.insert (List.ofFn x.get) (), τ.inv.insert (List.ofFn y.get) (), τ.caps, τ.paths⟩

/-- The replay's start: no edge, the zero state's empty path. -/
@[expose] def ReplayFast.init : ReplayFast :=
  let p : State × Option Bytes := (State.zero, some [])
  ⟨.empty, .empty, SortedMap.empty.insert ((List.ofFn p.1.get).drop 17) p, [p]⟩

/-- **The Keccak-256 evaluations of at most `L` bytes a transcript holds**, indexed. -/
@[expose] def keccakEvaluationsFast (T : List (PermutationQuery State × State))
    (L : ℕ) : List (Bytes × Lanes4) :=
  (T.foldl (ReplayFast.step (L + rate)) ReplayFast.init).paths.filterMap fun p ↦
    p.2.bind fun bs ↦ (keccakUnpaddedFast bs).bind fun m ↦
      if m.length ≤ L then some (m, #v[p.1.get 0, p.1.get 1, p.1.get 2, p.1.get 3]) else none

/-! ## The simulation -/

/-- The fast state `τ` simulates the statement's `σ`, the bytes cut at `B`. -/
structure ReplayFast.Sim (B : ℕ) (σ : TranscriptReplay) (τ : ReplayFast) : Prop where
  fwd : ∀ x : State, τ.fwd.contains (List.ofFn x.get) = (forwardLookup σ.edges x).isSome
  inv : ∀ y : State, τ.inv.contains (List.ofFn y.get) = (inverseLookup σ.edges y).isSome
  paths : τ.paths = σ.spongePaths.map fun p ↦ (p.1, cut B p.2)
  caps : ∀ c, τ.caps.get? c =
    (σ.spongePaths.find? fun p ↦ (List.ofFn p.1.get).drop 17 = c).map fun p ↦ (p.1, cut B p.2)

theorem cut_append_bind (B : ℕ) (bs blk : Bytes) :
    (cut B bs).bind (fun bs ↦ cut B (bs ++ blk)) = cut B (bs ++ blk) := by
  unfold cut
  by_cases h : bs.length ≤ B
  · simp [h]
  · simp only [h, ↓reduceIte, Option.bind_none]
    rw [ite_eq_right_iff.2 fun h' ↦ absurd (by simp at h'; omega) h]

theorem contains_insert_toList (s : SortedMap (List UInt64) Unit) (a b : State) :
    (s.insert (List.ofFn a.get) ()).contains (List.ofFn b.get) =
      (decide (a = b) || s.contains (List.ofFn b.get)) := by
  rw [SortedMap.contains_insert]
  have hinj : List.ofFn a.get = List.ofFn b.get ↔ a = b :=
    ⟨fun h ↦ State.ext_get (congrFun (List.ofFn_inj.mp h)), fun h ↦ h ▸ rfl⟩
  simp only [hinj]

theorem ReplayFast.Sim.step {B : ℕ} {σ : TranscriptReplay} {τ : ReplayFast} (h : Sim B σ τ)
    (q : PermutationQuery State × State) :
    Sim B (σ.step q) (τ.step B q) := by
  obtain ⟨q, z⟩ := q
  cases q with
  | forward x =>
    by_cases hx : τ.fwd.contains (List.ofFn x.get)
    · have hσ : (forwardLookup σ.edges x).isSome := by rw [← h.fwd]; exact hx
      obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 hσ
      simp only [ReplayFast.step, hx, ↓reduceIte, TranscriptReplay.step, hy']
      exact h
    · have hσ : forwardLookup σ.edges x = none := by
        rw [← Option.not_isSome_iff_eq_none, ← h.fwd]; exact hx
      have hfwd : ∀ w : State, (τ.fwd.insert (List.ofFn x.get) ()).contains (List.ofFn w.get) =
          (forwardLookup ((x, z) :: σ.edges) w).isSome := by
        intro w
        rw [contains_insert_toList, h.fwd, forwardLookup]
        by_cases hw : x = w <;> simp [hw]
      have hinv : ∀ w : State, (τ.inv.insert (List.ofFn z.get) ()).contains (List.ofFn w.get) =
          (inverseLookup ((x, z) :: σ.edges) w).isSome := by
        intro w
        rw [contains_insert_toList, h.inv, inverseLookup]
        by_cases hw : z = w <;> simp [hw]
      have hc := h.caps ((List.ofFn x.get).drop 17)
      simp only [ReplayFast.step, hx, ↓reduceIte, TranscriptReplay.step, hσ, Bool.false_eq_true]
      cases hfind : σ.spongePaths.find?
          (fun p ↦ (List.ofFn p.1.get).drop 17 = (List.ofFn x.get).drop 17) with
      | none =>
        rw [hfind, Option.map_none] at hc
        simp only [hc]
        exact ⟨hfwd, hinv, h.paths, h.caps⟩
      | some p =>
        obtain ⟨s, bs⟩ := p
        rw [hfind, Option.map_some] at hc
        simp only [hc, cut_append_bind]
        refine ⟨hfwd, hinv, by simp [h.paths, blockBytes], fun c ↦ ?_⟩
        rw [SortedMap.get?_insert, List.find?_cons]
        generalize (List.ofFn z.get).drop 17 = k
        by_cases hzc : k = c
        · simp only [hzc, ↓reduceIte, decide_true, Option.map_some, blockBytes]
        · simp only [hzc, ↓reduceIte, decide_false, h.caps c]
  | inverse y =>
    by_cases hy : τ.inv.contains (List.ofFn y.get)
    · have hσ : (inverseLookup σ.edges y).isSome := by rw [← h.inv]; exact hy
      obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.1 hσ
      simp only [ReplayFast.step, hy, ↓reduceIte, TranscriptReplay.step, hx']
      exact h
    · have hσ : inverseLookup σ.edges y = none := by
        rw [← Option.not_isSome_iff_eq_none, ← h.inv]; exact hy
      simp only [ReplayFast.step, hy, ↓reduceIte, TranscriptReplay.step, hσ, Bool.false_eq_true]
      refine ⟨fun w ↦ ?_, fun w ↦ ?_, h.paths, h.caps⟩
      · rw [contains_insert_toList, h.fwd, forwardLookup]
        by_cases hw : z = w <;> simp [hw]
      · rw [contains_insert_toList, h.inv, inverseLookup]
        by_cases hw : y = w <;> simp [hw]

theorem ReplayFast.Sim.init (B : ℕ) :
    Sim B ⟨[], [(State.zero, [])]⟩ ReplayFast.init := by
  refine ⟨fun x ↦ by simp [ReplayFast.init, forwardLookup],
    fun y ↦ by simp [ReplayFast.init, inverseLookup], by simp [ReplayFast.init, cut], fun c ↦ ?_⟩
  simp only [ReplayFast.init, SortedMap.get?_insert, SortedMap.get?_empty,
    List.find?_cons, List.find?_nil]
  by_cases hc : ([0, 0, 0, 0, 0, 0, 0, 0] : List UInt64) = c <;> simp [hc, cut]

theorem ReplayFast.Sim.foldl {B : ℕ} (T : List (PermutationQuery State × State))
    {σ : TranscriptReplay} {τ : ReplayFast} (h : Sim B σ τ) :
    Sim B (T.foldl TranscriptReplay.step σ) (T.foldl (ReplayFast.step B) τ) := by
  induction T generalizing σ τ with
  | nil => exact h
  | cons q T ih => exact ih (h.step q)

/-! ## The evaluations -/

/-- An unpadded message is at most `136` bytes shorter than its padding. -/
theorem length_le_of_keccakUnpadded {bs m : Bytes} (h : keccakUnpadded bs = some m) :
    bs.length ≤ m.length + rate := by
  obtain ⟨k, hk, rfl⟩ : ∃ k < rate, bs.take (bs.length - 1 - k) = m := by
    have := List.mem_of_find?_eq_some h
    simpa using this
  simp only [List.length_take]
  omega

/-- **The indexed evaluations are the statement's of at most `L` bytes.** -/
theorem keccakEvaluationsFast_eq (T : List (PermutationQuery State × State))
    (L : ℕ) :
    keccakEvaluationsFast T L =
      (keccakEvaluationsOfTranscript T).filter fun e ↦ decide (e.1.length ≤ L) := by
  have hs := (ReplayFast.Sim.init (L + rate)).foldl T
  rw [keccakEvaluationsFast, keccakUnpaddedFast_eq_fun, hs.paths, keccakEvaluationsOfTranscript, List.filter_filterMap,
    List.filterMap_map]
  refine List.filterMap_congr fun p _ ↦ ?_
  obtain ⟨s, bs⟩ := p
  simp only [Function.comp_apply, cut]
  by_cases hb : bs.length ≤ L + rate
  · simp only [hb, ↓reduceIte, Option.bind_some]
    cases keccakUnpadded bs with
    | none => rfl
    | some m => by_cases hm : m.length ≤ L <;> simp [hm, Option.filter]
  · simp only [hb, ↓reduceIte, Option.bind_none]
    cases hu : keccakUnpadded bs with
    | none => rfl
    | some m =>
      have := length_le_of_keccakUnpadded hu
      have hm : ¬m.length ≤ L := by omega
      simp [hm, Option.filter]

end

end LeanVM.Extraction.Fast

end
