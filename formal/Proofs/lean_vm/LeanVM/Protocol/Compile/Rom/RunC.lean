/-
  LeanVM.Protocol.Compile.Rom.RunC

  The compiled reading with completed leaves in any monad, and its bridge to the run with its
  extracted history.
-/

module

public import LeanVM.Protocol.Compile.Rom.Bridge

/-!
# The compiled reading with completed leaves, in any monad

`runWithHashC kit cmp H F` is the compiled reading of a program at a hash kit, on the bare state
of a run (`RunState`), with each opening's leaves completed by `cmp : Completion`
(`openWithHashC`). A completion reads the history of the run, so the run
carries it: the scalars read, the challenges, the proofs of work, the commitments' shapes and the
rows opened. It cannot carry the committed words, which are read off the oracle's answers only
once the run is over, so it records each commitment with the empty word: its history is the
*skeleton* (`skel`) of the extracted history.

* `runWithHashC_stock`: at leanVM's kit the stock completion gives `runWithHash`, what it recorded
  forgotten.
* `xrunC_of_runWithHashC`: for a completion that reads the skeleton only (`Completion.Skeletal`),
  an accepting run in `Option` has an extracted history: `xrunC` returns the same value and
  state.
* `simulateQ_runWithHashC`: interpreting the queries of the run by an implementation is the run
  with that implementation as the hash and the permutation.
* `after_skel`: a program follows a history as it follows its skeleton, so a completion defined
  from the node of a program at the history is skeletal.
-/

namespace LeanVM.Protocol.Compile.Rom

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open OracleComp OracleSpec

@[expose] public section

variable {dw : ℕ} {kit : HashKit dw}

/-! ## Skeletons -/

/-- An event with its committed word forgotten. -/
def skelEv : Ev → Ev
  | .commit height width _ => .commit height width fun _ ↦ []
  | e => e

/-- **The skeleton of a history**: every committed word forgotten. It is what a compiled run has
seen of its history before the oracle's answers are read back. -/
def skel (h : List Ev) : List Ev := h.map skelEv

@[simp] theorem skel_nil : skel [] = [] := rfl

@[simp] theorem skel_append (h h' : List Ev) : skel (h ++ h') = skel h ++ skel h' :=
  List.map_append

@[simp] theorem skel_read (x : E) : skel [Ev.read x] = [Ev.read x] := rfl

@[simp] theorem skel_sample (c : E) : skel [Ev.sample c] = [Ev.sample c] := rfl

@[simp] theorem skel_grind (bits : ℕ) : skel [Ev.grind bits] = [Ev.grind bits] := rfl

@[simp] theorem skel_commit (height width : ℕ) (word : Word) :
    skel [Ev.commit height width word] = [Ev.commit height width fun _ ↦ []] := rfl

@[simp] theorem skel_query (rows : List (List K)) : skel [Ev.query rows] = [Ev.query rows] := rfl

/-- A program follows a history as it follows its skeleton: it reads no committed word. -/
theorem after_skel {α : Type} : ∀ (P : VerifierProgram α) (h : List Ev),
    P.after (skel h) = P.after h
  | _, [] => rfl
  | P, e :: es => by
    cases P <;> cases e <;>
      simp only [skel, List.map_cons, skelEv, VerifierProgram.after] <;>
      first
      | exact after_skel _ es
      | (split <;> first | exact after_skel _ es | rfl)

/-- A completion that reads the skeleton of the history only. -/
def Completion.Skeletal (cmp : Completion) : Prop :=
  ∀ h q leaf, cmp (skel h) q leaf = cmp h q leaf

/-- The stock completion reads no history. -/
theorem Completion.skeletal_stock : Completion.stock.Skeletal := fun _ _ _ ↦ rfl

/-! ## The run -/

section Run

variable {m : Type → Type} [Monad m] (kit : HashKit dw) (cmp : Completion)
  (H : Bytes → m (Digest dw)) (F : KeccakState → m KeccakState)

/-- **The compiled reading of a program with completed leaves**, at a hash kit: the statement's
`run`, a commitment's root read from the proof and absorbed as the kit says, each opening made in
the tree of the kit's digests and its leaves completed by `cmp` at the skeleton of the run's
history, which the run carries from the history `h` it starts at. -/
def runWithHashC {α : Type} : VerifierProgram α → RunState dw → List Ev →
    m (Option (α × RunState dw))
  | .ret a, s, _ => pure (some (a, s))
  | .fail, _, _ => pure none
  | .read k, s, h => match takeScalar s.proof, s.sponge.ground with
    | some (x, rest), none => do
      let sponge ← absorb F s.sponge x dsObserve
      runWithHashC (k x) { s with sponge := sponge, proof := rest } (h ++ [Ev.read x])
    | _, _ => pure none
  | .sample k, s, h => do
    let (c, sponge) ← squeeze F s.sponge
    runWithHashC (k c) { s with sponge := sponge } (h ++ [Ev.sample c])
  | .grind bits k, s, h => match takeScalar s.proof, s.sponge.ground with
    | some (n, rest), none => do
      let (pow, sponge) ← absorbNonce F s.sponge n
      if powOk bits pow then
        runWithHashC k { s with sponge := sponge, proof := rest } (h ++ [Ev.grind bits])
      else pure none
    | _, _ => pure none
  | .commit height width row k, s, h => match kit.takeRoot s.proof, s.sponge.ground with
    | some (root, rest), none => do
      let sponge ← absorb F s.sponge (kit.scalars root).1 dsObserve
      let sponge ← absorb F sponge (kit.scalars root).2 dsObserve
      let roots := s.roots ++ [(root, height, width, row)]
      runWithHashC k { s with sponge := sponge, proof := rest, roots := roots }
        (h ++ [Ev.commit height width fun _ ↦ []])
    | _, _ => pure none
  | .query i ps k, s, h => match s.roots[i]? with
    | some (root, height, width, row) => do
      match ← openWithHashC H root height width row (cmp h) ps s.proof with
      | some (openings, rest) =>
        runWithHashC (k (openings.map (·.leaf))) { s with proof := rest }
          (h ++ [Ev.query (openings.map (·.leaf))])
      | none => pure none
    | none => pure none

end Run

/-- **The run at leanVM's kit with the stock completion is `runWithHash`**, what it recorded
forgotten, whatever history it carries. -/
theorem runWithHashC_stock {m : Type → Type} [Monad m] [LawfulMonad m] (H : Bytes → m Digest256)
    (F : KeccakState → m KeccakState) {α : Type} (p : VerifierProgram α) :
    ∀ (s : VerifierProgramState) (h : List Ev),
      (Option.map fun r ↦ (r.1, r.2.core)) <$> runWithHash H F p s =
        runWithHashC HashKit.keccak Completion.stock H F p s.core h := by
  induction p with
  | ret a => intro s h; simp [runWithHashC, runWithHash]
  | fail => intro s h; simp [runWithHashC, runWithHash]
  | read k ih =>
    intro s h
    simp only [runWithHashC, runWithHash, VerifierProgramState.core]
    rcases takeScalar s.proof with _ | ⟨x, rest⟩ <;> rcases s.sponge.ground with _ | g
    · simp
    · simp
    · simp only [map_bind]
      exact bind_congr fun sp ↦ ih _ _ _
    · simp
  | sample k ih =>
    intro s h
    simp only [runWithHashC, runWithHash, VerifierProgramState.core, map_bind]
    exact bind_congr fun r ↦ ih _ _ _
  | grind bits k ih =>
    intro s h
    simp only [runWithHashC, runWithHash, VerifierProgramState.core]
    rcases takeScalar s.proof with _ | ⟨n, rest⟩ <;> rcases s.sponge.ground with _ | g
    · simp
    · simp
    · simp only [map_bind]
      refine bind_congr fun r ↦ ?_
      split
      · exact ih _ _
      · simp
    · simp
  | commit height width row k ih =>
    intro s h
    simp only [runWithHashC, runWithHash, VerifierProgramState.core, HashKit.keccak_takeRoot,
      HashKit.keccak_scalars]
    rcases takeDigest s.proof with _ | ⟨root, rest⟩ <;> rcases s.sponge.ground with _ | g
    · simp
    · simp
    · simp only [map_bind]
      exact bind_congr fun sp0 ↦ bind_congr fun sp1 ↦ ih _ _
    · simp
  | query i ps k ih =>
    intro s h
    simp only [runWithHashC, runWithHash, VerifierProgramState.core]
    rcases s.roots[i]? with _ | ⟨root, height, width, row⟩
    · simp
    · simp only [openWithHash_eq_openWithHashC, map_bind, bind_map_left,
        show Completion.stock h = (fun _ leaf ↦ leaf) from rfl]
      refine bind_congr fun o ↦ ?_
      rcases o with _ | ⟨openings, rest⟩
      · simp
      · simpa [Merkle.Opening.stock, Function.comp_def, VerifierProgramState.core] using ih _ _ _

/-! ## The extracted history of a run -/

/-- **An accepting run with completed leaves in `Option` has an extracted history**, for a
completion that reads the skeleton only: from the skeleton of a history `h`, the run's value and
state are those of `xrunC` from `h`. -/
theorem xrunC_of_runWithHashC (kit : HashKit dw) {cmp : Completion} (hcmp : cmp.Skeletal)
    (H : Bytes → Option (Digest dw)) (F : KeccakState → Option KeccakState) {α : Type} :
    ∀ (p : VerifierProgram α) (s : RunState dw) (h : List Ev) {a : α}
      {s' : RunState dw},
      runWithHashC (m := Option) kit cmp H F p s (skel h) = some (some (a, s')) →
        ∃ hist, xrunC kit cmp H F p s h = some (a, s', hist)
  | .ret a, s, h, _, _, hr => by
    simp only [runWithHashC, pure, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨h, rfl⟩
  | .fail, s, h, _, _, hr => by simp [runWithHashC, pure] at hr
  | .read k, s, h, _, _, hr => by
    simp only [runWithHashC] at hr
    split at hr
    · rename_i x rest hs hg
      simp only [bind, Option.bind_eq_some_iff] at hr
      obtain ⟨sp, hsp, hr⟩ := hr
      rw [← skel_read, ← skel_append] at hr
      obtain ⟨hist, hh⟩ := xrunC_of_runWithHashC kit hcmp H F (k x) _ (h ++ [Ev.read x]) hr
      refine ⟨hist, ?_⟩
      simp only [xrunC, hs, hg, hsp, Option.bind_some, hh]
    · simp [pure] at hr
  | .sample k, s, h, _, _, hr => by
    simp only [runWithHashC, bind, Option.bind_eq_some_iff] at hr
    obtain ⟨r, hr0, hr⟩ := hr
    rw [← skel_sample, ← skel_append] at hr
    obtain ⟨hist, hh⟩ := xrunC_of_runWithHashC kit hcmp H F _ _ (h ++ [Ev.sample r.1]) hr
    exact ⟨hist, by simp only [xrunC, hr0, Option.bind_some, hh]⟩
  | .grind bits k, s, h, _, _, hr => by
    simp only [runWithHashC] at hr
    split at hr
    · rename_i n rest hs hg
      simp only [bind, Option.bind_eq_some_iff] at hr
      obtain ⟨r, hr0, hr⟩ := hr
      split at hr
      · rename_i hp
        rw [← skel_grind, ← skel_append] at hr
        obtain ⟨hist, hh⟩ := xrunC_of_runWithHashC kit hcmp H F k _ (h ++ [Ev.grind bits]) hr
        exact ⟨hist, by simp only [xrunC, hs, hg, hr0, Option.bind_some, hp, ↓reduceIte, hh]⟩
      · simp [pure] at hr
    · simp [pure] at hr
  | .commit height width row k, s, h, _, _, hr => by
    simp only [runWithHashC] at hr
    split at hr
    · rename_i root rest hs hg
      simp only [bind, Option.bind_eq_some_iff] at hr
      obtain ⟨sp0, h0, sp1, h1, hr⟩ := hr
      rw [← skel_commit height width (extract H root height width), ← skel_append] at hr
      obtain ⟨hist, hh⟩ := xrunC_of_runWithHashC kit hcmp H F k _
        (h ++ [Ev.commit height width (extract H root height width)]) hr
      exact ⟨hist, by simp only [xrunC, hs, hg, h0, h1, Option.bind_some, hh]⟩
    · simp [pure] at hr
  | .query i ps k, s, h, a, s', hr => by
    simp only [runWithHashC] at hr
    split at hr
    · next root height width row hroot =>
      simp only [bind, Option.bind_eq_some_iff] at hr
      obtain ⟨o, ho, hr⟩ := hr
      rcases o with _ | ⟨openings, rest⟩
      · simp [pure] at hr
      · have hr' : runWithHashC (m := Option) kit cmp H F (k (openings.map (·.leaf)))
            { s with proof := rest }
            (skel (h ++ [Ev.query (openings.map (·.leaf))])) = some (some (a, s')) := by
          rw [skel_append, skel_query]
          exact hr
        obtain ⟨hist, hh⟩ := xrunC_of_runWithHashC kit hcmp H F (k (openings.map (·.leaf))) _
          (h ++ [Ev.query (openings.map (·.leaf))]) hr'
        have hc : cmp (skel h) = cmp h := funext fun q ↦ funext fun leaf ↦ hcmp h q leaf
        rw [hc] at ho
        exact ⟨hist, by simp only [xrunC, hroot, ho, hh]⟩
    · simp [pure] at hr

/-! ## Simulation commutes with the run -/

section Commute

variable {r : Type → Type} [Monad r] [LawfulMonad r] (impl : QueryImpl (HashCalls dw) r)

/-- Simulation commutes with an opening with completed leaves. -/
theorem simulateQ_openC (kit : HashKit dw) (root : Digest dw) (ht w row : ℕ)
    (complete : ℕ → List K → List K) (ps : List ℕ) (bytes : Bytes) :
    simulateQ impl (openWithHashC kit.callHash root ht w row complete ps bytes) =
      openWithHashC (kit.implHash impl) root ht w row complete ps bytes := by
  rw [openWithHashC_natural (fun {_} ↦ simulateQ impl) (fun _ ↦ simulateQ_pure _ _)
    (fun _ _ ↦ simulateQ_bind _ _ _)]
  congr 1
  funext x
  exact simulateQ_callHash impl kit x

/-- **The run with completed leaves commutes with simulation**: interpreting the calls of the run
at a kit, the hash's on messages and the permutation's, by an implementation is the run with that
implementation as the hash and the permutation. -/
theorem simulateQ_runWithHashC (kit : HashKit dw) (cmp : Completion) {α : Type} :
    ∀ (p : VerifierProgram α) (s : RunState dw) (h : List Ev),
      simulateQ impl (runWithHashC kit cmp kit.callHash callPermutation p s h) =
        runWithHashC kit cmp (kit.implHash impl) (implF impl) p s h
  | .ret a, s, h => by simp [runWithHashC]
  | .fail, s, h => by simp [runWithHashC]
  | .read k, s, h => by
    simp only [runWithHashC]
    split
    · simp only [simulateQ_bind, Calls.simulateQ_absorb]
      congr 1; funext sp; exact simulateQ_runWithHashC kit cmp _ _ _
    · simp
  | .sample k, s, h => by
    simp only [runWithHashC, simulateQ_bind, Calls.simulateQ_squeeze]
    congr 1; funext r; exact simulateQ_runWithHashC kit cmp _ _ _
  | .grind bits k, s, h => by
    simp only [runWithHashC]
    split
    · simp only [simulateQ_bind, Calls.simulateQ_absorbNonce]
      congr 1; funext r
      split
      · exact simulateQ_runWithHashC kit cmp _ _ _
      · simp
    · simp
  | .commit ht w row k, s, h => by
    simp only [runWithHashC]
    split
    · simp only [simulateQ_bind, Calls.simulateQ_absorb]
      congr 1; funext sp0; congr 1; funext sp1
      exact simulateQ_runWithHashC kit cmp _ _ _
    · simp
  | .query i ps k, s, h => by
    simp only [runWithHashC]
    split
    · simp only [simulateQ_bind, simulateQ_openC]
      congr 1; funext o
      split
      · exact simulateQ_runWithHashC kit cmp _ _ _
      · simp
    · simp

end Commute

end
end LeanVM.Protocol.Compile.Rom
