/-
  LeanVM.Protocol.Compile.Rom.History

  The interactive history of a compiled verifier's run under recorded random-oracle answers:
  the run with every commitment replaced by the word extracted from the answers, the seeded
  verifier, and the facts relating the history to the run.
-/

module

public import LeanVM.Protocol.Compile.Rom.Extract
public import LeanVM.Protocol.OpenWithHashC

/-!
# The extracted history of a run

The random-oracle theorem bounds the probability that the compiled verifier accepts a proof
whose *extracted history* passes through a doomed boundary. The extracted history is the
interactive history (`List Ev`, `LeanVM.Protocol.Compile.VerifierProgram`) of the compiled run, with
every
commitment's word read off the oracles' answers (`extract`): `xrun` is `run` with the hash and
the permutation answered by partial functions `H : Bytes → Option Digest256` and
`F : KState → Option KState` (the oracles' answers, a missing answer stopping the run), recording the scalars read, the challenges squeezed, the proofs of
work, the commitments with their extracted words, and the rows the openings return.

* `xrun_of_run`: an accepting run in `Option` has an extracted history.
* `xrun_prefix`: the history extends the history the run starts from.
* `xrunC`: the run at a hash kit, on the bare state of a run (`RunState`), with a completion of
  the opened leaves (`Completion`), which the final inequality follows; at leanVM's kit, the stock
  completion gives `xrun` (`xrun_eq_xrunC`).
* `answer_of_openWithHashC`: when the answers are injective off the programmed inputs (no
  collision), the leaves an accepted opening rebuilds, completed to the commitment's width
  (`Completion.Fits`), are the rows the extracted word holds (`answer`), so the extracted history
  of an accepted run is an interactive run of the program
  (`LeanVM.Protocol.Compile.Rom.Final`).

The verifier of the random-oracle theorem seeds its sponge by the seeding `σ` and runs `P`
(`verify`); `extractedFrom` is the extracted history of that run from a given history,
`[]` if it does not run to a verdict.
-/

namespace LeanVM.Protocol.Compile.Rom

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom

@[expose] public section

variable {dw : ℕ} {kit : HashKit dw}

/-! ## The seeded verifier -/

/-- The verifier of the random-oracle theorem: seed the sponge by `σ`, then run `P` on the
proof. -/
def verify {m : Type → Type} [Monad m] (H : Bytes → m Digest256) (F : KeccakState → m KeccakState) (σ : Seed 4)
    (P : VerifierProgram Bool) (π : Proof) : m Bool := do
  let seed ← σ.run H F
  runProofWithHash H F P seed π

/-! ## The run with its history -/

section XRun

variable (H : Bytes → Option Digest256) (F : KeccakState → Option KeccakState)

/-- The compiled run under the answers `H` and `F`, with its extracted history: every commitment
holds the word extracted for its root, every opening the rows it returned. `none` on rejection or on a missing answer. -/
noncomputable def xrun {α : Type} : VerifierProgram α → VerifierProgramState → List Ev → Option (α ×
    VerifierProgramState × List Ev)
  | .ret a, s, h => some (a, s, h)
  | .fail, _, _ => none
  | .read k, s, h => match takeScalar s.proof, s.sponge.ground with
    | some (x, rest), none => (absorb (m := Option) F s.sponge x dsObserve).bind fun sp ↦
      xrun (k x) { s with sponge := sp, proof := rest,
                          read := { s.read with scalars := s.read.scalars ++ [x] } }
        (h ++ [Ev.read x])
    | _, _ => none
  | .sample k, s, h => (squeeze (m := Option) F s.sponge).bind fun r ↦
      xrun (k r.1) { s with sponge := r.2 } (h ++ [Ev.sample r.1])
  | .grind bits k, s, h => match takeScalar s.proof, s.sponge.ground with
    | some (n, rest), none => (absorbNonce (m := Option) F s.sponge n).bind fun r ↦
      if powOk bits r.1 then
        xrun k { s with sponge := r.2, proof := rest,
                        read := { s.read with scalars := s.read.scalars ++ [n] } }
          (h ++ [Ev.grind bits])
      else none
    | _, _ => none
  | .commit height width row k, s, h => match takeDigest s.proof, s.sponge.ground with
    | some (root, rest), none =>
      (absorb (m := Option) F s.sponge (digestHalves root).1 dsObserve).bind fun sp0 ↦
        (absorb (m := Option) F sp0 (digestHalves root).2 dsObserve).bind fun sp1 ↦
        xrun k { s with sponge := sp1, proof := rest,
                        roots := s.roots ++ [(root, height, width, row)],
                        read := { s.read with scalars := s.read.scalars ++
                          [(digestHalves root).1, (digestHalves root).2] } }
          (h ++ [Ev.commit height width (extract H root height width)])
    | _, _ => none
  | .query i ps k, s, h => match s.roots[i]? with
    | some (root, height, width, row) =>
      match openWithHash (m := Option) H root height width row ps s.proof with
      | some (some (openings, rest)) =>
        xrun (k (openings.map (·.leaf)))
          { s with proof := rest,
                   read := { s.read with openings := s.read.openings ++ [openings] } }
          (h ++ [Ev.query (openings.map (·.leaf))])
      | _ => none
    | none => none

/-- An accepting run in `Option` has an extracted history, ending at the same state. -/
theorem xrun_of_run {α : Type} :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState) (h : List Ev) {a : α} {s' :
        VerifierProgramState},
      runWithHash (m := Option) H F p s = some (some (a, s')) → ∃ hist, xrun H F p s h = some (a, s', hist)
  | .ret a, s, h, _, _, hr => by
    simp only [runWithHash, pure, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨h, rfl⟩
  | .fail, s, h, _, _, hr => by simp [runWithHash, pure] at hr
  | .read k, s, h, _, _, hr => by
    simp only [runWithHash] at hr
    split at hr
    · rename_i x rest hs hg
      simp only [bind, Option.bind_eq_some_iff] at hr
      obtain ⟨sp, hsp, hr⟩ := hr
      obtain ⟨hist, hh⟩ := xrun_of_run (k x) _ (h ++ [Ev.read x]) hr
      refine ⟨hist, ?_⟩
      simp only [xrun, hs, hg, hsp, Option.bind_some, hh]
    · simp [pure] at hr
  | .sample k, s, h, _, _, hr => by
    simp only [runWithHash, bind, Option.bind_eq_some_iff] at hr
    obtain ⟨r, hr0, hr⟩ := hr
    obtain ⟨hist, hh⟩ := xrun_of_run _ _ (h ++ [Ev.sample r.1]) hr
    exact ⟨hist, by simp only [xrun, hr0, Option.bind_some, hh]⟩
  | .grind bits k, s, h, _, _, hr => by
    simp only [runWithHash] at hr
    split at hr
    · rename_i n rest hs hg
      simp only [bind, Option.bind_eq_some_iff] at hr
      obtain ⟨r, hr0, hr⟩ := hr
      split at hr
      · rename_i hp
        obtain ⟨hist, hh⟩ := xrun_of_run k _ (h ++ [Ev.grind bits]) hr
        exact ⟨hist, by simp only [xrun, hs, hg, hr0, Option.bind_some, hp, ↓reduceIte, hh]⟩
      · simp [pure] at hr
    · simp [pure] at hr
  | .commit height width row k, s, h, _, _, hr => by
    simp only [runWithHash] at hr
    split at hr
    · rename_i root rest hs hg
      simp only [bind, Option.bind_eq_some_iff] at hr
      obtain ⟨sp0, h0, sp1, h1, hr⟩ := hr
      obtain ⟨hist, hh⟩ := xrun_of_run k _
        (h ++ [Ev.commit height width (extract H root height width)]) hr
      exact ⟨hist, by simp only [xrun, hs, hg, h0, h1, Option.bind_some, hh]⟩
    · simp [pure] at hr
  | .query i ps k, s, h, _, _, hr => by
    simp only [runWithHash] at hr
    split at hr
    · next root height width row hroot =>
      simp only [bind, Option.bind_eq_some_iff] at hr
      obtain ⟨o, ho, hr⟩ := hr
      rcases o with _ | ⟨openings, rest⟩
      · simp [pure] at hr
      · obtain ⟨hist, hh⟩ := xrun_of_run (k (openings.map (·.leaf))) _
          (h ++ [Ev.query (openings.map (·.leaf))]) hr
        exact ⟨hist, by simp only [xrun, hroot, ho, hh]⟩
    · simp [pure] at hr

/-- The extracted history extends the history the run starts from. -/
theorem xrun_prefix {α : Type} :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState) (h : List Ev) {a : α} {s' :
        VerifierProgramState} {hist : List Ev},
      xrun H F p s h = some (a, s', hist) → h <+: hist
  | .ret a, s, h, _, _, _, hr => by
    simp only [xrun, Option.some.injEq, Prod.mk.injEq] at hr
    rw [← hr.2.2]
  | .fail, s, h, _, _, _, hr => by simp [xrun] at hr
  | .read k, s, h, _, _, _, hr => by
    simp only [xrun] at hr
    split at hr
    · simp only [Option.bind_eq_some_iff] at hr
      obtain ⟨_, _, hr⟩ := hr
      exact (List.prefix_append _ _).trans (xrun_prefix _ _ _ hr)
    · simp at hr
  | .sample k, s, h, _, _, _, hr => by
    simp only [xrun, Option.bind_eq_some_iff] at hr
    obtain ⟨_, _, hr⟩ := hr
    exact (List.prefix_append _ _).trans (xrun_prefix _ _ _ hr)
  | .grind bits k, s, h, _, _, _, hr => by
    simp only [xrun] at hr
    split at hr
    · simp only [Option.bind_eq_some_iff] at hr
      obtain ⟨_, _, hr⟩ := hr
      split at hr
      · exact (List.prefix_append _ _).trans (xrun_prefix _ _ _ hr)
      · simp at hr
    · simp at hr
  | .commit height width row k, s, h, _, _, _, hr => by
    simp only [xrun] at hr
    split at hr
    · simp only [Option.bind_eq_some_iff] at hr
      obtain ⟨_, _, _, _, hr⟩ := hr
      exact (List.prefix_append _ _).trans (xrun_prefix _ _ _ hr)
    · simp at hr
  | .query i ps k, s, h, _, _, _, hr => by
    simp only [xrun] at hr
    split at hr
    · split at hr
      · exact (List.prefix_append _ _).trans (xrun_prefix _ _ _ hr)
      · simp at hr
    · simp at hr

end XRun

/-! ## The run with completed leaves -/

/-- **A completion of opened leaves**: at a history and a position, the leaf the compiled verifier
hashes, from the leaf it rebuilds off the proof's bytes (the zeros, then the row). The compiled
reading with a completion (`xrunC`) opens a commitment whose leaves hold words the proof does not
carry, computed by the verifier from what it has read. -/
abbrev Completion : Type := List Ev → ℕ → List K → List K

/-- The stock completion: the leaf as rebuilt. -/
def Completion.stock : Completion := fun _ _ leaf ↦ leaf

/-- **A completion fits a program**: at every opening of a run, it gives a leaf of the opened
commitment's width from a leaf of that width. -/
def Completion.Fits {α : Type} (cmp : Completion) (P : VerifierProgram α) : Prop :=
  ∀ h i ps k, P.Reachable h → P.after h = some (.query i ps k) → ∀ c, (commits h)[i]? = some c →
    ∀ q ∈ ps, ∀ leaf : List K, leaf.length = c.2.1 → (cmp h q leaf).length = c.2.1

/-- The stock completion fits every program. -/
theorem Completion.fits_stock {α : Type} (P : VerifierProgram α) : Completion.stock.Fits P :=
  fun _ _ _ _ _ _ _ _ _ _ _ hl ↦ hl

section XRunC

variable (kit : HashKit dw) (cmp : Completion) (H : Bytes → Option (Digest dw))
  (F : KeccakState → Option KeccakState)

/-- **The compiled run with completed leaves** at a hash kit, under the answers `H` and `F`, with
its extracted history: every commitment holds the word extracted for its root, read from the proof
and absorbed as the kit says, every opening the rows it returned, its leaves completed by `cmp` at
the history of the opening (`openWithHashC`). `none` on rejection or on a missing answer. At
leanVM's kit the stock completion gives `xrun` (`xrun_eq_xrunC`). -/
noncomputable def xrunC {α : Type} : VerifierProgram α → RunState dw → List Ev →
    Option (α × RunState dw × List Ev)
  | .ret a, s, h => some (a, s, h)
  | .fail, _, _ => none
  | .read k, s, h => match takeScalar s.proof, s.sponge.ground with
    | some (x, rest), none => (absorb (m := Option) F s.sponge x dsObserve).bind fun sp ↦
      xrunC (k x) { s with sponge := sp, proof := rest } (h ++ [Ev.read x])
    | _, _ => none
  | .sample k, s, h => (squeeze (m := Option) F s.sponge).bind fun r ↦
      xrunC (k r.1) { s with sponge := r.2 } (h ++ [Ev.sample r.1])
  | .grind bits k, s, h => match takeScalar s.proof, s.sponge.ground with
    | some (n, rest), none => (absorbNonce (m := Option) F s.sponge n).bind fun r ↦
      if powOk bits r.1 then
        xrunC k { s with sponge := r.2, proof := rest } (h ++ [Ev.grind bits])
      else none
    | _, _ => none
  | .commit height width row k, s, h => match kit.takeRoot s.proof, s.sponge.ground with
    | some (root, rest), none =>
      (absorb (m := Option) F s.sponge (kit.scalars root).1 dsObserve).bind fun sp0 ↦
        (absorb (m := Option) F sp0 (kit.scalars root).2 dsObserve).bind fun sp1 ↦
        xrunC k { s with sponge := sp1, proof := rest,
                         roots := s.roots ++ [(root, height, width, row)] }
          (h ++ [Ev.commit height width (extract H root height width)])
    | _, _ => none
  | .query i ps k, s, h => match s.roots[i]? with
    | some (root, height, width, row) =>
      match openWithHashC (m := Option) H root height width row (cmp h) ps s.proof with
      | some (some (openings, rest)) =>
        xrunC (k (openings.map (·.leaf))) { s with proof := rest }
          (h ++ [Ev.query (openings.map (·.leaf))])
      | _ => none
    | none => none

/-- The extracted history of a run with completed leaves extends the history it starts from. -/
theorem xrunC_prefix {α : Type} :
    ∀ (p : VerifierProgram α) (s : RunState dw) (h : List Ev) {a : α} {s' :
        RunState dw} {hist : List Ev},
      xrunC kit cmp H F p s h = some (a, s', hist) → h <+: hist
  | .ret a, s, h, _, _, _, hr => by
    simp only [xrunC, Option.some.injEq, Prod.mk.injEq] at hr
    rw [← hr.2.2]
  | .fail, s, h, _, _, _, hr => by simp [xrunC] at hr
  | .read k, s, h, _, _, _, hr => by
    simp only [xrunC] at hr
    split at hr
    · simp only [Option.bind_eq_some_iff] at hr
      obtain ⟨_, _, hr⟩ := hr
      exact (List.prefix_append _ _).trans (xrunC_prefix _ _ _ hr)
    · simp at hr
  | .sample k, s, h, _, _, _, hr => by
    simp only [xrunC, Option.bind_eq_some_iff] at hr
    obtain ⟨_, _, hr⟩ := hr
    exact (List.prefix_append _ _).trans (xrunC_prefix _ _ _ hr)
  | .grind bits k, s, h, _, _, _, hr => by
    simp only [xrunC] at hr
    split at hr
    · simp only [Option.bind_eq_some_iff] at hr
      obtain ⟨_, _, hr⟩ := hr
      split at hr
      · exact (List.prefix_append _ _).trans (xrunC_prefix _ _ _ hr)
      · simp at hr
    · simp at hr
  | .commit height width row k, s, h, _, _, _, hr => by
    simp only [xrunC] at hr
    split at hr
    · simp only [Option.bind_eq_some_iff] at hr
      obtain ⟨_, _, _, _, hr⟩ := hr
      exact (List.prefix_append _ _).trans (xrunC_prefix _ _ _ hr)
    · simp at hr
  | .query i ps k, s, h, _, _, _, hr => by
    simp only [xrunC] at hr
    split at hr
    · split at hr
      · exact (List.prefix_append _ _).trans (xrunC_prefix _ _ _ hr)
      · simp at hr
    · simp at hr

end XRunC

/-- **The stock run is the run at leanVM's kit with the stock completion**, what it recorded
forgotten. -/
theorem xrun_eq_xrunC (H : Bytes → Option Digest256) (F : KeccakState → Option KeccakState)
    {α : Type} (p : VerifierProgram α) :
    ∀ (s : VerifierProgramState) (h : List Ev),
      (xrun H F p s h).map (fun r ↦ (r.1, r.2.1.core, r.2.2)) =
        xrunC HashKit.keccak Completion.stock H F p s.core h := by
  induction p with
  | ret a => intro s h; rfl
  | fail => intro s h; rfl
  | read k ih =>
    intro s h
    simp only [xrun, xrunC, VerifierProgramState.core]
    split
    · simp only [Option.map_bind]
      exact Option.bind_congr fun sp _ ↦ ih _ _ _
    · rfl
  | sample k ih =>
    intro s h
    simp only [xrun, xrunC, VerifierProgramState.core, Option.map_bind]
    exact Option.bind_congr fun r _ ↦ ih _ _ _
  | grind bits k ih =>
    intro s h
    simp only [xrun, xrunC, VerifierProgramState.core]
    split
    · simp only [Option.map_bind]
      refine Option.bind_congr fun r _ ↦ ?_
      simp only [Function.comp_apply]
      split
      · exact ih _ _
      · rfl
    · rfl
  | commit height width row k ih =>
    intro s h
    simp only [xrun, xrunC, VerifierProgramState.core, HashKit.keccak_takeRoot,
      HashKit.keccak_scalars]
    rcases takeDigest s.proof with _ | ⟨root, rest⟩ <;> rcases s.sponge.ground with _ | g <;>
      try rfl
    simp only [Option.map_bind, Function.comp_def]
    exact Option.bind_congr fun sp0 _ ↦ Option.bind_congr fun sp1 _ ↦ ih _ _
  | query i ps k ih =>
    intro s h
    simp only [xrun, xrunC, VerifierProgramState.core]
    rcases s.roots[i]? with _ | ⟨root, height, width, row⟩
    · rfl
    · simp only [openWithHash_eq_openWithHashC, Option.map_eq_map,
        show Completion.stock h = (fun _ leaf ↦ leaf) from rfl]
      rcases openWithHashC (m := Option) H root height width row (fun _ leaf ↦ leaf) ps s.proof
        with _ | _ | ⟨openings, rest⟩
      · rfl
      · rfl
      · simpa [Merkle.Opening.stock, Function.comp_def, VerifierProgramState.core] using ih _ _ _

/-- An accepting stock run is an accepting run at leanVM's kit with the stock completion, and
conversely, with one history. -/
theorem xrun_iff_xrunC (H : Bytes → Option Digest256) (F : KeccakState → Option KeccakState)
    {α : Type} (p : VerifierProgram α) (s : VerifierProgramState) (h : List Ev) (a : α)
    (hist : List Ev) :
    (∃ s', xrun H F p s h = some (a, s', hist)) ↔
      ∃ c, xrunC HashKit.keccak Completion.stock H F p s.core h = some (a, c, hist) := by
  rw [← xrun_eq_xrunC]
  constructor
  · rintro ⟨s', hs⟩
    exact ⟨s'.core, by rw [hs]; rfl⟩
  · rintro ⟨c, hc⟩
    obtain ⟨⟨a', s', hist'⟩, hs, he⟩ := Option.map_eq_some_iff.mp hc
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -, rfl⟩ := he
    exact ⟨s', hs⟩

/-! ## Openings read the extracted rows -/

/-- An accepted opening leaves no more bytes than it was given. -/
theorem length_le_of_openWithHash {H : Bytes → Option Digest256} {root : Digest256}
    {ht w row : ℕ} {ps : List ℕ} {bytes : Bytes} {openings : List Opening} {rest : Bytes}
    (h : openWithHash (m := Option) H root ht w row ps bytes = some (some (openings, rest))) :
    rest.length ≤ bytes.length := by
  obtain ⟨-, ⟨post, rfl⟩, -⟩ := openWithHash_some H h
  simp

/-- A scalar read leaves fewer bytes. -/
theorem length_lt_of_takeScalar {bytes rest : Bytes} {x : E}
    (h : takeScalar bytes = some (x, rest)) : rest.length < bytes.length := by
  obtain ⟨pre, hpre, rfl⟩ := takeScalar_eq_some h
  simp [hpre]

/-- A root read leaves fewer bytes. -/
theorem length_lt_of_takeRoot {bytes rest : Bytes} {d : Digest dw}
    (h : kit.takeRoot bytes = some (d, rest)) : rest.length < bytes.length := by
  obtain ⟨pre, hpre, rfl⟩ := kit.takeRoot_eq_some h
  have := kit.rootLength_pos
  simp only [List.length_append, hpre]
  omega

/-- The roots a run holds, each with its height, leaf width and row width, as the commitments of
its extracted history, each one's rows fitting its leaves. -/
structure RootsInv (H : Bytes → Option (Digest dw)) (roots : List (Digest dw × ℕ × ℕ × ℕ))
    (h : List Ev) : Prop where
  /-- The history's commitments are the roots' extracted words. -/
  commits_eq : commits h = roots.map fun r ↦ (r.2.1, r.2.2.1, extract H r.1 r.2.1 r.2.2.1)
  /-- Every root's rows fit its leaves. -/
  fit : ∀ r ∈ roots, r.2.2.2 ≤ r.2.2.1

/-- With answers injective off the programmed inputs, the completed leaves an accepted opening
rebuilds, each of the commitment's width, are the rows the extracted word holds at the
positions. -/
theorem rows_of_openWithHashC {R : HashRefs kit} {H : Bytes → Option (Digest dw)}
    (hH : AnswersInjOff R.progM H) {root : Digest dw} {ht w row : ℕ} {complete : ℕ → List K → List K} {ps : List ℕ}
    (hfit : ∀ q ∈ ps, ∀ words : List K, words.length = row →
      (complete q (List.replicate (w - row) 0 ++ words)).length = w)
    {bytes : Bytes} {openings : List (Merkle.Opening dw)} {rest : Bytes}
    (h : openWithHashC (m := Option) H root ht w row complete ps bytes =
      some (some (openings, rest))) :
    openings.map (·.leaf) = ps.map fun q ↦ extract H root ht w (q % 2 ^ ht) := by
  obtain ⟨⟨leafAt, pathAt, rfl⟩, -, hopen⟩ := openWithHashC_some H h
  rw [List.map_map]
  refine List.map_congr_left fun q hq ↦ ?_
  obtain ⟨-, ⟨words, hwords, hleaf⟩, ho⟩ :=
    hopen ⟨q, leafAt q, pathAt q⟩ (List.mem_map_of_mem hq)
  have hlen : (leafAt q).length = w := by
    have := hfit q hq words hwords
    rwa [← hleaf] at this
  rw [show (Merkle.Opening.leaf ⟨q, leafAt q, pathAt q⟩).length = w from hlen] at ho
  exact (extract_eq_of_openOne hH ho).symm

/-- An accepted opening with completed leaves leaves no more bytes than it was given. -/
theorem length_le_of_openWithHashC {H : Bytes → Option (Digest dw)} {root : Digest dw}
    {ht w row : ℕ} {complete : ℕ → List K → List K} {ps : List ℕ} {bytes : Bytes}
    {openings : List (Merkle.Opening dw)} {rest : Bytes}
    (h : openWithHashC (m := Option) H root ht w row complete ps bytes =
      some (some (openings, rest))) :
    rest.length ≤ bytes.length := by
  obtain ⟨-, ⟨post, rfl⟩, -⟩ := openWithHashC_some H h
  simp

/-- **Openings with completed leaves answer from the extracted words.** With answers injective
off the programmed inputs, an accepted opening of the `i`-th root whose completed leaves have the
commitment's width returns the rows the `i`-th commitment of the extracted history holds. -/
theorem answer_of_openWithHashC {R : HashRefs kit} {H : Bytes → Option (Digest dw)}
    (hH : AnswersInjOff R.progM H)
    {roots : List (Digest dw × ℕ × ℕ × ℕ)} {h : List Ev} (hR : RootsInv H roots h) {i : ℕ}
    {root : Digest dw} {ht w row : ℕ} (hi : roots[i]? = some (root, ht, w, row))
    {complete : ℕ → List K → List K} {ps : List ℕ}
    (hfit : ∀ q ∈ ps, ∀ words : List K, words.length = row →
      (complete q (List.replicate (w - row) 0 ++ words)).length = w)
    {bytes : Bytes} {openings : List (Merkle.Opening dw)} {rest : Bytes}
    (ho : openWithHashC (m := Option) H root ht w row complete ps bytes =
      some (some (openings, rest))) :
    answer h i ps = some (openings.map (·.leaf)) := by
  rw [answer, hR.commits_eq, List.getElem?_map, hi, rows_of_openWithHashC hH hfit ho]
  rfl

/-- **A fitting completion at an opening of a run**: the completed leaf of each position has the
opened commitment's width. -/
theorem Completion.Fits.at {α : Type} {cmp : Completion} {P : VerifierProgram α}
    (hcmp : cmp.Fits P) {H : Bytes → Option (Digest dw)} {roots : List (Digest dw × ℕ × ℕ × ℕ)}
    {h : List Ev} (hR : RootsInv H roots h) (hr : P.Reachable h) {i : ℕ} {ps : List ℕ}
    {k : List (List K) → VerifierProgram α} (ha : P.after h = some (.query i ps k))
    {root : Digest dw} {ht w row : ℕ} (hi : roots[i]? = some (root, ht, w, row)) :
    ∀ q ∈ ps, ∀ words : List K, words.length = row →
      (cmp h q (List.replicate (w - row) 0 ++ words)).length = w := by
  intro q hq words hwords
  have hc : (commits h)[i]? = some (ht, w, extract H root ht w) := by
    rw [hR.commits_eq, List.getElem?_map, hi]
    rfl
  have hrow : row ≤ w := hR.fit _ (List.mem_of_getElem? hi)
  exact hcmp h i ps k hr ha _ hc q hq _ (by simp [hwords]; omega)

section RootsInv

variable {H : Bytes → Option (Digest dw)} {roots : List (Digest dw × ℕ × ℕ × ℕ)} {h : List Ev}

/-- An event that commits nothing keeps the roots' reading. -/
private theorem rootsInv_append (hR : RootsInv H roots h) {e : Ev} (he : commits [e] = []) :
    RootsInv H roots (h ++ [e]) :=
  ⟨by rw [commits_append, he, List.append_nil]; exact hR.commits_eq, hR.fit⟩

theorem rootsInv_append_read (hR : RootsInv H roots h) (x : E) :
    RootsInv H roots (h ++ [Ev.read x]) := rootsInv_append hR rfl

theorem rootsInv_append_sample (hR : RootsInv H roots h) (c : E) :
    RootsInv H roots (h ++ [Ev.sample c]) := rootsInv_append hR rfl

theorem rootsInv_append_grind (hR : RootsInv H roots h) (bits : ℕ) :
    RootsInv H roots (h ++ [Ev.grind bits]) := rootsInv_append hR rfl

theorem rootsInv_append_query (hR : RootsInv H roots h) (rows : List (List K)) :
    RootsInv H roots (h ++ [Ev.query rows]) := rootsInv_append hR rfl

/-- A commitment whose rows fit its leaves keeps the roots' reading, its word the one extracted
for its root. -/
theorem rootsInv_append_commit (hR : RootsInv H roots h) (root : Digest dw) (ht : ℕ) {w row : ℕ}
    (hrow : row ≤ w) :
    RootsInv H (roots ++ [(root, ht, w, row)]) (h ++ [Ev.commit ht w (extract H root ht w)]) := by
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [commits_append, List.map_append, hR.commits_eq]
    rfl
  · rw [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact hR.fit r hr
    · exact hrow

end RootsInv

/-- A program reached along a program whose rows fit: its rows fit. -/
theorem RowsFit.of_after {α : Type} {P p : VerifierProgram α} (hP : RowsFit P) {h : List Ev}
    (ha : P.after h = some p) : RowsFit p := fun h' ht w r k ha' ↦
  hP (h ++ h') ht w r k (by rw [VerifierProgram.after_append, ha, Option.bind_some, ha'])

/-! ## The extracted history of the seeded verifier -/

/-- The extracted history of the seeded verifier's run of the node `p` on `π` from the history
`h₀`, under the answers `H` and `F`; `[]` if the run stops before a verdict. -/
noncomputable def extractedFrom (H : Bytes → Option Digest256) (F : KeccakState → Option KeccakState)
    (σ : Seed 4) (p : VerifierProgram Bool) (h₀ : List Ev) (π : Proof) : List Ev :=
  match σ.run H F with
  | some seed => match xrun H F p ⟨⟨seed, [], none⟩, π, [], {}⟩ h₀ with
    | some (_, _, hist) => hist
    | none => []
  | none => []

/-- The extracted history of the seeded verifier's run from the empty history. -/
noncomputable def extractedHistory (H : Bytes → Option Digest256) (F : KeccakState → Option KeccakState)
    (σ : Seed 4) (P : VerifierProgram Bool) (π : Proof) : List Ev :=
  extractedFrom H F σ P [] π

/-- An accepting seeded run has an extracted history from any history, at the seed. -/
theorem xrun_of_verify_from {H : Bytes → Option Digest256} {F : KeccakState → Option KeccakState} {σ : Seed 4}
    {p : VerifierProgram Bool} {π : Proof} (h₀ : List Ev) (hv : verify H F σ p π = some true) :
    ∃ seed s, σ.run H F = some seed ∧
      xrun H F p ⟨⟨seed, [], none⟩, π, [], {}⟩ h₀ =
        some (true, s, extractedFrom H F σ p h₀ π) := by
  simp only [verify, bind, Option.bind_eq_some_iff] at hv
  obtain ⟨seed, hseed, hv⟩ := hv
  simp only [runProofWithHash, bind, Option.bind_eq_some_iff] at hv
  obtain ⟨r, hr, hv⟩ := hv
  rcases r with _ | ⟨_ | _, s⟩
  · simp [pure] at hv
  · simp [pure] at hv
  · obtain ⟨hist, hh⟩ := xrun_of_run H F p _ h₀ hr
    refine ⟨seed, s, hseed, ?_⟩
    simp only [extractedFrom, hseed, hh]

/-- An accepting seeded run has an extracted history from the empty history, at the seed. -/
theorem xrun_of_verify {H : Bytes → Option Digest256} {F : KeccakState → Option KeccakState} {σ : Seed 4}
    {P : VerifierProgram Bool} {π : Proof} (hv : verify H F σ P π = some true) :
    ∃ seed s, σ.run H F = some seed ∧
      xrun H F P ⟨⟨seed, [], none⟩, π, [], {}⟩ [] =
        some (true, s, extractedHistory H F σ P π) :=
  xrun_of_verify_from [] hv

end
end LeanVM.Protocol.Compile.Rom
