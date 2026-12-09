module

public import LeanVM.Protocol.EndToEnd.Sound.CutXrun
public import LeanVM.Protocol.Compile.Rom.Replay
public import LeanVM.Protocol.Verifier.Deferred
public import LeanVM.Protocol.Verifier.Claims
import LeanVM.Protocol.EndToEnd.Complete.TableMath
import LeanVM.Protocol.Verifier.Phases
public import LeanVM.Protocol.EndToEnd.Sound.Assemble
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar

/-!
# Skeletons and decoders of the verifier

The extractor replays the sponge from the verifier's skeleton, the transcript operations it
performs whatever the values, and reads the opening's trace off the history with a decoder,
never computing the verifier's arithmetic. In order:

* skeletons and their calculus (`Skel`, `SkelAt`, `skelReplay_of_replayU`);
* skeletons with a postcondition, for the leaves whose shape depends on a returned length
  (`SkelP`);
* the bus phase's skeleton (`skel_verifyBusBalance`);
* the front phases' skeletons (`skel_frontProg`);
* the opening's skeleton (`skel_verifyStackedOpeningCut`, `skel_veBodyCut`);
* decoders, and the cut opening's trace read off its history (`DecP`, `dec_whirLevelsGF`).
-/

namespace LeanVM.Protocol.EndToEnd.Sound

@[expose] public section

/-!
## Skeletons

`Skel p sk`: every history along which `p` returns performs the transcript operations `sk`
(`Op`: a read, a sample, a proof of work of given bits, a commitment of given shape, an opening of
a commitment at the positions sampled at a depth and a count), whatever the values. The verifier's
phases have skeletons fixed by the announced sizes, so the extractor replays the sponge from the
skeleton (`skelReplay`), without the phases' arithmetic: where the replay of `p` returns, the
replay of its skeleton returns the same state, along a history on which `p` returns the same value
(`skelReplay_of_replayU`).

An opening's bytes depend on its positions, which the program computes from the challenges before
it. The replay carries those, the context: the challenges sampled since the last proof of work,
commitment or opening, newest first (`ctxStep`, `ctxAfter`), and opens at `positionsOf` of them.
`Fits cs p h sk` says `p` performs `sk` along `h` from the context `cs`, each opening at the
positions its context gives; `SkelAt cs p sk` is the skeleton from one context, `Skel p sk` from
every context.

The calculus: `SkelAt.ret`, `SkelAt.fail`, a step before a continuation (`SkelAt.read`,
`SkelAt.sample`, `SkelAt.grind`, `SkelAt.commit`, `SkelAt.query`), and sequencing (`SkelAt.bind`,
`fits_bind`); the same from every context for a program with no opening, or whose openings
follow a proof of work of their own (`Skel.ret`, …, `Skel.bind`), the continuation's skeleton the
same at every value the first part may return.
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Compile.Rom LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom

/-- A transcript operation: a commitment with its shape, an opening with its commitment's index and
the depth and count its positions are sampled at. -/
inductive Op where
  | read
  | sample
  | grind (bits : ℕ)
  | commit (height width row : ℕ)
  | query (i depth count : ℕ)
  deriving DecidableEq

/-- The context after an event: the challenges sampled since the last proof of work, commitment
or opening, newest first. A read keeps it. -/
def ctxStep (cs : List E) : Ev → List E
  | .sample c => c :: cs
  | .read _ => cs
  | _ => []

/-- The context after a history. -/
def ctxAfter (cs : List E) (h : List Ev) : List E := h.foldl ctxStep cs

@[simp] theorem ctxAfter_nil (cs : List E) : ctxAfter cs [] = cs := rfl

@[simp] theorem ctxAfter_cons (cs : List E) (e : Ev) (h : List Ev) :
    ctxAfter cs (e :: h) = ctxAfter (ctxStep cs e) h := rfl

/-- `op` is the operation `p` performs next, in the context `cs`: an opening's positions are the
ones the context's challenges give (`positionsOf`). -/
def opFits {α : Type} (cs : List E) : VerifierProgram α → Op → Prop
  | .read _, .read => True
  | .sample _, .sample => True
  | .grind b _, .grind b' => b = b'
  | .commit h w r _, .commit h' w' r' => h = h' ∧ w = w' ∧ r = r'
  | .query i ps _, .query i' depth count => i = i' ∧ ps = positionsOf depth count count cs.reverse
  | _, _ => False

/-- **`p` performs the operations `sk` along the history `h`**, from the context `cs`. -/
def Fits {α : Type} : List E → VerifierProgram α → List Ev → List Op → Prop
  | _, _, [], sk => sk = []
  | _, _, _ :: _, [] => False
  | cs, p, e :: h, op :: sk =>
    opFits cs p op ∧ ∃ p', p.after [e] = some p' ∧ Fits (ctxStep cs e) p' h sk

theorem Fits.length {α : Type} : ∀ {cs : List E} {p : VerifierProgram α} {h : List Ev}
    {sk : List Op}, Fits cs p h sk → h.length = sk.length
  | _, _, [], _, hf => by
    rw [Fits] at hf
    subst hf
    rfl
  | _, _, _ :: _, [], hf => by
    rw [Fits] at hf
    exact hf.elim
  | _, _, _ :: _, _ :: _, hf => by
    rw [Fits] at hf
    obtain ⟨-, p', -, hf⟩ := hf
    rw [List.length_cons, List.length_cons, hf.length]

theorem after_cons {α : Type} (p : VerifierProgram α) (e : Ev) (h : List Ev) :
    p.after (e :: h) = (p.after [e]).bind fun q ↦ q.after h :=
  VerifierProgram.after_append p [e] h

theorem opFits_bind {α β : Type} {cs : List E} {p : VerifierProgram α} {op : Op}
    (f : α → VerifierProgram β) (h : opFits cs p op) : opFits cs (p.bind f) op := by
  cases p <;> cases op <;> first | exact h | exact h.elim

theorem after_single_bind {α β : Type} {p p' : VerifierProgram α} {e : Ev}
    (f : α → VerifierProgram β) (h : p.after [e] = some p') :
    (p.bind f).after [e] = some (p'.bind f) := by
  cases p <;> cases e <;>
    simp only [VerifierProgram.after, VerifierProgram.bind, reduceCtorEq, Option.some.injEq] at h ⊢
  all_goals first
    | rw [h]
    | (split at h <;> simp_all)

/-- **Sequencing along a history**: the first part's operations, then the continuation's from the
context the first part leaves. -/
theorem fits_bind {α β : Type} {f : α → VerifierProgram β} {a : α} {h₂ : List Ev}
    {sk₂ : List Op} : ∀ (h₁ : List Ev) {cs : List E} {p : VerifierProgram α} {sk₁ : List Op},
    p.after h₁ = some (.ret a) → Fits cs p h₁ sk₁ → Fits (ctxAfter cs h₁) (f a) h₂ sk₂ →
      Fits cs (p.bind f) (h₁ ++ h₂) (sk₁ ++ sk₂)
  | [], cs, p, sk₁, hp, h1, h2 => by
    simp only [VerifierProgram.after, Option.some.injEq] at hp
    rw [Fits] at h1
    subst hp h1
    exact h2
  | e :: h₁, cs, p, [], hp, h1, h2 => by
    rw [Fits] at h1
    exact h1.elim
  | e :: h₁, cs, p, op :: sk₁, hp, h1, h2 => by
    rw [Fits] at h1
    obtain ⟨hop, p', hp', h1⟩ := h1
    rw [after_cons, hp', Option.bind_some] at hp
    rw [List.cons_append, List.cons_append, Fits]
    exact ⟨opFits_bind f hop, p'.bind f, after_single_bind f hp', fits_bind h₁ hp h1 h2⟩

/-- **`p` has skeleton `sk` from the context `cs`**: every history along which it returns performs
`sk`. -/
def SkelAt {α : Type} (cs : List E) (p : VerifierProgram α) (sk : List Op) : Prop :=
  ∀ h a, p.after h = some (.ret a) → Fits cs p h sk

/-- **`p` has skeleton `sk`**, from every context. -/
def Skel {α : Type} (p : VerifierProgram α) (sk : List Op) : Prop := ∀ cs, SkelAt cs p sk

namespace SkelAt

variable {α β : Type} {cs : List E} {sk : List Op}

theorem ret (cs : List E) (a : α) : SkelAt cs (.ret a) [] := by
  intro h b hb
  rcases h with _ | ⟨e, h⟩
  · rw [Fits]
  · simp [VerifierProgram.after] at hb

theorem fail (cs : List E) (sk : List Op) : SkelAt cs (.fail : VerifierProgram α) sk := by
  intro h b hb
  rcases h with _ | ⟨e, h⟩ <;> simp [VerifierProgram.after] at hb

theorem read {k : E → VerifierProgram α} (hk : ∀ x, SkelAt cs (k x) sk) :
    SkelAt cs (.read k) (.read :: sk) := by
  intro h b hb
  rcases h with _ | ⟨e, h⟩
  · simp [VerifierProgram.after] at hb
  · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hb
    rw [Fits]
    exact ⟨trivial, _, by simp [VerifierProgram.after], hk _ h b hb⟩

theorem sample {k : E → VerifierProgram α} (hk : ∀ c, SkelAt (c :: cs) (k c) sk) :
    SkelAt cs (.sample k) (.sample :: sk) := by
  intro h b hb
  rcases h with _ | ⟨e, h⟩
  · simp [VerifierProgram.after] at hb
  · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hb
    rw [Fits]
    exact ⟨trivial, _, by simp [VerifierProgram.after], hk _ h b hb⟩

theorem grind {bits : ℕ} {k : VerifierProgram α} (hk : SkelAt [] k sk) :
    SkelAt cs (.grind bits k) (.grind bits :: sk) := by
  intro h b hb
  rcases h with _ | ⟨e, h⟩
  · simp [VerifierProgram.after] at hb
  · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hb
    split at hb
    · rename_i hbits
      subst hbits
      rw [Fits]
      exact ⟨rfl, k, by simp [VerifierProgram.after], hk h b hb⟩
    · simp at hb

theorem commit {height width row : ℕ} {k : VerifierProgram α} (hk : SkelAt [] k sk) :
    SkelAt cs (.commit height width row k) (.commit height width row :: sk) := by
  intro h b hb
  rcases h with _ | ⟨e, h⟩
  · simp [VerifierProgram.after] at hb
  · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hb
    split at hb
    · rename_i hhw
      obtain ⟨rfl, rfl⟩ := hhw
      rw [Fits]
      exact ⟨⟨rfl, rfl, rfl⟩, k, by simp [VerifierProgram.after], hk h b hb⟩
    · simp at hb

/-- An opening at the positions its context gives. -/
theorem query {i depth count : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram α}
    (hps : ps = positionsOf depth count count cs.reverse) (hk : ∀ rows, SkelAt [] (k rows) sk) :
    SkelAt cs (.query i ps k) (.query i depth count :: sk) := by
  intro h b hb
  rcases h with _ | ⟨e, h⟩
  · simp [VerifierProgram.after] at hb
  · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hb
    rw [Fits]
    exact ⟨⟨rfl, hps⟩, _, by simp [VerifierProgram.after], hk _ h b hb⟩

/-- **Sequencing**: the continuation's skeleton from the context each of the first part's
histories leaves. -/
theorem bind {p : VerifierProgram α} {f : α → VerifierProgram β} {sk₁ sk₂ : List Op}
    (hp : SkelAt cs p sk₁)
    (hf : ∀ a h, p.after h = some (.ret a) → SkelAt (ctxAfter cs h) (f a) sk₂) :
    SkelAt cs (p.bind f) (sk₁ ++ sk₂) := by
  intro h b hb
  obtain ⟨a, h₁, h₂, rfl, ha, hfa⟩ := after_bind_ret hb
  exact fits_bind h₁ ha (hp h₁ a ha) (hf a h₁ ha h₂ b hfa)

theorem mono {p : VerifierProgram α} {sk' : List Op} (h : SkelAt cs p sk) (e : sk = sk') :
    SkelAt cs p sk' := e ▸ h

end SkelAt

namespace Skel

variable {α β : Type}

theorem ret (a : α) : Skel (.ret a) [] := fun cs ↦ SkelAt.ret cs a

theorem fail (sk : List Op) : Skel (.fail : VerifierProgram α) sk := fun cs ↦ SkelAt.fail cs sk

theorem read {k : E → VerifierProgram α} {sk : List Op} (hk : ∀ x, Skel (k x) sk) :
    Skel (.read k) (.read :: sk) := fun cs ↦ SkelAt.read fun x ↦ hk x cs

theorem sample {k : E → VerifierProgram α} {sk : List Op} (hk : ∀ x, Skel (k x) sk) :
    Skel (.sample k) (.sample :: sk) := fun _ ↦ SkelAt.sample fun x ↦ hk x _

theorem grind {bits : ℕ} {k : VerifierProgram α} {sk : List Op} (hk : Skel k sk) :
    Skel (.grind bits k) (.grind bits :: sk) := fun _ ↦ SkelAt.grind (hk [])

theorem commit {height width row : ℕ} {k : VerifierProgram α} {sk : List Op} (hk : Skel k sk) :
    Skel (.commit height width row k) (.commit height width row :: sk) :=
  fun _ ↦ SkelAt.commit (hk [])

/-- **Sequencing**: a skeleton, then a continuation of one skeleton at every value the first part
may return. -/
theorem bind {p : VerifierProgram α} {f : α → VerifierProgram β} {sk₁ sk₂ : List Op}
    (hp : Skel p sk₁) (hf : ∀ a, VerifierProgram.Returns p a → Skel (f a) sk₂) :
    Skel (p.bind f) (sk₁ ++ sk₂) :=
  fun cs ↦ (hp cs).bind fun a _ ha ↦ hf a (returns_of_after ha) _

theorem mono {p : VerifierProgram α} {sk sk' : List Op} (h : Skel p sk) (e : sk = sk') :
    Skel p sk' := e ▸ h

/-- A history along which `p` returns is as long as `p`'s skeleton. -/
theorem length {p : VerifierProgram α} {sk : List Op} (hp : Skel p sk) {h : List Ev} {a : α}
    (ha : p.after h = some (.ret a)) : h.length = sk.length :=
  (hp [] h a ha).length

end Skel

section Replay

variable (F : KeccakState → Option KeccakState)

/-- **The replay of a skeleton**: the sponge driven by the operations, reading the proof's bytes,
without the program's arithmetic, from the context `cs`, which a read keeps; the history it
performs (commitments with an empty word, openings with the rows read, unchecked). An opening's
positions are the context's (`positionsOf`), its bytes passed over by `skipOpening`. -/
def skelReplay : List Op → List E → VerifierProgramState →
    Option (List Ev × VerifierProgramState)
  | [], _, s => some ([], s)
  | .read :: sk, cs, s => match takeScalar s.proof, s.sponge.ground with
    | some (x, rest), none => (absorb (m := Option) F s.sponge x dsObserve).bind fun sp ↦
      (skelReplay sk cs { s with sponge := sp, proof := rest }).map fun r ↦ (.read x :: r.1, r.2)
    | _, _ => none
  | .sample :: sk, cs, s => (squeeze (m := Option) F s.sponge).bind fun c ↦
      (skelReplay sk (c.1 :: cs) { s with sponge := c.2 }).map fun r ↦ (.sample c.1 :: r.1, r.2)
  | .grind bits :: sk, _, s => match takeScalar s.proof, s.sponge.ground with
    | some (n, rest), none => (absorbNonce (m := Option) F s.sponge n).bind fun c ↦
      (skelReplay sk [] { s with sponge := c.2, proof := rest }).map fun r ↦
        (.grind bits :: r.1, r.2)
    | _, _ => none
  | .commit height width row :: sk, _, s => match takeScalar s.proof, s.sponge.ground with
    | some (x0, rest0), none => match takeScalar rest0 with
      | some (x1, rest) => (absorb (m := Option) F s.sponge x0 dsObserve).bind fun sp0 ↦
        (absorb (m := Option) F sp0 x1 dsObserve).bind fun sp1 ↦
        let roots := s.roots ++ [(digestFromHalves (x0, x1), height, width, row)]
        (skelReplay sk [] { s with sponge := sp1, proof := rest, roots := roots }).map fun r ↦
          (.commit height width (fun _ ↦ []) :: r.1, r.2)
      | none => none
    | _, _ => none
  | .query i depth count :: sk, cs, s => match s.roots[i]? with
    | some (_, height, width, row) =>
      match skipOpening height width row (positionsOf depth count count cs.reverse) s.proof with
      | some (rows, rest) =>
        (skelReplay sk [] { s with proof := rest }).map fun r ↦ (.query rows :: r.1, r.2)
      | none => none
    | none => none

/-- **The replay of a skeleton is the program's replay**: where the replay of `p` returns, along
some history on which `p` returns the same value, the replay of every skeleton `p` performs along
it returns that history and the same state. -/
theorem skelReplay_of_replayU {α : Type} :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState) (cs : List E) {a : α}
      {s' : VerifierProgramState}, replayU F p s = some (a, s') →
        ∃ h, p.after h = some (.ret a) ∧
          ∀ sk, Fits cs p h sk → skelReplay F sk cs s = some (h, s')
  | .ret a, s, cs, _, _, hx => by
    simp only [replayU, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    refine ⟨[], rfl, fun sk hf ↦ ?_⟩
    rw [Fits] at hf
    subst hf
    rfl
  | .fail, s, cs, _, _, hx => by simp [replayU] at hx
  | .read k, s, cs, _, _, hx => by
    simp only [replayU] at hx
    split at hx
    · rename_i x rest hs hg
      obtain ⟨sp, hsp, hx⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨h, hh, hr⟩ := skelReplay_of_replayU (k x) _ cs hx
      refine ⟨.read x :: h, by simpa [VerifierProgram.after] using hh, fun sk hf ↦ ?_⟩
      rcases sk with _ | ⟨op, sk⟩
      · rw [Fits] at hf
        exact hf.elim
      · rw [Fits] at hf
        obtain ⟨hop, p', hp', hf⟩ := hf
        cases op <;> try exact hop.elim
        simp only [VerifierProgram.after, Option.some.injEq] at hp'
        subst hp'
        simp only [skelReplay, hs, hg, hsp, Option.bind_some, hr sk hf, Option.map_some]
    · simp at hx
  | .sample k, s, cs, _, _, hx => by
    simp only [replayU] at hx
    obtain ⟨c, hc, hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨h, hh, hr⟩ := skelReplay_of_replayU (k c.1) _ (c.1 :: cs) hx
    refine ⟨.sample c.1 :: h, by simpa [VerifierProgram.after] using hh, fun sk hf ↦ ?_⟩
    rcases sk with _ | ⟨op, sk⟩
    · rw [Fits] at hf
      exact hf.elim
    · rw [Fits] at hf
      obtain ⟨hop, p', hp', hf⟩ := hf
      cases op <;> try exact hop.elim
      simp only [VerifierProgram.after, Option.some.injEq] at hp'
      subst hp'
      simp only [skelReplay, hc, Option.bind_some, hr sk hf, Option.map_some]
  | .grind bits k, s, cs, _, _, hx => by
    simp only [replayU] at hx
    split at hx
    · rename_i n rest hs hg
      obtain ⟨c, hc, hx⟩ := Option.bind_eq_some_iff.mp hx
      split_ifs at hx with hp
      obtain ⟨h, hh, hr⟩ := skelReplay_of_replayU k _ [] hx
      refine ⟨.grind bits :: h, by simpa [VerifierProgram.after] using hh, fun sk hf ↦ ?_⟩
      rcases sk with _ | ⟨op, sk⟩
      · rw [Fits] at hf
        exact hf.elim
      · rw [Fits] at hf
        obtain ⟨hop, p', hp', hf⟩ := hf
        cases op <;> try exact hop.elim
        obtain rfl : bits = _ := hop
        simp only [VerifierProgram.after, ↓reduceIte, Option.some.injEq] at hp'
        subst hp'
        simp only [skelReplay, hs, hg, hc, Option.bind_some, hr sk hf, Option.map_some]
    · simp at hx
  | .commit height width row k, s, cs, _, _, hx => by
    simp only [replayU] at hx
    split at hx
    · rename_i x0 rest0 hs hg
      split at hx
      · rename_i x1 rest hs1
        obtain ⟨sp0, hsp0, hx⟩ := Option.bind_eq_some_iff.mp hx
        obtain ⟨sp1, hsp1, hx⟩ := Option.bind_eq_some_iff.mp hx
        obtain ⟨h, hh, hr⟩ := skelReplay_of_replayU k _ [] hx
        refine ⟨.commit height width (fun _ ↦ []) :: h,
          by simpa [VerifierProgram.after] using hh, fun sk hf ↦ ?_⟩
        rcases sk with _ | ⟨op, sk⟩
        · rw [Fits] at hf
          exact hf.elim
        · rw [Fits] at hf
          obtain ⟨hop, p', hp', hf⟩ := hf
          cases op <;> try exact hop.elim
          obtain ⟨rfl, rfl, rfl⟩ : height = _ ∧ width = _ ∧ row = _ := hop
          simp only [VerifierProgram.after, and_self, ↓reduceIte, Option.some.injEq] at hp'
          subst hp'
          simp only [skelReplay, hs, hg, hs1, hsp0, hsp1, Option.bind_some, hr sk hf,
            Option.map_some]
      · simp at hx
    · simp at hx
  | .query i ps k, s, cs, _, _, hx => by
    simp only [replayU] at hx
    split at hx
    · rename_i root height width row hroot
      split at hx
      · rename_i rows rest ho
        obtain ⟨h, hh, hrep⟩ := skelReplay_of_replayU (k rows) _ [] hx
        refine ⟨.query rows :: h, by simpa [VerifierProgram.after] using hh, fun sk hf ↦ ?_⟩
        rcases sk with _ | ⟨op, sk⟩
        · rw [Fits] at hf
          exact hf.elim
        · rw [Fits] at hf
          obtain ⟨hop, p', hp', hf⟩ := hf
          cases op <;> try exact hop.elim
          obtain ⟨rfl, rfl⟩ : i = _ ∧ ps = _ := hop
          simp only [VerifierProgram.after, Option.some.injEq] at hp'
          subst hp'
          simp only [skelReplay, hroot, ho, hrep sk hf, Option.map_some]
      · simp at hx
    · simp at hx

/-- A replay of two skeletons in a row: the first, then the second from the context the first
leaves. -/
theorem skelReplay_append : ∀ (sk₁ sk₂ : List Op) (cs : List E) (s : VerifierProgramState),
    skelReplay F (sk₁ ++ sk₂) cs s = (skelReplay F sk₁ cs s).bind fun r ↦
      (skelReplay F sk₂ (ctxAfter cs r.1) r.2).map fun r' ↦ (r.1 ++ r'.1, r'.2)
  | [], sk₂, cs, s => by
    simp only [List.nil_append, skelReplay, Option.bind_some, ctxAfter_nil]
    rcases skelReplay F sk₂ cs s <;> rfl
  | op :: sk₁, sk₂, cs, s => by
    cases op with
    | read =>
      simp only [List.cons_append, skelReplay]
      split
      · rcases absorb (m := Option) F s.sponge _ dsObserve with _ | sp
        · rfl
        · simp only [Option.bind_some, skelReplay_append sk₁ sk₂]
          rcases skelReplay F sk₁ _ _ with _ | r <;> simp [Function.comp_def, ctxStep]
      · rfl
    | sample =>
      simp only [List.cons_append, skelReplay]
      rcases squeeze (m := Option) F s.sponge with _ | c
      · rfl
      · simp only [Option.bind_some, skelReplay_append sk₁ sk₂]
        rcases skelReplay F sk₁ _ _ with _ | r <;> simp [Function.comp_def, ctxStep]
    | grind b =>
      simp only [List.cons_append, skelReplay]
      split
      · rcases absorbNonce (m := Option) F s.sponge _ with _ | c
        · rfl
        · simp only [Option.bind_some, skelReplay_append sk₁ sk₂]
          rcases skelReplay F sk₁ _ _ with _ | r <;> simp [Function.comp_def, ctxStep]
      · rfl
    | commit ht w row =>
      simp only [List.cons_append, skelReplay]
      split
      · split
        · rcases absorb (m := Option) F s.sponge _ dsObserve with _ | sp0
          · rfl
          · simp only [Option.bind_some]
            rcases absorb (m := Option) F sp0 _ dsObserve with _ | sp1
            · rfl
            · simp only [Option.bind_some, skelReplay_append sk₁ sk₂]
              rcases skelReplay F sk₁ _ _ with _ | r <;> simp [Function.comp_def, ctxStep]
        · rfl
      · rfl
    | query i depth count =>
      simp only [List.cons_append, skelReplay]
      split
      · split
        · simp only [skelReplay_append sk₁ sk₂]
          rcases skelReplay F sk₁ _ _ with _ | r <;> simp [Function.comp_def, ctxStep]
        · rfl
      · rfl

/-- A replay performs an event an operation. -/
theorem length_skelReplay : ∀ (sk : List Op) (cs : List E) (s : VerifierProgramState)
    {h : List Ev} {s' : VerifierProgramState},
    skelReplay F sk cs s = some (h, s') → h.length = sk.length
  | [], cs, s, h, s', hr => by
    simp only [skelReplay, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, -⟩ := hr
    rfl
  | op :: sk, cs, s, h, s', hr => by
    cases op <;> simp only [skelReplay] at hr <;> (try split at hr) <;> (try split at hr) <;>
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, reduceCtorEq, Prod.mk.injEq]
        at hr <;>
      first
      | (obtain ⟨_, -, r, hr', rfl, rfl⟩ := hr; simp [length_skelReplay sk _ _ hr'])
      | (obtain ⟨_, -, _, -, r, hr', rfl, rfl⟩ := hr; simp [length_skelReplay sk _ _ hr'])
      | (obtain ⟨r, hr', rfl, rfl⟩ := hr; simp [length_skelReplay sk _ _ hr'])

/-- A replay of reads keeps its context. -/
theorem ctxAfter_skelReplay_reads : ∀ (n : ℕ) (cs : List E) (s : VerifierProgramState)
    {r : List Ev × VerifierProgramState},
    skelReplay F (List.replicate n .read) cs s = some r → ctxAfter cs r.1 = cs
  | 0, cs, s, r, h => by
    simp only [List.replicate, skelReplay, Option.some.injEq] at h
    subst h
    rfl
  | n + 1, cs, s, r, h => by
    simp only [List.replicate, skelReplay] at h
    split at h
    · obtain ⟨sp, -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [ctxAfter_cons, ctxStep]
      exact ctxAfter_skelReplay_reads n cs _ h'
    · simp at h

end Replay

end

/-!
## The leaves' skeletons

`SkelP p sk Q`: `p` has skeleton `sk` and returns only values satisfying `Q`. The postcondition
carries what a later part's skeleton depends on, a length (`readScalars`, `sumcheck`), as the cost
calculus's does. Sequencing (`SkelP.bind`) gives the continuation the first part's postcondition.
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier

/-- **A skeleton with a postcondition.** -/
def SkelP {α : Type} (p : VerifierProgram α) (sk : List Op) (Q : α → Prop) : Prop :=
  Skel p sk ∧ ∀ a, VerifierProgram.Returns p a → Q a

namespace SkelP

variable {α β : Type}

theorem ret {a : α} {Q : α → Prop} (h : Q a) : SkelP (.ret a) [] Q :=
  ⟨Skel.ret a, fun b hb ↦ by rw [VerifierProgram.returns_ret hb]; exact h⟩

theorem fail (sk : List Op) (Q : α → Prop) : SkelP (.fail : VerifierProgram α) sk Q :=
  ⟨Skel.fail sk, fun _ h ↦ by cases h⟩

theorem bind {p : VerifierProgram α} {f : α → VerifierProgram β} {sk₁ sk₂ : List Op}
    {Q₁ : α → Prop} {Q₂ : β → Prop} (hp : SkelP p sk₁ Q₁) (hf : ∀ a, Q₁ a → SkelP (f a) sk₂ Q₂) :
    SkelP (p.bind f) (sk₁ ++ sk₂) Q₂ :=
  ⟨Skel.bind hp.1 fun a ha ↦ (hf a (hp.2 a ha)).1, fun b hb ↦ by
    obtain ⟨a, ha, hfa⟩ := VerifierProgram.returns_bind hb
    exact (hf a (hp.2 a ha)).2 b hfa⟩

theorem mono {p : VerifierProgram α} {sk sk' : List Op} {Q Q' : α → Prop} (h : SkelP p sk Q)
    (e : sk = sk') (hQ : ∀ a, Q a → Q' a) : SkelP p sk' Q' :=
  ⟨e ▸ h.1, fun a ha ↦ hQ a (h.2 a ha)⟩

theorem read {k : E → VerifierProgram α} {sk : List Op} {Q : α → Prop}
    (hk : ∀ x, SkelP (k x) sk Q) : SkelP (.read k) (.read :: sk) Q :=
  ⟨Skel.read fun x ↦ (hk x).1, fun b hb ↦ by cases hb with | read x h => exact (hk x).2 b h⟩

theorem sample {k : E → VerifierProgram α} {sk : List Op} {Q : α → Prop}
    (hk : ∀ x, SkelP (k x) sk Q) : SkelP (.sample k) (.sample :: sk) Q :=
  ⟨Skel.sample fun x ↦ (hk x).1, fun b hb ↦ by cases hb with | sample x h => exact (hk x).2 b h⟩

theorem grind {bits : ℕ} {k : VerifierProgram α} {sk : List Op} {Q : α → Prop}
    (hk : SkelP k sk Q) : SkelP (.grind bits k) (.grind bits :: sk) Q :=
  ⟨Skel.grind hk.1, fun b hb ↦ by cases hb with | grind _ h => exact hk.2 b h⟩

theorem commit {height width row : ℕ} {k : VerifierProgram α} {sk : List Op} {Q : α → Prop}
    (hk : SkelP k sk Q) :
    SkelP (.commit height width row k) (.commit height width row :: sk) Q :=
  ⟨Skel.commit hk.1, fun b hb ↦ by cases hb with | commit _ _ _ h => exact hk.2 b h⟩

theorem weaken {p : VerifierProgram α} {sk : List Op} {Q : α → Prop} (h : SkelP p sk Q) :
    SkelP p sk fun _ ↦ True := h.mono rfl fun _ _ ↦ trivial

end SkelP

/-! ### The leaves -/

/-- The skeleton of a proof of work of `bits` bits: none when `bits = 0`. -/
def skGrind (bits : ℕ) : List Op := if bits = 0 then [] else [Op.grind bits]

theorem skel_readScalar : SkelP VerifierProgram.readScalar [.read] fun _ ↦ True :=
  SkelP.read fun _ ↦ SkelP.ret trivial

theorem skel_sampleChallenge : SkelP VerifierProgram.sampleChallenge [.sample] fun _ ↦ True :=
  SkelP.sample fun _ ↦ SkelP.ret trivial

theorem skel_readScalars : ∀ n, SkelP (VerifierProgram.readScalars n) (List.replicate n .read)
    fun xs ↦ xs.length = n
  | 0 => SkelP.ret rfl
  | n + 1 => by
    unfold VerifierProgram.readScalars
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    refine (skel_readScalar.bind fun _ _ ↦ (skel_readScalars n).bind fun xs hxs ↦
      SkelP.ret (Q := fun ys : List E ↦ ys.length = n + 1) (by simp [hxs])).mono ?_ fun _ h ↦ h
    simp [List.replicate_succ]

theorem skel_sampleChallenges : ∀ n, SkelP (VerifierProgram.sampleChallenges n)
    (List.replicate n .sample) fun xs ↦ xs.length = n
  | 0 => SkelP.ret rfl
  | n + 1 => by
    unfold VerifierProgram.sampleChallenges
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    refine (skel_sampleChallenge.bind fun _ _ ↦ (skel_sampleChallenges n).bind fun xs hxs ↦
      SkelP.ret (Q := fun ys : List E ↦ ys.length = n + 1) (by simp [hxs])).mono ?_ fun _ h ↦ h
    simp [List.replicate_succ]

theorem skel_grindProofOfWork (bits : ℕ) :
    SkelP (VerifierProgram.grindProofOfWork bits) (skGrind bits) fun _ ↦ True := by
  unfold VerifierProgram.grindProofOfWork skGrind
  split
  · exact SkelP.ret trivial
  · exact SkelP.grind (SkelP.ret trivial)

theorem skel_require (c : Prop) [Decidable c] :
    SkelP (VerifierProgram.require c) [] fun _ ↦ c := by
  unfold VerifierProgram.require
  split
  · rename_i h; exact SkelP.ret h
  · exact SkelP.fail _ _

theorem skel_liftOption {α : Type} (o : Option α) : SkelP (liftOption o) [] fun a ↦ o = some a := by
  cases o with
  | none => exact SkelP.fail _ _
  | some a => exact SkelP.ret rfl

theorem skel_readCommitment (height width row : ℕ) :
    SkelP (VerifierProgram.readCommitment height width row) [.commit height width row]
      fun _ ↦ True :=
  SkelP.commit (SkelP.ret trivial)

/-- The skeleton of one sumcheck round of `count` coefficients, with an equality factor or
without. -/
def skRound (count : ℕ) : Bool → List Op
  | false => Op.read :: List.replicate (count - 2) Op.read ++ skGrind (grindingBits (count - 1))
  | true => List.replicate (count - 1) Op.read ++ skGrind (grindingBits (count - 1 + 1))

theorem skel_sumcheckRoundPoly (count : ℕ) (claim : E) (e : Option E) :
    SkelP (sumcheckRoundPoly count claim e) (skRound count e.isSome) fun _ ↦ True := by
  cases e with
  | none =>
    unfold sumcheckRoundPoly
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    refine (skel_readScalar.bind fun _ _ ↦ (skel_readScalars _).bind fun _ _ ↦
      (skel_grindProofOfWork _).bind fun _ _ ↦ SkelP.ret trivial).mono ?_ fun _ h ↦ h
    simp [skRound]
  | some f =>
    unfold sumcheckRoundPoly
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    refine ((skel_readScalars _).bind fun _ _ ↦
      (skel_grindProofOfWork _).bind fun _ _ ↦ SkelP.ret trivial).mono ?_ fun _ h ↦ h
    simp [skRound]

/-- The skeleton of a sumcheck of `count` coefficients a round, its rounds' equality factors
present or absent as `eqs`. -/
def skSum (count : ℕ) (eqs : List Bool) : List Op :=
  eqs.flatMap fun b ↦ skRound count b ++ [Op.sample]

theorem skel_sumcheck (count : ℕ) : ∀ (claim : E) (eqs : List (Option E)),
    SkelP (sumcheck claim count eqs) (skSum count (eqs.map Option.isSome))
      fun r ↦ r.1.length = eqs.length
  | claim, [] => SkelP.ret rfl
  | claim, e :: eqs => by
    unfold sumcheck
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    refine ((skel_sumcheckRoundPoly count claim e).bind fun m _ ↦ skel_sampleChallenge.bind
      fun c _ ↦ (skel_sumcheck count _ eqs).bind fun r hr ↦
        SkelP.ret (Q := fun r' : List E × E ↦ r'.1.length = (e :: eqs).length)
          (by simp [hr])).mono ?_ fun _ h ↦ h
    simp [skSum, List.flatMap_cons, List.append_assoc]

/-- The samples of the query positions' loop. -/
def sqSamples (depth : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, remaining =>
    if remaining = 0 then 0 else 1 + sqSamples depth fuel (remaining - min (128 / depth) remaining)

/-! ### An opening after its positions -/

/-- The challenges the positions' loop draws give its positions, whatever follows them. -/
theorem positionsOf_append (depth : ℕ) : ∀ (fuel remaining : ℕ) (cs extra : List E),
    cs.length = sqSamples depth fuel remaining →
      positionsOf depth fuel remaining (cs ++ extra) = positionsOf depth fuel remaining cs
  | 0, _, _, _, _ => rfl
  | fuel + 1, remaining, cs, extra, h => by
    unfold sqSamples at h
    split_ifs at h with hr
    · obtain rfl := List.eq_nil_of_length_eq_zero h
      subst hr
      cases extra <;> simp [positionsOf]
    · rcases cs with _ | ⟨c, cs⟩
      · rw [List.length_nil] at h
        omega
      · simp only [List.cons_append, positionsOf, hr, ↓reduceIte]
        rw [positionsOf_append depth fuel _ cs extra (by rw [List.length_cons] at h; omega)]

/-- A proof of work of at least a bit, then a continuation from the empty context. -/
theorem SkelAt.grindProofOfWork_bind {β : Type} {cs : List E} {bits : ℕ} (hbits : bits ≠ 0)
    {f : Unit → VerifierProgram β} {sk : List Op} (hf : SkelAt [] (f ()) sk) :
    SkelAt cs ((VerifierProgram.grindProofOfWork bits).bind f) (skGrind bits ++ sk) := by
  unfold VerifierProgram.grindProofOfWork skGrind
  simp only [hbits, ↓reduceIte]
  exact SkelAt.grind hf

/-- **The positions' loop, then a continuation**: the continuation's skeleton, from the context of
the challenges the loop draws and at the positions they give. -/
theorem SkelAt.sampleQueriesAux_bind {β : Type} (depth : ℕ) {sk : List Op} :
    ∀ (fuel remaining : ℕ) (cs : List E) (f : List ℕ → VerifierProgram β),
      (∀ drawn : List E, drawn.length = sqSamples depth fuel remaining →
        SkelAt (drawn.reverse ++ cs) (f (positionsOf depth fuel remaining drawn)) sk) →
      SkelAt cs ((sampleQueriesAux depth fuel remaining).bind f)
        (List.replicate (sqSamples depth fuel remaining) .sample ++ sk)
  | 0, remaining, cs, f, hf => hf [] rfl
  | fuel + 1, remaining, cs, f, hf => by
    unfold sqSamples
    split_ifs with hr
    · have h0 := hf [] (by simp [sqSamples, hr])
      simpa [sampleQueriesAux, positionsOf, hr] using h0
    · simp only [sampleQueriesAux, hr, ↓reduceIte, VerifierProgram.bind_eq, VerifierProgram.pure_eq,
        VerifierProgram.bind_assoc, VerifierProgram.ret_bind]
      refine (SkelAt.sample (sk := List.replicate (sqSamples depth fuel
        (remaining - min (128 / depth) remaining)) .sample ++ sk) fun c ↦
        SkelAt.sampleQueriesAux_bind depth fuel _ (c :: cs) _ fun drawn hd ↦ ?_).mono
        (by rw [Nat.add_comm 1, List.replicate_succ]; rfl)
      have h1 := hf (c :: drawn) (by simp [sqSamples, hr, hd, Nat.add_comm])
      simpa [positionsOf, hr] using h1

/-- **An opening after its positions**: the positions' loop from the empty context, one more
challenge, then the opening of commitment `i` at the positions. -/
theorem SkelAt.queries {β : Type} (i depth count : ℕ)
    {f : List ℕ → E → List (List K) → VerifierProgram β} {sk : List Op}
    (hf : ∀ qs lam rows, SkelAt [] (f qs lam rows) sk) :
    SkelAt [] ((sampleQueries depth count).bind fun qs ↦
        VerifierProgram.sampleChallenge.bind fun lam ↦
          (VerifierProgram.queryOpenings i qs).bind fun rows ↦ f qs lam rows)
      (List.replicate (sqSamples depth count count) .sample ++
        (.sample :: .query i depth count :: sk)) :=
  SkelAt.sampleQueriesAux_bind depth count count [] _ fun drawn hd ↦
    SkelAt.sample fun lam ↦ SkelAt.query
      (by rw [List.reverse_cons, List.append_nil, List.reverse_reverse,
        positionsOf_append _ _ _ _ _ hd])
      fun rows ↦ hf _ lam rows

end

/-!
## The bus phase's skeleton

The GKR step's skeleton is fixed by its levels and the length of the point it starts at, which
grows by the levels (`skel_gkrStep`); the walk's, by its depth (`skel_gkrLayers`); the bus
phase's, by the push side's depth (`skel_verifyBusBalance`), the bytecode's value checked without
a transcript operation (`skel_computedBytecodeValue`, `skel_claimedBytecodeValue`).
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier

/-- The skeleton of a GKR step of `step` levels from a point of `L` coordinates. -/
def skGkrStep (step : ℕ) (last : Bool) (L : ℕ) : List Op :=
  skGrind (grindingBits (nTrees - 1)) ++ [Op.sample] ++ skSum (2 ^ step + 1) (List.replicate L true) ++
    List.replicate (2 ^ step) Op.read ++ List.replicate (2 ^ step) Op.read ++
    List.replicate (2 ^ step) Op.read ++ skGrind (grindingBits (if last then 2 * step else step)) ++
    List.replicate step Op.sample

theorem map_isSome_map_some (l : List E) :
    (l.map some).map Option.isSome = List.replicate l.length true := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, List.replicate_succ]

theorem skel_gkrStep (step : ℕ) (last : Bool) (s : GkrState) :
    SkelP (gkrStep step last s) (skGkrStep step last s.point.length)
      fun t ↦ t.point.length = step + s.point.length := by
  unfold gkrStep
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  refine ((skel_grindProofOfWork _).bind fun _ _ ↦ skel_sampleChallenge.bind fun c _ ↦
    (skel_sumcheck _ _ (s.point.map some)).bind fun r hr ↦
    (skel_readScalars _).bind fun c0 _ ↦ (skel_readScalars _).bind fun c1 _ ↦
    (skel_readScalars _).bind fun c2 _ ↦ (skel_require _).bind fun _ _ ↦
    (skel_grindProofOfWork _).bind fun _ _ ↦ (skel_sampleChallenges step).bind fun y hy ↦
    SkelP.ret (Q := fun t : GkrState ↦ t.point.length = step + s.point.length)
      (by simp only [List.length_map] at hr; simp [hy, hr])).mono ?_ fun _ h ↦ h
  simp only [skGkrStep, map_isSome_map_some, List.append_assoc, List.append_nil, List.nil_append]

/-- The skeleton of the GKR walk over `n` levels from a point of `L` coordinates. -/
def skGkrLayers : ℕ → ℕ → List Op
  | 0, _ => []
  | 1, L => skGkrStep 1 true L
  | n + 2, L => if n % 2 = 1 then skGkrStep 1 false L ++ skGkrLayers (n + 1) (1 + L)
      else skGkrStep 2 (n = 0) L ++ skGkrLayers n (2 + L)

theorem skel_gkrLayers : ∀ (n : ℕ) (s : GkrState),
    SkelP (gkrLayers n s) (skGkrLayers n s.point.length) fun _ ↦ True
  | 0, _ => SkelP.ret trivial
  | 1, s => by
    simp only [gkrLayers, VerifierProgram.bind_eq]
    refine ((skel_gkrStep 1 true s).bind fun t _ ↦ SkelP.ret trivial).mono ?_ fun _ h ↦ h
    simp [skGkrLayers]
  | n + 2, s => by
    simp only [gkrLayers, VerifierProgram.bind_eq]
    split
    · refine ((skel_gkrStep 1 false s).bind fun t ht ↦
        (skel_gkrLayers (n + 1) t).mono (by rw [ht]) fun _ h ↦ h).mono ?_ fun _ h ↦ h
      simp [skGkrLayers, *]
    · refine ((skel_gkrStep 2 _ s).bind fun t ht ↦
        (skel_gkrLayers n t).mono (by rw [ht]) fun _ h ↦ h).mono ?_ fun _ h ↦ h
      simp [skGkrLayers, *]

theorem skel_verifyGkrGrandProducts (depth : ℕ) :
    SkelP (verifyGkrGrandProducts depth) (.read :: .read :: skGkrLayers depth 0) fun _ ↦ True := by
  unfold verifyGkrGrandProducts
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  exact (skel_readScalar.bind fun a _ ↦ skel_readScalar.bind fun b _ ↦
    ((skel_gkrLayers depth ⟨[a, a, b], []⟩).mono (sk' := skGkrLayers depth 0) rfl fun _ h ↦ h).bind
      fun _ _ ↦ SkelP.ret (Q := fun _ : E × List E × List E ↦ True) trivial).mono (by simp)
    fun _ h ↦ h

/-- The skeleton of the bytecode's share. -/
def skBytecodeShare : List Op := Op.read :: skSum 3 (List.replicate busBits false) ++ [Op.read]

theorem skel_bytecodeShare (weights bytecodeLow : List E) :
    SkelP (bytecodeShare weights bytecodeLow) skBytecodeShare fun _ ↦ True := by
  unfold bytecodeShare
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  exact (skel_readScalar.bind fun _ _ ↦ (skel_sumcheck _ _ _).bind fun r _ ↦
    skel_readScalar.bind fun _ _ ↦ (skel_require _).bind fun _ _ ↦
    SkelP.ret (Q := fun _ : E × List E × E ↦ True) trivial).mono (by simp [skBytecodeShare])
    fun _ h ↦ h

/-- The skeleton of the bus phase at the push side's depth. -/
def skBus (depth : ℕ) : List Op :=
  skGrind (busGrindingBits depth) ++ List.replicate (2 ^ busBits) Op.sample ++ [Op.sample] ++
    (Op.read :: Op.read :: skGkrLayers depth 0) ++ List.replicate 2 Op.read ++ [Op.read, Op.read] ++
    skBytecodeShare

/-- The claims are on no `KECCAK` virtual column. -/
def OffKeccak (claims : List Verifier.ColumnClaim) : Prop := ∀ c ∈ claims, c.column ∉ keccakVirtualColumns

theorem bus_columns_off : memory0 ∉ keccakVirtualColumns ∧ memory1 ∉ keccakVirtualColumns ∧
    memoryFinalCounters ∉ keccakVirtualColumns ∧ bytecodeFinalCounters ∉ keccakVirtualColumns := by
  decide +kernel

/-- The bytecode's value is checked without a transcript operation. -/
theorem skel_computedBytecodeValue (w : List K) (p : List E) (v : E) :
    SkelP (computedBytecodeValue w p v) [] fun _ ↦ True :=
  (skel_require _).weaken

/-- A claimed bytecode value is checked without a transcript operation. -/
theorem skel_claimedBytecodeValue (claim : BytecodeClaim) (w : List K) (p : List E) (v : E) :
    SkelP (claimedBytecodeValue claim w p v) [] fun _ ↦ True :=
  (skel_require _).weaken

/-- **The bus phase's skeleton**, at the push side's depth: its forms one per table, its claims on
no `KECCAK` virtual column. -/
theorem skel_verifyBusBalance (layout : Verifier.Layout) :
    SkelP (verifyBusBalance layout)
      (skBus (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth)
      fun r ↦ r.forms.length = tables.length ∧ OffKeccak r.claims := by
  unfold verifyBusBalance
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  exact ((skel_require _).bind fun _ _ ↦ (skel_grindProofOfWork _).bind fun _ _ ↦
    (skel_sampleChallenges _).bind fun _ _ ↦ skel_sampleChallenge.bind fun _ _ ↦
    (skel_verifyGkrGrandProducts _).bind fun r _ ↦
    (skel_require _).bind fun _ _ ↦ (skel_readScalars 2).bind fun memory _ ↦
    skel_readScalar.bind fun _ _ ↦ skel_readScalar.bind fun _ _ ↦
    (skel_bytecodeShare _ _).bind fun r' _ ↦
    SkelP.ret (Q := fun r : BusResult ↦ r.forms.length = tables.length ∧ OffKeccak r.claims)
      ⟨by simp only [Claims.accumulateSide_length, List.length_map], by
        obtain ⟨h0, h1, h2, h3⟩ := bus_columns_off
        intro c hc
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with hc | rfl | rfl
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
          simp only [List.getElem_zipWith]
          rw [List.length_zipWith] at hi
          have : i < 2 := by simp at hi; omega
          interval_cases i
          · exact h0
          · exact h1
        · exact h2
        · exact h3⟩).mono (by simp [skBus, List.append_assoc]) fun _ h ↦ h

/-- The bus phase's skeleton with its bytecode value checked by `ev` without a transcript
operation. -/
theorem skel_verifyBusBalanceEv (ev : List K → List E → E → VerifierProgram Unit)
    (hev : ∀ w p v, SkelP (ev w p v) [] fun _ ↦ True) (layout : Verifier.Layout) :
    SkelP (verifyBusBalanceEv ev layout)
      (skBus (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth)
      fun r ↦ r.forms.length = tables.length ∧ OffKeccak r.claims := by
  unfold verifyBusBalanceEv
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  exact ((skel_verifyBusBalance layout).bind fun _ hr ↦ (hev _ _ _).bind fun _ _ ↦
    SkelP.ret (Q := fun r : BusResult ↦ r.forms.length = tables.length ∧ OffKeccak r.claims)
      hr).mono (by simp) fun _ h ↦ h

end

/-!
## The front phases' skeletons

The table sumcheck reads each table's evaluations, one table per form the bus left
(`skel_tableSumcheckClaims`); its claims on the `KECCAK` output columns are at the `KECCAK`
table's point, of `kLen` coordinates (`KL`). The shift sumcheck's and the Keccak reduction's
skeletons are fixed by that length (`skel_verifyShift`, `skel_verifyKeccak`), so the front
program's is fixed by the layout (`skel_frontProg`).
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier

/-- The claims on `KECCAK` virtual columns are at points of `L` coordinates. -/
def KL (L : ℕ) (claims : List Verifier.ColumnClaim) : Prop :=
  ∀ c ∈ claims, c.column ∈ keccakVirtualColumns → c.point.length = L

theorem KL.of_off {L : ℕ} {cl : List Verifier.ColumnClaim} (h : OffKeccak cl) : KL L cl :=
  fun c hc hk ↦ absurd hk (h c hc)

theorem KL.append {L : ℕ} {a b : List Verifier.ColumnClaim} (ha : KL L a) (hb : KL L b) :
    KL L (a ++ b) := fun c hc hk ↦ by
  rcases List.mem_append.mp hc with hc | hc
  · exact ha c hc hk
  · exact hb c hc hk

/-- Only the `KECCAK` table's columns are `KECCAK` virtual columns. -/
theorem table_columns_keccak : ∀ t ∈ tables, ∀ j < t.width,
    globalColumnBases.getD t.opcode 0 + j ∈ keccakVirtualColumns → t.opcode = opKeccak := by
  decide +kernel

/-- A table's opcode is its index. -/
theorem tables_opcode : ∀ i (h : i < tables.length), tables[i].opcode = i := by
  decide +kernel

theorem map_comp_isSome_some (l : List E) :
    l.map (Option.isSome ∘ some) = List.replicate l.length true := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, List.replicate_succ]

theorem map_fst_zip {α β : Type} : ∀ (a : List α) (b : List β),
    (List.zip a b).map Prod.fst = a.take b.length
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: a, y :: b => by simp [map_fst_zip a b]

/-! ### The table sumcheck -/

/-- The skeleton of a table's column `l`'s evaluation: a read if the prover sends it. -/
def skRead (t : Table) (l : ℕ) : List Op := if sent t.opcode l then [Op.read] else []

/-- The skeleton of the tables' reads. -/
def skTables (ts : List Table) : List Op := ts.flatMap fun t ↦ (List.range t.width).flatMap (skRead t)

theorem skel_mapM {β : Type} (f : β → VerifierProgram E) (sk : β → List Op)
    (hf : ∀ a, SkelP (f a) (sk a) fun _ ↦ True) :
    ∀ l : List β, SkelP (l.mapM f) (l.flatMap sk) fun r ↦ r.length = l.length
  | [] => by rw [List.mapM_nil]; exact SkelP.ret rfl
  | a :: l => by
    rw [List.mapM_cons]
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    exact ((hf a).bind fun _ _ ↦ (skel_mapM f sk hf l).bind fun r hr ↦
      SkelP.ret (Q := fun r : List E ↦ r.length = (a :: l).length) (by simp [hr])).mono
      (by simp) fun _ h ↦ h

/-- The skeleton of a table's evaluations: a read per column the prover sends. -/
theorem skel_readTableEvaluations (t : Table) (point : List E) :
    SkelP (readTableEvaluations t point) ((List.range t.width).flatMap (skRead t))
      fun evs ↦ evs.length = t.width := by
  unfold readTableEvaluations
  refine (skel_mapM _ (skRead t) (fun l ↦ ?_) _).mono rfl fun _ h ↦ by simpa using h
  unfold skRead
  split
  · exact skel_readScalar
  · exact SkelP.ret trivial

theorem skel_tableTermsClaims (cp fp pt : List E) (L : ℕ) :
    ∀ (rows : List (Table × ℕ × List Form × E)) (cursor : ℕ) (final : E)
      (claims : List Verifier.ColumnClaim), KL L claims →
      (∀ r ∈ rows, r.1 ∈ tables ∧ (r.1.opcode = opKeccak → (pt.take r.2.1).length = L)) →
      SkelP (tableTermsClaims cp fp pt rows cursor final claims) (skTables (rows.map (·.1)))
        fun r ↦ KL L r.2
  | [], _, _, claims, hc, _ => SkelP.ret hc
  | (table, height, forms, weight) :: rest, cursor, final, claims, hc, hr => by
    unfold tableTermsClaims
    simp only [VerifierProgram.bind_eq]
    obtain ⟨hmem, hk⟩ := hr _ List.mem_cons_self
    refine ((skel_readTableEvaluations table _).bind fun ev hev ↦
      skel_tableTermsClaims cp fp pt L rest _ _ _ (KL.append hc ?_)
        (fun r hr' ↦ hr r (List.mem_cons_of_mem _ hr'))).mono (by simp [skTables]) fun _ h ↦ h
    intro c hc' hcol
    obtain ⟨⟨v, col⟩, hm, rfl⟩ := List.mem_map.mp hc'
    have hcol' : col < table.width := by
      have := (List.mem_zipIdx hm).2.1
      omega
    exact hk (table_columns_keccak _ hmem _ hcol' hcol)

/-- The `KECCAK` table's point's length: its log-height, at most the sumcheck's rounds. -/
def kLen (heights : List ℕ) : ℕ := min (heights.getD opKeccak 0) (heights.foldl max 0)

/-- A fold of `max` bounds its start and every element. -/
theorem le_foldl_max : ∀ (l : List ℕ) (b : ℕ), b ≤ l.foldl max b ∧ ∀ x ∈ l, x ≤ l.foldl max b
  | [], _ => ⟨le_rfl, by simp⟩
  | a :: l, b => by
    obtain ⟨h1, h2⟩ := le_foldl_max l (max b a)
    refine ⟨(le_max_left _ _).trans h1, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_right _ _).trans h1
    · exact h2 x hx

/-- The `KECCAK` table's log-height is at most the tallest. -/
theorem kLen_eq (heights : List ℕ) : kLen heights = heights.getD opKeccak 0 := by
  refine min_eq_left ?_
  rw [List.getD_eq_getElem?_getD]
  rcases h : heights[opKeccak]? with _ | x
  · exact Nat.zero_le _
  · exact (le_foldl_max heights 0).2 x (List.mem_of_getElem? h)

/-- The skeleton of the table sumcheck. -/
def skTableSumcheck (heights : List ℕ) : List Op :=
  skSum 4 (List.replicate (heights.foldl max 0) false) ++
    skTables (tables.take (min heights.length tables.length))

theorem skel_tableSumcheckClaims (heights : List ℕ) (forms : List (List Form))
    (cp fp eqp : List E) (target : E) (hforms : forms.length = tables.length) :
    SkelP (tableSumcheckClaims heights forms cp fp eqp target) (skTableSumcheck heights)
      fun cl ↦ KL (kLen heights) cl := by
  unfold tableSumcheckClaims
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  have hk : ∀ r : List E × E, r.1.length = (List.replicate (heights.foldl max 0) (none : Option E)).length →
      SkelP ((tableTermsClaims cp fp r.1.reverse (List.zip tables (List.zip heights (List.zip forms
        (tableWeights heights eqp r.1.reverse)))) 0 0 []).bind fun x ↦
          (VerifierProgram.require (x.1 = r.2)).bind fun _ ↦ VerifierProgram.ret x.2)
        (skTables (tables.take (min heights.length tables.length)))
        fun cl ↦ KL (kLen heights) cl := by
    intro r hr
    have hrows : ∀ row ∈ List.zip tables (List.zip heights (List.zip forms
        (tableWeights heights eqp r.1.reverse))),
        row.1 ∈ tables ∧ (row.1.opcode = opKeccak → (r.1.reverse.take row.2.1).length =
          kLen heights) := by
      intro row hrow
      refine ⟨(List.of_mem_zip hrow).1, fun hop ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
      simp only [List.getElem_zip] at hop ⊢
      have hit : i < tables.length := by
        simp only [List.length_zip] at hi; omega
      rw [tables_opcode i hit] at hop
      subst hop
      have hih : opKeccak < heights.length := by simp only [List.length_zip] at hi; omega
      simp only [List.length_take, List.length_reverse, hr, List.length_replicate, kLen,
        List.getD_eq_getElem _ _ hih]
    have hsk : skTables ((List.zip tables (List.zip heights (List.zip forms
        (tableWeights heights eqp r.1.reverse)))).map Prod.fst) =
        skTables (tables.take (min heights.length tables.length)) := by
      rw [map_fst_zip]
      congr 2
      simp only [List.length_zip, EndToEnd.Complete.length_tableWeights, hforms]
      omega
    exact (((skel_tableTermsClaims cp fp _ (kLen heights) _ 0 0 [] (fun _ h ↦ by simp at h)
      hrows).mono hsk fun _ h ↦ h).bind fun r' hr' ↦ (skel_require (r'.1 = r.2)).bind fun _ _ ↦
        SkelP.ret (Q := fun cl ↦ KL (kLen heights) cl) hr').mono (by simp) fun _ h ↦ h
  exact ((skel_sumcheck 4 target _).bind fun r hr ↦ hk r hr).mono
    (by simp [skTableSumcheck, List.map_replicate]) fun _ h ↦ h

/-- The skeleton of the table phase. -/
def skTablePhase (heights : List ℕ) : List Op :=
  skGrind (grindingBits ((tables.map Table.nConstraints).sum + nTrees - 1)) ++ [Op.sample] ++
    skTableSumcheck heights

theorem skel_tablePhaseClaims (layout : Verifier.Layout) (bus : BusResult)
    (hbus : bus.forms.length = tables.length ∧ OffKeccak bus.claims) :
    SkelP (tablePhaseClaims layout bus) (skTablePhase layout.tableLogHeights)
      fun cl ↦ KL (kLen layout.tableLogHeights) cl := by
  unfold tablePhaseClaims
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  exact ((skel_grindProofOfWork _).bind fun _ _ ↦ skel_sampleChallenge.bind fun _ _ ↦
    (skel_tableSumcheckClaims _ _ _ _ _ _ hbus.1).bind fun cl hcl ↦
      SkelP.ret (Q := fun cl ↦ KL (kLen layout.tableLogHeights) cl)
        (KL.append (KL.of_off hbus.2) hcl)).mono (by simp [skTablePhase, List.append_assoc])
    fun _ h ↦ h

/-! ### The public input -/

theorem skel_publicInputPhase (layout : Verifier.Layout) (publicInput : Digest256) :
    SkelP (publicInputPhase layout publicInput) [.sample] OffKeccak := by
  rw [publicInputPhase_eq]
  refine (skel_sampleChallenge.bind fun c _ ↦ (skel_liftOption _).mono rfl fun cl hcl ↦ ?_).mono
    rfl fun _ h ↦ h
  rw [publicClaimsOf_spec hcl]
  obtain ⟨h0, h1, -, -⟩ := bus_columns_off
  intro c hc
  simp only [publicClaims, List.zipWith_cons_cons, List.zipWith_nil_left, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact h0
  · exact h1

/-! ### The Keccak reduction -/

/-- The skeleton of a Keccak layer at a point of `P` coordinates. -/
def skLayer (P : ℕ) : List Op :=
  List.replicate productBits Op.read ++ skGrind (grindingBits (productBits - 1)) ++ [Op.sample] ++
    skSum 3 (List.replicate P true) ++ skSum 4 (List.replicate keccakLocalBits false) ++
    List.replicate 3 Op.read ++ skGrind (grindingBits 2) ++ [Op.sample]

theorem skel_verifyKeccakLayer (logSteps step : ℕ) (claim : KeccakClaim) :
    SkelP (verifyKeccakLayer logSteps step claim) (skLayer claim.point.length)
      fun c ↦ c.point.length = claim.point.length := by
  unfold verifyKeccakLayer
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  exact ((skel_readScalars _).bind fun _ _ ↦ (skel_require _).bind fun _ _ ↦
    (skel_grindProofOfWork _).bind fun _ _ ↦ skel_sampleChallenge.bind fun _ _ ↦
    (skel_sumcheck 3 _ (claim.point.map some)).bind fun r hr ↦ (skel_sumcheck 4 _ _).bind
      fun r' _ ↦ (skel_readScalars 3).bind fun _ _ ↦ (skel_require _).bind fun _ _ ↦
    (skel_grindProofOfWork _).bind fun _ _ ↦ skel_sampleChallenge.bind fun _ _ ↦
    SkelP.ret (Q := fun c : KeccakClaim ↦ c.point.length = claim.point.length)
      (by simpa using hr)).mono
    (by simp [skLayer, map_comp_isSome_some, List.append_assoc]) fun _ h ↦ h

theorem skel_keccakLayers (logSteps : ℕ) : ∀ (steps : List ℕ) (claim : KeccakClaim),
    SkelP (keccakLayers logSteps steps claim) (steps.flatMap fun _ ↦ skLayer claim.point.length)
      fun c ↦ c.point.length = claim.point.length
  | [], claim => SkelP.ret rfl
  | step :: steps, claim => by
    unfold keccakLayers
    simp only [VerifierProgram.bind_eq]
    exact ((skel_verifyKeccakLayer logSteps step claim).bind fun c hc ↦
      ((skel_keccakLayers logSteps steps c).mono (by rw [hc]) fun _ h ↦ h.trans hc)).mono
      (by simp) fun _ h ↦ h

/-- The skeleton of the Keccak reduction at an instance point of `L` coordinates, the `KECCAK`
table's log-height. -/
def skReduction (L : ℕ) : List Op :=
  skGrind (grindingBits keccakSegmentBits) ++ List.replicate keccakSegmentBits Op.sample ++
    [Op.read] ++ (List.range keccakDepth).flatMap (fun _ ↦ skLayer (L - 4 + keccakSegmentBits)) ++
    skGrind (grindingBits 2) ++ [Op.sample] ++
    skSum 3 (List.replicate (L + qkeccakSlotBits) false) ++ List.replicate kBits Op.read

theorem skel_verifyKeccak (inst : List E) (output inputs : List E × E) :
    SkelP (verifyKeccak inst.length inst output inputs) (skReduction inst.length)
      fun _ ↦ True := by
  unfold verifyKeccak
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  exact ((skel_grindProofOfWork _).bind fun _ _ ↦ (skel_sampleChallenges _).bind fun seg hseg ↦
    skel_readScalar.bind fun _ _ ↦
    ((skel_keccakLayers inst.length (List.range keccakDepth) _).mono
      (sk' := (List.range keccakDepth).flatMap fun _ ↦ skLayer (inst.length - 4 + keccakSegmentBits))
      (by simp [keccakFirstClaim, hseg]) fun _ h ↦ h).bind fun claim _ ↦
    (skel_grindProofOfWork _).bind fun _ _ ↦ skel_sampleChallenge.bind fun _ _ ↦
    (skel_sumcheck 3 _ _).bind fun _ _ ↦ (skel_readScalars kBits).bind fun _ _ ↦
    (skel_require _).bind fun _ _ ↦
    SkelP.ret (Q := fun _ : List E × List E ↦ True) trivial).mono
    (by simp only [skReduction, List.append_assoc, List.cons_append,
      List.nil_append, List.append_nil, List.map_replicate, Option.isSome_none]) fun _ h ↦ h

/-- The skeleton of the shift sumcheck at a point of `L` coordinates. -/
def skShift (L : ℕ) : List Op :=
  List.replicate shiftWordBits Op.sample ++ skSum 3 (List.replicate L false) ++ [Op.read]

theorem skel_verifyShift (tau out input prev : List E) :
    SkelP (verifyShift tau out input prev) (skShift tau.length)
      fun r ↦ r.1.length = tau.length := by
  unfold verifyShift
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  exact ((skel_sampleChallenges _).bind fun _ _ ↦ (skel_sumcheck 3 _ _).bind fun r hr ↦
    skel_readScalar.bind fun _ _ ↦
    SkelP.ret (Q := fun r : List E × (List E × E) × (List E × E) ↦ r.1.length = tau.length)
      (by simpa using hr)).mono
    (by simp only [skShift, List.append_assoc, List.map_replicate, Option.isSome_none,
      List.append_nil]) fun _ h ↦ h

/-- The skeleton of the Keccak phase at the `KECCAK` table's point of `L` coordinates: the shift
sumcheck, then the Keccak reduction at its point. -/
def skKeccak (L : ℕ) : List Op := skShift L ++ skReduction L

theorem skel_keccakPhaseClaims (layout : Verifier.Layout) (claims : List Verifier.ColumnClaim)
    {L : ℕ} (hc : KL L claims) (hL : layout.tableLogHeights.getD opKeccak 0 = L) :
    SkelP (keccakPhaseClaims layout claims) (skKeccak L) fun _ ↦ True := by
  unfold keccakPhaseClaims
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  exact ((skel_require _).bind fun _ hreq ↦
    have hlen : ((claims.filter fun c ↦ decide (c.column ∈ keccakVirtualColumns)).headD
        default).point.length = L := by
      obtain ⟨hmap, -⟩ := hreq
      rcases hl : claims.filter (fun c ↦ decide (c.column ∈ keccakVirtualColumns)) with
        _ | ⟨c, rest⟩
      · rw [hl] at hmap
        exact absurd hmap (by decide +kernel)
      · have hcm : c ∈ claims.filter (fun c ↦ decide (c.column ∈ keccakVirtualColumns)) := by
          rw [hl]; exact List.mem_cons_self
        obtain ⟨hcm, hck⟩ := List.mem_filter.mp hcm
        rw [hl, List.headD_cons]
        exact hc c hcm (of_decide_eq_true hck)
    ((skel_verifyShift _ _ _ _).mono (sk' := skShift L) (by rw [hlen])
      (Q' := fun r : List E × (List E × E) × (List E × E) ↦ r.1.length = L)
      fun _ h ↦ h.trans hlen).bind fun sh hsh ↦
    (show SkelP (verifyKeccak (layout.tableLogHeights.getD opKeccak 0) sh.1 sh.2.1 sh.2.2)
        (skReduction L) fun _ ↦ True by
      rw [hL, ← hsh]; exact skel_verifyKeccak sh.1 _ _).bind fun _ _ ↦
    SkelP.ret (Q := fun _ : List Verifier.ColumnClaim × List E × List E ↦ True) trivial).mono
    (by simp [skKeccak]) fun _ h ↦ h

/-! ### Around the front -/

/-- The skeleton of the out-of-domain sample. -/
def skOod (stackLog : ℕ) : List Op :=
  skGrind Whir.oodGrindingBits ++ List.replicate stackLog Op.sample ++ [Op.read]

theorem skel_readOod (stackLog : ℕ) : SkelP (readOod stackLog) (skOod stackLog) fun _ ↦ True := by
  unfold readOod
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  exact ((skel_grindProofOfWork _).bind fun _ _ ↦ (skel_sampleChallenges _).bind fun _ _ ↦
    skel_readScalar.bind fun _ _ ↦ SkelP.ret (Q := fun _ : StackClaim ↦ True) trivial).mono
    (by simp [skOod]) fun _ h ↦ h

/-- The skeleton of ring switching. -/
def skRing : List Op := skGrind Whir.batchGrindingBits ++ List.replicate (2 * ringMapWidth) Op.sample

theorem skel_ringSwitch (point s : List E) : SkelP (ringSwitch point s) skRing fun _ ↦ True := by
  rw [ringSwitch_eq]
  exact ((skel_grindProofOfWork _).bind fun _ _ ↦ (skel_sampleChallenges _).bind fun _ _ ↦
    (skel_liftOption _).weaken).mono (by simp [skRing]) fun _ h ↦ h

/-- The skeleton of the front phases. -/
def skFront (layout : Verifier.Layout) : List Op :=
  skBus (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth ++
    skTablePhase layout.tableLogHeights ++ [Op.sample] ++ skKeccak (kLen layout.tableLogHeights)

/-- **The front phases' skeleton**, fixed by the layout. -/
theorem skel_frontProg (ev : List K → List E → E → VerifierProgram Unit)
    (hev : ∀ w p v, SkelP (ev w p v) [] fun _ ↦ True) (layout : Verifier.Layout)
    (pd : Digest256) : SkelP (frontProg ev layout pd) (skFront layout) fun _ ↦ True := by
  unfold frontProg
  simp only [VerifierProgram.bind_eq]
  exact ((skel_verifyBusBalanceEv ev hev layout).bind fun bus hbus ↦
    (skel_tablePhaseClaims layout bus hbus).bind fun cl hcl ↦
    (skel_publicInputPhase layout pd).bind fun pc hpc ↦
    skel_keccakPhaseClaims layout _ (KL.append hcl (KL.of_off hpc))
      (kLen_eq layout.tableLogHeights).symm).mono
    (by simp [skFront, List.append_assoc]) fun _ h ↦ h

end

/-!
## The opening's skeleton

A fold round reads four scalars, grinds and samples two challenges; a level with a next one
commits the next one's word, reads its high part, samples the out-of-domain point and the query
positions and opens them, at the positions those samples give (`SkelAt.queries`); the final
level, cut, reads the final polynomial. With the folds made before a level (`s.alphas.length`) and
its index, the ladder fixes all of it, whatever the final step (`skel_whirLevelsGF_with`,
`skel_whirLevelsGF`), so the cut opening's skeleton is fixed by the stack's size and the rate
(`skel_verifyStackedOpeningCut`), and the cut verifier's body's by the layout and the rate
(`skel_veBodyCut`).
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound

/-- The skeleton of a fold round. -/
def skFoldRound : List Op :=
  List.replicate 4 Op.read ++ skGrind Whir.foldGrindingBits ++ [Op.sample, Op.sample]

/-- The skeleton of `n` fold rounds. -/
def skFoldRounds : ℕ → List Op
  | 0 => []
  | n + 1 => skFoldRound ++ skFoldRounds n

theorem skel_foldRound (s : WhirState) :
    SkelP (foldRound s) skFoldRound fun r ↦ r.1.alphas.length = s.alphas.length + 1 := by
  unfold foldRound
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  exact (skel_readScalar.bind fun _ _ ↦ skel_readScalar.bind fun _ _ ↦ skel_readScalar.bind
    fun _ _ ↦ skel_readScalar.bind fun _ _ ↦ (skel_grindProofOfWork _).bind fun _ _ ↦
    skel_sampleChallenge.bind fun _ _ ↦ skel_sampleChallenge.bind fun _ _ ↦
    SkelP.ret (Q := fun r : WhirState × FoldRound ↦ r.1.alphas.length = s.alphas.length + 1)
      (by simp)).mono (by simp [skFoldRound]) fun _ h ↦ h

theorem skel_foldRounds : ∀ (n : ℕ) (s : WhirState),
    SkelP (foldRounds n s) (skFoldRounds n) fun r ↦ r.1.alphas.length = s.alphas.length + n
  | 0, s => SkelP.ret rfl
  | n + 1, s => by
    unfold foldRounds
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    exact ((skel_foldRound s).bind fun r hr ↦ (skel_foldRounds n r.1).bind fun r' hr' ↦
      SkelP.ret (Q := fun r : WhirState × List FoldRound ↦
        r.1.alphas.length = s.alphas.length + (n + 1))
        (by show r'.1.alphas.length = s.alphas.length + (n + 1); omega)).mono
      (by simp [skFoldRounds]) fun _ h ↦ h

/-- The skeleton of level `index` with a next one, after its folds, `A` the folds made: its
opening is of commitment `index`, at the positions its own samples give. -/
def skMidTail (logN index A : ℕ) (level next : Whir.Level) : List Op :=
  [Op.commit (logN - A - next.fold + next.logInvRate) (2 * 2 ^ next.fold) (2 * 2 ^ next.fold)] ++
    List.replicate level.fold Op.read ++ skGrind Whir.oodGrindingBits ++
    List.replicate (logN - A) Op.sample ++ [Op.read] ++ skGrind Whir.queryGrindingBits ++
    List.replicate (sqSamples (logN - A + level.logInvRate) level.queries level.queries) Op.sample ++
    [Op.sample, Op.query index (logN - A + level.logInvRate) level.queries]

theorem skel_midTailPre (logN index : ℕ) (level next : Whir.Level) (s : WhirState)
    (rounds : List FoldRound) :
    SkelP (midTailPre logN index level next s rounds)
      (skMidTail logN index s.alphas.length level next) fun p ↦ p.2.alphas = s.alphas := by
  unfold midTailPre midTailC
  simp only [VerifierProgram.bind_eq]
  refine ⟨?_, fun a ha ↦ ?_⟩
  · -- The query's proof of work empties the context, whatever it was.
    exact (Skel.bind (skel_readCommitment _ _ _).1 fun _ _ ↦ Skel.bind (skel_readScalars _).1
      fun _ _ ↦ Skel.bind (skel_grindProofOfWork _).1 fun _ _ ↦
      Skel.bind (skel_sampleChallenges _).1 fun _ _ ↦ Skel.bind skel_readScalar.1 fun _ _ _ ↦
      SkelAt.grindProofOfWork_bind (by decide)
        (SkelAt.queries _ _ _ fun _ _ _ ↦ SkelAt.ret [] _)).mono
      (by simp [skMidTail, List.append_assoc])
  · iterate 9 obtain ⟨_, -, ha⟩ := VerifierProgram.returns_bind ha
    rw [VerifierProgram.returns_ret ha]
    rfl

/-- The skeleton of the levels from level `index`, cut, `A` the folds made before them. -/
def skLevels (logN : ℕ) : ℕ → ℕ → List Whir.Level → List Op
  | _, _, [] => []
  | _, A, [level] => skFoldRounds level.fold ++
      List.replicate (2 ^ (logN - (A + level.fold)) + level.fold) Op.read
  | index, A, level :: next :: rest => skFoldRounds level.fold ++
      skMidTail logN index (A + level.fold) level next ++
      skLevels logN (index + 1) (A + level.fold) (next :: rest)

/-- The skeleton of the levels from level `index`, the final step's `skFin index A level` after
its folds. -/
def skLevelsWith (logN : ℕ) (skFin : ℕ → ℕ → Whir.Level → List Op) :
    ℕ → ℕ → List Whir.Level → List Op
  | _, _, [] => []
  | index, A, [level] => skFoldRounds level.fold ++ skFin index (A + level.fold) level
  | index, A, level :: next :: rest => skFoldRounds level.fold ++
      skMidTail logN index (A + level.fold) level next ++
      skLevelsWith logN skFin (index + 1) (A + level.fold) (next :: rest)

theorem skLevels_eq (logN : ℕ) : ∀ (index A : ℕ) (levels : List Whir.Level),
    skLevels logN index A levels = skLevelsWith logN
      (fun _ A level ↦ List.replicate (2 ^ (logN - A) + level.fold) .read) index A levels
  | _, _, [] => rfl
  | _, _, [_] => rfl
  | index, A, level :: next :: rest => by
    rw [skLevels, skLevelsWith, skLevels_eq logN (index + 1) (A + level.fold) (next :: rest)]

/-- **The levels' skeleton**, the final step's given. -/
theorem skel_whirLevelsGF_with (logN : ℕ)
    (fin : ℕ → Whir.Level → WhirState → List FoldRound → VerifierProgram WhirTrace)
    (skFin : ℕ → ℕ → Whir.Level → List Op)
    (hfin : ∀ index level s rounds,
      SkelP (fin index level s rounds) (skFin index s.alphas.length level) fun _ ↦ True) :
    ∀ (index : ℕ) (levels : List Whir.Level) (s : WhirState),
      SkelP (whirLevelsGF logN fin index levels s)
        (skLevelsWith logN skFin index s.alphas.length levels) fun _ ↦ True
  | _, [], _ => SkelP.fail _ _
  | index, [level], s => by
    simp only [whirLevelsGF, VerifierProgram.bind_eq]
    exact ((skel_foldRounds level.fold s).bind fun r hr ↦
      (hfin index level r.1 r.2).mono (sk' := skFin index (s.alphas.length + level.fold) level)
        (by rw [hr]) fun _ h ↦ h).mono (by simp [skLevelsWith]) fun _ h ↦ h
  | index, level :: next :: rest, s => by
    simp only [whirLevelsGF, VerifierProgram.bind_eq]
    rw [show (fun r : WhirState × List FoldRound ↦ midTailC logN index level next (fun high s' ↦
        (whirLevelsGF logN fin (index + 1) (next :: rest) s').bind fun tr ↦
          VerifierProgram.ret (WhirTrace.mid r.2 high tr)) r.1 r.2) =
        fun r ↦ (midTailPre logN index level next r.1 r.2).bind fun p ↦
          (whirLevelsGF logN fin (index + 1) (next :: rest) p.2).bind fun tr ↦
            VerifierProgram.ret (WhirTrace.mid r.2 p.1 tr) from
      funext fun r ↦ midTailC_eq_pre _ _ _ _ _ _ _]
    exact ((skel_foldRounds level.fold s).bind fun r hr ↦
      ((skel_midTailPre logN index level next r.1 r.2).mono
        (sk' := skMidTail logN index (s.alphas.length + level.fold) level next) (by rw [hr])
        fun _ h ↦ h).bind fun p hp ↦
      ((skel_whirLevelsGF_with logN fin skFin hfin (index + 1) (next :: rest) p.2).mono
        (sk' := skLevelsWith logN skFin (index + 1) (s.alphas.length + level.fold) (next :: rest))
        (by rw [hp, hr]) fun _ h ↦ h).bind fun _ _ ↦
      SkelP.ret (Q := fun _ : WhirTrace ↦ True) trivial).mono
      (by simp [skLevelsWith, List.append_assoc]) fun _ h ↦ h

theorem skel_finCut (logN index : ℕ) (level : Whir.Level) (s : WhirState)
    (rounds : List FoldRound) :
    SkelP (finCut logN index level s rounds)
      (List.replicate (2 ^ (logN - s.alphas.length) + level.fold) .read) fun _ ↦ True := by
  unfold finCut
  simp only [VerifierProgram.bind_eq]
  exact ((skel_readScalars _).bind fun _ _ ↦
    SkelP.ret (Q := fun _ : WhirTrace ↦ True) trivial).mono (List.append_nil _) fun _ _ ↦ trivial

theorem skel_whirLevelsGF (logN : ℕ) (index : ℕ) (levels : List Whir.Level) (s : WhirState) :
    SkelP (whirLevelsGF logN (finCut logN) index levels s)
      (skLevels logN index s.alphas.length levels) fun _ ↦ True :=
  (skel_whirLevelsGF_with logN (finCut logN) _ (skel_finCut logN) index levels s).mono
    (skLevels_eq logN index _ levels).symm fun _ h ↦ h

/-- The skeleton of the cut opening at the stack's size and the rate. -/
def skWhir (logN logInvRate : ℕ) : List Op :=
  match Whir.ladder logN logInvRate with
  | some config => skLevels logN 0 0 config
  | none => []

theorem skel_verifyStackedOpeningCut (stackLog logInvRate : ℕ) (claims : List StackClaim) :
    SkelP (verifyStackedOpeningCut stackLog logInvRate claims)
      ([.sample] ++ skWhir stackLog logInvRate) fun _ ↦ True := by
  unfold verifyStackedOpeningCut verifyWhirCut
  simp only [VerifierProgram.bind_eq]
  exact ((skel_require _).bind fun _ _ ↦ skel_sampleChallenge.bind fun _ _ ↦
    (skel_liftOption _).bind fun config hc ↦
      (skel_whirLevelsGF stackLog 0 config ⟨_, [], []⟩).mono (sk' := skWhir stackLog logInvRate)
        (by rw [skWhir, hc]; rfl) fun _ h ↦ h).mono (by simp) fun _ h ↦ h

/-- The skeleton of the stack's commitment, of which the proof carries `lanes` words a leaf. -/
def skCommitStack (logN logInvRate lanes : ℕ) : List Op :=
  match Whir.ladder logN logInvRate with
  | some (level :: _) => [Op.commit (levelHeight logN level) (2 ^ level.fold) lanes]
  | _ => []

theorem skel_commitStack (logN logInvRate lanes : ℕ) :
    SkelP (commitStack logN logInvRate lanes) (skCommitStack logN logInvRate lanes)
      fun _ ↦ True := by
  unfold commitStack
  simp only [VerifierProgram.bind_eq]
  exact ((skel_liftOption _).bind fun config hc ↦ (by
    rcases config with _ | ⟨level, rest⟩
    · exact SkelP.fail (skCommitStack logN logInvRate lanes) _
    · exact (skel_readCommitment _ _ _).mono (sk' := skCommitStack logN logInvRate lanes)
        (by rw [skCommitStack, hc]) fun _ h ↦ h)).mono (by simp) fun _ h ↦ h

/-- The skeleton of the cut verifier's body at a layout and a rate. -/
def skBody (layout : Verifier.Layout) (ρ : ℕ) : List Op :=
  skCommitStack layout.stackLog ρ layout.stackLanes ++ skOod layout.stackLog ++ skFront layout ++
    skRing ++ ([Op.sample] ++ skWhir layout.stackLog ρ)

/-- **The cut verifier's body's skeleton**, fixed by the layout and the rate. -/
theorem skel_veBodyCut (pd : Digest256) (layout : Verifier.Layout) (ρ : ℕ) :
    SkelP (veBodyCut computedBytecodeValue pd layout ρ) (skBody layout ρ) fun _ ↦ True := by
  unfold veBodyCut
  simp only [VerifierProgram.bind_eq]
  exact ((skel_commitStack _ _ _).bind fun _ _ ↦ (skel_readOod _).bind fun _ _ ↦
    (skel_frontProg _ skel_computedBytecodeValue layout pd).bind fun r _ ↦
    (skel_ringSwitch _ _).bind fun y _ ↦
    skel_verifyStackedOpeningCut _ _ _).mono (by simp [skBody, List.append_assoc]) fun _ h ↦ h

/-- The skeleton of the announced sizes. -/
def skSizes : List Op := List.replicate (2 + tables.length) Op.read

theorem skel_readAnnouncedSizes (bytecode : List K) :
    SkelP (readAnnouncedSizes bytecode) skSizes fun _ ↦ True := by
  unfold readAnnouncedSizes
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  exact ((skel_readScalars _).bind fun _ _ ↦ (skel_require _).bind fun _ _ ↦
    (skel_require _).bind fun _ _ ↦ (skel_liftOption _).bind fun _ _ ↦
    (skel_require _).bind fun _ _ ↦
    SkelP.ret (Q := fun _ : Verifier.Layout × ℕ ↦ True) trivial).mono (by simp [skSizes])
    fun _ h ↦ h

end

/-!
## Decoders

`DecP p g d`: on every history `h` along which `p` returns `a`, `d h = some (g a)`: the decoder `d`
reads the projection `g` of the value off the history. Sequencing splits the history at the first
part's skeleton (`DecP.bind`), or drops the first part where the second part's projection does not
depend on its value (`DecP.drop`). The cut opening's trace is read off its history
(`dec_whirLevelsGF`): each fold round's two challenges, each level's high part, the final
polynomial; the running claims, the verifier's arithmetic, are never computed.
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound

/-- **`d` reads the projection `g` of `p`'s value** off every history `p` returns on. -/
def DecP {α γ : Type} (p : VerifierProgram α) (g : α → γ) (d : List Ev → Option γ) : Prop :=
  ∀ h a, p.after h = some (.ret a) → d h = some (g a)

namespace DecP

variable {α β γ δ : Type}

theorem ret (a : α) (g : α → γ) : DecP (.ret a) g fun _ ↦ some (g a) := by
  intro h b hb
  rcases h with _ | ⟨e, h⟩
  · simp only [VerifierProgram.after, Option.some.injEq, VerifierProgram.ret.injEq] at hb
    rw [hb]
  · simp [VerifierProgram.after] at hb

/-- Sequencing, the history split at the first part's skeleton. -/
theorem bind {p : VerifierProgram α} {f : α → VerifierProgram β} {sk : List Op} {Q : α → Prop}
    {g₁ : α → γ} {g₂ : β → δ} {d₁ : List Ev → Option γ} {d₂ : γ → List Ev → Option δ}
    (hs : SkelP p sk Q) (hp : DecP p g₁ d₁) (hf : ∀ a, Q a → DecP (f a) g₂ (d₂ (g₁ a))) :
    DecP (p.bind f) g₂ fun h ↦ (d₁ (h.take sk.length)).bind fun x ↦ d₂ x (h.drop sk.length) := by
  intro h b hb
  obtain ⟨a, h₁, h₂, rfl, ha, hfa⟩ := after_bind_ret hb
  have hl : h₁.length = sk.length := hs.1.length ha
  dsimp only
  rw [List.take_left' hl, List.drop_left' hl, hp h₁ a ha, Option.bind_some]
  exact hf a (hs.2 a (returns_of_after ha)) h₂ b hfa

/-- Sequencing, the second part's projection read without the first's value. -/
theorem drop {p : VerifierProgram α} {f : α → VerifierProgram β} {sk : List Op} {Q : α → Prop}
    {g : β → δ} {d : List Ev → Option δ} (hs : SkelP p sk Q) (hf : ∀ a, Q a → DecP (f a) g d) :
    DecP (p.bind f) g fun h ↦ d (h.drop sk.length) := by
  intro h b hb
  obtain ⟨a, h₁, h₂, rfl, ha, hfa⟩ := after_bind_ret hb
  have hl : h₁.length = sk.length := hs.1.length ha
  dsimp only
  rw [List.drop_left' hl]
  exact hf a (hs.2 a (returns_of_after ha)) h₂ b hfa

theorem ret' (a : α) (g : α → γ) (c : γ) (h : g a = c) : DecP (.ret a) g fun _ ↦ some c :=
  h ▸ ret a g

/-- A projection every returned value has is read off no history. -/
theorem of_returns {p : VerifierProgram α} {g : α → γ} {c : γ}
    (h : ∀ a, VerifierProgram.Returns p a → g a = c) : DecP p g fun _ ↦ some c :=
  fun _ a ha ↦ by rw [h a (returns_of_after ha)]

theorem congr {p : VerifierProgram α} {g : α → γ} {d d' : List Ev → Option γ} (hp : DecP p g d)
    (e : ∀ h, d h = d' h) : DecP p g d' := fun h a ha ↦ (e h).symm.trans (hp h a ha)

end DecP

/-! ### Leaves -/

/-- The scalar a read event carries. -/
def Ev.readVal : Ev → Option E
  | .read x => some x
  | _ => none

/-- The challenge a sample event carries. -/
def Ev.sampleVal : Ev → Option E
  | .sample c => some c
  | _ => none

theorem dec_readScalars : ∀ n, DecP (VerifierProgram.readScalars n) id fun h ↦ h.mapM Ev.readVal
  | 0 => fun h a ha ↦ by
    rcases h with _ | ⟨e, h⟩
    · simp only [VerifierProgram.readScalars, VerifierProgram.after, Option.some.injEq,
        VerifierProgram.ret.injEq] at ha
      rw [← ha]; rfl
    · simp [VerifierProgram.readScalars, VerifierProgram.after] at ha
  | n + 1 => by
    unfold VerifierProgram.readScalars
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    intro h a ha
    rcases h with _ | ⟨e, h⟩
    · simp [VerifierProgram.readScalar, VerifierProgram.bind, VerifierProgram.after] at ha
    · cases e <;> simp only [VerifierProgram.readScalar, VerifierProgram.bind,
        VerifierProgram.after, reduceCtorEq] at ha
      rename_i x
      obtain ⟨xs, h₁, h₂, rfl, hxs, hret⟩ := after_bind_ret ha
      obtain ⟨rfl, rfl⟩ := after_ret_eq hret
      rw [List.append_nil]
      have := dec_readScalars n h₁ xs hxs
      simp only [id] at this
      simp only [List.mapM_cons, Ev.readVal, this, id]
      rfl

theorem dec_sampleChallenge : DecP VerifierProgram.sampleChallenge id fun h ↦
    h.head?.bind Ev.sampleVal := fun h a ha ↦ by
  rcases h with _ | ⟨e, h⟩
  · simp [VerifierProgram.sampleChallenge, VerifierProgram.after] at ha
  · cases e <;> simp only [VerifierProgram.sampleChallenge, VerifierProgram.after,
      reduceCtorEq] at ha
    rename_i c
    obtain ⟨rfl, rfl⟩ := after_ret_eq ha
    rfl

/-! ### The opening's trace -/

/-- A fold round's challenges, read off its history: after its reads and its proof of work. -/
def decRound (h : List Ev) : Option FoldRound :=
  let h' := h.drop (4 + (skGrind Whir.foldGrindingBits).length)
  (h'.head?.bind Ev.sampleVal).bind fun alpha ↦
    ((h'.drop 1).head?.bind Ev.sampleVal).map fun beta ↦ ⟨alpha, beta⟩

theorem head?_take_one (h : List Ev) : (h.take 1).head? = h.head? := by
  rcases h with _ | ⟨e, t⟩ <;> rfl

/-- A sample then a return: the projection of the value at the sample's challenge. -/
theorem dec_sample_ret {β γ : Type} (k : E → β) (g : β → γ) :
    DecP (VerifierProgram.sampleChallenge.bind fun c ↦ VerifierProgram.ret (k c)) g
      fun h ↦ (h.head?.bind Ev.sampleVal).map fun c ↦ g (k c) := by
  refine DecP.congr (DecP.bind skel_sampleChallenge dec_sampleChallenge
    (d₂ := fun c _ ↦ some (g (k c))) fun c _ ↦ DecP.ret (k c) g) fun h ↦ ?_
  simp only [List.length_singleton, head?_take_one]
  rcases h.head?.bind Ev.sampleVal <;> rfl

theorem dec_foldRound (s : WhirState) : DecP (foldRound s) Prod.snd decRound := by
  unfold foldRound decRound
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  refine DecP.congr (DecP.drop skel_readScalar fun _ _ ↦ DecP.drop skel_readScalar fun _ _ ↦
    DecP.drop skel_readScalar fun _ _ ↦ DecP.drop skel_readScalar fun _ _ ↦
    DecP.drop (skel_grindProofOfWork _) fun _ _ ↦
    DecP.bind skel_sampleChallenge dec_sampleChallenge
      (d₂ := fun alpha h ↦ (h.head?.bind Ev.sampleVal).map fun beta ↦ (⟨alpha, beta⟩ : FoldRound))
      fun alpha _ ↦ dec_sample_ret _ Prod.snd) fun h ↦ ?_
  simp only [List.length_singleton, head?_take_one, List.drop_drop]

/-- The fold rounds read off a fold-rounds history. -/
def decRounds : ℕ → List Ev → Option (List FoldRound)
  | 0, _ => some []
  | n + 1, h => (decRound (h.take skFoldRound.length)).bind fun r ↦
      (decRounds n ((h.drop skFoldRound.length).take (skFoldRounds n).length)).map fun rs ↦ r :: rs

theorem dec_foldRounds : ∀ (n : ℕ) (s : WhirState),
    DecP (foldRounds n s) Prod.snd (decRounds n)
  | 0, s => DecP.ret _ _
  | n + 1, s => by
    unfold foldRounds
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    refine DecP.congr (DecP.bind (skel_foldRound s) (dec_foldRound s)
      (d₂ := fun r h ↦ (decRounds n (h.take (skFoldRounds n).length)).map fun rs ↦ r :: rs)
      fun r _ ↦ DecP.congr (DecP.bind (skel_foldRounds n r.1) (dec_foldRounds n r.1)
        (d₂ := fun rs _ ↦ some (r.2 :: rs)) fun r' _ ↦ DecP.ret _ Prod.snd) fun h ↦ ?_) fun h ↦ ?_
    · rcases decRounds n (h.take (skFoldRounds n).length) <;> rfl
    · rfl

theorem dec_liftOption {α : Type} (o : Option α) : DecP (Verifier.liftOption o) id fun _ ↦ o := by
  intro h a ha
  cases o with
  | none =>
    exfalso
    rcases h with _ | ⟨e, h⟩ <;> simp [Verifier.liftOption, VerifierProgram.after] at ha
  | some b =>
    have hb : (VerifierProgram.ret b : VerifierProgram α).after h = some (.ret a) := ha
    obtain ⟨-, rfl⟩ := after_ret_eq hb
    rfl

/-- A level's high part read off its rest's history: after the commitment. -/
def decHigh (fold : ℕ) (h : List Ev) : Option (List E) :=
  ((h.drop 1).take fold).mapM Ev.readVal

theorem dec_midTailPre (logN index : ℕ) (level next : Whir.Level) (s : WhirState)
    (rounds : List FoldRound) :
    DecP (midTailPre logN index level next s rounds) Prod.fst (decHigh level.fold) := by
  unfold midTailPre midTailC decHigh
  simp only [VerifierProgram.bind_eq]
  refine DecP.congr (DecP.drop (skel_readCommitment _ _ _) fun _ _ ↦
    DecP.bind (skel_readScalars _) (dec_readScalars _) (d₂ := fun high _ ↦ some high)
      fun high _ ↦ DecP.of_returns fun a ha ↦ ?_) fun h ↦ ?_
  · iterate 7 obtain ⟨_, -, ha⟩ := VerifierProgram.returns_bind ha
    rw [VerifierProgram.returns_ret ha]
    rfl
  · simp only [List.length_singleton, List.length_replicate]
    rcases ((h.drop 1).take level.fold).mapM Ev.readVal <;> rfl

theorem dec_finCut (logN index : ℕ) (level : Whir.Level) (s : WhirState)
    (rounds : List FoldRound) :
    DecP (finCut logN index level s rounds) id fun h ↦
      ((h.take (2 ^ (logN - s.alphas.length) + level.fold)).mapM Ev.readVal).map
        (WhirTrace.final rounds) := by
  unfold finCut
  simp only [VerifierProgram.bind_eq]
  refine DecP.congr (DecP.bind (skel_readScalars _) (dec_readScalars _)
    (d₂ := fun folded _ ↦ some (WhirTrace.final rounds folded)) fun _ _ ↦ DecP.ret _ id)
    fun h ↦ ?_
  simp only [List.length_replicate]
  rcases (h.take (2 ^ (logN - s.alphas.length) + level.fold)).mapM Ev.readVal <;> rfl

/-- **The cut levels' trace read off their history**, from level `index`, `A` the folds made
before them. -/
def decLevels (logN : ℕ) : ℕ → ℕ → List Whir.Level → List Ev → Option WhirTrace
  | _, _, [], _ => none
  | _, A, [level], h =>
    (decRounds level.fold (h.take (skFoldRounds level.fold).length)).bind fun rounds ↦
      (((h.drop (skFoldRounds level.fold).length).take
        (2 ^ (logN - (A + level.fold)) + level.fold)).mapM Ev.readVal).map (WhirTrace.final rounds)
  | index, A, level :: next :: rest, h =>
    (decRounds level.fold (h.take (skFoldRounds level.fold).length)).bind fun rounds ↦
      let h' := h.drop (skFoldRounds level.fold).length
      let Lm := (skMidTail logN index (A + level.fold) level next).length
      (decHigh level.fold (h'.take Lm)).bind fun high ↦
        (decLevels logN (index + 1) (A + level.fold) (next :: rest) ((h'.drop Lm).take
          (skLevels logN (index + 1) (A + level.fold) (next :: rest)).length)).map fun tr ↦
          WhirTrace.mid rounds high tr

theorem dec_whirLevelsGF (logN : ℕ) : ∀ (index : ℕ) (levels : List Whir.Level) (s : WhirState)
    (A : ℕ), s.alphas.length = A →
    DecP (whirLevelsGF logN (finCut logN) index levels s) id (decLevels logN index A levels)
  | _, [], _, _, _ => fun h a ha ↦ by
    rcases h with _ | ⟨e, h⟩ <;> simp [whirLevelsGF, VerifierProgram.after] at ha
  | index, [level], s, A, hA => by
    simp only [whirLevelsGF, VerifierProgram.bind_eq]
    refine DecP.congr (DecP.bind (skel_foldRounds level.fold s) (dec_foldRounds level.fold s)
      (d₂ := fun rounds h ↦ ((h.take (2 ^ (logN - (A + level.fold)) + level.fold)).mapM
        Ev.readVal).map (WhirTrace.final rounds)) fun r hr ↦ ?_) fun h ↦ rfl
    have := dec_finCut logN index level r.1 r.2
    rwa [hr, hA] at this
  | index, level :: next :: rest, s, A, hA => by
    simp only [whirLevelsGF, VerifierProgram.bind_eq]
    rw [show (fun r : WhirState × List FoldRound ↦ midTailC logN index level next (fun high s' ↦
        (whirLevelsGF logN (finCut logN) (index + 1) (next :: rest) s').bind fun tr ↦
          VerifierProgram.ret (WhirTrace.mid r.2 high tr)) r.1 r.2) =
        fun r ↦ (midTailPre logN index level next r.1 r.2).bind fun p ↦
          (whirLevelsGF logN (finCut logN) (index + 1) (next :: rest) p.2).bind fun tr ↦
            VerifierProgram.ret (WhirTrace.mid r.2 p.1 tr) from
      funext fun r ↦ midTailC_eq_pre _ _ _ _ _ _ _]
    refine DecP.congr (DecP.bind (skel_foldRounds level.fold s) (dec_foldRounds level.fold s)
      (d₂ := fun rounds h' ↦
        (decHigh level.fold
          (h'.take (skMidTail logN index (A + level.fold) level next).length)).bind
          fun high ↦ (decLevels logN (index + 1) (A + level.fold) (next :: rest)
            ((h'.drop (skMidTail logN index (A + level.fold) level next).length).take
              (skLevels logN (index + 1) (A + level.fold) (next :: rest)).length)).map fun tr ↦
            WhirTrace.mid rounds high tr) fun r hr ↦ ?_) fun h ↦ rfl
    have hr' : r.1.alphas.length = A + level.fold := by rw [hr, hA]
    refine DecP.congr (DecP.bind ((skel_midTailPre logN index level next r.1 r.2).mono
        (sk' := skMidTail logN index (A + level.fold) level next) (by rw [hr']) fun _ h ↦ h)
      (dec_midTailPre logN index level next r.1 r.2)
      (d₂ := fun high h'' ↦ (decLevels logN (index + 1) (A + level.fold) (next :: rest)
        (h''.take (skLevels logN (index + 1) (A + level.fold) (next :: rest)).length)).map
          fun tr ↦
          WhirTrace.mid r.2 high tr) fun p hp ↦ ?_) fun h ↦ rfl
    have hp' : p.2.alphas.length = A + level.fold := by rw [hp, hr']
    refine DecP.congr (DecP.bind ((skel_whirLevelsGF logN (index + 1) (next :: rest) p.2).mono
        (sk' := skLevels logN (index + 1) (A + level.fold) (next :: rest)) (by rw [hp'])
        fun _ h ↦ h)
      (dec_whirLevelsGF logN (index + 1) (next :: rest) p.2 (A + level.fold) hp')
      (d₂ := fun tr _ ↦ some (WhirTrace.mid r.2 p.1 tr))
      fun tr _ ↦ DecP.ret' _ id _ rfl) fun h ↦ ?_
    rcases decLevels logN (index + 1) (A + level.fold) (next :: rest)
      (h.take (skLevels logN (index + 1) (A + level.fold) (next :: rest)).length) <;> rfl

/-! ### The cut verifier -/

/-- The cut opening's trace, read off the history after its batching challenge. -/
def decWhirCut (logN ρ : ℕ) (h : List Ev) : Option WhirTrace :=
  (Whir.ladder logN ρ).bind fun config ↦ decLevels logN 0 0 config h

theorem dec_verifyStackedOpeningCut (stackLog ρ : ℕ) (claims : List StackClaim) :
    DecP (verifyStackedOpeningCut stackLog ρ claims) id fun h ↦ decWhirCut stackLog ρ (h.drop 1) := by
  unfold verifyStackedOpeningCut verifyWhirCut
  simp only [VerifierProgram.bind_eq]
  refine DecP.congr (DecP.drop (skel_require _) fun _ _ ↦ DecP.drop skel_sampleChallenge
    fun _ _ ↦ DecP.bind (skel_liftOption _) (dec_liftOption _)
      (d₂ := fun config h ↦ decLevels stackLog 0 0 config h)
      fun config _ ↦ dec_whirLevelsGF stackLog 0 config _ 0 rfl) fun h ↦ ?_
  simp [decWhirCut]

/-- The skeleton of the cut body before the opening's trace. -/
def skBodyHead (layout : Verifier.Layout) (ρ : ℕ) : List Op :=
  skCommitStack layout.stackLog ρ layout.stackLanes ++ skOod layout.stackLog ++ skFront layout ++
    skRing ++ [Op.sample]

/-- The cut body's trace, read off its history. -/
def decBody (layout : Verifier.Layout) (ρ : ℕ) (h : List Ev) : Option WhirTrace :=
  decWhirCut layout.stackLog ρ (h.drop (skBodyHead layout ρ).length)

theorem dec_veBodyCut (pd : Digest256) (layout : Verifier.Layout) (ρ : ℕ) :
    DecP (veBodyCut computedBytecodeValue pd layout ρ) id (decBody layout ρ) := by
  unfold veBodyCut
  simp only [VerifierProgram.bind_eq]
  refine DecP.congr (DecP.drop (skel_commitStack _ _ _) fun _ _ ↦ DecP.drop (skel_readOod _)
    fun _ _ ↦ DecP.drop (skel_frontProg _ skel_computedBytecodeValue layout pd) fun _ _ ↦
    DecP.drop (skel_ringSwitch _ _)
    fun _ _ ↦ dec_verifyStackedOpeningCut _ _ _) fun h ↦ ?_
  simp only [decBody, skBodyHead, List.drop_drop, List.length_append, List.length_singleton]

/-- The announced sizes, read off their history. -/
def decSizes (bytecode : List K) (h : List Ev) : Option (Verifier.Layout × ℕ) :=
  (h.mapM Ev.readVal).bind (sizesOf bytecode)

theorem dec_readAnnouncedSizes (bytecode : List K) :
    DecP (readAnnouncedSizes bytecode) id (fun h ↦ decSizes bytecode (h.take skSizes.length)) := by
  rw [readAnnouncedSizes_eq]
  simp only [VerifierProgram.bind_eq]
  refine DecP.congr (DecP.bind (skel_readScalars _) (dec_readScalars _)
    (d₂ := fun xs _ ↦ sizesOf bytecode xs) fun xs _ ↦ dec_liftOption _) fun h ↦ ?_
  simp [decSizes, skSizes]

/-- **The cut verifier's value read off its history**: the announced sizes, then the body's trace. -/
def decProgram (bytecode : List K) (h : List Ev) :
    Option (Bool × ((Verifier.Layout × ℕ) × WhirTrace)) :=
  (decSizes bytecode (h.take skSizes.length)).bind fun a ↦
    (decBody a.1 a.2 ((h.drop skSizes.length).take (skBody a.1 a.2).length)).map fun tr ↦
      (true, (a, tr))

theorem dec_leanVmProgramCut (bytecode : List K) (pd : Digest256) :
    DecP (leanVmProgramCut bytecode pd) id (decProgram bytecode) := by
  unfold leanVmProgramCut verifyExecutionClaimsCut
  rw [VerifierProgram.bind_assoc]
  refine DecP.congr (DecP.bind (skel_readAnnouncedSizes bytecode)
    (dec_readAnnouncedSizes bytecode)
    (d₂ := fun a h ↦ (decBody a.1 a.2 (h.take (skBody a.1 a.2).length)).map fun tr ↦
      (true, (a, tr))) fun a _ ↦ ?_) fun h ↦ ?_
  · rw [VerifierProgram.bind_assoc]
    refine DecP.congr (DecP.bind (skel_veBodyCut pd a.1 a.2) (dec_veBodyCut pd a.1 a.2)
      (d₂ := fun tr _ ↦ some (true, (a, tr))) fun tr _ ↦ ?_) fun h ↦ ?_
    · simp only [VerifierProgram.ret_bind]
      exact DecP.ret' _ id _ rfl
    · simp only [id]
      rcases hd : decBody a.1 a.2 (h.take (skBody a.1 a.2).length) <;> simp
  · simp only [decProgram, List.take_take, min_self]

/-! ### The cut verifier's skeleton -/

/-- **The cut verifier performs its skeleton**: the announced sizes', then the body's at the layout
and the rate it returns. -/
theorem fits_leanVmProgramCut (bytecode : List K) (pd : Digest256) {hist : List Ev}
    {a : Bool × ((Verifier.Layout × ℕ) × WhirTrace)}
    (h : (leanVmProgramCut bytecode pd).after hist = some (.ret a)) :
    Fits [] (leanVmProgramCut bytecode pd) hist (skSizes ++ skBody a.2.1.1 a.2.1.2) := by
  unfold leanVmProgramCut verifyExecutionClaimsCut at h ⊢
  simp only [VerifierProgram.bind_assoc, VerifierProgram.ret_bind] at h ⊢
  obtain ⟨a', h₁, h₂, rfl, ha', hbody⟩ := after_bind_ret h
  obtain ⟨tr, h₃, h₄, rfl, htr, hret⟩ := after_bind_ret hbody
  obtain ⟨rfl, rfl⟩ := after_ret_eq hret
  refine fits_bind h₁ ha' ((skel_readAnnouncedSizes bytecode).1 [] h₁ a' ha') ?_
  have hb := fits_bind (f := fun tr ↦ VerifierProgram.ret (true, (a', tr))) (h₂ := [])
    (sk₂ := []) (cs := ctxAfter [] h₁) h₃ htr ((skel_veBodyCut pd a'.1 a'.2).1 _ h₃ tr htr)
    (by rw [Fits])
  simp only [List.append_nil] at hb ⊢
  exact hb

/-- **The announced sizes, then a body of their skeleton**: the history gives the sizes
(`decSizes`), and the program performs the sizes' skeleton, then the body's at them. -/
theorem fits_sizes_bind {β γ : Type} (bytecode : List K)
    {body : Verifier.Layout × ℕ → VerifierProgram β} {g : Verifier.Layout × ℕ → β → γ}
    {sk : Verifier.Layout × ℕ → List Op} (hbody : ∀ a, Skel (body a) (sk a)) {hist : List Ev}
    {c : γ}
    (h : ((readAnnouncedSizes bytecode).bind fun a ↦
      (body a).bind fun b ↦ VerifierProgram.ret (g a b)).after hist = some (.ret c)) :
    ∃ a, decSizes bytecode (hist.take skSizes.length) = some a ∧
      Fits [] ((readAnnouncedSizes bytecode).bind fun a ↦
        (body a).bind fun b ↦ VerifierProgram.ret (g a b)) hist (skSizes ++ sk a) := by
  obtain ⟨a, h₁, h₂, rfl, ha, hb⟩ := after_bind_ret h
  obtain ⟨b, h₃, h₄, rfl, hb', hret⟩ := after_bind_ret hb
  obtain ⟨rfl, rfl⟩ := after_ret_eq hret
  have hl : h₁.length = skSizes.length := (skel_readAnnouncedSizes bytecode).1.length ha
  refine ⟨a, ?_, fits_bind h₁ ha ((skel_readAnnouncedSizes bytecode).1 [] h₁ a ha) ?_⟩
  · have hd : decSizes bytecode (h₁.take skSizes.length) = some a :=
      dec_readAnnouncedSizes bytecode h₁ a ha
    rw [← hl, List.take_length] at hd
    rw [List.take_left' hl]
    exact hd
  · have hf := fits_bind (f := fun b ↦ VerifierProgram.ret (g a b)) (h₂ := []) (sk₂ := [])
      (cs := ctxAfter [] h₁) h₃ hb' (hbody a _ h₃ b hb') (by rw [Fits])
    simp only [List.append_nil] at hf ⊢
    exact hf

end

end

end LeanVM.Protocol.EndToEnd.Sound
