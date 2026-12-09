module

public import LeanVM.Protocol.EndToEnd.Sound.SkelDecode
public import LeanVM.Protocol.Compile.Rom.Chain

/-!
# The replay up to the first unanswered permutation

The agreement-set extractor replays the cut verifier's skeleton (`skelReplay`) on the answers of
the adversary's part of the log, `ℓ₀`. Where `ℓ₀` misses one of its permutations, the replay
stops there, the stuck point (`skelReplayUpTo`): it returns the events performed, the operations
left and the state before the first of them.

* `opStep`: one operation of `skelReplay` (`skelReplay_cons`); `opIn`, `skelIn`: the permutation
  inputs an operation and a skeleton's replay make, in order.
* `skelReplayUpTo_prefix`: on answers that `F` extends, the partial replay's events are a prefix of
  the replay on `F`, which goes on from the partial replay's state over the operations left, and
  the stuck operation makes an input the answers miss (`skelReplayUpTo_missing`).
* `skel_chainTo`: without failure, the replay on the log's answers makes its inputs first answered
  in order (`ChainTo`).

Past the stuck point the sponge is unknown, but the proof's data is not: what the sponge absorbs
is read from the front of the proof's bytes, the openings from the back. `skelBlind` parses the
operations left from the front without the sponge, a sample left `0`, an opening left out. From
the front of bytes extending the replay's, it is the true replay with its challenges and rows
dropped (`skelBlind_true`, `Ev.blank`, `blankFrom`).

The trace read off a history blank past `k` events is the true one but in the rounds from the
`bodyKnown k`-th on (`TraceAgree`, `decBody_blankFrom`), and every round of a history is known at
its length (`decBody_known`).

`replayUpToS F bytecode s` puts it together for the cut verifier: the sizes, the body's history
blank past `known` events, the roots (`UpTo`). `replayUpToS_spec`, `replayUpToS_cut`: its trace is
the true one but in its unknown rounds, with the true roots.
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom

@[expose] public section

/-! ## One operation -/

section Step

variable (F : KeccakState → Option KeccakState)

/-- **One operation of the skeleton's replay** from the context `cs`: its event and the state
after it. -/
def opStep : Op → List E → VerifierProgramState → Option (Ev × VerifierProgramState)
  | .read, _, s => match takeScalar s.proof, s.sponge.ground with
    | some (x, rest), none => (absorb (m := Option) F s.sponge x dsObserve).map fun sp ↦
      (.read x, { s with sponge := sp, proof := rest })
    | _, _ => none
  | .sample, _, s => (squeeze (m := Option) F s.sponge).map fun c ↦
      (.sample c.1, { s with sponge := c.2 })
  | .grind bits, _, s => match takeScalar s.proof, s.sponge.ground with
    | some (n, rest), none => (absorbNonce (m := Option) F s.sponge n).map fun c ↦
      (.grind bits, { s with sponge := c.2, proof := rest })
    | _, _ => none
  | .commit height width row, _, s => match takeScalar s.proof, s.sponge.ground with
    | some (x0, rest0), none => match takeScalar rest0 with
      | some (x1, rest) => (absorb (m := Option) F s.sponge x0 dsObserve).bind fun sp0 ↦
        (absorb (m := Option) F sp0 x1 dsObserve).map fun sp1 ↦
          let roots := s.roots ++ [(digestFromHalves (x0, x1), height, width, row)]
          (.commit height width (fun _ ↦ []), { s with sponge := sp1, proof := rest, roots := roots })
      | none => none
    | _, _ => none
  | .query i depth count, cs, s => match s.roots[i]? with
    | some (_, height, width, row) =>
      (skipOpening height width row (positionsOf depth count count cs.reverse) s.proof).map
        fun r ↦ (.query r.1, { s with proof := r.2 })
    | none => none

/-- The permutation inputs of one operation, in order, up to where it stops. -/
def opIn : Op → List E → VerifierProgramState → List KeccakState
  | .read, _, s => match takeScalar s.proof, s.sponge.ground with
    | some _, none => absorbIn s.sponge
    | _, _ => []
  | .sample, _, s => squeezeIn s.sponge
  | .grind _, _, s => match takeScalar s.proof, s.sponge.ground with
    | some (n, _), none => absorbIn s.sponge ++
      match absorb (m := Option) F s.sponge n dsPowNonce with
      | some sp => [duplexInput sp]
      | none => []
    | _, _ => []
  | .commit _ _ _, _, s => match takeScalar s.proof, s.sponge.ground with
    | some (x0, rest0), none => match takeScalar rest0 with
      | some _ => absorbIn s.sponge ++
        match absorb (m := Option) F s.sponge x0 dsObserve with
        | some sp0 => absorbIn sp0
        | none => []
      | none => []
    | _, _ => []
  | .query _ _ _, _, _ => []

/-- **The skeleton's replay, an operation at a time.** -/
theorem skelReplay_cons (op : Op) (sk : List Op) (cs : List E) (s : VerifierProgramState) :
    skelReplay F (op :: sk) cs s = (opStep F op cs s).bind fun r ↦
      (skelReplay F sk (ctxStep cs r.1) r.2).map fun r' ↦ (r.1 :: r'.1, r'.2) := by
  cases op with
  | read =>
    rcases hs : takeScalar s.proof with _ | ⟨x, rest⟩ <;>
      rcases hg : s.sponge.ground with _ | c <;> simp only [skelReplay, opStep, hs, hg] <;> try rfl
    rcases absorb (m := Option) F s.sponge x dsObserve with _ | sp <;> rfl
  | sample =>
    simp only [skelReplay, opStep]
    rcases squeeze (m := Option) F s.sponge with _ | c <;> rfl
  | grind b =>
    rcases hs : takeScalar s.proof with _ | ⟨x, rest⟩ <;>
      rcases hg : s.sponge.ground with _ | c <;> simp only [skelReplay, opStep, hs, hg] <;> try rfl
    rcases absorbNonce (m := Option) F s.sponge x with _ | c <;> rfl
  | commit ht w row =>
    rcases hs : takeScalar s.proof with _ | ⟨x0, rest0⟩ <;>
      rcases hg : s.sponge.ground with _ | c <;> simp only [skelReplay, opStep, hs, hg] <;> try rfl
    rcases takeScalar rest0 with _ | ⟨x1, rest⟩ <;> dsimp only <;> try rfl
    rcases absorb (m := Option) F s.sponge x0 dsObserve with _ | sp0
    · rfl
    · simp only [Option.bind_some]
      rcases absorb (m := Option) F sp0 x1 dsObserve with _ | sp1 <;> rfl
  | query i depth count =>
    rcases hr : s.roots[i]? with _ | ⟨root, height, width, row⟩ <;>
      simp only [skelReplay, opStep, hr] <;> try rfl
    rcases skipOpening height width row _ s.proof with _ | r <;> rfl

variable {F}

/-- **Answers that agree on an operation's inputs give the same step.** -/
theorem opStep_congr {F' : KeccakState → Option KeccakState} (op : Op) (cs : List E)
    (s : VerifierProgramState) (h : ∀ x ∈ opIn F op cs s, F' x = F x) :
    opStep F' op cs s = opStep F op cs s := by
  cases op with
  | read =>
    rcases hs : takeScalar s.proof with _ | ⟨x, rest⟩ <;>
      rcases hg : s.sponge.ground with _ | c <;> simp only [opStep, opIn, hs, hg] at h ⊢
    rw [absorb_congr x dsObserve h]
  | sample =>
    simp only [opStep, opIn] at h ⊢
    rw [squeeze_congr h]
  | grind b =>
    rcases hs : takeScalar s.proof with _ | ⟨n, rest⟩ <;>
      rcases hg : s.sponge.ground with _ | c <;> simp only [opStep, opIn, hs, hg] at h ⊢
    rcases hsp : absorb (m := Option) F s.sponge n dsPowNonce with _ | sp
    · have h1 : absorbNonce (m := Option) F' s.sponge n = none := by
        unfold absorbNonce
        rw [absorb_congr n dsPowNonce fun y hy ↦ h y (List.mem_append_left _ hy), hsp]
        rfl
      have h2 : absorbNonce (m := Option) F s.sponge n = none := by
        unfold absorbNonce; rw [hsp]; rfl
      rw [h1, h2]
    · rw [hsp] at h
      rw [absorbNonce_congr n hsp h]
  | commit ht w row =>
    rcases hs : takeScalar s.proof with _ | ⟨x0, rest0⟩ <;>
      rcases hg : s.sponge.ground with _ | c <;> simp only [opStep, opIn, hs, hg] at h ⊢
    rcases hs1 : takeScalar rest0 with _ | ⟨x1, rest⟩ <;> simp only [hs1] at h ⊢
    rw [absorb_congr x0 dsObserve fun y hy ↦ h y (List.mem_append_left _ hy)]
    rcases hsp0 : absorb (m := Option) F s.sponge x0 dsObserve with _ | sp0
    · rfl
    · rw [hsp0] at h
      simp only [Option.bind_some]
      rw [absorb_congr x1 dsObserve fun y hy ↦ h y (List.mem_append_right _ hy)]
  | query i depth count => rfl

/-- **A returning step's inputs are answered.** -/
theorem opStep_answered {op : Op} {cs : List E} {s : VerifierProgramState}
    {r : Ev × VerifierProgramState} (hr : opStep F op cs s = some r) :
    ∀ x ∈ opIn F op cs s, ∃ v, F x = some v := by
  cases op with
  | read =>
    rcases hs : takeScalar s.proof with _ | ⟨x, rest⟩ <;>
      rcases hg : s.sponge.ground with _ | c <;>
      simp only [opStep, opIn, hs, hg, reduceCtorEq] at hr ⊢
    obtain ⟨sp, hsp, -⟩ := Option.map_eq_some_iff.mp hr
    exact absorb_answered hsp
  | sample =>
    simp only [opStep, opIn] at hr ⊢
    obtain ⟨c, hc, -⟩ := Option.map_eq_some_iff.mp hr
    exact squeeze_answered hc
  | grind b =>
    rcases hs : takeScalar s.proof with _ | ⟨n, rest⟩ <;>
      rcases hg : s.sponge.ground with _ | c <;>
      simp only [opStep, opIn, hs, hg, reduceCtorEq] at hr ⊢
    obtain ⟨c, hc, -⟩ := Option.map_eq_some_iff.mp hr
    simp only [absorbNonce, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hc
    obtain ⟨sp1, hsp1, sp2, hsp2, -⟩ := hc
    rw [hsp1]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact absorb_answered hsp1 x hx
    · rw [List.mem_singleton] at hx
      subst hx
      simp only [duplex, bind, Option.bind_eq_some_iff] at hsp2
      obtain ⟨v, hv, -⟩ := hsp2
      exact ⟨v, hv⟩
  | commit ht w row =>
    rcases hs : takeScalar s.proof with _ | ⟨x0, rest0⟩ <;>
      rcases hg : s.sponge.ground with _ | c <;>
      simp only [opStep, opIn, hs, hg, reduceCtorEq] at hr ⊢
    rcases hs1 : takeScalar rest0 with _ | ⟨x1, rest⟩ <;> simp only [hs1, reduceCtorEq] at hr ⊢
    obtain ⟨sp0, hsp0, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨sp1, hsp1, -⟩ := Option.map_eq_some_iff.mp hr
    rw [hsp0]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact absorb_answered hsp0 x hx
    · exact absorb_answered hsp1 x hx
  | query i depth count => simp [opIn]

/-- **A step returns the same on answers that extend its own.** -/
theorem opStep_mono {F' : KeccakState → Option KeccakState} {op : Op} {cs : List E}
    {s : VerifierProgramState} {r : Ev × VerifierProgramState} (hr : opStep F op cs s = some r)
    (hF : ∀ x v, F x = some v → F' x = some v) : opStep F' op cs s = some r := by
  rw [opStep_congr op cs s fun x hx ↦ ?_]
  · exact hr
  · obtain ⟨v, hv⟩ := opStep_answered hr x hx
    rw [hv, hF x v hv]

/-- **A step that returns on more answers and not on fewer makes an input the fewer miss.** -/
theorem opStep_missing {F₀ : KeccakState → Option KeccakState} {op : Op} {cs : List E}
    {s : VerifierProgramState} {r : Ev × VerifierProgramState} (hr : opStep F op cs s = some r)
    (hF : ∀ x v, F₀ x = some v → F x = some v) (h0 : opStep F₀ op cs s = none) :
    ∃ x ∈ opIn F op cs s, F₀ x = none := by
  by_contra hne
  push Not at hne
  have : opStep F₀ op cs s = opStep F op cs s := opStep_congr op cs s fun x hx ↦ by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hne x hx)
    rw [hv, hF x v hv]
  rw [h0, hr] at this
  cases this

end Step

/-! ## The inputs of a skeleton's replay -/

section Inputs

variable (F : KeccakState → Option KeccakState)

/-- **The permutation inputs of a skeleton's replay**, in order, up to where it stops. -/
def skelIn : List Op → List E → VerifierProgramState → List KeccakState
  | [], _, _ => []
  | op :: sk, cs, s => opIn F op cs s ++ match opStep F op cs s with
    | some r => skelIn sk (ctxStep cs r.1) r.2
    | none => []

theorem skelIn_cons_of_step {op : Op} {sk : List Op} {cs : List E} {s : VerifierProgramState}
    {r : Ev × VerifierProgramState} (hr : opStep F op cs s = some r) :
    skelIn F (op :: sk) cs s = opIn F op cs s ++ skelIn F sk (ctxStep cs r.1) r.2 := by
  simp only [skelIn, hr]

end Inputs

/-! ## The partial replay -/

section UpTo

variable (F : KeccakState → Option KeccakState)

/-- **The replay up to the stuck point**: the skeleton's replay, stopped at the first operation
that does not return on `F`. The events performed, the operations left, from the stuck one, and
the state before it; no operation is left where nothing is missing. -/
def skelReplayUpTo : List Op → List E → VerifierProgramState →
    List Ev × List Op × VerifierProgramState
  | [], _, s => ([], [], s)
  | op :: sk, cs, s => match opStep F op cs s with
    | some r =>
      let u := skelReplayUpTo sk (ctxStep cs r.1) r.2
      (r.1 :: u.1, u.2.1, u.2.2)
    | none => ([], op :: sk, s)

theorem skelReplayUpTo_cons_of_step {op : Op} {sk : List Op} {cs : List E}
    {s : VerifierProgramState} {r : Ev × VerifierProgramState} (hr : opStep F op cs s = some r) :
    skelReplayUpTo F (op :: sk) cs s =
      (r.1 :: (skelReplayUpTo F sk (ctxStep cs r.1) r.2).1,
        (skelReplayUpTo F sk (ctxStep cs r.1) r.2).2.1,
        (skelReplayUpTo F sk (ctxStep cs r.1) r.2).2.2) := by
  simp only [skelReplayUpTo, hr]

/-- **The partial replay performs the skeleton's first operations**: those it went through, then
those left. -/
theorem skelReplayUpTo_spec : ∀ (sk : List Op) (cs : List E) (s : VerifierProgramState),
    sk = sk.take (skelReplayUpTo F sk cs s).1.length ++ (skelReplayUpTo F sk cs s).2.1 ∧
      skelReplay F (sk.take (skelReplayUpTo F sk cs s).1.length) cs s =
        some ((skelReplayUpTo F sk cs s).1, (skelReplayUpTo F sk cs s).2.2)
  | [], cs, s => ⟨rfl, rfl⟩
  | op :: sk, cs, s => by
    rcases hr : opStep F op cs s with _ | r
    · simp only [skelReplayUpTo, hr, List.length_nil, List.take_zero, List.nil_append, skelReplay,
        and_self]
    · rw [skelReplayUpTo_cons_of_step F hr]
      obtain ⟨h1, h2⟩ := skelReplayUpTo_spec sk (ctxStep cs r.1) r.2
      refine ⟨?_, ?_⟩
      · simp only [List.length_cons, List.take_succ_cons, List.cons_append]
        exact congrArg (op :: ·) h1
      · simp only [List.length_cons, List.take_succ_cons, skelReplay_cons, hr, Option.bind_some, h2,
          Option.map_some]

/-- **The stuck operation does not return.** -/
theorem skelReplayUpTo_stuck : ∀ (sk : List Op) (cs : List E) (s : VerifierProgramState)
    {op : Op} {rest : List Op}, (skelReplayUpTo F sk cs s).2.1 = op :: rest →
      opStep F op (ctxAfter cs (skelReplayUpTo F sk cs s).1) (skelReplayUpTo F sk cs s).2.2 = none
  | [], cs, s, _, _, h => by simp [skelReplayUpTo] at h
  | op' :: sk, cs, s, op, rest, h => by
    rcases hr : opStep F op' cs s with _ | r
    · simp only [skelReplayUpTo, hr, List.cons.injEq] at h ⊢
      obtain ⟨rfl, -⟩ := h
      exact hr
    · rw [skelReplayUpTo_cons_of_step F hr] at h ⊢
      exact skelReplayUpTo_stuck sk _ _ h

variable {F}

/-- **A skeleton's replay returns the same on answers that extend its own.** -/
theorem skelReplay_mono {F' : KeccakState → Option KeccakState}
    (hF : ∀ x v, F x = some v → F' x = some v) : ∀ {sk : List Op} {cs : List E}
      {s : VerifierProgramState} {r : List Ev × VerifierProgramState},
      skelReplay F sk cs s = some r → skelReplay F' sk cs s = some r
  | [], cs, s, r, hr => hr
  | op :: sk, cs, s, r, hr => by
    rw [skelReplay_cons] at hr ⊢
    obtain ⟨r₁, hstep, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp hr
    rw [opStep_mono hstep hF, Option.bind_some, skelReplay_mono hF hr', Option.map_some]

/-- **The partial replay is a prefix of the replay on more answers**: where the replay on `F`
returns, the partial replay on answers `F` extends performs a prefix of its events, and the replay
on `F` from the partial replay's state over the operations left performs the rest. -/
theorem skelReplayUpTo_prefix {F₀ : KeccakState → Option KeccakState}
    (hF : ∀ x v, F₀ x = some v → F x = some v) :
    ∀ {sk : List Op} {cs : List E} {s : VerifierProgramState} {h : List Ev}
      {s' : VerifierProgramState}, skelReplay F sk cs s = some (h, s') →
      ∃ h₁, h = (skelReplayUpTo F₀ sk cs s).1 ++ h₁ ∧
        skelReplay F (skelReplayUpTo F₀ sk cs s).2.1
          (ctxAfter cs (skelReplayUpTo F₀ sk cs s).1) (skelReplayUpTo F₀ sk cs s).2.2 =
            some (h₁, s')
  | [], cs, s, h, s', hr => ⟨h, rfl, hr⟩
  | op :: sk, cs, s, h, s', hr => by
    rcases h0 : opStep F₀ op cs s with _ | r
    · simp only [skelReplayUpTo, h0, List.nil_append, ctxAfter_nil]
      exact ⟨h, rfl, hr⟩
    · have hstep := opStep_mono h0 hF
      rw [skelReplay_cons, hstep, Option.bind_some] at hr
      obtain ⟨⟨h', s''⟩, hr', he⟩ := Option.map_eq_some_iff.mp hr
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨h₁, rfl, hrest⟩ := skelReplayUpTo_prefix hF hr'
      rw [skelReplayUpTo_cons_of_step F₀ h0]
      exact ⟨h₁, rfl, by simpa only [ctxAfter_cons] using hrest⟩

/-- **The stuck operation makes an input the fewer answers miss**, where the replay on more
answers returns. -/
theorem skelReplayUpTo_missing {F₀ : KeccakState → Option KeccakState}
    (hF : ∀ x v, F₀ x = some v → F x = some v) {sk : List Op} {cs : List E}
    {s : VerifierProgramState} {h : List Ev} {s' : VerifierProgramState}
    (hr : skelReplay F sk cs s = some (h, s')) {op : Op} {rest : List Op}
    (hst : (skelReplayUpTo F₀ sk cs s).2.1 = op :: rest) :
    ∃ x ∈ opIn F op (ctxAfter cs (skelReplayUpTo F₀ sk cs s).1) (skelReplayUpTo F₀ sk cs s).2.2,
      F₀ x = none := by
  obtain ⟨h₁, -, hrest⟩ := skelReplayUpTo_prefix hF hr
  rw [hst, skelReplay_cons] at hrest
  obtain ⟨r, hstep, -⟩ := Option.bind_eq_some_iff.mp hrest
  exact opStep_missing hstep hF (skelReplayUpTo_stuck F₀ sk cs s hst)

end UpTo

/-! ## The chain -/

section Chain

/-- **The inputs `ys` are first answered in order** strictly after the entry `i`, the last at
`i'` (`i' = i` without inputs). -/
def ChainTo (ℓ : Log) : ℕ → List KeccakState → ℕ → Prop
  | i, [], i' => i' = i
  | i, y :: ys, i' => ∃ j, i < j ∧ FirstAt ℓ j y ∧ ChainTo ℓ j ys i'

theorem ChainTo.append {ℓ : Log} : ∀ {i i₁ i' : ℕ} {ys zs : List KeccakState},
    ChainTo ℓ i ys i₁ → ChainTo ℓ i₁ zs i' → ChainTo ℓ i (ys ++ zs) i'
  | i, i₁, i', [], zs, h1, h2 => by
    simp only [ChainTo] at h1
    subst h1
    exact h2
  | i, i₁, i', y :: ys, zs, h1, h2 => by
    obtain ⟨j, hij, hj, h1⟩ := h1
    exact ⟨j, hij, hj, ChainTo.append h1 h2⟩

variable {X : Type} {σ : Seeds X} {ℓ : Log}

theorem duplex_chainTo (hf : ¬ Fail σ ℓ) {i : ℕ} {sp sp' : Sponge} (hs : OutAt ℓ i sp.state)
    (hp : sp.pending.length ≤ 4) (h : duplex (m := Option) (lookF ℓ) sp = some sp') :
    ∃ i', ChainTo ℓ i [duplexInput sp] i' ∧ OutAt ℓ i' sp'.state ∧ sp'.pending = [] := by
  obtain ⟨j, hij, hj, hout⟩ := duplex_chain hf hs hp h
  refine ⟨j, ⟨j, hij, hj, rfl⟩, hout, ?_⟩
  simp only [duplex, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨st, -, rfl⟩ := h
  rfl

theorem absorb_chainTo (hf : ¬ Fail σ ℓ) {i : ℕ} {sp sp' : Sponge} {x : E} {tag : ℕ}
    (hs : OutAt ℓ i sp.state) (hp : sp.pending.length ≤ 4)
    (h : absorb (m := Option) (lookF ℓ) sp x tag = some sp') :
    ∃ i', ChainTo ℓ i (absorbIn sp) i' ∧ OutAt ℓ i' sp'.state ∧ sp'.pending.length ≤ 4 := by
  unfold absorb absorbIn at *
  split_ifs at h ⊢ with h4
  · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨sp1, h1, rfl⟩ := h
    obtain ⟨i', hc, ho, he⟩ := duplex_chainTo hf hs hp h1
    exact ⟨i', hc, ho, by simp [he]⟩
  · simp only [bind, pure, Option.bind_some, Option.some.injEq] at h
    subst h
    simp only [rateScalars] at h4
    exact ⟨i, rfl, hs, by simp; omega⟩

theorem squeeze_chainTo (hf : ¬ Fail σ ℓ) {i : ℕ} {sp : Sponge} {r : E × Sponge}
    (hs : OutAt ℓ i sp.state) (hp : sp.pending.length ≤ 4)
    (h : squeeze (m := Option) (lookF ℓ) sp = some r) :
    ∃ i', ChainTo ℓ i (squeezeIn sp) i' ∧ OutAt ℓ i' r.2.state ∧ r.2.pending.length ≤ 4 := by
  unfold squeeze squeezeIn at *
  split at h
  · rename_i c hg
    simp only [hg, pure, Option.some.injEq] at h ⊢
    subst h
    exact ⟨i, rfl, hs, hp⟩
  · rename_i hg
    simp only [hg, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨sp1, h1, rfl⟩ := h
    obtain ⟨i', hc, ho, he⟩ := duplex_chainTo hf hs hp h1
    exact ⟨i', hc, ho, by simp [he]⟩

/-- **One operation's chain**: without failure, a step on the log's answers from a state holding
the answer of the entry `i` makes its inputs first answered in order past `i`, and ends holding
the last one's answer. -/
theorem opStep_chainTo (hf : ¬ Fail σ ℓ) {op : Op} {cs : List E} {s : VerifierProgramState}
    {r : Ev × VerifierProgramState} {i : ℕ} (hr : opStep (lookF ℓ) op cs s = some r)
    (hs : OutAt ℓ i s.sponge.state) (hp : s.sponge.pending.length ≤ 4) :
    ∃ i', ChainTo ℓ i (opIn (lookF ℓ) op cs s) i' ∧ OutAt ℓ i' r.2.sponge.state ∧
      r.2.sponge.pending.length ≤ 4 := by
  cases op with
  | read =>
    rcases hst : takeScalar s.proof with _ | ⟨x, rest⟩ <;>
      rcases hg : s.sponge.ground with _ | c <;>
      simp only [opStep, opIn, hst, hg, reduceCtorEq] at hr ⊢
    obtain ⟨sp, hsp, rfl⟩ := Option.map_eq_some_iff.mp hr
    exact absorb_chainTo hf hs hp hsp
  | sample =>
    simp only [opStep, opIn] at hr ⊢
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hr
    exact squeeze_chainTo hf hs hp hc
  | grind b =>
    rcases hst : takeScalar s.proof with _ | ⟨n, rest⟩ <;>
      rcases hg : s.sponge.ground with _ | c <;>
      simp only [opStep, opIn, hst, hg, reduceCtorEq] at hr ⊢
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hr
    simp only [absorbNonce, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hc
    obtain ⟨sp1, hsp1, sp2, hsp2, rfl⟩ := hc
    obtain ⟨i₁, hc₁, hout₁, hp₁⟩ := absorb_chainTo hf hs hp hsp1
    obtain ⟨i₂, hc₂, hout₂, he₂⟩ := duplex_chainTo hf hout₁ hp₁ hsp2
    rw [hsp1]
    exact ⟨i₂, hc₁.append hc₂, hout₂, by simp [he₂]⟩
  | commit ht w row =>
    rcases hst : takeScalar s.proof with _ | ⟨x0, rest0⟩ <;>
      rcases hg : s.sponge.ground with _ | c <;>
      simp only [opStep, opIn, hst, hg, reduceCtorEq] at hr ⊢
    rcases hst1 : takeScalar rest0 with _ | ⟨x1, rest⟩ <;> simp only [hst1, reduceCtorEq] at hr ⊢
    obtain ⟨sp0, hsp0, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨sp1, hsp1, rfl⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨i₀, hc₀, hout₀, hp₀⟩ := absorb_chainTo hf hs hp hsp0
    obtain ⟨i₁, hc₁, hout₁⟩ := absorb_chainTo hf hout₀ hp₀ hsp1
    rw [hsp0]
    exact ⟨i₁, hc₀.append hc₁, hout₁⟩
  | query idx depth count =>
    rcases hro : s.roots[idx]? with _ | ⟨root, height, width, row⟩ <;>
      simp only [opStep, hro, reduceCtorEq] at hr
    obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.mp hr
    exact ⟨i, rfl, hs, hp⟩

/-- **The skeleton's chain**: without failure, a replay on the log's answers from a state holding
the answer of the entry `i` makes its inputs first answered in order past `i`, and ends holding
the last one's answer. -/
theorem skel_chainTo (hf : ¬ Fail σ ℓ) : ∀ {sk : List Op} {cs : List E}
    {s : VerifierProgramState} {h : List Ev} {s' : VerifierProgramState} {i : ℕ},
    skelReplay (lookF ℓ) sk cs s = some (h, s') → OutAt ℓ i s.sponge.state →
      s.sponge.pending.length ≤ 4 →
      ∃ i', ChainTo ℓ i (skelIn (lookF ℓ) sk cs s) i' ∧ OutAt ℓ i' s'.sponge.state ∧
        s'.sponge.pending.length ≤ 4
  | [], cs, s, h, s', i, hr, hs, hp => by
    simp only [skelReplay, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    exact ⟨i, rfl, hs, hp⟩
  | op :: sk, cs, s, h, s', i, hr, hs, hp => by
    rw [skelReplay_cons] at hr
    obtain ⟨r, hstep, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨r', hr', he⟩ := Option.map_eq_some_iff.mp hr
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    obtain ⟨i₁, hc₁, hout₁, hp₁⟩ := opStep_chainTo hf hstep hs hp
    obtain ⟨i', hc', hout'⟩ := skel_chainTo hf hr' hout₁ hp₁
    rw [skelIn_cons_of_step _ hstep]
    exact ⟨i', hc₁.append hc', hout'⟩

end Chain

/-! ## The data past the stuck point -/

section Blind

/-- An event with its challenge and its opened rows dropped. -/
def Ev.blank : Ev → Ev
  | .sample _ => .sample 0
  | .query _ => .query []
  | e => e

/-- A history, its events from the `k`-th on blank. -/
def blankFrom : ℕ → List Ev → List Ev
  | _, [] => []
  | 0, e :: h => Ev.blank e :: blankFrom 0 h
  | k + 1, e :: h => e :: blankFrom k h

theorem blankFrom_zero : ∀ h : List Ev, blankFrom 0 h = h.map Ev.blank
  | [] => rfl
  | e :: h => by rw [blankFrom, blankFrom_zero h, List.map_cons]

theorem blankFrom_append : ∀ (l m : List Ev), blankFrom l.length (l ++ m) = l ++ m.map Ev.blank
  | [], m => blankFrom_zero m
  | e :: l, m => by
    rw [List.length_cons, List.cons_append, blankFrom, blankFrom_append l m, List.cons_append]

theorem blankFrom_of_le : ∀ {k : ℕ} {h : List Ev}, h.length ≤ k → blankFrom k h = h
  | _, [], _ => rfl
  | 0, e :: h, hk => by simp at hk
  | k + 1, e :: h, hk => by
    rw [blankFrom, blankFrom_of_le (by simpa using hk)]

theorem blankFrom_take : ∀ (k m : ℕ) (h : List Ev),
    (blankFrom k h).take m = blankFrom k (h.take m)
  | _, 0, h => by cases h <;> cases ‹ℕ› <;> rfl
  | _, _ + 1, [] => rfl
  | 0, m + 1, e :: h => by
    rw [blankFrom, List.take_succ_cons, List.take_succ_cons, blankFrom, blankFrom_take 0 m h]
  | k + 1, m + 1, e :: h => by
    rw [blankFrom, List.take_succ_cons, List.take_succ_cons, blankFrom, blankFrom_take k m h]

theorem blankFrom_drop : ∀ (k m : ℕ) (h : List Ev),
    (blankFrom k h).drop m = blankFrom (k - m) (h.drop m)
  | k, 0, h => rfl
  | _, _ + 1, [] => by cases ‹ℕ› <;> rfl
  | 0, m + 1, e :: h => by
    rw [blankFrom, List.drop_succ_cons, List.drop_succ_cons, blankFrom_drop 0 m h, Nat.zero_sub,
      Nat.zero_sub]
  | k + 1, m + 1, e :: h => by
    rw [blankFrom, List.drop_succ_cons, List.drop_succ_cons, blankFrom_drop k m h,
      Nat.add_sub_add_right]

theorem readVal_blank (e : Ev) : Ev.readVal (Ev.blank e) = Ev.readVal e := by
  cases e <;> rfl

theorem map_readVal_blankFrom : ∀ (k : ℕ) (h : List Ev),
    (blankFrom k h).map Ev.readVal = h.map Ev.readVal
  | _, [] => rfl
  | 0, e :: h => by
    rw [blankFrom, List.map_cons, List.map_cons, readVal_blank, map_readVal_blankFrom 0 h]
  | k + 1, e :: h => by
    rw [blankFrom, List.map_cons, List.map_cons, map_readVal_blankFrom k h]

theorem mapM_eq_of_map_eq {α β : Type} (f : α → Option β) :
    ∀ {l₁ l₂ : List α}, l₁.map f = l₂.map f → l₁.mapM f = l₂.mapM f
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l₁, b :: l₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.mapM_cons, h.1, mapM_eq_of_map_eq f h.2]

theorem mapM_readVal_blankFrom (k : ℕ) (h : List Ev) :
    (blankFrom k h).mapM Ev.readVal = h.mapM Ev.readVal :=
  mapM_eq_of_map_eq _ (map_readVal_blankFrom k h)

theorem mapM_readVal_map_blank (h : List Ev) :
    (h.map Ev.blank).mapM Ev.readVal = h.mapM Ev.readVal := by
  rw [← blankFrom_zero]
  exact mapM_readVal_blankFrom 0 h

/-- **The skeleton parsed without the sponge**, from the front bytes `b` and the roots read so far:
a read or a proof of work takes a scalar, a commitment two (its root), a sample nothing (its
challenge left `0`), an opening nothing (its rows, read from the back, left out). The events, the
front bytes left and the roots. -/
def skelBlind : List Op → Bytes → List (Digest256 × ℕ × ℕ × ℕ) →
    Option (List Ev × Bytes × List (Digest256 × ℕ × ℕ × ℕ))
  | [], b, roots => some ([], b, roots)
  | .read :: sk, b, roots => (takeScalar b).bind fun p ↦
    (skelBlind sk p.2 roots).map fun r ↦ (.read p.1 :: r.1, r.2)
  | .sample :: sk, b, roots =>
    (skelBlind sk b roots).map fun r ↦ (.sample 0 :: r.1, r.2)
  | .grind bits :: sk, b, roots => (takeScalar b).bind fun p ↦
    (skelBlind sk p.2 roots).map fun r ↦ (.grind bits :: r.1, r.2)
  | .commit height width row :: sk, b, roots => (takeScalar b).bind fun p0 ↦
    (takeScalar p0.2).bind fun p1 ↦
    (skelBlind sk p1.2 (roots ++ [(digestFromHalves (p0.1, p1.1), height, width, row)])).map
      fun r ↦ (.commit height width (fun _ ↦ []) :: r.1, r.2)
  | .query _ _ _ :: sk, b, roots =>
    (skelBlind sk b roots).map fun r ↦ (.query [] :: r.1, r.2)

/-! ### Reading from the front of longer bytes -/

theorem takeBytes_append {n : ℕ} {p e a r : Bytes} (h : takeBytes n p = some (a, r)) :
    takeBytes n (p ++ e) = some (a, r ++ e) := by
  unfold takeBytes at h ⊢
  split_ifs at h with hn
  cases h
  have hle : n ≤ p.length := by rw [List.length_take] at hn; omega
  simp only [List.take_append_of_le_length hle, List.drop_append_of_le_length hle, hn,
    ↓reduceIte]

theorem takeWord_append {p e : Bytes} {w : K} {r : Bytes} (h : takeWord p = some (w, r)) :
    takeWord (p ++ e) = some (w, r ++ e) := by
  unfold takeWord at h ⊢
  obtain ⟨⟨a, r'⟩, ha, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [takeBytes_append ha, Option.map_some]

/-- **A scalar from the front of longer bytes**: the same scalar, the extra bytes kept. -/
theorem takeScalar_append {p e : Bytes} {x : E} {r : Bytes} (h : takeScalar p = some (x, r)) :
    takeScalar (p ++ e) = some (x, r ++ e) := by
  rcases h0 : takeWord p with _ | ⟨c0, b0⟩
  · simp [takeScalar, h0, bind] at h
  rcases h1 : takeWord b0 with _ | ⟨c1, b1⟩
  · simp [takeScalar, h0, h1, bind] at h
  simp only [takeScalar, h0, h1, bind, Option.bind_some, pure, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [takeScalar, takeWord_append h0, takeWord_append h1, bind, Option.bind_some, pure]

variable {F : KeccakState → Option KeccakState}

/-- One operation parsed without the sponge, from the front of bytes extending the true ones. -/
theorem skelBlind_step {op : Op} {sk : List Op} {cs : List E} {s : VerifierProgramState}
    {e : Ev} {s₁ : VerifierProgramState} (hr : opStep F op cs s = some (e, s₁)) (ex : Bytes) :
    ∃ ex', skelBlind (op :: sk) (s.proof ++ ex) s.roots =
      (skelBlind sk (s₁.proof ++ ex') s₁.roots).map fun r ↦ (Ev.blank e :: r.1, r.2) := by
  cases op with
  | read =>
    rcases hs : takeScalar s.proof with _ | ⟨x, rest⟩ <;>
      rcases hg : s.sponge.ground with _ | c <;>
      simp only [opStep, hs, hg, reduceCtorEq] at hr
    obtain ⟨sp, -, he⟩ := Option.map_eq_some_iff.mp hr
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨ex, by simp only [skelBlind, takeScalar_append hs, Option.bind_some]; rfl⟩
  | sample =>
    simp only [opStep] at hr
    obtain ⟨c, -, he⟩ := Option.map_eq_some_iff.mp hr
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨ex, by simp only [skelBlind]; rfl⟩
  | grind b =>
    rcases hs : takeScalar s.proof with _ | ⟨n, rest⟩ <;>
      rcases hg : s.sponge.ground with _ | c <;>
      simp only [opStep, hs, hg, reduceCtorEq] at hr
    obtain ⟨c, -, he⟩ := Option.map_eq_some_iff.mp hr
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨ex, by simp only [skelBlind, takeScalar_append hs, Option.bind_some]; rfl⟩
  | commit ht w row =>
    rcases hs : takeScalar s.proof with _ | ⟨x0, rest0⟩ <;>
      rcases hg : s.sponge.ground with _ | c <;>
      simp only [opStep, hs, hg, reduceCtorEq] at hr
    rcases hs1 : takeScalar rest0 with _ | ⟨x1, rest⟩ <;> simp only [hs1, reduceCtorEq] at hr
    obtain ⟨sp0, -, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨sp1, -, he⟩ := Option.map_eq_some_iff.mp hr
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨ex, by
      simp only [skelBlind, takeScalar_append hs, takeScalar_append hs1, Option.bind_some]; rfl⟩
  | query i depth count =>
    rcases hro : s.roots[i]? with _ | ⟨root, height, width, row⟩ <;>
      simp only [opStep, hro, reduceCtorEq] at hr
    obtain ⟨o, ho, he⟩ := Option.map_eq_some_iff.mp hr
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨e0, he0⟩ := skipOpening_prefix ho
    refine ⟨e0 ++ ex, ?_⟩
    simp only [skelBlind]
    rw [he0, List.append_assoc]
    rfl

/-- **The skeleton parsed without the sponge is its replay with its challenges and rows dropped**:
from the front of bytes extending the replay's, the same events but blank, front bytes extending
those the replay leaves, and the same roots. -/
theorem skelBlind_true : ∀ {sk : List Op} {cs : List E} {s : VerifierProgramState}
    {h : List Ev} {s' : VerifierProgramState}, skelReplay F sk cs s = some (h, s') →
      ∀ ex : Bytes, ∃ ex', skelBlind sk (s.proof ++ ex) s.roots =
        some (h.map Ev.blank, s'.proof ++ ex', s'.roots)
  | [], cs, s, h, s', hr, ex => by
    simp only [skelReplay, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨ex, rfl⟩
  | op :: sk, cs, s, h, s', hr, ex => by
    rw [skelReplay_cons] at hr
    obtain ⟨⟨e, s₁⟩, hstep, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨⟨h', s''⟩, hr', he⟩ := Option.map_eq_some_iff.mp hr
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨ex₁, hex₁⟩ := skelBlind_step (sk := sk) hstep ex
    obtain ⟨ex', hex'⟩ := skelBlind_true hr' ex₁
    exact ⟨ex', by rw [hex₁, hex', Option.map_some, List.map_cons]⟩

end Blind

/-! ## The trace with unknown rounds -/

section Known

/-- The rounds of a trace, in order. -/
def traceRounds : WhirTrace → List FoldRound
  | .final rounds _ => rounds
  | .mid rounds _ rest => rounds ++ traceRounds rest

/-- **`t'` is `t` but in the rounds from the `k`-th on**: the same shape, high parts and final
polynomial, and the same challenges in the first `k` rounds. -/
def TraceAgree : ℕ → WhirTrace → WhirTrace → Prop
  | k, .final r f, .final r' f' => r.length = r'.length ∧ r.take k = r'.take k ∧ f = f'
  | k, .mid r h t, .mid r' h' t' =>
    r.length = r'.length ∧ r.take k = r'.take k ∧ h = h' ∧ TraceAgree (k - r.length) t t'
  | _, _, _ => False

theorem length_skFoldRounds : ∀ n, (skFoldRounds n).length = n * skFoldRound.length
  | 0 => by simp [skFoldRounds]
  | n + 1 => by rw [skFoldRounds, List.length_append, length_skFoldRounds n, Nat.succ_mul,
      Nat.add_comm]

theorem skFoldRound_length_pos : 0 < skFoldRound.length := by
  simp [skFoldRound]

/-- **The rounds of the levels wholly among their history's first `n` events.** -/
def levelsKnown (logN : ℕ) : ℕ → ℕ → List Whir.Level → ℕ → ℕ
  | _, _, [], _ => 0
  | _, _, [_], n => n / skFoldRound.length
  | index, A, level :: next :: rest, n =>
    if n < (skFoldRounds level.fold).length then n / skFoldRound.length
    else level.fold + levelsKnown logN (index + 1) (A + level.fold) (next :: rest)
      (n - (skFoldRounds level.fold).length - (skMidTail logN index (A + level.fold) level next).length)

theorem levelsKnown_zero (logN : ℕ) : ∀ (index A : ℕ) (levels : List Whir.Level),
    levelsKnown logN index A levels 0 = 0
  | _, _, [] => rfl
  | _, _, [_] => Nat.zero_div _
  | index, A, level :: next :: rest => by
    rw [levelsKnown]
    split
    · exact Nat.zero_div _
    · rename_i h
      have h0 : level.fold = 0 := by
        rw [length_skFoldRounds] at h
        have := skFoldRound_length_pos
        rcases Nat.eq_zero_or_pos level.fold with h' | h'
        · exact h'
        · exact absurd (Nat.mul_pos h' this) (by omega)
      rw [h0, Nat.zero_sub, Nat.zero_sub, levelsKnown_zero logN _ _ (next :: rest)]

/-- **The rounds of the cut body wholly among its history's first `n` events.** -/
def bodyKnown (layout : Verifier.Layout) (ρ n : ℕ) : ℕ :=
  match Whir.ladder layout.stackLog ρ with
  | some config => levelsKnown layout.stackLog 0 0 config (n - (skBodyHead layout ρ).length)
  | none => 0

theorem decRound_blankFrom {k : ℕ} {h : List Ev} {r : FoldRound} (hd : decRound h = some r) :
    ∃ r', decRound (blankFrom k h) = some r' ∧ (h.length ≤ k → r' = r) := by
  have hsv : ∀ (j : ℕ) (l : List Ev) (c : E), l.head?.bind Ev.sampleVal = some c →
      ∃ c', (blankFrom j l).head?.bind Ev.sampleVal = some c' := by
    intro j l c hl
    rcases l with _ | ⟨e, l⟩
    · simp at hl
    · cases e <;> simp only [List.head?_cons, Option.bind_some, Ev.sampleVal, reduceCtorEq] at hl
      cases j <;> simp [blankFrom, Ev.blank, Ev.sampleVal]
  simp only [decRound] at hd ⊢
  obtain ⟨a, ha, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨b, hb, hab⟩ := Option.map_eq_some_iff.mp hd
  simp only [blankFrom_drop]
  obtain ⟨a', ha'⟩ := hsv _ _ a ha
  obtain ⟨b', hb'⟩ := hsv _ _ b hb
  refine ⟨⟨a', b'⟩, by rw [ha', Option.bind_some, hb', Option.map_some], fun hk ↦ ?_⟩
  rw [blankFrom_of_le (by simp only [List.length_drop]; omega), ha] at ha'
  rw [blankFrom_of_le (by simp only [List.length_drop]; omega), hb] at hb'
  cases ha'
  cases hb'
  exact hab

theorem length_of_decRounds : ∀ {n : ℕ} {h : List Ev} {rs : List FoldRound},
    decRounds n h = some rs → rs.length = n
  | 0, h, rs, hd => by
    simp only [decRounds, Option.some.injEq] at hd
    subst hd
    rfl
  | n + 1, h, rs, hd => by
    simp only [decRounds] at hd
    obtain ⟨r, -, hd⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨rs', hrs', rfl⟩ := Option.map_eq_some_iff.mp hd
    rw [List.length_cons, length_of_decRounds hrs']

theorem decRounds_blankFrom : ∀ {n k : ℕ} {h : List Ev} {rs : List FoldRound},
    decRounds n h = some rs → ∃ rs', decRounds n (blankFrom k h) = some rs' ∧
      rs'.length = rs.length ∧ rs'.take (k / skFoldRound.length) = rs.take (k / skFoldRound.length)
  | 0, k, h, rs, hd => by
    simp only [decRounds, Option.some.injEq] at hd
    subst hd
    exact ⟨[], rfl, rfl, rfl⟩
  | n + 1, k, h, rs, hd => by
    simp only [decRounds] at hd ⊢
    obtain ⟨r, hr, hd⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨rs₁, hrs₁, rfl⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨r', hr', hrr⟩ := decRound_blankFrom (k := k) hr
    obtain ⟨rs₁', hrs₁', hl, ht⟩ :=
      decRounds_blankFrom (k := k - skFoldRound.length) hrs₁
    rw [blankFrom_take, hr', Option.bind_some, blankFrom_drop, blankFrom_take, hrs₁',
      Option.map_some]
    refine ⟨r' :: rs₁', rfl, by simp [hl], ?_⟩
    by_cases hk : k < skFoldRound.length
    · rw [Nat.div_eq_of_lt hk]
      rfl
    · push Not at hk
      rw [Nat.div_eq_sub_div skFoldRound_length_pos hk, List.take_succ_cons, List.take_succ_cons,
        ht, hrr (by simp only [List.length_take]; omega)]

theorem decLevels_blankFrom (logN : ℕ) : ∀ {index A : ℕ} {levels : List Whir.Level} {k : ℕ}
    {h : List Ev} {t : WhirTrace}, decLevels logN index A levels h = some t →
      ∃ t', decLevels logN index A levels (blankFrom k h) = some t' ∧
        TraceAgree (levelsKnown logN index A levels k) t' t
  | _, _, [], _, _, _, hd => by simp [decLevels] at hd
  | index, A, [level], k, h, t, hd => by
    simp only [decLevels] at hd ⊢
    obtain ⟨rs, hrs, hd⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨rs', hrs', hl, ht⟩ := decRounds_blankFrom (k := k) hrs
    rw [blankFrom_take, hrs', Option.bind_some, blankFrom_drop, blankFrom_take,
      mapM_readVal_blankFrom, hf, Option.map_some]
    exact ⟨_, rfl, hl, ht, rfl⟩
  | index, A, level :: next :: rest, k, h, t, hd => by
    simp only [decLevels] at hd ⊢
    obtain ⟨rs, hrs, hd⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨high, hhigh, hd⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨t₁, ht₁, rfl⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨rs', hrs', hl, ht⟩ := decRounds_blankFrom (k := k) hrs
    obtain ⟨t₁', ht₁', hag⟩ := decLevels_blankFrom logN (k := k -
      (skFoldRounds level.fold).length - (skMidTail logN index (A + level.fold) level next).length) ht₁
    have hhigh' : ∀ m l, decHigh level.fold (blankFrom m l) = decHigh level.fold l := by
      intro m l
      simp only [decHigh, blankFrom_drop, blankFrom_take, mapM_readVal_blankFrom]
    rw [blankFrom_take, hrs', Option.bind_some, blankFrom_drop, blankFrom_take, hhigh', hhigh,
      Option.bind_some, blankFrom_drop, blankFrom_take, Nat.sub_sub, ← Nat.sub_sub, ht₁',
      Option.map_some]
    refine ⟨_, rfl, ?_⟩
    have hlen := length_of_decRounds hrs
    rw [levelsKnown]
    split
    · rename_i hk
      have hlt : k / skFoldRound.length < level.fold := by
        rw [length_skFoldRounds] at hk
        exact (Nat.div_lt_iff_lt_mul skFoldRound_length_pos).mpr hk
      have hz : k - (skFoldRounds level.fold).length -
          (skMidTail logN index (A + level.fold) level next).length = 0 := by omega
      rw [hz, levelsKnown_zero] at hag
      refine ⟨hl, ht, rfl, ?_⟩
      rw [hl, hlen, show k / skFoldRound.length - level.fold = 0 by omega]
      exact hag
    · rename_i hk
      push Not at hk
      have hge : level.fold ≤ k / skFoldRound.length := by
        rw [length_skFoldRounds] at hk
        exact (Nat.le_div_iff_mul_le skFoldRound_length_pos).mpr hk
      have hall : rs' = rs := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at ht
        exact ht
      subst hall
      refine ⟨rfl, rfl, rfl, ?_⟩
      rw [hlen, Nat.add_sub_cancel_left]
      exact hag

/-- **The cut body's trace on its history blank past `k` events**: it is the true trace but in
the rounds from the `bodyKnown`-th on. -/
theorem decBody_blankFrom {layout : Verifier.Layout} {ρ k : ℕ} {h : List Ev} {t : WhirTrace}
    (hd : decBody layout ρ h = some t) :
    ∃ t', decBody layout ρ (blankFrom k h) = some t' ∧ TraceAgree (bodyKnown layout ρ k) t' t := by
  unfold decBody decWhirCut at *
  rw [blankFrom_drop]
  unfold bodyKnown
  rcases hc : Whir.ladder layout.stackLog ρ with _ | config
  · simp [hc] at hd
  · simp only [hc, Option.bind_some] at hd ⊢
    exact decLevels_blankFrom layout.stackLog hd

theorem decRound_length {x : List Ev} {r : FoldRound} (hd : decRound x = some r) :
    skFoldRound.length ≤ x.length := by
  simp only [decRound] at hd
  obtain ⟨a, -, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨b, hb, -⟩ := Option.map_eq_some_iff.mp hd
  have hne : ((x.drop (4 + (skGrind Whir.foldGrindingBits).length)).drop 1) ≠ [] := by
    intro h0
    rw [h0] at hb
    simp at hb
  have hlen : skFoldRound.length = 4 + (skGrind Whir.foldGrindingBits).length + 2 := by
    simp only [skFoldRound, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil]
  have := List.length_pos_iff.mpr hne
  simp only [List.length_drop] at this
  omega

theorem decRounds_length_le : ∀ {n : ℕ} {h : List Ev} {rs : List FoldRound},
    decRounds n h = some rs → n * skFoldRound.length ≤ h.length
  | 0, _, _, _ => by simp
  | n + 1, h, rs, hd => by
    simp only [decRounds] at hd
    obtain ⟨r, hr, hd⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨rs₁, hrs₁, -⟩ := Option.map_eq_some_iff.mp hd
    have h1 := decRound_length hr
    have h2 := decRounds_length_le hrs₁
    simp only [List.length_take, List.length_drop] at h1 h2
    rw [Nat.succ_mul]
    omega

theorem levelsKnown_mono (logN : ℕ) : ∀ {index A : ℕ} {levels : List Whir.Level} {m n : ℕ},
    m ≤ n → levelsKnown logN index A levels m ≤ levelsKnown logN index A levels n
  | _, _, [], _, _, _ => le_rfl
  | _, _, [_], m, n, hmn => Nat.div_le_div_right hmn
  | index, A, level :: next :: rest, m, n, hmn => by
    have hL := skFoldRound_length_pos
    simp only [levelsKnown]
    split <;> split
    · exact Nat.div_le_div_right hmn
    · rename_i hm hn
      have : m / skFoldRound.length < level.fold := by
        rw [length_skFoldRounds] at hm
        exact (Nat.div_lt_iff_lt_mul hL).mpr hm
      omega
    · omega
    · exact Nat.add_le_add_left (levelsKnown_mono logN (by omega)) _

/-- **A decoded history's rounds are all known at its length.** -/
theorem decLevels_known (logN : ℕ) : ∀ {index A : ℕ} {levels : List Whir.Level} {h : List Ev}
    {t : WhirTrace}, decLevels logN index A levels h = some t →
      (traceRounds t).length ≤ levelsKnown logN index A levels h.length
  | _, _, [], _, _, hd => by simp [decLevels] at hd
  | index, A, [level], h, t, hd => by
    simp only [decLevels] at hd
    obtain ⟨rs, hrs, hd⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨f, -, rfl⟩ := Option.map_eq_some_iff.mp hd
    have h1 := decRounds_length_le hrs
    simp only [List.length_take] at h1
    simp only [traceRounds, levelsKnown, length_of_decRounds hrs]
    exact (Nat.le_div_iff_mul_le skFoldRound_length_pos).mpr (by omega)
  | index, A, level :: next :: rest, h, t, hd => by
    simp only [decLevels] at hd
    obtain ⟨rs, hrs, hd⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨high, -, hd⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨t₁, ht₁, rfl⟩ := Option.map_eq_some_iff.mp hd
    have h1 := decRounds_length_le hrs
    simp only [List.length_take] at h1
    have hR : (skFoldRounds level.fold).length ≤ h.length := by
      rw [length_skFoldRounds]; omega
    have hR' : ¬ h.length < (skFoldRounds level.fold).length := Nat.not_lt.mpr hR
    have ih := decLevels_known logN ht₁
    simp only [List.length_take, List.length_drop] at ih
    simp only [traceRounds, List.length_append, length_of_decRounds hrs, levelsKnown, hR',
      ↓reduceIte]
    exact Nat.add_le_add_left (ih.trans (levelsKnown_mono logN (by omega))) _

/-- **A decoded body's rounds are all known at its history's length.** -/
theorem decBody_known {layout : Verifier.Layout} {ρ : ℕ} {h : List Ev} {t : WhirTrace}
    (hd : decBody layout ρ h = some t) : (traceRounds t).length ≤ bodyKnown layout ρ h.length := by
  unfold decBody decWhirCut at hd
  unfold bodyKnown
  rcases hc : Whir.ladder layout.stackLog ρ with _ | config
  · simp [hc] at hd
  · simp only [hc, Option.bind_some] at hd
    have := decLevels_known layout.stackLog hd
    rwa [List.length_drop] at this

end Known

/-! ## The cut verifier's partial replay -/

section Cut

/-- **What the partial replay of the cut verifier gives**: the announced sizes, the body's history
with its events from the `known`-th on blank (`blankFrom`), and the roots, all of them. -/
structure UpTo where
  sizes : Verifier.Layout × ℕ
  body : List Ev
  known : ℕ
  roots : List (Digest256 × ℕ × ℕ × ℕ)

/-- The rounds the partial replay knows the challenges of, the first ones (`bodyKnown`). -/
def UpTo.knownRounds (u : UpTo) : ℕ := bodyKnown u.sizes.1 u.sizes.2 u.known

/-- **The cut verifier's replay up to the stuck point**, on the answers `F`, from the state `s`:
the announced sizes' skeleton up to the stuck point, its rest parsed without the sponge, the sizes
read off it; then the body's skeleton up to the stuck point and its rest parsed without the
sponge, or, stuck in the sizes, the whole body parsed without the sponge. -/
def replayUpToS (F : KeccakState → Option KeccakState) (bytecode : List K)
    (s : VerifierProgramState) : Option UpTo :=
  let u₁ := skelReplayUpTo F skSizes [] s
  (skelBlind u₁.2.1 u₁.2.2.proof u₁.2.2.roots).bind fun b₁ ↦
  (decSizes bytecode (u₁.1 ++ b₁.1)).bind fun a ↦
  if u₁.2.1 = [] then
    let u₂ := skelReplayUpTo F (skBody a.1 a.2) [] u₁.2.2
    (skelBlind u₂.2.1 u₂.2.2.proof u₂.2.2.roots).map fun b₂ ↦
      ⟨a, u₂.1 ++ b₂.1, u₂.1.length, b₂.2.2⟩
  else
    (skelBlind (skBody a.1 a.2) b₁.2.1 b₁.2.2).map fun b₂ ↦ ⟨a, b₂.1, 0, b₂.2.2⟩

variable {F₀ F : KeccakState → Option KeccakState}

/-- **The partial replay of the cut verifier**: where the replay of the sizes' and the body's
skeletons on `F` returns, the partial replay on answers `F` extends gives the sizes, the body's
history blank past `known` events, and the roots; it knows every event where nothing is missing
(`known` is the history's length). -/
theorem replayUpToS_spec (hF : ∀ x v, F₀ x = some v → F x = some v) {bytecode : List K}
    {s : VerifierProgramState} {hs : List Ev} {s₁ : VerifierProgramState}
    {a : Verifier.Layout × ℕ} {hb : List Ev} {s' : VerifierProgramState}
    (h₁ : skelReplay F skSizes [] s = some (hs, s₁)) (ha : decSizes bytecode hs = some a)
    (h₂ : skelReplay F (skBody a.1 a.2) [] s₁ = some (hb, s')) :
    ∃ k, replayUpToS F₀ bytecode s = some ⟨a, blankFrom k hb, k, s'.roots⟩ ∧ k ≤ hb.length ∧
      ((skelReplayUpTo F₀ skSizes [] s).2.1 = [] →
        k = (skelReplayUpTo F₀ (skBody a.1 a.2) [] s₁).1.length ∧
        ((skelReplayUpTo F₀ (skBody a.1 a.2) [] s₁).2.1 = [] → k = hb.length)) ∧
      ((skelReplayUpTo F₀ skSizes [] s).2.1 ≠ [] → k = 0) := by
  set u₁ := skelReplayUpTo F₀ skSizes [] s with hu₁
  obtain ⟨g₁, hg₁, hrest₁⟩ := skelReplayUpTo_prefix hF h₁
  rw [← hu₁] at hg₁ hrest₁
  -- The rest of the sizes, without the sponge.
  obtain ⟨e₁, hb₁⟩ := skelBlind_true hrest₁ []
  rw [List.append_nil] at hb₁
  have hsz : decSizes bytecode (u₁.1 ++ g₁.map Ev.blank) = some a := by
    rw [← ha, hg₁]
    simp only [decSizes, List.mapM_append, mapM_readVal_map_blank]
  by_cases hst : u₁.2.1 = []
  · -- The sizes are known: the body's partial replay goes on from their state.
    rw [hst] at hrest₁
    simp only [skelReplay, Option.some.injEq, Prod.mk.injEq] at hrest₁
    obtain ⟨rfl, rfl⟩ := hrest₁
    set u₂ := skelReplayUpTo F₀ (skBody a.1 a.2) [] u₁.2.2 with hu₂
    obtain ⟨g₂, hg₂, hrest₂⟩ := skelReplayUpTo_prefix hF h₂
    rw [← hu₂] at hg₂ hrest₂
    obtain ⟨e₂, hb₂⟩ := skelBlind_true hrest₂ []
    rw [List.append_nil] at hb₂
    have hsz' : decSizes bytecode u₁.1 = some a := by simpa using hsz
    refine ⟨u₂.1.length, ?_, by rw [hg₂, List.length_append]; omega, fun _ ↦ ⟨rfl, fun h0 ↦ ?_⟩,
      fun h ↦ absurd hst h⟩
    swap
    · rw [h0] at hrest₂
      simp only [skelReplay, Option.some.injEq, Prod.mk.injEq] at hrest₂
      rw [hg₂, ← hrest₂.1, List.append_nil]
    simp only [replayUpToS, ← hu₁, hst, skelBlind, Option.bind_some, List.append_nil, hsz',
      ↓reduceIte, ← hu₂, hb₂, Option.map_some, hg₂, blankFrom_append]
  · -- Stuck in the sizes: the whole body without the sponge.
    obtain ⟨e₂, hb₂⟩ := skelBlind_true h₂ e₁
    refine ⟨0, ?_, Nat.zero_le _, fun h ↦ absurd h hst, fun _ ↦ rfl⟩
    simp only [replayUpToS, ← hu₁, hst, hb₁, Option.bind_some, hsz, ↓reduceIte, hb₂,
      Option.map_some, blankFrom_zero]

/-- The replay of the cut verifier, split at the sizes: the sizes' skeleton, the sizes read off
its history, the body's skeleton at them, the trace read off its history. -/
theorem replayU_cut_split {bytecode : List K} {pd : Digest256} {s : VerifierProgramState}
    {a : Verifier.Layout × ℕ} {tr : WhirTrace} {s' : VerifierProgramState}
    (hrep : replayU F (leanVmProgramCut bytecode pd) s = some ((true, (a, tr)), s')) :
    ∃ hs s₁ hb, skelReplay F skSizes [] s = some (hs, s₁) ∧ decSizes bytecode hs = some a ∧
      skelReplay F (skBody a.1 a.2) [] s₁ = some (hb, s') ∧ decBody a.1 a.2 hb = some tr := by
  obtain ⟨hist, hafter, hsk⟩ := skelReplay_of_replayU F _ s [] hrep
  have hdec := dec_leanVmProgramCut bytecode pd hist _ hafter
  replace hsk := hsk _ (fits_leanVmProgramCut bytecode pd hafter)
  rw [skelReplay_append] at hsk
  obtain ⟨⟨h₁, s₁⟩, hr₁, hsk⟩ := Option.bind_eq_some_iff.mp hsk
  rw [show ctxAfter [] (h₁, s₁).1 = [] from ctxAfter_skelReplay_reads F _ _ _ hr₁] at hsk
  obtain ⟨⟨h₂, s₂⟩, hr₂, he⟩ := Option.map_eq_some_iff.mp hsk
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have l₁ := length_skelReplay F _ _ _ hr₁
  have l₂ := length_skelReplay F _ _ _ hr₂
  unfold decProgram at hdec
  rw [List.take_left' l₁, List.drop_left' l₁] at hdec
  obtain ⟨a', hs, hdec⟩ := Option.bind_eq_some_iff.mp hdec
  obtain ⟨tr', hb, he⟩ := Option.map_eq_some_iff.mp hdec
  simp only [id, Prod.mk.injEq, true_and] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [← l₂, List.take_length] at hb
  exact ⟨h₁, s₁, h₂, hr₁, hs, hr₂, hb⟩

/-- **The partial replay of the cut verifier gives the true trace but in its unknown rounds**:
where the replay of the cut verifier on `F` returns its trace, the partial replay on answers `F`
extends gives the sizes and the roots, and its body's trace is the
true one in shape, high parts, final polynomial and the challenges of its first `knownRounds`
rounds. -/
theorem replayUpToS_cut (hF : ∀ x v, F₀ x = some v → F x = some v) {bytecode : List K}
    {pd : Digest256} {s : VerifierProgramState} {a : Verifier.Layout × ℕ} {tr : WhirTrace}
    {s' : VerifierProgramState}
    (hrep : replayU F (leanVmProgramCut bytecode pd) s = some ((true, (a, tr)), s')) :
    ∃ u t, replayUpToS F₀ bytecode s = some u ∧ u.sizes = a ∧ u.roots = s'.roots ∧
      decBody a.1 a.2 u.body = some t ∧ TraceAgree u.knownRounds t tr := by
  obtain ⟨hs, s₁, hb, h₁, ha, h₂, hd⟩ := replayU_cut_split hrep
  obtain ⟨k, hu, -⟩ := replayUpToS_spec hF h₁ ha h₂
  obtain ⟨t, ht, hag⟩ := decBody_blankFrom (k := k) hd
  exact ⟨_, t, hu, rfl, rfl, ht, hag⟩

end Cut

end
end LeanVM.Protocol.EndToEnd.Sound
