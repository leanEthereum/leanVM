module

public import LeanVM.Protocol.EndToEnd.Sound.ReplayUpTo
public import LeanVM.Protocol.EndToEnd.Sound.Targets

/-!
# Targets at a skeleton's challenges

A skeleton's replay draws its challenges from permutations: a grind's from its nonce's, a sample's
from its squeeze's when no grind's challenge waits (`opChalIn`). The target of the operation at
index `m` (`skTarget`) is that permutation's input on the replay of the operations before it, with
the operation's proof of work and a bad set read off the events before it. It persists as the log
grows (`skTarget_mono`).

* `PowOk`: along the replay of a program's skeleton, every grind passes (`powOk_of_replayU`).
* `hitPast_of_skTarget`: without failure, where the replay of a skeleton on the log's answers
  returns from a state holding the answer of an entry, a challenge drawn past the adversary's log
  `ℓ₀` that passes its proof of work and lies in its bad set is a hit of its target. The challenge
  is drawn past `ℓ₀` where the entry the replay starts from is past `ℓ₀`, or an input at or
  before its permutation's is missing from `ℓ₀`.
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom

@[expose] public section

/-! ## The targets -/

section Targets

variable (F : KeccakState → Option KeccakState)

/-- **The permutation input an operation draws its challenge from**: a grind's nonce permutation, a
squeeze's permutation where no grind's challenge waits. -/
def opChalIn : Op → VerifierProgramState → Option KeccakState
  | .grind _, s => match takeScalar s.proof, s.sponge.ground with
    | some (n, _), none => (absorb (m := Option) F s.sponge n dsPowNonce).map duplexInput
    | _, _ => none
  | .sample, s => match s.sponge.ground with
    | none => some (duplexInput s.sponge)
    | some _ => none
  | _, _ => none

/-- The permutation inputs an operation makes before its challenge's: a grind's nonce absorption. -/
def opPreIn : Op → VerifierProgramState → List KeccakState
  | .grind _, s => absorbIn s.sponge
  | _, _ => []

/-- An operation's proof of work: a grind's bits, none otherwise. -/
def opBits : Op → ℕ
  | .grind b => b
  | _ => 0

/-- **The target of the operation at index `m`** of the skeleton `sk`: its challenge's permutation
input on the replay of the operations before it, its proof of work, and the bad set `bad` of the
events before it. -/
def skTarget (sk : List Op) (cs : List E) (s : VerifierProgramState) (m : ℕ)
    (bad : List Ev → Finset E) : Option GrindTarget :=
  (skelReplay F (sk.take m) cs s).bind fun r ↦ sk[m]?.bind fun op ↦
    (opChalIn F op r.2).map fun t ↦ ⟨t, opBits op, bad r.1⟩

end Targets

variable {F F' : KeccakState → Option KeccakState}

theorem opChalIn_mono (hF : ∀ x v, F x = some v → F' x = some v) {op : Op}
    {s : VerifierProgramState} {t : KeccakState} (h : opChalIn F op s = some t) :
    opChalIn F' op s = some t := by
  cases op with
  | grind b =>
    simp only [opChalIn] at h ⊢
    split at h
    · obtain ⟨sp, hsp, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [absorb_mono hsp hF, Option.map_some]
    · cases h
  | sample => exact h
  | read => cases h
  | commit _ _ _ => cases h
  | query _ _ _ => cases h

/-- **A target persists on more answers.** -/
theorem skTarget_mono (hF : ∀ x v, F x = some v → F' x = some v) {sk : List Op} {cs : List E}
    {s : VerifierProgramState} {m : ℕ} {bad : List Ev → Finset E} {g : GrindTarget}
    (h : skTarget F sk cs s m bad = some g) : skTarget F' sk cs s m bad = some g := by
  unfold skTarget at h ⊢
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨op, hop, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [skelReplay_mono hF hr, Option.bind_some, hop, Option.bind_some, opChalIn_mono hF ht,
    Option.map_some]

/-- **Answers that agree on a replay's inputs give the same replay.** -/
theorem skelReplay_congr : ∀ {sk : List Op} {cs : List E} {s : VerifierProgramState},
    (∀ x ∈ skelIn F sk cs s, F' x = F x) → skelReplay F' sk cs s = skelReplay F sk cs s
  | [], _, _, _ => rfl
  | op :: sk, cs, s, h => by
    have hop : opStep F' op cs s = opStep F op cs s :=
      opStep_congr op cs s fun x hx ↦ h x (by simp only [skelIn]; exact List.mem_append_left _ hx)
    rw [skelReplay_cons, skelReplay_cons, hop]
    rcases hr : opStep F op cs s with _ | r
    · rfl
    · simp only [Option.bind_some]
      rw [skelReplay_congr fun x hx ↦ h x (by
        simp only [skelIn, hr]; exact List.mem_append_right _ hx)]

/-- **The inputs of a replay through a prefix**: those of the prefix, then those of the rest from
where the prefix ends. -/
theorem skelIn_take_drop : ∀ {sk : List Op} {cs : List E} {s : VerifierProgramState} {m : ℕ}
    {h₁ : List Ev} {s₁ : VerifierProgramState}, skelReplay F (sk.take m) cs s = some (h₁, s₁) →
    skelIn F sk cs s = skelIn F (sk.take m) cs s ++ skelIn F (sk.drop m) (ctxAfter cs h₁) s₁
  | sk, cs, s, 0, h₁, s₁, h => by
    simp only [List.take_zero, skelReplay, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [skelIn]
  | [], cs, s, m + 1, h₁, s₁, h => by
    simp only [List.take_nil, skelReplay, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [skelIn]
  | op :: sk, cs, s, m + 1, h₁, s₁, h => by
    rw [List.take_succ_cons, skelReplay_cons] at h
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨h', s'⟩, h', he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [skelIn_cons_of_step F hr, List.take_succ_cons, skelIn_cons_of_step F hr,
      skelIn_take_drop h', List.drop_succ_cons, List.append_assoc, ctxAfter_cons]

/-- An operation's inputs: those before its challenge's, then its challenge's. -/
theorem opIn_eq_of_chalIn {op : Op} {cs : List E} {s : VerifierProgramState} {t : KeccakState}
    (h : opChalIn F op s = some t) : opIn F op cs s = opPreIn op s ++ [t] := by
  cases op with
  | grind b =>
    simp only [opChalIn] at h
    simp only [opIn, opPreIn]
    split at h
    · rename_i n rest hs hg
      obtain ⟨sp, hsp, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [hs, hg, hsp]
    · cases h
  | sample =>
    simp only [opChalIn] at h
    rcases hg : s.sponge.ground with _ | c <;> simp only [hg, reduceCtorEq] at h
    simp only [opIn, opPreIn, squeezeIn, hg, List.nil_append, Option.some.inj h]
  | read => cases h
  | commit _ _ _ => cases h
  | query _ _ _ => cases h

/-! ## The proofs of work along a replay -/

section Pow

variable (F)

/-- **An operation's proof of work passes** on the answers `F`, from the state `s`. -/
def GrindPass : Op → VerifierProgramState → Prop
  | .grind bits, s => ∀ n rest c, takeScalar s.proof = some (n, rest) → s.sponge.ground = none →
      absorbNonce (m := Option) F s.sponge n = some c → powOk bits c.1 = true
  | _, _ => True

/-- **Every proof of work passes along a skeleton's replay.** -/
def PowOk : List Op → List E → VerifierProgramState → Prop
  | [], _, _ => True
  | op :: sk, cs, s => GrindPass F op s ∧ ∀ r, opStep F op cs s = some r →
      PowOk sk (ctxStep cs r.1) r.2

variable {F}

/-- **Along the replay of a program's skeleton, every proof of work passes**: where the program's
replay returns, and a skeleton it performs along a history replays to that history. -/
theorem powOk_of_replayU {α : Type} : ∀ (p : VerifierProgram α) (s : VerifierProgramState)
    (cs : List E) (h : List Ev) (sk : List Op) {a : α} {s' s'' : VerifierProgramState},
    replayU F p s = some (a, s') → Fits cs p h sk → skelReplay F sk cs s = some (h, s'') →
      PowOk F sk cs s
  | _, _, _, [], sk, _, _, _, _, hf, _ => by
    rw [Fits] at hf
    subst hf
    trivial
  | _, _, _, _ :: _, [], _, _, _, _, hf, _ => by
    rw [Fits] at hf
    exact hf.elim
  | p, s, cs, e :: h, op :: sk, a, s', s'', hx, hf, hr => by
    rw [Fits] at hf
    obtain ⟨hop, p', hp', hf⟩ := hf
    rw [skelReplay_cons] at hr
    obtain ⟨r, hstep, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨⟨h', s₂⟩, hr', he⟩ := Option.map_eq_some_iff.mp hr
    simp only [Prod.mk.injEq, List.cons.injEq] at he
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
    -- The program's replay goes on from the step's state with the continuation at its event.
    have key : ∀ (q : VerifierProgram α), replayU F q r.2 = some (a, s') → p.after [r.1] = some q →
        PowOk F sk (ctxStep cs r.1) r.2 := fun q hq hpq ↦
      powOk_of_replayU q r.2 _ h' sk hq (by rw [hp'] at hpq; cases hpq; exact hf) hr'
    cases p with
    | ret _ => cases op <;> exact hop.elim
    | fail => cases op <;> exact hop.elim
    | read k =>
      cases op <;> try exact hop.elim
      refine ⟨trivial, fun r' hr'' ↦ ?_⟩
      rw [hstep] at hr''
      cases hr''
      simp only [opStep] at hstep
      simp only [replayU] at hx
      split at hstep
      · rename_i x rest hs hg
        obtain ⟨sp, hsp, rfl⟩ := Option.map_eq_some_iff.mp hstep
        simp only [hs, hg, hsp, Option.bind_some] at hx
        exact key _ hx (by simp [VerifierProgram.after])
      · cases hstep
    | sample k =>
      cases op <;> try exact hop.elim
      refine ⟨trivial, fun r' hr'' ↦ ?_⟩
      rw [hstep] at hr''
      cases hr''
      simp only [opStep] at hstep
      simp only [replayU] at hx
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hstep
      simp only [hc, Option.bind_some] at hx
      exact key _ hx (by simp [VerifierProgram.after])
    | grind bits k =>
      cases op <;> try exact hop.elim
      rename_i bits'
      obtain rfl : bits = bits' := hop
      simp only [opStep] at hstep
      simp only [replayU] at hx
      split at hstep
      · rename_i n rest hs hg
        obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hstep
        simp only [hs, hg, hc, Option.bind_some] at hx
        split_ifs at hx with hp
        refine ⟨fun n' rest' c' hs' _ hc' ↦ ?_, fun r' hr'' ↦ ?_⟩
        · rw [hs] at hs'
          cases hs'
          rw [hc] at hc'
          cases hc'
          exact hp
        · simp only [opStep, hs, hg, hc, Option.map_some, Option.some.injEq] at hr''
          subst hr''
          exact key _ hx (by simp [VerifierProgram.after])
      · cases hstep
    | commit height width row k =>
      cases op <;> try exact hop.elim
      rename_i height' width' row'
      obtain ⟨rfl, rfl, rfl⟩ : height = height' ∧ width = width' ∧ row = row' := hop
      refine ⟨trivial, fun r' hr'' ↦ ?_⟩
      rw [hstep] at hr''
      cases hr''
      simp only [opStep] at hstep
      simp only [replayU] at hx
      split at hstep
      · rename_i root rest hs hg
        obtain ⟨sp0, hsp0, hstep⟩ := Option.bind_eq_some_iff.mp hstep
        obtain ⟨sp1, hsp1, rfl⟩ := Option.map_eq_some_iff.mp hstep
        simp only [hs, hg, hsp0, hsp1, Option.bind_some] at hx
        exact key _ hx (by simp [VerifierProgram.after])
      · cases hstep
    | query i ps k =>
      cases op <;> try exact hop.elim
      rename_i i' depth count
      obtain ⟨rfl, rfl⟩ : i = i' ∧ ps = positionsOf depth count count cs.reverse := hop
      refine ⟨trivial, fun r' hr'' ↦ ?_⟩
      rw [hstep] at hr''
      cases hr''
      simp only [opStep] at hstep
      simp only [replayU] at hx
      split at hstep
      · rename_i root height width row hroot
        obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hstep
        simp only [hroot, ho] at hx
        exact key _ hx (by simp [VerifierProgram.after])
      · cases hstep

/-- **The proof of work of the operation at index `m` passes**, along a replay with every proof of
work passing. -/
theorem grindPass_of_powOk : ∀ {sk : List Op} {cs : List E} {s : VerifierProgramState} {m : ℕ}
    {h₁ : List Ev} {s₁ : VerifierProgramState} {op : Op}, PowOk F sk cs s →
    skelReplay F (sk.take m) cs s = some (h₁, s₁) → sk[m]? = some op → GrindPass F op s₁
  | [], _, _, _, _, _, _, _, _, hop => by simp at hop
  | op' :: sk, cs, s, 0, h₁, s₁, op, hp, hr, hop => by
    simp only [List.take_zero, skelReplay, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hop
    subst hop
    exact hp.1
  | op' :: sk, cs, s, m + 1, h₁, s₁, op, hp, hr, hop => by
    rw [List.take_succ_cons, skelReplay_cons] at hr
    obtain ⟨r, hstep, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨⟨h', s'⟩, hr', he⟩ := Option.map_eq_some_iff.mp hr
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    simp only [List.getElem?_cons_succ] at hop
    exact grindPass_of_powOk (hp.2 r hstep) hr' hop

end Pow

/-! ## A hit of a target -/

/-- **A chain from before its middle**: an input `x` of a chain is first answered at some `j` past
its start, and the inputs before it before `j`. -/
theorem ChainTo.before {ℓ : Log 4} : ∀ {i i' : ℕ} (pre : List KeccakState) {x : KeccakState}
    {post : List KeccakState}, ChainTo ℓ i (pre ++ x :: post) i' →
      ∃ j, i < j ∧ FirstAt ℓ j x ∧ ∀ y ∈ pre, ∃ j', j' < j ∧ FirstAt ℓ j' y
  | i, i', [], x, post, h => by
    obtain ⟨j, hij, hj, -⟩ := h
    exact ⟨j, hij, hj, fun _ hy ↦ by simp at hy⟩
  | i, i', z :: pre, x, post, h => by
    obtain ⟨j₁, hij₁, hj₁, h⟩ := h
    obtain ⟨j, hj₁j, hj, hpre⟩ := ChainTo.before pre h
    refine ⟨j, by omega, hj, fun y hy ↦ ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨j₁, hj₁j, hj₁⟩
    · exact hpre y hy

/-- An input missing from a prefix of the log is first answered past it. -/
theorem le_of_firstAt_none {ℓ₀ ℓ : Log 4} (hpre : ℓ₀ <+: ℓ) {j : ℕ} {x : KeccakState}
    (hj : FirstAt ℓ j x) (hx : lookF ℓ₀ x = none) : ℓ₀.length ≤ j := by
  by_contra hlt
  push Not at hlt
  have htake := hj.lookF_take hlt
  rw [← List.prefix_iff_eq_take.mp hpre, hx] at htake
  obtain ⟨hjl, v, hej, hn⟩ := hj
  rw [(lookF_eq_some_iff _ x v).mpr ⟨j, hjl, hej, hn⟩] at htake
  cases htake

variable {X : Type} {σ : Seeds X} {ℓ : Log 4}

/-- **A challenge drawn past the adversary's log in its bad set hits its target**: without failure,
where the replay of `sk` on the log's answers returns from a state holding the answer of an entry,
the operation at index `m` draws its challenge from the answer `u` at `t`, an input missing from
`ℓ₀` comes at or before `t` among the replay's inputs, and `u` passes the operation's proof of work
with its challenge in the bad set of the events before it, then the target `skTarget` read through
any family `T` is hit past `ℓ₀`. -/
theorem hitPast_of_skTarget (hf : ¬ Fail σ.refsOf ℓ) {ℓ₀ : Log 4} (hpre : ℓ₀ <+: ℓ) {sk : List Op}
    {cs : List E} {s : VerifierProgramState} {h : List Ev} {s' : VerifierProgramState} {i₀ : ℕ}
    (hr : skelReplay (lookF ℓ) sk cs s = some (h, s')) (hs : OutAt ℓ i₀ s.sponge.state) {m : ℕ}
    {op : Op} (hop : sk[m]? = some op) {h₁ : List Ev} {s₁ : VerifierProgramState}
    (h₁r : skelReplay (lookF ℓ) (sk.take m) cs s = some (h₁, s₁)) {t u : KeccakState}
    (ht : opChalIn (lookF ℓ) op s₁ = some t) (hu : lookF ℓ t = some u)
    (hfresh : ℓ₀.length ≤ i₀ ∨ ∃ xm ∈ skelIn (lookF ℓ) (sk.take m) cs s ++ opPreIn op s₁ ++ [t],
      lookF ℓ₀ xm = none) (bad : List Ev → Finset E)
    (hpow : powOk (opBits op) (Keccak.lane u 3) = true) (hbad : challengeOf u ∈ bad h₁)
    {ι : Type} (T : Log 4 → ι → Option GrindTarget) (i : ι)
    (hT : ∀ ℓ', ℓ₀ <+: ℓ' → ℓ' <+: ℓ → i₀ < ℓ'.length →
      T ℓ' i = skTarget (lookF ℓ') sk cs s m bad) :
    HitPastG (GrindTargetHit T) ℓ₀.length ℓ := by
  obtain ⟨i', hc, -⟩ := skel_chainTo hf hr hs
  -- The replay's inputs: the prefix's, the operation's before its challenge's, its challenge's.
  have hd : sk.drop m = op :: sk.drop (m + 1) := by
    obtain ⟨hm, he⟩ := List.getElem?_eq_some_iff.mp hop
    rw [List.drop_eq_getElem_cons hm, he]
  have hrd : skelReplay (lookF ℓ) (sk.drop m) (ctxAfter cs h₁) s₁ ≠ none := by
    have hsp := skelReplay_append (lookF ℓ) (sk.take m) (sk.drop m) cs s
    rw [List.take_append_drop, hr, h₁r, Option.bind_some] at hsp
    intro hn
    rw [hn] at hsp
    cases hsp
  rw [hd, skelReplay_cons] at hrd
  obtain ⟨r, hst⟩ : ∃ r, opStep (lookF ℓ) op (ctxAfter cs h₁) s₁ = some r := by
    rcases hst : opStep (lookF ℓ) op (ctxAfter cs h₁) s₁ with _ | r
    · rw [hst] at hrd
      exact absurd rfl hrd
    · exact ⟨r, rfl⟩
  have hsplit : skelIn (lookF ℓ) sk cs s =
      (skelIn (lookF ℓ) (sk.take m) cs s ++ opPreIn op s₁) ++
        t :: skelIn (lookF ℓ) (sk.drop (m + 1)) (ctxStep (ctxAfter cs h₁) r.1) r.2 := by
    rw [skelIn_take_drop h₁r, hd, skelIn_cons_of_step _ hst, opIn_eq_of_chalIn ht]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hsplit] at hc
  obtain ⟨j, hi₀j, hj, hbefore⟩ := ChainTo.before _ hc
  have hk : ℓ₀.length ≤ j := by
    rcases hfresh with hfresh | ⟨xm, hxm, hmiss⟩
    · omega
    rcases List.mem_append.mp hxm with hxm | hxm
    · obtain ⟨j', hj'j, hj'⟩ := hbefore xm hxm
      have := le_of_firstAt_none hpre hj' hmiss
      omega
    · rw [List.mem_singleton] at hxm
      subst hxm
      exact le_of_firstAt_none hpre hj hmiss
  have hpre' : ℓ₀ <+: ℓ.take j := by
    rw [List.prefix_iff_eq_take.mp hpre]
    exact List.take_prefix_take_left hk
  have hagree : ∀ y ∈ skelIn (lookF ℓ) (sk.take m) cs s ++ opPreIn op s₁,
      lookF (ℓ.take j) y = lookF ℓ y := fun y hy ↦ by
    obtain ⟨j', hj'j, hj'⟩ := hbefore y hy
    exact hj'.lookF_take hj'j
  -- The target on the log before the entry is the true one.
  have h₁r' : skelReplay (lookF (ℓ.take j)) (sk.take m) cs s = some (h₁, s₁) := by
    rw [skelReplay_congr fun y hy ↦ hagree y (List.mem_append_left _ hy)]
    exact h₁r
  have ht' : opChalIn (lookF (ℓ.take j)) op s₁ = some t := by
    cases op with
    | grind b =>
      simp only [opChalIn] at ht ⊢
      rcases hs' : takeScalar s₁.proof with _ | ⟨n, rest⟩ <;>
        rcases hg : s₁.sponge.ground with _ | c <;> simp only [hs', hg, reduceCtorEq] at ht ⊢
      rw [absorb_congr n dsPowNonce fun y hy ↦ hagree y (List.mem_append_right _ (by
        simpa [opPreIn] using hy))]
      exact ht
    | sample => exact ht
    | read => cases ht
    | commit _ _ _ => cases ht
    | query _ _ _ => cases ht
  have hTj : T (ℓ.take j) i = some ⟨t, opBits op, bad h₁⟩ := by
    rw [hT _ hpre' (List.take_prefix _ _) (by rw [List.length_take]; exact lt_min hi₀j (hi₀j.trans hj.1)),
      skTarget, h₁r', Option.bind_some, hop, Option.bind_some, ht', Option.map_some]
  obtain ⟨hjl, v, hej, hn⟩ := hj
  have hv : v = u := by
    have := (lookF_eq_some_iff ℓ t v).mpr ⟨j, hjl, hej, hn⟩
    rw [hu] at this
    exact (Option.some.inj this).symm
  subst hv
  exact ⟨j, hk, hjl, t, v, hej, i, _, hTj, rfl, hpow, hbad⟩

end
end LeanVM.Protocol.EndToEnd.Sound
