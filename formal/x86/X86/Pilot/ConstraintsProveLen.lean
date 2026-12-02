module

public import X86.Pilot.ConstraintsProveModel
public import X86.Pilot.StackOpenSpec

/-!
# `constraints::prove`: the stream's length along a run

A run only appends to the stream (`len_mono`); `sendAll xs` appends `xs.length` elements (`sendAll_len`); the rounds
three each, keeping the tables' airs (`rounds_len`); the evaluations one per column (`evals_len`); so a run of
`proveM airs zeta` appends `sendsB airs` (`prove_len`). With the transcript's `Cont`, the stream before a move is
short enough for the move's growth (`add_round_poly`'s and `add_scalars`' `fit`).
-/

namespace X86.Pilot.ConstraintsProveLen

open X86 X86.Model X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel
open X86.Pilot.StackOpenSpec (Runs.bind)

@[expose] public section

/-- The messages of round `k` (variable `k`). -/
def pOf (zeta : List V) (k : Nat) (s : RS) : (V × V) × List Tab × V := msgs s.eqr k (zeta.getD k 0) s.tabs s.u

/-- **The round polynomial** of variable `k`. -/
def hOf (zeta : List V) (k : Nat) (s : RS) : List V :=
  roundPoly (pOf zeta k s).1.1 (pOf zeta k s).1.2 (zeta.getD k 0) s.claim (pOf zeta k s).2.2

/-- **The next state** from the challenge `r`. -/
def nxt (zeta : List V) (k : Nat) (s : RS) (r : V) : RS :=
  ⟨(pOf zeta k s).2.1.map (bindStep k (zeta.getD k 0) r), shrink s.eqr, s.chi.set k r,
    PolyEval.polyEval StackOpenModel.gS (hOf zeta k s) r, mulE (pOf zeta k s).2.2 r⟩

theorem roundM_eq (zeta : List V) (k : Nat) (s : RS) :
    roundM zeta k s = (Mv.sendAll [(hOf zeta k s).getD 0 0, (hOf zeta k s).getD 2 0, (hOf zeta k s).getD 3 0]).bind
      fun _ => (Mv.grindE 0).bind fun _ => Mv.sampleE.bind fun r => Mv.ret (nxt zeta k s r) := rfl

/-- The sends of `proveM airs zeta`: three per round, one per column. -/
def sendsB (airs : List Air) : Nat := 3 * maxTau airs + (airs.map fun a => a.cols.length).sum

theorem len_mono {α : Type} {P : Mv α} {s s' : PS} {a : α} (h : Runs P s a s') :
    s.stream.length ≤ s'.stream.length := by
  induction h with
  | ret => exact Nat.le_refl _
  | send _ _ ih => simp only [PS.send, List.length_append] at ih; omega
  | sampleHeld _ _ ih => exact ih
  | sampleNew _ _ ih => exact ih
  | grind0 _ ih => exact ih
  | grindN _ _ _ _ _ ih => simp only [PS.grind, List.length_append] at ih; omega
  | grindS _ _ _ _ _ ih => simp only [PS.grind, List.length_append] at ih; omega
  | hint _ ih => exact ih

theorem sendAll_len : ∀ (xs : List V) {s s' : PS}, Runs (Mv.sendAll xs) s () s' →
    s'.stream.length = s.stream.length + xs.length
  | [], _, _, h => by cases h; rfl
  | x :: xs, s, s', h => by
    cases h with
    | send _ h =>
      rw [sendAll_len xs h]
      simp only [PS.send, List.length_append, List.length_cons, List.length_nil]
      omega

theorem sendAll_bind_len {α : Type} (xs : List V) {f : Unit → Mv α} {s s' : PS} {a : α}
    (h : Runs ((Mv.sendAll xs).bind f) s a s') : s.stream.length + xs.length ≤ s'.stream.length := by
  obtain ⟨_, s1, h1, h2⟩ := Runs.bind h
  rw [← sendAll_len xs h1]
  exact len_mono h2

theorem msgs_air (eqr : List V) (m : Nat) (zm : V) : ∀ (tabs : List Tab) (acc : (V × V) × List Tab × V),
    ((tabs.foldl (msgStep eqr m zm) acc).2.1.map Tab.air) = acc.2.1.map Tab.air ++ tabs.map Tab.air
  | [], _ => by simp
  | t :: ts, acc => by
    rw [List.foldl_cons, msgs_air eqr m zm ts]
    unfold msgStep
    split <;> simp [Tab.message]

theorem bindStep_air (m : Nat) (zm r : V) (t : Tab) : (bindStep m zm r t).air = t.air := by
  unfold bindStep
  by_cases h : m < t.air.tau <;> simp [h, Tab.bind]

theorem rounds_len (zeta : List V) : ∀ (k : Nat) {s : RS} {σ σ' : PS} {s' : RS}, Runs (roundsM zeta k s) σ s' σ' →
    σ'.stream.length = σ.stream.length + 3 * k ∧ s'.tabs.map Tab.air = s.tabs.map Tab.air
  | 0, s, σ, σ', s', h => by
    cases h
    exact ⟨by omega, rfl⟩
  | k + 1, s, σ, σ', s', h => by
    obtain ⟨s1, σ1, h1, h2⟩ := Runs.bind h
    obtain ⟨e2, a2⟩ := rounds_len zeta k h2
    have hr := roundM_eq zeta k s
    rw [hr] at h1
    obtain ⟨_, σa, ha, hb⟩ := Runs.bind h1
    obtain ⟨_, σb, hg, hc⟩ := Runs.bind hb
    obtain ⟨r, σc, hs, hd⟩ := Runs.bind hc
    have e1 := sendAll_len _ ha
    simp only [List.length_cons, List.length_nil] at e1
    have eg : σb = σa := by
      cases hg with
      | grind0 h => cases h; rfl
      | grindN hb _ _ _ _ => exact absurd hb (Nat.lt_irrefl 0)
    have es : σc.stream = σb.stream := by
      cases hs with
      | sampleHeld _ h => cases h; rfl
      | sampleNew _ h => cases h; rfl
    obtain ⟨rfl, rfl⟩ : s1 = nxt zeta k s r ∧ σ1 = σc := by cases hd; exact ⟨rfl, rfl⟩
    refine ⟨by rw [e2, es, eg, e1]; omega, ?_⟩
    rw [a2]
    show List.map Tab.air ((pOf zeta k s).2.1.map (bindStep k (zeta.getD k 0) r)) = _
    rw [List.map_map]
    rw [show (Tab.air ∘ bindStep k (zeta.getD k 0) r) = Tab.air from funext (bindStep_air k (zeta.getD k 0) r),
      pOf, msgs, msgs_air]
    simp

theorem evals_len (chi : List V) : ∀ (ts : List Tab) {σ σ' : PS} {e : List V}, Runs (evalsM chi ts) σ e σ' →
    σ'.stream.length = σ.stream.length + (ts.map fun t => t.air.cols.length).sum
  | [], σ, σ', e, h => by cases h; simp
  | t :: ts, σ, σ', e, h => by
    obtain ⟨_, σ1, h1, h2⟩ := Runs.bind h
    obtain ⟨_, σ2, h3, h4⟩ := Runs.bind h2
    cases h4
    rw [evals_len chi ts h3, sendAll_len _ h1]
    simp only [eqSums, List.length_map, List.map_cons, List.sum_cons]
    omega

/-- **A run of `prove`** appends `sendsB airs` elements to the stream. -/
theorem prove_len {airs : List Air} {zeta : List V} {s0 s' : PS} {r : List V × List V}
    (h : Runs (proveM airs zeta) s0 r s') : s'.stream.length = s0.stream.length + sendsB airs := by
  obtain ⟨s1, σ1, h1, h2⟩ := Runs.bind h
  obtain ⟨_, σ2, h3, h4⟩ := Runs.bind h2
  cases h4
  obtain ⟨e1, a1⟩ := rounds_len zeta _ h1
  rw [evals_len _ _ h3, e1]
  have hc : (s1.tabs.map fun t => t.air.cols.length) = airs.map fun a => a.cols.length := by
    rw [show (fun t : Tab => t.air.cols.length) = (fun a : Air => a.cols.length) ∘ Tab.air from rfl,
      ← List.map_map, a1]
    simp [rs0, Tab.new]
  rw [hc]
  unfold sendsB
  omega

end

end X86.Pilot.ConstraintsProveLen
