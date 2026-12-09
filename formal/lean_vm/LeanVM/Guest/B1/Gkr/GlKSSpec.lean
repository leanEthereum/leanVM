/-
  LeanVM.Guest.B1.Gkr.GlKSSpec

  A radix-four step's sponge as chains of permutations: its rounds', its children's, its records' and its next
  slot's states.
-/

module

public import LeanVM.Guest.B1.Gkr.VbgKDefs
public import LeanVM.Guest.B1.KeccakGkr.LayerChainK
import LeanVM.Guest.B1.Common.Run
import LeanVM.Guest.B1.Gkr.GlLayerS

/-!
# A step's sponge, as chains

From a sponge `s` with nothing waiting, a step's rounds permute in one chain from `s.perm` (`gkOuts`), each round's
four words waiting (`gkObs`); the children's three blocks and the second squeeze continue it (`gkKids`).

* `gkrRun_chain`: rounds from a state with nothing waiting are their chain's challenges and leave its end.
* `gkRunL_chain`: a step's first `n` rounds are the first `n` of its chain.
* `gkStep_kids`: the next point is the children's last two challenges, then the rounds'; the next sponge's state is
  the second squeeze's (`gkK4`).
* `mem_specWords`: a chain cell's Spec word is its permutation's output's (`chainOuts` of the scalars it takes).
* `chainOuts_take`, `chainOuts_drop`, `chainEndState_eq`: chains in pieces.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.VerifySub (chainOuts chainLast chainOuts_append chainOuts_length)

@[expose] public section

/-- Words waiting with the observe tag. -/
def gkObs (l : List E) : List (E × ℕ) := l.map (·, dsObserve)

/-! ## Chains in pieces -/

theorem chainLast_cons (S : KeccakState) (P : List (E × ℕ)) (Ps : List (List (E × ℕ))) :
    chainLast S (P :: Ps) = chainLast (⟨S, P⟩ : Fs).perm Ps :=
  List.getLastD_cons ..

theorem chainOuts_take : ∀ (S : KeccakState) (Ps : List (List (E × ℕ))) (n : ℕ),
    chainOuts S (Ps.take n) = (chainOuts S Ps).take n
  | _, [], _ => by simp [chainOuts]
  | _, _ :: _, 0 => rfl
  | S, P :: Ps, n + 1 => by
    rw [List.take_succ_cons, chainOuts, chainOuts, List.take_succ_cons, chainOuts_take]

theorem chainOuts_drop : ∀ (S : KeccakState) (Ps : List (List (E × ℕ))) (n : ℕ),
    chainOuts (chainLast S (Ps.take n)) (Ps.drop n) = (chainOuts S Ps).drop n
  | _, [], _ => by simp [chainOuts]
  | _, _ :: _, 0 => rfl
  | S, P :: Ps, n + 1 => by
    rw [List.take_succ_cons, chainLast_cons, List.drop_succ_cons, chainOuts, List.drop_succ_cons,
      chainOuts_drop]

/-- **A chain's output is the last state of its scalars' chain.** -/
theorem chainEndState_eq {σ : Val} : ∀ (S : KeccakState) (ps : List PermSpec),
    chainEndState σ S ps = chainLast S (ps.map (PermSpec.pend σ))
  | _, [] => rfl
  | S, p :: ps => by
    rw [chainEndState, chainEndState_eq, List.map_cons, chainLast_cons]
    rfl

/-! ## The Spec's words of chains, by position -/

theorem mem_chainSpecWords {σ : Val} : ∀ {S : KeccakState} {ps : List PermSpec} {q : V × E},
    q ∈ chainSpecWords σ S ps → ∃ r p, ps[r]? = some p ∧
      (q = (p.c, challengeOf ((chainOuts S (ps.map (PermSpec.pend σ))).getD r default)) ∨
        q = (p.d, powCell ((chainOuts S (ps.map (PermSpec.pend σ))).getD r default)))
  | _, [], _, h => by simp [chainSpecWords] at h
  | S, p :: ps, q, h => by
    rw [chainSpecWords] at h
    have e0 : (chainOuts S ((p :: ps).map (PermSpec.pend σ))).getD 0 default = p.out σ S := by
      rw [List.map_cons, chainOuts, List.getD_cons_zero, PermSpec.out]
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, p, rfl, Or.inl (by rw [e0])⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, p, rfl, Or.inr (by rw [e0])⟩
    obtain ⟨r, p', hp, hq⟩ := mem_chainSpecWords h
    refine ⟨r + 1, p', by simpa using hp, ?_⟩
    rw [List.map_cons, chainOuts, List.getD_cons_succ, ← PermSpec.out]
    exact hq

theorem mem_specWordsFrom {σ : Val} {S : ℕ → KeccakState} : ∀ {n : ℕ} {cs : List (List PermSpec)} {q : V × E},
    q ∈ specWordsFrom σ S n cs → ∃ k ps, cs[k]? = some ps ∧ q ∈ chainSpecWords σ (S (n + k)) ps
  | _, [], _, h => by simp [specWordsFrom] at h
  | n, c :: cs, q, h => by
    rw [specWordsFrom] at h
    rcases List.mem_append.mp h with h | h
    · exact ⟨0, c, rfl, h⟩
    · obtain ⟨k, ps, hk, hq⟩ := mem_specWordsFrom h
      exact ⟨k + 1, ps, by simpa using hk, by rw [show n + (k + 1) = n + 1 + k by omega]; exact hq⟩

/-- **A Spec word of chains** is a permutation's challenge cell or second cell, with its output's word. -/
theorem mem_specWords {σ : Val} {S : ℕ → KeccakState} {cs : List (List PermSpec)} {q : V × E}
    (h : q ∈ specWords σ S cs) : ∃ k ps, cs[k]? = some ps ∧ ∃ r p, ps[r]? = some p ∧
      (q = (p.c, challengeOf ((chainOuts (S k) (ps.map (PermSpec.pend σ))).getD r default)) ∨
        q = (p.d, powCell ((chainOuts (S k) (ps.map (PermSpec.pend σ))).getD r default))) := by
  obtain ⟨k, ps, hk, hq⟩ := mem_specWordsFrom h
  rw [Nat.zero_add] at hq
  exact ⟨k, ps, hk, mem_chainSpecWords hq⟩

/-! ## Rounds -/

/-- **Rounds from a state with nothing waiting** are their chain's challenges, and leave its end with nothing
waiting. -/
theorem gkrRun_chain : ∀ (cs : List (List E)) (es : List E) (claim : E) (S : KeccakState),
    cs.length ≤ es.length → (∀ c ∈ cs, c.length ≤ 4) →
    (gkrRun cs es claim ⟨S, []⟩).1 = (chainOuts S (cs.map gkObs)).map challengeOf ∧
      (gkrRun cs es claim ⟨S, []⟩).2.2 = ⟨chainLast S (cs.map gkObs), []⟩
  | [], _, _, _, _, _ => by simp [gkrRun, chainOuts, chainLast]
  | _ :: _, [], _, _, h, _ => by simp at h
  | c :: cs, e :: es, claim, S, h, h4 => by
    have hs : (⟨S, []⟩ : Fs).absorbAll c dsObserve = ⟨S, gkObs c⟩ := by
      rw [absorbAll_short _ _ _ (by simpa using h4 c List.mem_cons_self), List.nil_append]
      rfl
    obtain ⟨h1, h2⟩ := gkrRun_chain cs es (polyEval ((claim + e * sumE c) :: c)
      (challengeOf (⟨S, gkObs c⟩ : Fs).perm)) (⟨S, gkObs c⟩ : Fs).perm (by simpa using h)
      fun c' hc => h4 c' (List.mem_cons_of_mem _ hc)
    simp only [gkrRun, hs, Fs.squeeze, List.map_cons, chainOuts, h1, h2, chainLast_cons, and_self]

/-- **A step's rounds' chain**: the states its rounds' permutations write from `s.perm`. -/
def gkOuts (s : Fs) (D : GkStepD) : List KeccakState := chainOuts s.perm (D.cs.map gkObs)

/-- The state after a step's rounds. -/
def gkEnd (s : Fs) (D : GkStepD) : KeccakState := chainLast s.perm (D.cs.map gkObs)

/-- **The states a step's children's blocks and its second squeeze write**, after its rounds. -/
def gkKids (s : Fs) (D : GkStepD) : List KeccakState :=
  chainOuts (gkEnd s D) [gkObs D.ch0, gkObs D.ch1, gkObs D.ch2, []]

/-- The first child block's state. -/
def gkK1 (s : Fs) (D : GkStepD) : KeccakState := (⟨gkEnd s D, gkObs D.ch0⟩ : Fs).perm

/-- The second child block's state. -/
def gkK2 (s : Fs) (D : GkStepD) : KeccakState := (⟨gkK1 s D, gkObs D.ch1⟩ : Fs).perm

/-- The third child block's state: the first squeeze's. -/
def gkK3 (s : Fs) (D : GkStepD) : KeccakState := (⟨gkK2 s D, gkObs D.ch2⟩ : Fs).perm

/-- The second squeeze's state. -/
def gkK4 (s : Fs) (D : GkStepD) : KeccakState := (⟨gkK3 s D, []⟩ : Fs).perm

theorem gkKids_eq (s : Fs) (D : GkStepD) : gkKids s D = [gkK1 s D, gkK2 s D, gkK3 s D, gkK4 s D] := rfl

variable {s : Fs} {st : GkrState} {D : GkStepD}

theorem gkOuts_length : (gkOuts s D).length = D.cs.length := by
  rw [gkOuts, chainOuts_length, List.length_map]

/-- **A step's first `n` rounds are the first `n` of its chain**, from a sponge with nothing waiting. -/
theorem gkRunL_chain (h : D.Ok s st 2) (n : ℕ) :
    (gkRunL s st D n).1 = ((gkOuts s D).take n).map challengeOf ∧
      (gkRunL s st D n).2.2 = ⟨chainLast s.perm ((D.cs.take n).map gkObs), []⟩ := by
  obtain ⟨hcl, h4, -⟩ := h
  have := gkrRun_chain (D.cs.take n) (st.point.take n) (polyEval st.values s.squeeze.1) s.perm
    (by simp [hcl]) fun c hc => (h4 c (List.mem_of_mem_take hc)).le
  have hsq : s.squeeze.2 = ⟨s.perm, []⟩ := rfl
  rw [gkRunL, hsq]
  refine ⟨?_, this.2⟩
  rw [this.1, gkOuts, ← chainOuts_take, List.map_take]

theorem gkRunL_state (h : D.Ok s st 2) (n : ℕ) :
    (gkRunL s st D n).2.2.state = chainLast s.perm ((D.cs.take n).map gkObs) := by
  rw [(gkRunL_chain h n).2]

/-- **The next point and state**: the children's last two challenges, then the rounds'; the last child's state. -/
theorem gkStep_kids (h : D.Ok s st 2) :
    (D.st' s st 2).point = [challengeOf (gkK3 s D), challengeOf (gkK4 s D)] ++ (gkOuts s D).map challengeOf ∧
      (D.s' s st 2).state = gkK4 s D := by
  have hrun := gkRunL_chain h st.point.length
  have hl : D.cs.length = st.point.length := h.1
  obtain ⟨-, -, h0, h1, h2, -⟩ := h
  rw [gkRunL_run hl, List.take_of_length_le (by rw [gkOuts_length, hl]),
    List.take_of_length_le (by rw [hl])] at hrun
  have a0 : (⟨chainLast s.perm (D.cs.map gkObs), []⟩ : Fs).absorbAll D.ch0 dsObserve =
      ⟨chainLast s.perm (D.cs.map gkObs), gkObs D.ch0⟩ := by
    rw [absorbAll_short _ _ _ (by simp [h0]), List.nil_append]
    rfl
  have a1 : (⟨chainLast s.perm (D.cs.map gkObs), gkObs D.ch0⟩ : Fs).absorbAll D.ch1 dsObserve =
      ⟨gkK1 s D, gkObs D.ch1⟩ :=
    fs_absorbAll_full _ (by simp [gkObs, h0]) _ (by simp [h1]) (by simp [h1]) _
  have a2 : (⟨gkK1 s D, gkObs D.ch1⟩ : Fs).absorbAll D.ch2 dsObserve = ⟨gkK2 s D, gkObs D.ch2⟩ :=
    fs_absorbAll_full _ (by simp [gkObs, h1]) _ (by simp [h2]) (by simp [h2]) _
  have hsb : D.sb s st = ⟨gkK2 s D, gkObs D.ch2⟩ := by
    rw [GkStepD.sb, hrun.2, a0, a1, a2]
  refine ⟨?_, ?_⟩
  · show D.ys s st 2 ++ (D.run s st).1 = _
    rw [hrun.1, GkStepD.ys, hsb]
    rfl
  · rw [GkStepD.s', hsb]
    rfl

end
end LeanVM.Guest.B1.Tables
