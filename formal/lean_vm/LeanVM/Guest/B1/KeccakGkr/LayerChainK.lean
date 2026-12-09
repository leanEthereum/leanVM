/-
  LeanVM.Guest.B1.KeccakGkr.LayerChainK

  A chain of permutations from the Spec's states, and the states of a layer's sponge.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerHon
public import LeanVM.Guest.B1.Fs.ChainData
public import LeanVM.Guest.B1.Fs.SpecWords
import LeanVM.Guest.B1.Common.Run
import LeanVM.Guest.B1.KeccakGkr.PackLoop

/-!
# Chains from the Spec's states

* `chainOuts S Ps`: the states a chain's permutations write from `S`, the `k`-th taking the scalars `Ps[k]`;
  `chainData_outs`: a chain whose permutations take those scalars and write those states' words writes its sponges'
  words (`ChainData`).
* `msgChunks ps`: the blocks a message's permutations take (`msgSponges`); `chainLast_msgChunks`: the last
  state (`chainLast`) is the message absorbed, then permuted.
* A layer's sponge (`LayerData`): `ps0` the scalars of the product's permutations from `D.S` (the waiting word with
  `first = 1`, the product, the nonce), `outs0` their states, the last the nonce's (`chainLast_ps0`); `S1` the state
  the pack rounds leave, `ps1` the position rounds' and `t`'s scalars, `outs1` their states, whose challenges are
  the local point and `β` (`outs1_loc`, `outs1_beta`); `packOuts`: the pack rounds' states, whose challenges are
  `chs` (`chs_eq`).
* `lkp`: a list of words by position, read before a default oracle (`overlay`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Chains -/

/-- **The states a chain's permutations write** from `S`, the `k`-th taking the scalars `Ps[k]`. -/
def chainOuts (S : KeccakState) : List (List (E × ℕ)) → List KeccakState
  | [] => []
  | P :: Ps => (⟨S, P⟩ : Fs).perm :: chainOuts (⟨S, P⟩ : Fs).perm Ps

theorem chainOuts_length (S : KeccakState) : ∀ Ps, (chainOuts S Ps).length = Ps.length
  | [] => rfl
  | _ :: Ps => by simp [chainOuts, chainOuts_length _ Ps]

/-- The state after a chain: its last output, `S` for none. -/
def chainLast (S : KeccakState) (Ps : List (List (E × ℕ))) : KeccakState := (chainOuts S Ps).getLastD S

theorem chainOuts_append (S : KeccakState) : ∀ (A B : List (List (E × ℕ))),
    chainOuts S (A ++ B) = chainOuts S A ++ chainOuts (chainLast S A) B
  | [], B => rfl
  | P :: A, B => by
    have e : chainLast S (P :: A) = chainLast (⟨S, P⟩ : Fs).perm A := List.getLastD_cons ..
    rw [List.cons_append, chainOuts, chainOuts, chainOuts_append _ A B, e, List.cons_append]

/-- **A chain from the Spec's states writes its sponges' words**: its permutations take the scalars `Ps` and write
the challenge cells and second cells of `chainOuts S Ps`. -/
theorem chainData_outs {σ : Val} : ∀ {S : KeccakState} {ps : List PermSpec} {Ps : List (List (E × ℕ))},
    ps.map (PermSpec.pend σ) = Ps →
    ps.map (fun p => (σ p.c, σ p.d)) = (chainOuts S Ps).map (fun T => (challengeOf T, powCell T)) →
    ChainData σ S ps
  | _, [], _, _, _ => trivial
  | S, p :: ps, [], hp, _ => by simp at hp
  | S, p :: ps, P :: Ps, hp, hw => by
    simp only [List.map_cons, List.cons.injEq, chainOuts, Prod.mk.injEq] at hp hw
    obtain ⟨rfl, hp⟩ := hp
    obtain ⟨⟨hc, hd⟩, hw⟩ := hw
    exact ⟨hc, hd, chainData_outs hp hw⟩

/-! ## Messages -/

/-- **The blocks a message's permutations take**: each full block of four with more after it, then the rest. -/
def msgChunks {α : Type} : List α → List (List α)
  | a :: b :: e :: f :: g :: rest => [a, b, e, f] :: msgChunks (g :: rest)
  | ps => [ps]

theorem msgChunks_map {α β : Type} (f : α → β) : ∀ l : List α,
    msgChunks (l.map f) = (msgChunks l).map (·.map f)
  | a :: b :: e :: f' :: g :: rest => by
    simp only [List.map_cons, msgChunks]
    rw [← List.map_cons, msgChunks_map f (g :: rest)]
    rfl
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => rfl

/-- **The last state of a message's chain** is the message absorbed, then permuted. -/
theorem chainLast_msgChunks : ∀ (S : KeccakState) (ps : List (E × ℕ)),
    chainLast S (msgChunks ps) = ((⟨S, []⟩ : Fs).absorbPairs ps).perm
  | S, a :: b :: e :: f :: g :: rest => by
    rw [absorbPairs_block, ← chainLast_msgChunks _ (g :: rest)]
    simp only [chainLast, msgChunks, chainOuts]
    rw [List.getLastD_cons]
  | S, [] | S, [_] | S, [_, _] | S, [_, _, _] | S, [_, _, _, _] => by
    rw [Fs.absorbPairs_short _ _ (by simp), List.nil_append]
    rfl

theorem absorbAll_pairs (s : Fs) (xs : List E) (t : ℕ) : s.absorbAll xs t = s.absorbPairs (xs.map (·, t)) := by
  simp only [Fs.absorbAll, Fs.absorbPairs, List.foldl_map]

theorem absorbPairs_append (s : Fs) (A B : List (E × ℕ)) :
    s.absorbPairs (A ++ B) = (s.absorbPairs A).absorbPairs B := by
  simp only [Fs.absorbPairs, List.foldl_append]

/-! ## Rounds of a squeeze each -/

/-- The scalars of a round reading `g₁`, `g₂`. -/
def pair2 (m : E × E) : List (E × ℕ) := [(m.1, dsObserve), (m.2, dsObserve)]

/-- The scalars of a round reading `c₀`, `c₂`, `c₃`. -/
def tri3 (m : E × E × E) : List (E × ℕ) := [(m.1, dsObserve), (m.2.1, dsObserve), (m.2.2, dsObserve)]

/-- **The pack rounds from a state with nothing waiting**: their challenges are their chain's, and they leave its
end with nothing waiting. -/
theorem packRunF_chain : ∀ (rs : List E) (ms : List (E × E)) (v : E) (S : KeccakState),
    ms.length = rs.length →
    (packRunF rs ms v ⟨S, []⟩).1.2 = (chainOuts S (ms.map pair2)).map challengeOf ∧
      (packRunF rs ms v ⟨S, []⟩).2 = ⟨chainLast S (ms.map pair2), []⟩
  | [], [], _, _, _ => by simp [packRunF, chainOuts, chainLast]
  | r :: rs, (g1, g2) :: ms, v, S, h => by
    have hs : (⟨S, []⟩ : Fs).absorbAll [g1, g2] dsObserve = ⟨S, pair2 (g1, g2)⟩ := by
      rw [absorbAll_short _ _ _ (by simp)]; rfl
    obtain ⟨h1, h2⟩ := packRunF_chain rs ms (polyEval [v + r * sumE [g1, g2], g1, g2]
      (challengeOf (⟨S, pair2 (g1, g2)⟩ : Fs).perm)) (⟨S, pair2 (g1, g2)⟩ : Fs).perm (by simpa using h)
    simp only [packRunF, hs, Fs.squeeze, List.map_cons, chainOuts, h1, h2]
    refine ⟨trivial, ?_⟩
    simp only [chainLast, chainOuts, Fs.mk.injEq, and_true]
    rw [List.getLastD_cons]
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp at h

/-- **The position rounds from a state with nothing waiting**: their challenges are their chain's, and they leave
its end with nothing waiting. -/
theorem localRunF_chain : ∀ (ms : List (E × E × E)) (v : E) (S : KeccakState),
    (localRunF ms v ⟨S, []⟩).1.1 = (chainOuts S (ms.map tri3)).map challengeOf ∧
      (localRunF ms v ⟨S, []⟩).2 = ⟨chainLast S (ms.map tri3), []⟩
  | [], _, _ => by simp [localRunF, chainOuts, chainLast]
  | (c0, c2, c3) :: ms, v, S => by
    have hs : (⟨S, []⟩ : Fs).absorbAll [c0, c2, c3] dsObserve = ⟨S, tri3 (c0, c2, c3)⟩ := by
      rw [absorbAll_short _ _ _ (by simp)]; rfl
    obtain ⟨h1, h2⟩ := localRunF_chain ms (polyEval [c0, v + sumE [c2, c3], c2, c3]
      (challengeOf (⟨S, tri3 (c0, c2, c3)⟩ : Fs).perm)) (⟨S, tri3 (c0, c2, c3)⟩ : Fs).perm
    simp only [localRunF, hs, Fs.squeeze, List.map_cons, chainOuts, h1, h2]
    refine ⟨trivial, ?_⟩
    simp only [chainLast, chainOuts, Fs.mk.injEq, and_true]
    rw [List.getLastD_cons]

/-! ## A layer's sponge -/

namespace LayerData

variable (D : LayerData) (first : ℕ)

/-- The scalars of the product's permutations: the waiting word with `first = 1`, the product, the nonce. -/
def ps0 : List (E × ℕ) :=
  (if first = 1 then [(D.w0, dsObserve)] else []) ++ D.product.map (·, dsObserve) ++ [(D.nonce, dsPowNonce)]

/-- The states the product's permutations write, from `D.S`. -/
noncomputable def outs0 : List KeccakState := chainOuts D.S (msgChunks (D.ps0 first))

/-- The nonce's permutation. -/
noncomputable def nonceSt : KeccakState := ((D.s0 first).absorbAll D.product dsObserve).nonceState D.nonce

/-- The state the pack rounds leave. -/
noncomputable def S1 : KeccakState := (D.pack first).2.state

/-- The position rounds' and `t`'s scalars. -/
def ps1 : List (List (E × ℕ)) := D.localMsgs.map tri3 ++ [tri3 D.t]

/-- The states the position rounds and `β`'s squeeze write, from `S1`. -/
noncomputable def outs1 : List KeccakState := chainOuts (D.S1 first) D.ps1

/-- The states the pack rounds write, from the nonce's. -/
noncomputable def packOuts : List KeccakState := chainOuts (D.nonceSt first) (D.packMsgs.map pair2)

variable {D first}

theorem s0_pairs : D.s0 first = (⟨D.S, []⟩ : Fs).absorbPairs (if first = 1 then [(D.w0, dsObserve)] else []) := by
  unfold s0 plainStart
  split
  · rw [Fs.absorbPairs_short _ _ (by simp)]; rfl
  · rfl

/-- **The nonce's permutation ends the product's chain.** -/
theorem chainLast_ps0 : chainLast D.S (msgChunks (D.ps0 first)) = D.nonceSt first := by
  rw [chainLast_msgChunks, nonceSt, Fs.nonceState, absorbAll_pairs, s0_pairs, ← absorbPairs_append, ps0,
    absorbPairs_append _ (_ ++ _)]
  rfl

theorem sq_eq : layerSq (D.s0 first) D.product D.nonce = (challengeOf (D.nonceSt first), ⟨D.nonceSt first, []⟩) := by
  rw [layerSq, Fs.grindSqueeze_pos _ (by rw [sGrindBits_eq]; decide)]
  rfl

theorem sv_eq : D.sv first = challengeOf (D.nonceSt first) := by
  rw [sv, sq_eq]

theorem pack_chain (hpm : D.packMsgs.length = D.y) :
    D.chs first = (D.packOuts first).map challengeOf ∧
      (D.pack first).2 = ⟨chainLast (D.nonceSt first) (D.packMsgs.map pair2), []⟩ := by
  have h := packRunF_chain D.c.point D.packMsgs (polyEval D.product (D.sv first)) (D.nonceSt first) hpm
  rw [chs, pack, layerPack, sq_eq, ← sv_eq]
  exact h

/-- **The pack challenges are the pack rounds' chain's.** -/
theorem chs_eq (hpm : D.packMsgs.length = D.y) : D.chs first = (D.packOuts first).map challengeOf :=
  (pack_chain hpm).1

theorem S1_eq (hpm : D.packMsgs.length = D.y) : D.S1 first = chainLast (D.nonceSt first) (D.packMsgs.map pair2) := by
  rw [S1, (pack_chain hpm).2]

theorem pack_eq (hpm : D.packMsgs.length = D.y) : (D.pack first).2 = ⟨D.S1 first, []⟩ := by
  rw [S1_eq hpm, (pack_chain hpm).2]

theorem loc_chain (hpm : D.packMsgs.length = D.y) :
    D.locPt first = (chainOuts (D.S1 first) (D.localMsgs.map tri3)).map challengeOf ∧
      (D.loc first).2 = ⟨chainLast (D.S1 first) (D.localMsgs.map tri3), []⟩ := by
  have h := localRunF_chain D.localMsgs (D.pack first).1.1 (D.S1 first)
  rw [locPt, loc, layerLocal, ← pack, pack_eq hpm]
  exact h

/-- **The position rounds' challenges are the local point.** -/
theorem outs1_loc (hpm : D.packMsgs.length = D.y) (hlm : D.localMsgs.length = 11) {i : ℕ} (hi : i < 11) :
    challengeOf ((D.outs1 first).getD i default) = (D.locPt first).getD i 0 := by
  have hl : i < (chainOuts (D.S1 first) (D.localMsgs.map tri3)).length := by
    rw [chainOuts_length, List.length_map, hlm]; exact hi
  rw [(loc_chain hpm).1, outs1, ps1, chainOuts_append]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_append_left hl,
    List.getElem?_eq_getElem hl, Option.getD_some, Option.map_some]

/-- **`β`'s squeeze ends the chain.** -/
theorem outs1_beta (hpm : D.packMsgs.length = D.y) (hlm : D.localMsgs.length = 11) :
    challengeOf ((D.outs1 first).getD 11 default) = D.beta first := by
  have hl : (chainOuts (D.S1 first) (D.localMsgs.map tri3)).length = 11 := by
    rw [chainOuts_length, List.length_map, hlm]
  rw [outs1, ps1, chainOuts_append, List.getD_eq_getElem?_getD, List.getElem?_append_right hl.le, hl]
  simp only [Nat.sub_self, chainOuts, List.getElem?_cons_zero, Option.getD_some]
  rw [beta, layerBeta, ← loc, (loc_chain hpm).2, absorbAll_short _ _ _ (by simp)]
  rfl

end LayerData

/-! ## Words by position -/

/-- The word a list gives at position `i`: its first entry's. -/
def lkp (L : List (ℕ × E)) (i : ℕ) : Option E := (L.find? (·.1 == i)).map (·.2)

/-- **A list of words by position, before a default oracle.** -/
def overlay (L : List (ℕ × E)) (w : ℕ → E) (i : ℕ) : E := (lkp L i).getD (w i)

theorem lkp_append (A B : List (ℕ × E)) (i : ℕ) : lkp (A ++ B) i = (lkp A i).or (lkp B i) := by
  simp only [lkp, List.find?_append]
  cases A.find? (·.1 == i) <;> rfl

theorem lkp_none {L : List (ℕ × E)} {i : ℕ} (h : i ∉ L.map (·.1)) : lkp L i = none := by
  simp only [lkp, Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq]
  intro x hx he
  exact h (List.mem_map.mpr ⟨x, hx, he⟩)

theorem lkp_zip : ∀ {ks : List ℕ} {vs : List E}, ks.Nodup → ks.length = vs.length →
    ∀ k (h : k < ks.length), lkp (ks.zip vs) ks[k] = vs[k]?
  | [], _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, hl, _, _ => by simp at hl
  | a :: ks, v :: vs, hn, hl, 0, _ => by simp [lkp]
  | a :: ks, v :: vs, hn, hl, k + 1, h => by
    have hk : k < ks.length := by simpa using h
    have hne : (a == ks[k]) = false := beq_eq_false_iff_ne.mpr fun he => (List.nodup_cons.mp hn).1 (he ▸ List.getElem_mem _)
    have := lkp_zip (List.nodup_cons.mp hn).2 (by simpa using hl) k hk
    simp only [lkp, List.zip_cons_cons, List.find?_cons, List.getElem_cons_succ, List.getElem?_cons_succ,
      hne] at this ⊢
    exact this

end
end LeanVM.Guest.B1.VerifySub
