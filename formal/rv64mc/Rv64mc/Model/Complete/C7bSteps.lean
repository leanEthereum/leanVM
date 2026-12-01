module

public import Rv64mc.Model.Complete.Goals

/-!
# Completeness, track C: a WHIR level's steps

The steps of `whirLevelsRust` that `Model.Whir` proves only one way (`SimR`, `SimRoots`), proved
the other way (`Comp`, `CompRoots`): the fold rounds, a Merkle opening (`TM.merkle` returns
wherever the statement's `queryOpenings` opens the phase: every path climbs to the root it holds,
so the Rust's root check passes), a check of the statement's the Rust makes later or not at all,
and the lengths the pure steps need (`Returns.foldRounds`, `Returns.merkle`, `extRow_length`).
-/

namespace Rv64mc.Model

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier

@[expose] public section

/-- A check of the statement's: the rest is complete where it holds. -/
theorem Comp.require_right {γ δ : Type} {c : Prop} [Decidable c] {m : TM γ}
    {K : Unit → VerifierProgram δ} (h : c → Comp m (K ())) :
    Comp m (VerifierProgram.require c >>= K) := by
  intro t b σ' hi hr
  by_cases hc : c
  · have e : (VerifierProgram.require c >>= K) = K () := by
      simp only [VerifierProgram.require, ite_eq_left hc]; rfl
    rw [e] at hr
    exact h hc t b σ' hi hr
  · have e : (VerifierProgram.require c >>= K) = VerifierProgram.fail := by
      simp only [VerifierProgram.require, ite_eq_right hc]; rfl
    rw [e] at hr
    cases hr

/-- A `checked()` test the Rust makes and the statement does not: the checked branch. -/
theorem Comp.checked_bind {γ δ : Type} {k : Bool → TM γ} {Q : VerifierProgram δ}
    (h : Comp (k true) Q) : Comp (TM.checked >>= k) Q := by
  intro t b σ' hi hr
  have e : (TM.checked >>= k).run t = (k t.checked).run t := rfl
  rw [e, hi.2.2.2.1]
  exact h t b σ' hi hr

/-- **The fold rounds return wherever `foldRounds` runs.** -/
theorem Comp.foldRounds : ∀ (n : ℕ) (s : WhirState),
    Comp (foldRoundsRust n s.claim s.alphas) (LeanVM.Protocol.Verifier.foldRounds n s)
  | 0, s => Comp.pure _ _
  | n + 1, s => by
    rw [foldRoundsRust, LeanVM.Protocol.Verifier.foldRounds]
    refine Comp.bind (Comp.foldRound s) (SimR.foldRound s) fun a b hab ↦ ?_
    obtain ⟨c, rd⟩ := a
    obtain ⟨s₁, rd'⟩ := b
    obtain ⟨h1, h2, h3, h4⟩ := hab
    dsimp only at h1 h2 h3 h4 ⊢
    subst h2
    rw [h1, ← h3]
    exact Comp.bind (Comp.foldRounds n s₁) (SimR.foldRounds n s₁) fun _ _ _ ↦ Comp.pure _ _

/-- The fold rounds return a round per fold. -/
theorem Returns.foldRounds : ∀ (n : ℕ) (claim : E) (alphas : List E),
    Returns (foldRoundsRust n claim alphas) fun r ↦ r.2.2.length = n
  | 0, _, _ => Returns.pure rfl
  | n + 1, claim, alphas => by
    rw [foldRoundsRust]
    refine Returns.bindAll fun a ↦ ?_
    obtain ⟨c, rd⟩ := a
    refine Returns.bind (Returns.foldRounds n c _) fun b hb ↦ ?_
    obtain ⟨c', al, rs⟩ := b
    exact Returns.pure (by simpa using hb)

/-- What `merkle` returns: rows of `leaf_words` words. -/
theorem Returns.merkle (root : List (BitVec 8)) (blockLength : BitVec 64)
    (queries : List (BitVec 64)) (leafWords : ℕ) :
    Returns (TM.merkle root blockLength queries leafWords) fun rows ↦
      ∀ r ∈ rows, r.length = leafWords := by
  intro t a t' h
  simp only [TM.merkle, StateT.run] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split_ifs at h with h1
      cases h
      intro r hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
      have := List.all_eq_true.1 h1 p hp
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact this.1

/-- `ext_row` regroups pairs of words. -/
theorem extRow_length : ∀ row : List K, (extRow row).length = row.length / 2
  | c0 :: c1 :: rest => by
    rw [extRow, List.length_cons, extRow_length rest]
    simp only [List.length_cons]
    omega
  | [] => rfl
  | [_] => by simp [extRow]

/-- `openAll` at the phase's own positions checks every opening. -/
private theorem openAll_all (root : Digest) (height width : ℕ) :
    ∀ (phase : List Opening) (r : List (List K) × List Opening),
      (openAll (m := Id) keccakF1600 root height width (phase.map Opening.leafIndex) phase :
        Option (List (List K) × List Opening)) = some r →
      ∀ o ∈ phase, openOne (m := Id) keccakF1600 root height width o.leafIndex o = true
  | [], _, _, o, ho => by cases ho
  | o :: os, r, h, o', ho' => by
    simp only [List.map_cons, openAll] at h
    by_cases hb : openOne (m := Id) keccakF1600 root height width o.leafIndex o = true
    · rcases List.mem_cons.1 ho' with rfl | ho'
      · exact hb
      · have hb' : openOne (m := Id) keccakF1600 root height width o.leafIndex o = (true : Id Bool) :=
          hb
        rw [hb'] at h
        change Option.map (fun r ↦ (o.leaf :: r.1, r.2)) (openAll (m := Id) keccakF1600 root height
          width (os.map Opening.leafIndex) os : Option (List (List K) × List Opening)) = _ at h
        cases hr : (openAll (m := Id) keccakF1600 root height width (os.map Opening.leafIndex) os :
          Option (List (List K) × List Opening)) with
        | none => rw [hr] at h; cases h
        | some r' => exact openAll_all root height width os r' hr o' ho'
    · have hb' : openOne (m := Id) keccakF1600 root height width o.leafIndex o = (false : Id Bool) :=
        Bool.eq_false_iff.mpr hb
      rw [hb'] at h
      cases h

/-- An opening the statement accepts climbs, in the Rust, to the root it was checked against. -/
private theorem root_of_openOne (root : Digest) (height width : ℕ) (o : Opening)
    (hi : o.leafIndex < 2 ^ 64) (hh64 : height < 64)
    (h : openOne (m := Id) keccakF1600 root height width o.leafIndex o = true) :
    (MerklePathRust.ofOpening o).root = digestBits root := by
  unfold openOne at h
  split_ifs at h with hs
  · rw [rootRust_eq o hi (by omega)]
    congr 1
    have h' : decide ((climb (m := Id) keccakF1600 (KeccakHash.keccak256With (m := Id) keccakF1600
        (o.leaf.flatMap K.toBytes)) o.leafIndex o.path : Digest).toList = root.toList) = true := h
    exact Vector.toList_inj.mp (of_decide_eq_true h')

/-- **`merkle` returns wherever the statement opens the phase**, from the root the statement
holds (the `i`-th, of `2^height` rows of `width` words), at the positions it samples. -/
theorem CompRoots.merkle {pre : Roots → Prop} {i : ℕ} {d : Digest} {height width : ℕ}
    (hpre : ∀ roots, pre roots → roots[i]? = some (d, height, width)) (hh : height < 64)
    {qs : List (BitVec 64)} {ps : List ℕ} (hq : qs.map BitVec.toNat = ps) :
    CompRoots pre (TM.merkle (digestBits d) (BitVec.ofNat 64 (2 ^ height)) qs width)
      (VerifierProgram.queryOpenings i ps) := by
  intro t b σ' hi hr h
  have hroot := hpre _ hr
  simp only [VerifierProgram.queryOpenings, runK, Compile.run, Id.run, TState.toSpec, hroot] at h
  split at h
  · rename_i d height width phase rest heq hdrop
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    have hp : t.proof.openings[t.openingOffset]? = some phase := by
      have := congrArg (·[0]?) hdrop
      simpa [List.getElem?_drop] using this
    cases hop : (openPhase (m := Id) keccakF1600 d height width ps phase :
        Option (List (List K))) with
    | none => simp only [hop] at h; cases h
    | some rows =>
      unfold openPhase at hop
      split_ifs at hop with hc
      obtain ⟨hshape, hpos⟩ := hc
      subst hpos
      cases hoa : (openAll (m := Id) keccakF1600 d height width (phase.map Opening.leafIndex)
          phase : Option (List (List K) × List Opening)) with
      | none => simp only [hoa] at hop; cases hop
      | some r =>
        have hidx : ∀ o ∈ phase, o.leafIndex < 2 ^ 64 :=
          hi.2.2.2.2 phase (List.mem_of_getElem? hp)
        have hpos' : phase.map (fun o ↦ BitVec.ofNat 64 o.leafIndex) = qs := by
          have := congrArg (List.map (BitVec.ofNat 64)) hq
          simp only [List.map_map] at this
          simpa [Function.comp_def] using this.symm
        obtain ⟨t', ht'⟩ := merkle_succeeds hh hp hshape hpos' fun o ho ↦
          root_of_openOne d height width o (hidx o ho) hh (openAll_all _ _ _ phase r hoa o ho)
        exact ⟨_, t', ht'⟩
  · cases h

/-- **`merkle` opens the phase the statement opens**, its rows of `width` words. -/
theorem SimRoots.merkle {pre : Roots → Prop} {i : ℕ} {d : Digest} {height width : ℕ}
    (hpre : ∀ roots, pre roots → roots[i]? = some (d, height, width)) (hh : height < 64)
    {qs : List (BitVec 64)} {ps : List ℕ} (hq : qs.map BitVec.toNat = ps) :
    SimRoots pre (TM.merkle (digestBits d) (BitVec.ofNat 64 (2 ^ height)) qs width)
      (VerifierProgram.queryOpenings i ps) fun rows rows' ↦
        rows = rows'.map (·.map BF64.toBitVec) ∧ ∀ r ∈ rows', r.length = width := by
  intro t a t' hi hp h
  obtain ⟨hi', rows', hrun, hrows⟩ := merkle_run hi (hpre _ hp) hh hq h
  refine ⟨hi', rows', hrun, hrows, fun r hr ↦ ?_⟩
  have := Returns.merkle _ _ _ _ t a t' h (r.map BF64.toBitVec)
    (by rw [hrows]; exact List.mem_map_of_mem hr)
  simpa using this

/-- A Merkle opening, then the rest from the same roots, on rows of `width` words. -/
theorem CompRoots.merkle_bind {γ δ : Type} {pre : Roots → Prop} {i : ℕ} {d : Digest}
    {height width : ℕ} (hpre : ∀ roots, pre roots → roots[i]? = some (d, height, width))
    (hh : height < 64) {qs : List (BitVec 64)} {ps : List ℕ} (hq : qs.map BitVec.toNat = ps)
    {k : List (List (BitVec 64)) → TM γ} {Q : List (List K) → VerifierProgram δ}
    (hk : ∀ rows : List (List K), (∀ r ∈ rows, r.length = width) →
      CompRoots pre (k (rows.map (·.map BF64.toBitVec))) (Q rows)) :
    CompRoots pre (TM.merkle (digestBits d) (BitVec.ofNat 64 (2 ^ height)) qs width >>= k)
      (VerifierProgram.queryOpenings i ps >>= Q) :=
  CompRoots.bind (CompRoots.merkle hpre hh hq) (SimRoots.merkle hpre hh hq)
    (fun t a t' hi hp hm ↦ by rw [RootsKept.merkle _ _ _ _ t a t' hi hm]; exact hp)
    fun _ b h ↦ by obtain ⟨rfl, h2⟩ := h; exact hk b h2

/-- **The terminal weight returns** where the basis does and every glued claim evaluates, at a
point of `logN` coordinates. -/
theorem terminalWeightRust_isSome {basis : List E → Option E} (laneFolds : ℕ) {logN : ℕ}
    {point : List E} (hp : point.length = logN)
    (hb : (basis (point.drop laneFolds ++ point.take laneFolds)).isSome)
    {gs : List GluedClaimRust} {gs' : List GluedClaim} (hg : List.Forall₂ (GluedComp logN) gs gs') :
    (terminalWeightRust basis laneFolds gs point).isSome := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hb
  unfold terminalWeightRust
  simp only [Option.bind_eq_bind, hw, Option.bind_some]
  clear hw
  induction hg generalizing w with
  | nil => rfl
  | @cons g g' gs gs' hr _ ih =>
    rw [List.foldlM_cons]
    have he := hr.2 (point.drop g.foldStart) (by rw [List.length_drop, hp])
    simp only [Option.bind_eq_bind, he, Option.bind_some, Option.pure_def]
    exact ih _

end

/-- info: 'Rv64mc.Model.Comp.require_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Comp.require_right

/-- info: 'Rv64mc.Model.Comp.checked_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Comp.checked_bind

/-- info: 'Rv64mc.Model.Comp.foldRounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Comp.foldRounds

/-- info: 'Rv64mc.Model.Returns.foldRounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Returns.foldRounds

/-- info: 'Rv64mc.Model.Returns.merkle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Returns.merkle

/-- info: 'Rv64mc.Model.extRow_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms extRow_length

/-- info: 'Rv64mc.Model.CompRoots.merkle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CompRoots.merkle

/-- info: 'Rv64mc.Model.SimRoots.merkle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SimRoots.merkle

/-- info: 'Rv64mc.Model.CompRoots.merkle_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CompRoots.merkle_bind

/-- info: 'Rv64mc.Model.terminalWeightRust_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms terminalWeightRust_isSome

end Rv64mc.Model
