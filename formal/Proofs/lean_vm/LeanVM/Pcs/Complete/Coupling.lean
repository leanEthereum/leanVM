module

public import LeanVM.Pcs.OpenPruned
public import LeanVM.Protocol.Whir.Complete.Script
public import LeanVM.Protocol.EndToEnd.Sound.Moves
public import LeanVM.Protocol.Compile.Rom.Prover
public import Spec.Schemes.LeanPcsProver

/-!
# An honest script beside the verifier's program, compiled

`run_runFrom`: for every permutation `π`, if the prover's script `S` follows the verifier's
program `P` (leanVM's `Follows`) from the commitments `cs`, and every proof of work of `P` is
followed at once by a challenge (leanVM's `Moves`), then every proof the prover's run
(`Prover.runFrom`) produces is accepted by the verifier's run (`LeanPcs.run`) from the same sponge
and the roots of the same trees, with every byte read. The hashes of the tree are never opened:
the statement holds for the tree of any leaf and node hash.
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier
open LeanVM.Protocol.Whir.Complete (Follows Commits answerOf)
open LeanVM.Protocol.EndToEnd.Sound (Moves)
open LeanVM.Prover (Script findNonceBelow grindTries)

variable (π : KeccakState → Id KeccakState)

/-- The tree of a word over `π`. -/
abbrev treeOf (height : ℕ) (word : Word) : Prover.Tree :=
  Prover.buildTreeM (M := Id) π height word

/-- The prover's trees of the commitments, each with the words of a leaf the proof carries. -/
def treesOf (cs : Commits) (rs : List ℕ) : List (Prover.Tree × ℕ) :=
  List.zipWith (fun c r ↦ (treeOf π c.1 c.2.2, r)) cs rs

/-- The verifier's roots of the commitments. -/
def rootsOf (cs : Commits) (rs : List ℕ) : List (Digest320 × ℕ × ℕ × ℕ) :=
  List.zipWith (fun c r ↦ ((treeOf π c.1 c.2.2).root, c.1, c.2.1, r)) cs rs

/-- Every committed word fits its commitment, the proof carrying the given words of a leaf. -/
def RowsOK (cs : Commits) (rs : List ℕ) : Prop :=
  List.Forall₂ (fun c r ↦ RowShaped c.2.1 r c.2.2) cs rs

/-- A shaped commitment appended to commitments and rows keeps them matching. -/
theorem RowsOK.snoc {cs : Commits} {rs : List ℕ} (h : RowsOK cs rs) {ht w r : ℕ} {W : Word}
    (hW : RowShaped w r W) : RowsOK (cs ++ [(ht, w, W)]) (rs ++ [r]) :=
  List.rel_append h (List.Forall₂.cons hW List.Forall₂.nil)

/-- The trees of an appended commitment are the trees so far and the new tree. -/
theorem treesOf_snoc {cs : Commits} {rs : List ℕ} (h : RowsOK cs rs) (ht w r : ℕ) (W : Word) :
    treesOf π (cs ++ [(ht, w, W)]) (rs ++ [r]) =
      treesOf π cs rs ++ [(treeOf π ht W, r)] := by
  rw [treesOf, List.zipWith_append h.length_eq]
  rfl

/-- The roots of an appended commitment are the roots so far and the new root. -/
theorem rootsOf_snoc {cs : Commits} {rs : List ℕ} (h : RowsOK cs rs) (ht w r : ℕ) (W : Word) :
    rootsOf π (cs ++ [(ht, w, W)]) (rs ++ [r]) =
      rootsOf π cs rs ++ [((treeOf π ht W).root, ht, w, r)] := by
  rw [rootsOf, List.zipWith_append h.length_eq]
  rfl

/-- The tree, the root and the row of a commitment in place. -/
theorem RowsOK.getElem? {cs : Commits} {rs : List ℕ} (h : RowsOK cs rs) :
    ∀ {i : ℕ} {C : ℕ × ℕ × Word}, cs[i]? = some C →
      ∃ r, RowShaped C.2.1 r C.2.2 ∧
        (treesOf π cs rs)[i]? = some (treeOf π C.1 C.2.2, r) ∧
        (rootsOf π cs rs)[i]? = some ((treeOf π C.1 C.2.2).root, C.1, C.2.1, r) := by
  induction h with
  | nil => intro i C hC; simp at hC
  | @cons c r cs rs hcr _ ih =>
    intro i C hC
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hC
      subst hC
      exact ⟨r, hcr, rfl, rfl⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hC
      obtain ⟨r', h1, h2, h3⟩ := ih hC
      exact ⟨r', h1, by simpa [treesOf] using h2, by simpa [rootsOf] using h3⟩

/-! ## The sponge and the root -/

/-- An absorption keeps the waiting challenge. -/
theorem absorb_ground (sp : Sponge) (x : E) (t : ℕ) :
    (absorb (m := Id) π sp x t).ground = sp.ground := by
  unfold absorb duplex
  split <;> rfl

/-- A squeeze leaves no challenge waiting. -/
theorem squeeze_ground (sp : Sponge) : (squeeze (m := Id) π sp).2.ground = none := by
  unfold squeeze
  split
  · rfl
  · unfold duplex
    simp only [bind, pure]
    assumption

/-- **A root sent as its two scalars is read back.** -/
theorem takeRoot_rootScalars (root : Digest320) (rest : Bytes) :
    takeRoot ((rootScalars root).1.toBytes ++ (rootScalars root).2.toBytes ++ rest) =
      some (root, (rootScalars root).1, (rootScalars root).2, rest) := by
  have hroot : (#v[root[0], root[1], root[2], root[3], root[4]] : Digest320) = root := by
    refine Vector.ext fun i hi ↦ ?_
    interval_cases i <;> rfl
  simp only [takeRoot, List.append_assoc, takeScalar_toBytes_append, bind, Option.bind_some]
  simp [rootScalars, hroot]

/-! ## The simulation -/

/-- **The compiled run of a script that follows the program.** For every permutation `π`: if `S`
follows `P` from the commitments `cs`, every proof of work of `P` is followed at once by a
challenge, and no challenge waits in the sponge `sp` unless `P` samples first, then every proof
the prover's run produces from `sp` and the trees of `cs` is accepted by the verifier's run of `P`
from the same sponge and the roots of `cs`, every byte read, at a result related by `R` to one
of the script's. -/
theorem run_runFrom {α β : Type} {R : Commits → α → β → Prop} {g : ℕ → Prop}
    {c : Prop} {Q : β → Prop} (P : VerifierProgram β) :
    ∀ (S : Script α) (cs : Commits) (rs : List ℕ) (sp : Sponge) (bs : Bytes),
      Follows R S P cs → Moves g c Q (fun _ ↦ False) P → RowsOK cs rs →
      (sp.ground = none ∨ P.StartsSample fun _ ↦ False) →
      Prover.runFrom (M := Id) π P (some S) sp (treesOf π cs rs) = some bs →
      ∃ res s', run (M := Id) π P ⟨sp, bs, rootsOf π cs rs⟩ = some (res, s') ∧ s'.proof = [] ∧
        ∃ a cs', R cs' a res := by
  induction P with
  | ret b =>
    intro S cs rs sp bs hf _ _ _ hp
    cases S <;> simp only [Follows] at hf
    simp only [Prover.runFrom] at hp
    cases hp
    exact ⟨b, _, rfl, rfl, _, _, hf⟩
  | fail =>
    intro S cs rs sp bs hf
    cases S <;> simp only [Follows] at hf
  | read k ih =>
    intro S cs rs sp bs hf hm hrows hg hp
    cases S <;> simp only [Follows] at hf
    rename_i x S
    have hg0 : sp.ground = none := hg.resolve_right fun h ↦ h
    simp only [Prover.runFrom, Script.msgOf, Script.afterSend] at hp
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hp
    obtain ⟨res, s', hrun, hs, hR⟩ := ih x S cs rs _ t hf (hm x) hrows
      (.inl (by rw [absorb_ground]; exact hg0)) ht
    refine ⟨res, s', ?_, hs, hR⟩
    simp only [run, takeScalar_toBytes_append, hg0]
    exact hrun
  | sample k ih =>
    intro S cs rs sp bs hf hm hrows _ hp
    cases S <;> simp only [Follows] at hf
    rename_i S
    simp only [Prover.runFrom, Script.afterSample] at hp
    obtain ⟨res, s', hrun, hs, hR⟩ := ih _ (S (squeeze (m := Id) π sp).1) cs rs _ bs (hf _)
      (hm _) hrows (.inl (squeeze_ground π sp)) hp
    exact ⟨res, s', hrun, hs, hR⟩
  | grind bits k ih =>
    intro S cs rs sp bs hf hm hrows hg hp
    cases S <;> simp only [Follows] at hf
    rename_i S
    have hg0 : sp.ground = none := hg.resolve_right fun h ↦ h
    simp only [Prover.runFrom, Script.afterGrind] at hp
    have hsearch : LeanVM.Prover.findNonceM (m := Id) π bits sp =
        findNonceBelow (m := Id) π bits sp grindTries := rfl
    rw [hsearch, findNonceBelow_id] at hp
    rcases hn : findNonce π bits sp grindTries with _ | n
    · rw [hn] at hp
      cases hp
    rw [hn] at hp
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hp
    obtain ⟨res, s', hrun, hs, hR⟩ := ih S cs rs _ t hf hm.2.2 hrows (.inr hm.2.1) ht
    refine ⟨res, s', ?_, hs, hR⟩
    have hpow := powOk_of_findNonce π hn
    simp only [run, takeScalar_toBytes_append, hg0]
    change (if powOk bits (absorbNonce (m := Id) π sp n).1 = true then _ else _) = _
    simp only [powStep, Id.run] at hpow
    simp only [hpow, ↓reduceIte]
    exact hrun
  | commit ht w r k ih =>
    intro S cs rs sp bs hf hm hrows hg hp
    cases S <;> simp only [Follows] at hf
    rename_i W S
    obtain ⟨hW, hf⟩ := hf
    have hg0 : sp.ground = none := hg.resolve_right fun h ↦ h
    simp only [Prover.runFrom, Script.wordOf, Script.afterCommit] at hp
    obtain ⟨t, htt, rfl⟩ := Option.map_eq_some_iff.mp hp
    set tree := treeOf π ht W with htree
    have htt' : Prover.runFrom (M := Id) π k (some S)
        (absorb (m := Id) π (absorb (m := Id) π sp (rootScalars tree.root).1 dsObserve)
          (rootScalars tree.root).2 dsObserve)
        (treesOf π (cs ++ [(ht, w, W)]) (rs ++ [r])) = some t := by
      rw [treesOf_snoc π hrows]
      exact htt
    obtain ⟨res, s', hrun, hs, hR⟩ := ih S _ _ _ t hf hm.2 (hrows.snoc hW)
      (.inl (by rw [absorb_ground, absorb_ground]; exact hg0)) htt'
    refine ⟨res, s', ?_, hs, hR⟩
    rw [rootsOf_snoc π hrows] at hrun
    simp only [run, takeRoot_rootScalars, hg0]
    exact hrun
  | query i ps k ih =>
    intro S cs rs sp bs hf hm hrows hg hp
    cases S <;> simp only [Follows] at hf
    rename_i S
    obtain ⟨rows, hans, hlt, hf⟩ := hf
    have hg0 : sp.ground = none := hg.resolve_right fun h ↦ h
    rw [answerOf] at hans
    obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.mp hans
    obtain ⟨r, hW, htree, hroot⟩ := hrows.getElem? π hC
    simp only [Prover.runFrom, htree, Script.afterQuery, buildTreeM_height, buildTreeM_word] at hp
    obtain ⟨t, htt, rfl⟩ := Option.map_eq_some_iff.mp hp
    obtain ⟨res, s', hrun, hs, hR⟩ := ih _ (S _) cs rs sp t hf (hm _) hrows (.inl hg0) htt
    refine ⟨res, s', ?_, hs, hR⟩
    have hopen := openWith_openingBytes π hW ps (hlt C hC) t
    simp only [run, hroot]
    change (match openWith (M := Id) π _ C.1 C.2.1 r ps
        (t ++ (treeOf π C.1 C.2.2).openingBytes r ps) with
      | some (leaves, rest) => run (M := Id) π (k leaves) ⟨sp, rest, rootsOf π cs rs⟩
      | none => none) = _
    rw [hopen]
    exact hrun

end LeanPcs.Complete

end
