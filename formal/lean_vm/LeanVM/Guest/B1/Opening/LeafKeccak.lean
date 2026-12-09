/-
  LeanVM.Guest.B1.Opening.LeafKeccak

  The leaf hash's `KECCAK`s are exact: the sponge blocks of the padded leaf.
-/

module

public import LeanVM.Guest.B1.Opening.QueriesLeaf
public import LeanVM.Guest.CoreMode.Fam.RefKeccak
public import LeanVM.Guest.B1.Common.PathKeccak

/-!
# The leaf hash, exact

`oqLeafT s pk kL` (`keccak_cells` of the leaf's cells at `pk`) is `B` sponge blocks over the padded
leaf `leafCells cs`: block `k + 1 < B` fresh at `k = 0`, else continuing the token `kL + k + 1`,
writing its token at `kL + k + 2`; the last continuing the token `kL + B` and writing the digest's
two cells at `oqDigAt s kL`.

`oqLeaf_keccakExact`: when the leaf's values are the cells `cs`, the tokens name the states after
`k + 1` blocks (`leafState cs (k + 1)`) and the digest cells are `keccak256 (cellsBytes cs)`'s
halves, each `KECCAK` of the leaf hash is exact (`keccakExact_block` on block `k` of the padded
leaf). The digest is the last block's output by `final_chain`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

@[expose] public section

/-! ## Bodies whose `KECCAK`s are a given block's -/

/-- The atoms of a block of statements, its nested blocks left out. -/
def stmtAtoms (ss : List Stmt) : List Atom := ss.filterMap fun s ↦ match s with
  | .atom a => some a
  | _ => none

theorem mem_stmtAtoms {ss : List Stmt} {a : Atom} (h : a ∈ stmtAtoms ss) : Stmt.atom a ∈ ss := by
  obtain ⟨s, hs, he⟩ := List.mem_filterMap.mp h
  cases s <;> simp at he
  subst he
  exact hs

theorem mem_stmtAtoms' {ss : List Stmt} {a : Atom} (h : Stmt.atom a ∈ ss) : a ∈ stmtAtoms ss :=
  List.mem_filterMap.mpr ⟨_, h, rfl⟩

/-- A node of a body whose `KECCAK`s are among `L`'s atoms (`keccaksIn`) is exact when those are. -/
theorem keccakExactAt_of_keccaksIn {f : FnId} {fn : Fn} {rd : Reader} {σ : Val} {es : List Ev}
    {vs : List V} (hf : coreProgram.find? f = some fn) (hw : walk σ fn.body = .ret es vs) {L : List Stmt}
    (hL : keccaksIn (stmtAtoms L) fn.body = true) (h : ∀ a, Stmt.atom a ∈ L → KeccakExact rd σ a) :
    KeccakExactAt coreProgram rd f σ := by
  unfold KeccakExactAt
  intro a ha
  rw [B1.events_node hf hw] at ha
  cases hk : a.isKeccak
  · exact keccakExact_of_not hk
  exact h a (mem_stmtAtoms (mem_of_keccaksIn hL (by rw [hw]; exact ha) hk))

/-- An atom of a run of atoms leading a body is in its leading run. -/
theorem mem_leadAtoms_of_allAtoms : ∀ {ss : List Stmt}, AllAtoms ss → ∀ (rest : List Stmt) {a : Atom},
    Stmt.atom a ∈ ss → a ∈ leadAtoms (ss ++ rest)
  | [], _, _, _, h => absurd h (by simp)
  | s :: ss, hA, rest, a, h => by
    obtain ⟨b, rfl⟩ := hA s List.mem_cons_self
    rw [List.cons_append, leadAtoms]
    rcases List.mem_cons.mp h with h | h
    · rw [Stmt.atom.injEq] at h; subst h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_leadAtoms_of_allAtoms (fun t ht ↦ hA t (List.mem_cons_of_mem _ ht)) rest h)

/-- **An atom of a run of atoms leading a body holds** on a path that returns. -/
theorem holds_of_allAtoms {ss rest : List Stmt} (hA : AllAtoms ss) {rd : Reader} {σ : Val} {es : List Ev}
    {vs : List V} (hw : walk σ (ss ++ rest) = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) {a : Atom}
    (ha : Stmt.atom a ∈ ss) : a.Holds rd σ := by
  have hm := leadAtoms_mem (σ := σ) (by rw [hw]; simp) a (mem_leadAtoms_of_allAtoms hA rest ha)
  rw [hw] at hm
  exact hes _ hm

/-- **The state after `k` blocks** of the leaf hash of the cells `cs`, of `n` leaf cells. -/
noncomputable def leafState (n : ℕ) (cs : List E) (k : ℕ) : KeccakState :=
  absorbChunks k zeroState (cellsBytes (padCells cs (16 * n)))

/-- The last block's output is the digest of the cells. -/
theorem leafState_digest {s : Oq} {cs : List E} (hcl : cs.length = s.ncells) :
    digestHalves (keccak256 (cellsBytes cs)) =
      (firstOutputCell (leafState s.ncells cs s.B), secondOutputCell false (leafState s.ncells cs s.B)) := by
  have h := final_chain (cells := cs) (len := 16 * s.ncells) (pre := []) (n := 0)
    (O := fun k ↦ leafState s.ncells cs (k + 1)) rfl (by omega) (getD_cellsBytes_of_le (by omega))
    (fun k _ ↦ by
      show leafState s.ncells cs (k + 1) = _
      rw [leafState, ← absorb_step]
      congr 1
      rcases k with _ | k
      · rfl
      · simp [chainPrev, leafState])
  have e : (cellsBytes cs).take (16 * s.ncells) = cellsBytes cs :=
    List.take_of_length_le (by rw [length_cellsBytes, hcl])
  have h2 := h.2
  rw [List.nil_append, e] at h2
  rw [← h2, digestHalves_digestOf]
  rfl

/-- **The leaf hash's `KECCAK`s are exact**: on values holding the leaf's cells `cs` at `pk`, its
tokens naming the states after each block, its digest cells the digest of the cells. -/
theorem oqLeaf_keccakExact {rdm rd : Reader} {σ : Val} {s : Oq} (hs : s.RowShape) {pk : ℕ → ℕ} {kL : ℕ}
    {cs : List E} (hA : ∀ a, Stmt.atom a ∈ oqLeafT s pk kL → a.Holds rdm σ)
    (hcl : cs.length = s.ncells) (hpk : ∀ j < s.ncells, σ (.n (pk j)) = cs.getD j 0)
    (htok : ∀ k, k + 1 < s.B → rd.TokenOf (σ (.n (kL + k + 2))) (leafState s.ncells cs (k + 1)))
    (hdig : (σ (.n (oqDigAt s kL)), σ (.n (oqDigAt s kL + 1))) = digestHalves (keccak256 (cellsBytes cs))) :
    ∀ a, Stmt.atom a ∈ oqLeafT s pk kL → KeccakExact rd σ a := by
  have hL := leafShape_of s hs
  have hB2 := hL.B2
  have hdig' := hdig
  rw [leafState_digest hcl, Prod.mk.injEq] at hdig'
  intro a ha
  cases hk : a.isKeccak
  · exact keccakExact_of_not hk
  have hlc : s.lc = s.lastAt + 8 := rfl
  have hpad := getD_padCells_leaf hL cs hcl
  have hdat' : ∀ j < s.ncells, ((padCells cs (16 * s.ncells))[j]?).getD 0 = σ (.n (pk j)) :=
    fun j hj ↦ by rw [← List.getD_eq_getElem?_getD]; exact getD_padCells_data hL hcl hpk hj
  have hpad' : ∀ j ≤ s.lc, ((padCells cs (16 * s.ncells))[j]?).getD 0 =
      if j < s.ncells then cs.getD j 0
      else if j = s.ncells then (if j = s.lc then oqW81 s else word 1 0) else oqW80 s :=
    fun j hj ↦ by rw [← List.getD_eq_getElem?_getD]; exact hpad j hj
  -- The last block continues the state after `B - 1` blocks and writes the digest.
  have hprevL : rd.TokenOf (σ (.n (kL + s.B))) (leafState s.ncells cs (s.B - 1)) := by
    have := htok (s.B - 2) (by omega)
    rwa [show kL + (s.B - 2) + 2 = kL + s.B by omega, show s.B - 2 + 1 = s.B - 1 by omega] at this
  have hBB : s.B - 1 + 1 = s.B := by omega
  have hlastAt : 17 * (s.B - 1) / 2 = s.lastAt := rfl
  unfold oqLeafT at ha
  rcases List.mem_append.mp ha with ha | ha
  · -- Block `k + 1 < B`.
    obtain ⟨_, hm, ha⟩ := List.mem_flatten.mp ha
    obtain ⟨k, hkr, rfl⟩ := List.mem_map.mp hm
    have hkB : k + 1 < s.B := by rw [List.mem_range] at hkr; omega
    simp only [oqBlockT, List.mem_singleton, Stmt.atom.injEq] at ha
    subst ha
    refine keccakExact_block (P := padCells cs (16 * s.ncells)) (S0 := zeroState) (k := k) rfl rfl
      (B1.cells9_eq_blockMsg fun c hc ↦ ?_) (fun hc ↦ ?_) (fun hc ↦ ?_) rfl (fun h ↦ by simp [oqBlockFlags] at h)
      (fun h ↦ by simp [oqBlockFlags] at h) (fun _ ↦ by simpa [List.range_succ, leafState] using htok k hkB)
    · have hm := hL.mid k hkB
      have hr := getD_padCells_data hL hcl hpk (j := 17 * k / 2 + c) (by omega)
      rw [List.getD_eq_getElem?_getD] at hr
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_range hc, hr]
    · have hk0 : k ≠ 0 := by
        intro h0; subst h0; simp [oqBlockFlags] at hc
      have := htok (k - 1) (by omega)
      rw [show kL + (k - 1) + 2 = kL + k + 1 by omega, show k - 1 + 1 = k by omega] at this
      simpa [hk0, leafState] using this
    · have hk0 : k = 0 := by
        by_contra h0; simp [oqBlockFlags, h0] at hc
      subst hk0
      rfl
  · -- The last block.
    unfold oqLastT at ha
    dsimp only at ha
    have hlast : ∀ {msgs : List V} {outs : List V},
        withImmediate (cells9 (msgs.map σ)) (K.ofBits 0) = blockMsg ((padCells cs (16 * s.ncells)).drop s.lastAt) →
        (outs.map σ).getD 0 0 = σ (.n (oqDigAt s kL)) → (outs.map σ).getD 1 0 = σ (.n (oqDigAt s kL + 1)) →
        KeccakExact rd σ (.keccak msgs (.n (kL + s.B)) outs 0 (oqLastFlags s)) := fun hc h0 h1 ↦ by
      refine keccakExact_block (P := padCells cs (16 * s.ncells)) (S0 := zeroState) (k := s.B - 1) rfl rfl
        (by rw [hlastAt]; exact hc) (fun _ ↦ hprevL) (fun h ↦ by simp [oqLastFlags] at h) rfl (fun _ ↦ ?_)
        (fun _ ↦ ?_) (fun h ↦ by simp [oqLastFlags] at h)
      · rw [h0, hBB]; exact hdig'.1
      · rw [h1, hBB]; exact hdig'.2
    have hA' : ∀ a, Stmt.atom a ∈ oqLastT s pk kL → a.Holds rdm σ := fun a h ↦ hA a (mem_oqLeafT_last h)
    split_ifs at ha with h8
    · simp only [oqLastT, h8, ↓reduceIte] at hA'
      have hc : (Atom.const (.n (kL + s.B + 1)) (oqW81 s)).Holds rdm σ := hA' _ (by simp)
      have hD : oqDigAt s kL = kL + s.B + 1 + 1 := by simp [oqDigAt, Oq.lastN, h8]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
      rcases ha with rfl | rfl
      · simp [Atom.isKeccak] at hk
      refine hlast (B1.cells9_eq_blockMsg fun c hc9 ↦ ?_) (by simp [hD]) (by simp [hD])
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
      simp only [Atom.Holds] at hc
      interval_cases c
      case «8» => simp [List.range_succ, hc]; rw [hpad' _ (by omega)]; simp [← h8, hlc]
      all_goals simp [List.range_succ]; rw [hdat' _ (by omega)]
    · have h7 : s.ncells = s.lastAt + 7 := by have := hL.last; omega
      simp only [oqLastT, h8, ↓reduceIte] at hA'
      have hcp : (Atom.copy (.n (kL + s.B + 1)) (.n (pk (s.lastAt + 6)))).Holds rdm σ := hA' _ (by simp)
      have hc1 : (Atom.const (.n (kL + s.B + 1 + 1)) (word 1 0)).Holds rdm σ := hA' _ (by simp)
      have hc2 : (Atom.const (.n (kL + s.B + 1 + 2)) (oqW80 s)).Holds rdm σ := hA' _ (by simp)
      have hD : oqDigAt s kL = kL + s.B + 1 + 3 := by simp [oqDigAt, Oq.lastN, h8]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · simp [Atom.isKeccak] at hk
      · simp [Atom.isKeccak] at hk
      · simp [Atom.isKeccak] at hk
      refine hlast (B1.cells9_eq_blockMsg fun c hc9 ↦ ?_) (by simp [hD]) (by simp [hD])
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
      simp only [Atom.Holds] at hcp hc1 hc2
      interval_cases c
      case «6» => simp [List.range_succ, hcp]; rw [hdat' _ (by omega)]
      case «7» => simp [List.range_succ, hc1]; rw [hpad' _ (by omega)]; simp [← h7, hlc, h8]
      case «8» =>
        simp [List.range_succ, hc2]; rw [hpad' _ (by omega)]
        simp [show ¬ s.lastAt + 8 < s.ncells by omega, show s.lastAt + 8 ≠ s.ncells by omega]
      all_goals simp [List.range_succ]; rw [hdat' _ (by omega)]

end
end LeanVM.Guest.B1
