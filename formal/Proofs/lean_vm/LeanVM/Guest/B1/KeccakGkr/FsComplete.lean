/-
  LeanVM.Guest.B1.KeccakGkr.FsComplete

  The sponge templates, completely: on an evaluated valuation (`Fwd.Good`), `fs_next`,
  `challenge_from_state` and a `KECCAK` atom hold once their words are in memory.
-/

module

public import LeanVM.Guest.B1.Fwd.Eval
public import LeanVM.Guest.B1.Fs.Templates
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Core.Value.Tower
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Data.List.GetD
import LeanVM.Guest.B1.Digest.PairComplete

/-!
# The sponge templates, completely

* `fsNext_complete`: `fs_next`'s word read from memory (not a store), so the word is the
  memory's, its packed cells the scalar's rate cells (`Keccak.scalarCells`), and the template
  holds.
* `keccakA_complete`: `fs_perm`'s `KECCAK` atom holds once the words it reads are as layout `0` says (`Cells0`,
  `cells0_of`): the evaluator gives its twelve outputs the cells of `permOf` of them.
* `KECCAK` cells, the words a permutation reads: `fsPack_cells_limb2` (the two cells of `fs_pack`),
  `zero_limb2` (the padding run's zeros).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Value.Keccak (cellsOfState)
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

variable {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

/-- **`fs_pack` on an evaluated valuation**: its honest values, the hinted top limb the word's. -/
theorem fsPack_vals_of_good {x : V} {b t : ℕ} (hx : x.idx < b)
    (hg : ∀ s ∈ fsPackT x b t, GoodS rd S w σ s) :
    FsPackOk σ x b t ∧ σ (.n (b + 2)) = ofK ((σ x).limb 2) := by
  simp only [fsPackT, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, GoodS, Good] at hg
  obtain ⟨h0, h1, hl, -, h3, h4, h5, h6, h7⟩ := hg
  simp only [show x.idx < (V.n (b + 1)).idx ∧ (V.n b).idx < (V.n (b + 1)).idx from
    ⟨by simp; omega, by simp⟩] at h1
  simp only [show b + 3 < b + 4 ∧ b + 2 < b + 4 from ⟨by omega, by omega⟩] at h4
  have h2 : σ (.n (b + 2)) = ofK ((σ x).limb 2) := by
    have := hl 0 (by simp)
    simp only [List.getElem_cons_zero, limbAt, show (0 : ℕ) < 3 by decide, ↓reduceDIte] at this
    rw [this, h1, h0, ← mul_y_limb0]
    rfl
  exact ⟨⟨h0, h1, by rw [h2]; exact ofK_isInK _, h3, h4, h5, h6, h7⟩, h2⟩

/-- **`fs_next` on an evaluated valuation**: the word read from memory, its packed cells the
scalar's rate cells, and the template holds. -/
theorem fsNext_complete {cur : V} {off b : ℕ} (hg : ∀ s ∈ fsNextT cur off b, GoodS rd S w σ s)
    (hnS : Atom.load (.n b) cur off ∉ S) {v : E} (hv : LoadHolds rd (σ cur) off v) :
    σ (.n b) = v ∧ (σ (.n (b + 6)), σ (.n (b + 8))) = Keccak.scalarCells v dsObserve ∧
      ∀ {next : Prop} {kret : List E → Prop},
        next → Stmt.HoldsList C rd σ (fsNextT cur off b) next kret := by
  have hl : GoodS rd S w σ (.atom (.load (.n b) cur off)) := hg _ (List.mem_cons_self ..)
  have hp : ∀ s ∈ fsPackT (.n b) (b + 1) dsObserve, GoodS rd S w σ s :=
    fun s hs ↦ hg s (List.mem_cons_of_mem _ hs)
  simp only [GoodS, Good] at hl
  have eb : σ (.n b) = v := by
    rcases hl with h | h
    · exact absurd h hnS
    · rw [h, Digest.rdAt_of_load hv]
  obtain ⟨hok, htop⟩ := fsPack_vals_of_good (by simp) hp
  refine ⟨eb, ?_, fun {next kret} hn ↦ ?_⟩
  · have hc := fsPackT_cells hok (by
      obtain ⟨-, -, -, h3, h4, h5, -, -⟩ := hok
      rw [h5, h4, h3, htop, show σ (.n b) + word 0 0 1 * ofK ((σ (.n b)).limb 2) =
        (Keccak.scalarCells (σ (.n b)) dsObserve).1 from by rw [scalarCells_eq]]
      exact (scalarCells_limb2 _ _).1)
    rw [← eb]
    exact hc
  · exact (holds_fsNextT cur off b next kret).2 ⟨⟨by rw [eb]; exact hv, hok⟩, hn⟩

/-- Eight `KECCAK` cells, then a state's capacity cells, are words as layout `0` says. -/
theorem cells0_of {rate cap : List V} {T : KeccakState} (hr : rate.length = 8)
    (hk : ∀ v ∈ rate, (σ v).limb 2 = 0) (hc : cap.map σ = capOf T) : Cells0 ((rate ++ cap).map σ) := by
  have hl : (rate.map σ).length = 8 := by rw [List.length_map, hr]
  rw [List.map_append, hc]
  refine ⟨fun c h9 h10 ↦ ?_, ?_⟩
  · rw [cellsOf]
    rcases Nat.lt_or_ge c.val 8 with h | h
    · rw [List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem _ _ (by omega), List.getElem_map]
      exact hk _ (List.getElem_mem _)
    · rw [List.getD_append_right _ _ _ _ (by omega), hl]
      obtain h | h : c.val = 8 ∨ c.val = 11 := by omega
      all_goals rw [h]; rfl
  · rw [List.getD_append_right _ _ _ _ (by omega), hl]
    rfl

/-- **`fs_perm`'s `KECCAK` atom on an evaluated valuation** holds once the words it reads are as layout
`0` says: the evaluator computes its outputs from them. -/
theorem keccakA_complete {ins outs : List V} (hi : ins.length = 12) (ho : outs.length = 12)
    (hg : Good rd S w σ (.keccak ins outs fsFlags)) (he : Cells0 (ins.map σ)) :
    (Atom.keccak ins outs fsFlags).Holds rd σ := by
  obtain ⟨input, hin, -⟩ := (keccakHolds_fs (ins := ins.map σ)
    (outs := (List.finRange 12).map (cellsOfState (permOf (ins.map σ)) false))).mpr
    ⟨he, fun c ↦ by simp [List.getD_eq_getElem?_getD]⟩
  refine holds_of_good hg ⟨?_, by rw [ho]; rfl⟩
  rw [hin]
  rfl

/-! ## `KECCAK` cells -/

/-- **`fs_pack`'s cells are `KECCAK` cells** on an evaluated valuation. -/
theorem fsPack_cells_limb2 {x : V} {b t : ℕ} (hx : x.idx < b)
    (hg : ∀ s ∈ fsPackT x b t, GoodS rd S w σ s) :
    (σ (.n (b + 5))).limb 2 = 0 ∧ (σ (.n (b + 7))).limb 2 = 0 := by
  obtain ⟨hok, htop⟩ := fsPack_vals_of_good hx hg
  obtain ⟨-, -, -, h3, h4, h5, h6, h7⟩ := hok
  have e := scalarCells_limb2 (σ x) t
  rw [scalarCells_eq] at e
  rw [h5, h4, h3, htop, h7, h6, htop]
  exact e

/-- **The padding run's zeros** are `KECCAK` cells. -/
theorem zero_limb2 {v : E} (h : v = 0) : v.limb 2 = 0 := by
  rw [h]; rfl

end
end LeanVM.Guest.B1.VerifySub
