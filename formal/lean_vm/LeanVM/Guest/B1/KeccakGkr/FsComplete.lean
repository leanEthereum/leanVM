/-
  LeanVM.Guest.B1.KeccakGkr.FsComplete

  The sponge templates, completely: on an evaluated valuation (`Fwd.Good`), `fs_next`,
  `challenge_from_state` and a `KECCAK` atom hold once their words are in memory.
-/

module

public import LeanVM.Guest.B1.Fwd.Eval
public import LeanVM.Guest.B1.Fs.Templates
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.Value.Tower
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The sponge templates, completely

* `fsNext_complete`: `fs_next`'s word read from memory (not a store), so the word is the
  memory's, its packed cells the scalar's rate cells (`Keccak.scalarCells`), and the template
  holds.
* `keccakA_complete`: `fs_perm`'s `KECCAK` atom holds once the words it reads are `KECCAK` cells:
  the evaluator gives its thirteen outputs the cells of `permOf` of them.
* `KECCAK` cells, the words a permutation reads: `fsPack_cells_limb2` (the two cells of `fs_pack`),
  `kecOut_limb2` (an output of a `KECCAK` whose input exists), `stateAt_limb2` (a cell loaded
  through a pointer naming a state), `zero_limb2` (the padding run's zeros).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

variable {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

theorem rdAt_load {p : E} {k : ℕ} {v : E} (h : LoadHolds rd p k v) : rdAt rd p k = v := by
  unfold rdAt; rw [h.2]; rfl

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
    · rw [h, rdAt_load hv]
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

/-- **`fs_perm`'s `KECCAK` atom on an evaluated valuation** holds once its value slots are zero:
the evaluator computes its outputs from the cells it reads. -/
theorem keccakA_complete {ins outs : List V} {z : ℕ} (hi : ins.length = 13) (ho : outs.length = 13)
    (hg : Good rd S w σ (.keccak (ins ++ zeroSlots z) outs fsFlags))
    (hz : σ (.n z) = 0 ∧ σ (.n (z + 1)) = 0) (hk : ∀ v ∈ ins, (σ v).limb 2 = 0) :
    (Atom.keccak (ins ++ zeroSlots z) outs fsFlags).Holds rd σ := by
  have hl : ((ins ++ zeroSlots z).map σ).length = 17 := by simp [hi, zeroSlots]
  have hz' : ∀ k : Fin 4, ((ins ++ zeroSlots z).map σ).getD (13 + k.val) 0 = 0 := by
    intro k
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hl]; omega), Option.getD_some,
      List.getElem_map, List.getElem_append_right (by omega)]
    match k with
    | 0 => simpa [hi, zeroSlots] using hz.1
    | 1 => simpa [hi, zeroSlots] using hz.2
    | 2 => simpa [hi, zeroSlots] using hz.1
    | 3 => simpa [hi, zeroSlots] using hz.2
  have h13 : ∀ k : Fin 13, (((ins ++ zeroSlots z).map σ).getD k.val 0).limb 2 = 0 := by
    intro k
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hl]; omega), Option.getD_some,
      List.getElem_map, List.getElem_append_left (by omega)]
    exact hk _ (List.getElem_mem _)
  obtain ⟨input, hin, -⟩ := (keccakHolds_fs (ins := (ins ++ zeroSlots z).map σ)
    (outs := (List.finRange 13).map (cellsOfState (permOf ((ins ++ zeroSlots z).map σ)) false))).mpr
    ⟨h13, hz', fun c ↦ by simp [List.getD_eq_getElem?_getD]⟩
  refine holds_of_good hg ?_
  change KecSide rd σ (ins ++ zeroSlots z) outs fsFlags
  unfold KecSide
  rw [hin]
  simp [ho, keccakOutCount, KeccakFlagBits.written]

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

/-- **An output of a `KECCAK` whose input exists** (no placed value) is a `KECCAK` cell. -/
theorem kecOut_limb2 {ws : List E} {f : KeccakFlags} {o : E} {c : ℕ} {input : KeccakState}
    (hp : f.place = none) (hin : keccakInput f (cellsOf ws) = some input) :
    (kecOut ws f o c).limb 2 = 0 := by
  unfold kecOut
  rw [hp, hin]
  simp only [Option.elim_some]
  split
  · exact cellsOfState_limb2 _ _ _
  · rfl

/-- **A cell loaded through a pointer naming a state** is a `KECCAK` cell. -/
theorem stateAt_limb2 {p v : E} {S' : KeccakState} {k : ℕ} (hS : StateAt rd p S') (hk : k < 13)
    (hl : LoadHolds rd p k v) : v.limb 2 = 0 := by
  rw [hS.2 k hk v hl]
  exact cellsOfState_limb2 _ _ _

/-- **The padding run's zeros** are `KECCAK` cells. -/
theorem zero_limb2 {v : E} (h : v = 0) : v.limb 2 = 0 := by
  rw [h]; rfl

end
end LeanVM.Guest.B1.VerifySub
