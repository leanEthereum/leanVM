/-
  LeanVM.Guest.B1.KeccakGkr.Lib

  The vocabulary of the Keccak GKR proofs: the rate cells of waiting scalars, runs of words,
  blocks of atoms, loops and `fs_next`'s cells.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.InterfaceP
public import LeanVM.Guest.B1.Fs.Templates
public import LeanVM.Guest.B1.Common.Atoms
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The Keccak GKR proofs' shared lemmas

* `rateOf_nil` … `rateOf_four`: the rate cells of `k ≤ 4` waiting scalars (`Keccak.scalarCells`);
* `fsNext_scalar`: `fs_next`'s two cells are the scalar's rate cells, once they are `KECCAK` cells;
* `CapV σ cap S`: the five values a permutation reads as its state's cells `8..12` hold `capOf S`
  (loaded through a pointer naming `S`, `capV_of_load`, or the cells `8..12` of a run of `S`,
  `runOf_vRun`); `permV`: a permutation of the rate values of the waiting scalars and such a
  capacity writes the run of the next state; `permV_cells`: the words a permutation reads are
  `KECCAK` cells; `runOf_challengeT`: `challenge_from_state` on a run is its state's challenge.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-! ## Rate cells -/

theorem range8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl

theorem rateCell_fst (ps : List (E × ℕ)) (k : ℕ) (hk : k < ps.length) :
    Keccak.rateCell ps (2 * k) = (Keccak.scalarCells ps[k].1 ps[k].2).1 :=
  congrArg Prod.fst (Keccak.rateCell_scalar ps k hk)

theorem rateCell_snd (ps : List (E × ℕ)) (k : ℕ) (hk : k < ps.length) :
    Keccak.rateCell ps (2 * k + 1) = (Keccak.scalarCells ps[k].1 ps[k].2).2 :=
  congrArg Prod.snd (Keccak.rateCell_scalar ps k hk)

theorem rateOf_nil : rateOf [] = [0, 0, 0, 0, 0, 0, 0, 0] := by
  simp only [rateOf, range8, List.map_cons, List.map_nil,
    Keccak.rateCell_past [] (Nat.zero_le _)]

theorem rateOf_two (a b : E × ℕ) :
    rateOf [a, b] = [(Keccak.scalarCells a.1 a.2).1, (Keccak.scalarCells a.1 a.2).2,
      (Keccak.scalarCells b.1 b.2).1, (Keccak.scalarCells b.1 b.2).2, 0, 0, 0, 0] := by
  have h0 : Keccak.rateCell [a, b] 0 = (Keccak.scalarCells a.1 a.2).1 :=
    rateCell_fst [a, b] 0 (by simp)
  have h1 : Keccak.rateCell [a, b] 1 = (Keccak.scalarCells a.1 a.2).2 :=
    rateCell_snd [a, b] 0 (by simp)
  have h2 : Keccak.rateCell [a, b] 2 = (Keccak.scalarCells b.1 b.2).1 :=
    rateCell_fst [a, b] 1 (by simp)
  have h3 : Keccak.rateCell [a, b] 3 = (Keccak.scalarCells b.1 b.2).2 :=
    rateCell_snd [a, b] 1 (by simp)
  have h4 : Keccak.rateCell [a, b] 4 = 0 := Keccak.rateCell_past [a, b] (by simp)
  have h5 : Keccak.rateCell [a, b] 5 = 0 := Keccak.rateCell_past [a, b] (by simp)
  have h6 : Keccak.rateCell [a, b] 6 = 0 := Keccak.rateCell_past [a, b] (by simp)
  have h7 : Keccak.rateCell [a, b] 7 = 0 := Keccak.rateCell_past [a, b] (by simp)
  simp only [rateOf, range8, List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h5, h6, h7]

theorem rateOf_three (a b c : E × ℕ) :
    rateOf [a, b, c] = [(Keccak.scalarCells a.1 a.2).1, (Keccak.scalarCells a.1 a.2).2,
      (Keccak.scalarCells b.1 b.2).1, (Keccak.scalarCells b.1 b.2).2,
      (Keccak.scalarCells c.1 c.2).1, (Keccak.scalarCells c.1 c.2).2, 0, 0] := by
  have h0 : Keccak.rateCell [a, b, c] 0 = (Keccak.scalarCells a.1 a.2).1 :=
    rateCell_fst [a, b, c] 0 (by simp)
  have h1 : Keccak.rateCell [a, b, c] 1 = (Keccak.scalarCells a.1 a.2).2 :=
    rateCell_snd [a, b, c] 0 (by simp)
  have h2 : Keccak.rateCell [a, b, c] 2 = (Keccak.scalarCells b.1 b.2).1 :=
    rateCell_fst [a, b, c] 1 (by simp)
  have h3 : Keccak.rateCell [a, b, c] 3 = (Keccak.scalarCells b.1 b.2).2 :=
    rateCell_snd [a, b, c] 1 (by simp)
  have h4 : Keccak.rateCell [a, b, c] 4 = (Keccak.scalarCells c.1 c.2).1 :=
    rateCell_fst [a, b, c] 2 (by simp)
  have h5 : Keccak.rateCell [a, b, c] 5 = (Keccak.scalarCells c.1 c.2).2 :=
    rateCell_snd [a, b, c] 2 (by simp)
  have h6 : Keccak.rateCell [a, b, c] 6 = 0 := Keccak.rateCell_past [a, b, c] (by simp)
  have h7 : Keccak.rateCell [a, b, c] 7 = 0 := Keccak.rateCell_past [a, b, c] (by simp)
  simp only [rateOf, range8, List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h5, h6, h7]

theorem rateOf_four (a b c d : E × ℕ) :
    rateOf [a, b, c, d] = [(Keccak.scalarCells a.1 a.2).1, (Keccak.scalarCells a.1 a.2).2,
      (Keccak.scalarCells b.1 b.2).1, (Keccak.scalarCells b.1 b.2).2,
      (Keccak.scalarCells c.1 c.2).1, (Keccak.scalarCells c.1 c.2).2,
      (Keccak.scalarCells d.1 d.2).1, (Keccak.scalarCells d.1 d.2).2] := by
  have h0 : Keccak.rateCell [a, b, c, d] 0 = (Keccak.scalarCells a.1 a.2).1 :=
    rateCell_fst [a, b, c, d] 0 (by simp)
  have h1 : Keccak.rateCell [a, b, c, d] 1 = (Keccak.scalarCells a.1 a.2).2 :=
    rateCell_snd [a, b, c, d] 0 (by simp)
  have h2 : Keccak.rateCell [a, b, c, d] 2 = (Keccak.scalarCells b.1 b.2).1 :=
    rateCell_fst [a, b, c, d] 1 (by simp)
  have h3 : Keccak.rateCell [a, b, c, d] 3 = (Keccak.scalarCells b.1 b.2).2 :=
    rateCell_snd [a, b, c, d] 1 (by simp)
  have h4 : Keccak.rateCell [a, b, c, d] 4 = (Keccak.scalarCells c.1 c.2).1 :=
    rateCell_fst [a, b, c, d] 2 (by simp)
  have h5 : Keccak.rateCell [a, b, c, d] 5 = (Keccak.scalarCells c.1 c.2).2 :=
    rateCell_snd [a, b, c, d] 2 (by simp)
  have h6 : Keccak.rateCell [a, b, c, d] 6 = (Keccak.scalarCells d.1 d.2).1 :=
    rateCell_fst [a, b, c, d] 3 (by simp)
  have h7 : Keccak.rateCell [a, b, c, d] 7 = (Keccak.scalarCells d.1 d.2).2 :=
    rateCell_snd [a, b, c, d] 3 (by simp)
  simp only [rateOf, range8, List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h5, h6, h7]

/-! ## Records and runs -/

/-- Words read at `p·g^a` are words read at `p` from offset `a`. -/
theorem readsAt_gen_pow_mul {p : E} {a : ℕ} {xs : List E} :
    ReadsAt rd (p * gen ^ a) xs ↔ ∀ k (hk : k < xs.length), LoadHolds rd p (a + k) xs[k] := by
  simp only [ReadsAt, loadHolds_mul_gen_pow]

/-- Two runs of words, one after the other. -/
theorem readsAt_append {p : E} {xs ys : List E} :
    ReadsAt rd p (xs ++ ys) ↔ ReadsAt rd p xs ∧ ReadsAt rd (p * gen ^ xs.length) ys := by
  rw [readsAt_gen_pow_mul]
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have := h k (by simp; omega)
      rwa [List.getElem_append_left hk] at this
    · have := h (xs.length + k) (by simp; omega)
      rw [List.getElem_append_right (by omega)] at this
      simpa using this
  · rintro ⟨hx, hy⟩ k hk
    by_cases h : k < xs.length
    · rw [List.getElem_append_left h]; exact hx k h
    · rw [List.getElem_append_right (by omega)]
      have := hy (k - xs.length) (by simp at hk; omega)
      rwa [show xs.length + (k - xs.length) = k by omega] at this

/-! ## Statement lists without `ret` -/

theorem noRetList_append : ∀ (a b : List Stmt),
    Stmt.noRetList (a ++ b) = (Stmt.noRetList a && Stmt.noRetList b)
  | [], b => by simp [Stmt.noRetList]
  | s :: a, b => by
    simp only [List.cons_append, Stmt.noRetList, noRetList_append a b, Bool.and_assoc]

theorem noRetList_flatten_map (f : ℕ → List Stmt) (h : ∀ i, Stmt.noRetList (f i) = true) :
    ∀ l : List ℕ, Stmt.noRetList (l.map f).flatten = true
  | [] => rfl
  | i :: l => by
    rw [List.map_cons, List.flatten_cons, noRetList_append, h i, noRetList_flatten_map f h l]; rfl

/-! ## Blocks of atoms, by kernel evaluation

A body's statements without `ret`, `pre`, hold one by one: the statement at position `k`, found
by kernel evaluation (`stmtEqb`), holds. -/

/-- An atom statement. -/
def isAtom : Stmt → Bool
  | .atom _ => true
  | _ => false

theorem allAtoms_of_all {ss : List Stmt} (h : ss.all isAtom = true) : AllAtoms ss := by
  intro s hs
  have := List.all_eq_true.1 h s hs
  cases s <;> simp_all [isAtom]

/-- **An atom of a block of atoms holds**, found by kernel evaluation. -/
theorem atom_of_block {ss : List Stmt} (hall : ss.all isAtom = true) {next : Prop}
    {kret : List E → Prop} (hb : Stmt.HoldsList C rd σ ss next kret) (a : Atom)
    (hm : ss.any (fun s ↦ stmtEqb s (.atom a)) = true) : a.Holds rd σ := by
  obtain ⟨hall', -⟩ := (holdsList_atoms (allAtoms_of_all hall) next kret).1 hb
  obtain ⟨s, hs, he⟩ := List.any_eq_true.1 hm
  rw [stmtEqb_sound he] at hs
  exact hall' a hs

/-! ## Loops -/

/-- **A `mul_range` loop, soundness**: if the helper's relation at depth `d + 1` at `x` gives the
body's meaning `B x` and, when `x·g ≠ N`, the call at `x·g` one level shallower, then from `g^k`
to `N = g^m` (`m` below the order of `g`) the body holds at every `g^j`, `k ≤ j < m`. -/
theorem loop_sound {P : Core.Program} {f : FnId} {ps : List E} {N : E} {B : E → Prop} {m : ℕ}
    (hstep : ∀ d x, P.relN rd (d + 1) f (x :: ps) [] →
      B x ∧ (x * gen + N ≠ 0 → P.relN rd d f (x * gen :: ps) []))
    (hN : N = gen ^ m) (hm : m < ordG) :
    ∀ k, P.Rel rd f (gen ^ k :: ps) [] → ∀ j, k ≤ j → j < m → B (gen ^ j) := by
  rintro k ⟨d, hd⟩
  induction d generalizing k with
  | zero => exact hd.elim
  | succ d ih =>
    obtain ⟨hB, hnext⟩ := hstep d _ hd
    intro j hkj hjm
    rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
    · exact hB
    · have hne : gen ^ k * gen + N ≠ 0 := by
        intro h0
        rw [gen_pow_add_eq_zero_iff, hN] at h0
        have := gen_pow_inj hm (by unfold ordG at hm; omega) h0
        omega
      have := hnext hne
      rw [gen_pow_mul_gen] at this
      exact ih (k + 1) this j hlt hjm

/-- A sponge with nothing waiting is its state's. -/
theorem Fs.eq_of_pend {s : Fs} (h : s.pend = []) : s = ⟨s.state, []⟩ := by
  cases s
  simp_all

/-! ## `fs_pack`'s cells -/

/-- **`fs_next`'s cells** (`fsNextT cur off b`): the cells `b + 6`, `b + 8` are the read word's
rate cells with the tag `DS_OBSERVE`, once the first is a `KECCAK` cell. -/
theorem fsNext_scalar {b : ℕ} (h : FsPackOk σ (.n b) (b + 1) dsObserve)
    (hz : (σ (.n (b + 6))).limb 2 = 0) :
    (σ (.n (b + 6)), σ (.n (b + 8))) = Keccak.scalarCells (σ (.n b)) dsObserve :=
  fsPackT_cells h hz

/-! ## A sponge in values -/

/-- The five values `cap` a permutation reads as cells `8..12` hold the state `S`'s `capOf`. -/
def CapV (σ : Val) (cap : List V) (S : KeccakState) : Prop := cap.map σ = capOf S

theorem length_capOf (S : KeccakState) : (capOf S).length = 5 := by simp [capOf]

theorem CapV.length {cap : List V} {S : KeccakState} (h : CapV σ cap S) : cap.length = 5 := by
  have := congrArg List.length h
  rwa [List.length_map, length_capOf] at this

/-- **The capacity values of a state are `KECCAK` cells.** -/
theorem capV_limb2 {cap : List V} {S : KeccakState} (h : CapV σ cap S) :
    ∀ v ∈ cap, (σ v).limb 2 = 0 := by
  intro v hv
  have hm : σ v ∈ capOf S := by rw [← h]; exact List.mem_map_of_mem hv
  simp only [capOf, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with e | e | e | e | e <;> rw [e] <;> exact cellsOfState_limb2 _ _ _

/-- **The five loads through a pointer naming `S`** (`stLoadT`) hold its `capOf`. -/
theorem capV_of_load {p : V} {b : ℕ} {S : KeccakState} (h : StLoadOk rd σ p b)
    (hp : PtrOf rd (σ p) S) : CapV σ (vRun b 5) S :=
  stLoadT_capOf h hp

/-- **A run of `S`** from `o` (a permutation's thirteen outputs): its first two cells, and its
cells `8..12`, the capacity the next permutation reads. -/
theorem runOf_vRun {o : ℕ} {S : KeccakState} (h : RunOf σ (vRun o 13) S) :
    σ (.n o) = cellsOfState S false 0 ∧ σ (.n (o + 1)) = cellsOfState S false 1 ∧
      CapV σ (vRun (o + 8) 5) S := by
  have hc := h.cap_eq (by simp)
  refine ⟨?_, ?_, ?_⟩
  · have := h 0 (by omega)
    rwa [List.getD_eq_getElem _ _ (by simp), getElem_vRun, Nat.add_zero] at this
  · have := h 1 (by omega)
    rwa [List.getD_eq_getElem _ _ (by simp), getElem_vRun] at this
  · unfold CapV
    rw [← hc]
    congr 1

/-- **`challenge_from_state` on a run of `S`** (`challengeT (.n o) (.n (o + 1)) b`): the value
`b + 2` is `S`'s challenge. -/
theorem runOf_challengeT {o b : ℕ} {S : KeccakState} (h : RunOf σ (vRun o 13) S)
    (hc : ChallengeOk σ (.n o) (.n (o + 1)) b) : σ (.n (b + 2)) = challengeOf S :=
  challengeT_value hc (runOf_vRun h).1 (runOf_vRun h).2.1

/-- **A permutation of the sponge `s`** (`permA`): on the rate values of its waiting scalars and the
capacity of its state, its output run from `o` is a run of `s.perm`. -/
theorem permV {rate cap : List V} {o z : ℕ} {s : Fs} (hr : rate.map σ = rateOf s.pend)
    (hc : CapV σ cap s.state) (hz : σ (.n z) = 0 ∧ σ (.n (z + 1)) = 0)
    (hk : (Atom.keccak (rate ++ cap ++ zeroSlots z) (vRun o 13) fsFlags).Holds rd σ) :
    RunOf σ (vRun o 13) s.perm := by
  have hrl : rate.length = 8 := by simpa [rateOf] using congrArg List.length hr
  rw [holds_keccak_permA (by simp [hrl, hc.length]) (by simp) hz] at hk
  exact permA_carried (S := s.state) (pend := s.pend) (by simp) (by rw [List.map_append, hr, hc])
    hk.2

/-- **The words a permutation reads are `KECCAK` cells**: their top limbs are zero. -/
theorem permV_cells {ins : List V} {o z : ℕ} (hi : ins.length = 13)
    (hz : σ (.n z) = 0 ∧ σ (.n (z + 1)) = 0)
    (hk : (Atom.keccak (ins ++ zeroSlots z) (vRun o 13) fsFlags).Holds rd σ) :
    ∀ v ∈ ins, (σ v).limb 2 = 0 := by
  rw [holds_keccak_permA hi (by simp) hz] at hk
  intro v hv
  obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hv
  exact hk.1 ⟨k, by omega⟩

/-- The rate values of a full queue of waiting scalars: their cells. -/
theorem rateOf_full {pend : List (E × ℕ)} (h : pend.length = 4) : rateOf pend = pendCells pend := by
  rw [rateOf_eq_cells _ (by omega), h]
  simp

end
end LeanVM.Guest.B1.VerifySub
