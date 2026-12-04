/-
  Guest.Functions.Main.AggCLib

  What an evaluated valuation (`ForwardEval.ev`) gives of `fs_pack`s and loads, for the
  completeness of `aggregate_claims` and its loops.
-/

module

public import Guest.Functions.Digest.PairComplete
public import Guest.Functions.Da.AtBase
public import Guest.Functions.Digest.LoopComplete
public import Guest.Functions.Main.Aggregate
public import Guest.Functions.ForwardEval.Canon

/-!
# `aggregate_claims`' honest memory

For `m` children `cs` and the hints `h`: a row's thirteen words (`rowW`: the capacity cells, then
the rate cells of the waiting scalars), the absorbing rows' sponges (`absSt`), the running claim
(`claimAt`) and weight (`weightAt`) after `c` children, the lambdas the powers of the challenge
`λ` the nonce's permutation draws (`lamA`). `AggPtrs`: `aggregate_claims`' buffers (the nonce and
the rounds `bc_sumcheck_msgs`, the pointer
tables `lf`, `lc`, the absorbing rows, the records of `bc_chain`, the sumcheck's point,
`bc_point1`, the weights). `AggMem rd P …`: the memory an honest run leaves at them and at `defer_stmt`.

`rowRel_of_reads`: a row of honest words carries its sponge (`RowRel`); `absSt_ok`: the honest
sponges' capacity cells are a state's, their scalars tagged `1`.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
  LeanVM.Guest.Value.Keccak Common Common.Parameters
open LeanVM.Protocol Snark.KeccakHash LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier Iop Common.Parameters Common.Transcript
open LeanVM.Guest.Functions.Digest LeanVM.Node

@[expose] public section

/-- A row's thirteen words: the capacity cells, then the rate cells of the waiting scalars. -/
def rowW (s : Fs) : List E := s.cap ++ rateOf s.pend

/-- The absorbing row `c`'s sponge: after the count and the first `c` children's words. -/
def absSt (m : ℕ) (cs : List ChildClaims) (c : ℕ) : Fs :=
  aggS0.absorbAll (Batch.childCountCells m ++ (cs.take c).flatMap Batch.childCells) dsObserve

/-- The batching's challenge `λ`: the challenge of the hinted nonce's permutation. -/
def lamA (cs : List ChildClaims) (h : BatchingHints) : E := challengeOf (aggN cs h.lambdaGrindNonce)

/-- The running claim after `c` children. -/
def claimAt (cs : List ChildClaims) (h : BatchingHints) (c : ℕ) : E :=
  sumE (List.zipWith (fun c l ↦ l.1 * c.freshClaim.bytecodeValue + l.2 * c.carriedClaim.bytecodeValue)
    (cs.take c) (Batch.lambdaPowers (lamA cs h) c))

/-- The running weight after `c` children, at the sumcheck's point. -/
def weightAt (cs : List ChildClaims) (h : BatchingHints) (c : ℕ) : E :=
  sumE (List.zipWith (fun c l ↦ l.1 * eqEval c.freshClaim.bytecodePoint (aggRun cs h).1.1 +
    l.2 * eqEval c.carriedClaim.bytecodePoint (aggRun cs h).1.1) (cs.take c)
    (Batch.lambdaPowers (lamA cs h) c))

/-- The claim `aggregate_claims` writes: the sumcheck's point, the hinted value. -/
def aggOut (cs : List ChildClaims) (h : BatchingHints) : BytecodeClaim :=
  ⟨(aggRun cs h).1.1, h.finalBytecodeValue⟩

/-- `aggregate_claims`' buffers. -/
structure AggPtrs where
  msgs : E
  lf : E
  lc : E
  absorb : E
  chain : E
  pt : E
  pt1 : E
  w : E

/-- **The memory an honest run of `aggregate_claims` leaves** at the pointers `P` and at
`defer_stmt` (`dst`), for the children `cs` (their claims through `cfresh`, `ccarried`) and the
hints `h`. -/
structure AggMem (rd : Reader) (cfresh ccarried dst : E) (cs : List ChildClaims) (h : BatchingHints)
    (P : AggPtrs) : Prop where
  absorb : ∀ c ≤ cs.length, ReadsAt rd (P.absorb * (gen ^ c) ^ 13) (rowW (absSt cs.length cs c))
  lf : ∀ c < cs.length, LoadHolds rd (P.lf * gen ^ c) 0 (cfresh * (gen ^ c) ^ 24)
  lc : ∀ c < cs.length, LoadHolds rd (P.lc * gen ^ c) 0 (ccarried * (gen ^ c) ^ 24)
  chain : ∀ c ≤ cs.length, ReadsAt rd (P.chain * (gen ^ c) ^ 2)
    [lamA cs h ^ (2 * c), claimAt cs h c]
  msgs : ReadsAt rd P.msgs (h.lambdaGrindNonce :: h.sumcheckMessages.flatMap fun g => [g.1, g.2])
  pt : ReadsAt rd P.pt (aggRun cs h).1.1
  pt1 : ReadsAt rd P.pt1 ((aggRun cs h).1.1.map (1 + ·))
  w : ∀ c ≤ cs.length, LoadHolds rd (P.w * gen ^ c) 0 (weightAt cs h c)
  dst : ReadsAt rd dst (aggOut cs h).toWords

/-! ## Honest rows -/

/-- The sponge's capacity cells are a state's, its scalars tagged `1`, at most four. -/
def StOk (s : Fs) : Prop :=
  (∃ S, s.cap = capOf S) ∧ s.pend.length ≤ 4 ∧ ∀ q ∈ s.pend, q.2 = dsObserve

theorem stOk_absorb {s : Fs} (h : StOk s) (x : E) : StOk (s.absorb x dsObserve) := by
  obtain ⟨⟨S, hS⟩, hl, ht⟩ := h
  unfold Fs.absorb
  split
  · refine ⟨⟨_, rfl⟩, by simp, fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [hq]
  · rename_i hne
    refine ⟨⟨S, hS⟩, ?_, fun q hq => ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil]
      simp only [rateScalars] at hne
      omega
    · rcases List.mem_append.mp hq with hq | hq
      · exact ht q hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rw [hq]

theorem stOk_absorbAll : ∀ (xs : List E) {s : Fs}, StOk s → StOk (s.absorbAll xs dsObserve)
  | [], _, h => h
  | x :: xs, _, h => stOk_absorbAll xs (stOk_absorb h x)

theorem stOk_aggS0 : StOk aggS0 := ⟨⟨_, rfl⟩, by simp [aggS0], fun q hq => by simp [aggS0] at hq⟩

theorem absSt_ok (m : ℕ) (cs : List ChildClaims) (c : ℕ) : StOk (absSt m cs c) :=
  stOk_absorbAll _ stOk_aggS0

theorem aggAbs_ok (cs : List ChildClaims) : StOk (aggAbs cs) := stOk_absorbAll _ stOk_aggS0

theorem capOf_length (S : KeccakState) : (capOf S).length = 5 := rfl

theorem rowW_length {s : Fs} (h : StOk s) : (rowW s).length = 13 := by
  obtain ⟨⟨S, hS⟩, -, -⟩ := h
  simp [rowW, hS, capOf_length, rateOf]

theorem rowW_getD_cap {s : Fs} (h : StOk s) {i : ℕ} (hi : i < 5) :
    (rowW s).getD i 0 = s.cap.getD i 0 := by
  obtain ⟨⟨S, hS⟩, -, -⟩ := h
  rw [rowW, List.getD_append _ _ _ _ (by rw [hS, capOf_length]; exact hi)]

theorem rowW_getD_rate {s : Fs} (h : StOk s) {c : ℕ} (hc : c < 8) :
    (rowW s).getD (5 + c) 0 = Keccak.rateCell s.pend c := by
  obtain ⟨⟨S, hS⟩, -, -⟩ := h
  rw [rowW, List.getD_append_right _ _ _ _ (by rw [hS, capOf_length]; omega), hS, capOf_length,
    show 5 + c - 5 = c by omega]
  simp [rateOf, List.getD_eq_getElem?_getD, hc]

/-- **A row of honest words carries its sponge.** -/
theorem rowRel_of_reads {rd : Reader} {p : E} {s : Fs} (hs : StOk s) (h : ReadsAt rd p (rowW s)) :
    RowRel rd p s := by
  have hl := rowW_length hs
  have hm : ∀ k < 13, memAt rd p k = (rowW s).getD k 0 := fun k hk =>
    memAt_of_reads h (by rw [hl]; exact hk)
  obtain ⟨⟨S, hS⟩, hpl, ht⟩ := hs
  refine ⟨?_, hpl, fun k hk => ?_⟩
  · rw [rowCap, hS]
    refine list_eq_of_getD (n := 5) (by rfl) (by simp) fun i hi => ?_
    have e : (List.map (fun i ↦ memAt rd p i) (List.range 5)).getD i 0 = memAt rd p i := by
      simp [List.getD_eq_getElem?_getD, hi]
    rw [e, hm i (by omega), rowW_getD_cap ⟨⟨S, hS⟩, hpl, ht⟩ hi, hS]
  · have e1 := hm (5 + 2 * k) (by omega)
    have e2 := hm (6 + 2 * k) (by omega)
    rw [rowW_getD_rate ⟨⟨S, hS⟩, hpl, ht⟩ (by omega)] at e1
    rw [show 6 + 2 * k = 5 + (2 * k + 1) by omega,
      rowW_getD_rate ⟨⟨S, hS⟩, hpl, ht⟩ (by omega)] at e2
    rw [show 6 + 2 * k = 5 + (2 * k + 1) by omega]
    split
    · rename_i hkl
      refine ⟨ht _ (List.getElem_mem _), ?_⟩
      show (_, _) = _
      rw [e1, e2, Keccak.rateCell_scalar _ k hkl, ht _ (List.getElem_mem _)]
    · rename_i hkl
      rw [e1, e2, Keccak.rateCell_past _ (by omega), Keccak.rateCell_past _ (by omega)]
      exact ⟨rfl, rfl⟩

end
end LeanVM.Guest.Functions.Main
/-!
# Evaluated templates

`pack_vals`: an `fs_pack(x)` from `b` whose atoms are in a block, evaluated, has the honest values
`fsPackVals (σ x) 1`, so its cells are the scalar's rate cells (`pack_cells`). `side_load`: a
load (not a store) reading a word in memory has its side condition; `good_load_val`: its value is
the memory's.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
  LeanVM.Guest.Value.Keccak Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Transcript
open LeanVM.Guest.Functions.Digest LeanVM.Guest.Functions.ForwardEval

@[expose] public section

-- `ForwardEval`'s `Side`/`Good` decide membership with the core `DecidableEq Atom`; `Sig.Decide`'s (reaching
-- here through `Sig.Interface`) would elaborate the `if`s below differently
attribute [local instance high] LeanVM.Guest.Core.instDecidableEqAtom

variable {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

theorem good_of_any {A : List Atom} (hg : ∀ a ∈ A, Good rd S w σ a) {a : Atom}
    (h : A.any (atomEqb a) = true) : Good rd S w σ a := by
  obtain ⟨a', ha', he⟩ := List.any_eq_true.mp h
  rw [atomEqb_sound he]
  exact hg a' ha'

/-- **An evaluated `fs_pack`** has its honest values. -/
theorem pack_vals {A : List Atom} {x : V} {b : ℕ} (h : packIn A x b = true)
    (hg : ∀ a ∈ A, Good rd S w σ a) : ∀ i < 2, σ (.n (b + i)) = fsPackVals (σ x) dsObserve i := by
  have hall := List.all_eq_true.mp h
  have g0 : σ (.n b) = σ x := by
    rcases (Bool.or_eq_true _ _).mp (hall (.copy (.n b) x) (by simp [fsPackA])) with hs | hs
    · simp only [isSelfCopy, decide_eq_true_eq] at hs
      exact congrArg σ hs
    · exact good_of_any hg hs
  have g1 : σ (.n (b + 1)) = word 0 dsObserve := by
    rcases (Bool.or_eq_true _ _).mp
      (hall (.const (.n (b + 1)) (word 0 dsObserve)) (by simp [fsPackA])) with hs | hs
    · simp only [isSelfCopy, Bool.false_eq_true] at hs
    · exact good_of_any hg hs
  intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact g0
  · exact g1

theorem pack_ok {A : List Atom} {x : V} {b : ℕ} (h : packIn A x b = true)
    (hg : ∀ a ∈ A, Good rd S w σ a) : FsPackOk σ x b dsObserve :=
  fsPackOk_of_vals (pack_vals h hg)

/-- An evaluated `fs_pack`'s cells are its scalar's rate cells. -/
theorem pack_cells {A : List Atom} {x : V} {b : ℕ} (h : packIn A x b = true)
    (hg : ∀ a ∈ A, Good rd S w σ a) :
    (σ (.n b), σ (.n (b + 1))) = Keccak.scalarCells (σ x) dsObserve :=
  fsPackT_cells (pack_ok h hg)

/-- A load (not a store) reading a word in memory has its side condition. -/
theorem side_load {d p : V} {o : ℕ} {v : E} (hS : Atom.load d p o ∉ S)
    (h : LoadHolds rd (σ p) o v) : Side rd S σ (.load d p o) := by
  simp only [Side]
  rw [ite_neg' hS]
  exact ⟨h.1, by rw [h.2]; rfl⟩

/-- A load (not a store), evaluated, reads the memory. -/
theorem good_load_val {d p : V} {o : ℕ} (hS : Atom.load d p o ∉ S)
    (h : Good rd S w σ (.load d p o)) : σ d = rdAt rd (σ p) o := by
  rcases h with h | h
  · exact absurd h hS
  · exact h

/-- A load (not a store) of a word in memory, evaluated, holds and reads it. -/
theorem load_of_good {d p : V} {o : ℕ} {v : E} (hS : Atom.load d p o ∉ S)
    (hg : Good rd S w σ (.load d p o)) (h : LoadHolds rd (σ p) o v) :
    σ d = v ∧ (Atom.load d p o).Holds rd σ := by
  have e : σ d = v := by rw [good_load_val hS hg, rdAt_of_load h]
  refine ⟨e, ?_⟩
  show LoadHolds rd (σ p) o (σ d)
  rw [e]; exact h

/-- A load (not a store) found in an evaluated block reads the memory. -/
theorem load_any_val {atoms : List Atom} {x p : V} {o : ℕ} (hnS : ∀ a ∈ atoms, a ∉ S)
    (hg : ∀ a ∈ atoms, Good rd S w σ a) (h : atoms.any (isLoadAt x p o) = true) :
    σ x = rdAt rd (σ p) o ∧ Atom.load x p o ∈ atoms := by
  obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp h
  cases a <;> simp only [isLoadAt, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hp
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hp
  exact ⟨good_load_val (hnS _ ha) (hg _ ha), ha⟩

end
end LeanVM.Guest.Functions.Main
