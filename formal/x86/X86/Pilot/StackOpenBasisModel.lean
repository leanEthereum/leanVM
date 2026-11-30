module

public import X86.Pilot.StackOpenModel

/-!
# `initial_basis` part by part (`stack_open::open`'s basis, directives 281 to 798)

The body builds `initial_basis`'s result in place: the claims' blocks (the pool task), the patterns claim by claim
(`patsTo`), the table `A` zero (`from_elem`), then each claim's rows and each ring's rows and term. `termsAt` and `aAt`
are the terms and the table after the patterns of the first `pc` claims, the rows of the first `cd` claims and the
first `rd` rings; `initialBasis_parts`: with everything done they are `initialBasis`.
-/

namespace X86.Pilot.StackOpenModel

open X86.Model X86.Model.Keccak X86.Pilot.ProverTr

@[expose] public section

/-- The patterns of the first `c` claims. -/
def patsTo (claims : List Claim) (c : Nat) : List Pattern :=
  (List.range c).foldl (fun ps c =>
    let cl := claims.getD c ⟨0, []⟩
    addPattern ps c (eqPart cl.point cl.offset 0 6)) []

theorem patsTo_zero (claims : List Claim) : patsTo claims 0 = [] := rfl

theorem patsTo_succ (claims : List Claim) (c : Nat) :
    patsTo claims (c + 1) =
      addPattern (patsTo claims c) c (eqPart (claims.getD c ⟨0, []⟩).point (claims.getD c ⟨0, []⟩).offset 0 6) := by
  unfold patsTo
  rw [List.range_succ, List.foldl_append]
  rfl

theorem patterns_eq (claims : List Claim) : patterns claims = patsTo claims claims.length := rfl

/-- Ring `i`'s term. -/
def ringTerm (laneVars nc : Nat) (ring : RingOpen) (i : Nat) : RingT :=
  let p := ring.points.getD i []
  ⟨eqPart p ring.offset 0 6, eqPart p ring.offset 6 laneVars, p, ring.offset % 2 ^ laneVars, nc + 128 * i⟩

/-- The terms with the patterns of the first `pc` claims and the first `rd` rings. -/
def termsAt (laneVars : Nat) (claims : List Claim) (ring : RingOpen) (pc rd : Nat) : Terms :=
  ⟨laneVars, claims.map (claimBlocks laneVars), patsTo claims pc,
    (List.range rd).map (ringTerm laneVars claims.length ring)⟩

/-- Claim `t`'s entry in lane `l`: `lambda_t L_t(l)`, `nr` the ring's points. -/
def aClaim (logN laneVars : Nat) (claims : List Claim) (lams : List V) (nr t l : Nat) : V :=
  let c := claims.getD t ⟨0, []⟩
  mulE (lams.getD (nr + t) 0) ((eqPart c.point c.offset laneVars logN).getD l 0)

/-- Ring `i`'s entry `w` in lane `l`: `lambda Phi(b_w s(l))` where `s(l)` is nonzero. -/
def aRing (logN laneVars : Nat) (lams : List V) (ring : RingOpen) (phi : List V) (i w l : Nat) : V :=
  let lane := (eqPart (ring.points.getD i []) ring.offset laneVars logN).getD l 0
  if lane = 0 then 0 else mulE (lams.getD i 0) (applyPhi phi (mulE (BitVec.ofNat 128 (2 ^ w)) lane))

/-- **The table** with the rows of the first `cd` claims and the first `rd` rings, zero elsewhere. -/
def aAt (logN laneVars : Nat) (claims : List Claim) (lams : List V) (ring : RingOpen) (phi : List V) (cd rd : Nat) :
    List V :=
  (List.range ((claims.length + 128 * ring.points.length) * 2 ^ (logN - laneVars))).map fun j =>
    let nt := claims.length + 128 * ring.points.length
    if j % nt < claims.length then
      (if j % nt < cd then aClaim logN laneVars claims lams ring.points.length (j % nt) (j / nt) else 0)
    else if (j % nt - claims.length) / 128 < rd then
      aRing logN laneVars lams ring phi ((j % nt - claims.length) / 128) ((j % nt - claims.length) % 128) (j / nt)
    else 0

/-- **`initial_basis` from its parts**, all done. -/
theorem initialBasis_parts (logN laneVars : Nat) (claims : List Claim) (lams : List V) (ring : RingOpen)
    (phi : List V) :
    initialBasis logN laneVars claims lams ring phi =
      (termsAt laneVars claims ring claims.length ring.points.length,
        aAt logN laneVars claims lams ring phi claims.length ring.points.length) := by
  refine Prod.ext rfl ?_
  unfold initialBasis aAt
  dsimp only
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.mp hj
  have hnt : 0 < claims.length + 128 * ring.points.length := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.zero_mul] at hj'; exact Nat.not_lt_zero _ hj'
  have hm := Nat.mod_lt j hnt
  by_cases h1 : j % (claims.length + 128 * ring.points.length) < claims.length
  · simp only [h1, ite_true]
    rfl
  · have h2 : (j % (claims.length + 128 * ring.points.length) - claims.length) / 128 < ring.points.length := by
      omega
    simp only [h1, h2, ite_true, ite_false]
    rfl

end

end X86.Pilot.StackOpenModel
