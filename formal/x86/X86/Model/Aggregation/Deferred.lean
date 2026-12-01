module

public import X86.Pilot.ADCallees
public import X86.Pilot.HasherModel

/-!
# `aggregation::deferred::aggregate_deferred_claims`: the model

The Rust (`crates/aggregation/src/deferred.rs`) as a total Lean function of its arguments' values, the one both users
read: the binary's contract (`ADDefs.Post` states `ADModel.run` at the least passing nonce, which this wraps) and the
pin against `formal/` (`X86Bridge.PinBatch`). Arguments as `NodeAggModel.Fns.batch` takes them: the table's words,
the public inputs (two elements each), the claims (point, value), the claims' sums end to end. `count` is the model
of `cells::count` (`g_pow`), which the function observes first.

`none` where the binary is not proved to return: off `Dims` (the value part of `ADDefs.Pre`: two claims per public
input, `1024` sums per claim, at least one claim, fewer than `2^32` public inputs, a table of `2^vars` words with
`17 ≤ vars ≤ 40`, every point of `vars` coordinates; it covers every panic of the Rust) or where no nonce below
`u64::MAX` passes the batching grind (`grind` takes the least and never tries `u64::MAX`).
-/

namespace X86.Model.Aggregation.Deferred

open X86 X86.Model X86.Pilot.ADModel X86.Pilot.ADCallees

@[expose] public section

/-- `RECURSION_AGG_LABEL`. -/
def label : List UInt8 := "leanvm/recursion-aggregation/v1".toUTF8.toList

/-- **The arguments as `ADModel.In`**: reads past an end are zero, the label's lanes its Keccak-256 hash's. -/
def inOf (count : Nat → V) (tw : List (BitVec 64)) (pis : List (List V)) (claims : List (List V × V))
    (sums : List V) : In where
  nW := tw.length
  tw j := tw.getD j 0
  npi := pis.length
  pi i h := (pis.getD i []).getD h 0
  nc := claims.length
  pt i := (claims.getD i ([], 0)).1
  val i := (claims.getD i ([], 0)).2
  sums := sums
  cnt := count pis.length
  h j := (Keccak.lane (X86.Pilot.HasherModel.keccak256L label) j).toBitVec

/-- **The shapes the binary is proved on** (the value part of `ADDefs.Pre`). -/
abbrev Dims (I : In) : Prop :=
  I.nc = 2 * I.npi ∧ I.sums.length = 1024 * I.nc ∧ 0 < I.nc ∧ I.npi < 2 ^ 32 ∧ I.nW = 2 ^ Nat.log2 I.nW ∧
    17 ≤ Nat.log2 I.nW ∧ Nat.log2 I.nW ≤ 40 ∧ ∀ i < I.nc, (I.pt i).length = Nat.log2 I.nW

open Classical in
/-- **`grind(bits)`'s nonce**: the least passing one, if it is below `u64::MAX`. -/
noncomputable def nonce (f : X86.Pilot.SampleVecModel.Fs) (bits : Nat) : Option Nat :=
  if h : ∃ n, IsNonce f bits n ∧ n + 1 < 2 ^ 64 then some (Classical.choose h) else none

/-- The streams' names. -/
def msgsName : List UInt8 := "bc_sumcheck_msgs".toUTF8.toList
def starName : List UInt8 := "bc_star_hint".toUTF8.toList

/-- **`aggregate_deferred_claims(table, public_inputs, claims, sums)`**: the hints (`bc_sumcheck_msgs` with the
messages, the nonce first, then `bc_star_hint` with the value) and the reduced claim (the challenges, the value). -/
noncomputable def aggregateDeferredClaims (count : Nat → V) (tw : List (BitVec 64)) (pis : List (List V))
    (claims : List (List V × V)) (sums : List V) : Option (List Strm × (List V × V)) :=
  let I := inOf count tw pis claims sums
  if Dims I then
    (nonce (f1 I) lamBits).map fun n =>
      let r := run gS I n
      (hPush (hPush [] msgsName r.msgs) starName [r.value], (r.chs, r.value))
  else none

/-- The nonce is the least passing one. -/
theorem nonce_isNonce {f : X86.Pilot.SampleVecModel.Fs} {bits n : Nat} (h : nonce f bits = some n) :
    IsNonce f bits n ∧ n + 1 < 2 ^ 64 := by
  unfold nonce at h
  split at h
  · rename_i he
    cases h
    exact Classical.choose_spec he
  · cases h

/-- No nonce: no least passing one below `u64::MAX`. -/
theorem nonce_none {f : X86.Pilot.SampleVecModel.Fs} {bits : Nat} (h : nonce f bits = none) :
    ¬∃ n, IsNonce f bits n ∧ n + 1 < 2 ^ 64 := by
  unfold nonce at h
  split at h
  · cases h
  · assumption

/-- **The model a value**: its guard holds and its nonce is found. -/
theorem isSome_dims {count : Nat → V} {tw : List (BitVec 64)} {pis : List (List V)} {claims : List (List V × V)}
    {sums : List V} (h : (aggregateDeferredClaims count tw pis claims sums).isSome) :
    Dims (inOf count tw pis claims sums) ∧ ∃ n, nonce (f1 (inOf count tw pis claims sums)) lamBits = some n := by
  unfold aggregateDeferredClaims at h
  simp only at h
  by_cases hD : Dims (inOf count tw pis claims sums)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hD)] at h
    refine ⟨hD, ?_⟩
    cases e : nonce (f1 (inOf count tw pis claims sums)) lamBits with
    | none => rw [e] at h; simp at h
    | some n => exact ⟨n, rfl⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hD)] at h
    simp at h

end

end X86.Model.Aggregation.Deferred
