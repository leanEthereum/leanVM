/-
  LeanVM.Guest.B1.LeanPcs.ClaimRole

  `lean_pcs_claim`'s role: the claim it reads, with its record and its point.
-/

module

public import LeanVM.Guest.B1.LeanPcs.ClaimWalk
public import LeanVM.Guest.B1.LeanPcs.ClaimHashes
import LeanVM.Core.Value.Tower
import LeanVM.Core.Value.Bits

/-!
# The claim `lean_pcs_claim` reads

`lean_pcs_claim_raw` (`ClaimWalk.lean`) walks `lean_pcs_claim`'s relation to its arm, with the
hashes as relations. Here the commitment and the claim are named (`walkClaim`), the message cells
hold their bytes, and the hashes' lemmas give the record: the relation gives a commitment and a
claim that the call writes (`lean_pcs_claim_sound`).
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Core.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (Bytes)
open _root_.LeanPcs

@[expose] public section

/-! ## The commitment and the claim of a walk -/

/-- The root whose five lanes are the numbers `rs`. -/
def rootOfNats (rs : List ℕ) : Digest320 :=
  #v[UInt64.ofNat (rs.getD 0 0), UInt64.ofNat (rs.getD 1 0), UInt64.ofNat (rs.getD 2 0),
    UInt64.ofNat (rs.getD 3 0), UInt64.ofNat (rs.getD 4 0)]

/-- **The claim a walk reads**: the commitment of the root of the lanes `rs`, the point, elements
`0` to `n - 1`, and the value, element `n`. -/
def walkClaim (rs : List ℕ) (n : ℕ) (xs : List E) : LeanPcs.Claim :=
  ⟨⟨rootOfNats rs⟩, (List.range n).map fun k ↦ xs.getD k 0, xs.getD n 0⟩

theorem length_walk_point (rs : List ℕ) (n : ℕ) (xs : List E) :
    (walkClaim rs n xs).point.length = n := by simp [walkClaim]

/-- The root's lanes, as numbers, are the numbers it was made of. -/
theorem rootOfNats_toNat {r0 r1 r2 r3 r4 : ℕ} (h0 : r0 < 2 ^ 64) (h1 : r1 < 2 ^ 64)
    (h2 : r2 < 2 ^ 64) (h3 : r3 < 2 ^ 64) (h4 : r4 < 2 ^ 64) :
    (rootOfNats [r0, r1, r2, r3, r4]).toList.map UInt64.toNat = [r0, r1, r2, r3, r4] := by
  show [(UInt64.ofNat r0).toNat, (UInt64.ofNat r1).toNat, (UInt64.ofNat r2).toNat,
    (UInt64.ofNat r3).toNat, (UInt64.ofNat r4).toNat] = _
  simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2,
    Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4]

/-- The point of a walk's claim is the elements `0` to `n - 1`. -/
theorem walk_point (rs : List ℕ) {n : ℕ} {xs : List E} (hxs : xs.length = n + 1) :
    (walkClaim rs n xs).point = xs.take n := by
  refine List.ext_getElem (by simp [walkClaim, hxs]) fun k h1 h2 ↦ ?_
  have hk : k < n := by simpa [walkClaim] using h1
  have e : (walkClaim rs n xs).point[k] = xs.getD k 0 := by simp [walkClaim]
  rw [e, List.getElem_take, List.getD_eq_getElem _ _ (by omega)]

/-- The elements of a walk's claim are the walk's. -/
theorem walk_elements (rs : List ℕ) {n : ℕ} {xs : List E} (hxs : xs.length = n + 1) :
    (walkClaim rs n xs).point ++ [(walkClaim rs n xs).value] = xs := by
  rw [walk_point rs hxs]
  show xs.take n ++ [xs.getD n 0] = xs
  rw [List.getD_eq_getElem _ _ (by omega), ← List.take_succ_eq_append_getElem (by omega),
    List.take_of_length_le (by omega)]

/-! ## The record and the message cells of a claim -/

/-- The tag's cells lie at `msg` exactly when its two words are loaded there. -/
theorem readsAt_claimTag {rd : Reader} {msg : E} :
    ReadsAt rd msg claimTagCells ↔
      LoadHolds rd msg 0 claimTag0 ∧ LoadHolds rd msg 1 claimTag1 := by
  unfold claimTagCells
  constructor
  · intro h
    exact ⟨h 0 (by simp), h 1 (by simp)⟩
  · rintro ⟨h0, h1⟩ k hk
    match k, hk with
    | 0, _ => exact h0
    | 1, _ => exact h1

/-- The word of a lane's number is the lane's word of `K`. -/
theorem word_toNat (w : UInt64) : word w.toNat 0 = ofK (K.ofLane w) := by
  rw [← ofBits_kToNat (K.ofLane w)]
  rfl

/-- The root's lanes, as numbers. -/
def rootNats (root : Digest320) : List ℕ := root.toList.map UInt64.toNat

theorem length_rootNats (root : Digest320) : (rootNats root).length = 5 := by simp [rootNats]

theorem rootNats_lt (root : Digest320) : ∀ r ∈ rootNats root, r < 2 ^ 64 := by
  intro r hr
  obtain ⟨w, -, rfl⟩ := List.mem_map.mp hr
  exact w.toNat_lt

/-- The elements of a claim: the point and the value. -/
def claimElements (claim : LeanPcs.Claim) : List E := claim.point ++ [claim.value]

theorem length_claimElements {n : ℕ} (claim : LeanPcs.Claim) (hsz : claim.point.length = n) :
    (claimElements claim).length = n + 1 := by simp [claimElements, hsz]

/-- **A claim's bytes as numbers**: the digits of its root's lanes and of its elements. -/
def claimDigitsOf (n : ℕ) (claim : LeanPcs.Claim) : List ℕ :=
  claimDigits n (rootNats claim.commitment.root) (claimElements claim)

theorem encode_eq_digitsOf {n : ℕ} (claim : LeanPcs.Claim) (hsz : claim.point.length = n) :
    claim.encode = (claimDigitsOf n claim).map UInt8.ofNat :=
  encode_eq_digits claim hsz

/-- **The cells of a claim's bytes**, after the tag's two in the message `lean_pcs_claim` hashes. -/
def claimCells (n : ℕ) (claim : LeanPcs.Claim) : List E :=
  cellsOfDigits (claimDigitsOf n claim) ((8 + 3 * n) / 2 + 1)

/-- **The claim's cells hold the claim's bytes**, then zeros up to a whole cell. -/
theorem claimCells_holdsBytes {n : ℕ} (hn : n < 256) (claim : LeanPcs.Claim)
    (hsz : claim.point.length = n) :
    HoldsBytes (claimCells n claim) claim.encode := by
  have hlen : (claimDigitsOf n claim).length = 66 + 24 * n := by
    rw [claimDigitsOf, length_claimDigits, length_rootNats, length_claimElements claim hsz]
    omega
  rw [HoldsBytes, encode_eq_digitsOf claim hsz, claimCells,
    cellsBytes_cellsOfDigits (D := claimDigitsOf n claim) (claimDigits_lt hn _ _)
      (by omega), length_cellsOfDigits,
    List.length_map]

/-- **The record's cells from the hashes' words** are the record of the claim, where the words are
the claim's hashes (`MeaningClaimHashes`). -/
theorem claimOutCells_eq (claim : LeanPcs.Claim) {h01 h23 h45 s01 s23 s45 : E}
    (hm : MeaningClaimHashes claim.encode [s01, s23, s45, h01, h23, h45]) :
    claimOutCells (rootNats claim.commitment.root) claim.value h01 h23 h45 s01 s23 s45 =
      (claimRecOf claim).cells := by
  obtain ⟨e1, e2, e3⟩ := hm
  simp only [digestCells0, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at e1
  obtain ⟨rfl, rfl⟩ := e1
  have e2' : ofK (s45.limb 0) =
      E.ofLimbs (K.ofLane (shake256_320 claim.encode)[4]) 0 0 := by
    rw [e2, ofK_eq_ofLimbs]
  have e3' : (claimRecOf claim).hash =
      #v[(h01.limb 0).lane, (h01.limb 1).lane, (h23.limb 0).lane, (h23.limb 1).lane,
        (h45.limb 0).lane] := e3
  have hroot : (rootNats claim.commitment.root).map (word · 0) =
      digestLanes claim.commitment.root := by
    rw [rootNats, List.map_map, digestLanes]
    exact List.map_congr_left fun w _ ↦ word_toNat w
  rw [claimOutCells, hroot, e2', ClaimRec.cells, e3', List.append_assoc, List.append_assoc]
  rfl

/-! ## From a walk to the claim's meaning -/

/-- The walk's commitment has the walk's root lanes. -/
theorem rootNats_walk {r0 r1 r2 r3 r4 : ℕ} (h0 : r0 < 2 ^ 64) (h1 : r1 < 2 ^ 64)
    (h2 : r2 < 2 ^ 64) (h3 : r3 < 2 ^ 64) (h4 : r4 < 2 ^ 64) (n : ℕ) (xs : List E) :
    rootNats (walkClaim [r0, r1, r2, r3, r4] n xs).commitment.root = [r0, r1, r2, r3, r4] :=
  rootOfNats_toNat h0 h1 h2 h3 h4

/-- **A walked claim is the claim's role**: its record at `out` and its point at `point`. -/
theorem claimOut_of_walk {n : ℕ} {rd : Reader} (h16 : 16 ≤ n) (h32 : n ≤ 32) {point out : E}
    {rs : List ℕ} {xs : List E} {msg h01 h23 h45 s01 s23 s45 : E}
    (hw : ClaimWalk rd n point out rs xs msg h01 h23 h45 s01 s23 s45) :
    ClaimOut rd n point out (walkClaim rs n xs) := by
  obtain ⟨hrl, hrlt, hxs, hm0, hm1, hcells, -, hk, hs, -, hout, hpoint⟩ := hw
  obtain ⟨r0, r1, r2, r3, r4, rfl⟩ : ∃ r0 r1 r2 r3 r4, rs = [r0, r1, r2, r3, r4] := by
    match rs, hrl with
    | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
  have hroot := rootNats_walk (hrlt r0 (by simp)) (hrlt r1 (by simp)) (hrlt r2 (by simp))
    (hrlt r3 (by simp)) (hrlt r4 (by simp)) n xs
  have hsz := length_walk_point [r0, r1, r2, r3, r4] n xs
  have hel : claimElements (walkClaim [r0, r1, r2, r3, r4] n xs) = xs := walk_elements _ hxs
  have hcb := claimCells_holdsBytes (by omega : n < 256) (walkClaim [r0, r1, r2, r3, r4] n xs) hsz
  rw [claimCells, claimDigitsOf, hroot, hel] at hcb
  have hmean := claim_hashes_sound h16 h32 (LeanPcs.Claim.encode_length _ hsz)
    (length_cellsOfDigits _ _) (readsAt_claimTag.mpr ⟨hm0, hm1⟩) hcells hcb
    (kp := (claimShape n).getD 3 0) (ks := (claimShape n).getD 4 0)
    (sp := (claimShape n).getD 5 0) (ss := (claimShape n).getD 6 0)
    (pad := (claimShape n).getD 7 0) rfl hk hs
  have hrec := claimOutCells_eq _ hmean
  rw [hroot] at hrec
  refine ⟨hsz, ?_, ?_⟩
  · rw [ClaimRecAt, ← hrec]
    exact hout
  · rw [walk_point _ hxs]
    intro k hk
    have h := hpoint k (by simp only [List.length_take] at hk ⊢; omega)
    simp only [List.getElem_take] at h ⊢
    exact h

/-- `lean_pcs_claim`'s sizes: `LEAN_PCS_MIN_VARIABLES` is `16` and `LEAN_PCS_MAX_VARIABLES` is `32`.
-/
theorem leanPcsVars_eq : leanPcsMinVars = 16 ∧ leanPcsMaxVars = 32 := ⟨rfl, rfl⟩

/-- **`lean_pcs_claim` is sound**, on a memory image: it returns nothing, and for
`nsel = g^i`, a size of leanPCS from `LEAN_PCS_MIN_VARIABLES`, on the window table, there are a
commitment and a claim of that size whose record is at `out` and whose point is at `point`. -/
theorem lean_pcs_claim_sound {rd : Reader} {nsel tabs point out : E} {rets : List E}
    (h : coreProgram.Rel rd fn_idx% «lean_pcs_claim» [nsel, tabs, point, out] rets) :
    rets = [] ∧ ∀ i, leanPcsMinVars + i ≤ leanPcsMaxVars → nsel = gen ^ i → GrindImage rd →
      WinTabs rd tabs → ∃ claim : LeanPcs.Claim, ClaimOut rd (leanPcsMinVars + i) point out claim := by
  have hraw := (lean_pcs_claim_raw rd nsel tabs point out rets).mp h
  refine ⟨claimRaw_rets hraw, fun i hi hn hr ht ↦ ?_⟩
  rw [leanPcsVars_eq.1, leanPcsVars_eq.2] at hi
  rw [leanPcsVars_eq.1]
  obtain ⟨-, j, hj, hnj, rs, xs, msg, h01, h23, h45, s01, s23, s45, hw⟩ :=
    (claimRaw_iff hr ht nsel point out rets).mp hraw
  obtain rfl : j = i := gen_pow_inj (by omega) (by omega) (hnj.symm.trans hn)
  exact ⟨_, claimOut_of_walk (by omega) (by omega) hw⟩

/-! ## The call on the honest memory -/

/-- **The carries `lean_pcs_claim` writes** for a claim: the two lanes each pair's first cell starts
from. -/
def claimCarries (n : ℕ) (claim : LeanPcs.Claim) : List E :=
  carryCells (claimDigitsOf n claim) ((n + 1) / 2)

end
end LeanVM.Guest.B1.LeanPcs
