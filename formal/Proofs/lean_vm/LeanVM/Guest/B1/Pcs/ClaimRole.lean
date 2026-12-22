/-
  LeanVM.Guest.B1.Pcs.ClaimRole

  `pcs_claim`'s role: the claim it reads, with its record, its point and its out-of-domain point.
-/

module

public import LeanVM.Guest.B1.Pcs.ClaimWalk
public import LeanVM.Guest.B1.Pcs.ClaimHashes
public import LeanVM.Guest.B1.Pcs.Ood
import LeanVM.Guest.Value.Tower
import LeanVM.Guest.Value.Bits

/-!
# The claim `pcs_claim` reads

`pcs_claim_holds` (`ClaimWalk.lean`) gives the root's lanes, the elements and the message cells,
with the hashes and the out-of-domain coordinates as relations. Here the commitment and the claim
are named (`walkCommitment`, `walkClaim`), the message cells hold their bytes
(`claimCells_holdsBytes`), and the hashes' lemmas (`claim_hashes_sound`, `pcs_ood_coordinate_iff`)
give the record and the out-of-domain point:

* `claimOut_of_walk`: a walked claim is `ClaimOut` of its commitment and claim;
* **`pcs_claim_sound`**: `pcs_claim`'s relation gives `MeaningPcsClaim`'s statement, on a memory
  image;
* **`pcs_claim_complete`**: the call holds on the honest memory of a commitment and a claim, its
  own buffers (the elements its pairs pop, `claimCells`, `claimCarries`) and the hashes' record
  chains.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (Bytes)
open LeanPcs

@[expose] public section

/-! ## The commitment and the claim of a walk -/

/-- The root whose five lanes are the numbers `rs`. -/
def rootOfNats (rs : List ℕ) : Digest320 :=
  #v[UInt64.ofNat (rs.getD 0 0), UInt64.ofNat (rs.getD 1 0), UInt64.ofNat (rs.getD 2 0),
    UInt64.ofNat (rs.getD 3 0), UInt64.ofNat (rs.getD 4 0)]

/-- **The commitment a walk reads**: the root of the lanes `rs` and the first element. -/
def walkCommitment (rs : List ℕ) (xs : List E) : Commitment := ⟨rootOfNats rs, xs.getD 0 0⟩

/-- **The claim a walk reads**: the point, elements `1` to `n`, and the value, element `n + 1`. -/
def walkClaim (n : ℕ) (xs : List E) : PcsClaim n :=
  ⟨Vector.ofFn fun k : Fin n ↦ xs.getD (k + 1) 0, xs.getD (n + 1) 0⟩

/-- The root's lanes, as numbers, are the numbers it was made of. -/
theorem rootOfNats_toNat {r0 r1 r2 r3 r4 : ℕ} (h0 : r0 < 2 ^ 64) (h1 : r1 < 2 ^ 64)
    (h2 : r2 < 2 ^ 64) (h3 : r3 < 2 ^ 64) (h4 : r4 < 2 ^ 64) :
    (rootOfNats [r0, r1, r2, r3, r4]).toList.map UInt64.toNat = [r0, r1, r2, r3, r4] := by
  show [(UInt64.ofNat r0).toNat, (UInt64.ofNat r1).toNat, (UInt64.ofNat r2).toNat,
    (UInt64.ofNat r3).toNat, (UInt64.ofNat r4).toNat] = _
  simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2,
    Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4]

/-- The point of a walk's claim is the elements `1` to `n`. -/
theorem walk_point {n : ℕ} {xs : List E} (hxs : xs.length = n + 2) :
    (walkClaim n xs).point.toList = (xs.drop 1).take n := by
  refine List.ext_getElem (by simp [hxs]) fun k h1 h2 ↦ ?_
  have hk : k < n := by simpa using h1
  have e : (walkClaim n xs).point.toList[k] = xs.getD (k + 1) 0 := by simp [walkClaim]
  rw [e, List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by omega)]
  congr 1
  exact Nat.add_comm k 1

/-- The elements of a walk's commitment and claim are the walk's. -/
theorem walk_elements (rs : List ℕ) {n : ℕ} {xs : List E} (hxs : xs.length = n + 2) :
    (walkCommitment rs xs).oodValue ::
      ((walkClaim n xs).point.toList ++ [(walkClaim n xs).value]) = xs := by
  rw [walk_point hxs]
  obtain ⟨x0, rest, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < xs.length)
  have hr : rest.length = n + 1 := by simpa using hxs
  show x0 :: (rest.take n ++ [rest.getD n 0]) = x0 :: rest
  rw [List.getD_eq_getElem _ _ (by omega), ← List.take_succ_eq_append_getElem (by omega),
    List.take_of_length_le (by omega)]

/-! ## The record, the message cells and the out-of-domain input of a claim -/

/-- The claim tag's two cells, as `pcs_claim` writes them. -/
theorem claimTagCells_eq :
    claimTagCells = [word 3266028167502062956 469919427683, word 0 0] := by decide +kernel

/-- The tag's cells lie at `msg` exactly when its two words are loaded there. -/
theorem readsAt_claimTag {rd : Reader} {msg : E} :
    ReadsAt rd msg claimTagCells ↔
      LoadHolds rd msg 0 (word 3266028167502062956 469919427683) ∧
        LoadHolds rd msg 1 (word 0 0) := by
  rw [claimTagCells_eq]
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

/-- The elements of a claim: the out-of-domain value, the point and the value. -/
def claimElements {n : ℕ} (commitment : Commitment) (claim : PcsClaim n) : List E :=
  commitment.oodValue :: (claim.point.toList ++ [claim.value])

theorem length_claimElements {n : ℕ} (commitment : Commitment) (claim : PcsClaim n) :
    (claimElements commitment claim).length = n + 2 := by simp [claimElements]

/-- **A claim's bytes as numbers**: the digits of its root's lanes and of its elements. -/
def claimDigitsOf (n : ℕ) (commitment : Commitment) (claim : PcsClaim n) : List ℕ :=
  claimDigits n (rootNats commitment.root) (claimElements commitment claim)

theorem claimBytes_eq_digitsOf (n : ℕ) (commitment : Commitment) (claim : PcsClaim n) :
    claimBytes ⟨n, 1⟩ commitment claim = (claimDigitsOf n commitment claim).map UInt8.ofNat :=
  claimBytes_eq_digits n commitment claim

/-- **The cells of a claim's bytes**, after the tag's two in the message `pcs_claim` hashes. -/
def claimCells (n : ℕ) (commitment : Commitment) (claim : PcsClaim n) : List E :=
  cellsOfDigits (claimDigitsOf n commitment claim) ((11 + 3 * n) / 2 + 1)

/-- **The claim's cells hold the claim's bytes**, then zeros up to a whole cell. -/
theorem claimCells_holdsBytes {n : ℕ} (hn : n < 256) (commitment : Commitment)
    (claim : PcsClaim n) :
    HoldsBytes (claimCells n commitment claim) (claimBytes ⟨n, 1⟩ commitment claim) := by
  have hlen : (claimDigitsOf n commitment claim).length = 90 + 24 * n := by
    rw [claimDigitsOf, length_claimDigits, length_rootNats, length_claimElements]
    omega
  rw [HoldsBytes, claimBytes_eq_digitsOf, claimCells,
    cellsBytes_cellsOfDigits (D := claimDigitsOf n commitment claim) (claimDigits_lt hn _ _)
      (by omega), length_cellsOfDigits,
    List.length_map]

/-- **The record's cells from the hashes' words** are the record of the commitment and the claim,
where the words are the claim's hashes (`MeaningClaimHashes`). -/
theorem claimOutCells_eq {n : ℕ} (commitment : Commitment) (claim : PcsClaim n)
    {h01 h23 h45 s01 s23 s45 : E}
    (hm : MeaningClaimHashes (claimBytes ⟨n, 1⟩ commitment claim)
      [s01, s23, s45, h01, h23, h45]) :
    claimOutCells (rootNats commitment.root) commitment.oodValue claim.value h01 h23 h45 s01 s23
        s45 = (claimRecOf n commitment claim).cells := by
  obtain ⟨e1, e2, e3⟩ := hm
  simp only [digestEven, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at e1
  obtain ⟨rfl, rfl⟩ := e1
  have e2' : ofK (s45.limb 0) =
      E.ofLimbs (K.ofLane (shake256_320 (claimBytes ⟨n, 1⟩ commitment claim))[4]) 0 0 := by
    rw [e2, ofK_eq_ofLimbs]
  have e3' : (claimRecOf n commitment claim).hash =
      #v[(h01.limb 0).lane, (h01.limb 1).lane, (h23.limb 0).lane, (h23.limb 1).lane,
        (h45.limb 0).lane] := e3
  have hroot : (rootNats commitment.root).map (word · 0) = digestLanes commitment.root := by
    rw [rootNats, List.map_map, digestLanes]
    exact List.map_congr_left fun w _ ↦ word_toNat w
  rw [claimOutCells, hroot, e2', ClaimRec.cells, e3', List.append_assoc, List.append_assoc]
  rfl

/-- **The four words an out-of-domain coordinate's hash starts from hold its input**, then
zeros. -/
theorem oodCells_bytes {n : ℕ} (hn : n < 256) (root : Digest320) :
    cellsBytes [cellAt (oodDigits n (rootNats root)) 0, cellAt (oodDigits n (rootNats root)) 1,
        cellAt (oodDigits n (rootNats root)) 2, cellAt (oodDigits n (rootNats root)) 3] =
      oodInput n root ++ List.replicate 11 0 := by
  have h := cellsBytes_cellsOfDigits (oodDigits_lt hn (rootNats root)) (len := 4)
    (by rw [length_oodDigits, length_rootNats]; norm_num)
  rw [length_oodDigits, length_rootNats, rootNats, ← oodBytes_eq_digits] at h
  exact h

/-- **A root's out-of-domain point lies at a pointer** exactly when each coordinate is loaded
there. -/
theorem readsAt_oodPoint {rd : Reader} {oodp : E} {n : ℕ} (root : Digest320) :
    ReadsAt rd oodp (oodPointWith (M := Id) keccakF1600 ⟨n, 1⟩ root) ↔
      ∀ k < n, LoadHolds rd oodp k (oodCoordinate n root k) := by
  have e : oodPointWith (M := Id) keccakF1600 ⟨n, 1⟩ root =
      (List.range n).map (oodCoordinate n root) := oodPointWith_keccakF1600 ⟨n, 1⟩ root
  rw [e]
  constructor
  · intro h k hk
    have := h k (by rw [List.length_map, List.length_range]; exact hk)
    rw [List.getElem_map, List.getElem_range] at this
    exact this
  · intro h k hk
    rw [List.getElem_map, List.getElem_range]
    exact h k (by rw [List.length_map, List.length_range] at hk; exact hk)

/-- **A coordinate of the out-of-domain point, through `pcs_claim`'s four words**: the call
returns the coordinate, and only it. -/
theorem ood_call_iff {rd : Reader} (hr : GrindImage rd) {tabs : E} (ht : WinTabs rd tabs)
    {n k : ℕ} (hn : n ≤ 32) (hk : k < n) (root : Digest320) (w : E) :
    coreProgram.Rel rd fn_idx% «pcs_ood_coordinate»
        (tabs :: cellsOfDigits (oodDigits n (rootNats root)) 4 ++ [gen ^ k]) [w] ↔
      w = oodCoordinate n root k := by
  have htops := cellsOfDigits_limb2 (oodDigits n (rootNats root)) 4
  have hc4 : cellsOfDigits (oodDigits n (rootNats root)) 4 =
      [cellAt (oodDigits n (rootNats root)) 0, cellAt (oodDigits n (rootNats root)) 1,
        cellAt (oodDigits n (rootNats root)) 2, cellAt (oodDigits n (rootNats root)) 3] := rfl
  rw [hc4] at htops ⊢
  have h := pcs_ood_coordinate_iff hr ht (n := n) (i := k) (root := root) (by omega)
    (oodCells_bytes (by omega) root)
    ⟨htops _ (by simp), htops _ (by simp), htops _ (by simp), htops _ (by simp)⟩ [w]
  rw [List.cons.injEq, and_iff_left rfl] at h
  exact h

/-! ## From a walk to the claim's meaning -/

/-- The walk's commitment has the walk's root lanes. -/
theorem rootNats_walk {r0 r1 r2 r3 r4 : ℕ} (h0 : r0 < 2 ^ 64) (h1 : r1 < 2 ^ 64)
    (h2 : r2 < 2 ^ 64) (h3 : r3 < 2 ^ 64) (h4 : r4 < 2 ^ 64) (xs : List E) :
    rootNats (walkCommitment [r0, r1, r2, r3, r4] xs).root = [r0, r1, r2, r3, r4] :=
  rootOfNats_toNat h0 h1 h2 h3 h4

/-- **A walked claim is the claim's role**: the record of its commitment and claim at `out`, its
point at `point` and the commitment's out-of-domain point at `oodp`. -/
theorem claimOut_of_walk {rd : Reader} (hr : GrindImage rd) {tabs : E} (ht : WinTabs rd tabs)
    {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {point oodp out : E} {rs : List ℕ} {xs : List E}
    {msg h01 h23 h45 s01 s23 s45 : E}
    (hw : ClaimWalk rd n tabs point oodp out rs xs msg h01 h23 h45 s01 s23 s45) :
    ClaimOut rd n point oodp out (walkCommitment rs xs) (walkClaim n xs) := by
  obtain ⟨hrl, hrlt, hxs, hm0, hm1, hcells, -, hk, hs, -, hout, hpoint, hood⟩ := hw
  obtain ⟨r0, r1, r2, r3, r4, rfl⟩ : ∃ r0 r1 r2 r3 r4, rs = [r0, r1, r2, r3, r4] := by
    match rs, hrl with
    | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
  have hroot := rootNats_walk (hrlt r0 (by simp)) (hrlt r1 (by simp)) (hrlt r2 (by simp))
    (hrlt r3 (by simp)) (hrlt r4 (by simp)) xs
  have hel : claimElements (walkCommitment [r0, r1, r2, r3, r4] xs) (walkClaim n xs) = xs :=
    walk_elements _ hxs
  have hcb := claimCells_holdsBytes (by omega : n < 256) (walkCommitment [r0, r1, r2, r3, r4] xs)
    (walkClaim n xs)
  rw [claimCells, claimDigitsOf, hroot, hel] at hcb
  have hmean := claim_hashes_sound h16 h32 (claimBytes_length ⟨n, 1⟩ _ _)
    (length_cellsOfDigits _ _) (readsAt_claimTag.mpr ⟨hm0, hm1⟩) hcells hcb
    (kp := (claimShape n).getD 3 0) (ks := (claimShape n).getD 4 0)
    (sp := (claimShape n).getD 5 0) (ss := (claimShape n).getD 6 0)
    (pad0 := (claimShape n).getD 7 0) (pad1 := (claimShape n).getD 8 0)
    (spad := (claimShape n).getD 9 0) rfl hk hs
  have hrec := claimOutCells_eq _ _ hmean
  rw [hroot] at hrec
  refine ⟨?_, ?_, ?_⟩
  · rw [ClaimRecAt, ← hrec]
    exact hout
  · rw [walk_point hxs]
    exact hpoint
  · refine (readsAt_oodPoint _).mpr fun k hkn ↦ ?_
    obtain ⟨w, hw, hload⟩ := hood k hkn
    rw [← hroot, ood_call_iff hr ht h32 hkn] at hw
    rw [← hw]
    exact hload

/-- `pcs_claim`'s sizes: `PCS_MIN_VARIABLES` is `16` and `PCS_MAX_VARIABLES` is `32`. -/
theorem pcsVars_eq : pcsMinVars = 16 ∧ pcsMaxVars = 32 := ⟨rfl, rfl⟩

/-- **`pcs_claim` is sound** (`MeaningPcsClaim`, on a memory image): it returns nothing, and for
`nsel = g^i`, a size of leanPCS from `PCS_MIN_VARIABLES`, on the window table, there are a
commitment and a claim of that size whose record is at `out`, whose point is at `point` and whose
out-of-domain point is at `oodp`. -/
theorem pcs_claim_sound {rd : Reader} {nsel tabs point oodp out : E} {rets : List E}
    (h : coreProgram.Rel rd fn_idx% «pcs_claim» [nsel, tabs, point, oodp, out] rets) :
    rets = [] ∧ ∀ i, pcsMinVars + i ≤ pcsMaxVars → nsel = gen ^ i → GrindImage rd →
      WinTabs rd tabs → ∃ (commitment : Commitment) (claim : PcsClaim (pcsMinVars + i)),
        ClaimOut rd (pcsMinVars + i) point oodp out commitment claim := by
  have hraw := (pcs_claim_raw rd nsel tabs point oodp out rets).mp h
  refine ⟨claimRaw_rets hraw, fun i hi hn hr ht ↦ ?_⟩
  rw [pcsVars_eq.1, pcsVars_eq.2] at hi
  rw [pcsVars_eq.1]
  obtain ⟨-, j, hj, hnj, rs, xs, msg, h01, h23, h45, s01, s23, s45, hw⟩ :=
    (claimRaw_iff hr ht nsel point oodp out rets).mp hraw
  obtain rfl : j = i := gen_pow_inj (by omega) (by omega) (hnj.symm.trans hn)
  exact ⟨_, _, claimOut_of_walk hr ht (by omega) (by omega) hw⟩

/-! ## The call on the honest memory -/

/-- **The carries `pcs_claim` writes** for a claim: the two lanes each pair's first cell starts
from. -/
def claimCarries (n : ℕ) (commitment : Commitment) (claim : PcsClaim n) : List E :=
  carryCells (claimDigitsOf n commitment claim) (n / 2 + 1)

/-- **`pcs_claim` on the honest memory**: for a commitment and a claim of `2^n` words, on a memory
image and the window table, the call at `g^(n - 16)` holds where the claim's record lies at `out`,
its point at `point`, the out-of-domain point at `oodp`, and the function's own buffers hold their
honest content: the elements its pairs pop at `el` (all of them at an even size, all but the value
at an odd one), the tag's cells then the claim's at `msg`, the carries at `carry`, and the two
hashes' record chains. -/
theorem pcs_claim_complete {rd : Reader} (hr : GrindImage rd) {tabs : E} (ht : WinTabs rd tabs)
    {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (commitment : Commitment) (claim : PcsClaim n)
    {point oodp out msg el carry kchain schain : E}
    (hout : ClaimRecAt rd out (claimRecOf n commitment claim))
    (hpoint : ReadsAt rd point claim.point.toList)
    (hoodp : ReadsAt rd oodp (oodPointWith (M := Id) keccakF1600 ⟨n, 1⟩ commitment.root))
    (htag : ReadsAt rd msg claimTagCells)
    (hcells : ReadsAt rd (msg * gen ^ 2) (claimCells n commitment claim))
    (hel : ReadsAt rd el ((claimElements commitment claim).take (2 * (n / 2 + 1))))
    (hcar : ReadsAt rd carry (claimCarries n commitment claim))
    (hkc : HashChainAt rd (claimTagCells ++ claimCells n commitment claim) (claimWhole n / 2)
      (claimSel n) kchain)
    (hsc : HashChainAt rd (claimCells n commitment claim) (claimShakeWhole n / 2)
      (claimShakeSel n) schain) :
    coreProgram.Rel rd fn_idx% «pcs_claim» [gen ^ (n - 16), tabs, point, oodp, out] [] := by
  obtain ⟨i, rfl⟩ : ∃ i, n = 16 + i := ⟨n - 16, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have hmean := meaningClaimHashes_words (claimBytes ⟨16 + i, 1⟩ commitment claim)
  obtain ⟨hK, hS⟩ := claim_hashes_complete h16 h32 (claimBytes_length ⟨16 + i, 1⟩ _ _)
    (length_cellsOfDigits _ _) htag hcells (cellsOfDigits_limb2 _ _)
    (claimCells_holdsBytes (by omega) commitment claim) hkc hsc
    (kp := (claimShape (16 + i)).getD 3 0) (ks := (claimShape (16 + i)).getD 4 0)
    (sp := (claimShape (16 + i)).getD 5 0) (ss := (claimShape (16 + i)).getD 6 0)
    (pad0 := (claimShape (16 + i)).getD 7 0) (pad1 := (claimShape (16 + i)).getD 8 0)
    (spad := (claimShape (16 + i)).getD 9 0) rfl
  have htops : ∀ c ∈ claimHashWords (claimBytes ⟨16 + i, 1⟩ commitment claim), c.limb 2 = 0 := by
    intro c hc
    simp only [claimHashWords, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Digest.limb2_cellN _ _ _
  obtain ⟨s01, s23, s45, h01, h23, h45, hwords⟩ : ∃ s01 s23 s45 h01 h23 h45,
      claimHashWords (claimBytes ⟨16 + i, 1⟩ commitment claim) =
        [s01, s23, s45, h01, h23, h45] := ⟨_, _, _, _, _, _, rfl⟩
  rw [hwords] at hmean hK hS htops
  have hrec := claimOutCells_eq commitment claim hmean
  have hxs := length_claimElements commitment claim
  refine (pcs_claim_holds hr ht _ point oodp out []).mpr ⟨rfl, i, by omega, rfl,
    rootNats commitment.root, claimElements commitment claim, msg, h01, h23, h45, s01, s23, s45,
    length_rootNats _, rootNats_lt _, hxs, (readsAt_claimTag.mp htag).1,
    (readsAt_claimTag.mp htag).2, hcells, ⟨el, carry, hel, hcar⟩, hK, hS,
    ⟨htops _ (by simp), htops _ (by simp), htops _ (by simp), htops _ (by simp)⟩, ?_, ?_,
    fun b hb ↦ ?_⟩
  · have e0 : (claimElements commitment claim).getD 0 0 = commitment.oodValue := rfl
    have e1 : (claimElements commitment claim).getD (16 + i + 1) 0 = claim.value := by
      simp [claimElements]
    rw [e0, e1, hrec]
    exact hout
  · have e : ((claimElements commitment claim).drop 1).take (16 + i) = claim.point.toList := by
      show (claim.point.toList ++ [claim.value]).take (16 + i) = claim.point.toList
      exact List.take_left' (by simp)
    rw [e]
    exact hpoint
  · exact ⟨_, (ood_call_iff hr ht h32 hb commitment.root _).mpr rfl,
      (readsAt_oodPoint _).mp hoodp b hb⟩

end
end LeanVM.Guest.B1.Pcs
