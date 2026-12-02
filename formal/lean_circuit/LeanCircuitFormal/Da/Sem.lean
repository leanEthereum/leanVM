module

public import LeanCircuitFormal.Da.Links
public import LeanCircuitFormal.Da.PadRoot
public import LeanCircuitFormal.Spec.Theorems

/-!
# Semantics of `buildFixedDaCircuit`: from `DaLinks` to `FixedDaLeafSound`

Turns `DaLinks C pi` into:
1. `da_weights_sem`: row `i` of `da weights` outputs `LeanDa.dualCodewordAt (daZ C) ⟨i, hi⟩`.
2. `da_blobs_sem`: `da blobs` pins a unique active row count `1 ≤ r ≤ 32`, `C 4 0 16 = word r`,
   and padding blob roots `b ∈ [r, 32)` equal `padBlobRoot`.
3. `da_membership_sem`: telescoping `da cells` accumulator rows yields
   `LeanDa.membershipCheck (daZ C) (extractedCells C r) = true`.
4. `da_cell_digest_sem`: the 8-row two-block sponge in `da cells` hashes each cell's `cellBytes`.
5. `da_merkle_sem` + `da_statement_sem`: the 12-level Merkle tree + `da head` + `statement` bind
   `pi = daStatementDigest (LeanDa.commitCells keccakF1600 (extractedCells C r)) (daZ C)`.
-/

@[expose] public section

namespace LeanCircuitFormal.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common LeanCircuit.Circuits.FixedDa
open LeanCircuitFormal.Hash
open LeanCircuitFormal.Xmss (oneBlockLanes KCall unw word_unw unw_word)

/-! ## General helpers -/

private theorem kcall_keccak256 {ws : List UInt64} (hlen : ws.length ≤ 16) {O : Nat → K} {n : Nat}
    (hn : 4 ≤ n) (h : KCall (oneBlockLanes (ws.map word)) O n) :
    (#v[unw (O 0), unw (O 1), unw (O 2), unw (O 3)] : Digest256) = keccak256 (wordsBytes ws) := by
  obtain ⟨s, hI, hO⟩ := h
  have hdiv : ws.length / 17 = 0 := Nat.div_eq_of_lt (by omega)
  have hlane : ∀ i < 25, oneBlockLanes (ws.map word) i = word ((padWords ws).getD i 0) := by
    intro i hi
    simp only [oneBlockLanes, List.length_map, padWords, hdiv, Nat.zero_add, Nat.mul_one,
      List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases h1 : i < ws.length
    · simp [h1, show i < 17 by omega, show i ≠ ws.length by omega, show i ≠ 16 by omega]
    · have hn' : ws[i]? = none := List.getElem?_eq_none (by omega)
      simp only [h1, ↓reduceIte]
      congr 1
      by_cases h17 : i < 17
      · rw [List.getElem?_range h17]
        simp only [Option.map_some, Option.getD_some, hn', Option.getD_none, PAD_FIRST, PAD_LAST]
        split_ifs <;> first | omega | rfl
      · rw [List.getElem?_eq_none (by simp only [List.length_range]; omega)]
        simp only [Option.map_none, Option.getD_none]
        split_ifs <;> first | omega | rfl
  have hs : s = Vector.ofFn fun l : Fin 25 ↦ (padWords ws).getD l.val 0 := by
    ext i hi
    have h' := congrArg unw ((hI i hi).symm.trans (hlane i hi))
    simp only [unw_word, Keccak.lane] at h'
    simpa [hi] using h'
  rw [keccak256_wordsBytes, hdiv, Nat.zero_add, spongeState_one ws hlen, ← hs, digestOf]
  simp only [hO 0 (by omega), hO 1 (by omega), hO 2 (by omega), hO 3 (by omega), unw_word]

private theorem E_toBytes_ofLimbs (a0 a1 : K) :
    E.toBytes (E.ofLimbs a0 a1) = wordsBytes [unw a0, unw a1] := by
  unfold E.toBytes K.toBytes wordsBytes
  simp [limb_ofLimbs]
  rfl

private theorem countDigest_toList {r : ℕ} (hr : r ≤ 32) :
    (LeanDa.countDigest r).toList = [r.toUInt64, 0, 0, 0] := by
  apply List.ext_getElem (by simp)
  intro i h1' _
  simp only [Vector.length_toList] at h1'
  interval_cases i
  · simp [LeanDa.countDigest]
  · simp only [Vector.getElem_toList, LeanDa.countDigest, Vector.getElem_ofFn, List.getElem_cons_succ,
      List.getElem_cons_zero]
    rw [Nat.div_eq_of_lt (by omega : r < 2 ^ (64 * 1))]; rfl
  · simp only [Vector.getElem_toList, LeanDa.countDigest, Vector.getElem_ofFn, List.getElem_cons_succ,
      List.getElem_cons_zero]
    rw [Nat.div_eq_of_lt (by omega : r < 2 ^ (64 * 2))]; rfl
  · simp only [Vector.getElem_toList, LeanDa.countDigest, Vector.getElem_ofFn, List.getElem_cons_succ,
      List.getElem_cons_zero]
    rw [Nat.div_eq_of_lt (by omega : r < 2 ^ (64 * 3))]; rfl

private theorem sum_range_eq_fin_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  have h : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Finset.sum_range_succ, ih]
  rw [h, Fin.sum_univ_eq_sum_range]

private theorem vec4_toList (v : Digest256) : v.toList = [v[0], v[1], v[2], v[3]] := by
  apply List.ext_getElem (by simp)
  intro i h1 _
  simp only [Vector.length_toList] at h1
  interval_cases i <;> rfl

/-! ## Extracted objects from the witness -/

/-- The membership challenge `z ∈ E` carried by `da head`. -/
def daZ (C : Nat → Nat → Nat → K) : E := E.ofLimbs (C 4 0 33) (C 4 0 34)

/-- Cell `leaf` (`0 ≤ leaf < 4096`), read from rows `8 * leaf .. 8 * leaf + 7` of `da cells`. -/
def rawCell (C : Nat → Nat → Nat → K) (leaf : ℕ) : LeanDa.Cell :=
  fun s ↦ E.ofLimbs
    (C 0 (8 * leaf + s.val / 17) (2 * (s.val % 17)))
    (C 0 (8 * leaf + s.val / 17) (2 * (s.val % 17) + 1))

/-- The extracted `r`-row matrix of cells. -/
def extractedCells (C : Nat → Nat → Nat → K) (r : ℕ) : Fin (r * LeanDa.cellsPerRow) → LeanDa.Cell :=
  fun p ↦ rawCell C p.val

/-- Node `node` (`1 ≤ node < 8192`) of the 12-level Merkle tree in `da merkle` / `da head`. -/
def merkleNode (C : Nat → Nat → Nat → K) (node : ℕ) : Digest256 :=
  if node = 1 then
    #v[unw (C 4 0 0), unw (C 4 0 1), unw (C 4 0 2), unw (C 4 0 3)]
  else
    #v[unw (C 2 (node / 2 - 1) (16 * (node % 2) + 0)),
       unw (C 2 (node / 2 - 1) (16 * (node % 2) + 1)),
       unw (C 2 (node / 2 - 1) (16 * (node % 2) + 2)),
       unw (C 2 (node / 2 - 1) (16 * (node % 2) + 3))]

/-! ## 1. `da weights` computes `LeanDa.dualCodewordAt (daZ C)` -/

section Semantics

variable {C : Nat → Nat → Nat → K} {pi : Digest256}

private theorem weights_z_const (h : DaLinks C pi) :
    ∀ i < 16384, C 1 i 2 = C 4 0 33 ∧ C 1 i 3 = C 4 0 34 := by
  intro i
  induction i with
  | zero => intro _; exact h.zStart
  | succ i ih =>
    intro hi
    obtain ⟨h0, h1⟩ := ih (by omega)
    obtain ⟨hn0, hn1⟩ := h.zNext i (by omega)
    exact ⟨hn0.trans h0, hn1.trans h1⟩

private theorem weights_dual (h : DaLinks C pi) {i : ℕ} (hi : i < 16384) :
    E.ofLimbs (C 1 i 89) (C 1 i 90) = LeanDa.dualCodewordAt (daZ C) ⟨i, hi⟩ := by
  obtain ⟨hsq, hfac, hprod0, hprod⟩ := h.weightsRow i hi
  have hzpow : ∀ j < 13, E.ofLimbs (C 1 i (2 + 2 * j)) (C 1 i (3 + 2 * j)) = (daZ C) ^ (2 ^ j) := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨h0, h1⟩ := weights_z_const h i hi
      simp [daZ, h0, h1]
    | succ j ih =>
      intro hj
      obtain ⟨hs0, hs1⟩ := hsq (j + 1) (by omega) hj
      rw [hs0, hs1, ← ofLimbs_sq,
        show 2 * (j + 1) = 2 + 2 * j by omega,
        show 2 + 2 * j + 1 = 3 + 2 * j by omega,
        ih (by omega), ← pow_mul, ← pow_succ]
  have hfactor : ∀ j (hj : j < 13),
      E.ofLimbs (C 1 i (29 + 3 * j)) (C 1 i (30 + 3 * j)) =
        1 + (daZ C) ^ (2 ^ j) * LeanDa.ι ((LeanDa.normalizedSubspacePolynomial ⟨j, hj⟩).eval (LeanDa.point i)) := by
    intro j hj
    obtain ⟨hf0, hf1⟩ := hfac j hj
    rw [hf0, hf1, ← ofLimbs_factor, hzpow j hj, structureEval_vhatStructure hj hi]
  let factorAt (j : ℕ) : E :=
    if hj : j < 13 then
      1 + (daZ C) ^ (2 ^ j) * LeanDa.ι ((LeanDa.normalizedSubspacePolynomial ⟨j, hj⟩).eval (LeanDa.point i))
    else 1
  have hprod_ind : ∀ k < 12,
      E.ofLimbs (C 1 i (67 + 2 * k)) (C 1 i (68 + 2 * k)) =
        ((List.range (k + 2)).map factorAt).prod := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero, hprod0.1, hprod0.2,
        mulPair0, mulPair1, ← ofLimbs_mul,
        show (29 : ℕ) = 29 + 3 * 0 from rfl, show (30 : ℕ) = 30 + 3 * 0 from rfl,
        show (32 : ℕ) = 29 + 3 * 1 from rfl, show (33 : ℕ) = 30 + 3 * 1 from rfl,
        hfactor 0 (by decide), hfactor 1 (by decide)]
      simp [List.range_succ, factorAt]
    | succ k ih =>
      intro hk
      obtain ⟨hp0, hp1⟩ := hprod (k + 1) (by omega) hk
      rw [hp0, hp1, mulPair0, mulPair1, ← ofLimbs_mul,
        show 65 + 2 * (k + 1) = 67 + 2 * k by omega,
        show 66 + 2 * (k + 1) = 68 + 2 * k by omega,
        ih (by omega), hfactor (k + 2) (by omega),
        show k + 1 + 2 = (k + 2) + 1 by omega,
        List.range_succ (n := k + 2), List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
      simp [factorAt, show k + 2 < 13 by omega]
  have h11 := hprod_ind 11 (by decide)
  rw [show 67 + 2 * 11 = 89 by decide, show 68 + 2 * 11 = 90 by decide,
    show 11 + 2 = 13 by decide, prod_range_eq_fin_prod] at h11
  rw [h11, LeanDa.dualCodewordAt]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp [factorAt, j.isLt]

/-! ## 2. `da blobs` pins the active count `1 ≤ r ≤ 32` and padding blob roots -/

private theorem blobs_sem (h : DaLinks C pi) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ 32 ∧ C 4 0 16 = word r.toUInt64 ∧
      ∀ b, r ≤ b → b < 32 → merkleNode C (32 + b) =
        #v[padBlobRoot[0]!, padBlobRoot[1]!, padBlobRoot[2]!, padBlobRoot[3]!] := by
  obtain ⟨b₀, hb₀, h6, hcount⟩ := h.countLink
  refine ⟨b₀ + 1, by omega, by omega, hcount, fun b hge hb32 ↦ ?_⟩
  have h5_b0 : C 3 b₀ 5 = 0 := ((h.blobsRow b₀ hb₀).2.2.2.2.1.1 h6).2
  have hzero_above : ∀ k, b₀ + 1 + k < 32 → C 3 (b₀ + 1 + k) 4 = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [Nat.add_zero, h.activeNext b₀ (by omega), h5_b0]
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have h5 := (h.blobsRow (b₀ + 1 + k) (by omega)).2.2.2.1 hprev
      rw [show b₀ + 1 + (k + 1) = (b₀ + 1 + k) + 1 by omega, h.activeNext _ (by omega), h5]
  have hb4 : C 3 b 4 = 0 := by
    have := hzero_above (b - (b₀ + 1)) (by omega)
    rwa [show b₀ + 1 + (b - (b₀ + 1)) = b by omega] at this
  have hpad := (h.blobsRow b hb32).2.2.2.2.2 hb4
  have hroot : ∀ l < 4, unw (C 2 (15 + b / 2) (16 * (b % 2) + l)) = padBlobRoot[l]! := by
    intro l hl
    rw [← h.blobRoot b hb32 l hl, hpad l hl, unw_word]
  unfold merkleNode
  have hne1 : 32 + b ≠ 1 := by omega
  simp only [hne1, ↓reduceIte, show (32 + b) / 2 - 1 = 15 + b / 2 by omega,
    show (32 + b) % 2 = b % 2 by omega]
  simp only [hroot 0 (by decide), hroot 1 (by decide), hroot 2 (by decide), hroot 3 (by decide)]

/-! ## 3. `da cells` accumulator proves `LeanDa.membershipCheck (daZ C) (extractedCells C r) = true` -/

private theorem ofLimbs_cellsSum (r : Row) :
    E.ofLimbs (cellsSum0 r) (cellsSum1 r) =
      E.ofLimbs (r 125) (r 126) +
        ((List.range 17).map fun s ↦
          E.ofLimbs (r (91 + 2 * s)) (r (92 + 2 * s)) * E.ofLimbs (r (2 * s)) (r (2 * s + 1))).sum := by
  have hlist : ∀ (l : List ℕ),
      E.ofLimbs
        ((l.map fun s ↦ mulPair0 (r (91 + 2 * s)) (r (92 + 2 * s)) (r (2 * s)) (r (2 * s + 1))).sum)
        ((l.map fun s ↦ mulPair1 (r (91 + 2 * s)) (r (92 + 2 * s)) (r (2 * s)) (r (2 * s + 1))).sum) =
      (l.map fun s ↦ E.ofLimbs (r (91 + 2 * s)) (r (92 + 2 * s)) * E.ofLimbs (r (2 * s)) (r (2 * s + 1))).sum := by
    intro l
    induction l with
    | nil => exact ofLimbs_zero
    | cons s rest ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        ← ofLimbs_add, ih, ofLimbs_mul, mulPair0, mulPair1]
  rw [cellsSum0, cellsSum1, ← ofLimbs_add, hlist]

private theorem membership_sem (h : DaLinks C pi) {r : ℕ} (hr : r ≤ 32) :
    LeanDa.membershipCheck (daZ C) (extractedCells C r) = true := by
  rw [LeanDa.membershipCheck, decide_eq_true_eq]
  intro i
  have hb : i.val < 32 := by omega
  let rowContrib (k : ℕ) : E :=
    ((List.range 17).map fun s ↦
      E.ofLimbs (C 0 (1024 * i.val + k) (91 + 2 * s)) (C 0 (1024 * i.val + k) (92 + 2 * s)) *
      E.ofLimbs (C 0 (1024 * i.val + k) (2 * s)) (C 0 (1024 * i.val + k) (2 * s + 1))).sum
  have htel : ∀ k ≤ 1023,
      E.ofLimbs (C 0 (1024 * i.val + k) 125) (C 0 (1024 * i.val + k) 126) =
        ((List.range k).map rowContrib).sum := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨h0, h1⟩ := h.accStart i.val hb
      simp [h0, h1, ofLimbs_zero]
    | succ k ih =>
      intro hk
      have hne : (1024 * i.val + k) % 1024 ≠ 1023 := by omega
      obtain ⟨hn0, hn1⟩ := h.accNext (1024 * i.val + k) (by omega) hne
      rw [show 1024 * i.val + (k + 1) = (1024 * i.val + k) + 1 by omega, hn0, hn1,
        ofLimbs_cellsSum, ih (by omega), List.range_succ (n := k), List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
  have hsum_zero : ((List.range 1024).map rowContrib).sum = 0 := by
    obtain ⟨he0, he1⟩ := h.accEnd i.val hb
    have h1023 := htel 1023 (by decide)
    have hlast := ofLimbs_cellsSum (C 0 (1024 * i.val + 1023))
    rw [he0, he1, ofLimbs_zero, h1023] at hlast
    rw [show (1024 : ℕ) = 1023 + 1 by decide, List.range_succ (n := 1023), List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
    exact hlast.symm
  -- Rewrite `rowContrib (8 * c + rRow)` for each cell `c < 128` and row `rRow < 8`.
  have hcell_sum : ∀ c (hc : c < 128),
      ((List.range 8).map fun rRow ↦ rowContrib (8 * c + rRow)).sum =
        ∑ s : Fin 128,
          LeanDa.dualCodewordAt (daZ C) ⟨128 * c + s.val, by dsimp [LeanDa.logM]; omega⟩ *
            rawCell C (128 * i.val + c) s := by
    intro c hc
    have hrow : ∀ rRow < 8, rowContrib (8 * c + rRow) =
        ((List.range 17).map fun s ↦
          if hs : 17 * rRow + s < 128 then
            LeanDa.dualCodewordAt (daZ C) ⟨128 * c + (17 * rRow + s), by dsimp [LeanDa.logM]; omega⟩ *
              rawCell C (128 * i.val + c) ⟨17 * rRow + s, hs⟩
          else 0).sum := by
      intro rRow hrRow
      refine congrArg List.sum (List.map_congr_left fun s hs ↦ ?_)
      have hs17 := List.mem_range.mp hs
      set z := 1024 * i.val + (8 * c + rRow)
      have hz : z < 32768 := by omega
      have hmod8 : z % 8 = rRow := by omega
      have hdiv8 : (z % 1024) / 8 = c := by omega
      by_cases hlt : 17 * rRow + s < 128
      · have hvalid : s < 9 ∨ z % 8 ≠ 7 := by omega
        obtain ⟨hw0, hw1⟩ := h.cellsWeight z hz s hs17 hvalid
        rw [hdiv8, hmod8, show 128 * c + 17 * rRow + s = 128 * c + (17 * rRow + s) by omega] at hw0 hw1
        simp only [hlt, ↓reduceDIte]
        have hpos : 128 * c + (17 * rRow + s) < 16384 := by omega
        have hwd := weights_dual h hpos
        rw [hw0, hw1, hwd]
        refine congrArg (LeanDa.dualCodewordAt (daZ C) ⟨128 * c + (17 * rRow + s), hpos⟩ * ·) ?_
        unfold rawCell
        have h1 : (17 * rRow + s) / 17 = rRow := by omega
        have h2 : (17 * rRow + s) % 17 = s := by omega
        simp only [h1, h2, show 8 * (128 * i.val + c) + rRow = z by omega]
      · have hr7 : z % 8 = 7 := by omega
        have hs9 : 9 ≤ s := by omega
        obtain ⟨hw0, hw1⟩ := ((h.cellsRow z hz).2 hr7).2.2.2 s hs9 hs17
        simp only [hlt, ↓reduceDIte, hw0, hw1, ofLimbs_zero, zero_mul]
    rw [List.map_congr_left fun rRow hr ↦ hrow rRow (List.mem_range.mp hr)]
    let term (idx : ℕ) : E :=
      if hidx : idx < 128 then
        LeanDa.dualCodewordAt (daZ C) ⟨128 * c + idx, by dsimp [LeanDa.logM]; omega⟩ *
          rawCell C (128 * i.val + c) ⟨idx, hidx⟩
      else 0
    have hsplit : ∀ k ≤ 8,
        ((List.range k).map fun rRow ↦ ((List.range 17).map fun s ↦ term (17 * rRow + s)).sum).sum =
          ((List.range (17 * k)).map term).sum := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ (n := k), List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          ih (by omega), show 17 * (k + 1) = 17 * k + 17 by omega, List.range_add, List.map_append,
          List.sum_append, List.map_map]
        rfl
    have h8 := hsplit 8 le_rfl
    have htail : ((List.range 136).map term).sum = ((List.range 128).map term).sum := by
      rw [show (136 : ℕ) = 128 + 8 by decide, List.range_add, List.map_append, List.sum_append]
      have hz0 : ((List.range 8).map fun k ↦ term (128 + k)).sum = 0 := by
        refine List.sum_eq_zero fun x hx ↦ ?_
        obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
        simp [term]
      rw [List.map_map]
      change ((List.range 128).map term).sum + ((List.range 8).map fun k ↦ term (128 + k)).sum = _
      rw [hz0, add_zero]
    have hLHS : ((List.range 8).map fun rRow ↦
        ((List.range 17).map fun s ↦
          if hs : 17 * rRow + s < 128 then
            LeanDa.dualCodewordAt (daZ C) ⟨128 * c + (17 * rRow + s), by dsimp [LeanDa.logM]; omega⟩ *
              rawCell C (128 * i.val + c) ⟨17 * rRow + s, hs⟩
          else 0).sum).sum =
        ((List.range 128).map term).sum := by
      simpa only [term] using h8.trans htail
    rw [hLHS, sum_range_eq_fin_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [term, s.isLt]
  -- Group `List.range 1024` as 128 blocks of 8 rows.
  have hgroup : ∀ m ≤ 128,
      ((List.range m).map fun c ↦ ((List.range 8).map fun rRow ↦ rowContrib (8 * c + rRow)).sum).sum =
        ((List.range (8 * m)).map rowContrib).sum := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [List.range_succ (n := m), List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        ih (by omega), show 8 * (m + 1) = 8 * m + 8 by omega, List.range_add, List.map_append,
        List.sum_append, List.map_map]
      rfl
  have hinner : LeanDa.innerProduct (LeanDa.dualCodewordAt (daZ C))
      (LeanDa.matrixRow (extractedCells C r) i) = ((List.range 1024).map rowContrib).sum := by
    rw [show (1024 : ℕ) = 8 * 128 by decide, ← hgroup 128 le_rfl, sum_range_eq_fin_sum, LeanDa.innerProduct]
    -- Reindex `∑ pos : Fin 16384` as `∑ c : Fin 128, ∑ s : Fin 128`.
    let e : Fin 128 × Fin 128 ≃ Fin (2 ^ LeanDa.logM) :=
      { toFun := fun p ↦ ⟨128 * p.1.val + p.2.val, by dsimp [LeanDa.logM]; omega⟩
        invFun := fun pos ↦ (⟨pos.val / 128, by have hpos := pos.isLt; dsimp [LeanDa.logM] at hpos; omega⟩,
          ⟨pos.val % 128, by omega⟩)
        left_inv := fun ⟨⟨c, hc⟩, ⟨s, hs⟩⟩ ↦ by ext <;> simp <;> omega
        right_inv := fun ⟨pos, hpos⟩ ↦ by ext; dsimp; omega }
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hcell_sum c.val c.isLt]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h1 : (128 * c.val + s.val) / 128 = c.val := by omega
    have h2 : (⟨(128 * c.val + s.val) % 128, by omega⟩ : Fin 128) = s := by ext; dsimp; omega
    exact congrArg (LeanDa.dualCodewordAt (daZ C) ⟨128 * c.val + s.val, _⟩ * ·)
      (by dsimp only [LeanDa.matrixRow, extractedCells, LeanDa.cellPosition, LeanDa.cellSymbols,
        LeanDa.cellsPerRow, e, Equiv.coe_fn_mk]; rw [h1, h2])
  rw [hinner, hsum_zero]

/-! ## 4. `da cells` sponge proves every cell leaf digest -/

private theorem cell_words_bytes (leaf : ℕ) :
    wordsBytes ((List.range 256).map fun idx ↦ unw (C 0 (8 * leaf + idx / 34) (idx % 34))) =
      LeanDa.cellBytes (rawCell C leaf) := by
  unfold LeanDa.cellBytes LeanDa.cellSymbols
  have h128 : ∀ n ≤ 128,
      wordsBytes ((List.range (2 * n)).map fun idx ↦ unw (C 0 (8 * leaf + idx / 34) (idx % 34))) =
        ((List.range n).map fun s ↦ E.toBytes (E.ofLimbs
          (C 0 (8 * leaf + s / 17) (2 * (s % 17)))
          (C 0 (8 * leaf + s / 17) (2 * (s % 17) + 1)))).flatten := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range_succ (n := 2 * n + 1),
        List.range_succ (n := 2 * n), List.map_append, List.map_append, wordsBytes_append,
        wordsBytes_append, ih (by omega), List.range_succ (n := n), List.map_append,
        List.flatten_append, List.append_assoc]
      congr 1
      simp only [List.map_singleton, List.flatten_singleton, ← wordsBytes_append, List.singleton_append,
        E_toBytes_ofLimbs]
      have hq0 : 2 * n / 34 = n / 17 := by omega
      have hq1 : (2 * n + 1) / 34 = n / 17 := by omega
      have hr0 : 2 * n % 34 = 2 * (n % 17) := by omega
      have hr1 : (2 * n + 1) % 34 = 2 * (n % 17) + 1 := by omega
      rw [hq0, hq1, hr0, hr1]
  have hmain := h128 128 le_rfl
  rw [hmain]
  change _ = ((List.ofFn (rawCell C leaf)).map E.toBytes).flatten
  refine congrArg List.flatten ?_
  apply List.ext_getElem (by rw [List.length_map, List.length_range, List.length_map, List.length_ofFn])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, rawCell]

private theorem cell_digest_sem (h : DaLinks C pi) {leaf : ℕ} (hleaf : leaf < 4096) :
    merkleNode C (4096 + leaf) = keccak256 (LeanDa.cellBytes (rawCell C leaf)) := by
  have hlane : ∀ (s : KeccakState) (i : ℕ) (hi : i < 25), Keccak.lane s i = s[i] := fun s i hi ↦ by
    simp [Keccak.lane, Array.getD_eq_getD_getElem?, hi]
  have hxw : ∀ (a : UInt64) (b : K), unw (word a + b) = a ^^^ unw b := fun a b ↦ by
    rw [← word_unw b, ← word_xor, unw_word, unw_word]
  let ws : List UInt64 := (List.range 256).map fun idx ↦ unw (C 0 (8 * leaf + idx / 34) (idx % 34))
  have hwslen : ws.length = 256 := by simp [ws]
  have hpad : ∀ k < 272, (padWords ws).getD k 0 = unw (C 0 (8 * leaf + k / 34) (k % 34)) := by
    intro k hk
    rw [getD_padWords, hwslen]
    have h17 : 17 * (256 / 17 + 1) = 272 := by decide
    rw [h17]
    simp only [hk, ↓reduceIte]
    by_cases hk256 : k < 256
    · have hget : ws.getD k 0 = unw (C 0 (8 * leaf + k / 34) (k % 34)) := by
        simp [ws, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk256]
      have hne1 : k ≠ 256 := by omega
      have hne2 : k ≠ 271 := by omega
      rw [hget]
      simp [hne1, hne2]
    · have hget0 : ws.getD k 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      have hdiv : k / 34 = 7 := by omega
      have hrow7 := (h.cellsRow (8 * leaf + 7) (by omega)).2 (by omega)
      rw [hget0, UInt64.zero_xor, hdiv]
      by_cases hk1 : k = 256
      · subst hk1
        rw [show (256 : ℕ) % 34 = 18 by decide, hrow7.1, unw_word]
        decide
      · by_cases hk2 : k = 271
        · subst hk2
          rw [show (271 : ℕ) % 34 = 33 by decide, hrow7.2.2.1, unw_word]
          decide
        · have hmod : 19 ≤ k % 34 ∧ k % 34 < 33 := by omega
          rw [hrow7.2.1 (k % 34) hmod.1 hmod.2]
          simp [hk1, hk2]; rfl
  have hstate : ∀ t < 8,
      (∀ l < 25, C 0 (8 * leaf + t) (34 + l) = word (Keccak.lane (spongeState ws (2 * t)) l)) ∧
      (∀ l < 25, C 0 (8 * leaf + t) (59 + l) = word (Keccak.lane (spongeState ws (2 * t + 1)) l)) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hst0 : ∀ l < 25, C 0 (8 * leaf + 0) (34 + l) = word (Keccak.lane (spongeState ws 0) l) := by
        intro l hl
        rw [(h.cellsRow (8 * leaf + 0) (by omega)).1 (by omega) l hl]
        simp [spongeState, Keccak.lane, hl, word_zero]
      refine ⟨hst0, ?_⟩
      obtain ⟨s, hI, hO⟩ := h.cellsA (8 * leaf + 0) (by omega)
      have hs : s = Vector.ofFn fun i : Fin 25 ↦
          if i.val < 17 then Keccak.lane (spongeState ws 0) i ^^^ (padWords ws).getD (17 * 0 + i.val) 0
          else Keccak.lane (spongeState ws 0) i := by
        ext i hi
        have he := congrArg unw (hI i hi)
        rw [unw_word] at he
        simp only [Vector.getElem_ofFn, absorbAt, Nat.zero_add, Nat.mul_zero] at he ⊢
        rw [← hlane s i hi, ← he]
        by_cases h17 : i < 17
        · simp only [h17, ↓reduceIte, hst0 i hi, hpad i (by omega),
            show i / 34 = 0 by omega, show i % 34 = i by omega]
          exact hxw _ _
        · simp only [h17, ↓reduceIte, hst0 i hi, unw_word]
      intro l hl
      dsimp only at hO
      rw [hO l hl, hs]
      rfl
    | succ t ih =>
      intro ht
      obtain ⟨_, hmid⟩ := ih (by omega)
      have hst : ∀ l < 25, C 0 (8 * leaf + (t + 1)) (34 + l) =
          word (Keccak.lane (spongeState ws (2 * (t + 1))) l) := by
        obtain ⟨s, hI, hO⟩ := h.cellsB (8 * leaf + (t + 1)) (by omega) (by omega)
        have hprev : 8 * leaf + (t + 1) - 1 = 8 * leaf + t := by omega
        rw [hprev] at hI
        have hs : s = Vector.ofFn fun i : Fin 25 ↦
            if i.val < 17 then
              Keccak.lane (spongeState ws (2 * t + 1)) i ^^^ (padWords ws).getD (17 * (2 * t + 1) + i.val) 0
            else Keccak.lane (spongeState ws (2 * t + 1)) i := by
          ext i hi
          have he := congrArg unw (hI i hi)
          rw [unw_word] at he
          simp only [Vector.getElem_ofFn, absorbAt] at he ⊢
          rw [← hlane s i hi, ← he]
          by_cases h17 : i < 17
          · have hk := hpad (17 * (2 * t + 1) + i) (by omega)
            rw [show (17 * (2 * t + 1) + i) / 34 = t by omega,
              show (17 * (2 * t + 1) + i) % 34 = 17 + i by omega] at hk
            simp only [h17, ↓reduceIte, hmid i hi, hk]
            exact hxw _ _
          · simp only [h17, ↓reduceIte, hmid i hi, unw_word]
        intro l hl
        dsimp only at hO
        rw [hO l hl, hs, show 2 * (t + 1) = (2 * t + 1) + 1 by omega]
        rfl
      refine ⟨hst, ?_⟩
      obtain ⟨s, hI, hO⟩ := h.cellsA (8 * leaf + (t + 1)) (by omega)
      have hs : s = Vector.ofFn fun i : Fin 25 ↦
          if i.val < 17 then
            Keccak.lane (spongeState ws (2 * (t + 1))) i ^^^ (padWords ws).getD (17 * (2 * (t + 1)) + i.val) 0
          else Keccak.lane (spongeState ws (2 * (t + 1))) i := by
        ext i hi
        have he := congrArg unw (hI i hi)
        rw [unw_word] at he
        simp only [Vector.getElem_ofFn, absorbAt, Nat.zero_add] at he ⊢
        rw [← hlane s i hi, ← he]
        by_cases h17 : i < 17
        · have hk := hpad (17 * (2 * (t + 1)) + i) (by omega)
          rw [show (17 * (2 * (t + 1)) + i) / 34 = t + 1 by omega,
            show (17 * (2 * (t + 1)) + i) % 34 = i by omega] at hk
          simp only [h17, ↓reduceIte, hst i hi, hk]
          exact hxw _ _
        · simp only [h17, ↓reduceIte, hst i hi, unw_word]
      intro l hl
      dsimp only at hO
      rw [hO l hl, hs]
      rfl
  obtain ⟨_, hmid7⟩ := hstate 7 (by decide)
  obtain ⟨s, hI, hO⟩ := h.merkleLeaf leaf hleaf
  have hs : s = Vector.ofFn fun i : Fin 25 ↦
      if i.val < 17 then
        Keccak.lane (spongeState ws 15) i ^^^ (padWords ws).getD (17 * 15 + i.val) 0
      else Keccak.lane (spongeState ws 15) i := by
    ext i hi
    have he := congrArg unw (hI i hi)
    rw [unw_word] at he
    simp only [Vector.getElem_ofFn, absorbAt] at he ⊢
    rw [← hlane s i hi, ← he]
    by_cases h17 : i < 17
    · have hk := hpad (17 * 15 + i) (by omega)
      rw [show (17 * 15 + i) / 34 = 7 by omega,
        show (17 * 15 + i) % 34 = 17 + i by omega] at hk
      simp only [h17, ↓reduceIte, hmid7 i hi, hk]
      exact hxw _ _
    · simp only [h17, ↓reduceIte, hmid7 i hi, unw_word]
  have hdig : keccak256 (LeanDa.cellBytes (rawCell C leaf)) = digestOf (keccakF1600 s) := by
    rw [← cell_words_bytes leaf, keccak256_wordsBytes, hwslen, show 256 / 17 + 1 = 16 by decide, hs]
    rfl
  rw [hdig, digestOf, merkleNode]
  have hne1 : 4096 + leaf ≠ 1 := by omega
  dsimp only at hO
  simp only [hne1, ↓reduceIte, show (4096 + leaf) / 2 - 1 = 2047 + leaf / 2 by omega,
    show (4096 + leaf) % 2 = leaf % 2 by omega,
    hO 0 (by decide), hO 1 (by decide), hO 2 (by decide), hO 3 (by decide), unw_word]

/-! ## 5. Merkle tree, commitment, DA claim digest, and statement digest -/

private theorem merkleNode_step (h : DaLinks C pi) {node : ℕ} (h1 : 1 ≤ node) (hhi : node < 4096) :
    merkleNode C node =
      keccak256 (digestBytes (merkleNode C (2 * node)) ++ digestBytes (merkleNode C (2 * node + 1))) := by
  have hpair_bytes : ∀ a b : Digest256,
      digestBytes a ++ digestBytes b = wordsBytes [a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]] := by
    intro a b
    rw [digestBytes_eq, digestBytes_eq, ← wordsBytes_append, vec4_toList a, vec4_toList b]
    rfl
  rw [hpair_bytes]
  by_cases hn1 : node = 1
  · subst hn1
    have hcall : KCall (oneBlockLanes
        ([unw (C 2 0 0), unw (C 2 0 1), unw (C 2 0 2), unw (C 2 0 3),
          unw (C 2 0 16), unw (C 2 0 17), unw (C 2 0 18), unw (C 2 0 19)].map word))
        (fun l ↦ C 4 0 l) 16 := by
      simpa only [List.map_cons, List.map_nil, word_unw] using h.headRoot
    have hk := kcall_keccak256 (by simp) (by decide) hcall
    unfold merkleNode
    simp only [↓reduceIte, show ¬ (2 * 1 = 1) by decide, show ¬ (2 * 1 + 1 = 1) by decide,
      show 2 * 1 / 2 - 1 = 0 by decide,
      show 2 * 1 % 2 = 0 by decide, show (2 * 1 + 1) % 2 = 1 by decide,
      Nat.mul_zero, Nat.zero_add, Nat.mul_one]
    exact hk
  · set z := node / 2 - 1
    set side := node % 2
    have hz : z < 2047 := by omega
    have hside : side < 2 := by omega
    have h2z : 2 * z + 1 + side = node - 1 := by omega
    have hcall : KCall (oneBlockLanes
        ([unw (C 2 (node - 1) 0), unw (C 2 (node - 1) 1), unw (C 2 (node - 1) 2), unw (C 2 (node - 1) 3),
          unw (C 2 (node - 1) 16), unw (C 2 (node - 1) 17), unw (C 2 (node - 1) 18), unw (C 2 (node - 1) 19)].map word))
        (fun l ↦ C 2 z (16 * side + l)) 16 := by
      have hc := h.merkleInner z hz side hside
      rw [h2z] at hc
      simpa only [List.map_cons, List.map_nil, word_unw] using hc
    have hk := kcall_keccak256 (by simp) (by decide) hcall
    unfold merkleNode
    simp only [hn1, show ¬ (2 * node = 1) by omega, show ¬ (2 * node + 1 = 1) by omega, ↓reduceIte,
      show 2 * node / 2 - 1 = node - 1 by omega, show (2 * node + 1) / 2 - 1 = node - 1 by omega,
      show 2 * node % 2 = 0 by omega, show (2 * node + 1) % 2 = 1 by omega,
      Nat.mul_zero, Nat.zero_add, Nat.mul_one]
    exact hk

private theorem merkleRootWith_subtree (nodeVal : ℕ → Digest256) :
    ∀ (d root : ℕ) (leafFn : ℕ → Digest256),
      (∀ lvl < d, ∀ idx < 2 ^ lvl,
        nodeVal (root * 2 ^ lvl + idx) =
          keccak256 (digestBytes (nodeVal (2 * (root * 2 ^ lvl + idx))) ++
                     digestBytes (nodeVal (2 * (root * 2 ^ lvl + idx) + 1)))) →
      (∀ idx < 2 ^ d, nodeVal (root * 2 ^ d + idx) = leafFn idx) →
      nodeVal root = Id.run (LeanDa.merkleRootWith permId d fun i ↦ pure (leafFn i))
  | 0, root, leafFn, _, hbot => by
    change nodeVal root = leafFn 0
    simpa using hbot 0 (by decide)
  | d + 1, root, leafFn, hstep, hbot => by
    have hup : LeanDa.merkleLevelUpWith permId (fun i ↦ pure (leafFn i)) =
        fun i ↦ pure (keccak256 (digestBytes (leafFn (2 * i)) ++ digestBytes (leafFn (2 * i + 1)))) := rfl
    change nodeVal root = Id.run (LeanDa.merkleRootWith permId d (LeanDa.merkleLevelUpWith permId fun i ↦ pure (leafFn i)))
    rw [hup]
    refine merkleRootWith_subtree nodeVal d root
      (fun i ↦ keccak256 (digestBytes (leafFn (2 * i)) ++ digestBytes (leafFn (2 * i + 1))))
      (fun lvl hlvl idx hidx ↦ hstep lvl (by omega) idx hidx)
      (fun idx hidx ↦ ?_)
    have hs := hstep d (by omega) idx hidx
    rw [hs,
      show 2 * (root * 2 ^ d + idx) = root * 2 ^ (d + 1) + 2 * idx by ring,
      show root * 2 ^ (d + 1) + 2 * idx + 1 = root * 2 ^ (d + 1) + (2 * idx + 1) by omega,
      hbot (2 * idx) (by rw [pow_succ]; omega),
      hbot (2 * idx + 1) (by rw [pow_succ]; omega)]

private theorem da_links_sound (h : DaLinks C pi) :
    ∃ (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ LeanDa.maxRows)
      (cells : Fin (r * LeanDa.cellsPerRow) → LeanDa.Cell) (z : E),
      LeanDa.membershipCheck z cells = true ∧
      pi = daStatementDigest (LeanDa.commitCells keccakF1600 cells) z := by
  obtain ⟨r, hr1, hr32, hcount, hpadRoot⟩ := blobs_sem h
  let cells := extractedCells C r
  let z := daZ C
  refine ⟨r, hr1, hr32, cells, z, membership_sem h hr32, ?_⟩
  -- 1. Every blob root `b < 32` matches `LeanDa.blobRootWith permId cells b`.
  have hblob : ∀ b < 32, merkleNode C (32 + b) = Id.run (LeanDa.blobRootWith permId cells b) := by
    intro b hb
    by_cases hbr : b < r
    · unfold LeanDa.blobRootWith
      have hleaves : LeanDa.cellLeavesWith permId cells b =
          fun j ↦ pure (keccak256 (LeanDa.cellBytes (LeanDa.paddedCell cells b j))) := rfl
      rw [hleaves]
      refine merkleRootWith_subtree (merkleNode C) 7 (32 + b)
        (fun j ↦ keccak256 (LeanDa.cellBytes (LeanDa.paddedCell cells b j)))
        (fun lvl hlvl idx hidx ↦ by
          have hp2 : 2 ^ lvl ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
          have hmul : (32 + b) * 2 ^ lvl ≤ 63 * 64 := Nat.mul_le_mul (by omega) hp2
          have hpos1 : 1 ≤ (32 + b) * 2 ^ lvl := Nat.mul_pos (by omega) (Nat.two_pow_pos lvl)
          exact merkleNode_step h (by omega) (by omega))
        (fun idx hidx ↦ ?_)
      have hpos : (32 + b) * 2 ^ 7 + idx = 4096 + (128 * b + idx) := by ring
      rw [hpos, cell_digest_sem h (by omega)]
      congr 2
      have hidx128 : idx < 128 := hidx
      unfold LeanDa.paddedCell cells extractedCells LeanDa.cellPosition LeanDa.cellsPerRow
      simp [hbr, hidx128]
    · have hge : r ≤ b := by omega
      have hp := padBlobRoot_eq cells hge
      rw [hpadRoot b hge hb]
      ext i hi
      have hsz : padBlobRoot.size = 4 := by rw [hp]; simp
      have hget : padBlobRoot[i]! = (Id.run (LeanDa.blobRootWith permId cells b))[i] := by
        rw [hp, getElem!_pos _ i (by simp [hi]), Vector.getElem_toArray]
      interval_cases i <;> exact hget
  -- 2. Tree root (`merkleNode C 1`) matches `merkleRootWith permId 5 (blobRootWith permId cells)`.
  have htree : merkleNode C 1 =
      Id.run (LeanDa.merkleRootWith permId LeanDa.logMaxRows (LeanDa.blobRootWith permId cells)) := by
    have hbl : LeanDa.blobRootWith permId cells =
        fun b ↦ pure (Id.run (LeanDa.blobRootWith permId cells b)) := rfl
    rw [LeanDa.logMaxRows, hbl]
    refine merkleRootWith_subtree (merkleNode C) 5 1
      (fun b ↦ Id.run (LeanDa.blobRootWith permId cells b))
      (fun lvl hlvl idx hidx ↦ by
        have hp2 : 2 ^ lvl ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
        exact merkleNode_step h (by omega) (by omega))
      (fun idx hidx ↦ by
        have hpos : 1 * 2 ^ 5 + idx = 32 + idx := by omega
        rw [hpos, hblob idx hidx])
  -- 3. Commitment (`C 4 0 17..20`) matches `LeanDa.commitCells keccakF1600 cells`.
  set comm : Digest256 := #v[unw (C 4 0 17), unw (C 4 0 18), unw (C 4 0 19), unw (C 4 0 20)]
  have hcomm : comm = LeanDa.commitCells keccakF1600 cells := by
    have hcall : KCall (oneBlockLanes
        ([unw (C 4 0 0), unw (C 4 0 1), unw (C 4 0 2), unw (C 4 0 3),
          r.toUInt64, 0, 0, 0].map word))
        (fun l ↦ C 4 0 (17 + l)) 16 := by
      simpa only [List.map_cons, List.map_nil, word_unw, word_zero, hcount] using h.headCommit
    have hk := kcall_keccak256 (by simp) (by decide) hcall
    change comm = keccak256 (wordsBytes ([unw (C 4 0 0), unw (C 4 0 1), unw (C 4 0 2), unw (C 4 0 3)] ++
      [r.toUInt64, 0, 0, 0])) at hk
    rw [hk, wordsBytes_append, ← countDigest_toList hr32, ← digestBytes_eq]
    have hroot_list : [unw (C 4 0 0), unw (C 4 0 1), unw (C 4 0 2), unw (C 4 0 3)] = (merkleNode C 1).toList := by
      simp [merkleNode]
    rw [hroot_list, ← digestBytes_eq, htree]
    rfl
  -- 4. DA claim digest (`C 5 0 16..19`) matches `daClaimDigest comm z`.
  set daDig : Digest256 := #v[unw (C 5 0 16), unw (C 5 0 17), unw (C 5 0 18), unw (C 5 0 19)]
  have hdaDig : daDig = daClaimDigest comm z := by
    have hcall : KCall (oneBlockLanes
        ([unw (C 4 0 17), unw (C 4 0 18), unw (C 4 0 19), unw (C 4 0 20),
          unw (C 4 0 33), unw (C 4 0 34), 0, 0].map word))
        (fun l ↦ C 5 0 (16 + l)) 16 := by
      simpa only [List.map_cons, List.map_nil, word_unw, word_zero] using h.stmtDaDigest
    have hk := kcall_keccak256 (by simp) (by decide) hcall
    have hpre : wordsBytes [unw (C 4 0 17), unw (C 4 0 18), unw (C 4 0 19), unw (C 4 0 20),
        unw (C 4 0 33), unw (C 4 0 34), 0, 0] = daClaimPreimage comm z := by
      have hsplit : ([unw (C 4 0 17), unw (C 4 0 18), unw (C 4 0 19), unw (C 4 0 20),
          unw (C 4 0 33), unw (C 4 0 34), 0, 0] : List UInt64) =
          comm.toList ++ ([unw (C 4 0 33), unw (C 4 0 34)] ++ [0, 0]) := rfl
      have hzero16 : wordsBytes [0, 0] = List.replicate 16 0 := by decide
      rw [hsplit, wordsBytes_append, wordsBytes_append, ← digestBytes_eq, ← E_toBytes_ofLimbs,
        hzero16, ← List.append_assoc]
      rfl
    change daDig = keccak256 _ at hk
    rw [hk, hpre]
    rfl
  -- 5. Statement digest (`C 5 0 0..3 = pi`) matches `daStatementDigest comm z`.
  have hstmtCall : KCall (oneBlockLanes
      ((LeanCircuit.Circuits.Common.statementSeed.toList ++
        LeanCircuit.Circuits.Common.emptyListDigest.toList ++
        LeanCircuit.Circuits.Common.emptyListDigest.toList ++
        daDig.toList).map word))
      (fun l ↦ C 5 0 l) 16 := by
    have hc := h.stmtCall
    unfold daStmtMsg at hc
    simpa only [List.map_append, List.map_cons, List.map_nil, word_unw, daDig, Vector.toList_mk,
      List.append_assoc] using hc
  have hlen16 : (LeanCircuit.Circuits.Common.statementSeed.toList ++
      LeanCircuit.Circuits.Common.emptyListDigest.toList ++
      LeanCircuit.Circuits.Common.emptyListDigest.toList ++
      daDig.toList).length ≤ 16 := by
    rw [statementSeed_eq, emptyListDigest_eq]
    simp
  have hst := kcall_keccak256 hlen16 (by decide) hstmtCall
  have hpi : pi = #v[unw (C 5 0 0), unw (C 5 0 1), unw (C 5 0 2), unw (C 5 0 3)] := by
    ext i hi
    have h0 := congrArg unw (h.stmtPublic i hi)
    rw [unw_word] at h0
    interval_cases i <;> exact h0.symm
  rw [hpi, hst, statementSeed_eq, emptyListDigest_eq, hdaDig, hcomm]
  simp only [daStatementDigest, daStatementPreimage, statementPreimage, wordsBytes_append,
    Vector.toList_toArray, ← digestBytes_eq]
  rfl

end Semantics

/-- **The fixed-key LeanDA leaf is sound.** -/
theorem fixedDaLeafSound : FixedDaLeafSound := fun _ hb _ _ hs ↦
  da_links_sound (daLinks_of_satisfied hb hs)

end LeanCircuitFormal.Da

end
