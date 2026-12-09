/-
  LeanVM.Guest.B1.KeccakGkr.LayerHon

  A layer's honest run on the carried sponge: the transcript it reads, the pack rounds' records,
  the next claim's record and buffers.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.PackFree
public import LeanVM.Guest.B1.KeccakGkr.Algebra
import LeanVM.Guest.B1.KeccakGkr.PackChain
import LeanVM.Guest.B1.KeccakGkr.LocalRounds
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# A layer's honest run

`LayerData`: the state the token names, the waiting word, the claim, and the transcript (the
product, the nonce, the pack rounds' and the position rounds' messages, `t`). From them, on the run
`verifyKeccakLayer` makes (`layerSq`, `layerPack`, `layerLocal`, `layerBeta`, `layerClaim`):

* `chs`, `locPt`, `beta`, `next`, `lanes`, `flips`: the pack challenges, the local point, `β`, the
  next claim, its lanes and flips;
* `recWords cur tr`: the round records' buffer, field `f` of record `j` at `11 f + j`: the token
  `tr j`, the cursor and the claim after `recK j` rounds (`packCl`), eight rounds a record up to
  `⌊y/8⌋`, then one;
* `outW`: the next claim's record (its pointers given).

`packRunF_val`: the pack rounds' claim is `packCl` of their challenges. `pack8_free`,
`packRem_free`: the loops' iterations, as memory holding the buffers gives them.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr

@[expose] public section

/-! ## The pack rounds' claim -/

theorem packCl_cons (r g1 g2 c v : E) (rs : List E) (ms : List (E × E)) (cs : List E) :
    ∀ n, packCl (r :: rs) ((g1, g2) :: ms) (c :: cs) v (n + 1) =
      packCl rs ms cs (v + (r + c) * g1 + (r + c * c) * g2) n
  | 0 => rfl
  | n + 1 => by
    rw [packCl, packCl_cons r g1 g2 c v rs ms cs n, packCl]
    simp only [List.getD_cons_succ]

theorem packCl_shift (rs : List E) (ms : List (E × E)) (cs : List E) (cl : E) (k : ℕ) :
    ∀ n, packCl (rs.drop k) (ms.drop k) (cs.drop k) (packCl rs ms cs cl k) n =
      packCl rs ms cs cl (k + n)
  | 0 => rfl
  | n + 1 => by
    rw [packCl, packCl_shift rs ms cs cl k n, ← Nat.add_assoc, packCl]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem packCl_take (rs : List E) (ms : List (E × E)) (cs : List E) (cl : E) (m : ℕ) :
    ∀ n ≤ m, packCl (rs.take m) (ms.take m) (cs.take m) cl n = packCl rs ms cs cl n
  | 0, _ => rfl
  | n + 1, h => by
    rw [packCl, packCl_take rs ms cs cl m n (by omega), packCl]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, show n < m by omega, ↓reduceIte]

/-- **The pack rounds' claim** is `packCl` of the challenges they squeeze. -/
theorem packRunF_val : ∀ (rs : List E) (ms : List (E × E)) (v : E) (s : Fs),
    ms.length = rs.length →
    (packRunF rs ms v s).1.1 = packCl rs ms (packRunF rs ms v s).1.2 v rs.length
  | [], [], _, _, _ => rfl
  | r :: rs, (g1, g2) :: ms, v, s, h => by
    rw [packRunF_cons, List.length_cons, packCl_cons]
    exact packRunF_val rs ms _ _ (by simpa using h)
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp at h

theorem packRunF_chs_length : ∀ (rs : List E) (ms : List (E × E)) (v : E) (s : Fs),
    ms.length = rs.length → (packRunF rs ms v s).1.2.length = rs.length
  | [], [], _, _, _ => rfl
  | r :: rs, (g1, g2) :: ms, v, s, h => by
    simp only [packRunF, List.length_cons]
    rw [packRunF_chs_length rs ms _ _ (by simpa using h)]
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp at h

/-! ## The data -/

/-- **A layer's honest data**: the state the token names, the waiting word, the claim, the
transcript. -/
structure LayerData where
  S : KeccakState
  w0 : E
  c : KeccakClaim
  product : List E
  nonce : E
  packMsgs : List (E × E)
  localMsgs : List (E × E × E)
  t : E × E × E

namespace LayerData

variable (D : LayerData) (first : ℕ)

/-- The sponge the layer starts from. -/
def s0 : Fs := plainStart first D.S D.w0

/-- The claim's number of coordinates. -/
def y : ℕ := D.c.point.length

/-- `s`. -/
def sv : E := (layerSq (D.s0 first) D.product D.nonce).1

/-- The product at `s`, the pack rounds' first claim. -/
def v0 : E := polyEval D.product (D.sv first)

/-- The pack rounds. -/
def pack : (E × List E) × Fs := layerPack D.c (D.s0 first) D.product D.nonce D.packMsgs

/-- The pack challenges. -/
def chs : List E := (D.pack first).1.2

/-- The position rounds. -/
def loc : (List E × E) × Fs := layerLocal D.c (D.s0 first) D.product D.nonce D.packMsgs D.localMsgs

/-- The local point. -/
def locPt : List E := (D.loc first).1.1

/-- `β`. -/
def beta : E := (layerBeta D.c (D.s0 first) D.product D.nonce D.packMsgs D.localMsgs D.t).1

/-- The next claim. -/
def next : KeccakClaim := layerClaim D.c (D.s0 first) D.product D.nonce D.packMsgs D.localMsgs D.t

/-- The next claim's lanes. -/
def lanes : List E := lanesOut (D.locPt first) (D.beta first)

/-- The next claim's flips. -/
def flips : List E := flipsOf (laterWeights (D.lanes first) (eqKernel ((D.locPt first).take 6)))

/-- The words the layer reads. -/
def xs : List E :=
  D.product ++ [D.nonce] ++ D.packMsgs.flatMap (fun m ↦ [m.1, m.2]) ++
    D.localMsgs.flatMap (fun m ↦ [m.1, m.2.1, m.2.2]) ++ [D.t.1, D.t.2.1, D.t.2.2]

/-- The rounds record `j` follows: eight a record up to `⌊y/8⌋`, then one. -/
def recK (j : ℕ) : ℕ := if j ≤ D.y / 8 then 8 * j else 8 * (D.y / 8) + (j - D.y / 8)

/-- Field `f` of record `j`: the token, the cursor and the claim. -/
def recField (cur : E) (tr : ℕ → E) (f j : ℕ) : E :=
  if f = 0 then tr j else if f = 1 then cur * gen ^ (48 + 2 * D.recK j)
  else packCl D.c.point D.packMsgs (D.chs first) (D.v0 first) (D.recK j)

/-- The records' buffer. -/
def recWords (cur : E) (tr : ℕ → E) : List E :=
  (List.range 33).map fun i ↦ D.recField first cur tr (i / 11) (i % 11)

/-- The next claim's record, its point, lanes, local point and flips at `pt`, `lan`, `lc`, `fl`. -/
def outW (pt lan lc fl : E) : List E :=
  [(D.next first).value, sumE (D.next first).mu, pt, lan, lc, fl] ++ (D.next first).mu

/-- **What a layer's completeness asks of its data**: the sizes, the claim's projection check at
`iota`, the final check. -/
structure Ok (iota : E) : Prop where
  y_pos : 1 ≤ D.y
  y_lt : D.y < 32
  product_len : D.product.length = 47
  pack_len : D.packMsgs.length = D.y
  local_len : D.localMsgs.length = 11
  proj : projectedOf D.c D.product + iota * sumE D.c.mu = D.c.value
  final : LayerFinal D.c (D.s0 first) D.product D.nonce D.packMsgs D.localMsgs D.t

end LayerData

namespace LayerData

variable {D : LayerData} {first : ℕ} {rd : Reader}

theorem chs_length (hpm : D.packMsgs.length = D.y) : (D.chs first).length = D.y :=
  packRunF_chs_length _ _ _ _ hpm

/-- The pack rounds' claim is the last record's. -/
theorem pack_val (hpm : D.packMsgs.length = D.y) :
    (D.pack first).1.1 = packCl D.c.point D.packMsgs (D.chs first) (D.v0 first) D.y :=
  packRunF_val _ _ _ _ hpm

theorem xs_length (hpl : D.product.length = 47) (hpm : D.packMsgs.length = D.y)
    (hlm : D.localMsgs.length = 11) : D.xs.length = 48 + 2 * D.y + 36 := by
  simp only [xs, List.length_append, hpl, flatMap_pairs_length, flatMap_triples_length, hpm, hlm,
    List.length_cons, List.length_nil]

/-- **The stream's parts**: the product and the nonce at the cursor, the pack rounds' messages
after them, the position rounds' messages and `t` after those. -/
theorem xs_split (hpl : D.product.length = 47) (hpm : D.packMsgs.length = D.y) {cur : E}
    (h : ReadsAt rd cur D.xs) :
    ReadsAt rd cur D.product ∧ LoadHolds rd cur 47 D.nonce ∧
      ReadsAt rd (cur * gen ^ 48) (D.packMsgs.flatMap fun m ↦ [m.1, m.2]) ∧
      ReadsAt rd (cur * gen ^ (48 + 2 * D.y))
        (D.localMsgs.flatMap (fun m ↦ [m.1, m.2.1, m.2.2]) ++ [D.t.1, D.t.2.1, D.t.2.2]) := by
  simp only [xs, List.append_assoc] at h
  rw [readsAt_append, readsAt_append, readsAt_append] at h
  obtain ⟨h1, h0, h2, h3⟩ := h
  rw [hpl] at h0
  have hn := h0 0 (by simp)
  rw [loadHolds_mul_gen_pow, Nat.add_zero] at hn
  rw [List.length_singleton, hpl, mul_assoc, ← pow_add] at h2
  rw [List.length_singleton, flatMap_pairs_length, hpm, hpl, mul_assoc, ← pow_add,
    mul_assoc, ← pow_add] at h3
  rw [show 47 + (1 + 2 * D.y) = 48 + 2 * D.y by omega] at h3
  exact ⟨h1, by simpa using hn, h2, h3⟩

/-- **Record `j` in memory**: the token `tr j`, its cursor and claim. -/
theorem recWords_rec {rec cur : E} {tr : ℕ → E} (h : ReadsAt rd rec (D.recWords first cur tr))
    {j : ℕ} (hj : j < 11) :
    RoundRec rd (rec * gen ^ j) 0 (tr j) (cur * gen ^ (48 + 2 * D.recK j))
      (packCl D.c.point D.packMsgs (D.chs first) (D.v0 first) (D.recK j)) := by
  have field : ∀ f < 3, LoadHolds rd (rec * gen ^ j) (11 * f) (D.recField first cur tr f j) := by
    intro f hf
    rw [loadHolds_mul_gen_pow]
    have hl : j + 11 * f < (D.recWords first cur tr).length := by simp [recWords]; omega
    have := h _ hl
    simp only [recWords, List.getElem_map, List.getElem_range] at this
    rwa [show (j + 11 * f) % 11 = j by omega, show (j + 11 * f) / 11 = f by omega] at this
  refine ⟨?_, ?_, ?_⟩
  · simpa [recField] using field 0 (by norm_num)
  · simpa [recField, krCap] using field 1 (by norm_num)
  · simpa [recField, krCap] using field 2 (by norm_num)

/-- A record at `rec·g^(j+1)` is the one written at offset `1` from `rec·g^j`. -/
theorem roundRec_pred {rec : E} {j : ℕ} {t cur cl : E}
    (h : RoundRec rd (rec * gen ^ (j + 1)) 0 t cur cl) : RoundRec rd (rec * gen ^ j) 1 t cur cl := by
  obtain ⟨h0, h1, h2⟩ := h
  rw [loadHolds_mul_gen_pow] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩ <;> rw [loadHolds_mul_gen_pow]
  · simpa using h0
  · simpa [krCap, Nat.add_assoc, Nat.add_comm 1] using h1
  · simpa [krCap, Nat.add_assoc, Nat.add_comm 1] using h2

theorem readsAt_getD {p : E} {xs : List E} (h : ReadsAt rd p xs) {k : ℕ} (hk : k < xs.length) :
    LoadHolds rd p k (xs.getD k 0) := by
  rw [List.getD_eq_getElem _ _ hk]; exact h k hk

theorem flatPairs_getD : ∀ (ms : List (E × E)) (k : ℕ),
    (ms.flatMap fun m ↦ [m.1, m.2]).getD (2 * k) 0 = (ms.getD k (0, 0)).1 ∧
      (ms.flatMap fun m ↦ [m.1, m.2]).getD (2 * k + 1) 0 = (ms.getD k (0, 0)).2
  | [], _ => by simp
  | m :: ms, 0 => by simp
  | m :: ms, k + 1 => by
    have := flatPairs_getD ms k
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getD_cons_succ,
      show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    exact this

/-- Message `k` of the pack rounds, at `cur·g^(48 + 2k)`. -/
theorem packReads (hpm : D.packMsgs.length = D.y) {cur : E}
    (h : ReadsAt rd (cur * gen ^ 48) (D.packMsgs.flatMap fun m ↦ [m.1, m.2])) {k : ℕ}
    (hk : k < D.y) :
    LoadHolds rd cur (48 + 2 * k) (D.packMsgs.getD k (0, 0)).1 ∧
      LoadHolds rd cur (48 + 2 * k + 1) (D.packMsgs.getD k (0, 0)).2 := by
  have hl := flatMap_pairs_length D.packMsgs
  have l1 := readsAt_getD h (k := 2 * k) (by omega)
  have l2 := readsAt_getD h (k := 2 * k + 1) (by omega)
  rw [loadHolds_mul_gen_pow] at l1 l2
  obtain ⟨e1, e2⟩ := flatPairs_getD D.packMsgs k
  rw [e1] at l1
  rw [e2] at l2
  exact ⟨l1, by rwa [Nat.add_assoc]⟩

/-- **An iteration of the eight-round loop**, `j < ⌊y/8⌋`. -/
theorem pack8_free (hpm : D.packMsgs.length = D.y) (hy : D.y < 32) {rec pp pt cur : E}
    {tr : ℕ → E} (hrec : ReadsAt rd rec (D.recWords first cur tr))
    (hpp : ReadsAt rd pp D.c.point)
    (hxs : ReadsAt rd (cur * gen ^ 48) (D.packMsgs.flatMap fun m ↦ [m.1, m.2]))
    (hpt : ReadsAt rd pt (D.chs first)) {j : ℕ} (hj : j < D.y / 8) :
    Pack8Free rd rec pp pt (gen ^ j) := by
  have hyl : D.y = D.c.point.length := rfl
  have hcl := chs_length (first := first) hpm
  have hk0 : D.recK j = 8 * j := by unfold recK; split <;> omega
  have hk1 : D.recK (j + 1) = 8 * j + 8 := by unfold recK; split <;> omega
  have r0 := recWords_rec hrec (j := j) (by omega)
  have r1 := recWords_rec hrec (j := j + 1) (by omega)
  rw [hk0] at r0
  rw [hk1] at r1
  refine ⟨tr j, cur * gen ^ (48 + 2 * (8 * j)), _, tr (j + 1), (D.c.point.drop (8 * j)).take 8,
    (D.packMsgs.drop (8 * j)).take 8, ((D.chs first).drop (8 * j)).take 8, r0,
    by simp; omega, by simp; omega, by simp; omega, ?_, ?_, ?_, ?_⟩
  · intro k hk
    simp only [List.length_take, List.length_drop] at hk
    rw [← pow_mul, show j * 8 = 8 * j by ring, loadHolds_mul_gen_pow]
    have := hpp (8 * j + k) (by omega)
    simpa [List.getElem_take, List.getElem_drop] using this
  · have h := readsAt_pairs (rd := rd) (p := cur * gen ^ (48 + 2 * (8 * j)))
      ((D.packMsgs.drop (8 * j)).take 8) 0 fun q hq ↦ by
        simp only [List.length_take, List.length_drop] at hq
        obtain ⟨g1e, g2e⟩ := packReads hpm hxs (k := 8 * j + q) (by omega)
        have e : ((D.packMsgs.drop (8 * j)).take 8).getD q (0, 0) =
            D.packMsgs.getD (8 * j + q) (0, 0) := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
            show q < 8 by omega, ↓reduceIte]
        rw [e, loadHolds_mul_gen_pow, loadHolds_mul_gen_pow]
        refine ⟨?_, ?_⟩
        · rw [show 48 + 2 * (8 * j) + (0 + 2 * q) = 48 + 2 * (8 * j + q) by ring]; exact g1e
        · rw [show 48 + 2 * (8 * j) + (0 + 2 * q + 1) = 48 + 2 * (8 * j + q) + 1 by ring]
          exact g2e
    simpa using h
  · intro k hk
    simp only [List.length_take, List.length_drop] at hk
    rw [← pow_mul, show j * 8 = 8 * j by ring, loadHolds_mul_gen_pow]
    have := hpt (8 * j + k) (by omega)
    simpa [List.getElem_take, List.getElem_drop] using this
  · refine roundRec_pred ?_
    rw [packCl_take _ _ _ _ 8 8 le_rfl, packCl_shift, mul_assoc, ← pow_add,
      show 48 + 2 * (8 * j) + 16 = 48 + 2 * (8 * j + 8) by ring]
    exact r1

/-- **An iteration of the remainder loop**, `i < y mod 8`, from the record `⌊y/8⌋`. -/
theorem packRem_free (hpm : D.packMsgs.length = D.y) (hy : D.y < 32) {rec pp pt cur : E}
    {tr : ℕ → E} (hrec : ReadsAt rd rec (D.recWords first cur tr))
    (hpp : ReadsAt rd pp D.c.point)
    (hxs : ReadsAt rd (cur * gen ^ 48) (D.packMsgs.flatMap fun m ↦ [m.1, m.2]))
    (hpt : ReadsAt rd pt (D.chs first)) {i : ℕ} (hi : i < D.y % 8) :
    PackRemFree rd (rec * gen ^ (D.y / 8)) (pp * (gen ^ (D.y / 8)) ^ 8)
      (pt * (gen ^ (D.y / 8)) ^ 8) (gen ^ i) := by
  have hyl : D.y = D.c.point.length := rfl
  have hcl := chs_length (first := first) hpm
  set k := 8 * (D.y / 8) + i with hkd
  have hk0 : D.recK (D.y / 8 + i) = k := by unfold recK; split <;> omega
  have hk1 : D.recK (D.y / 8 + i + 1) = k + 1 := by unfold recK; split <;> omega
  have r0 := recWords_rec hrec (j := D.y / 8 + i) (by omega)
  have r1 := recWords_rec hrec (j := D.y / 8 + i + 1) (by omega)
  rw [hk0] at r0
  rw [hk1] at r1
  have hrec' : rec * gen ^ (D.y / 8) * gen ^ i = rec * gen ^ (D.y / 8 + i) := by
    rw [mul_assoc, ← pow_add]
  have hgk : ∀ p : E, p * (gen ^ (D.y / 8)) ^ 8 * gen ^ i = p * gen ^ k := fun p ↦ by
    rw [mul_assoc, ← pow_mul, ← pow_add, hkd, show D.y / 8 * 8 = 8 * (D.y / 8) by ring]
  obtain ⟨g1e, g2e⟩ := packReads hpm hxs (k := k) (by omega)
  refine ⟨tr (D.y / 8 + i), cur * gen ^ (48 + 2 * k), _, D.c.point.getD k 0,
    (D.packMsgs.getD k (0, 0)).1, (D.packMsgs.getD k (0, 0)).2, (D.chs first).getD k 0,
    tr (D.y / 8 + i + 1), by rw [hrec']; exact r0, ?_, ?_, ?_, ?_⟩
  · rw [hgk, loadHolds_mul_gen_pow, Nat.add_zero]
    exact readsAt_getD hpp (by omega)
  · intro q hq
    simp only [List.length_cons, List.length_nil] at hq
    rw [loadHolds_mul_gen_pow]
    interval_cases q
    · simpa using g1e
    · simpa [Nat.add_assoc] using g2e
  · rw [hgk, loadHolds_mul_gen_pow, Nat.add_zero]
    exact readsAt_getD hpt (by omega)
  · rw [hrec']
    refine roundRec_pred ?_
    rw [mul_assoc, ← pow_add, show 48 + 2 * k + 2 = 48 + 2 * (k + 1) by ring]
    exact r1

end LayerData

end
end LeanVM.Guest.B1.VerifySub
