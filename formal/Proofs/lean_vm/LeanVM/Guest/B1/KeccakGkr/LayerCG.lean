/-
  LeanVM.Guest.B1.KeccakGkr.LayerCG

  `keccak_layer`'s pack loops on the honest data: each iteration has its meaning on a memory
  holding the round records, the claim's point, the stream and the challenges.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerCHon
public import LeanVM.Guest.B1.KeccakGkr.PackComplete
public import LeanVM.Guest.B1.KeccakGkr.LayerCG1
public import LeanVM.Guest.B1.KeccakGkr.LayerCC
import LeanVM.Guest.ValRef
import LeanVM.Core.StmtsAppend
import LeanVM.Guest.B1.KeccakGkr.FsComplete
import LeanVM.Guest.B1.KeccakGkr.EqFrame
import LeanVM.Guest.B1.KeccakGkr.LayerWeight0
import LeanVM.Guest.B1.KeccakGkr.LayerProof
import LeanVM.Guest.B1.KeccakGkr.LayerSecA
import LeanVM.Guest.B1.KeccakGkr.LayerSecB
import LeanVM.Protocol.Keccak.Rmfe
import LeanVM.Core.Value.Bits
import LeanVM.Guest.B1.KeccakGkr.PackChain
import LeanVM.Guest.B1.KeccakGkr.LocalRounds
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import LeanVM.Guest.Data.ValNames.«keccak_layer__L0»
import LeanVM.Guest.Data.ValNames.«keccak_layer__L1»

/-!
# The pack rounds, honestly

With the records' buffer (`recWords`, record `j`'s pointer `rp j` naming the run of its state),
the claim's point, the stream words and the challenges (`chs`) in memory:

* `RecAt`, `recWords_rec`: record `j` is a `RoundRec`; `ptrAt_of_reads`, `stateAt_of_readsAt`: a run of
  a state's cells in memory names it;
* `pack8_honest`: iteration `j < ⌊y/8⌋` of the eight-round loop has its meaning;
* `packRem_honest`: iteration `i < y mod 8` of the remainder loop, from record `⌊y/8⌋`, has its
  meaning.

`layer_body_complete`: for a layer's honest data `D` (the claim's projection and final checks
holding), on a memory holding the sponge's run at `sp`, the claim's record, the stream words
`D.xs` at the cursor, the next claim's record at `out` (`D.outW`, its pointers the layer's
buffers), the buffers the oracle `w` places (the pack challenges, the round records, the local
point, the next claim's lanes and flips), the states the records' pointers `rp` name (record `0`'s
the address the oracle gives `s`'s run) and the state after `β` at the address the oracle gives
its run, the honest valuation satisfies the body and returns `D.rets`, given the two pack loops'
relations.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader}

theorem kk_readsAt_getD {p : E} {xs : List E} (h : ReadsAt rd p xs) {k : ℕ} (hk : k < xs.length) :
    LoadHolds rd p k (xs.getD k 0) := by
  rw [List.getD_eq_getElem _ _ hk]; exact h k hk

namespace LayerData

variable {D : LayerData} {first : ℕ}

/-- The pack rounds' messages, read at `cur·g^47`. -/
theorem xs_packReads (hpl : D.product.length = 47) {cur : E} (hxs : ReadsAt rd cur D.xs) {k : ℕ}
    (hk : k < D.packMsgs.length) :
    LoadHolds rd cur (47 + 2 * k) (D.packMsgs.getD k (0, 0)).1 ∧
      LoadHolds rd cur (47 + 2 * k + 1) (D.packMsgs.getD k (0, 0)).2 := by
  have h := hxs
  simp only [xs, List.append_assoc] at h
  rw [readsAt_append, hpl] at h
  obtain ⟨-, h⟩ := h
  rw [readsAt_append] at h
  obtain ⟨h, -⟩ := h
  obtain ⟨l1, l2⟩ := readsAt_pairs_get h hk
  rw [loadHolds_mul_gen_pow] at l1 l2
  exact ⟨l1, by rwa [Nat.add_assoc]⟩

theorem xs_length (hpl : D.product.length = 47) (hpm : D.packMsgs.length = D.y)
    (hlm : D.localMsgs.length = 11) : D.xs.length = 47 + 2 * D.y + 36 := by
  simp only [xs, List.length_append, hpl, flatMap_pairs_length, flatMap_triples_length, hpm, hlm,
    List.length_cons, List.length_nil]

/-- Record `j` in memory: the pointer `rp j` to its state, its cursor and its claim. -/
def RecAt (D : LayerData) (first : ℕ) (rd : Reader) (rec cur : E) (rp : ℕ → E) (j : ℕ) : Prop :=
  RoundRec rd (rec * gen ^ j) 0 (rp j) (D.recCur cur j) (D.run first (D.recK j)).1.1

/-- **Record `j` in memory.** -/
theorem recWords_rec {base cur : E} {rp : ℕ → E} (h : ReadsAt rd base (D.recWords first cur rp))
    {j : ℕ} (hj : j < 11) (hjy : j ≤ D.y / 8 + D.y % 8) : D.RecAt first rd base cur rp j := by
  unfold RecAt
  have field : ∀ f < 3, LoadHolds rd (base * gen ^ j) (11 * f) (D.recField first cur rp f j) := by
    intro f hf
    rw [loadHolds_mul_gen_pow]
    have hl : j + 11 * f < (D.recWords first cur rp).length := by simp [recWords]; omega
    have := h _ hl
    simp only [recWords, List.getElem_map, List.getElem_range] at this
    rw [show (j + 11 * f) % 11 = j by omega, show (j + 11 * f) / 11 = f by omega] at this
    simp only [hjy, ↓reduceIte] at this
    exact this
  refine ⟨?_, ?_, ?_⟩
  · simpa [recField] using field 0 (by norm_num)
  · simpa [recField, krCap] using field 1 (by norm_num)
  · simpa [recField, krCap] using field 2 (by norm_num)

/-- A record at `rec·g^(j+1)` is the one written at offset `1` from `rec·g^j`. -/
theorem roundRec_pred {rec : E} {j : ℕ} {t cur cl : E} (h : RoundRec rd (rec * gen ^ (j + 1)) 0 t cur cl) :
    RoundRec rd (rec * gen ^ j) 1 t cur cl := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [show (1 : ℕ) = 1 + 0 from rfl, loadHolds_rec_succ]; exact h0
  · rw [show 1 + krCap = 1 + (0 + krCap) by omega, loadHolds_rec_succ]; exact h1
  · rw [show 1 + 2 * krCap = 1 + (0 + 2 * krCap) by omega, loadHolds_rec_succ]; exact h2

/-- The challenges of rounds `k .. k + n`, as the continuation's. -/
theorem chs_cont (hpm : D.packMsgs.length = D.y) {k n : ℕ} (hk : k + n ≤ D.y) {q : ℕ}
    (hq : q < n) :
    (D.chs first).getD (k + q) 0 = (packRunF ((D.c.point.drop k).take n)
      ((D.packMsgs.drop k).take n) (D.run first k).1.1
      ⟨(D.run first k).2.state, []⟩).1.2.getD q 0 := by
  rw [run_chsD (D := D) (first := first) hpm hk (by omega), run_add hpm hk]
  simp only [cont]
  rw [List.getD_append_right _ _ _ _ (by rw [run_chs_length hpm (by omega)]; omega),
    run_chs_length hpm (by omega), Nat.add_sub_cancel_left]

/-- **An iteration of the eight-round loop, honestly**: at `g^j`, its next record's pointer
`rp (j + 1)`. -/
theorem pack8_honest (hpl : D.product.length = 47) (hpm : D.packMsgs.length = D.y)
    {rec pp pt cur : E} {rp : ℕ → E} {j : ℕ} (r0 : D.RecAt first rd rec cur rp j)
    (r1 : D.RecAt first rd rec cur rp (j + 1))
    (p0 : ReadsAt rd (rp j) (cellsList (D.run first (D.recK j)).2.state))
    (p1 : ReadsAt rd (rp (j + 1)) (cellsList (D.run first (D.recK (j + 1))).2.state))
    (hpp : ReadsAt rd pp D.c.point) (hxs : ReadsAt rd cur D.xs)
    (hpt : ReadsAt rd pt (D.chs first)) (hj : j < D.y / 8) :
    Pack8Hon rd rec pp pt (gen ^ j) (rp (j + 1)) := by
  have hy : D.y = D.c.point.length := rfl
  have hk0 : D.recK j = 8 * j := by unfold recK; split <;> omega
  have hk1 : D.recK (j + 1) = 8 * j + 8 := by unfold recK; split <;> omega
  unfold RecAt at r0 r1
  rw [hk0] at r0 p0
  have e8 := run_add (D := D) (first := first) hpm (k := 8 * j) (n := 8) (by omega)
  rw [hk1, e8] at r1 p1
  have hrsl : ((D.c.point.drop (8 * j)).take 8).length = 8 := by simp; omega
  have hmsl : ((D.packMsgs.drop (8 * j)).take 8).length = 8 := by simp; omega
  have hPl := packRunF_chs_length ((D.c.point.drop (8 * j)).take 8)
    ((D.packMsgs.drop (8 * j)).take 8) (D.run first (8 * j)).1.1
    ⟨(D.run first (8 * j)).2.state, []⟩ (by rw [hrsl, hmsl])
  simp only [cont] at r1 p1
  refine ⟨rp j, D.recCur cur j, _, _, _, _, by simpa [recCur, hk0] using r0, ptrAt_of_reads p0,
    hrsl, hmsl, ?_, ?_, ?_, stateAt_of_readsAt p1, ?_⟩
  · intro k hk
    rw [hrsl] at hk
    rw [← pow_mul, show j * 8 = 8 * j by ring, loadHolds_mul_gen_pow]
    have := hpp (8 * j + k) (by omega)
    simpa [List.getElem_take, List.getElem_drop] using this
  · have h := readsAt_pairs (rd := rd) (p := D.recCur cur j) ((D.packMsgs.drop (8 * j)).take 8) 0
      fun q hq ↦ by
        rw [hmsl] at hq
        obtain ⟨g1e, g2e⟩ := xs_packReads hpl hxs (k := 8 * j + q) (by omega)
        have e : ((D.packMsgs.drop (8 * j)).take 8).getD q (0, 0) =
            D.packMsgs.getD (8 * j + q) (0, 0) := by
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
          simp [List.getElem_take, List.getElem_drop]
        rw [e, recCur, hk0, loadHolds_mul_gen_pow, loadHolds_mul_gen_pow]
        refine ⟨?_, ?_⟩
        · rw [show 47 + 2 * (8 * j) + (0 + 2 * q) = 47 + 2 * (8 * j + q) by ring]; exact g1e
        · rw [show 47 + 2 * (8 * j) + (0 + 2 * q + 1) = 47 + 2 * (8 * j + q) + 1 by ring]
          exact g2e
    simpa using h
  · intro k hk
    rw [hPl, hrsl] at hk
    rw [← pow_mul, show j * 8 = 8 * j by ring, loadHolds_mul_gen_pow]
    have := kk_readsAt_getD hpt (k := 8 * j + k) (by rw [chs_length hpm]; omega)
    rw [chs_cont hpm (by omega) hk, List.getD_eq_getElem _ _ (by rw [hPl, hrsl]; exact hk)] at this
    exact this
  · refine roundRec_pred ?_
    simp only [recCur, hk1] at r1
    rw [recCur, hk0, mul_assoc, ← pow_add, show 47 + 2 * (8 * j) + 16 = 47 + 2 * (8 * j + 8) by ring]
    exact r1

/-- **An iteration of the remainder loop, honestly**: at `g^i`, `i < y mod 8`, from the record
`⌊y/8⌋`, one round, its next record's pointer `rp (⌊y/8⌋ + i + 1)`. -/
theorem packRem_honest (hpl : D.product.length = 47) (hpm : D.packMsgs.length = D.y)
    {rec pp pt cur : E} {rp : ℕ → E} {i : ℕ} (r0 : D.RecAt first rd rec cur rp (D.y / 8 + i))
    (r1 : D.RecAt first rd rec cur rp (D.y / 8 + i + 1))
    (p0 : ReadsAt rd (rp (D.y / 8 + i)) (cellsList (D.run first (D.recK (D.y / 8 + i))).2.state))
    (p1 : ReadsAt rd (rp (D.y / 8 + i + 1))
      (cellsList (D.run first (D.recK (D.y / 8 + i + 1))).2.state))
    (hpp : ReadsAt rd pp D.c.point) (hxs : ReadsAt rd cur D.xs)
    (hpt : ReadsAt rd pt (D.chs first)) (hi : i < D.y % 8) :
    PackRemHon rd (rec * gen ^ (D.y / 8)) (pp * (gen ^ (D.y / 8)) ^ 8)
      (pt * (gen ^ (D.y / 8)) ^ 8) (gen ^ i) (rp (D.y / 8 + i + 1)) := by
  have hy : D.y = D.c.point.length := rfl
  set k := 8 * (D.y / 8) + i with hkd
  have hk0 : D.recK (D.y / 8 + i) = k := by unfold recK; split <;> omega
  have hk1 : D.recK (D.y / 8 + i + 1) = k + 1 := by unfold recK; split <;> omega
  unfold RecAt at r0 r1
  rw [hk0] at r0 p0
  have e1 := run_add (D := D) (first := first) hpm (k := k) (n := 1) (by omega)
  rw [hk1, e1] at r1 p1
  have hr : (D.c.point.drop k).take 1 = [D.c.point.getD k 0] := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp [List.take_one, List.head?_drop, List.getElem?_eq_getElem (show k < D.c.point.length by omega)]
  have hm : (D.packMsgs.drop k).take 1 = [((D.packMsgs.getD k (0, 0)).1,
      (D.packMsgs.getD k (0, 0)).2)] := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp [List.take_one, List.head?_drop, List.getElem?_eq_getElem (show k < D.packMsgs.length by omega)]
  rw [hr, hm] at r1 p1
  simp only [cont, packRunF_cons, packRunF_nil] at r1 p1
  have hrec' : rec * gen ^ (D.y / 8) * gen ^ i = rec * gen ^ (D.y / 8 + i) := by
    rw [mul_assoc, ← pow_add]
  have hgk : ∀ p : E, p * (gen ^ (D.y / 8)) ^ 8 * gen ^ i = p * gen ^ k := fun p ↦ by
    rw [mul_assoc, ← pow_mul, ← pow_add, hkd, show D.y / 8 * 8 = 8 * (D.y / 8) by ring]
  obtain ⟨g1e, g2e⟩ := xs_packReads hpl hxs (k := k) (by omega)
  refine ⟨rp (D.y / 8 + i), D.recCur cur (D.y / 8 + i), (D.run first k).1.1,
    (D.run first k).2.state, D.c.point.getD k 0, (D.packMsgs.getD k (0, 0)).1,
    (D.packMsgs.getD k (0, 0)).2, by rw [hrec']; simpa [recCur, hk0] using r0,
    ptrAt_of_reads p0, ?_, ?_, ?_, ?_, stateAt_of_readsAt p1, ?_⟩
  · rw [hgk, loadHolds_mul_gen_pow, Nat.add_zero]
    exact kk_readsAt_getD hpp (by omega)
  · rw [recCur, hk0, loadHolds_mul_gen_pow, Nat.add_zero]
    exact g1e
  · rw [recCur, hk0, loadHolds_mul_gen_pow]
    simpa [Nat.add_assoc] using g2e
  · rw [hgk, loadHolds_mul_gen_pow, Nat.add_zero]
    have := kk_readsAt_getD hpt (k := k + 0) (by rw [chs_length hpm]; omega)
    rw [chs_cont hpm (by omega) (show 0 < 1 by norm_num), hr, hm, packRunF_cons,
      packRunF_nil] at this
    exact this
  · rw [hrec']
    refine roundRec_pred ?_
    simp only [recCur, hk1] at r1
    rw [recCur, hk0, mul_assoc, ← pow_add, show 47 + 2 * k + 2 = 47 + 2 * (k + 1) by ring]
    exact r1

end LayerData

end
end LeanVM.Guest.B1.VerifySub

/-! ## The body -/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "keccak_layer__L1"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Guest.B1.Fwd

@[expose] public section

namespace LayerData

variable {D : LayerData} {first : ℕ} {rd : Reader}

/-- **The stream's parts**: the product at the cursor, the position rounds' messages and `t`
after the pack rounds' messages. -/
theorem xs_split (hpl : D.product.length = 47) (hpm : D.packMsgs.length = D.y)
    (hlm : D.localMsgs.length = 11) {cur : E} (h : ReadsAt rd cur D.xs) :
    ReadsAt rd cur D.product ∧
      ReadsAt rd (cur * gen ^ (47 + 2 * D.y)) (D.localMsgs.flatMap fun m ↦ [m.1, m.2.1, m.2.2]) ∧
      ReadsAt rd (cur * gen ^ (47 + 2 * D.y + 33)) [D.t.1, D.t.2.1, D.t.2.2] := by
  simp only [xs, List.append_assoc] at h
  rw [readsAt_append, readsAt_append, readsAt_append] at h
  obtain ⟨h1, -, h3, h4⟩ := h
  rw [flatMap_pairs_length, hpm, hpl, mul_assoc, ← pow_add] at h3
  rw [flatMap_pairs_length, flatMap_triples_length, hlm, hpm, hpl, mul_assoc, ← pow_add,
    mul_assoc, ← pow_add] at h4
  refine ⟨h1, h3, ?_⟩
  rwa [show 47 + 2 * D.y + 33 = 47 + (2 * D.y + 3 * 11) by omega]

end LayerData

theorem one_add_gen_pow_isInK (k : ℕ) : IsInK (1 + gen ^ k) :=
  isInK_add ((isInK_iff _).mpr ⟨1, ofK_one.symm⟩) ((isInK_iff _).mpr ⟨_, gen_pow_eq_ofK k⟩)

theorem outW_mu {D : LayerData} {first : ℕ} {pt lp lc sl : E} {i : ℕ} :
    (D.outW first pt lp lc sl).getD (6 + i) 0 =
      (keccakInstanceWeights (D.sv first)).getD i 0 := by
  simp only [LayerData.outW, LayerData.next, layerClaim, LayerData.sv]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem layS_ok {first : ℕ} (hf : first < 2) : LayS (layOff first + v% "s") := by
  interval_cases first
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The values of the honest valuation `σ` a layer's placement reads: the claim's point, the last
record's pointer, its state's, the cursor past the pack rounds and the claim's lanes and local
point. -/
def LayerData.Vals (D : LayerData) (first : ℕ) (σ : Val) (w : ℕ → E) (cur : E) (cw : List E)
    (rp : ℕ → E) : Prop :=
  σ (.n (layOff first + v% "prev_point")) = cw.getD 2 0 ∧
    σ (.n (layOff first + v% "last_rec")) = w (layOff first + v% "rounds") * gen ^ (D.y / 8) * gen ^ (D.y % 8) ∧
    σ (.n (layOff first + v% "last_fs")) = rp (D.y / 8 + D.y % 8) ∧
    σ (.n (layOff first + v% "last_cursor")) = cur * gen ^ (47 + 2 * D.y) ∧
    σ (.n (locOff first + val% «keccak_layer__L0» "claim_lanes")) = cw.getD 3 0 ∧
    (first = 0 → σ (.n (locOff first + val% «keccak_layer__L0» "claim_local")) = cw.getD 4 0)

set_option maxRecDepth 20000 in
/-- **A layer's body, completely**, and the values its placement reads. -/
theorem layer_body_complete {first : ℕ} (hf : first < 2) (D : LayerData)
    {C : CallRel} {rd : Reader} {w : ℕ → E} {sp p0 p1 cur claim out iota st : E} {cw : List E}
    {rp : ℕ → E} (hD : D.Ok first iota p0 p1) (hsp : ReadsAt rd sp (cellsList D.S))
    (hcr : ClaimRec rd (first = 1) claim D.c D.y) (hcw : ReadsAt rd claim cw)
    (hcwl : 22 ≤ cw.length) (hxs : ReadsAt rd cur D.xs)
    (hpt : ReadsAt rd (w (layOff first + v% "points")) (D.chs first))
    (hrec : ReadsAt rd (w (layOff first + v% "rounds")) (D.recWords first cur rp))
    (hrp : ∀ j ≤ D.y / 8 + D.y % 8,
      ReadsAt rd (rp j) (cellsList (D.run first (D.recK j)).2.state))
    (hrp0 : w (layOff first + v% "s_addr") = rp 0)
    (hloc : ReadsAt rd (w (layOff first + v% "local_point")) (D.locPt first))
    (hlan : ReadsAt rd (w (tW first + 25)) (lanesOut (D.locPt first) (D.beta first).1))
    (hfl : ReadsAt rd (w (topV (tW first + 13) + 3))
      (flipsOf (laterWeights (lanesOut (D.locPt first) (D.beta first).1)
        (eqKernel ((D.locPt first).take 6)))))
    (hout : ReadsAt rd out (D.outW first (w (layOff first + v% "points")) (w (tW first + 25))
      (w (layOff first + v% "local_point")) (w (topV (tW first + 13) + 3))))
    (hB : ReadsAt rd (w (topV (tW first + 13) + 305)) (cellsList (D.beta first).2.state))
    (hloop : 1 + gen ^ (D.y / 8) ≠ 0 → C (packLoopName first)
      [1, gen ^ (D.y / 8), w (layOff first + v% "rounds"), cw.getD 2 0, w (layOff first + v% "points")] [])
    (hrem : 1 + gen ^ (D.y % 8) ≠ 0 → C (remLoopName first)
      [1, gen ^ (D.y % 8), w (layOff first + v% "rounds") * gen ^ (D.y / 8),
        cw.getD 2 0 * (gen ^ (D.y / 8)) ^ 8, w (layOff first + v% "points") * (gen ^ (D.y / 8)) ^ 8]
      []) :
    D.Vals first (layerσ rd w [sp, p0, p1, cur, gen ^ D.y, gen ^ (D.y / 8), gen ^ (D.y % 8), claim,
        out, iota, st] first) w cur cw rp ∧
      Stmt.HoldsList C rd (layerσ rd w [sp, p0, p1, cur, gen ^ D.y,
      gen ^ (D.y / 8), gen ^ (D.y % 8), claim, out, iota, st] first) (layerT first) False
      (fun r ↦ r = D.rets cur (w (topV (tW first + 13) + 305))) := by
  have hy1 := hD.y_pos
  have hy30 := hD.y_le
  have hpl := hD.product_len
  have hpm := hD.pack_len
  have hlm := hD.local_len
  have hl : [sp, p0, p1, cur, gen ^ D.y, gen ^ (D.y / 8), gen ^ (D.y % 8), claim, out, iota,
      st].length = 11 := rfl
  have hG := layer_good (rd := rd) (w := w) hf hl
  have hpar := fun i (hi : i < 11) ↦ layer_param (rd := rd) (w := w) hf hl hi
  have hσ := fun v ↦ layerσ_idx (rd := rd) (w := w) (first := first)
    (args := [sp, p0, p1, cur, gen ^ D.y, gen ^ (D.y / 8), gen ^ (D.y % 8), claim, out, iota,
      st]) v
  generalize layerσ rd w [sp, p0, p1, cur, gen ^ D.y, gen ^ (D.y / 8), gen ^ (D.y % 8), claim,
    out, iota, st] first = σ at hG hpar hσ ⊢
  have a0 : σ (.n v% "sp@1") = sp := hpar 0 (by norm_num)
  have a1 : σ (.n v% "p0") = p0 := hpar 1 (by norm_num)
  have a2 : σ (.n v% "p1") = p1 := hpar 2 (by norm_num)
  have a3 : σ (.n v% "cursor@1") = cur := hpar 3 (by norm_num)
  have a5 : σ (.n v% "step_g") = gen ^ (D.y / 8) := hpar 5 (by norm_num)
  have a6 : σ (.n v% "rem_g") = gen ^ (D.y % 8) := hpar 6 (by norm_num)
  have a7 : σ (.n v% "claim") = claim := hpar 7 (by norm_num)
  have a8 : σ (.n v% "out") = out := hpar 8 (by norm_num)
  have a9 : σ (.n v% "iota") = iota := hpar 9 (by norm_num)
  clear hpar
  have ho := layS_ok hf
  rw [layerT_sections] at hG ⊢
  have hNS := layer_noStore hf
  have hS3 := not_mem_of_noStoreVia hNS (p := .n v% "cursor@1") (by simp)
  have hS7 := not_mem_of_noStoreVia hNS (p := .n v% "claim") (by simp)
  have hS0 := not_mem_of_noStoreVia hNS (p := .n v% "sp@1") (by simp)
  have hS804 := not_mem_of_noStoreVia hNS (p := .n (layOff first + v% "last_rec")) (by simp)
  have hS805 := not_mem_of_noStoreVia hNS (p := .n (layOff first + v% "last_fs")) (by simp)
  have hS806 := not_mem_of_noStoreVia hNS (p := .n (layOff first + v% "last_cursor")) (by simp)
  obtain ⟨hRe, hRw, hRt, hRtop, hRf, hRfl⟩ := layer_residOk hf
  -- the claim's record
  have hcr0 := hcr
  obtain ⟨hmuL, hptL, hval, hkap, hmus, ⟨pp, hpp, hppR⟩, lp, lanes, hlp, hlanesR, hwts⟩ := hcr
  have hcw' : ∀ k < 22, LoadHolds rd claim k (cw.getD k 0) := fun k hk ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hcw k (by omega)
  have elp : cw.getD 3 0 = lp := loadHolds_unique (hcw' 3 (by norm_num)) hlp
  -- the stream
  obtain ⟨hxP, hxL, hxT⟩ := LayerData.xs_split hpl hpm hlm hxs
  -- the sections' equations
  have gA : ∀ s ∈ secA1 first ++ secA2 first, GoodS rd (layerSt first) w σ s := fun s hs ↦
    hG s (by rcases List.mem_append.mp hs with h | h <;> simp [h])
  have gPt : ∀ s ∈ pointT (layOff first), GoodS rd (layerSt first) w σ s :=
    fun s hs ↦ hG s (by simp [hs])
  have gR : ∀ s ∈ rmfeBlockT (layOff first + v% "s"), GoodS rd (layerSt first) w σ s :=
    fun s hs ↦ hG s (by simp [hs])
  have gH : ∀ s ∈ hornerS first, GoodS rd (layerSt first) w σ s := fun s hs ↦ hG s (by simp [hs])
  have gP : ∀ s ∈ packSetupT (layOff first) first, GoodS rd (layerSt first) w σ s :=
    fun s hs ↦ hG s (by simp [hs])
  have gL : ∀ s ∈ lastT (layOff first), GoodS rd (layerSt first) w σ s :=
    fun s hs ↦ hG s (by simp [hs])
  have gLR : ∀ s ∈ layerLocalT first, GoodS rd (layerSt first) w σ s :=
    fun s hs ↦ hG s (by simp [hs])
  have gT : ∀ s ∈ tReadsT (layOff first) (locOff first), GoodS rd (layerSt first) w σ s :=
    fun s hs ↦ hG s (by simp [hs])
  have gE : ∀ s ∈ eqfS (layOff first) (locOff first), GoodS rd (layerSt first) w σ s :=
    fun s hs ↦ hG s (by simp [hs])
  have gW : ∀ s ∈ weightT first (layOff first) (locOff first), GoodS rd (layerSt first) w σ s :=
    fun s hs ↦ hG s (by simp [hs])
  have gTl : ∀ s ∈ tailT (layOff first) (locOff first) (tW first) (tV first) (zeroV first),
      GoodS rd (layerSt first) w σ s := fun s hs ↦ hG s (by simp [hs])
  -- the product and `s`
  obtain ⟨hprodE, h828, -, hrun0, hz0, HA⟩ := layerA_complete (C := C) hf hσ gA
    (hS3 · ·) (hS7 · ·) (hS0 · ·) (T := D.S) (by rw [a0]; exact ptrAt_of_reads hsp)
    (w0 := D.w0) (fun h1 ↦ by rw [a1, a2]; exact hD.w0_cells h1) (c := D.c) hmuL
    (by rw [a7]; exact hval) (by rw [a7]; exact hkap) (fun i hi ↦ by rw [a7]; exact hmus i hi)
    hpl (by rw [a3]; exact hxP) (by rw [a9]; exact hD.proj)
  -- the point
  have HPt : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList C rd σ (pointT (layOff first)) next kret :=
    fun hn ↦ point_complete (C := C) hf hσ gPt hn
  have e834 : σ (.n (layOff first + v% "s")) = D.sv first := by
    rw [(pointT_holds (HPt (next := True) (kret := fun _ ↦ True) trivial)).1, ← h828]
    rfl
  -- the instance weights
  obtain ⟨-, hv690⟩ := rmfe_vals ho hσ gR
  rw [show layOff first + v% "s" + 81 = layOff first + v% "kappa_out" by omega, e834] at hv690
  have HR : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList C rd σ (rmfeBlockT (layOff first + v% "s")) next kret :=
    fun hn ↦ rmfe_complete (C := C) ho hσ gR
    (fun i hi ↦ by
      rw [a8, e834, ← outW_mu]
      exact kk_readsAt_getD hout (by simp [LayerData.outW, LayerData.next, layerClaim,
        keccakInstanceWeights_length]; omega))
    (by
      rw [a8, e834]
      have := kk_readsAt_getD hout (k := 1) (by simp [LayerData.outW])
      simpa [LayerData.outW, LayerData.next, layerClaim, LayerData.sv] using this) hn
  -- the product at `s`
  have HH : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList C rd σ (hornerS first) next kret :=
    fun hn ↦ horner_complete (C := C) hf hσ gH hn
  have e782 : σ (.n (layOff first + v% "prod_s")) = polyEval D.product (D.sv first) := by
    obtain ⟨hl47, -⟩ := prodTab_facts first hf
    have := (hornerT_holds (cs := D.product) hpl (fun k hk ↦ by
      rw [← hprodE]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (show k < (prodTab first).length by omega), Option.map_some,
        Option.getD_some]) (HH (next := True) (kret := fun _ ↦ True) trivial)).1
    rwa [e834, show layOff first + v% "prod_s~0" + 91 = layOff first + v% "prod_s" by omega] at this
  -- the pack rounds' setup
  have g785 : σ (.n (layOff first + v% "rounds")) = w (layOff first + v% "rounds") :=
    gP (.atom (.hint (.alloc (.n (layOff first + v% "rounds")) 33))) (by simp [packSetupT])
  have g784 : σ (.n (layOff first + v% "points")) = w (layOff first + v% "points") :=
    gP (.atom (.hint (.allocDyn (.n (layOff first + v% "points")) (.n v% "y_g"))))
      (by simp [packSetupT])
  have g786 : σ (.n (layOff first + v% "s_addr")) = w (layOff first + v% "s_addr") :=
    gP (addrT (layOff first + v% "s_addr") (vRun (layOff first + v% "s_run") 13)) (by simp [packSetupT])
  have hk0 : D.recK 0 = 0 := by simp [LayerData.recK]
  have hst0 : ReadsAt rd (rp 0) (cellsList (D.stS first)) := by
    have := hrp 0 (by omega)
    rwa [hk0, LayerData.run_zero] at this
  have hA : (Atom.frameAddr (.n (layOff first + v% "s_addr")) (vRun (layOff first + v% "s_run") 13)).Holds rd σ :=
    frameAddr_of_stateAt (by simp) (by rw [g786, hrp0]; exact stateAt_of_readsAt hst0)
      (runOf_cells hrun0)
  have hrec0 : RoundRec rd (σ (.n (layOff first + v% "rounds"))) 0 (σ (.n (layOff first + v% "s_addr")))
      (σ (.n v% "cursor@1") * gen ^ 47) (σ (.n (layOff first + v% "prod_s"))) := by
    have := LayerData.recWords_rec hrec (j := 0) (by norm_num) (by omega)
    rw [g785, g786, hrp0, a3, e782]
    simpa [LayerData.RecAt, hk0, LayerData.run_zero, LayerData.recCur] using this
  obtain ⟨e783, e792, HP⟩ := packSetup_complete (C := C) gP (hS7 _ _)
    (pp := cw.getD 2 0) (by rw [a7]; exact hcw' 2 (by norm_num)) hA hrec0
    (by rw [a5]; exact one_add_gen_pow_isInK _)
    (fun hne ↦ by rw [a5, g785, g784]; exact hloop (by rwa [a5] at hne))
    (by rw [a6]; exact one_add_gen_pow_isInK _)
    (fun hne ↦ by rw [a5, a6, g785, g784]; exact hrem (by rwa [a6] at hne))
  -- the last record
  have hkm : D.recK (D.y / 8 + D.y % 8) = D.y := by unfold LayerData.recK; split <;> omega
  have hrecm := LayerData.recWords_rec hrec (j := D.y / 8 + D.y % 8) (by omega) (by omega)
  unfold LayerData.RecAt at hrecm
  rw [hkm, LayerData.run_full hpm] at hrecm
  have hcur : D.recCur cur (D.y / 8 + D.y % 8) = cur * gen ^ (47 + 2 * D.y) := by
    simp [LayerData.recCur, hkm]
  rw [hcur] at hrecm
  obtain ⟨e804, e805, e806, e807, HL⟩ := last_complete (C := C) hf hσ gL
    (hS804 · ·) (by rw [e792, g785, a5, a6, mul_assoc, ← pow_add]; exact hrecm)
  have g808 : σ (.n (layOff first + v% "local_point")) = w (layOff first + v% "local_point") :=
    gL (.atom (.hint (.alloc (.n (layOff first + v% "local_point")) 11))) (by unfold lastT; simp)
  -- the position rounds
  have hpe' : (D.pack first).2 = ⟨(D.pack first).2.state, []⟩ := by
    rw [← LayerData.run_full hpm]; exact LayerData.run_pend _
  have hstL : ReadsAt rd (rp (D.y / 8 + D.y % 8)) (cellsList (D.pack first).2.state) := by
    have := hrp (D.y / 8 + D.y % 8) le_rfl
    rwa [hkm, LayerData.run_full hpm] at this
  have hptrL : PtrAt rd (σ (.n (layOff first + v% "last_fs"))) (D.pack first).2.state := by
    rw [e805]; exact ptrAt_of_reads hstL
  have hpA : AllAtoms (loc0Pre first) := fun s hs ↦ by
    interval_cases first <;> exact allAtoms_of_all (ss := loc0Pre _) rfl s hs
  have gpre : ∀ s ∈ loc0Pre first, GoodS rd (layerSt first) w σ s := fun s hs ↦ gLR s (by
    unfold layerLocalT localRoundsT
    exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨0, by simp, rfl⟩, by simp [localRoundT, hs]⟩)
  have hstOk : StLoadOk rd σ (.n (layOff first + v% "last_fs")) (layOff first + v% "local_cap") := by
    have one : ∀ {d : V} {j : ℕ}, j < 5 →
        Good rd (layerSt first) w σ (.load d (.n (layOff first + v% "last_fs")) (8 + j)) →
        LoadHolds rd (σ (.n (layOff first + v% "last_fs"))) (8 + j) (σ d) := fun hj g ↦ by
      rw [load_val g (hS805 _ _) (hptrL _ hj)]; exact hptrL _ hj
    have gp := gpre
    simp only [loc0Pre, stLoadT, List.cons_append, List.nil_append, List.forall_mem_cons, GoodS] at gp
    obtain ⟨q0, q1, q2, q3, q4, -⟩ := gp
    intro j hj
    interval_cases j
    · exact one (j := 0) (by norm_num) q0
    · exact one (j := 1) (by norm_num) q1
    · exact one (j := 2) (by norm_num) q2
    · exact one (j := 3) (by norm_num) q3
    · exact one (j := 4) (by norm_num) q4
  have hcapL : CapV σ (vRun (layOff first + v% "local_cap") 5) (D.pack first).2.state :=
    stLoadT_capOf hstOk hptrL.ptrOf
  have hpad : first = 1 → PadRunOk σ (padV 1) := fun h1 ↦ by
    subst h1
    have gp := fun s hs ↦ gpre s (List.mem_append_right (stLoadT _ _) (by simpa using hs))
    simpa [padRunT, PadRunOk, GoodS, Good] using gp
  have hz : σ (.n (zeroV first)) = 0 := by
    interval_cases first
    · exact hz0 rfl
    · exact (hpad rfl).2.1
  have hpre0 : ∀ x, Stmt.atom x ∈ loc0Pre first → x.Holds rd σ := by
    refine ((holdsList_atoms (C := C) hpA True (fun _ ↦ True)).1 ?_).1
    rw [loc0Pre, holdsList_append]
    refine (holds_stLoadT _ _ _ _).2 ⟨hstOk, ?_⟩
    split
    · exact (holds_padRunT _ _ _).2 ⟨hpad ‹_›, trivial⟩
    · trivial
  have hxL' : ReadsAt rd (σ (.n (layOff first + v% "last_cursor")))
      (D.localMsgs.flatMap fun m ↦ [m.1, m.2.1, m.2.2]) := by rw [e806]; exact hxL
  obtain ⟨hvR, hpeR, hrunR, HLR⟩ := localRounds_complete (C := C)
    (S := layerSt first) (w := w) (cur := .n (layOff first + v% "last_cursor"))
    (loc := .n (layOff first + v% "local_point")) (vIn := .n (layOff first + v% "last_value")) (pre0 := loc0Pre first)
    (cap0 := vRun (layOff first + v% "local_cap") 5) (z := zeroV first) (a0 := layOff first + v% "round")
    (c0 := locOff first + val% «keccak_layer__L0» "round_run[0]") (by unfold layOff locOff; omega) hpA (hS806 · ·) hz
        hcapL 11 D.localMsgs hlm
    (by norm_num) gLR hxL'
  have eLoc : localRunF D.localMsgs (σ (.n (layOff first + v% "last_value")))
      ⟨(D.pack first).2.state, []⟩ = D.loc first := by
    rw [e807, ← hpe']
    rfl
  rw [eLoc] at hvR hpeR hrunR HLR
  have hlrc : lrC (layOff first + v% "round") (locOff first + val% «keccak_layer__L0» "round_run[0]") (11 - 1) = locOff
      first + val% «keccak_layer__L0» "round_run[10]" := by
    unfold lrC lrA
    split <;> omega
  rw [hlrc] at hvR hrunR
  -- `t`
  have hT : ∀ k < 3, LoadHolds rd (σ (.n (layOff first + v% "last_cursor"))) (33 + k)
      ([D.t.1, D.t.2.1, D.t.2.2].getD k 0) := by
    intro k hk
    rw [e806, ← loadHolds_mul_gen_pow, mul_assoc, ← pow_add]
    exact kk_readsAt_getD hxT (by simp; omega)
  obtain ⟨et0, et1, et2, HT⟩ := tReads_complete (C := C) gT (hS806 · ·)
    (by simpa using hT 0 (by norm_num)) (by simpa using hT 1 (by norm_num))
    (by simpa using hT 2 (by norm_num))
  -- the lane weights of the local point
  have hlocL : (D.locPt first).length = 11 := by
    rw [LayerData.locPt, LayerData.loc, layerLocal, localRunF_length, hlm]
  have hlocσ : ReadsAt rd (σ (.n (layOff first + v% "local_point"))) (D.locPt first) := by
    rw [g808]; exact hloc
  have HE : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList C rd σ (eqfS (layOff first) (locOff first)) next kret :=
    fun hn ↦ eqf_complete hf hσ gE (not_mem_of_noneIn hRe) hlocL hlocσ hn
  obtain ⟨⟨rs, hrsL, hrs, hent⟩, -⟩ := eqfT_holds (C := C) (rd := rd) (σ := σ)
    (pt := .n (layOff first + v% "local_point")) (off := 6) (n := 5) (count := 25)
        (b := locOff first + val% «keccak_layer__L0» "lane_w")
    (by norm_num) (by norm_num) (by decide) (by decide)
    (HE (next := True) (kret := fun _ ↦ True) trivial)
  have hrs6 : rs = (D.locPt first).drop 6 := by
    apply List.ext_getElem (by simp [hrsL, hlocL])
    intro k h1 h2
    rw [List.getElem_drop]
    exact loadHolds_unique (hrs k h1) (hlocσ (6 + k) (by omega))
  have hfw : ∀ i < 25, σ (.n (laneW (locOff first) i)) = eqAt ((D.locPt first).drop 6) i := by
    intro i hi
    rw [← hrs6]
    exact hent i hi
  -- the weights
  have hll : lanes.length = if first = 1 then keccakOutputWords else 25 := by
    by_cases h1 : first = 1
    · simp only [h1, decide_true, ↓reduceIte] at hwts ⊢; exact hwts.1
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte] at hwts ⊢; exact hwts.1
  obtain ⟨locC, hlc⟩ : ∃ locC : List E, first = 0 → locC.length = 11 ∧
      ReadsAt rd (cw.getD 4 0) locC := by
    rcases (by omega : first = 0 ∨ first = 1) with h0 | h1
    · subst h0
      simp only [show ¬ (0 = 1) by decide, decide_false, Bool.false_eq_true, ↓reduceIte] at hwts
      obtain ⟨-, lc, fl, loc, h4, hl, hr, -⟩ := hwts
      refine ⟨loc, fun _ ↦ ⟨hl, ?_⟩⟩
      rw [loadHolds_unique (hcw' 4 (by norm_num)) h4]
      exact hr
    · exact ⟨[], fun h ↦ by omega⟩
  have HW : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList C rd σ (weightT first (layOff first) (locOff first)) next kret :=
    fun hn ↦ weight_complete hf hσ gW (not_mem_of_noneIn hRw) (by rw [a7]; exact hcw) hcwl
      hll (by rw [elp]; exact hlanesR) hlocL hlocσ hlc hn
  have hWk : WeightOk first (layOff first) (locOff first) := by
    interval_cases first
    · exact weightOk_zero _ _
    · exact weightOk_one _ _
  obtain ⟨hwv, -⟩ := hWk C rd σ D.c D.y (D.locPt first) True
    (fun _ ↦ True) (by rw [a7]; exact hcr0) hlocL hlocσ hfw (HW trivial)
  -- the tail
  have gTP : ∀ s ∈ tailPre (layOff first) (locOff first) (tW first) (tV first) (zeroV first),
      GoodS rd (layerSt first) w σ s := fun s hs ↦ gTl s (by
    rw [tailT_split]; exact List.mem_append_left _ hs)
  have gT0 := fun s hs ↦ gT s (List.mem_append_left _ (List.mem_append_left _ hs))
  have gT1 := fun s hs ↦ gT s (List.mem_append_left _ (List.mem_append_right _ hs))
  have gT2 := fun s hs ↦ gT s (List.mem_append_right _ hs)
  have v0 := (fsPack_vals_of_good (by simp) (fun s hs ↦ gT0 s (List.mem_cons_of_mem _ hs))).1
  have v1 := (fsPack_vals_of_good (by simp) (fun s hs ↦ gT1 s (List.mem_cons_of_mem _ hs))).1
  have v2 := (fsPack_vals_of_good (by simp) (fun s hs ↦ gT2 s (List.mem_cons_of_mem _ hs))).1
  have l0 := fsPack_cells_limb2 (by simp) (fun s hs ↦ gT0 s (List.mem_cons_of_mem _ hs))
  have l1 := fsPack_cells_limb2 (by simp) (fun s hs ↦ gT1 s (List.mem_cons_of_mem _ hs))
  have l2 := fsPack_cells_limb2 (by simp) (fun s hs ↦ gT2 s (List.mem_cons_of_mem _ hs))
  have hcl : ∀ k ∈ layTCells, (σ (.n (locOff first + k))).limb 2 = 0 := by
    simp only [layTCells, List.mem_cons, List.not_mem_nil, or_false]
    rintro k (rfl | rfl | rfl | rfl | rfl | rfl)
    · simpa [Nat.add_assoc] using l0.1
    · simpa [Nat.add_assoc] using l0.2
    · simpa [Nat.add_assoc] using l1.1
    · simpa [Nat.add_assoc] using l1.2
    · simpa [Nat.add_assoc] using l2.1
    · simpa [Nat.add_assoc] using l2.2
  have hcapT : CapV σ (vRun (locOff first + val% «keccak_layer__L0» "round_cap[10]") 5) (D.loc first).2.state := by
    have := (runOf_vRun hrunR).2.2
    rwa [show locOff first + val% «keccak_layer__L0» "round_run[10]" + 8 = locOff first + val% «keccak_layer__L0»
        "round_cap[10]" by omega] at this
  have hfin : σ (.n (tV first)) * (σ (.n (layOff first + v% "kappa_out")) *
      σ (.n (locOff first + val% «keccak_layer__L0» "t[0]")) +
      (σ (.n (layOff first + v% "kappa_out")) + σ (.n (locOff first + val% «keccak_layer__L0» "t[1]"))) *
        σ (.n (locOff first + val% «keccak_layer__L0» "t[2]"))) =
            σ (.n (locOff first + val% «keccak_layer__L0» "local_value")) := by
    rw [show locOff first + val% «keccak_layer__L0» "round_run[10]" + 23 = locOff first + val% «keccak_layer__L0»
        "local_value" by omega] at hvR
    rw [show tV first = weightVal first (locOff first) from rfl, hwv, hv690, et0, et1, et2, ← hvR]
    exact hD.final
  obtain ⟨-, -, HTl⟩ := layer_tail_complete (C := C) hf hσ gTP
    (not_mem_of_noneIn hRt) (not_mem_of_noneIn hRtop _ (by simp))
    (fun i hi ↦ not_mem_of_noneIn (hRf i hi))
    (fun i hi ↦ List.contains_iff_mem.mp (hRfl i hi)) v0 v1 v2 hcl hz hcapT hlocL hlocσ hfw hfin
  have eTail : tailSq (locOff first) σ (D.loc first).2.state = D.beta first := by
    rw [tailSq, sq3, et0, et1, et2, LayerData.beta, layerBeta]
    show _ = ((D.loc first).2.absorbAll _ dsObserve).squeeze
    rw [Fs.eq_of_pend hpeR]
  rw [eTail] at HTl
  have g29 : σ (.n (tW first + 25)) = w (tW first + 25) :=
    gTP (.atom (.hint (.alloc (.n (tW first + 25)) 25))) (by simp [tailPre, tailA1, tailP2])
  have gfl : σ (.n (topV (tW first + 13) + 3)) = w (topV (tW first + 13) + 3) :=
    gTP (.atom (.hint (.alloc (.n (topV (tW first + 13) + 3)) 7))) (by
      simp [tailPre, tailA1, tailTop])
  have ho' : ∀ k < 6, LoadHolds rd (σ (.n v% "out")) k
      ((D.outW first (w (layOff first + v% "points")) (w (tW first + 25)) (w (layOff first + v% "local_point"))
        (w (topV (tW first + 13) + 3))).getD k 0) :=
    fun k hk ↦ by rw [a8]; exact kk_readsAt_getD hout (by simp [LayerData.outW]; omega)
  -- the sections in turn
  -- the values
  have e1734 : σ (.n (locOff first + val% «keccak_layer__L0» "claim_lanes")) = cw.getD 3 0 := by
    have g := gW (.atom (.load (.n (locOff first + val% «keccak_layer__L0» "claim_lanes")) (.n v% "claim") 3))
      (by unfold weightT; split <;> simp)
    exact load_val (w := w) g (by interval_cases first <;> decide +kernel)
      (by rw [a7]; exact hcw' 3 (by norm_num))
  have e1735 : first = 0 → σ (.n (locOff first + val% «keccak_layer__L0» "claim_local")) = cw.getD 4 0 := by
    intro h0
    subst h0
    have g := gW (.atom (.load (.n (locOff 0 + val% «keccak_layer__L0» "claim_local")) (.n v% "claim") 4))
      (by unfold weightT; simp)
    exact load_val (w := w) g (by decide +kernel) (by rw [a7]; exact hcw' 4 (by norm_num))
  refine ⟨⟨e783, by rw [e804, e792, g785, a5, a6], e805, e806, e1734, e1735⟩, ?_⟩
  rw [← List.append_assoc, holdsList_append]
  refine HA ?_
  rw [holdsList_append]; refine HPt ?_
  rw [holdsList_append]; refine HR ?_
  rw [holdsList_append]; refine HH ?_
  rw [holdsList_append]; refine HP ?_
  rw [holdsList_append]; refine HL ?_
  rw [holdsList_append]; refine HLR hpre0 hlocσ ?_
  rw [holdsList_append]; refine HT ?_
  rw [holdsList_append]; refine HE ?_
  rw [holdsList_append]; refine HW ?_
  refine HTl rfl (stateAt_of_readsAt hB) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have := ho' 0 (by norm_num)
    simpa [LayerData.outW, LayerData.next, layerClaim, LayerData.beta, et0, et1, et2] using this
  · have := ho' 2 (by norm_num)
    simpa [LayerData.outW, g784] using this
  · have := ho' 4 (by norm_num)
    simpa [LayerData.outW, g808] using this
  · have := ho' 3 (by norm_num)
    simpa [LayerData.outW, g29] using this
  · rw [g29]; exact hlan
  · have := ho' 5 (by norm_num)
    simpa [LayerData.outW, gfl] using this
  · rw [gfl]; exact hfl
  · show _ = _
    rw [e806, LayerData.rets, mul_assoc, ← pow_add]

end
end LeanVM.Guest.B1.VerifySub
