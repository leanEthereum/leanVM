/-
  Guest.Functions.KeccakGkr.LayerCHon

  A layer's honest run: the transcript it reads, the pack rounds' records, the next claim's
  record, and the returns.
-/

module

public import Guest.Functions.KeccakGkr.PackLoop
import Guest.Functions.KeccakGkr.PackChain
import Mathlib.Data.List.GetD

/-!
# A layer's honest run

`LayerData`: the sponge's state the layer starts from, the waiting word, the claim, and the
transcript (the product, the pack rounds' and the position rounds' messages, `t`). From them, on
the run `verifyKeccakLayer` makes (`layerSq`, `layerPack`, `layerLocal`, `layerBeta`,
`layerClaim`):

* `run k`: the first `k` pack rounds (`packRunF`); `recWords cur ptr`: the round records' buffer,
  field `f` of record `j` at `11 f + j` (a pointer to the state, the cursor, the claim), record `j`
  the state after `8j` rounds for `j ≤ ⌊y/8⌋` (the eight-round loop), then one round a record
  (the remainder loop) (`recK`), its pointer `ptr j` the address of a run of that state;
* `chs`, `locPt`, `beta`, `next`: the pack challenges, the local point, `β`, the next claim;
* `outW`: the next claim's record (its pointers given); `rets cur tB`: the returns, `tB` the
  address of `β`'s run.

`run_pend`: nothing waits after any number of rounds. `run_add`: more rounds continue the run.
`run_chs`: the challenges so far are a prefix of `chs`.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common.Parameters
open Common
open Common.Transcript

@[expose] public section

/-- **A layer's honest data**: the state the layer starts from, the waiting word, the claim, the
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

/-- The state after `s`. -/
def stS : KeccakState := (layerSq (D.s0 first) D.product D.nonce).2.state

/-- The first `k` pack rounds. -/
def run (k : ℕ) : (E × List E) × Fs :=
  packRunF (D.c.point.take k) (D.packMsgs.take k) (polyEval D.product (D.sv first))
    ⟨D.stS first, []⟩

/-- The rounds record `j` follows: eight a record up to `⌊y/8⌋`, then one. -/
def recK (j : ℕ) : ℕ := if j ≤ D.y / 8 then 8 * j else min (8 * (D.y / 8) + (j - D.y / 8)) D.y

/-- Record `j`'s cursor. -/
def recCur (cur : E) (j : ℕ) : E := cur * gen ^ (48 + 2 * D.recK j)

/-- Field `f` of record `j`: the pointer `ptr j` to its state, the cursor and the claim. -/
def recField (cur : E) (ptr : ℕ → E) (f j : ℕ) : E :=
  if f = 0 then ptr j else if f = 1 then D.recCur cur j else (D.run first (D.recK j)).1.1

/-- The records' buffer. -/
def recWords (cur : E) (ptr : ℕ → E) : List E := (List.range 33).map fun i ↦
  if i % 11 ≤ D.y / 8 + D.y % 8 then D.recField first cur ptr (i / 11) (i % 11) else 0

/-- The pack rounds. -/
def pack : (E × List E) × Fs := layerPack D.c (D.s0 first) D.product D.nonce D.packMsgs

/-- The position rounds. -/
def loc : (List E × E) × Fs := layerLocal D.c (D.s0 first) D.product D.nonce D.packMsgs D.localMsgs

/-- `β` and the sponge after it. -/
def beta : E × Fs := layerBeta D.c (D.s0 first) D.product D.nonce D.packMsgs D.localMsgs D.t

/-- The next claim. -/
def next : KeccakClaim := layerClaim D.c (D.s0 first) D.product D.nonce D.packMsgs D.localMsgs D.t

/-- The pack challenges. -/
def chs : List E := (D.pack first).1.2

/-- The local point. -/
def locPt : List E := (D.loc first).1.1

/-- The words the layer reads. -/
def xs : List E :=
  D.product ++ [D.nonce] ++ D.packMsgs.flatMap (fun m ↦ [m.1, m.2]) ++
    D.localMsgs.flatMap (fun m ↦ [m.1, m.2.1, m.2.2]) ++ [D.t.1, D.t.2.1, D.t.2.2]

/-- The next claim's record, its point, lanes, local point and flips at `pt`, `lp`, `lc`, `fl`. -/
def outW (pt lp lc fl : E) : List E :=
  [(D.next first).value, sumE (D.next first).mu, pt, lp, lc, fl] ++ (D.next first).mu

/-- The returns: the address `tB` of `β`'s run, the cursor past the words read. -/
def rets (cur tB : E) : List E := [tB, cur * gen ^ (48 + 2 * D.y + 36)]

/-- **What a layer's completeness asks of its data**: at `first = 1` the first word's cells
`p0, p1`, the sizes, the claim's projection check at `iota`, the grind and the final check. -/
structure Ok (iota p0 p1 : E) : Prop where
  w0_cells : first = 1 → (p0, p1) = Keccak.scalarCells D.w0 dsObserve
  y_pos : 1 ≤ D.y
  y_le : D.y ≤ 30
  product_len : D.product.length = 47
  pack_len : D.packMsgs.length = D.y
  local_len : D.localMsgs.length = 11
  proj : projectedOf D.c D.product + iota * sumE D.c.mu = D.c.value
  grind : ((D.s0 first).absorbAll D.product dsObserve).GrindOk sGrindBits D.nonce
  final : LayerFinal D.c (D.s0 first) D.product D.nonce D.packMsgs D.localMsgs D.t

end LayerData

/-! ## The run's states -/

theorem packRunF_pend : ∀ (rs : List E) (ms : List (E × E)) (v : E) (s : Fs), s.pend = [] →
    (packRunF rs ms v s).2.pend = []
  | r :: rs, (g1, g2) :: ms, v, s, _ => by
    simp only [packRunF]
    exact packRunF_pend rs ms _ _ rfl
  | [], _, _, _, h => by simp only [packRunF]; exact h
  | _ :: _, [], _, _, h => by simp only [packRunF]; exact h

namespace LayerData

variable {D : LayerData} {first : ℕ}

theorem run_pend (k : ℕ) : (D.run first k).2 = ⟨(D.run first k).2.state, []⟩ := by
  have h := packRunF_pend (D.c.point.take k) (D.packMsgs.take k)
    (polyEval D.product (D.sv first)) ⟨D.stS first, []⟩ rfl
  unfold run at h ⊢
  generalize packRunF _ _ _ _ = q at h ⊢
  cases q with
  | mk a b => cases b; simp_all

theorem run_zero : D.run first 0 = ((polyEval D.product (D.sv first), []), ⟨D.stS first, []⟩) := by
  simp [run, packRunF]

theorem run_full (hpm : D.packMsgs.length = D.y) : D.run first D.y = D.pack first := by
  simp only [run, pack, layerPack, y]
  rw [List.take_of_length_le le_rfl, List.take_of_length_le (by rw [hpm]; rfl)]
  rfl

/-- More rounds after a state with nothing waiting. -/
def cont (s : (E × List E) × Fs) (rs : List E) (ms : List (E × E)) : (E × List E) × Fs :=
  (((packRunF rs ms s.1.1 ⟨s.2.state, []⟩).1.1,
    s.1.2 ++ (packRunF rs ms s.1.1 ⟨s.2.state, []⟩).1.2),
    (packRunF rs ms s.1.1 ⟨s.2.state, []⟩).2)

theorem run_add (hpm : D.packMsgs.length = D.y) {k n : ℕ} (hk : k + n ≤ D.y) :
    D.run first (k + n) = cont (D.run first k) ((D.c.point.drop k).take n)
      ((D.packMsgs.drop k).take n) := by
  have hy : D.y = D.c.point.length := rfl
  have hA : (D.packMsgs.take k).length = (D.c.point.take k).length := by
    simp only [List.length_take]; omega
  have hs := run_pend (D := D) (first := first) k
  unfold run at hs ⊢
  rw [List.take_add, List.take_add, packRunF_append _ _ _ _ _ _ hA]
  unfold cont
  generalize packRunF (D.c.point.take k) (D.packMsgs.take k) _ _ = q at hs ⊢
  obtain ⟨a, st⟩ := q
  cases st with
  | mk S pend =>
    simp only [Fs.mk.injEq, true_and] at hs
    subst hs
    rfl

theorem run_chs_length (hpm : D.packMsgs.length = D.y) {k : ℕ} (hk : k ≤ D.y) :
    (D.run first k).1.2.length = k := by
  have hy : D.y = D.c.point.length := rfl
  exact (packRunF_chs_length _ _ _ _ (by simp only [List.length_take]; omega)).trans
    (by simp only [List.length_take]; omega)

/-- **The challenges so far** are a prefix of the pack challenges. -/
theorem run_chs (hpm : D.packMsgs.length = D.y) {k : ℕ} (hk : k ≤ D.y) {i : ℕ}
    (hi : i < (D.run first k).1.2.length) :
    ∃ h : i < (D.chs first).length, (D.chs first)[i] = (D.run first k).1.2[i] := by
  have hfull := run_full (D := D) (first := first) hpm
  have hy : D.y = D.c.point.length := rfl
  have hA : (D.packMsgs.take k).length = (D.c.point.take k).length := by
    simp only [List.length_take]; omega
  have e : D.chs first = (D.run first k).1.2 ++ (packRunF (D.c.point.drop k) (D.packMsgs.drop k)
      (D.run first k).1.1 (D.run first k).2).1.2 := by
    rw [chs, ← hfull]
    unfold run
    rw [show D.c.point.take D.y = D.c.point.take k ++ D.c.point.drop k by
        rw [List.take_of_length_le (by omega), List.take_append_drop],
      show D.packMsgs.take D.y = D.packMsgs.take k ++ D.packMsgs.drop k by
        rw [List.take_of_length_le (by rw [hpm]), List.take_append_drop],
      packRunF_append _ _ _ _ _ _ hA]
  refine ⟨by rw [e, List.length_append]; omega, ?_⟩
  simp only [e]
  rw [List.getElem_append_left hi]

theorem run_chsD (hpm : D.packMsgs.length = D.y) {k : ℕ} (hk : k ≤ D.y) {i : ℕ} (hi : i < k) :
    (D.chs first).getD i 0 = (D.run first k).1.2.getD i 0 := by
  have hl := run_chs_length (D := D) (first := first) hpm hk
  obtain ⟨h1, h2⟩ := run_chs (D := D) (first := first) hpm hk (i := i) (by omega)
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ (by omega), h2]

theorem chs_length (hpm : D.packMsgs.length = D.y) : (D.chs first).length = D.y := by
  rw [chs, ← run_full hpm]; exact run_chs_length hpm le_rfl

end LayerData

end
end LeanVM.Guest.Functions.VerifySub
