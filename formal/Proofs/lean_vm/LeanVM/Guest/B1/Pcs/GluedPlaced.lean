/-
  LeanVM.Guest.B1.Pcs.GluedPlaced

  `pcs_glued` complete, placed: a node of its five callees, popping nothing, exact at every node,
  within its frame, its buffers and its callees' words.
-/

module

public import LeanVM.Guest.B1.Pcs.GluedLeaves
public import LeanVM.Guest.Budget.BoundedR
public import LeanVM.Guest.B1.VerifySub.DeployedRuns
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Whir.Vanish
import LeanVM.Core.Value.Bits
import LeanVM.Core.StmtsAppend
import LeanVM.KernelRfl

/-!
# `pcs_glued`, placed

`pcs_glued(lv, ls, pts, pts1, acc)` at a level that leaves `m + 6` variables and has `Q` queries:
the honest memory is a layout holding the level's glued cells, its four shape cells, its queries'
positions and folds, its out-of-domain point, the closing point's coordinates `x` and each plus
one, and the four cells of `acc`, the two it writes with the values `GluedOut` states.

* `gluedPre`, `glued_is`: the body, a template the kernel checks;
* `gluedVal`: the honest valuation, the range checks' witnesses read from the memory;
* `gluedKids`: its five callees in call order, each on the caller's words and the function's own
  three buffers (`gluedOwn`: the inverses, the row and the out-of-domain chain);
* **`pcs_glued_placedMQ`**: the function is complete placed by a node whose callees are the leaves
  `gluedKidShps m Q`, popping nothing, exact at every node, within `gluedWords m Q`.

The folds are a function `fo` of the positions: `level_residual`'s completeness is stated so
(`LrAtD`), and the verifier reads one leaf a distinct position.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Budget
open LeanVM.Protocol
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Whir
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (eqPrefixW eqChain_length eqc_kid_completeB regionL_cons_iff)
open LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ}

/-! ## The body -/

/-- `pcs_glued`'s body before its `ret`: the level's glued cells and counts, its three buffers,
the counts' range checks, the five callees, and the two cells of `acc` it writes. -/
def gluedPre : List Stmt :=
  [osLd 5 0 5, osLd 6 0 6, osLd 7 0 7, osLd 8 0 8, osLd 9 0 9,
    osLd 10 1 8, osLd 11 1 9, osLd 12 1 1, osLd 13 1 2,
    .atom (.hint (.alloc (.n 14) 27)), .atom (.hint (.alloc (.n 15) 27)),
    .atom (.hint (.alloc (.n 16) 28)),
    osCst 17 (word (2 ^ 20) 0), .atom (.rangeCheck (.n 10) (.n 18) (.n 19) (.n 20) (.n 17)),
    osCst 21 (word (2 ^ 26) 0), .atom (.rangeCheck (.n 11) (.n 22) (.n 23) (.n 24) (.n 21)),
    osCst 25 (word (2 ^ 63) 0), .atom (.rangeCheck (.n 12) (.n 26) (.n 27) (.n 28) (.n 25)),
    osCst 29 (word (2 ^ 7) 0), .atom (.rangeCheck (.n 13) (.n 30) (.n 31) (.n 32) (.n 29)),
    .dispatch (.n 10) vanishInvsNames [.n 14] [.n 33],
    .call fn_idx% «pcs_basis_row» [.n 2, .n 15, .n 14, .n 8, .n 11] [.n 34, .n 35, .n 36],
    .dispatch (.n 10) lrNames [.n 5, .n 15, .n 7, .n 12, .n 13] [.n 37, .n 38],
    .dispatch (.n 10) slowNames [.n 5, .n 2, .n 6, .n 36, .n 12, .n 13] [.n 39],
    .call fn_idx% «eq_prefix_chain» [.n 16, .n 6, .n 9, .n 3, .n 11] [],
    osLd 40 4 0, osMul 41 34 37, osAdd 42 40 41, osAdd 43 42 39, osMul 44 16 11, osLd 45 44 0,
    osAdd 46 43 45, osLd 46 4 2, osLd 47 4 1, osMul 48 8 35, osMul 49 48 38, osAdd 50 47 49,
    osLd 50 4 3]

/-- **`pcs_glued` is its template.** -/
theorem glued_is : FnIs fn_idx% «pcs_glued» (osParams 5) (gluedPre ⧺ [.ret []]) :=
  ⟨_, find% «pcs_glued», rfl, by kernel_rfl⟩

/-- The frames `pcs_glued` sets up: the three dispatches' callees by the selector's exponent. -/
theorem gluedPre_calls (σ : Val) : flatCalls gluedPre σ =
    [⟨vanishInvsNames.getD (logG (σ (.n 10))) 0, [.n 14], [.n 33], true⟩,
      ⟨fn_idx% «pcs_basis_row», [.n 2, .n 15, .n 14, .n 8, .n 11], [.n 34, .n 35, .n 36], true⟩,
      ⟨lrNames.getD (logG (σ (.n 10))) 0, [.n 5, .n 15, .n 7, .n 12, .n 13], [.n 37, .n 38],
        true⟩,
      ⟨slowNames.getD (logG (σ (.n 10))) 0, [.n 5, .n 2, .n 6, .n 36, .n 12, .n 13], [.n 39],
        true⟩,
      ⟨fn_idx% «eq_prefix_chain», [.n 16, .n 6, .n 9, .n 3, .n 11], [], true⟩] := rfl

/-! ## The honest values -/

/-- The row `pcs_basis_row` writes on the coordinates `x`. -/
noncomputable def rowW (m : ℕ) (x : List E) : List E :=
  (List.range (m + 6)).map (dZN (lrVo (m + 6)) (m + 6) fun t ↦ x.getD t 0)

/-- **`pcs_glued`'s own buffers**: the inverses, the row and the out-of-domain chain. -/
noncomputable abbrev gluedOwn (m : ℕ) (lam : E) (ood x : List E) : List (List E) :=
  [vanishW (m + 6), rowW m x, eqPrefixW lam ood (x.map (1 + ·))]

/-- **`pcs_glued`'s honest valuation**, its buffers from `g^b`: the range checks' witnesses `rc`,
the scale's product `S`, the coordinates' product `P`, the two chains `h1`, `h2`, the slow sum
`sv` and the out-of-domain chain's end `oc`. -/
noncomputable def gluedVal (lvE lsE ptsE pts1E accE queriesE oodE : ℕ) (lam lamInv scale : E)
    (m Q b : ℕ) (rc : List E) (S P h1 h2 sv oc a0 a1 : E) : Val := fun v ↦
  [ofK (addressOfIndex lvE), ofK (addressOfIndex lsE), ofK (addressOfIndex ptsE),
    ofK (addressOfIndex pts1E), ofK (addressOfIndex accE),
    ofK (addressOfIndex queriesE), lam, lamInv, scale, ofK (addressOfIndex oodE),
    gen ^ m, gen ^ (m + 6), gen ^ (Q / resBatch), gen ^ (Q % resBatch),
    ofK (addressOfIndex b), ofK (addressOfIndex (b + 27)), ofK (addressOfIndex (b + 27 + 27)),
    word (2 ^ 20) 0, rc.getD 0 0, rc.getD 1 0, rc.getD 2 0,
    word (2 ^ 26) 0, rc.getD 3 0, rc.getD 4 0, rc.getD 5 0,
    word (2 ^ 63) 0, rc.getD 6 0, rc.getD 7 0, rc.getD 8 0,
    word (2 ^ 7) 0, rc.getD 9 0, rc.getD 10 0, rc.getD 11 0,
    0, S, P, zeroOf P, h1, h2, sv,
    a0, S * h1, a0 + S * h1, a0 + S * h1 + sv, ofK (addressOfIndex (b + 27 + 27 + (m + 6))), oc,
    a0 + S * h1 + sv + oc, a1, scale * P, scale * P * h2, a1 + scale * P * h2].getD v.idx 0

/-- **`pcs_glued`'s callees**, in call order, its buffers from `g^b`. -/
noncomputable abbrev gluedKids (m Q : ℕ) (Lin : Layout) (b queriesE ptsE pts1E oodE : ℕ)
    (lam lamInv scale : E) (ood x : List E) (p : ℕ → E) (fo : E → E) : List Kid :=
  [⟨vanishInvsNames.getD m 0, true, [ofK (addressOfIndex b)],
      bufL b [27, 27, 28] (gluedOwn m lam ood x) ++ Lin, Returns [0]⟩,
    ⟨fn_idx% «pcs_basis_row», true,
      [ofK (addressOfIndex ptsE), ofK (addressOfIndex (b + 27)), ofK (addressOfIndex b), scale,
        gen ^ (m + 6)],
      bufL b [27, 27, 28] (gluedOwn m lam ood x) ++ Lin,
      Returns [scale * ∏ t ∈ Finset.range (m + 6),
          (x.getD t 0 * word (vanishInv (lrVo (m + 6) + t)) 0),
        ∏ t ∈ Finset.range (m + 6), x.getD t 0,
        zeroOf (∏ t ∈ Finset.range (m + 6), x.getD t 0)]⟩,
    ⟨lrNames.getD m 0, true,
      [ofK (addressOfIndex queriesE), ofK (addressOfIndex (b + 27)), lamInv,
        gen ^ (Q / resBatch), gen ^ (Q % resBatch)],
      bufL b [27, 27, 28] (gluedOwn m lam ood x) ++ Lin,
      Returns [(lrRet Q (m + 6) (dZN (lrVo (m + 6)) (m + 6) fun t ↦ x.getD t 0) p fo lamInv).1,
        (lrRet Q (m + 6) (dZN (lrVo (m + 6)) (m + 6) fun t ↦ x.getD t 0) p fo lamInv).2]⟩,
    ⟨slowNames.getD m 0, true,
      [ofK (addressOfIndex queriesE), ofK (addressOfIndex ptsE), lam,
        zeroOf (∏ t ∈ Finset.range (m + 6), x.getD t 0), gen ^ (Q / resBatch),
        gen ^ (Q % resBatch)],
      Lin,
      Returns [slowVal Q (m + 6) (lrVo (m + 6)) p (fun t ↦ x.getD t 0) lam
        (zeroOf (∏ t ∈ Finset.range (m + 6), x.getD t 0))]⟩,
    ⟨fn_idx% «eq_prefix_chain», true,
      [ofK (addressOfIndex (b + 27 + 27)), lam, ofK (addressOfIndex oodE),
        ofK (addressOfIndex pts1E), gen ^ (m + 6)],
      (b + 27 + 27, eqPrefixW lam ood (x.map (1 + ·))) :: Lin, Returns []⟩]

/-! ## The shape and the words -/

/-- **`pcs_glued`'s callees as leaves**, at a level of `m + 6` variables and `Q` queries: what
`Budget.gluedShp` lists, by this module's lists of names. -/
def gluedKidShps (m Q : ℕ) : List Shp :=
  [.leaf (vanishInvsNames.getD m 0) [],
    .leaf fn_idx% «pcs_basis_row» [(4, m + 6)],
    .leaf (lrNames.getD m 0) [(3, Q / resBatch), (4, Q % resBatch)],
    .leaf (slowNames.getD m 0) [(4, Q / resBatch), (5, Q % resBatch)],
    .leaf fn_idx% «eq_prefix_chain» []]

/-- The leaves and loops whose words `pcs_glued`'s count reads: each must have a bound. -/
def gluedLeaves (m Q : ℕ) : List Shp :=
  [.leaf (vanishInvsNames.getD m 0) [],
    .loop fn_idx% «pcs_basis_row_loop0» 0 (m + 6), .leaf fn_idx% «is_zero» [],
    .loop fn_idx% «pcs_basis_row_loop1» 0 (m + 6),
    .leaf (lrNames.getD m 0) [(3, Q / resBatch), (4, Q % resBatch)],
    .leaf (lrsNames.getD m 0) [(5, Q / resBatch), (6, Q % resBatch)],
    .leaf fn_idx% «eq_prefix_chain» []]

/-- **`pcs_glued`'s words**: its frame, its three buffers, and its callees': the vanishing
inverses' leaf, `pcs_basis_row`'s exact words, `level_residual`'s leaf, `pcs_residual_slow`'s
frame with the leaf of the slow sum it calls, and the chain's leaf. -/
noncomputable def gluedWords (m Q : ℕ) : ℕ :=
  Deployed.fs fn_idx% «pcs_glued» + 82 +
    (shpW (.leaf (vanishInvsNames.getD m 0) []) + (basisRowWords (m + 6) +
      (shpW (.leaf (lrNames.getD m 0) [(3, Q / resBatch), (4, Q % resBatch)]) +
        (Deployed.fs (slowNames.getD m 0) +
            shpW (.leaf (lrsNames.getD m 0) [(5, Q / resBatch), (6, Q % resBatch)]) +
          shpW (.leaf fn_idx% «eq_prefix_chain» [])))))

/-! ## Small facts -/

theorem regionL_inl {L L' : Layout} {i : ℕ} (h : RegionL L i) : RegionL (L ++ L') i :=
  let ⟨q, hq, h⟩ := h
  ⟨q, List.mem_append_left _ hq, h⟩

theorem regionL_inr {L L' : Layout} {i : ℕ} (h : RegionL L' i) : RegionL (L ++ L') i :=
  let ⟨q, hq, h⟩ := h
  ⟨q, List.mem_append_right _ hq, h⟩

theorem getD_map_lt {α : Type} (f : α → E) (l : List α) (a : α) {k : ℕ} (hk : k < l.length) :
    (l.map f).getD k 0 = f (l.getD k a) := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hk), List.getElem_map,
    List.getD_eq_getElem _ _ hk]

/-- **A callee complete placed, by a tree that is its leaf in the caller's shape.** -/
theorem _root_.LeanVM.Guest.B1.CompleteAtDTB.leafR {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ}
    {f : FnId} {Lin : Layout} {args : List E} {Out : List E → Layout → Prop} {T : Tree → Prop}
    {B : ℕ} (h : CompleteAtDTB fs cert κ f Lin args Out T B) (es : List (ℕ × ℕ))
    (ha : ∀ q ∈ es, args.getD q.1 0 = ofK (addressOfIndex q.2)) :
    CompleteAtDTBR fs cert κ f Lin args Out (fun _ ↦ (Shp.leaf f es).Holds coreProgram) B :=
  h.toR.monoNV fun _ _ _ hn hv _ ↦ by
    rw [Shp.Holds]
    exact ⟨hn, ArgsAt.of_valid hv ha⟩

/-! ## The placed lemma -/

/-- **`pcs_glued` is complete, placed**, at a level that leaves `m + 6` variables and has `Q`
queries, `m < 21`, `resBatch ≤ Q < 2^9`: on a layout holding the level's glued cells (the pointer
to its queries, `λ`, its inverse, the scale `λ² λ^Q` and the pointer to its out-of-domain point),
its counts' cells, the queries' positions and folds, the out-of-domain point, the closing point's
coordinates `x`, each plus one, and the four cells of `acc`, the function's tree is a node of the
leaves `gluedKidShps m Q`, pops nothing and is exact at every node, within `gluedWords m Q`. The
folds are a function `fo` of the positions. -/
theorem pcs_glued_placedMQ (hR : B1.VerifySub.DeployedRuns cert) {m Q : ℕ} (hm : m < 21) (hQ8 : resBatch ≤ Q)
    (hQ9 : Q < 2 ^ 9)
    (d : LevelData) (i : ℕ) (x : List E) {lamInv scale : E}
    (hli : d.lam ≠ 0 → lamInv = d.lam⁻¹)
    (hs : scale = d.lam * d.lam * d.lam ^ d.queries.length)
    (hzl : d.oodPoint.length = m + 6) (hql : d.queries.length = Q)
    (hfl : (d.folds i).length = d.queries.length) (hxl : x.length = m + 6) {fo : E → E}
    (hfo : ∀ k < Q, (d.folds i).getD k 0 = fo (eOfNat (d.queries.getD k 0)))
    {Lin : Layout} {lvE lsE ptsE pts1E accE queriesE oodE : ℕ} {a0 a1 : E}
    (hlv : (lvE + lvQueries, [ofK (addressOfIndex queriesE), d.lam, lamInv, scale,
      ofK (addressOfIndex oodE)]) ∈ Lin)
    (hlsq : (lsE + lsQb, [gen ^ (Q / resBatch), gen ^ (Q % resBatch)]) ∈ Lin)
    (hlsm : (lsE + lsMusel, [gen ^ m, gen ^ (m + 6)]) ∈ Lin)
    (hq : (queriesE, d.queries.map eOfNat) ∈ Lin) (hf : (queriesE + qFold, d.folds i) ∈ Lin)
    (hood : (oodE, d.oodPoint) ∈ Lin) (hpts : (ptsE, x) ∈ Lin)
    (hpts1 : (pts1E, x.map (1 + ·)) ∈ Lin)
    (hacc : (accE, [a0, a1,
      a0 + d.lam * eqEval d.oodPoint x +
        d.lam * d.lam * inducedWeight (m + 6) d.queries (powers d.lam d.queries.length) x,
      a1 + d.lam * d.lam * d.batched i * x.prod]) ∈ Lin)
    (hW : ∀ s ∈ gluedLeaves m Q, (s.eval true wcertOf Deployed.fs).isSome = true) :
    CompleteAtDTBR Deployed.fs cert 16 fn_idx% «pcs_glued» Lin
      [ofK (addressOfIndex lvE), ofK (addressOfIndex lsE), ofK (addressOfIndex ptsE),
        ofK (addressOfIndex pts1E), ofK (addressOfIndex accE)] (Returns [])
      (fun rd t ↦ (FlatShape coreProgram fn_idx% «pcs_glued»
          (Shp.HoldsL coreProgram (gluedKidShps m Q)) t ∧
        SameStreams (t.pops coreProgram rd) []) ∧ t.Every (ExactAt coreProgram rd))
      (gluedWords m Q) := by
  obtain ⟨fn, hf', hps, hb⟩ := glued_is
  rw [hql] at hs hacc
  subst hs
  have hQ20 : Q ≤ 2 ^ 20 := by omega
  have hQb : Q / resBatch ≤ 63 := by
    have h8 : Q / 8 ≤ 63 := by omega
    exact h8
  have hQr : Q % resBatch ≤ 7 := by
    have h8 : Q % 8 ≤ 7 := by omega
    exact h8
  -- the leaves' bounds
  have hWv := hW (.leaf (vanishInvsNames.getD m 0) []) (by simp [gluedLeaves])
  have hW0 := hW (.loop fn_idx% «pcs_basis_row_loop0» 0 (m + 6)) (by simp [gluedLeaves])
  have hWz := hW (.leaf fn_idx% «is_zero» []) (by simp [gluedLeaves])
  have hW1 := hW (.loop fn_idx% «pcs_basis_row_loop1» 0 (m + 6)) (by simp [gluedLeaves])
  have hWl := hW (.leaf (lrNames.getD m 0) [(3, Q / resBatch), (4, Q % resBatch)])
    (by simp [gluedLeaves])
  have hWs := hW (.leaf (lrsNames.getD m 0) [(5, Q / resBatch), (6, Q % resBatch)])
    (by simp [gluedLeaves])
  have hWe := hW (.leaf fn_idx% «eq_prefix_chain» []) (by simp [gluedLeaves])
  -- lengths
  have hlq : (d.queries.map eOfNat).length = Q := by rw [List.length_map, hql]
  have hlf : (d.folds i).length = Q := hfl.trans hql
  have hl1 : (x.map (1 + ·)).length = m + 6 := by rw [List.length_map, hxl]
  have hlv' : (vanishW (m + 6)).length = m + 6 := by
    rw [vanishW, List.length_map, List.length_range]
  have hlr' : (rowW m x).length = m + 6 := by rw [rowW, List.length_map, List.length_range]
  have hlo : (eqPrefixW d.lam d.oodPoint (x.map (1 + ·))).length = m + 7 := by
    rw [eqChain_length, hzl]
  have hI0 : ∀ t < m + 6, word (vanishInv (lrVo (m + 6) + t)) 0 ≠ 0 :=
    invW_ne (by omega) (vanish_inv (vanish_cols (m + 6) (by omega)))
  -- the buffers' words on a memory holding them
  have hbuf : ∀ (B : ℕ) (rd : Reader),
      MemL rd (bufL B [27, 27, 28] (gluedOwn m d.lam d.oodPoint x)) →
      (∀ t < m + 6, LoadHolds rd (ofK (addressOfIndex B)) t
        (word (vanishInv (lrVo (m + 6) + t)) 0)) ∧
      (∀ t < m + 6, LoadHolds rd (ofK (addressOfIndex (B + 27))) t
        (dZN (lrVo (m + 6)) (m + 6) (fun t ↦ x.getD t 0) t)) ∧
      ∀ j ≤ m + 6, LoadHolds rd (ofK (addressOfIndex (B + 27 + 27))) j
        (prefixProd d.lam d.oodPoint (x.map (1 + ·)) j) := fun B rd hB ↦
    ⟨fun t ht ↦ load_of_memL hB (mem_bufL_head _ _ _ _ _) (by rw [hlv']; exact ht)
        (getD_map_range _ ht),
      fun t ht ↦ load_of_memL hB (mem_bufL_tail (mem_bufL_head _ _ _ _ _))
        (by rw [hlr']; exact ht) (getD_map_range _ ht),
      fun j hj ↦ load_of_memL hB (mem_bufL_tail (mem_bufL_tail (mem_bufL_head _ _ _ _ _)))
        (by rw [hlo]; omega) (getD_map_range _ (by rw [hzl]; omega))⟩
  -- the caller's words on a memory holding them
  have hpos : ∀ rd, MemL rd Lin → ∀ k < Q,
      LoadHolds rd (ofK (addressOfIndex queriesE)) k (eOfNat (d.queries.getD k 0)) :=
    fun rd hL k hk ↦ load_of_memL hL hq (by rw [hlq]; exact hk)
      (getD_map_lt _ _ 0 (by rw [hql]; exact hk))
  have hxs : ∀ rd, MemL rd Lin → ∀ t < m + 6,
      LoadHolds rd (ofK (addressOfIndex ptsE)) t (x.getD t 0) :=
    fun rd hL t ht ↦ load_of_memL hL hpts (by rw [hxl]; exact ht) rfl
  have hrq : ∀ t < Q, RegionL Lin (queriesE + t) := fun t ht ↦
    regionL_entry hq (by omega) (by rw [hlq]; omega)
  have hrp : ∀ t < m + 6, RegionL Lin (ptsE + t) := fun t ht ↦
    regionL_entry hpts (by omega) (by rw [hxl]; omega)
  refine ((Digest.completeAt_selDTBRK (fs := Deployed.fs) (cert := cert) hf' (by decide +kernel)
    16 Lin
    [ofK (addressOfIndex lvE), ofK (addressOfIndex lsE), ofK (addressOfIndex ptsE),
      ofK (addressOfIndex pts1E), ofK (addressOfIndex accE)] [] (pre := gluedPre) (vs := [])
    rfl rfl [27, 27, 28] (fun _ ↦ gluedOwn m d.lam d.oodPoint x)
    (fun _ ↦ .cons (by rw [hlv']; omega) (.cons (by rw [hlr']; omega)
      (.cons (by rw [hlo]; omega) .nil)))
    (fun fp ↦ gluedKids m Q Lin (fp + Deployed.fs fn_idx% «pcs_glued») queriesE ptsE pts1E oodE
      d.lam lamInv (d.lam * d.lam * d.lam ^ Q) d.oodPoint x
      (fun k ↦ eOfNat (d.queries.getD k 0)) fo)
    (fun _ _ ↦ True)
    (fun _ ↦ [(Shp.leaf (vanishInvsNames.getD m 0) []).Holds coreProgram,
      (Shp.leaf fn_idx% «pcs_basis_row» [(4, m + 6)]).Holds coreProgram,
      (Shp.leaf (lrNames.getD m 0) [(3, Q / resBatch), (4, Q % resBatch)]).Holds coreProgram,
      (Shp.leaf (slowNames.getD m 0) [(4, Q / resBatch), (5, Q % resBatch)]).Holds coreProgram,
      (Shp.leaf fn_idx% «eq_prefix_chain» []).Holds coreProgram])
    [shpW (.leaf (vanishInvsNames.getD m 0) []), basisRowWords (m + 6),
      shpW (.leaf (lrNames.getD m 0) [(3, Q / resBatch), (4, Q % resBatch)]),
      Deployed.fs (slowNames.getD m 0) +
        shpW (.leaf (lrsNames.getD m 0) [(5, Q / resBatch), (6, Q % resBatch)]),
      shpW (.leaf fn_idx% «eq_prefix_chain» [])]
    (shpW (.leaf (vanishInvsNames.getD m 0) []) + (basisRowWords (m + 6) +
      (shpW (.leaf (lrNames.getD m 0) [(3, Q / resBatch), (4, Q % resBatch)]) +
        (Deployed.fs (slowNames.getD m 0) +
            shpW (.leaf (lrsNames.getD m 0) [(5, Q / resBatch), (6, Q % resBatch)]) +
          shpW (.leaf fn_idx% «eq_prefix_chain» [])))))
    (fun fp ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, trivial⟩)
    (fun _ ↦ by simp [kidsBoundL]) (fun _ _ ↦ le_rfl)
    (fun fp k hk _ j hj ↦ ?_) (fun fp rd hB hLin k hk ↦ ?_)
    (fun fp outs ho rd hlow hB hLin hKF ↦ ?_)).mono ?_ (fun _ _ h ↦ h)).monoNV
      fun rd t rets hn hv hT ↦
        ⟨⟨?_, SameStreams.of_eq (pops_nil_of_noWitness glued_noWit hv hn rd)⟩,
          every_exact_of_ok glued_exactOk hv hn⟩
  · -- the vanishing inverses
    exact (vanishInvs_placed hm 16 (List.mem_append_left _ (mem_bufL_head _ _ _ _ _))
      hWv).leafR [] fun q hq' ↦ absurd hq' List.not_mem_nil
  · -- the row
    exact (basisRow_placed (mu := m + 6) (X := fun t ↦ x.getD t 0)
      (I := fun t ↦ word (vanishInv (lrVo (m + 6) + t)) 0) (by omega) (by omega) 16 hI0
      (fun rd hL ↦ ⟨hxs rd (Main.memL_append.mp hL).2, (hbuf _ rd (Main.memL_append.mp hL).1).1,
        (hbuf _ rd (Main.memL_append.mp hL).1).2.1⟩) hW0 hWz hW1).leafR [(4, m + 6)]
      fun q hq' ↦ by
        rw [List.mem_singleton.mp hq']
        exact gen_pow_eq_ofK _
  · -- the queries' chains
    exact (levelResidual_placed hm hQ8 hQ20 16 (fun t ht ↦ regionL_inr (hrq t ht))
      (fun t ht ↦ regionL_inr (regionL_entry hf (by omega) (by rw [hlf]; omega)))
      (fun t ht ↦ regionL_inl (regionL_entry (mem_bufL_tail (mem_bufL_head _ _ _ _ _))
        (by omega) (by rw [hlr']; omega)))
      (fun rd _ hL ↦ ⟨hpos rd (Main.memL_append.mp hL).2,
        fun k hk ↦ load_of_memL_add (Main.memL_append.mp hL).2 hf (by rw [hlf]; exact hk)
          (hfo k hk),
        (hbuf _ rd (Main.memL_append.mp hL).1).2.1⟩) hWl).leafR
      [(3, Q / resBatch), (4, Q % resBatch)] fun q hq' ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl
        exacts [gen_pow_eq_ofK _, gen_pow_eq_ofK _]
  · -- the slow sum
    exact (residualSlow_placed hR hm hQ8 hQ20 (by norm_num) (zeroOf_01 _) hrq hrp
      (fun rd _ hL ↦ ⟨hpos rd hL, hxs rd hL⟩) hWs).leafR
      [(4, Q / resBatch), (5, Q % resBatch)] fun q hq' ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl
        exacts [gen_pow_eq_ofK _, gen_pow_eq_ofK _]
  · -- the out-of-domain chain
    exact (eqc_kid_completeB 16 (by norm_num) (by rw [hzl]; omega) (by rw [hl1, hzl])
      (by rw [hzl]) (fun rd _ hL ↦ ⟨hL _ hood, hL _ hpts1⟩)
      (fun j hj ↦ hj.elim (fun h ↦ regionL_entry hood h.1 h.2)
        fun h ↦ regionL_entry hpts1 h.1 (by rw [hl1, ← hzl]; exact h.2))
      (fun rd t args rets hn hv hb' ↦ leaf_words_le hWe hn hv hb'
        fun q hq' ↦ absurd hq' List.not_mem_nil)).toDTB.leafR [] fun q hq' ↦
        absurd hq' List.not_mem_nil
  · -- the callees read the caller's words and the buffers
    simp only [gluedKids, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact regionL_of_append hj
    · exact regionL_of_append hj
    · exact regionL_of_append hj
    · exact Or.inl hj
    · rcases regionL_cons_iff hj with h | h
      · exact Or.inr (regionL_entry
          (mem_bufL_tail (mem_bufL_tail (mem_bufL_head _ _ _ _ _))) h.1 h.2)
      · exact Or.inl h
  · simp only [gluedKids, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact Main.memL_append.mpr ⟨hB, hLin⟩
    · exact Main.memL_append.mpr ⟨hB, hLin⟩
    · exact Main.memL_append.mpr ⟨hB, hLin⟩
    · exact hLin
    · intro q hq'
      rcases List.mem_cons.mp hq' with rfl | hq'
      · exact hB _ (mem_bufL_tail (mem_bufL_tail (mem_bufL_head _ _ _ _ _)))
      · exact hLin q hq'
  · -- the valuation
    obtain ⟨hinv, hrow, hoc⟩ := hbuf _ rd hB
    -- the four range checks
    obtain ⟨y1, t1, u1, c1, d1, f1⟩ := low_rangeChecked hlow (show m ≤ 20 by omega)
      (by norm_num)
    obtain ⟨y2, t2, u2, c2, d2, f2⟩ := low_rangeChecked hlow (show m + 6 ≤ 26 by omega)
      (by norm_num)
    obtain ⟨y3, t3, u3, c3, d3, f3⟩ := low_rangeChecked hlow hQb (by norm_num)
    obtain ⟨y4, t4, u4, c4, d4, f4⟩ := low_rangeChecked hlow hQr (by norm_num)
    -- the two cells written
    obtain ⟨e2, e3⟩ := glued_values hm d i hli hql hfl hzl hxl a0 a1
    rw [← lrRet_eq_resAllN (fo := fo) (Fold := fun k ↦ (d.folds i).getD k 0)
      (p := fun k ↦ eOfNat (d.queries.getD k 0)) hfo] at e2 e3
    have hA2 := load_of_memL hLin hacc (k := 2) (by simp) e2
    have hA3 := load_of_memL hLin hacc (k := 3) (by simp) e3
    match outs, ho with
    | [o0, o1, o2, o3, o4], ⟨h0, h1, h2, h3, h4, _⟩ =>
    let σ : Val := gluedVal lvE lsE ptsE pts1E accE queriesE oodE d.lam lamInv
      (d.lam * d.lam * d.lam ^ Q) m Q (fp + Deployed.fs fn_idx% «pcs_glued»)
      [y1, t1, u1, y2, t2, u2, y3, t3, u3, y4, t4, u4]
      (d.lam * d.lam * d.lam ^ Q * ∏ t ∈ Finset.range (m + 6),
        (x.getD t 0 * word (vanishInv (lrVo (m + 6) + t)) 0))
      (∏ t ∈ Finset.range (m + 6), x.getD t 0)
      (lrRet Q (m + 6) (dZN (lrVo (m + 6)) (m + 6) fun t ↦ x.getD t 0)
        (fun k ↦ eOfNat (d.queries.getD k 0)) fo lamInv).1
      (lrRet Q (m + 6) (dZN (lrVo (m + 6)) (m + 6) fun t ↦ x.getD t 0)
        (fun k ↦ eOfNat (d.queries.getD k 0)) fo lamInv).2
      (slowVal Q (m + 6) (lrVo (m + 6)) (fun k ↦ eOfNat (d.queries.getD k 0))
        (fun t ↦ x.getD t 0) d.lam (zeroOf (∏ t ∈ Finset.range (m + 6), x.getD t 0)))
      (prefixProd d.lam d.oodPoint (x.map (1 + ·)) (m + 6)) a0 a1
    have hlog : logG (σ (.n 10)) = m := logG_gen_pow (by omega)
    have hcalls : flatCalls gluedPre σ =
        [⟨vanishInvsNames.getD m 0, [.n 14], [.n 33], true⟩,
          ⟨fn_idx% «pcs_basis_row», [.n 2, .n 15, .n 14, .n 8, .n 11], [.n 34, .n 35, .n 36],
            true⟩,
          ⟨lrNames.getD m 0, [.n 5, .n 15, .n 7, .n 12, .n 13], [.n 37, .n 38], true⟩,
          ⟨slowNames.getD m 0, [.n 5, .n 2, .n 6, .n 36, .n 12, .n 13], [.n 39], true⟩,
          ⟨fn_idx% «eq_prefix_chain», [.n 16, .n 6, .n 9, .n 3, .n 11], [], true⟩] := by
      rw [gluedPre_calls, hlog]
    have hcm : CallsMatch σ (flatCalls gluedPre σ)
        (gluedKids m Q Lin (fp + Deployed.fs fn_idx% «pcs_glued») queriesE ptsE pts1E oodE d.lam
          lamInv (d.lam * d.lam * d.lam ^ Q) d.oodPoint x (fun k ↦ eOfNat (d.queries.getD k 0))
          fo) [o0, o1, o2, o3, o4] := by
      rw [hcalls]
      exact ⟨rfl, rfl, fun _ ↦ ⟨rfl, (h0 rfl).1.symm⟩, rfl, rfl, fun _ ↦ ⟨rfl, (h1 rfl).1.symm⟩,
        rfl, rfl, fun _ ↦ ⟨rfl, (h2 rfl).1.symm⟩, rfl, rfl, fun _ ↦ ⟨rfl, (h3 rfl).1.symm⟩,
        rfl, rfl, fun _ ↦ ⟨rfl, (h4 rfl).1.symm⟩, trivial⟩
    -- the callees' relations, from their trees
    obtain ⟨R, Dacc, Dk, b', N', hkf⟩ := hKF σ hcm
    rw [hcalls] at hkf
    have hvan : coreProgram.Rel rd (vanishInvsNames.getD m 0) [σ (.n 14)] [σ (.n 33)] :=
      kidsFromInT_rel hkf ⟨vanishInvsNames.getD m 0, [.n 14], [.n 33], true⟩ (by simp) rfl
    have hbr : coreProgram.Rel rd fn_idx% «pcs_basis_row»
        [σ (.n 2), σ (.n 15), σ (.n 14), σ (.n 8), σ (.n 11)] [σ (.n 34), σ (.n 35), σ (.n 36)] :=
      kidsFromInT_rel hkf ⟨fn_idx% «pcs_basis_row», [.n 2, .n 15, .n 14, .n 8, .n 11],
        [.n 34, .n 35, .n 36], true⟩ (by simp) rfl
    have hlr : coreProgram.Rel rd (lrNames.getD m 0)
        [σ (.n 5), σ (.n 15), σ (.n 7), σ (.n 12), σ (.n 13)] [σ (.n 37), σ (.n 38)] :=
      kidsFromInT_rel hkf ⟨lrNames.getD m 0, [.n 5, .n 15, .n 7, .n 12, .n 13],
        [.n 37, .n 38], true⟩ (by simp) rfl
    have hsl : coreProgram.Rel rd (slowNames.getD m 0)
        [σ (.n 5), σ (.n 2), σ (.n 6), σ (.n 36), σ (.n 12), σ (.n 13)] [σ (.n 39)] :=
      kidsFromInT_rel hkf ⟨slowNames.getD m 0, [.n 5, .n 2, .n 6, .n 36, .n 12, .n 13],
        [.n 39], true⟩ (by simp) rfl
    have hep : coreProgram.Rel rd fn_idx% «eq_prefix_chain»
        [σ (.n 16), σ (.n 6), σ (.n 9), σ (.n 3), σ (.n 11)] [] :=
      kidsFromInT_rel hkf ⟨fn_idx% «eq_prefix_chain», [.n 16, .n 6, .n 9, .n 3, .n 11], [],
        true⟩ (by simp) rfl
    refine ⟨σ, by rw [hps]; rfl, ?_, ?_, rfl, rfl, hcm, fun q hq' ↦ ?_, trivial⟩
    · rw [hb]
      refine walk_flat _ _ _ rfl (dispOk_of_dispatches fun y fs a r hmem ↦ ?_)
      have h3 : y = .n 10 ∧ (fs = vanishInvsNames ∨ fs = lrNames ∨ fs = slowNames) := by
        simp [gluedPre, osLd, osCst, osMul, osAdd] at hmem
        rcases hmem with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp
      obtain ⟨rfl, rfl | rfl | rfl⟩ := h3 <;> exact ⟨m, hm, by omega, gen_pow_eq_ofK m⟩
    · rw [hb]
      refine (holdsList_flat_ret gluedPre rfl _ _).mpr ⟨?_, rfl⟩
      simp only [gluedPre, allOk_cons, allOk_nil, and_true, true_and, StmtOk, Atom.Holds,
        osMul, osLd, osAdd, osCst, List.map_cons, List.map_nil]
      refine ⟨load_of_memL_add hLin hlv (k := 0) (by simp) rfl,
        load_of_memL_add hLin hlv (k := 1) (by simp) rfl,
        load_of_memL_add hLin hlv (k := 2) (by simp) rfl,
        load_of_memL_add hLin hlv (k := 3) (by simp) rfl,
        load_of_memL_add hLin hlv (k := 4) (by simp) rfl,
        load_of_memL_add hLin hlsm (k := 0) (by simp) rfl,
        load_of_memL_add hLin hlsm (k := 1) (by simp) rfl,
        load_of_memL_add hLin hlsq (k := 0) (by simp) rfl,
        load_of_memL_add hLin hlsq (k := 1) (by simp) rfl,
        rfl, ⟨c1, (word_two_pow (a := 20) (by decide)).trans d1, f1⟩,
        rfl, ⟨c2, (word_two_pow (a := 26) (by decide)).trans d2, f2⟩,
        rfl, ⟨c3, (word_two_pow (a := 63) (by decide)).trans d3, f3⟩,
        rfl, ⟨c4, (word_two_pow (a := 7) (by decide)).trans d4, f4⟩,
        ⟨m, hm, gen_pow_eq_ofK m, List.getD_eq_getElem vanishInvsNames 0 hm ▸ hvan⟩, hbr,
        ⟨m, hm, gen_pow_eq_ofK m, List.getD_eq_getElem lrNames 0 hm ▸ hlr⟩,
        ⟨m, hm, gen_pow_eq_ofK m, List.getD_eq_getElem slowNames 0 hm ▸ hsl⟩, hep,
        load_of_memL hLin hacc (k := 0) (by simp) rfl, rfl, rfl, rfl,
        (ofK_addr_mul_gen_pow _ _).symm, load_ptr_add.mpr (hoc (m + 6) le_rfl), rfl, hA2,
        load_of_memL hLin hacc (k := 1) (by simp) rfl, rfl, rfl, rfl, hA3⟩
    · rw [flatMap_loadsEv _ _ rfl, show gluedPre.filterMap Stmt.loadS =
        [(.n 0, 5), (.n 0, 6), (.n 0, 7), (.n 0, 8), (.n 0, 9), (.n 1, 8), (.n 1, 9), (.n 1, 1),
          (.n 1, 2), (.n 4, 0), (.n 44, 0), (.n 4, 2), (.n 4, 1), (.n 4, 3)] from rfl] at hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      have rlv : ∀ k < 5, RegionL Lin (lvE + (lvQueries + k)) := fun k hk ↦
        regionL_entry hlv (by omega)
          (by show lvE + (lvQueries + k) < lvE + lvQueries + 5; omega)
      have rlm : ∀ k < 2, RegionL Lin (lsE + (lsMusel + k)) := fun k hk ↦
        regionL_entry hlsm (by omega) (by show lsE + (lsMusel + k) < lsE + lsMusel + 2; omega)
      have rlq : ∀ k < 2, RegionL Lin (lsE + (lsQb + k)) := fun k hk ↦
        regionL_entry hlsq (by omega) (by show lsE + (lsQb + k) < lsE + lsQb + 2; omega)
      have rac : ∀ k < 4, RegionL Lin (accE + k) := fun k hk ↦
        regionL_entry hacc (by omega) (by show accE + k < accE + 4; omega)
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl
      · exact ⟨_, Main.addr_ofK lvE _, Or.inl (rlv 0 (by omega))⟩
      · exact ⟨_, Main.addr_ofK lvE _, Or.inl (rlv 1 (by omega))⟩
      · exact ⟨_, Main.addr_ofK lvE _, Or.inl (rlv 2 (by omega))⟩
      · exact ⟨_, Main.addr_ofK lvE _, Or.inl (rlv 3 (by omega))⟩
      · exact ⟨_, Main.addr_ofK lvE _, Or.inl (rlv 4 (by omega))⟩
      · exact ⟨_, Main.addr_ofK lsE _, Or.inl (rlm 0 (by omega))⟩
      · exact ⟨_, Main.addr_ofK lsE _, Or.inl (rlm 1 (by omega))⟩
      · exact ⟨_, Main.addr_ofK lsE _, Or.inl (rlq 0 (by omega))⟩
      · exact ⟨_, Main.addr_ofK lsE _, Or.inl (rlq 1 (by omega))⟩
      · exact ⟨_, Main.addr_ofK accE _, Or.inl (rac 0 (by omega))⟩
      · exact ⟨_, Main.addr_ofK _ 0, Or.inr (regionL_entry
          (mem_bufL_tail (mem_bufL_tail (mem_bufL_head _ _ _ _ _))) (by omega)
          (by rw [hlo]; omega))⟩
      · exact ⟨_, Main.addr_ofK accE _, Or.inl (rac 2 (by omega))⟩
      · exact ⟨_, Main.addr_ofK accE _, Or.inl (rac 1 (by omega))⟩
      · exact ⟨_, Main.addr_ofK accE _, Or.inl (rac 3 (by omega))⟩
  · -- the words
    simp only [gluedWords, List.sum_cons, List.sum_nil]
    omega
  · -- the shape
    have hk : Shp.HoldsL coreProgram (gluedKidShps m Q) =
        [(Shp.leaf (vanishInvsNames.getD m 0) []).Holds coreProgram,
          (Shp.leaf fn_idx% «pcs_basis_row» [(4, m + 6)]).Holds coreProgram,
          (Shp.leaf (lrNames.getD m 0) [(3, Q / resBatch), (4, Q % resBatch)]).Holds coreProgram,
          (Shp.leaf (slowNames.getD m 0) [(4, Q / resBatch), (5, Q % resBatch)]).Holds
            coreProgram,
          (Shp.leaf fn_idx% «eq_prefix_chain» []).Holds coreProgram] := by
      simp only [gluedKidShps, Shp.HoldsL]
    rw [hk]
    exact flatShape_of_nodeHonest hT

end
end LeanVM.Guest.B1.Pcs
