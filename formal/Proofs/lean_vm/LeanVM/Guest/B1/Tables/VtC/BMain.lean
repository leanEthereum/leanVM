/-
  LeanVM.Guest.B1.Tables.VtC.BMain

  **`verify_tables`' bus sides complete**.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.BAll
import LeanVM.Guest.B1.Tables.Vt.EvalsT
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
import LeanVM.Guest.B1.Tables.Vt.AsmTotals
import LeanVM.Guest.B1.Tables.VtC.BGlueGen
import LeanVM.Guest.B1.Selectors.Glue
public import LeanVM.Guest.B1.Tables.Vt.SpecBus
import LeanVM.Guest.B1.Tables.Vt.SpecTotals

/-!
# The bus sides, complete

`vtB_completeA`: under `VtBHypA`, statements `block_index_mle ..< selector_sums[2]` hold.
`vtB_complete`: under `VtBHyp`, every statement of `block_index_mle ..< g_zc_n` holds on the honest
valuation, every load reads inside `vtBufsB`, the framework words and the bytecode's value are the
cursor's, the selectors are the blocks' `blockSel`, and the three bus totals are `vtAcc0/1/2`'s at
the honest words and GKR leaves (as `vt_asm_totals`).
-/

/-!
# `index_mle` is complete

For words `zs` at `zeta`, the valuation `imVal` gives every value of `index_mle__L{n}`'s body
what the body computes: block `t`'s one, word, factor, product, sum and running product
(`imAccV`), and the final copy the last running product. Every statement holds of it, and the
returned word is `indexMle zs` (`index_mle_complete_holds`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- Block `t`'s factor word. -/
def imFac (t : ℕ) : E := word (imFactor t) 0

/-- The running product after block `t`. -/
def imAccV (zs : List E) : ℕ → E
  | 0 => 1 + zs.getD 0 0 * imFac 0
  | t + 1 => imAccV zs t * (1 + zs.getD (t + 1) 0 * imFac (t + 1))

/-- Value `r < 6` of block `t ≥ 1`. -/
def imBlkV (zs : List E) (t r : ℕ) : E :=
  if r = 0 then 1 else if r = 1 then zs.getD t 0 else if r = 2 then imFac t
  else if r = 3 then zs.getD t 0 * imFac t else if r = 4 then 1 + zs.getD t 0 * imFac t
  else imAccV zs t

/-- Value `k` of `index_mle__L{n}` at `zeta`, `zs`. -/
def imVal (n : ℕ) (zeta : E) (zs : List E) (k : ℕ) : E :=
  if k = 0 then zeta
  else if n = 0 then 1
  else if k = 6 * n then imAccV zs (n - 1)
  else if k < 6 then imBlkV zs 0 (k - 1)
  else imBlkV zs (k / 6) (k % 6)

theorem imVal_blk {n : ℕ} (zeta : E) (zs : List E) {t r : ℕ} (ht1 : 1 ≤ t) (htn : t < n)
    (hr : r < 6) : imVal n zeta zs (6 * t + r) = imBlkV zs t r := by
  have h1 : (6 * t + r) / 6 = t := by omega
  have h2 : (6 * t + r) % 6 = r := by omega
  simp only [imVal, show 6 * t + r ≠ 0 by omega, show n ≠ 0 by omega,
    show 6 * t + r ≠ 6 * n by omega, show ¬ 6 * t + r < 6 by omega, ↓reduceIte, h1, h2]

theorem imVal_blk0 {n : ℕ} (zeta : E) (zs : List E) (hn : n ≠ 0) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k < 6) : imVal n zeta zs k = imBlkV zs 0 (k - 1) := by
  simp only [imVal, show k ≠ 0 by omega, hn, show k ≠ 6 * n by omega, hk, ↓reduceIte]

theorem imAccV_eq (zs : List E) : ∀ t < 34, imAccV zs t =
    ((List.range (t + 1)).map fun s ↦ imFactorOf (zs.getD s 0) s).prod
  | 0, _ => by simp [imAccV, imFactorOf, imFac, imFactor_eq (show 0 < 34 by norm_num)]
  | t + 1, ht => by
    rw [imAccV, imAccV_eq zs t (by omega), tb_prod_map_range_succ _ (t + 1), imFactorOf, imFac,
      imFactor_eq ht]

theorem imBlkV_0 (zs : List E) (t : ℕ) : imBlkV zs t 0 = 1 := by simp [imBlkV]
theorem imBlkV_1 (zs : List E) (t : ℕ) : imBlkV zs t 1 = zs.getD t 0 := by simp [imBlkV]
theorem imBlkV_2 (zs : List E) (t : ℕ) : imBlkV zs t 2 = imFac t := by simp [imBlkV]
theorem imBlkV_3 (zs : List E) (t : ℕ) : imBlkV zs t 3 = zs.getD t 0 * imFac t := by
  simp [imBlkV]
theorem imBlkV_4 (zs : List E) (t : ℕ) : imBlkV zs t 4 = 1 + zs.getD t 0 * imFac t := by
  simp [imBlkV]
theorem imBlkV_5 (zs : List E) (t : ℕ) : imBlkV zs t 5 = imAccV zs t := by simp [imBlkV]

/-- The running product's value: after block `t`, at `6t + 5` (`5` for block `0`). -/
theorem imVal_acc {n : ℕ} (zeta : E) (zs : List E) (hn : n ≠ 0) {t : ℕ} (ht : t < n) :
    imVal n zeta zs (6 * t + 5) = imAccV zs t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · rw [imVal_blk0 zeta zs hn (by norm_num) (by norm_num)]
    simp [imBlkV, imAccV]
  · rw [imVal_blk zeta zs ht0 ht (by norm_num), imBlkV_5]

/-- **`index_mle` is complete** at its 34 specializations. -/
theorem index_mle_complete_holds : index_mle_complete_Spec := by
  intro n hn rd args rets h
  match args, rets, h with
  | [zeta], [v], ⟨zs, hzl, hzr, hv⟩ =>
    obtain ⟨fn, hf, hp, hb⟩ := imFound imCheck_all hn
    have hz0 : imVal n zeta zs 0 = zeta := by simp [imVal]
    refine (tb_rel_pre hf hb (imPre_noRet n) [zeta] [v]).mpr ⟨fun x ↦ imVal n zeta zs x.idx,
      by rw [hp]; simp only [List.map_cons, List.map_nil]; exact congrArg (· :: []) hz0, ?_, ?_⟩
    · by_cases h0 : n = 0
      · subst h0
        simp only [imPre, ↓reduceIte, Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true]
        simp [imVal, word_one]
      · simp only [imPre, h0, ↓reduceIte]
        rw [holdsList_append, holdsList_flatten _ (fun b hb ↦ by
          obtain ⟨t, -, rfl⟩ := List.mem_map.mp hb; exact imBlk_noRet t)]
        refine ⟨fun b hb ↦ ?_, ?_⟩
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
          have ht := List.mem_range.mp ht
          have hzt : LoadHolds rd zeta t (zs.getD t 0) := by
            have := hzr t (by omega)
            rwa [← List.getD_eq_getElem _ 0] at this
          rcases Nat.eq_zero_or_pos t with rfl | ht0
          · have e := fun k (hk1 : 1 ≤ k) (hk : k < 6) ↦ imVal_blk0 zeta zs h0 hk1 hk
            simp only [imBlk, ↓reduceIte, Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true]
            rw [e 1 le_rfl (by norm_num), e 2 (by norm_num) (by norm_num),
              e 3 (by norm_num) (by norm_num), e 4 (by norm_num) (by norm_num),
              e 5 (by norm_num) (by norm_num), hz0]
            simp only [Nat.reduceSub, imBlkV_0, imBlkV_1, imBlkV_2, imBlkV_3, imBlkV_4, imFac,
              word_one]
            exact ⟨trivial, hzt, trivial, trivial, trivial⟩
          · have e := fun r (hr : r < 6) ↦ imVal_blk (n := n) zeta zs (t := t) (r := r) ht0 ht hr
            have ep : imVal n zeta zs (6 * t - 1) = imAccV zs (t - 1) := by
              rw [show 6 * t - 1 = 6 * (t - 1) + 5 by omega, imVal_acc zeta zs h0 (by omega)]
            simp only [imBlk, show t ≠ 0 by omega, ↓reduceIte, Stmt.HoldsList, Stmt.Holds,
              Atom.Holds, and_true]
            rw [ep, hz0, show imVal n zeta zs (6 * t) = imBlkV zs t 0 from e 0 (by norm_num),
              e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num), e 4 (by norm_num),
              e 5 (by norm_num)]
            rw [imBlkV_0, imBlkV_1, imBlkV_2, imBlkV_3, imBlkV_4, imBlkV_5, imFac, word_one]
            refine ⟨rfl, hzt, rfl, rfl, rfl, ?_⟩
            obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
            simp [imAccV, imFac]
        · simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true]
          rw [show 6 * n - 1 = 6 * (n - 1) + 5 by omega, imVal_acc zeta zs h0 (by omega)]
          simp [imVal, h0]
    · show [imVal n zeta zs (imRet n)] = [v]
      rw [hv, indexMle_eq_prod, hzl]
      by_cases h0 : n = 0
      · subst h0; simp [imVal, imRet]
      · simp only [imRet, h0, ↓reduceIte, imVal, show 6 * n ≠ 0 by omega]
        rw [imAccV_eq zs (n - 1) (by omega), show n - 1 + 1 = n by omega]
  | [], _, h => simp [IndexMleOut] at h
  | _ :: _ :: _, _, h => simp [IndexMleOut] at h
  | [_], [], h => simp [IndexMleOut] at h
  | [_], _ :: _ :: _, h => simp [IndexMleOut] at h

end
end LeanVM.Guest.B1.Tables

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value
open LeanVM.Guest.B1.Fwd LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd.Complete (blockSel)

@[expose] public section

theorem vtB_flatP : stmtsEqb ((List.range 56).flatMap fun i ↦ vtSelT
    (vtPushSel.getD i default).2.2.1 (vtPushSel.getD i default).1
    (vtPushSel.getD i default).2.2.2.1 (vtPushSel.getD i default).2.2.2.2)
    ((vtAt (pos% «verify_tables» "digits@1")).take 336) = true := by decide +kernel

theorem vtB_flatC : stmtsEqb ((List.range 49).flatMap fun i ↦ vtSelT
    (vtCountSel.getD i default).2.2.1 (vtCountSel.getD i default).1
    (vtCountSel.getD i default).2.2.2.1 (vtCountSel.getD i default).2.2.2.2)
    ((vtAt (pos% «verify_tables» "digits@57")).take 293) = true := by decide +kernel

theorem vtB_index_stmts :
    stmtsEqb [.dispatch (.n (val% «verify_tables» "kappa_g@1")) vtImNames [.n (val% «verify_tables» "zeta")] [.n (val% «verify_tables» "coord_val@1")]]
      ((vtAt (pos% «verify_tables» "coord_val@1")).take 1) = true ∧
    stmtsEqb [.dispatch (.n (val% «verify_tables» "kb[1]")) vtImNames [.n (val% «verify_tables» "zeta")] [.n (val% «verify_tables» "coord_val@6")]]
      ((vtAt (pos% «verify_tables» "coord_val@6")).take 1) = true ∧
    stmtsEqb [.dispatch (.n (val% «verify_tables» "kappa_g@2")) vtImNames [.n (val% «verify_tables» "zeta")] [.n (val% «verify_tables» "coord_val@2")]]
      ((vtAt (pos% «verify_tables» "coord_val@2")).take 1) = true := by
  decide +kernel

/-- A slice is a checked block's statements. -/
theorem vtB_tmpl {P : Stmt → Prop} {blk : List Stmt} {pos : ℕ}
    (hc : stmtsEqb blk ((vtPre.drop pos).take blk.length) = true) (h : ∀ s ∈ blk, P s) :
    ∀ s ∈ (vtPre.drop pos).take blk.length, P s := by
  rw [← stmtsEqb_sound hc]; exact h

/-- A slice is a checked block's statements, checked at `vtAt`. -/
theorem vtB_tmplAt {P : Stmt → Prop} {blk : List Stmt} {pos : ℕ}
    (hc : stmtsEqb blk ((vtAt pos).take blk.length) = true) (h : ∀ s ∈ blk, P s) :
    ∀ s ∈ (vtPre.drop pos).take blk.length, P s :=
  vtB_tmpl (vtPre_drop pos ▸ hc) h

/-- Slices in a row. -/
theorem vtB_cover {P : Stmt → Prop} : ∀ (cuts : List ℕ) (a : ℕ),
    (∀ i < cuts.length, ∀ s ∈ (vtPre.drop (a + (cuts.take i).sum)).take (cuts.getD i 0), P s) →
      ∀ s ∈ (vtPre.drop a).take cuts.sum, P s
  | [], _, _ => by simp
  | c :: cuts, a, h => by
    rw [List.sum_cons]
    refine forall_slice_join (a := a) (l1 := c) (l2 := cuts.sum) (by simpa using h 0 (by simp)) ?_
    refine vtB_cover cuts (a + c) fun i hi ↦ ?_
    have := h (i + 1) (by simp; omega)
    simpa [List.take_succ_cons, Nat.add_assoc] using this

/-- **What the bus sides need before the bytecode's value**: `VtBHyp`'s facts but the weights' and
the GKR leaves'. -/
structure VtBHypA (rd : Reader) (wo : ℕ → E) (args : List E) (D : VtBIn) : Prop where
  hl : args.length = 16
  hlow : LowDefB 14 rd
  hml : D.point.length < 33
  hlmμ : D.lm ≤ D.point.length
  h19 : 19 ≤ D.point.length
  h1p : 1 ≤ D.point.length
  /-- The public input's two words. -/
  hpi : (args.getD 2 0, args.getD 3 0) = digestHalves D.pi
  hr : D.rows.length = 6
  hτμ : ∀ t < 6, vtHt D.rows t ≤ D.point.length
  hmu : args.getD 5 0 = gen ^ D.point.length
  hz : ReadsAt rd (args.getD 4 0) D.point
  hxl : D.xs.length = 5
  hcur : ReadsAt rd (args.getD 1 0) (D.xs ++ [D.bv])
  hpool : ∀ i < 5, LoadHolds rd (args.getD 11 0) i (D.xs.getD i 0)
  /-- `idxc_tab` holds the index MLE's factors. -/
  hidxc : ReadsAt rd (args.getD 13 0) vtIdxcW
  /-- `fs0`'s capacity cells, `KECCAK` cells. -/
  hcap : ∀ i < 5, ∃ v, LoadHolds rd (args.getD 0 0) (8 + i) v ∧ v.limb 2 = 0
  /-- The earlier statements' values (`vtS_complete`). -/
  ekb : ∀ i < 8, vtσ rd wo args (.n ((val% «verify_tables» "kb[0]") + i)) = gen ^ ([0,
  D.lm] ++ vtTauList (vtHt D.rows)).getD i 0
  eoP : ∀ x < 60, vtσ rd wo args (.n (vtBoffV x)) =
    gen ^ (stackOffsets (vtSizesP D.lm (vtHt D.rows))).1.getD x 0
  eoC : ∀ x < 49, vtσ rd wo args (.n (vtBoffV (120 + x))) =
    gen ^ (stackOffsets (vtSizesC (vtHt D.rows))).1.getD x 0
  eSh : ∀ t < 6, vtσ rd wo args (.n (vtShLen t)) = gen ^ (D.point.length - vtHt D.rows t)
  e699 : vtσ rd wo args (.n (val% «verify_tables» "zeta1")) = wo (val% «verify_tables» "zeta1")
  eSp : ∀ t < 6, vtσ rd wo args (.n (vtEqV t)) = wo (vtShV t + 11) ∧
    vtσ rd wo args (.n (vtGV t)) = wo (vtShV t + 15)
  /-- The own buffers' words. -/
  hz1 : ReadsAt rd (wo (val% «verify_tables» "zeta1")) (D.point.map (1 + ·))
  hrun : ∀ t < 6, RunTables rd (wo (vtShV t + 11)) (wo (vtShV t + 15))
    (D.point.length - vtHt D.rows t) (D.point.drop (vtHt D.rows t))
    ((D.point.map (1 + ·)).drop (vtHt D.rows t))
    ((gSquaresList.drop (vtHt D.rows t)).take (D.point.length - vtHt D.rows t))
  hidxB : ReadsAt rd (wo (val% «verify_tables» "block_index_mle")) (vtIdxBufW D.point D.lm)
  /-- Each side's blocks fit in the bus cube. -/
  hfitP : ((vtSizesP D.lm (vtHt D.rows)).map (2 ^ ·)).sum ≤ 2 ^ D.point.length
  hfitC : ((vtSizesC (vtHt D.rows)).map (2 ^ ·)).sum ≤ 2 ^ D.point.length
  /-- The offsets' bits and digits at the hinted buffers. -/
  hbitsF : ∀ b < 4, ReadsAt rd (wo (vtFwW b + 6))
    (offBits ((stackOffsets (vtSizesP D.lm (vtHt D.rows))).1.getD b 0))
  hdigP : ∀ i < 56, ReadsAt rd (wo (vtPushSel.getD i default).2.2.1)
    (offDigits ((stackOffsets (vtSizesP D.lm (vtHt D.rows))).1.getD (4 + i) 0)
      (vtHt D.rows (vtPushSel.getD i default).2.2.2.1))
  hdigC : ∀ i < 49, ReadsAt rd (wo (vtCountSel.getD i default).2.2.1)
    (offDigits ((stackOffsets (vtSizesC (vtHt D.rows))).1.getD i 0)
      (vtHt D.rows (vtCountSel.getD i default).2.2.2.1))
  /-- The callees' returns. -/
  hwF : ∀ b < 4, wo (vtFwW b + 10) =
      blockSel (vtSizesP D.lm (vtHt D.rows)) D.point.length b D.point ∧
    wo (vtFwW b + 11) = gen ^ (stackOffsets (vtSizesP D.lm (vtHt D.rows))).1.getD b 0
  hwP : ∀ i < 56, wo (vtSelE (vtPushSel.getD i default).2.2.1 (vtPushSel.getD i default).2.2.2.1) =
      blockSel (vtSizesP D.lm (vtHt D.rows)) D.point.length (4 + i) D.point ∧
    wo (vtSelE (vtPushSel.getD i default).2.2.1 (vtPushSel.getD i default).2.2.2.1 + 1) =
      gen ^ (stackOffsets (vtSizesP D.lm (vtHt D.rows))).1.getD (4 + i) 0
  hwC : ∀ i < 49, wo (vtSelE (vtCountSel.getD i default).2.2.1
      (vtCountSel.getD i default).2.2.2.1) =
      blockSel (vtSizesC (vtHt D.rows)) D.point.length i D.point ∧
    wo (vtSelE (vtCountSel.getD i default).2.2.1 (vtCountSel.getD i default).2.2.2.1 + 1) =
      gen ^ (stackOffsets (vtSizesC (vtHt D.rows))).1.getD i 0
  hwI : wo (val% «verify_tables» "coord_val@1") = indexMle (D.point.take 1) ∧
    wo (val% «verify_tables» "coord_val@6") = indexMle (D.point.take D.lm) ∧
    wo (val% «verify_tables» "coord_val@2") = indexMle (D.point.take 19)

section
variable {rd : Reader} {wo : ℕ → E} {args : List E}

local notation "σv" => vtσ rd wo args

/-- **`index_mle`'s arm, complete**, at the words `point` its argument `z` names. -/
theorem vtB_indexArm (hl : args.length = 16) {x r z : V} {point : List E} {κ : ℕ}
    (hm : Stmt.dispatch x vtImNames [z] [r] ∈ vtPre) (hx : σv x = gen ^ κ)
    (hκ : κ < 34) (hκμ : κ ≤ point.length) (hz : ReadsAt rd (σv z) point)
    (hr : wo r.idx = indexMle (point.take κ)) :
    VSH (coreProgram.Rel rd) rd σv (.dispatch x vtImNames [z] [r]) ∧
      σv r = indexMle (point.take κ) := by
  have er : σv r = indexMle (point.take κ) := by
    rw [vtB_retsM (rd := rd) (w := wo) hl hm r (by simp), hr]
  refine ⟨vshB_dispatch (j := κ) (by simp [vtImNames]; omega) hx ?_, er⟩
  simp only [vtImNames, List.getElem_map, List.getElem_range, List.map_cons, List.map_nil]
  rw [er]
  exact index_mle_complete_holds κ hκ rd _ _
    ⟨point.take κ, by simp; omega, tbReadsAt_take hz κ, rfl⟩

/-- **The public input's line, honestly**: the splits' checks pass, the point's first coordinate is
read, and the public input's block holds the line (`vtInput`). -/
theorem vtB_piLine {D : VtBIn} (hl : args.length = 16) (hpi : (args.getD 2 0, args.getD 3 0) = digestHalves D.pi)
    (hz : ReadsAt rd (args.getD 4 0) D.point) (h1p : 1 ≤ D.point.length) :
    VSH (coreProgram.Rel rd) rd σv (.atom (.assertInK (.n (val% «verify_tables» "lo[0]@1")) (.n (val% «verify_tables» "hi@1")))) ∧
    VSH (coreProgram.Rel rd) rd σv (.atom (.assertInK (.n (val% «verify_tables» "lo[0]@2")) (.n (val% «verify_tables» "hi@2")))) ∧
    VSH (coreProgram.Rel rd) rd σv (.atom (.load (.n (val% «verify_tables» "pi_z")) (.n (val% «verify_tables» "zeta")) 0)) ∧
    [σv (.n (val% «verify_tables» "pi_line[0]")), σv (.n (val% «verify_tables» "pi_line[1]")), σv (.n (val% «verify_tables» "pi_line[2]"))] = vtInput D.pi D.point := by
  have p : ∀ i < (val% «verify_tables» "kb[0]"), σv (.n i) = args.getD i 0 := fun i hi ↦ vt_param hl hi
  have h2 : (digestHalves D.pi).1.limb 2 = 0 ∧ (digestHalves D.pi).2.limb 2 = 0 := by simp [digestHalves]
  have e0 : σv (.n (val% «verify_tables» "pi_0")) = (digestHalves D.pi).1 := by rw [p (val% «verify_tables» "pi_0") (by norm_num)]; exact congrArg Prod.fst hpi
  have e1 : σv (.n (val% «verify_tables» "pi_1")) = (digestHalves D.pi).2 := by rw [p (val% «verify_tables» "pi_1") (by norm_num)]; exact congrArg Prod.snd hpi
  have limb : ∀ (q v d : ℕ), stmtsEqb [.atom (.hint (.limbs (.n v) [.n d]))] ((vtAt q).take 1) = true →
      σv (.n d) = ofK ((σv (.n v)).limb 0) := fun q v d heq ↦ by
    have h := vt_goodAt (rd := rd) (w := wo) hl q _ heq
    simp only [GoodS, fixNe, Good] at h
    simpa [limbAt] using h 0 (by simp)
  have l1 := limb (pos% «verify_tables» "lo[0]@1") (val% «verify_tables» "pi_0") (val% «verify_tables» "lo[0]@1") (by decide +kernel)
  have l2 := limb (pos% «verify_tables» "lo[0]@2") (val% «verify_tables» "pi_1") (val% «verify_tables» "lo[0]@2") (by decide +kernel)
  have u1 : σv (.n (val% «verify_tables» "hi@1")) = ofK ((σv (.n (val% «verify_tables» "pi_0"))).limb 1) := by
    rw [vt_mulAt hl (pos% «verify_tables» "hi@1") (d := (val% «verify_tables» "hi@1")) (x := (val% «verify_tables» "hi@1~0")) (y := (val% «verify_tables» "hi@1~1")) (by decide) (by decide) (by decide +kernel),
      vt_addAt hl (pos% «verify_tables» "hi@1~0") (d := .n (val% «verify_tables» "hi@1~0")) (x := .n (val% «verify_tables» "pi_0")) (y := .n (val% «verify_tables» "lo[0]@1")) (by decide +kernel),
      vt_constAt hl (pos% «verify_tables» "hi@1~1") (d := .n (val% «verify_tables» "hi@1~1")) (e := word 1 0 1) (by decide +kernel), word_y_inv, l1]
    exact split_hi (by rw [e0]; exact h2.1)
  have u2 : σv (.n (val% «verify_tables» "hi@2")) = ofK ((σv (.n (val% «verify_tables» "pi_1"))).limb 1) := by
    rw [vt_mulAt hl (pos% «verify_tables» "hi@2") (d := (val% «verify_tables» "hi@2")) (x := (val% «verify_tables» "hi@2~0")) (y := (val% «verify_tables» "hi@2~1")) (by decide) (by decide) (by decide +kernel),
      vt_addAt hl (pos% «verify_tables» "hi@2~0") (d := .n (val% «verify_tables» "hi@2~0")) (x := .n (val% «verify_tables» "pi_1")) (y := .n (val% «verify_tables» "lo[0]@2")) (by decide +kernel),
      vt_constAt hl (pos% «verify_tables» "hi@2~1") (d := .n (val% «verify_tables» "hi@2~1")) (e := word 1 0 1) (by decide +kernel), word_y_inv, l2]
    exact split_hi (by rw [e1]; exact h2.2)
  have hz0 : LoadHolds rd (σv (.n (val% «verify_tables» "zeta"))) 0 (D.point.headD 0) := by
    rw [p (val% «verify_tables» "zeta") (by norm_num)]
    cases h : D.point with
    | nil => rw [h] at h1p; simp at h1p
    | cons z zs => rw [h] at hz; exact hz 0 (by simp)
  obtain ⟨ez, hload⟩ := vt_readAt hl (pos% «verify_tables» "pi_z") (d := .n (val% «verify_tables» "pi_z")) (p := .n (val% «verify_tables» "zeta")) (off := 0)
    (by decide +kernel) (by decide +kernel) hz0
  refine ⟨?_, ?_, hload, ?_⟩
  · show IsInK _ ∧ IsInK _
    rw [l1, u1]; exact ⟨ofK_isInK _, ofK_isInK _⟩
  · show IsInK _ ∧ IsInK _
    rw [l2, u2]; exact ⟨ofK_isInK _, ofK_isInK _⟩
  have z3 : σv (.n (val% «verify_tables» "pi_line[2]")) = 0 :=
    (vt_constAt hl (pos% «verify_tables» "pi_line[2]") (d := .n (val% «verify_tables» "pi_line[2]")) (e := word 0 0) (by decide +kernel)).trans word_zero
  have a0 : σv (.n (val% «verify_tables» "pi_line[0]")) = σv (.n (val% «verify_tables» "lo[0]@1")) + σv (.n (val% «verify_tables» "pi_z")) * (σv (.n (val% «verify_tables» "lo[0]@1")) + σv (.n (val% «verify_tables» "lo[0]@2"))) := by
    rw [vt_addAt hl (pos% «verify_tables» "pi_line[0]") (d := .n (val% «verify_tables» "pi_line[0]")) (x := .n (val% «verify_tables» "lo[0]@1")) (y := .n (val% «verify_tables» "pi_t[0]")) (by decide +kernel),
      vt_mulAt hl (pos% «verify_tables» "pi_t[0]") (d := (val% «verify_tables» "pi_t[0]")) (x := (val% «verify_tables» "pi_z")) (y := (val% «verify_tables» "pi_s[0]")) (by decide) (by decide) (by decide +kernel),
      vt_addAt hl (pos% «verify_tables» "pi_s[0]") (d := .n (val% «verify_tables» "pi_s[0]")) (x := .n (val% «verify_tables» "lo[0]@1")) (y := .n (val% «verify_tables» "lo[0]@2")) (by decide +kernel)]
  have a1 : σv (.n (val% «verify_tables» "pi_line[1]")) = σv (.n (val% «verify_tables» "hi@1")) + σv (.n (val% «verify_tables» "pi_z")) * (σv (.n (val% «verify_tables» "hi@1")) + σv (.n (val% «verify_tables» "hi@2"))) := by
    rw [vt_addAt hl (pos% «verify_tables» "pi_line[1]") (d := .n (val% «verify_tables» "pi_line[1]")) (x := .n (val% «verify_tables» "hi@1")) (y := .n (val% «verify_tables» "pi_t[1]")) (by decide +kernel),
      vt_mulAt hl (pos% «verify_tables» "pi_t[1]") (d := (val% «verify_tables» "pi_t[1]")) (x := (val% «verify_tables» "pi_z")) (y := (val% «verify_tables» "pi_s[1]")) (by decide) (by decide) (by decide +kernel),
      vt_addAt hl (pos% «verify_tables» "pi_s[1]") (d := .n (val% «verify_tables» "pi_s[1]")) (x := .n (val% «verify_tables» "hi@1")) (y := .n (val% «verify_tables» "hi@2")) (by decide +kernel)]
  simp only [vtInput, List.map_cons, List.map_nil, h2.1, h2.2, ofK_zero, mul_zero, add_zero,
    a0, a1, z3, ez, l1, l2, u1, u2, e0, e1]
  refine List.cons_eq_cons.mpr ⟨by ring, List.cons_eq_cons.mpr ⟨by ring, rfl⟩⟩

set_option maxRecDepth 100000 in
/-- **The bus sides before the bytecode's value** (statements
`block_index_mle ..< selector_sums[2]`) hold under `VtBHypA`. -/
theorem vtB_completeA {D : VtBIn} (H : VtBHypA rd wo args D) :
    ∀ s ∈ (vtPre.drop (pos% «verify_tables» "block_index_mle")).take
    (span% «verify_tables» "block_index_mle" "selector_sums[2]"),
    VSH (coreProgram.Rel rd) rd σv s := by
  obtain ⟨hl, hlow, hml, hlmμ, h19, h1p, hpi, hr, hτμ, hmu, hz, hxl, hcur, hpool, hidxc, hcap, ekb, eoP, eoC, eSh,
    e699, eSp, hz1, hrun, hidxB, hfitP, hfitC, hbitsF, hdigP, hdigC, hwF, hwP, hwC, hwI⟩ := H
  have p : ∀ i < (val% «verify_tables» "kb[0]"), σv (.n i) = args.getD i 0 := fun i hi ↦ vt_param hl hi
  -- the selectors
  obtain ⟨vF0, vF1, vF2, vF3, vP, vC, s0, s1, s2, s3, b0, b1, b2, b3, hS, hsum, hSC, hsumC⟩ :=
    vtc_sels (wo := wo) (lm := D.lm) (τ := vtHt D.rows) hl hlow (point := D.point)
      (by rw [p 5 (by norm_num)]; exact hmu) hml (by rw [e699]; exact hz1)
      (by rw [p 13 (by norm_num)]; exact hidxc) hlmμ h19 h1p hτμ ekb hfitP hfitC eoP eoC eSh
      (fun t ht ↦ by rw [(eSp t ht).1, (eSp t ht).2]; exact hrun t ht) hbitsF hdigP hdigC hwF hwP hwC
  -- the stream's words
  have hcurσ : ReadsAt rd (σv (.n (val% «verify_tables» "cursor@1"))) (D.xs ++ [D.bv]) := by
    rw [p 1 (by norm_num)]; exact hcur
  have hlen : (D.xs ++ [D.bv]).length = 6 := by simp [hxl]
  have hc6 : ∀ i < 6, LoadHolds rd (σv (.n
      (val% «verify_tables» "cursor@1"))) i ((D.xs ++ [D.bv]).getD i 0) := fun i hi ↦ by
    rw [List.getD_eq_getElem (D.xs ++ [D.bv]) 0 (by omega)]
    exact hcurσ i (by omega)
  have hcx : ∀ i < 5, LoadHolds rd (σv (.n (val% «verify_tables» "cursor@1"))) i (D.xs.getD i 0) := fun i hi ↦ by
    have := hcurσ i (by omega)
    rwa [List.getElem_append_left (by omega), ← List.getD_eq_getElem _ 0] at this
  have f1 := vtc_fsNext (rd := rd) (wo := wo) hl (cur := .n
      (val% «verify_tables» "cursor@1")) (off := 0) (b := (val% «verify_tables» "x@1")) (pos := (pos% «verify_tables» "x@1"))
    (by decide +kernel) (by decide +kernel) (hcx 0 (by norm_num))
  have f2 := vtc_fsNext (rd := rd) (wo := wo) hl (cur := .n
      (val% «verify_tables» "cursor@1")) (off := 1) (b := (val% «verify_tables» "x@2")) (pos := (pos% «verify_tables» "x@2"))
    (by decide +kernel) (by decide +kernel) (hcx 1 (by norm_num))
  have f3 := vtc_fsNext (rd := rd) (wo := wo) hl (cur := .n
      (val% «verify_tables» "cursor@1")) (off := 2) (b := (val% «verify_tables» "x@3")) (pos := (pos% «verify_tables» "x@3"))
    (by decide +kernel) (by decide +kernel) (hcx 2 (by norm_num))
  have f4 := vtc_fsNext (rd := rd) (wo := wo) hl (cur := .n
      (val% «verify_tables» "cursor@1")) (off := 3) (b := (val% «verify_tables» "x@4")) (pos := (pos% «verify_tables» "x@4"))
    (by decide +kernel) (by decide +kernel) (hcx 3 (by norm_num))
  have f5 := vtc_fsNext (rd := rd) (wo := wo) hl (cur := .n
      (val% «verify_tables» "cursor@1")) (off := 4) (b := (val% «verify_tables» "x@5")) (pos := (pos% «verify_tables» "x@5"))
    (by decide +kernel) (by decide +kernel) (hcx 4 (by norm_num))
  have x0 := f1.2.1
  have x1 := f2.2.1
  have x2 := f3.2.1
  have x3 := f4.2.1
  have x4 := f5.2.1
  have hxs : [σv (.n (val% «verify_tables» "x@1")), σv (.n (val% «verify_tables» "x@2")),
      σv (.n (val% «verify_tables» "x@3")), σv (.n (val% «verify_tables» "x@4")),
      σv (.n (val% «verify_tables» "x@5"))] = D.xs := by
    rw [x0, x1, x2, x3, x4]
    match D.xs, hxl with
    | [a, b, c, d, e], _ => rfl
  -- the index MLEs
  have e00 : σv (.n (val% «verify_tables» "kb[0]")) = 1 := by simpa using ekb 0 (by norm_num)
  have k0 : σv (.n (val% «verify_tables» "kappa_g@1")) = gen ^ 1 := by
    rw [vt_mulAt hl (pos% «verify_tables» "kappa_g@1") (d := (val% «verify_tables» "kappa_g@1")) (x := (val% «verify_tables» "kb[0]")) (y := (val% «verify_tables» "kappa_g@1~0")) (by decide) (by decide) (by decide +kernel),
      vt_constAt hl (pos% «verify_tables» "kappa_g@1~0") (d := .n (val% «verify_tables» "kappa_g@1~0")) (e := word 2 0) (by decide +kernel),
      show (2 : ℕ) = 2 ^ 1 by norm_num, word_two_pow (by norm_num), e00, one_mul]
  have k1 : σv (.n (val% «verify_tables» "kb[1]")) = gen ^ D.lm := by simpa using ekb 1 (by norm_num)
  have k2 : σv (.n (val% «verify_tables» "kappa_g@2")) = gen ^ 19 := by
    rw [vt_mulAt hl (pos% «verify_tables» "kappa_g@2") (d := (val% «verify_tables» "kappa_g@2")) (x := (val% «verify_tables» "kb[0]")) (y := (val% «verify_tables» "kappa_g@2~0")) (by decide) (by decide) (by decide +kernel),
      vt_constAt hl (pos% «verify_tables» "kappa_g@2~0") (d := .n (val% «verify_tables» "kappa_g@2~0")) (e := word 524288 0) (by decide +kernel),
      show (524288 : ℕ) = 2 ^ 19 by norm_num, word_two_pow (by norm_num), e00, one_mul]
  have hz4 : ReadsAt rd (σv (.n (val% «verify_tables» "zeta"))) D.point := by rw [p 4 (by norm_num)]; exact hz
  obtain ⟨I0, i0⟩ := vtB_indexArm hl (vt_memAt _ _ vtB_index_stmts.1) k0 (by omega) h1p hz4 hwI.1
  obtain ⟨I1, i1⟩ := vtB_indexArm hl (vt_memAt _ _ vtB_index_stmts.2.1) k1 (by omega)
    hlmμ hz4 hwI.2.1
  obtain ⟨I2, i2⟩ := vtB_indexArm hl (vt_memAt _ _ vtB_index_stmts.2.2) k2
    (by norm_num) h19 hz4 hwI.2.2
  obtain ⟨hA1, hA2, hZ, hline⟩ := vtB_piLine (rd := rd) (wo := wo) hl hpi hz h1p
  -- the buffers
  have eB : σv (.n (val% «verify_tables» "block_index_mle")) = wo (val% «verify_tables» "block_index_mle") :=
    vt_allocAt hl (pos% «verify_tables» "block_index_mle") (k := 169) (by decide +kernel)
  have hidxσ : ∀ i < 4,
      LoadHolds rd (σv (.n (val% «verify_tables» "block_index_mle"))) i ((vtIdxBufW D.point D.lm).getD i 0) :=
    fun i hi ↦ by
      rw [eB, List.getD_eq_getElem _ _ (by simp [vtIdxBufW]; omega)]
      exact hidxB i (by simp [vtIdxBufW]; omega)
  have hpoolσ : ∀ i < 5, LoadHolds rd (σv (.n (val% «verify_tables» "claim_pool"))) i (D.xs.getD i 0) := fun i hi ↦ by
    rw [p 11 (by norm_num)]; exact hpool i hi
  have q0 : (vtIdxBufW D.point D.lm).getD 1 0 = indexMle (D.point.take 1) := by simp [vtIdxBufW]
  have q1 : (vtIdxBufW D.point D.lm).getD 2 0 = indexMle (D.point.take D.lm) := by simp [vtIdxBufW]
  have q2 : (vtIdxBufW D.point D.lm).getD 3 0 = indexMle (D.point.take 19) := by simp [vtIdxBufW]
  -- the stores
  have h827 := vsh_store (d := .n (val% «verify_tables» "coord_val@1")) (hidxσ 1 (by norm_num)) (by rw [i0, q0])
  have h848 := vsh_store (d := .n (val% «verify_tables» "coord_val@6")) (hidxσ 2 (by norm_num)) (by rw [i1, q1])
  have h904 := vsh_store (d := .n (val% «verify_tables» "coord_val@2")) (hidxσ 3 (by norm_num)) (by rw [i2, q2])
  have h787 := vsh_store (d := .n (val% «verify_tables» "x@1")) (hpoolσ 0 (by norm_num)) x0
  have h799 := vsh_store (d := .n (val% «verify_tables» "x@2")) (hpoolσ 1 (by norm_num)) x1
  have h811 := vsh_store (d := .n (val% «verify_tables» "x@3")) (hpoolσ 2 (by norm_num)) x2
  have h1196 := vsh_store (d := .n (val% «verify_tables» "x@4")) (hpoolσ 3 (by norm_num)) x3
  have h1231 := vsh_store (d := .n (val% «verify_tables» "x@5")) (hpoolσ 4 (by norm_num)) x4
  -- the first permutation: `fs0`'s capacity cells and the framework words' cells
  have rdc : ∀ i < 5, (σv (.n
      ((val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0") + i))).limb 2 = 0 ∧
      VSH (coreProgram.Rel rd) rd σv (.atom (.load (.n
      ((val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0") + i)) (.n
      (val% «verify_tables» "sp@1")) (8 + i))) := by
    intro i hi
    obtain ⟨v, hv, hv2⟩ := hcap i hi
    rw [← p 0 (by norm_num)] at hv
    have key : ∀ q, stmtsEqb [.atom (.load (.n ((val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0") + i)) (.n (val% «verify_tables» "sp@1"))
        (8 + i))] ((vtAt q).take 1) = true →
        Atom.load (.n ((val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0") + i)) (.n (val% «verify_tables» "sp@1")) (8 + i) ∉ vtSL → (σv (.n ((val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0") + i))).limb 2 = 0 ∧
          VSH (coreProgram.Rel rd) rd σv (.atom (.load (.n ((val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0") + i)) (.n (val% «verify_tables» "sp@1")) (8 + i))) :=
      fun q h1 h2 ↦ by
        obtain ⟨e, r⟩ := vt_readAt hl q h1 h2 hv
        exact ⟨by rw [e]; exact hv2, r⟩
    interval_cases i
    · exact key (pos% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0") (by decide +kernel) (by decide +kernel)
    · exact key (pos% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]") (by decide +kernel) (by decide +kernel)
    · exact key (pos% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0[2]") (by decide +kernel) (by decide +kernel)
    · exact key (pos% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0[3]") (by decide +kernel) (by decide +kernel)
    · exact key (pos% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0[4]") (by decide +kernel) (by decide +kernel)
  have pk1 := vtc_packTop (rd := rd) (wo := wo) hl (x := .n (val% «verify_tables» "x@1")) (b := (val% «verify_tables» "x@1") + 1) (t := dsObserve) (pos := (pos% «verify_tables» "x@1") + 1)
    (by simp) (by decide +kernel)
  have pk2 := vtc_packTop (rd := rd) (wo := wo) hl (x := .n (val% «verify_tables» "x@2")) (b := (val% «verify_tables» "x@2") + 1) (t := dsObserve) (pos := (pos% «verify_tables» "x@2") + 1)
    (by simp) (by decide +kernel)
  have pk3 := vtc_packTop (rd := rd) (wo := wo) hl (x := .n (val% «verify_tables» "x@3")) (b := (val% «verify_tables» "x@3") + 1) (t := dsObserve) (pos := (pos% «verify_tables» "x@3") + 1)
    (by simp) (by decide +kernel)
  have pk4 := vtc_packTop (rd := rd) (wo := wo) hl (x := .n (val% «verify_tables» "x@4")) (b := (val% «verify_tables» "x@4") + 1) (t := dsObserve) (pos := (pos% «verify_tables» "x@4") + 1)
    (by simp) (by decide +kernel)
  have hk1220 : ∀ v ∈ [.n (val% «verify_tables» "rate[0]@1"), .n (val% «verify_tables» "rate[1]@1"),
      .n (val% «verify_tables» "rate[2]@1"), .n (val% «verify_tables» "rate[3]@1"),
      .n (val% «verify_tables» "rate[4]@1"), .n (val% «verify_tables» "rate[5]@1"),
      .n (val% «verify_tables» "rate[6]@1"), .n (val% «verify_tables» "rate[7]@1"),
      .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0"),
      .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]"),
      .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0[2]"),
          .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0[3]"),
          .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0[4]")],
          (σv v).limb 2 = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro v (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact pk1.1
    · exact pk1.2
    · exact pk2.1
    · exact pk2.2
    · exact pk3.1
    · exact pk3.2
    · exact pk4.1
    · exact pk4.2
    · exact (rdc 0 (by norm_num)).1
    · exact (rdc 1 (by norm_num)).1
    · exact (rdc 2 (by norm_num)).1
    · exact (rdc 3 (by norm_num)).1
    · exact (rdc 4 (by norm_num)).1
  have g772 := vtB_glue_845 hl hc6 I1 h848 (f1.1 _ (by simp [fsNextT, fsPackT])) h787
    (f2.1 _ (by simp [fsNextT, fsPackT])) h799 (f3.1 _ (by simp [fsNextT, fsPackT])) h811
  have g1176 := vtB_glue_1255 hl hpoolσ hidxσ hc6 (f4.1 _ (by simp [fsNextT, fsPackT])) h1196
    (rdc 0 (by norm_num)).2 (rdc 1 (by norm_num)).2 (rdc 2 (by norm_num)).2 (rdc 3 (by norm_num)).2
    (rdc 4 (by norm_num)).2 (f5.1 _ (by simp [fsNextT, fsPackT])) h1231 hk1220
  -- every statement
  refine vtB_cover [19, 12, 5, 13, 8, 13, 43, 13, 18, 336, 194, 293] (pos% «verify_tables» "block_index_mle") fun i hi ↦ ?_
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i
  · exact vtB_glue_775 hl hA1 hA2 hZ
  · exact vtB_tmplAt vtFw0_check vF0
  · exact vtB_glue_806 hl
  · exact vtB_tmplAt vtFw1_check vF1
  · exact vtB_glue_824 hl I0 h827
  · exact vtB_tmplAt vtFw2_check vF2
  · exact g772
  · exact vtB_tmplAt vtFw3_check vF3
  · exact vtB_glue_901 hl I2 h904
  · intro s hs
    change s ∈ (vtPre.drop
    (pos% «verify_tables» "digits@1")).take (span% «verify_tables» "digits@1" "selector_sums[0]") at hs
    rw [vtPre_drop, ← stmtsEqb_sound vtB_flatP] at hs
    obtain ⟨j, hj, hs⟩ := List.mem_flatMap.mp hs
    exact vP j (List.mem_range.mp hj) s hs
  · exact g1176
  · intro s hs
    change s ∈ (vtPre.drop
    (pos% «verify_tables» "digits@57")).take (span% «verify_tables» "digits@57" "selector_sums[2]") at hs
    rw [vtPre_drop, ← stmtsEqb_sound vtB_flatC] at hs
    obtain ⟨j, hj, hs⟩ := List.mem_flatMap.mp hs
    exact vC j (List.mem_range.mp hj) s hs

set_option maxRecDepth 100000 in
/-- **`verify_tables`' bus sides complete**. -/
theorem vtB_complete {D : VtBIn} (H : VtBHyp rd wo args D) :
    (∀ s ∈ (vtPre.drop (pos% «verify_tables» "block_index_mle")).take
    (span% «verify_tables» "block_index_mle" "g_zc_n"), VSH (coreProgram.Rel rd) rd σv s) ∧
      LoadsInBuf σv (vtBufsB σv) ((vtPre.drop (pos% «verify_tables» "block_index_mle")).take
      (span% «verify_tables» "block_index_mle" "g_zc_n")) ∧
      [σv (.n (val% «verify_tables» "x@1")), σv (.n (val% «verify_tables» "x@2")), σv (.n (val% «verify_tables» "x@3")),
      σv (.n (val% «verify_tables» "x@4")), σv (.n (val% «verify_tables» "x@5"))] = D.xs ∧
      σv (.n (val% «verify_tables» "x@6")) = D.bv ∧
      σv (.n (val% «verify_tables» "bus_table_total[0]")) = (vtAcc0 (layoutOf D.bc D.lm D.rows) D.weights
      (args.getD 10 0) D.point (vtInput D.pi D.point)
        [D.xs.getD 0 0, D.xs.getD 1 0, D.xs.getD 2 0] D.bv (D.leaves.getD 0 0)).2 ∧
      σv (.n (val% «verify_tables» "bus_table_total[1]")) = (vtAcc1 (layoutOf D.bc D.lm D.rows) D.weights
      (args.getD 10 0) D.point (vtInput D.pi D.point)
        [D.xs.getD 0 0, D.xs.getD 1 0, D.xs.getD 2 0] (D.xs.getD 3 0) (D.xs.getD 4 0) D.bv
        (D.leaves.getD 0 0) (D.leaves.getD 1 0)).2 ∧
      σv (.n (val% «verify_tables» "bus_table_total[2]")) = (vtAcc2 (layoutOf D.bc D.lm D.rows) D.weights
      (args.getD 10 0) D.point (vtInput D.pi D.point)
        [D.xs.getD 0 0, D.xs.getD 1 0, D.xs.getD 2 0] (D.xs.getD 3 0) (D.xs.getD 4 0) D.bv
        (D.leaves.getD 0 0) (D.leaves.getD 1 0) (D.leaves.getD 2 0)).2 ∧
      σv (.n (val% «verify_tables» "eq_hi@1")) = blockSel (vtSizesP D.lm (vtHt D.rows)) D.point.length 0 D.point ∧
      σv (.n (val% «verify_tables» "eq_hi@2")) = blockSel (vtSizesP D.lm (vtHt D.rows)) D.point.length 1 D.point ∧
      σv (.n (val% «verify_tables» "eq_mem")) = blockSel (vtSizesP D.lm (vtHt D.rows)) D.point.length 2 D.point ∧
      σv (.n (val% «verify_tables» "eq_hi@3")) = blockSel (vtSizesP D.lm (vtHt D.rows)) D.point.length 3 D.point ∧
      σv (.n (val% «verify_tables» "block_eq_hi[0]")) = σv (.n (val% «verify_tables» "eq_hi@1")) ∧ σv (.n
      (val% «verify_tables» "block_eq_hi[1]")) = σv (.n (val% «verify_tables» "eq_hi@2")) ∧
      σv (.n (val% «verify_tables» "eq_mem_push")) = σv (.n (val% «verify_tables» "eq_mem")) ∧
      σv (.n (val% «verify_tables» "block_eq_hi[2]")) = σv (.n (val% «verify_tables» "eq_hi@3")) ∧
      (∀ i < 56, σv (.n (vtPushPadData.getD i default).2.2.1) =
        blockSel (vtSizesP D.lm (vtHt D.rows)) D.point.length (4 + i) D.point) ∧
      (∀ i < 49, σv (.n (vtCountPadData.getD i default).2.2.1) =
        blockSel (vtSizesC (vtHt D.rows)) D.point.length i D.point) ∧
      ∀ k < 5, (σv (.n ((val% «verify_tables» "nxt[8]@1") + k))).limb 2 = 0 := by
  obtain ⟨hl, hlow, hml, hlmμ, h19, h1p, hpi, hr, hτμ, hmu, hz, hwl, hW, hxl, hcur, hpool, hll,
    hleaves, hidxc, hcap, ekb, eoP, eoC, eSh, e699, eSp, hpw, hz1, hrun, hidxB, hfitP,
    hfitC, hbitsF, hdigP, hdigC, hwF, hwP, hwC, hwI, hbc⟩ := H
  -- the weights
  set W : ℕ → E := fun i ↦ D.weights.getD i 0 with hWd
  have hWσ : ReadsAt rd (σv (.n (val% «verify_tables» "fp_w"))) D.weights := by
    rw [vt_param hl (i := 9) (by norm_num)]; exact hW
  have hw : ∀ i < 16, LoadHolds rd (σv (.n (val% «verify_tables» "fp_w"))) i (W i) := fun i hi ↦ by
    rw [hWd]; simp only
    rw [List.getD_eq_getElem D.weights 0 (by omega)]
    exact hWσ i (by omega)
  have hP := vtP_honest hl (by omega) hWσ
  have p : ∀ i < (val% «verify_tables» "kb[0]"), σv (.n i) = args.getD i 0 := fun i hi ↦ vt_param hl hi
  -- the selectors
  obtain ⟨vF0, vF1, vF2, vF3, vP, vC, s0, s1, s2, s3, b0, b1, b2, b3, hS, hsum, hSC, hsumC⟩ :=
    vtc_sels (wo := wo) (lm := D.lm) (τ := vtHt D.rows) hl hlow (point := D.point)
      (by rw [p 5 (by norm_num)]; exact hmu) hml (by rw [e699]; exact hz1)
      (by rw [p 13 (by norm_num)]; exact hidxc) hlmμ h19 h1p hτμ ekb hfitP hfitC eoP eoC eSh
      (fun t ht ↦ by rw [(eSp t ht).1, (eSp t ht).2]; exact hrun t ht) hbitsF hdigP hdigC hwF hwP hwC
  -- the stream's words
  have hcurσ : ReadsAt rd (σv (.n (val% «verify_tables» "cursor@1"))) (D.xs ++ [D.bv]) := by
    rw [p 1 (by norm_num)]; exact hcur
  have hlen : (D.xs ++ [D.bv]).length = 6 := by simp [hxl]
  have hc6 : ∀ i < 6, LoadHolds rd (σv (.n
      (val% «verify_tables» "cursor@1"))) i ((D.xs ++ [D.bv]).getD i 0) := fun i hi ↦ by
    rw [List.getD_eq_getElem (D.xs ++ [D.bv]) 0 (by omega)]
    exact hcurσ i (by omega)
  have hcx : ∀ i < 5, LoadHolds rd (σv (.n (val% «verify_tables» "cursor@1"))) i (D.xs.getD i 0) := fun i hi ↦ by
    have := hcurσ i (by omega)
    rwa [List.getElem_append_left (by omega), ← List.getD_eq_getElem _ 0] at this
  have f1 := vtc_fsNext (rd := rd) (wo := wo) hl (cur := .n
      (val% «verify_tables» "cursor@1")) (off := 0) (b := (val% «verify_tables» "x@1")) (pos := (pos% «verify_tables» "x@1"))
    (by decide +kernel) (by decide +kernel) (hcx 0 (by norm_num))
  have f2 := vtc_fsNext (rd := rd) (wo := wo) hl (cur := .n
      (val% «verify_tables» "cursor@1")) (off := 1) (b := (val% «verify_tables» "x@2")) (pos := (pos% «verify_tables» "x@2"))
    (by decide +kernel) (by decide +kernel) (hcx 1 (by norm_num))
  have f3 := vtc_fsNext (rd := rd) (wo := wo) hl (cur := .n
      (val% «verify_tables» "cursor@1")) (off := 2) (b := (val% «verify_tables» "x@3")) (pos := (pos% «verify_tables» "x@3"))
    (by decide +kernel) (by decide +kernel) (hcx 2 (by norm_num))
  have f4 := vtc_fsNext (rd := rd) (wo := wo) hl (cur := .n
      (val% «verify_tables» "cursor@1")) (off := 3) (b := (val% «verify_tables» "x@4")) (pos := (pos% «verify_tables» "x@4"))
    (by decide +kernel) (by decide +kernel) (hcx 3 (by norm_num))
  have f5 := vtc_fsNext (rd := rd) (wo := wo) hl (cur := .n
      (val% «verify_tables» "cursor@1")) (off := 4) (b := (val% «verify_tables» "x@5")) (pos := (pos% «verify_tables» "x@5"))
    (by decide +kernel) (by decide +kernel) (hcx 4 (by norm_num))
  have x0 := f1.2.1
  have x1 := f2.2.1
  have x2 := f3.2.1
  have x3 := f4.2.1
  have x4 := f5.2.1
  have hxs : [σv (.n (val% «verify_tables» "x@1")), σv (.n (val% «verify_tables» "x@2")),
      σv (.n (val% «verify_tables» "x@3")), σv (.n (val% «verify_tables» "x@4")),
      σv (.n (val% «verify_tables» "x@5"))] = D.xs := by
    rw [x0, x1, x2, x3, x4]
    match D.xs, hxl with
    | [a, b, c, d, e], _ => rfl
  -- the index MLEs
  have e00 : σv (.n (val% «verify_tables» "kb[0]")) = 1 := by simpa using ekb 0 (by norm_num)
  have k0 : σv (.n (val% «verify_tables» "kappa_g@1")) = gen ^ 1 := by
    rw [vt_mulAt hl (pos% «verify_tables» "kappa_g@1") (d := (val% «verify_tables» "kappa_g@1")) (x := (val% «verify_tables» "kb[0]")) (y := (val% «verify_tables» "kappa_g@1~0")) (by decide) (by decide) (by decide +kernel),
      vt_constAt hl (pos% «verify_tables» "kappa_g@1~0") (d := .n (val% «verify_tables» "kappa_g@1~0")) (e := word 2 0) (by decide +kernel),
      show (2 : ℕ) = 2 ^ 1 by norm_num, word_two_pow (by norm_num), e00, one_mul]
  have k1 : σv (.n (val% «verify_tables» "kb[1]")) = gen ^ D.lm := by simpa using ekb 1 (by norm_num)
  have k2 : σv (.n (val% «verify_tables» "kappa_g@2")) = gen ^ 19 := by
    rw [vt_mulAt hl (pos% «verify_tables» "kappa_g@2") (d := (val% «verify_tables» "kappa_g@2")) (x := (val% «verify_tables» "kb[0]")) (y := (val% «verify_tables» "kappa_g@2~0")) (by decide) (by decide) (by decide +kernel),
      vt_constAt hl (pos% «verify_tables» "kappa_g@2~0") (d := .n (val% «verify_tables» "kappa_g@2~0")) (e := word 524288 0) (by decide +kernel),
      show (524288 : ℕ) = 2 ^ 19 by norm_num, word_two_pow (by norm_num), e00, one_mul]
  have hz4 : ReadsAt rd (σv (.n (val% «verify_tables» "zeta"))) D.point := by rw [p 4 (by norm_num)]; exact hz
  obtain ⟨I0, i0⟩ := vtB_indexArm hl (vt_memAt _ _ vtB_index_stmts.1) k0 (by omega) h1p hz4 hwI.1
  obtain ⟨I1, i1⟩ := vtB_indexArm hl (vt_memAt _ _ vtB_index_stmts.2.1) k1 (by omega)
    hlmμ hz4 hwI.2.1
  obtain ⟨I2, i2⟩ := vtB_indexArm hl (vt_memAt _ _ vtB_index_stmts.2.2) k2
    (by norm_num) h19 hz4 hwI.2.2
  obtain ⟨hA1, hA2, hZ, hline⟩ := vtB_piLine (rd := rd) (wo := wo) hl hpi hz h1p
  -- the buffers
  have eB : σv (.n (val% «verify_tables» "block_index_mle")) = wo (val% «verify_tables» "block_index_mle") :=
    vt_allocAt hl (pos% «verify_tables» "block_index_mle") (k := 169) (by decide +kernel)
  have hidxσ : ∀ i < 4,
      LoadHolds rd (σv (.n (val% «verify_tables» "block_index_mle"))) i ((vtIdxBufW D.point D.lm).getD i 0) :=
    fun i hi ↦ by
      rw [eB, List.getD_eq_getElem _ _ (by simp [vtIdxBufW]; omega)]
      exact hidxB i (by simp [vtIdxBufW]; omega)
  have hpoolσ : ∀ i < 5, LoadHolds rd (σv (.n (val% «verify_tables» "claim_pool"))) i (D.xs.getD i 0) := fun i hi ↦ by
    rw [p 11 (by norm_num)]; exact hpool i hi
  have q0 : (vtIdxBufW D.point D.lm).getD 1 0 = indexMle (D.point.take 1) := by simp [vtIdxBufW]
  have q1 : (vtIdxBufW D.point D.lm).getD 2 0 = indexMle (D.point.take D.lm) := by simp [vtIdxBufW]
  have q2 : (vtIdxBufW D.point D.lm).getD 3 0 = indexMle (D.point.take 19) := by simp [vtIdxBufW]
  -- the stores
  have h827 := vsh_store (d := .n (val% «verify_tables» "coord_val@1")) (hidxσ 1 (by norm_num)) (by rw [i0, q0])
  have h848 := vsh_store (d := .n (val% «verify_tables» "coord_val@6")) (hidxσ 2 (by norm_num)) (by rw [i1, q1])
  have h904 := vsh_store (d := .n (val% «verify_tables» "coord_val@2")) (hidxσ 3 (by norm_num)) (by rw [i2, q2])
  have h787 := vsh_store (d := .n (val% «verify_tables» "x@1")) (hpoolσ 0 (by norm_num)) x0
  have h799 := vsh_store (d := .n (val% «verify_tables» "x@2")) (hpoolσ 1 (by norm_num)) x1
  have h811 := vsh_store (d := .n (val% «verify_tables» "x@3")) (hpoolσ 2 (by norm_num)) x2
  have h1196 := vsh_store (d := .n (val% «verify_tables» "x@4")) (hpoolσ 3 (by norm_num)) x3
  have h1231 := vsh_store (d := .n (val% «verify_tables» "x@5")) (hpoolσ 4 (by norm_num)) x4
  -- the first permutation: `fs0`'s capacity cells and the framework words' cells
  have rdc : ∀ i < 5, (σv (.n
      ((val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0") + i))).limb 2 = 0 ∧
      VSH (coreProgram.Rel rd) rd σv (.atom (.load (.n
      ((val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0") + i)) (.n
      (val% «verify_tables» "sp@1")) (8 + i))) := by
    intro i hi
    obtain ⟨v, hv, hv2⟩ := hcap i hi
    rw [← p 0 (by norm_num)] at hv
    have key : ∀ q, stmtsEqb [.atom (.load (.n ((val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0") + i)) (.n (val% «verify_tables» "sp@1"))
        (8 + i))] ((vtAt q).take 1) = true →
        Atom.load (.n ((val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0") + i)) (.n (val% «verify_tables» "sp@1")) (8 + i) ∉ vtSL → (σv (.n ((val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0") + i))).limb 2 = 0 ∧
          VSH (coreProgram.Rel rd) rd σv (.atom (.load (.n ((val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0") + i)) (.n (val% «verify_tables» "sp@1")) (8 + i))) :=
      fun q h1 h2 ↦ by
        obtain ⟨e, r⟩ := vt_readAt hl q h1 h2 hv
        exact ⟨by rw [e]; exact hv2, r⟩
    interval_cases i
    · exact key (pos% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0") (by decide +kernel) (by decide +kernel)
    · exact key (pos% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]") (by decide +kernel) (by decide +kernel)
    · exact key (pos% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0[2]") (by decide +kernel) (by decide +kernel)
    · exact key (pos% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0[3]") (by decide +kernel) (by decide +kernel)
    · exact key (pos% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0[4]") (by decide +kernel) (by decide +kernel)
  have pk1 := vtc_packTop (rd := rd) (wo := wo) hl (x := .n (val% «verify_tables» "x@1")) (b := (val% «verify_tables» "x@1") + 1) (t := dsObserve) (pos := (pos% «verify_tables» "x@1") + 1)
    (by simp) (by decide +kernel)
  have pk2 := vtc_packTop (rd := rd) (wo := wo) hl (x := .n (val% «verify_tables» "x@2")) (b := (val% «verify_tables» "x@2") + 1) (t := dsObserve) (pos := (pos% «verify_tables» "x@2") + 1)
    (by simp) (by decide +kernel)
  have pk3 := vtc_packTop (rd := rd) (wo := wo) hl (x := .n (val% «verify_tables» "x@3")) (b := (val% «verify_tables» "x@3") + 1) (t := dsObserve) (pos := (pos% «verify_tables» "x@3") + 1)
    (by simp) (by decide +kernel)
  have pk4 := vtc_packTop (rd := rd) (wo := wo) hl (x := .n (val% «verify_tables» "x@4")) (b := (val% «verify_tables» "x@4") + 1) (t := dsObserve) (pos := (pos% «verify_tables» "x@4") + 1)
    (by simp) (by decide +kernel)
  have hk1220 : ∀ v ∈ [.n (val% «verify_tables» "rate[0]@1"), .n (val% «verify_tables» "rate[1]@1"),
      .n (val% «verify_tables» "rate[2]@1"), .n (val% «verify_tables» "rate[3]@1"),
      .n (val% «verify_tables» "rate[4]@1"), .n (val% «verify_tables» "rate[5]@1"),
      .n (val% «verify_tables» "rate[6]@1"), .n (val% «verify_tables» "rate[7]@1"),
      .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0"),
      .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]"),
      .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0[2]"),
          .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0[3]"),
          .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0[4]")],
          (σv v).limb 2 = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro v (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact pk1.1
    · exact pk1.2
    · exact pk2.1
    · exact pk2.2
    · exact pk3.1
    · exact pk3.2
    · exact pk4.1
    · exact pk4.2
    · exact (rdc 0 (by norm_num)).1
    · exact (rdc 1 (by norm_num)).1
    · exact (rdc 2 (by norm_num)).1
    · exact (rdc 3 (by norm_num)).1
    · exact (rdc 4 (by norm_num)).1
  have g772 := vtB_glue_845 hl hc6 I1 h848 (f1.1 _ (by simp [fsNextT, fsPackT])) h787
    (f2.1 _ (by simp [fsNextT, fsPackT])) h799 (f3.1 _ (by simp [fsNextT, fsPackT])) h811
  have g1176 := vtB_glue_1255 hl hpoolσ hidxσ hc6 (f4.1 _ (by simp [fsNextT, fsPackT])) h1196
    (rdc 0 (by norm_num)).2 (rdc 1 (by norm_num)).2 (rdc 2 (by norm_num)).2 (rdc 3 (by norm_num)).2
    (rdc 4 (by norm_num)).2 (f5.1 _ (by simp [fsNextT, fsPackT])) h1231 hk1220
  -- the first permutation's outputs, `KECCAK` cells
  have hst : ∀ k < 5, (σv (.n ((val% «verify_tables» "nxt[8]@1") + k))).limb 2 = 0 := fun k hk ↦ by
    refine vtB_keccakOut (rd := rd) (wo := wo) hl (ins := [.n (val% «verify_tables» "rate[0]@1"),
        .n (val% «verify_tables» "rate[1]@1"), .n (val% «verify_tables» "rate[2]@1"),
        .n (val% «verify_tables» "rate[3]@1"), .n (val% «verify_tables» "rate[4]@1"),
        .n (val% «verify_tables» "rate[5]@1"),
      .n (val% «verify_tables» "rate[6]@1"), .n (val% «verify_tables» "rate[7]@1"),
          .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0"),
          .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]"),
          .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0[2]"),
          .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0[3]"),
          .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#0[4]")])
              (outs := vRun (val% «verify_tables» "nxt[0]@1") 13) (z := vtZ) (pos% «verify_tables» "nxt[0]@1")
      (by decide +kernel) rfl ⟨(vt_constAt hl (pos% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#1[1]") (by decide +kernel)).trans word_zero,
        (vt_constAt hl (pos% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#1[2]") (by decide +kernel)).trans word_zero⟩ hk1220 _ ?_
    rw [show vRun (val% «verify_tables» "nxt[0]@1") 13 = (List.range 13).map fun j ↦ V.n ((val% «verify_tables» "nxt[0]@1") + j) from rfl,
        List.mem_map]
    exact ⟨8 + k, List.mem_range.mpr (by omega), by rw [show (val% «verify_tables» "nxt[0]@1") + (8 + k) = (val% «verify_tables» "nxt[8]@1") + k by omega]⟩
  -- the bytecode's value
  have f6 := vtc_fsNext (rd := rd) (wo := wo) hl (cur := .n
      (val% «verify_tables» "cursor@1")) (off := 5) (b := (val% «verify_tables» "x@6")) (pos := (pos% «verify_tables» "x@6"))
    (by decide +kernel) (by decide +kernel) (by
      have := hc6 5 (by norm_num)
      rwa [List.getD_append_right _ _ _ _ (by omega), hxl] at this)
  have x5 := f6.2.1
  have hleavesσ : ∀ i < 3,
      LoadHolds rd (σv (.n (val% «verify_tables» "gkr_leaves"))) i (D.leaves.getD i 0) := fun i hi ↦ by
    rw [p 14 (by norm_num), List.getD_eq_getElem D.leaves 0 (by omega)]
    exact hleaves i (by omega)
  -- every statement
  have hall : ∀ s ∈ (vtPre.drop
      (pos% «verify_tables» "block_index_mle")).take (span% «verify_tables» "block_index_mle" "g_zc_n"),
      VSH (coreProgram.Rel rd) rd σv s := by
    refine vtB_cover [19, 12, 5, 13, 8, 13, 43, 13, 18, 336, 194, 293, 12, 650] (pos% «verify_tables» "block_index_mle") fun i hi ↦ ?_
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    · exact vtB_glue_775 hl hA1 hA2 hZ
    · exact vtB_tmplAt vtFw0_check vF0
    · exact vtB_glue_806 hl
    · exact vtB_tmplAt vtFw1_check vF1
    · exact vtB_glue_824 hl I0 h827
    · exact vtB_tmplAt vtFw2_check vF2
    · exact g772
    · exact vtB_tmplAt vtFw3_check vF3
    · exact vtB_glue_901 hl I2 h904
    · intro s hs
      change s ∈ (vtPre.drop
      (pos% «verify_tables» "digits@1")).take (span% «verify_tables» "digits@1" "selector_sums[0]") at hs
      rw [vtPre_drop, ← stmtsEqb_sound vtB_flatP] at hs
      obtain ⟨j, hj, hs⟩ := List.mem_flatMap.mp hs
      exact vP j (List.mem_range.mp hj) s hs
    · exact g1176
    · intro s hs
      change s ∈ (vtPre.drop
      (pos% «verify_tables» "digits@57")).take (span% «verify_tables» "digits@57" "selector_sums[2]") at hs
      rw [vtPre_drop, ← stmtsEqb_sound vtB_flatC] at hs
      obtain ⟨j, hj, hs⟩ := List.mem_flatMap.mp hs
      exact vC j (List.mem_range.mp hj) s hs
    · exact vtB_glue_1742 hl hc6 (f6.1 _ (by simp [fsNextT, fsPackT]))
    · exact vtB_glue_1754 hl hw hleavesσ
  -- the totals
  have i0' := (vt_readAt hl (pos% «verify_tables» "coord_vals[368]") (d := .n (val% «verify_tables» "coord_vals[368]")) (by decide +kernel)
      (by decide +kernel) (hidxσ 1 (by norm_num))).1
  have i1' := (vt_readAt hl (pos% «verify_tables» "coord_vals[373]") (d := .n (val% «verify_tables» "coord_vals[373]")) (by decide +kernel)
      (by decide +kernel) (hidxσ 2 (by norm_num))).1
  have i2' := (vt_readAt hl (pos% «verify_tables» "coord_vals[374]") (d := .n (val% «verify_tables» "coord_vals[374]")) (by decide +kernel)
      (by decide +kernel) (hidxσ 3 (by norm_num))).1
  have m0 := (vt_readAt hl (pos% «verify_tables» "coord_val@3") (d := .n (val% «verify_tables» "coord_val@3")) (by decide +kernel) (by decide +kernel)
      (hpoolσ 0 (by norm_num))).1
  have m1 := (vt_readAt hl (pos% «verify_tables» "coord_val@4") (d := .n (val% «verify_tables» "coord_val@4")) (by decide +kernel) (by decide +kernel)
      (hpoolσ 1 (by norm_num))).1
  have m2 := (vt_readAt hl (pos% «verify_tables» "coord_val@5") (d := .n (val% «verify_tables» "coord_val@5")) (by decide +kernel) (by decide +kernel)
      (hpoolσ 2 (by norm_num))).1
  have t0 := (vt_readAt hl (pos% «verify_tables» "s32.u0.s5#0") (d := .n (val% «verify_tables» "s32.u0.s5#0")) (by decide +kernel) (by decide +kernel)
      (hleavesσ 0 (by norm_num))).1
  have t1 := (vt_readAt hl (pos% «verify_tables» "s32.u1.s5#0") (d := .n (val% «verify_tables» "s32.u1.s5#0")) (by decide +kernel) (by decide +kernel)
      (hleavesσ 1 (by norm_num))).1
  have t2 := (vt_readAt hl (pos% «verify_tables» "s32.u2.s5#0") (d := .n (val% «verify_tables» "s32.u2.s5#0")) (by decide +kernel) (by decide +kernel)
      (hleavesσ 2 (by norm_num))).1
  obtain ⟨T0, T1, T2⟩ := vt_totals_of hP hbc hr hwl hWσ hpw i0 (by rw [i0', q0, i0]) i1 (by rw [i1', q1, i1]) i2
    (by rw [i2', q2, i2]) (by rw [m0, x0]) (by rw [m1, x1]) (by rw [m2, x2]) s0 s1 s2 s3 b0 b1 b2 b3 hS hsum hSC hsumC
  simp only [hline, x0, x1, x2, x3, x4, x5, t0, t1, t2, p 10 (by norm_num)] at T0 T1 T2
  exact ⟨hall, vtB_loadsInBuf _, hxs, x5, T0, T1, T2, s0, s1, s2, s3,
    b0, b1, b2, b3, hS, hSC, hst⟩

end

end
end LeanVM.Guest.B1.Tables
