/-
  LeanVM.Guest.B1.Tables.VtC.BAll

  `verify_tables`' statements `block_index_mle ..< g_zc_n` (the bus sides and the bytecode share)
  hold on the honest valuation.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.BSels
public import LeanVM.Guest.B1.Tables.VtC.BBc
import LeanVM.Guest.B1.Tables.VtC.InBuf
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
public import LeanVM.Guest.B1.Tables.Vt.SpecLayout
public import LeanVM.Guest.B1.Tables.VtC.BGlue

/-!
# The bus sides

`VtBIn`: the honest data: the bus point, the memory's log-size, the tables' row counts (heights
`vtHt rows`), the sixteen slot weights at `fp_w`, the five framework words and the bytecode share's
ten at the cursor, the three GKR leaf values. `VtBHyp`: what the range needs of the memory, the
oracle and the earlier statements (`vtS_complete` gives the latter), the slot sumcheck's point (the
challenges, `vtBcSlots`) at `bc_point`, the rounds' returns their meaning and the last
claim accepted.

`vtB_complete`: every statement of `block_index_mle ..< g_zc_n` holds; the block selectors, the framework
words, the share's words and the three bus totals are the honest ones (`vtAcc0/1/2`, as
`vt_asm_totals`); every load reads inside the buffers `vtBufsB`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value
open LeanVM.Guest.B1.Fwd LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (blockSel)

@[expose] public section

/-- `block_index_mle`'s honest words: the index MLE of the memory's and the bytecode's prefixes
at the push side's memory and bytecode blocks. -/
def vtIdxBufW (point : List E) (lm : ℕ) : List E := (List.range 165).map fun b ↦
  if b = 1 then indexMle (point.take lm) else if b = 2 then indexMle (point.take 19) else 0

/-- The honest data of the bus sides. -/
structure VtBIn where
  /-- The bus point at `zeta`. -/
  point : List E
  /-- The memory's log-size. -/
  lm : ℕ
  /-- The tables' row counts. -/
  rows : List ℕ
  /-- The sixteen slot weights at `fp_w`. -/
  weights : List E
  /-- The five framework words at the cursor: the memory's three values, the final memory and
  bytecode counts. -/
  xs : List E
  /-- The bytecode share's ten words after them: the share, the slot sumcheck's first two words,
  its three rounds' six, the value. -/
  w : List E
  /-- The three GKR leaf values at `gkr_leaves`. -/
  leaves : List E
  /-- The guest's bytecode. -/
  bc : List K

/-- The buffers the bus sides read and write: the cursor (the framework's and the share's
fifteen words), `fp_w`, `claim_pool`, `block_index_mle`, `gkr_leaves`, `bc_point`. -/
def vtBufsBIdx : List (ℕ × ℕ) :=
  [(0, 13), (val% «verify_tables» "cursor@1", 15), (val% «verify_tables» "fp_w", 16),
  (val% «verify_tables» "claim_pool", 5),
    (val% «verify_tables» "block_index_mle", 165), (val% «verify_tables» "gkr_leaves", 3),
    (val% «verify_tables» "bc_point", 4)]

/-- The buffers, as pointers and lengths. -/
def vtBufsB (σ : Val) : List (E × ℕ) := vtBufsBIdx.map fun q ↦ (σ (.n q.1), q.2)

/-- **What the bus sides need.** -/
structure VtBHyp (rd : Reader) (wo : ℕ → E) (args : List E) (D : VtBIn) : Prop where
  hl : args.length = 17
  hlow : LowDefB 14 rd
  hml : D.point.length < 33
  hlmμ : D.lm ≤ D.point.length
  h19 : 19 ≤ D.point.length
  hr : D.rows.length = 6
  hτμ : ∀ t < 6, vtHt D.rows t ≤ D.point.length
  hmu : args.getD 5 0 = gen ^ D.point.length
  hz : ReadsAt rd (args.getD 4 0) D.point
  hwl : D.weights.length = 16
  hW : ReadsAt rd (args.getD 9 0) D.weights
  hxl : D.xs.length = 5
  hbl : D.w.length = 10
  hcur : ReadsAt rd (args.getD 1 0) (D.xs ++ D.w)
  hpool : ∀ i < 5, LoadHolds rd (args.getD 11 0) i (D.xs.getD i 0)
  hll : D.leaves.length = 3
  hleaves : ReadsAt rd (args.getD 14 0) D.leaves
  /-- `idxc_tab` holds the index MLE's factors. -/
  hidxc : ReadsAt rd (args.getD 13 0) vtIdxcW
  /-- `fs0`'s capacity cells, `KECCAK` cells. -/
  hcap : ∀ i < 5, ∃ v, LoadHolds rd (args.getD 0 0) (8 + i) v ∧ v.limb 2 = 0
  /-- The second permutation's run at its `frameAddr` pointer. -/
  hfa : ∀ k < 13, LoadHolds rd (vtσ rd wo args (.n (val% «verify_tables» "bfs0@1~4"))) k (vtσ rd wo args (.n
  ((val% «verify_tables» "nxt[0]@2") + k)))
  /-- `bc_point` holds the slot point the share's permutation and rounds return. -/
  hpt : ReadsAt rd (args.getD 15 0) (vtBcPt (vtσ rd wo args))
  /-- The earlier statements' values (`vtS_complete`). -/
  ekb : ∀ i < 8, vtσ rd wo args (.n ((val% «verify_tables» "kb[0]") + i)) = gen ^ ([0,
  D.lm] ++ vtTauList (vtHt D.rows)).getD i 0
  eoP : ∀ x < 58, vtσ rd wo args (.n (vtBoffV x)) =
    gen ^ (stackOffsets (vtSizesP D.lm (vtHt D.rows))).1.getD x 0
  eoC : ∀ x < 49, vtσ rd wo args (.n (vtBoffV (116 + x))) =
    gen ^ (stackOffsets (vtSizesC (vtHt D.rows))).1.getD x 0
  eSh : ∀ t < 6, vtσ rd wo args (.n (vtShLen t)) = gen ^ (D.point.length - vtHt D.rows t)
  e699 : vtσ rd wo args (.n (val% «verify_tables» "zeta1")) = wo (val% «verify_tables» "zeta1")
  eSp : ∀ t < 6, vtσ rd wo args (.n (vtEqV t)) = wo (vtShV t + 11) ∧
    vtσ rd wo args (.n (vtGV t)) = wo (vtShV t + 15)
  hpw : ∀ t < 6, vtσ rd wo args (.n (vtPadV t)) =
    paddingWeight (D.point.take (vtHt D.rows t)) (vtRw D.rows t)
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
  hbitsF : ∀ b < 3, ReadsAt rd (wo (vtFwW b + 6))
    (offBits ((stackOffsets (vtSizesP D.lm (vtHt D.rows))).1.getD b 0))
  hdigP : ∀ i < 55, ReadsAt rd (wo (vtPushSel.getD i default).2.2.1)
    (offDigits ((stackOffsets (vtSizesP D.lm (vtHt D.rows))).1.getD (3 + i) 0)
      (vtHt D.rows (vtPushSel.getD i default).2.2.2.1))
  hdigC : ∀ i < 49, ReadsAt rd (wo (vtCountSel.getD i default).2.2.1)
    (offDigits ((stackOffsets (vtSizesC (vtHt D.rows))).1.getD i 0)
      (vtHt D.rows (vtCountSel.getD i default).2.2.2.1))
  /-- The callees' returns. -/
  hwF : ∀ b < 3, wo (vtFwW b + 10) =
      blockSel (vtSizesP D.lm (vtHt D.rows)) D.point.length b D.point ∧
    wo (vtFwW b + 11) = gen ^ (stackOffsets (vtSizesP D.lm (vtHt D.rows))).1.getD b 0
  hwP : ∀ i < 55, wo (vtSelE (vtPushSel.getD i default).2.2.1 (vtPushSel.getD i default).2.2.2.1) =
      blockSel (vtSizesP D.lm (vtHt D.rows)) D.point.length (3 + i) D.point ∧
    wo (vtSelE (vtPushSel.getD i default).2.2.1 (vtPushSel.getD i default).2.2.2.1 + 1) =
      gen ^ (stackOffsets (vtSizesP D.lm (vtHt D.rows))).1.getD (3 + i) 0
  hwC : ∀ i < 49, wo (vtSelE (vtCountSel.getD i default).2.2.1
      (vtCountSel.getD i default).2.2.2.1) =
      blockSel (vtSizesC (vtHt D.rows)) D.point.length i D.point ∧
    wo (vtSelE (vtCountSel.getD i default).2.2.1 (vtCountSel.getD i default).2.2.2.1 + 1) =
      gen ^ (stackOffsets (vtSizesC (vtHt D.rows))).1.getD i 0
  hwI : wo (val% «verify_tables» "coord_val@1") = indexMle (D.point.take D.lm) ∧ wo
    (val% «verify_tables» "coord_val@2") = indexMle (D.point.take 19)
  /-- The rounds' returns: each round's next pointer, cursor, claim and challenge. -/
  hT1 : B1.MeaningPlainRound rd [vtσ rd wo args (.n (val% «verify_tables» "bfs0@1~4")),
    vtσ rd wo args (.n (val% «verify_tables» "bfs0@1~6")), vtσ rd wo args (.n (val% «verify_tables» "bc_claim@1"))]
    [vtσ rd wo args (.n (val% «verify_tables» "bfs0@1")), vtσ rd wo args (.n (val% «verify_tables» "cursor@2")),
    vtσ rd wo args (.n (val% «verify_tables» "bc_claim@2")), vtσ rd wo args (.n (val% «verify_tables» "bc_r@1"))]
  hT2 : B1.MeaningPlainRound rd [vtσ rd wo args (.n (val% «verify_tables» "bfs0@1")),
    vtσ rd wo args (.n (val% «verify_tables» "cursor@2")), vtσ rd wo args (.n (val% «verify_tables» "bc_claim@2"))]
    [vtσ rd wo args (.n (val% «verify_tables» "bfs0@2")), vtσ rd wo args (.n (val% «verify_tables» "cursor@3")),
    vtσ rd wo args (.n (val% «verify_tables» "bc_claim@3")), vtσ rd wo args (.n (val% «verify_tables» "bc_r@2"))]
  hT3 : B1.MeaningPlainRound rd [vtσ rd wo args (.n (val% «verify_tables» "bfs0@2")),
    vtσ rd wo args (.n (val% «verify_tables» "cursor@3")), vtσ rd wo args (.n (val% «verify_tables» "bc_claim@3"))]
    [vtσ rd wo args (.n (val% «verify_tables» "bfs0@3")), vtσ rd wo args (.n (val% «verify_tables» "cursor@4")),
    vtσ rd wo args (.n (val% «verify_tables» "bc_claim@4")), vtσ rd wo args (.n (val% «verify_tables» "bc_r@3"))]
  /-- The slot sumcheck's last claim is accepted (`bytecodeShare`'s check). -/
  hacc : vtσ rd wo args (.n (val% «verify_tables» "bc_claim@4")) = dot (eqKernel (vtBcPt
    (vtσ rd wo args))) D.weights * vtσ rd wo args (.n (val% «verify_tables» "x@9"))
  /-- The cursor after the rounds, the value's (`14` words on). -/
  hc4 : vtσ rd wo args (.n (val% «verify_tables» "cursor@4")) = args.getD 1 0 * gen ^ 14
  /-- The bytecode's size. -/
  hbc : D.bc.length = 2 ^ 23

theorem vtB_loads_check : ((vtPre.drop (pos% «verify_tables» "block_index_mle")).take
    (span% «verify_tables» "block_index_mle" "g_zc_n")).all (fun s ↦ match s with
    | .atom (.load _ p off) => decide (p = .n (val% «verify_tables» "cursor@4")) ||
        vtBufsBIdx.any fun q ↦ decide (p = .n q.1) && decide (off < q.2)
    | _ => true) = true := by simp only [vtPre_drop]; decide +kernel

theorem vtB_load1897 : ∀ d off,
    Stmt.atom (.load d (.n (val% «verify_tables» "cursor@4")) off) ∈ (vtPre.drop
    (pos% «verify_tables» "block_index_mle")).take (span% «verify_tables» "block_index_mle" "g_zc_n") →
    off = 0 := by
  have h : ((vtPre.drop (pos% «verify_tables» "block_index_mle")).take
      (span% «verify_tables» "block_index_mle" "g_zc_n")).all (fun s ↦ match s with
      | .atom (.load _ p off) => !decide (p = .n (val% «verify_tables» "cursor@4")) || decide (off = 0)
      | _ => true) = true := by simp only [vtPre_drop]; decide +kernel
  intro d off hm
  have := List.all_eq_true.mp h _ hm
  simpa using this

/-- **Every load of the bus sides reads inside `vtBufsB`**, the value's read through the cursor
after the rounds (`g^14` words on) included. -/
theorem vtB_loadsInBuf (σ : Val) (h1897 : σ (.n (val% «verify_tables» "cursor@4")) = σ (.n
    (val% «verify_tables» "cursor@1")) * gen ^ 14) :
    LoadsInBuf σ (vtBufsB σ) ((vtPre.drop (pos% «verify_tables» "block_index_mle")).take
    (span% «verify_tables» "block_index_mle" "g_zc_n")) := by
  intro d p off hm
  have := List.all_eq_true.mp vtB_loads_check _ hm
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at this
  rcases this with rfl | ⟨q, hq, rfl, hoff⟩
  · have h0 := vtB_load1897 d off hm
    subst h0
    exact ⟨(σ (.n (val% «verify_tables» "cursor@1")), 15), by simp [vtBufsB, vtBufsBIdx], 14, h1897, by norm_num⟩
  · exact vt_inBuf_direct (List.mem_map.mpr ⟨q, hq, rfl⟩) hoff

end
end LeanVM.Guest.B1.Tables
