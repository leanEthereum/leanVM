/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.PqPre

  A level's query records and tables at every honest instance of `lean_pcs_queries` (`pqPre_all`),
  carried down from the level that had `level_positions` write them.
-/

module

import LeanVM.Guest.CoreMode.Fam.RefAll
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.ShapeQ
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.SiteX
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_queries.PqQDefs
public import LeanVM.Guest.B1.LeanPcs.LevelBody
public import LeanVM.Guest.Memory.GuestLoops.Data
public import LeanVM.Guest.CoreMode.Fam.TermDefs
import LeanVM.Guest.B1.LeanPcs.LevelParts
import LeanVM.Guest.CoreMode.Fn.verify_bus_gkr.GlCaller
import LeanVM.Guest.EndExecW
import LeanVM.Guest.CoreMode.Fn.open_stacked.LqQ
import Mathlib.Tactic.NormNum
public import LeanVM.Guest.CoreMode.Fam.PRef
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.lean_pcs_level__L
import LeanVM.Guest.Data.ValNames.lean_pcs_final
import LeanVM.Guest.Data.Consts
import LeanVM.Core.Value.Bits
import LeanVM.Guest.Program.LeanPcsOpeningProofs

/-!
# The level's records at `lean_pcs_queries`

`PqPre` (`CoreMode/Fn/lean_pcs_queries/PqQDefs.lean`) asks, at an instance of
`lean_pcs_queries__L{base}_L{w}`, the count `n_g = g^n`, the level's `n` query records decoding positions
of depth `QW · w + cd` (`QueryRecsOk`) and the split tables at `tabs`. `pqPre_all` gives it at every
honest instance, by `Res.insts_down`:

* at a level's instance (`lean_pcs_level__L1_L6`, `lean_pcs_level__L0_L5`, `lean_pcs_final`) the shape record gives
  its row (`ShapeQ`); its dispatch on the row's pair entered `level_positions` at the row's depths
  on its squeezes, whose relation gives the records (`level_recs`, by
  `B1.LeanPcs.level_positions_recs`);
* the level passes its `queries` and `tabs` to its tree, with the row's counts (`RecAt`);
* the tree's dispatch on `wsel = g^(windows - 1)` enters `lean_pcs_queries` at the row's windows, on the
  same `queries`, `tabs` and `n_g` (`tree_pq`, a site that knows its dispatch, `SiteX.lean`).

The tables at a level's `tabs` are assumed (`TabsAll`): they come down from `main`'s
`exponent_tables` through `verify_lean_pcs_statement`, `lean_pcs_claim_opening_proof` and `lean_pcs_open`, every
step passing the same word.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
    LeanVM.Guest.B1
open LeanVM.Guest.B1.LeanPcs LeanPcs
open LeanVM.Core.Value (gen_pow_inj)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **The window and split tables at a level's `tabs`**, at an instance of a level's function. -/
def TabsQ (r : PRef) (J : Inst) : Prop :=
  ∀ f σ bufs kids, J.t = .node f σ bufs kids →
    (f = fn_idx% «lean_pcs_level__L1_L6» ∨ f = fn_idx% «lean_pcs_level__L0_L5» →
      WinTabs r.img.read (σ (.n (param% lean_pcs_level "tabs"))) ∧
        SplitTabs r.img.read (σ (.n (param% lean_pcs_level "tabs")))) ∧
    (f = fn_idx% «lean_pcs_final» →
      WinTabs r.img.read (σ (.n (param% lean_pcs_final "tabs"))) ∧
        SplitTabs r.img.read (σ (.n (param% lean_pcs_final "tabs"))))

/-- **The tables at every honest instance of a level's function**: what `pqPre_all` assumes of the
chain from `main`. -/
def TabsAll : Prop :=
  ∀ {r : PRef}, r.Ok → ∀ J ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, TabsQ r J

/-- **A tree's level**: its row's counts, its queries' records and the split tables. -/
def RecAt (rd : Reader) (σ : Val) (n l : ℕ) : Prop :=
  TreeAt σ n l ∧
    QueryRecsOk rd (σ (.n (param% lean_pcs_tree "queries"))) (levelQueries n l) (levelDepth n l)
        (levelCapDepth n l) ∧
    SplitTabs rd (σ (.n (param% lean_pcs_tree "tabs")))

/-- **The level's records carried to its tree and to `lean_pcs_queries`.** -/
def RecQ (r : PRef) (J : Inst) : Prop :=
  (∀ σ bufs kids, J.t = .node fn_idx% «lean_pcs_tree__L1_L6» σ bufs kids → ∃ n l,
      RecAt r.img.read σ n l) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «lean_pcs_tree__L0_L5» σ bufs kids → ∃ n l,
      RecAt r.img.read σ n l) ∧
  PqPre r J

/-- A level's dispatch on its pair enters `level_positions` on its `queries`, its `tabs` and its
squeezes `stored · g^2`, the pair and `stored` loaded from its cells. -/
noncomputable def positionsB (fn : Fn) (ls tabs pairV storedV sqzV queriesV : ℕ) : Bool :=
  scanDisp (fun x fs args _ ↦ Memory.vBeq x (.n pairV) && decide (fs = positionsArms) &&
    match args with
    | [_, _, q, t, s] =>
        Memory.vBeq q (.n queriesV) && Memory.vBeq t (.n tabs) && Memory.vBeq s (.n sqzV)
    | _ => false) fn.body &&
  loadIs (Res.topAtoms fn.body) (.n pairV) (.n ls) lsPair &&
  loadIs (Res.topAtoms fn.body) (.n storedV) (.n ls) lsSqz &&
  prodIs (Res.topAtoms fn.body) (.n sqzV) (.n storedV) (.n storedV) 0 2

/-- A level passes its tree its `queries` and its `tabs`. -/
def treeArgsB (queriesV tabs : ℕ) (args : List V) : Bool :=
  match args[param% lean_pcs_tree "queries"]?, args[param% lean_pcs_tree "tabs"]? with
  | some q, some t => Memory.vBeq q (.n queriesV) && Memory.vBeq t (.n tabs)
  | _, _ => false

/-- A tree of base `b` calls `lean_pcs_queries` only by its dispatch on `wsel`, the callee at place `j`
the one of `j + 1` windows, on its `queries`, `tabs` and `n_g`. -/
def treeQueriesB (b : ℕ) (o : Option (V × ℕ)) (f : FnId) (args : List V) : Bool :=
  !pqNames.contains f || match o with
    | some (x, j) =>
        Memory.vBeq x (.n (param% lean_pcs_tree "wsel")) && Nat.blt j 4 && f == pqName b (j + 1) &&
        (match args[3]?, args[4]?, args[5]? with
          | some q, some t, some m => Memory.vBeq q (.n (param% lean_pcs_tree "queries")) &&
              Memory.vBeq t (.n (param% lean_pcs_tree "tabs")) && Memory.vBeq m
                  (.n (param% lean_pcs_tree "n_g"))
          | _, _, _ => false)
    | none => false

end

public section

/-! ## The bodies' checks -/

theorem level1_positions :
    positionsB (fn% «lean_pcs_level__L1_L6») (param% lean_pcs_level "ls") (param% lean_pcs_level "tabs")
    (valf% «lean_pcs_level» "pair") (valf% «lean_pcs_level» "stored") (valf% «lean_pcs_level» "sqz_g")
    (valf% «lean_pcs_level» "queries") = true ∧
    Res.sitesB (fun f args _ ↦ f != fn_idx% «lean_pcs_tree__L1_L6» ||
      treeArgsB (valf% «lean_pcs_level» "queries") (param% lean_pcs_level "tabs") args)
          (fn% «lean_pcs_level__L1_L6»).body = true := by
  decide +kernel

theorem level0_positions :
    positionsB (fn% «lean_pcs_level__L0_L5») (param% lean_pcs_level "ls") (param% lean_pcs_level "tabs")
    (valf% «lean_pcs_level» "pair") (valf% «lean_pcs_level» "stored") (valf% «lean_pcs_level» "sqz_g")
    (valf% «lean_pcs_level» "queries") = true ∧
    Res.sitesB (fun f args _ ↦ f != fn_idx% «lean_pcs_tree__L0_L5» ||
      treeArgsB (valf% «lean_pcs_level» "queries") (param% lean_pcs_level "tabs") args)
          (fn% «lean_pcs_level__L0_L5»).body = true := by
  decide +kernel

theorem final_positions :
    positionsB (fn% «lean_pcs_final») (param% lean_pcs_final "ls") (param% lean_pcs_final "tabs")
    (val% «lean_pcs_final» "pair") (val% «lean_pcs_final» "stored") (val% «lean_pcs_final» "sqz_g")
    (val% «lean_pcs_final» "queries") = true ∧
    Res.sitesB (fun f args _ ↦ f != fn_idx% «lean_pcs_tree__L0_L5» ||
      treeArgsB (val% «lean_pcs_final» "queries") (param% lean_pcs_final "tabs") args)
          (fn% «lean_pcs_final»).body = true := by
  decide +kernel

theorem tree_queries :
    sitesXB (fun o f args _ ↦ treeQueriesB 1 o f args) (fn% «lean_pcs_tree__L1_L6»).body = true ∧
    sitesXB (fun o f args _ ↦ treeQueriesB 0 o f args) (fn% «lean_pcs_tree__L0_L5»).body = true := by
  decide +kernel

/-- Where a tree's `queries` and `tabs` sit among its parameters. -/
theorem tree_params :
    ((fn% «lean_pcs_tree__L1_L6»).params[param% lean_pcs_tree "queries"]? =
        some (.n (param% lean_pcs_tree "queries")) ∧
      (fn% «lean_pcs_tree__L1_L6»).params[param% lean_pcs_tree "tabs"]? =
          some (.n (param% lean_pcs_tree "tabs"))) ∧
    ((fn% «lean_pcs_tree__L0_L5»).params[param% lean_pcs_tree "queries"]? =
        some (.n (param% lean_pcs_tree "queries")) ∧
      (fn% «lean_pcs_tree__L0_L5»).params[param% lean_pcs_tree "tabs"]? =
          some (.n (param% lean_pcs_tree "tabs"))) := by
  decide +kernel

/-- `lean_pcs_queries`' specialisations: each called by the tree of its base, no loop helper, not `main`,
and distinct by base and windows. -/
theorem pq_names : ∀ b ≤ 1, ∀ w, 1 ≤ w → w ≤ 4 → pqNames.contains (pqName b w) = true ∧
    Res.glCallers.lookup (pqName b w) =
      some [if b = 1 then fn_idx% «lean_pcs_tree__L1_L6» else fn_idx% «lean_pcs_tree__L0_L5»] ∧
    (Data.loopsJ (pqName b w - 1)).1 = false ∧ pqName b w ≠ fn_idx% «main» ∧
    ∀ b' ≤ 1, ∀ w', 1 ≤ w' → w' ≤ 4 → pqName b w = pqName b' w' → b = b' ∧ w = w' := by
  decide +kernel

/-- The bounds of the guest's constants `PqRecs` asks. -/
theorem pq_consts :
    2 ≤ leanPcsCapMin ∧ leanPcsCapMin + leanPcsCaps ≤ 9 ∧ leanPcsWindows ≤ 4 ∧ leanPcsQBits ≤ 32 ∧ leanPcsPairs ≤ 64 := by
  decide

/-! ## A level's records -/

/-- **A level's query records**, at its honest instance: its dispatch on the row's pair entered
`level_positions` at the row's depths, on its squeezes. -/
theorem level_recs {r : PRef} (hr : r.Ok) {I : Inst}
    (hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T) {f : FnId} {σ : Val} {bufs : List ℕ}
    {kids : List Tree} (ht : I.t = .node f σ bufs kids) {fn : Fn}
    (hf : coreProgram.find? f = some fn) {ls tabs pairV storedV sqzV queriesV : ℕ}
    (hb : positionsB fn ls tabs pairV storedV sqzV queriesV = true) {n l : ℕ}
    (hq : LevelAt r.img.read (σ (.n ls)) n l) (hwt : WinTabs r.img.read (σ (.n tabs))) :
    QueryRecsOk r.img.read (σ (.n queriesV)) (levelQueries n l) (levelDepth n l)
    (levelCapDepth n l) := by
  obtain ⟨h16, h32, hl, hsh⟩ := hq.shape
  obtain ⟨args, rets, hv⟩ := inst_valid' hr hI ht
  obtain ⟨fn', hf', -, es, vs, hw, -, hh, hk⟩ := hv
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
  have hat := atoms_hold hw hh
  simp only [positionsB, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨hd, hp⟩, hs⟩, hm⟩ := hb
  obtain ⟨x, fs, as, rs, hpx, j, hj, hx, hev⟩ := scanDisp_sound hd hw
  rw [Bool.and_eq_true, Bool.and_eq_true] at hpx
  obtain ⟨⟨hxv, hfs⟩, hargs⟩ := hpx
  obtain rfl := Memory.vBeq_iff.mp hxv
  obtain rfl : fs = positionsArms := of_decide_eq_true hfs
  obtain ⟨-, -, -, hSqz, -, hPair, -⟩ := hsh
  have hrow := levelTables h16 h32 hl
  have hPlt := hrow.pair_lt
  have hPD := hrow.pairDepth_eq
  have hPC := hrow.pairCap_eq
  obtain ⟨-, -, -, -, hP64⟩ := pq_consts
  -- the pair
  have hpair : σ (.n pairV) = gen ^ levelPair n l := loadHolds_unique (loadIs_sound hp hat) hPair
  rw [length_positionsArms] at hj
  have hjp : j = levelPair n l := by
    refine gen_pow_inj (by omega) (by omega) ?_
    rw [Value.gen_pow_eq_ofK, ← hx, hpair]
  subst hjp
  -- the squeezes
  have hsq : σ (.n sqzV) = gen ^ levelSqueezes n l := by
    rw [prodIs_sound hm hat, loadHolds_unique (loadIs_sound hs hat) hSqz, pow_zero,
        mul_one, ← pow_add]
    congr 1
    have := levelSqueezes_two h16 h32 hl
    omega
  -- the callee's relation
  have hrel := Tree.KidsValid.rel σ kids (calls es) hk _ (mem_calls_of_call hev) rfl
  have harm : positionsArms[levelPair n l] =
      specId levelPositionsS [levelDepth n l, levelCapDepth n l] := by
    have e : positionsArms[levelPair n l] =
        specId levelPositionsS [pairDepth (levelPair n l), pairCap (levelPair n l)] := by
      simp [positionsArms]
    rw [e]
    have hdP : pairDepth (levelPair n l) = levelDepth n l := hPD
    have hcP : pairCap (levelPair n l) = levelCapDepth n l := hPC
    rw [hdP, hcP]
  split at hargs
  · rename_i w0 f0 q t s
    simp only [Bool.and_eq_true] at hargs
    obtain ⟨⟨hq', ht'⟩, hs'⟩ := hargs
    obtain rfl := Memory.vBeq_iff.mp hq'
    obtain rfl := Memory.vBeq_iff.mp ht'
    obtain rfl := Memory.vBeq_iff.mp hs'
    have hrel' :
        coreProgram.Rel r.img.read (specId levelPositionsS [levelDepth n l, levelCapDepth n l])
        [σ w0, σ f0, σ (.n queriesV), σ (.n tabs), gen ^ levelSqueezes n l] (rs.map σ) := by
      rw [← harm, ← hsq]
      exact hrel
    exact level_positions_recs h16 h32 hl r.img
      (le_trans hr.log28 (by norm_num)) rfl hwt hrel'
  · cases hargs

/-! ## The steps -/

section

variable {r : PRef} {I J : Inst} {fI : FnId} {σI : Val} {fnI : Fn} {es : List Ev}
    {vs : List V} {c : Call}

/-- A level passes its row's counts, its queries' records and the split tables to its tree. -/
theorem level_rec (hr : r.Ok) (K : KidCtx r I J fI σI fnI es vs c)
    {ls tabs pairV storedV sqzV queriesV : ℕ}
    (hb : positionsB fnI ls tabs pairV storedV sqzV queriesV = true)
    (hsite : treeArgsB queriesV tabs c.args = true)
    (htree : levelTreeB fnI ls c.args = true) {n l : ℕ}
    (hq : LevelAt r.img.read (σI (.n ls)) n l)
    (htabs : WinTabs r.img.read (σI (.n tabs)) ∧ SplitTabs r.img.read (σI (.n tabs)))
    {g : FnId} {fn : Fn}
    (hfn : coreProgram.find? g = some fn)
    (hv : fn.params[param% lean_pcs_tree "n_g"]? = some (.n (param% lean_pcs_tree "n_g")) ∧
      fn.params[param% lean_pcs_tree "capsel"]? = some (.n (param% lean_pcs_tree "capsel")) ∧
      fn.params[param% lean_pcs_tree "wsel"]? = some (.n (param% lean_pcs_tree "wsel")))
    (hv' : fn.params[param% lean_pcs_tree "queries"]? = some (.n (param% lean_pcs_tree "queries")) ∧
      fn.params[param% lean_pcs_tree "tabs"]? = some (.n (param% lean_pcs_tree "tabs")))
    {σ : Val} {bufs : List ℕ} {kids : List Tree} (hJt : J.t = .node g σ bufs kids) :
    RecAt r.img.read σ n l := by
  obtain ⟨bufsI, kidsI, hIt⟩ := K.hIt
  have hrecs := level_recs hr K.hI hIt K.hfI hb hq htabs.1
  unfold treeArgsB at hsite
  split at hsite
  · rename_i q t hq' ht'
    rw [Bool.and_eq_true] at hsite
    obtain rfl := Memory.vBeq_iff.mp hsite.1
    obtain rfl := Memory.vBeq_iff.mp hsite.2
    refine ⟨level_tree K htree hq hfn hv hJt, ?_, ?_⟩
    · rw [K.words hJt hfn hv'.1 hq']
      exact hrecs
    · rw [K.words hJt hfn hv'.2 ht']
      exact htabs.2
  · cases hsite

/-- A tree enters `lean_pcs_queries` at its row's windows, on its queries, tables and count. -/
theorem tree_pq (K : KidCtx r I J fI σI fnI es vs c) {b : ℕ} (hb : b ≤ 1)
    (hsite : sitesXB (fun o f args _ ↦ treeQueriesB b o f args) fnI.body = true) {n l : ℕ}
    (hq : RecAt r.img.read σI n l) {base w : ℕ} (hbase : base ≤ 1) (hw1 : 1 ≤ w) (hw4 : w ≤ 4)
    {σ : Val} {bufs : List ℕ} {kids : List Tree} (hJt : J.t = .node (pqName base w) σ bufs kids) :
    ∃ n cd, 1 ≤ n ∧ σ pqmN = gen ^ n ∧ PqRecs r.img.read w (σ pqmQueries) (σ pqmTabs) n cd := by
  obtain ⟨⟨h16, h32, hl, hn, -, hws⟩, hrecs, hsplit⟩ := hq
  have hrow := levelTables h16 h32 hl
  have hc1 := hrow.capMin_le
  have hc2 := hrow.capDepth_lt
  have hW1 := hrow.windows_pos
  have hW4 := hrow.windows_le
  have hdepth := hrow.depth_eq
  obtain ⟨hcm, hcc, hwn, -, -⟩ := pq_consts
  have hcf := K.callee hJt
  obtain ⟨o, ho, hsel⟩ := calls_sitesX hsite K.hw c K.hc
  obtain ⟨hmem, -, -, -, hinj⟩ := pq_names base hbase w hw1 hw4
  replace ho : treeQueriesB b o c.f c.args = true := ho
  unfold treeQueriesB at ho
  rw [hcf, hmem, Bool.not_true, Bool.false_or] at ho
  split at ho
  · rename_i x j
    simp only [Bool.and_eq_true, beq_iff_eq] at ho
    obtain ⟨⟨⟨hx, hj⟩, hf⟩, hargs⟩ := ho
    obtain rfl := Memory.vBeq_iff.mp hx
    have hj4 : j < 4 := by simpa only [Nat.blt_eq] using hj
    -- the windows: the dispatch's place is the row's windows less one
    have hjw : j = levelWindows n l - 1 := by
      refine gen_pow_inj (by omega) (by omega) ?_
      rw [Value.gen_pow_eq_ofK, ← hsel _ _ rfl, hws]
    obtain ⟨rfl, rfl⟩ := hinj b hb (j + 1) (by omega) (by omega) hf
    obtain ⟨⟨fm, hfm, hpm, -⟩, -⟩ := leanPcsQueries_shape hbase hw1 hw4
    split at hargs
    · rename_i q t m hq' ht' hm'
      simp only [Bool.and_eq_true] at hargs
      obtain ⟨⟨h1, h2⟩, h3⟩ := hargs
      obtain rfl := Memory.vBeq_iff.mp h1
      obtain rfl := Memory.vBeq_iff.mp h2
      obtain rfl := Memory.vBeq_iff.mp h3
      refine ⟨levelQueries n l, levelCapDepth n l, levelQueries_pos h16 h32 hl, ?_, ?_,
          ?_, ?_, ?_, ?_⟩
      · rw [K.words hJt hfm (k := 5) (by rw [hpm]; rfl) hm']
        exact hn
      · exact levelQueries_lt h16 h32 hl
      · omega
      · omega
      · have hj1 : j + 1 = levelWindows n l := by omega
        rw [K.words hJt hfm (k := 3) (by rw [hpm]; rfl) hq',
          show qw * (j + 1) + levelCapDepth n l = levelDepth n l by
            rw [hj1, ← hdepth, Nat.add_comm]]
        exact hrecs
      · rw [K.words hJt hfm (k := 4) (by rw [hpm]; rfl) ht']
        exact hsplit
    · cases hargs
  · cases ho

end

/-- **The level's records pass down a call.** -/
theorem recQ_step (hS : ShapeSound) (hT : TabsAll) {r : PRef} (hr : r.Ok) :
    Res.KidStep coreProgram r.img.read r.H (honestInsts coreProgram r.fs r.H r.hdr r.T)
    (RecQ r) := by
  intro I hI fI σI bufsI kidsI hIt fnI hfI es vs hw hh i c J hci hJS hk _ _ hname hval hph hQ
  have K : KidCtx r I J fI σI fnI es vs c :=
      ⟨hI, hJS, ⟨bufsI, kidsI, hIt⟩, hfI, hw, hh, ⟨i, hci⟩, hname, hval, hph⟩
  obtain ⟨⟨hno, hnl1, hnl0, hnf, hng, hnt1, hnt0⟩, -, hpt1, hpt0⟩ := shape_params
  obtain ⟨-, -, -, -, -, -, ct1, ct0⟩ := shape_callers
  obtain ⟨hq1, hq0⟩ := tree_params
  obtain ⟨-, -, ql1, ql0, -, qf, -, -⟩ := shapeQ_all hS hr I hI
  have hTI := hT hr I hI _ _ _ _ hIt
  obtain ⟨r1, r0, -⟩ := hQ
  refine ⟨?_, ?_, ?_⟩
  · -- level `0`'s tree
    intro σ bufs kids hJt
    have hcf := K.callee hJt
    obtain rfl := K.caller hcf ct1 (find% «lean_pcs_tree__L1_L6») hnt1
    obtain rfl : fnI = fn% «lean_pcs_level__L1_L6» :=
        Option.some.inj (hfI.symm.trans (find% «lean_pcs_level__L1_L6»))
    obtain ⟨n, hq⟩ := ql1 σI bufsI kidsI hIt
    have hs1 := Res.calls_sites level1_positions.2 hw c K.hc
    rw [hcf, bne_self_eq_false, Bool.false_or] at hs1
    have hs2 := Res.calls_sites level1_sites hw c K.hc
    rw [hcf, bne_self_eq_false, Bool.false_or] at hs2
    exact ⟨n, 0, level_rec hr K level1_positions.1 hs1 hs2 hq (hTI.1 (.inl rfl))
      (find% «lean_pcs_tree__L1_L6») hpt1 hq1 hJt⟩
  · -- a later level's tree
    intro σ bufs kids hJt
    have hcf := K.callee hJt
    rcases gl_caller hfI hw K.hc ct0 hcf with h | ⟨rfl, hl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · obtain rfl : fnI = fn% «lean_pcs_level__L0_L5» :=
          Option.some.inj (hfI.symm.trans (find% «lean_pcs_level__L0_L5»))
        obtain ⟨n, l, -, -, hq⟩ := ql0 σI bufsI kidsI hIt
        have hs1 := Res.calls_sites level0_positions.2 hw c K.hc
        rw [hcf, bne_self_eq_false, Bool.false_or] at hs1
        have hs2 := Res.calls_sites level0_sites hw c K.hc
        rw [hcf, bne_self_eq_false, Bool.false_or] at hs2
        exact ⟨n, l, level_rec hr K level0_positions.1 hs1 hs2 hq (hTI.1 (.inr rfl))
          (find% «lean_pcs_tree__L0_L5») hpt0 hq0 hJt⟩
      · obtain rfl := List.mem_singleton.mp h
        obtain rfl : fnI = fn% «lean_pcs_final» := Option.some.inj (hfI.symm.trans (find% «lean_pcs_final»))
        obtain ⟨n, hq, -⟩ := qf σI bufsI kidsI hIt
        have hs1 := Res.calls_sites final_positions.2 hw c K.hc
        rw [hcf, bne_self_eq_false, Bool.false_or] at hs1
        have hs2 := Res.calls_sites final_sites hw c K.hc
        rw [hcf, bne_self_eq_false, Bool.false_or] at hs2
        exact ⟨n, levelCount n - 1, level_rec hr K final_positions.1 hs1 hs2 hq (hTI.2 rfl)
          (find% «lean_pcs_tree__L0_L5») hpt0 hq0 hJt⟩
    · obtain rfl := Option.some.inj (hfI.symm.trans (find% «lean_pcs_tree__L0_L5»))
      rw [hnt0] at hl
      cases hl
  · -- `lean_pcs_queries`, from the tree of its base
    intro f σ bufs kids hJt base hbase w hw1 hw4 hfw
    subst hfw
    have hcf := K.callee hJt
    obtain ⟨-, hL, hnl, -, -⟩ := pq_names base hbase w hw1 hw4
    have hcaller :
        fI = if base = 1 then fn_idx% «lean_pcs_tree__L1_L6» else fn_idx% «lean_pcs_tree__L0_L5» := by
      rcases gl_caller hfI hw K.hc hL hcf with h | ⟨rfl, hl⟩
      · exact List.mem_singleton.mp h
      · -- `lean_pcs_queries` is no loop helper
        rw [loop_eq_loopsJ hfI, hnl] at hl
        cases hl
    split_ifs at hcaller with hb1
    · subst hcaller
      obtain rfl : fnI = fn% «lean_pcs_tree__L1_L6» :=
          Option.some.inj (hfI.symm.trans (find% «lean_pcs_tree__L1_L6»))
      obtain ⟨n, l, hq⟩ := r1 σI bufsI kidsI hIt
      exact tree_pq K (b := 1) le_rfl tree_queries.1 hq hbase hw1 hw4 hJt
    · subst hcaller
      obtain rfl : fnI = fn% «lean_pcs_tree__L0_L5» :=
          Option.some.inj (hfI.symm.trans (find% «lean_pcs_tree__L0_L5»))
      obtain ⟨n, l, hq⟩ := r0 σI bufsI kidsI hIt
      exact tree_pq K (b := 0) (Nat.zero_le _) tree_queries.2 hq hbase hw1 hw4 hJt

/-- **The level's records at every honest instance.** -/
theorem recQ_all (hS : ShapeSound) (hT : TabsAll) {r : PRef} (hr : r.Ok) :
    ∀ J ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, RecQ r J := by
  refine insts_all hr (recQ_step hS hT hr) fun J hm ↦ ⟨?_, ?_, ?_⟩
  · intro σ bufs kids hJt
    exact absurd (hm _ _ _ _ hJt) (by decide)
  · intro σ bufs kids hJt
    exact absurd (hm _ _ _ _ hJt) (by decide)
  · intro f σ bufs kids hJt base hbase w hw1 hw4 hfw
    exact absurd (hfw.symm.trans (hm _ _ _ _ hJt)) (pq_names base hbase w hw1 hw4).2.2.2.1

/-- **`PqPre` at every honest instance**: the level's count, records and tables at `lean_pcs_queries`,
given `lean_pcs_shape`'s meaning and the tables at the levels' `tabs`. -/
theorem pqPre_all (hS : ShapeSound) (hT : TabsAll) {r : PRef} (hr : r.Ok) :
    ∀ J ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, PqPre r J := by
  intro J hJ
  obtain ⟨-, -, h⟩ := recQ_all hS hT hr J hJ
  exact h

end

end LeanVM.Guest.EndExec
