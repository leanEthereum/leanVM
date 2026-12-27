/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.StreamSem

  The semantic contracts' obligations (`CoreMode.SemF`) of the functions that read a leanPCS
  opening proof's stream and of `lean_pcs_open`, which enters them.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.Data
public import LeanVM.Guest.CoreMode.Gen.FnData
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.SemSites
public import LeanVM.Guest.EndExecCoreFn
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.ShapeDefs
import LeanVM.Guest.CoreMode.Fam.SemReg
import LeanVM.Guest.CoreMode.Fn.lean_pcs_glued.Data
import LeanVM.Guest.CoreMode.Fn.lean_pcs_queries.Data
import LeanVM.Guest.CoreMode.Fam.LeanPcsLevelSem
import LeanVM.Guest.CoreMode.Fam.LeanPcsLevelSemAt
import LeanVM.Guest.CoreMode.Fam.LeanPcsLevelTreeAt
import LeanVM.Guest.CoreMode.Fn.lean_pcs_open.Loop0Ret
import LeanVM.Guest.CoreMode.Fn.lean_pcs_open.CallLoop1
import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.ShapeQ
import LeanVM.Guest.B1.LeanPcs.Closing
import LeanVM.Guest.B1.LeanPcs.LevelBody
import LeanVM.Guest.B1.LeanPcs.OpenBody
import LeanVM.Guest.B1.Common.Find
import Clean.Circuit.Basic
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The contracts of the functions with a passed stream meet

The levels' loop, the two levels and the final level have a contract with no entry set and a return
set (`streamSem`), the final level's empty; `lean_pcs_open` has none and calls three of
them. A contract in sight of a row's body is a row's (`rowKnown`), so nothing is asked written
before a call, and a row's obligations are the slot counts and its own return set (`row_semF`, the
set as a hypothesis). Each call site's callee has no contract or is listed with the site's counts
(`stream_sites`, the kernel's check of the five bodies), and each of the four has its parameters'
count and its `ret` statements' (`stream_own`). `lean_pcs_open`'s body sees the rows and `calleeKnown`,
the callees with a contract registered elsewhere (`lean_pcs_open_loop1`): such a registration makes
`stream_sites` false until the callee is listed there. The bodies of the two levels and of
`lean_pcs_final` see the rows and their tree (`treeKnown`), whose contract `leanPcsTreeSem` has an entry set:
the windows' cells behind the queries' pointers, written by `level_positions` before the tree's call
(`lean_pcs_level_tree`, `lean_pcs_final_tree`).
-/

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_shape

open LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Guest.B1 LeanVM.Guest.B1.LeanPcs

@[expose] public section

/-- The rows of the functions with a passed stream, with their slot counts, each `(g, np, nr)`: the contracts in sight of
a row's body. -/
def rowKnown : List (FnId × ℕ × ℕ) := sems.map fun e ↦ (e.1, e.2.np, e.2.nr)

/-- **The callees of `lean_pcs_open`'s body that have a contract of another function's registry**, each
`(g, np, nr)`: the loop over the glued weights, `lean_pcs_open_loop1`. A row registered for such a callee
is listed here, with its case in `callee_known` and in `lean_pcs_open`'s case of `streamSem_ok`. -/
def calleeKnown : List (FnId × ℕ × ℕ) := [(fn_idx% «lean_pcs_open_loop1», 7, 0)]

/-- The contracts in sight of `lean_pcs_open`'s body, with their slot counts: the rows, then
`calleeKnown`. -/
def streamKnown : List (FnId × ℕ × ℕ) := rowKnown ++ calleeKnown

/-- **The callee of a level's body or of `lean_pcs_final`'s that has a contract of another function's
registry**: its tree `t`, of six parameters and three returned words (`leanPcsTreeSem`). -/
def treeKnown (t : FnId) : List (FnId × ℕ × ℕ) := [(t, 6, 3)]

end

public section

/-- A row's contract is its function's in the registry. -/
theorem sem_entry {e : FnId × SemC} (he : e ∈ sems) : FnReg.semOf e.1 = some e.2 :=
  semOf_of_mem (FnReg.sems_of_lean_pcs_shape e he)

/-- A row's contract has no entry set. -/
theorem sem_pre {e : FnId × SemC} (he : e ∈ sems) : ∀ rd ws y, ¬ e.2.pre rd ws y := by
  simp only [sems, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> exact fun _ _ _ h ↦ h

/-- `lean_pcs_open_loop1`'s contract in the registry (`Fn/lean_pcs_glued/Data.lean`'s row). -/
theorem sem_gluedLoop : FnReg.semOf fn_idx% «lean_pcs_open_loop1» = some gluedLoopSem :=
  semOf_of_mem (FnReg.sems_of_lean_pcs_glued _ (by simp [Own.lean_pcs_glued.sems]))

/-- **A tree's contract in the registry is `leanPcsTreeSem`** (`Fn/lean_pcs_queries/Data.lean`'s row). -/
theorem tree_sem {t : FnId} (ht : t = fn_idx% «lean_pcs_tree__L1_L6» ∨ t = fn_idx% «lean_pcs_tree__L0_L5»)
    {S : SemC} (hS : FnReg.semOf t = some S) : S = leanPcsTreeSem := by
  have hm : (t, leanPcsTreeSem) ∈ Own.lean_pcs_queries.sems :=
    List.mem_append_right _ (List.mem_map.mpr
      ⟨t, by rcases ht with rfl | rfl <;> simp [Own.lean_pcs_queries.treeFns], rfl⟩)
  exact Option.some.inj (hS.symm.trans (semOf_of_mem (FnReg.sems_of_lean_pcs_queries _ hm)))

/-- **The contract on `treeKnown`**: the registry's has those counts. -/
theorem tree_known {t : FnId} (ht : t = fn_idx% «lean_pcs_tree__L1_L6» ∨ t = fn_idx% «lean_pcs_tree__L0_L5») :
    ∀ k ∈ treeKnown t, ∀ S, FnReg.semOf k.1 = some S → S.np = k.2.1 ∧ S.nr = k.2.2 := by
  intro k hk S hS
  obtain rfl := List.mem_singleton.mp hk
  obtain rfl := tree_sem ht hS
  exact ⟨rfl, rfl⟩

/-- A row of `semPosts` is its function's in the registry. -/
theorem post_entry {e : FnId × List CalleePost} (he : e ∈ semPosts) :
    FnReg.semPostOf e.1 = e.2 := by
  rw [FnReg.semPostOf, lookup_of_mem semPosts_nodup (FnReg.semPosts_of_lean_pcs_shape e he)]
  rfl

/-- **Core data's signatures have the listed guarantees**: the form of `SemFnOk`'s hypothesis. -/
def PostsOk (Cf : CFun) (L : List CalleePost) : Prop :=
  ∀ p ∈ L, (∀ x ∈ p.2.1, x ∈ (Cf.sigOf p.1).post) ∧ (∀ q ∈ p.2.2.1, q ∈ (Cf.sigOf p.1).postR) ∧
    ∀ q ∈ p.2.2.2, q ∈ (Cf.sigOf p.1).postPR

private theorem foldArmIds_eq : foldArmIds = foldArms := rfl

/-- The fold arms' run, as the levels' return obligations take it. -/
private theorem fold_posts {Cf : CFun} (h : PostsOk Cf foldPosts) :
    ∀ g ∈ foldArms, Own.lean_pcs_level.countRun 3 0 5 ∈ (Cf.sigOf g).postR := fun g hg ↦
  (h (g, [], [Own.lean_pcs_level.countRun 3 0 5], [])
    (List.mem_map.mpr ⟨g, by rw [foldArmIds_eq]; exact hg, rfl⟩)).2.1 _ List.mem_cons_self

/-- The out-of-domain point's cells, in `squeeze_point_from`'s two smallest sizes. -/
private theorem point_cells {Cf : CFun} (h : PostsOk Cf pointPosts) : ∀ m < 2, ∀ j < m + leanPcsMuMin,
    (⟨[(2, 1)], j⟩ : CCell) ∈ (Cf.sigOf (spfName (m + leanPcsMuMin))).post := by
  intro m hm j hj
  have hmem :
      ((spfName (m + leanPcsMuMin), (List.range (m + leanPcsMuMin)).map fun j ↦ (⟨[(2, 1)], j⟩ : CCell),
      [], []) : CalleePost) ∈ pointPosts :=
    List.mem_map.mpr ⟨m, List.mem_range.mpr (lt_trans hm (by decide)), by simp [hm]⟩
  exact (h _ hmem).1 _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)

/-- The out-of-domain point's run, in `squeeze_point_from`'s sizes from the third on. -/
private theorem point_runs {Cf : CFun} (h : PostsOk Cf pointPosts) : ∀ m < leanPcsMus, 2 ≤ m →
    slotRun 2 (m + leanPcsMuMin) ∈ (Cf.sigOf (spfName (m + leanPcsMuMin))).postR := by
  intro m hm hm2
  have hmem :
      ((spfName (m + leanPcsMuMin), [], [slotRun 2 (m + leanPcsMuMin)], []) :
        CalleePost) ∈ pointPosts :=
    List.mem_map.mpr ⟨m, List.mem_range.mpr hm, by simp [Nat.not_lt.mpr hm2]⟩
  exact (h _ hmem).2.1 _ List.mem_cons_self

/-- The positions' runs, by pair. -/
private theorem positions_posts {Cf : CFun} (h : PostsOk Cf positionsPosts) :
    ∀ p < leanPcsPairs, ∀ q ∈ positionsRuns (192 / pairDepth p),
      q ∈ (Cf.sigOf (specId levelPositionsS [pairDepth p, pairCap p])).postR := fun p hp q hq ↦
  (h (specId levelPositionsS [pairDepth p, pairCap p], [],
      positionsRuns (192 / pairDepth p), [])
    (List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩)).2.1 q hq

/-- The windows' pointer runs, by pair. -/
private theorem windows_posts {Cf : CFun} (h : PostsOk Cf windowsPosts) :
    ∀ p < leanPcsPairs, ∀ q ∈ windowsPtrRuns (192 / pairDepth p) ((pairDepth p - pairCap p) / qw + 1),
      q ∈ (Cf.sigOf (specId levelPositionsS [pairDepth p, pairCap p])).postPR := fun p hp q hq ↦
  (h (specId levelPositionsS [pairDepth p, pairCap p], [], [],
      windowsPtrRuns (192 / pairDepth p) ((pairDepth p - pairCap p) / qw + 1))
    (List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩)).2.2 q hq

/-- A tree's folds. -/
private theorem tree_post {Cf : CFun} {t : FnId} (h : PostsOk Cf [treePost t]) :
    Own.lean_pcs_level.countRun 0 qFold 3 ∈ (Cf.sigOf t).postR :=
  (h (treePost t) List.mem_cons_self).2.1 _ List.mem_cons_self

/-- `plus_one_run`'s arms' runs. -/
private theorem plus_posts {Cf : CFun} (h : PostsOk Cf plusPosts) :
    ∀ a (ha : a < plusOneArms.length),
    Own.lean_pcs_open.plusOneRun (leanPcsMinVars + a) ∈ (Cf.sigOf plusOneArms[a]).postR := by
  intro a ha
  have ha' : a < leanPcsNSizes := by simpa [plusOneArms] using ha
  have he : plusOneArms[a] = plusOneRunNames.getD (leanPcsMinVars + a) 0 := by simp [plusOneArms]
  exact (congrArg (fun g ↦ Own.lean_pcs_open.plusOneRun (leanPcsMinVars + a) ∈ (Cf.sigOf g).postR) he).mpr
    ((h (plusOneRunNames.getD (leanPcsMinVars + a) 0, [],
        [Own.lean_pcs_open.plusOneRun (leanPcsMinVars + a)], [])
      (List.mem_map.mpr ⟨a, List.mem_range.mpr ha', rfl⟩)).2.1 _ List.mem_cons_self)

/-- The final level's challenges' run. -/
private theorem final_post {Cf : CFun} (h : PostsOk Cf [finalRunPost]) :
    Own.lean_pcs_open.finalRun ∈ (Cf.sigOf fn_idx% «lean_pcs_final»).postR :=
  (h finalRunPost List.mem_cons_self).2.1 _ List.mem_cons_self

/-- **The rows' contracts**: the registry's have those counts and no entry set. -/
theorem row_known : ∀ k ∈ rowKnown, ∀ S, FnReg.semOf k.1 = some S → S.np = k.2.1 ∧ S.nr = k.2.2 ∧
    ∀ rd ws y, ¬ S.pre rd ws y := by
  intro k hk S hS
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
  obtain rfl : e.2 = S := Option.some.inj ((sem_entry he).symm.trans hS)
  exact ⟨rfl, rfl, sem_pre he⟩

/-- **The contracts on `calleeKnown`**: the registry's have those counts. -/
theorem callee_known :
    ∀ k ∈ calleeKnown, ∀ S, FnReg.semOf k.1 = some S → S.np = k.2.1 ∧ S.nr = k.2.2 := by
  intro k hk S hS
  obtain rfl := List.mem_singleton.mp hk
  obtain rfl : gluedLoopSem = S := Option.some.inj (sem_gluedLoop.symm.trans hS)
  exact ⟨rfl, rfl⟩

/-- **The contracts on `streamKnown`**: the registry's have those counts. -/
theorem stream_known :
    ∀ k ∈ streamKnown, ∀ S, FnReg.semOf k.1 = some S → S.np = k.2.1 ∧ S.nr = k.2.2 := by
  intro k hk S hS
  rcases List.mem_append.mp hk with hk | hk
  · exact ⟨(row_known k hk S hS).1, (row_known k hk S hS).2.1⟩
  · exact callee_known k hk S hS

/-- **The call sites of the five bodies meet the contracts' slot counts**: a row's body sees rows,
and a level's and `lean_pcs_final`'s their tree. -/
theorem stream_sites : sitesXB (semSiteB rowKnown) (fn% «lean_pcs_open_loop0»).body = true ∧
    sitesXB (semSiteB (rowKnown ++ treeKnown fn_idx% «lean_pcs_tree__L1_L6»))
    (fn% «lean_pcs_level__L1_L6»).body = true ∧
    sitesXB (semSiteB (rowKnown ++ treeKnown fn_idx% «lean_pcs_tree__L0_L5»))
    (fn% «lean_pcs_level__L0_L5»).body = true ∧
    sitesXB (semSiteB (rowKnown ++ treeKnown fn_idx% «lean_pcs_tree__L0_L5»))
    (fn% «lean_pcs_final»).body = true ∧
    sitesXB (semSiteB streamKnown) (fn% «lean_pcs_open»).body = true := by
  decide +kernel

/-- **A row's counts are its function's**: its parameters, and the values of each of its `ret`
statements; and `lean_pcs_open` has no contract. -/
theorem stream_own : (∀ e ∈ sems, (coreProgram.find? e.1).any fun fn ↦
      Nat.beq e.2.np fn.params.length && stmtsAll (retIs e.2.nr) fn.body) ∧
    semsBits.testBit fn_idx% «lean_pcs_open» = false := by
  decide +kernel

/-- **The obligations of a function with a row**, its contract's return set as given (`hret`): a
contract in sight of its body is a row's, which asks nothing written, or one of `extra`, the callees
with a contract registered elsewhere, whose entry set is written before the call (`hcall`). -/
theorem row_semF {e : FnId × SemC} (he : e ∈ sems) {Cf : CFun}
    (hfind : coreProgram.find? e.1 = some Cf.fn)
    (hsm : Cf.sm = FnReg.semOf) {extra : List (FnId × ℕ × ℕ)}
    (hextra : ∀ k ∈ extra, ∀ S, FnReg.semOf k.1 = some S → S.np = k.2.1 ∧ S.nr = k.2.2)
    (hsites : sitesXB (semSiteB (rowKnown ++ extra)) Cf.fn.body = true)
    (hxpre : Cf.xpre = []) (hxpost : Cf.xpost = []) {rd : Reader} {σ : Val}
    (hcall : ∀ g pre args rets es vs S, walk σ Cf.fn.body =
        .ret (pre ++ Ev.call g args rets :: es) vs →
      (g, args.length, rets.length) ∈ extra → FnReg.semOf g = some S → ∀ y,
          S.pre rd (args.map σ) y →
        WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) pre y ∨ SemW Cf rd σ pre y)
    (hret : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ y,
        e.2.post rd (Cf.fn.params.map σ ++ vs.map σ) y →
      WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) es y ∨ SemW Cf rd σ es y ∨
        (faNeed Cf = true ∧ FAW σ Cf.H.fas es y)) : SemF Cf rd σ := by
  have hown : ∀ S, Cf.sm Cf.fn.id = some S → e.2 = S := fun S hS ↦ by
    rw [hsm, Program.id_of_find? hfind] at hS
    exact Option.some.inj ((sem_entry he).symm.trans hS)
  refine semF_sites hsm hsites (fun k hk S hS ↦ ?_)
    (fun S hS ↦ ?_) (fun g _ pre args rets es vs S hw hS y hy ↦ ?_)
        (fun pre args es vs S _ hS y hy ↦ ?_)
    (fun es vs S hw hS y hy ↦ ?_) (fun q hq ↦ by rw [hxpre] at hq; cases hq) hxpost
  · rcases List.mem_append.mp hk with hk | hk
    · exact ⟨(row_known k hk S hS).1, (row_known k hk S hS).2.1⟩
    · exact hextra k hk S hS
  · obtain rfl := hown S (by rw [hsm]; exact hS)
    have h := stream_own.1 e he
    rw [hfind, Option.any_some, Bool.and_eq_true] at h
    exact ⟨Nat.eq_of_beq_eq_true h.1, h.2⟩
  · have hS' : FnReg.semOf g = some S := by rw [← hsm]; exact hS
    rcases List.mem_append.mp (site_known hsites hw hS') with hk | hk
    · exact ((row_known _ hk S hS').2.2 _ _ _ hy).elim
    · exact hcall g pre args rets es vs S hw hk hS' y hy
  · obtain rfl := hown S hS
    exact (sem_pre he _ _ _ hy).elim
  · obtain rfl := hown S hS
    exact hret es vs hw y hy

/-- No run passes the check that accepts none. -/
private theorem runs_nil {l : List CRun} (h : ∀ q ∈ l, false = true) : l = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (h q hq)

/-- **The obligations of a level before the final one**, a row `e` of `levelTable` with its contract
`S` and its callees' static guarantees in `semPosts`: its return set is written at return
(`lean_pcs_level_ret`), and its tree's entry set before the tree's call (`lean_pcs_level_tree`). -/
private theorem level_semFnOk (hSh : ShapeSound) {e : ℕ × ℕ × FnId × FnId} (he : e ∈ levelTable)
    {S : SemC} (hS : (e.2.2.1, S) ∈ sems)
    (hpost : ∀ rd ws y, S.post rd ws y → levelPost e.2.1 rd ws y)
    (hposts : (e.2.2.1, foldPosts ++ pointPosts ++ positionsPosts ++ windowsPosts ++
      [treePost e.2.2.2]) ∈ semPosts) {fn : Fn} (hfn : coreProgram.find? e.2.2.1 = some fn)
    (hsites : sitesXB (semSiteB (rowKnown ++ treeKnown e.2.2.2)) fn.body = true) :
    SemFnOk (e.2.2.1, (fun _ ↦ false), fun _ ↦ false) := by
  intro r hr I hI σ bufs kids hIt Cf hfind hsm hxpre hxpost _ _ hreg σ' hag _ hB
  obtain rfl : fn = Cf.fn := Option.some.inj (hfn.symm.trans hfind)
  have ht : e.2.2.2 = fn_idx% «lean_pcs_tree__L1_L6» ∨ e.2.2.2 = fn_idx% «lean_pcs_tree__L0_L5» := by
    simp only [levelTable, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    exacts [.inl rfl, .inr rfl]
  have hQ := shapeQ_all hSh hr I hI
  have hp : PostsOk Cf (foldPosts ++ pointPosts ++ positionsPosts ++ windowsPosts ++
      [treePost e.2.2.2]) := fun p hm ↦
    hreg p ((congrArg (p ∈ ·) (post_entry hposts)).mpr hm)
  exact row_semF hS hfind hsm (tree_known ht) hsites (runs_nil hxpre) (runs_nil hxpost)
    (fun g pre args rets es vs T hw hk hT y hy ↦ by
      obtain ⟨rfl, -⟩ := Prod.mk.inj (List.mem_singleton.mp hk)
      obtain rfl := tree_sem ht hT
      exact .inl (Own.lean_pcs_level.lean_pcs_level_tree he hQ hIt hfind hag hB
        (windows_posts fun p hm ↦ hp p (by simp [hm])) pre args rets es vs hw y hy))
    fun es vs hw y hy ↦ .inl (Own.lean_pcs_level.lean_pcs_level_ret he hQ hIt hfind hag hB
      (fold_posts fun p hm ↦ hp p (by simp [hm]))
      (point_cells fun p hm ↦ hp p (by simp [hm]))
      (point_runs fun p hm ↦ hp p (by simp [hm]))
      (positions_posts fun p hm ↦ hp p (by simp [hm]))
      (tree_post fun p hm ↦ hp p (List.mem_append_right _ hm)) es vs hw y (hpost _ _ _ hy))

/-- **Their semantic contracts' obligations**, given `lean_pcs_shape`'s meaning: the four with a row
(`row_semF`), each return set written at return (`open_loop0_ret`, and `lean_pcs_level_ret` for the two
levels of `level_semFnOk`, on the callees' static guarantees of `semPosts`; `lean_pcs_final` has none),
and the tree's entry set written before a level's call of it and `lean_pcs_final`'s (`lean_pcs_level_tree`,
`lean_pcs_final_tree`, on `level_positions`' pointer runs); and `lean_pcs_open`, which has
no contract: a callee of it with one is a row, which asks nothing written, or `lean_pcs_open_loop1`,
whose entry set is written before its call (`open_call_loop1`, on `plus_one_run`'s and `lean_pcs_final`'s
static runs). -/
theorem streamSem_ok (hSh : ShapeSound) : ∀ c ∈ semFns, SemFnOk c := by
  intro c hc
  simp only [semFns, List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨h0, h1, h2, h3, h4⟩ := stream_sites
  have noExtra : ∀ k ∈ ([] : List (FnId × ℕ × ℕ)), ∀ S, FnReg.semOf k.1 = some S → S.np = k.2.1 ∧
      S.nr = k.2.2 :=
    fun _ hk ↦ nomatch hk
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · intro r _ I _ σ bufs kids _ Cf hfind hsm hxpre hxpost _ _ _ σ' _ _ hB
    have hfn : Cf.fn = fn% «lean_pcs_open_loop0» :=
        Option.some.inj (hfind.symm.trans (find% «lean_pcs_open_loop0»))
    exact row_semF (e := (_, streamLoopSem)) (by simp [sems]) hfind hsm (extra := []) noExtra
      (by rw [hfn, List.append_nil]; exact h0) (runs_nil hxpre) (runs_nil hxpost)
          (fun _ _ _ _ _ _ _ _ hk ↦ nomatch hk)
      (Own.lean_pcs_open.open_loop0_ret hfind
        (by rw [hsm]; exact sem_entry (e := (_, streamLevelSem)) (by simp [sems])) rfl
        (by rw [hsm]; exact sem_entry (e := (_, streamLoopSem)) (by simp [sems])) rfl hB.holds)
  · intro r
    exact level_semFnOk hSh
      (e := (1, leanPcsFold0, fn_idx% «lean_pcs_level__L1_L6», fn_idx% «lean_pcs_tree__L1_L6»)) List.mem_cons_self
      (S := streamFirstSem) (List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ _ _ ↦ Own.lean_pcs_level.levelPost_zero leanPcsFold0) List.mem_cons_self
      (find% «lean_pcs_level__L1_L6») h1
  · intro r
    exact level_semFnOk hSh
      (e := (0, leanPcsFold, fn_idx% «lean_pcs_level__L0_L5», fn_idx% «lean_pcs_tree__L0_L5»))
      (List.mem_cons_of_mem _ List.mem_cons_self) (S := streamLevelSem)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (fun _ _ _ h ↦ h)
      (List.mem_cons_of_mem _ List.mem_cons_self) (find% «lean_pcs_level__L0_L5») h2
  · intro r hr I hI σ bufs kids hIt Cf hfind hsm hxpre hxpost _ _ hposts σ' hag _ hB
    have hfn : Cf.fn = fn% «lean_pcs_final» := Option.some.inj (hfind.symm.trans (find% «lean_pcs_final»))
    have hp : PostsOk Cf windowsPosts := fun p hm ↦ hposts p
      ((congrArg (p ∈ ·)
          (post_entry (e := (fn_idx% «lean_pcs_final», windowsPosts)) (by simp [semPosts]))).mpr hm)
    exact row_semF (e := (_, streamFinalSem)) (by simp [sems]) hfind hsm
      (extra := treeKnown fn_idx% «lean_pcs_tree__L0_L5») (tree_known (.inr rfl))
          (by rw [hfn]; exact h3) (runs_nil hxpre)
      (runs_nil hxpost)
      (fun g pre args rets es vs S hw hk hS y hy ↦ by
        obtain ⟨rfl, -⟩ := Prod.mk.inj (List.mem_singleton.mp hk)
        obtain rfl := tree_sem (.inr rfl) hS
        exact Own.lean_pcs_level.lean_pcs_final_tree (shapeQ_all hSh hr I hI) hIt hfind hag hB
          (windows_posts hp) pre args rets es vs hw y hy)
      (fun _ _ _ _ hy ↦ False.elim hy)
  · -- `lean_pcs_open`: no contract of its own
    intro r hr I hI σ bufs kids hIt Cf hfind hsm hxpre hxpost _ _ hposts σ' hag _ hB
    have hfn : Cf.fn = fn% «lean_pcs_open» := Option.some.inj (hfind.symm.trans (find% «lean_pcs_open»))
    have hs4 : sitesXB (semSiteB streamKnown) Cf.fn.body = true := by rw [hfn]; exact h4
    have hnone : ∀ S, FnReg.semOf Cf.fn.id = some S → False := fun S hS ↦ by
      rw [Program.id_of_find? hfind] at hS
      have h := semOf_isNone fn_idx% «lean_pcs_open»
      rw [hS, stream_own.2] at h
      cases h
    have hp : PostsOk Cf openPosts := fun p hm ↦ hposts p
      ((congrArg (p ∈ ·)
          (post_entry (e := (fn_idx% «lean_pcs_open», openPosts)) (by simp [semPosts]))).mpr hm)
    refine semF_sites hsm hs4 stream_known (fun S hS ↦ (hnone S hS).elim)
      (fun g _ pre args rets es vs S hw hS y hy ↦ ?_)
      (fun pre args es vs S _ hS ↦ (hnone S (by rw [← hsm]; exact hS)).elim)
      (fun es vs S _ hS ↦ (hnone S (by rw [← hsm]; exact hS)).elim)
      (fun q hq ↦ by rw [runs_nil hxpre] at hq; cases hq) (runs_nil hxpost)
    have hS' : FnReg.semOf g = some S := by rw [← hsm]; exact hS
    rcases List.mem_append.mp (site_known hs4 hw hS') with hk | hk
    · exact ((row_known _ hk S hS').2.2 _ _ _ hy).elim
    · -- the glued weights' loop: its entry set is written before the call
      obtain ⟨rfl, -⟩ := Prod.mk.inj (List.mem_singleton.mp hk)
      obtain rfl : gluedLoopSem = S := Option.some.inj (sem_gluedLoop.symm.trans hS')
      obtain ⟨n, hsz, hns⟩ := open_size hSh hr hI hIt
      exact Own.lean_pcs_open.open_call_loop1 hfind hB.holds
        (by rw [hsm]; exact sem_entry (e := (_, streamFirstSem)) (by simp [sems])) rfl
        (by rw [hsm]; exact sem_entry (e := (_, streamLoopSem)) (by simp [sems])) rfl
        (final_post fun p hm ↦ hp p (List.mem_append_right _ hm))
        (plus_posts fun p hm ↦ hp p (List.mem_append_left _ hm))
        (by rw [hag (.n 5) (by decide)]; exact hsz)
        (by rw [hag (.n 0) (by decide)]; exact hns) pre args rets es vs hw y hy

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_shape
