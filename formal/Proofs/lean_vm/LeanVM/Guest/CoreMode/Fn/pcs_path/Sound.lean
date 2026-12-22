/-
  LeanVM.Guest.CoreMode.Fn.pcs_path.Sound

  `pcs_path`'s own routing facts and family, sound (`CoreMode/FnReg.lean`), from the leanPCS level at the honest
  instances (`PqQAll`): its family on what a path starts from; its, `shake_window`'s and `shake_part`'s semantic
  contracts' obligations.
-/

module

public import LeanVM.Guest.CoreMode.Fn.pcs_path.Data
public import LeanVM.Guest.CoreMode.Fn.pcs_path.Fam
public import LeanVM.Guest.CoreMode.Fn.pcs_queries.PqQAll
public import LeanVM.Guest.EndExecCoreFn
public import LeanVM.Guest.CoreMode.Fn.verify_bus_gkr.ResGkrS
public import LeanVM.Guest.B1.Opening.QueriesFlatC
import LeanVM.Guest.CoreMode.Fn.pcs_path.Sem
import LeanVM.Guest.CoreMode.Fn.pcs_path.SemShake
import LeanVM.Guest.CoreMode.Fn.pcs_path.ResWin
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemWalk
import LeanVM.Guest.CoreMode.Fam.SemReg
import LeanVM.Guest.CoreMode.Fn.pcs_queries.PqCallers
import LeanVM.Guest.CoreMode.Fam.MonoChain
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.EndExecDefs
import LeanVM.Guest.EndExecW
import LeanVM.Guest.Bridge.JumpCellsSound
import LeanVM.Guest.B1.Pcs.ShakeBody
import LeanVM.Guest.B1.Pcs.PathSound
import LeanVM.Guest.B1.Pcs.PathMerge
import LeanVM.Guest.StmtsAppend
import Clean.Circuit.Explicit

/-!
# `pcs_path`'s registry entries, sound

* `fams_ok_of`: its family (`pathFam`) holds at every honest instance: the body holds there (`Ref.Ok.instValid`), and
  the instance starts from `PathPre` (`PqQ`).
* `shake_semAt`: `shake_window`'s and `shake_part`'s obligations (`shake_semF`) at core data of a deployed function.
  Its frame run cells are guaranteed at return (`faNeed`): its contract may name them (`faTail`) and it is no loop.
* `pcsPath_semAt`: `pcs_path`'s obligations (`pcsPath_semF`) at an honest instance, the callees' contracts the
  registry's, a merge's ghost words the hinted owner and the owner's run (`vg_path`), the part's arm from the merge's
  checks on `PathPre` (`part_levels`).
* `semFns_ok_of`: the obligations of every listed function.

Both rest on one hypothesis, the level at the honest instances (`PqQAll`).
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_path

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Guest.B1 LeanVM.Guest.B1.Pcs
open LeanVM.Guest.CoreMode.Own.opening_queries (blockOkC_of_walk)
open LeanVM.Protocol.Verifier (gen)
open LeanPcs (Walked)

public section

/-! ## The rows -/

/-- A row is a specialisation at its tie and its window count. -/
theorem rows_ok : ∀ p ∈ rows,
    1 ≤ p.2.2 ∧ p.2.2 ≤ 4 ∧ p.2.1 < 3 + 6 * p.2.2 ∧ p.1 = pcsPathName p.2.1 p.2.2 := by
  decide +kernel

/-- `pcs_path`'s block holds where its path's events do. -/
theorem block_of_walk {rd : Reader} {σ : Val} {c w : ℕ} {es : List Ev} {vs : List V}
    (hw : walk σ (pcsPathT c w) = .ret es vs) (hh : ∀ e ∈ es, e.Holds rd σ) :
    BlockOkC (fun _ _ _ ↦ True) rd σ (pcsPathA c w) := by
  obtain ⟨esA, hA, he, -⟩ := path_split (pcsPathA_flat c w) hw
  exact blockOkC_of_walk (pcsPathA_flat c w) hA
    (fun e hm ↦ hh e (by rw [he]; exact List.mem_append_left _ hm)) fun _ _ _ ↦ trivial

/-! ## The family -/

/-- **Its family** (`pathFam_holds`), from the level at the honest instances: a path starts from `PathPre`. -/
theorem fams_ok_of (hQ : PqQAll) : ∀ c ∈ fams, OwnOk c := by
  intro c hc r hr I hI σ bufs kids ht fn hf x hx
  have hκ : r.κ ≤ 32 := le_trans (logMemorySize_le_28 (e := r.exec) hr.size) (by norm_num)
  obtain ⟨args, rets, hv⟩ := hr.instValid hI ht
  obtain ⟨-, hb⟩ := Res.holds_of_valid Res.fs_pos hv hf
  obtain ⟨⟨name, c', w⟩, hp, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hw1, hw4, hcw, hname⟩ : 1 ≤ w ∧ w ≤ 4 ∧ c' < 3 + 6 * w ∧ name = pcsPathName c' w := rows_ok _ hp
  subst hname
  obtain ⟨f', hf', -, hbody⟩ := pcsPath_shape hw1 hw4 hcw
  obtain rfl : fn = f' := Option.some.inj (hf.symm.trans hf')
  rw [hbody] at hb
  obtain ⟨hB, -⟩ := pcsPathT_holds hb
  obtain ⟨cd, j, ws, folds, q, row, wins, fold, -, hcd8, hpre⟩ :=
    (hQ hr I hI _ σ bufs kids ht w hw1 hw4).2.2 c' hcw rfl
  exact pathFam_holds r.img rfl hκ hw4 hcw hcd8 hbody hB hpre hx

/-! ## The registry's contracts -/

/-- A key the list does not hold has no entry. -/
theorem lookup_none_of {β : Type} : ∀ {l : List (FnId × β)} {k : FnId}, k ∉ l.map (·.1) → l.lookup k = none
  | [], _, _ => rfl
  | (a, b) :: l, k, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    have hb : (k == a) = false := beq_false_of_ne h.1
    simp only [List.lookup, hb]
    exact lookup_none_of h.2

/-- A specialisation's contract in the registry. -/
theorem sems_path {p : FnId × ℕ × ℕ} (hp : p ∈ rows) : FnReg.semOf p.1 = some (pcsPathSem p.2.2) :=
  semOf_of_mem (FnReg.sems_of_pcs_path _ (by
    simp only [sems, List.mem_append, List.mem_map]
    exact .inl (.inl ⟨p, hp, rfl⟩)))

/-- `shake_window`'s contracts in the registry. -/
theorem sems_window : ∀ g ∈ shakeWindowNames, FnReg.semOf g = some (shakeSem qw) := fun g hg ↦
  semOf_of_mem (FnReg.sems_of_pcs_path _ (by
    simp only [sems, List.mem_append, List.mem_map]
    exact .inl (.inr ⟨g, hg, rfl⟩)))

/-- `shake_part`'s contracts in the registry. -/
theorem sems_part : ∀ a < 62, FnReg.semOf (shakePartNames.getD a 0) = some (shakeSem (partLevels a)) :=
  fun a ha ↦ by
    have ha' : a < shakePartNames.length := ha
    refine semOf_of_mem (FnReg.sems_of_pcs_path _ ?_)
    simp only [sems, List.mem_append, List.mem_map]
    refine .inr ⟨(shakePartNames.getD a 0, a), List.mk_mem_zipIdx_iff_getElem?.mpr ?_, rfl⟩
    rw [List.getD_eq_getElem _ 0 ha', List.getElem?_eq_getElem ha']

/-- `pcs_same_digest` has no contract. -/
theorem sameDigest_key : fn_idx% «pcs_same_digest» ∉ FnReg.sems.map (·.1) := by decide +kernel

theorem sem_sameDigest : FnReg.semOf fn_idx% «pcs_same_digest» = none := lookup_none_of sameDigest_key

/-- A merged path's ghost words in the registry (`vgLoops`): the hinted owner and the owner's run of the parting
window, values of its body below the ghosts'. -/
theorem vg_path : ∀ p ∈ rows, 3 ≤ p.2.1 →
    FnReg.vgLoops.lookup p.1 = some [ppOwner (p.2.1 - 3), ppMergeY (p.2.1 - 3) p.2.2] ∧
      ppOwner (p.2.1 - 3) < GB ∧ ppMergeY (p.2.1 - 3) p.2.2 < GB := by
  decide +kernel

/-! ## `shake_window` and `shake_part` -/

/-- The shake functions are no loops. -/
theorem shake_notLoop : ∀ f ∈ shakeWindowNames ++ shakePartNames, notLoopB f = true := by decide +kernel

theorem partLevels_le (a : ℕ) : partLevels a ≤ 6 := by
  unfold partLevels
  split_ifs <;> omega

/-- **A shake function's obligations**, for core data of the deployed function `f`, its body the template of
`levels ≤ 6` levels, with its contract and no exempt run. -/
theorem shake_semAt {κ : ℕ} {img : MemoryImage κ} {k levels : ℕ} (hl : levels ≤ 6) {f : FnId}
    (hnl : notLoopB f = true) {Cf : CFun} (hfind : coreProgram.find? f = some Cf.fn)
    (hpar : Cf.fn.params = shakeParams) (hbody : Cf.fn.body = shakeLevelsT k levels)
    (hsm : Cf.sm f = some (shakeSem levels)) (hxpre : ∀ q ∈ Cf.xpre, false = true)
    (hxpost : ∀ q ∈ Cf.xpost, false = true) (hfa : (Cf.fn.loop || !faTail Cf || faNeed Cf) = true) {fp : ℕ}
    {σ : Val} (hB : HonB img Cf fp σ) : SemF Cf img.read σ := by
  have hid : Cf.fn.id = f := Program.id_of_find? hfind
  have hsm' : Cf.sm Cf.fn.id = some (shakeSem levels) := by rw [hid]; exact hsm
  have hloop : Cf.fn.loop = false := not_loop_of hnl hfind
  have hfaT : faTail Cf = true := by
    have hfaM : Stmt.atom (.frameAddr (.n (shA k levels)) (shRun k levels)) ∈ Cf.fn.body := by
      rw [hbody]
      exact List.mem_append_left _ (mem_shakeLevelsA_addr k levels)
    have hno : noFA Cf.fn.body = false := by
      unfold noFA
      rw [stmtsAll_eq]
      exact List.all_eq_false.mpr ⟨_, Bridge.mem_stmtsOf hfaM, by simp⟩
    unfold faTail
    rw [hsm', hno]
    rfl
  have hfa' : faNeed Cf = true := by simpa [hloop, hfaT] using hfa
  exact shake_semF hl hbody hpar hsm'
    (List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpre q hq))
    (List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpost q hq)) hfa' hB.holds

/-! ## `pcs_path` -/

/-- **The part's dispatch names a `shake_part` of as many levels as the parting bit**: its selector is `g^a` with
`partLevels a` the bit, by the merge's checks on what the path starts from (`ppPart_arm`). -/
theorem part_levels {κ : ℕ} {L : MemoryImage κ} {rd : Reader} (hκ : κ ≤ 32) (hrd : rd = L.read) {d w cd : ℕ}
    (hw4 : w ≤ 4) (hd : d < qw * w) (hcd8 : cd ≤ 8) {σ : Val} {C : CallRel} (hB : BlockOkC C rd σ (ppMergeT d w))
    {j : ℕ} {ws : List Walked} {folds : List E} {q : ℕ} {row : List K} {wins fold : E}
    (hpre : PathPre w cd rd (σ ppLeaf) (σ ppRec) (σ ppPrev) (σ ppLinks) (σ ppXi) (σ ppTabs) j ws folds q row wins
      fold)
    (hb0 : ppB d ≠ 0) : ∀ a < 62, σ (.n (ppPartV (ppB d) (ppMergeX d w))) = ofK (addressOfIndex a) →
      partLevels a = ppB d := by
  obtain ⟨o, hT⟩ := ppMerge_ties hκ hrd hw4 hd hcd8 hB hpre
  obtain ⟨a0, ha0, hsel, hlv, -⟩ := ppPart_arm hd hb0 (ppMerge_parts hB).2.2.2.2 hT.wins hT.upper hT.bit
  intro a ha hx
  obtain rfl : a = a0 := match_arm_of_gen_pow (by omega) (by omega) hx hsel
  exact hlv

/-- **`pcs_path`'s obligations at an honest instance**, for core data of the deployed function with the registry's
contracts, its exempt runs those its row allows, its ghost words the hinted owner and the owner's run. -/
theorem pcsPath_semAt (hQ : PqQAll) {r : Ref} (hr : r.Ok) {I : Inst}
    (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) {p : FnId × ℕ × ℕ} (hp : p ∈ rows) {σ : Val}
    {bufs : List ℕ} {kids : List Tree} (hIt : I.t = .node p.1 σ bufs kids) {Cf : CFun}
    (hfind : coreProgram.find? p.1 = some Cf.fn) (hsm : Cf.sm = FnReg.semOf)
    (hxpre : ∀ q ∈ Cf.xpre, pathXpre p.2.1 p.2.2 q = true) (hxpost : ∀ q ∈ Cf.xpost, false = true)
    {σ' : Val} (hag : ∀ v : V, v.idx < GB → σ' v = σ v)
    (hvg : ∀ vs, vgK Cf.fn = some vs → Cf.H.sig.ghosts = vs.length ∧
      ∀ j v, vs[j]? = some v → σ' (.n (GB + j)) = σ (.n v))
    (hB : HonB r.img Cf I.fp σ') : SemF Cf r.img.read σ' := by
  have hκ : r.κ ≤ 32 := le_trans (logMemorySize_le_28 (e := r.exec) hr.size) (by norm_num)
  have hsmP := sems_path hp
  have hvgP := vg_path _ hp
  obtain ⟨name, c, w⟩ := p
  obtain ⟨hw1, hw4, hc, hname⟩ : 1 ≤ w ∧ w ≤ 4 ∧ c < 3 + 6 * w ∧ name = pcsPathName c w := rows_ok _ hp
  subst hname
  obtain ⟨f, hf, hpar, hbody⟩ := pcsPath_shape hw1 hw4 hc
  obtain rfl : f = Cf.fn := Option.some.inj (hf.symm.trans hfind)
  have hid : Cf.fn.id = pcsPathName c w := Program.id_of_find? hfind
  obtain ⟨es0, vs0, -, hw0, -⟩ := hB.path
  -- what the path starts from, and its block, at the valuation with the ghost words
  obtain ⟨cd, j, ws, folds, q, row, wins, fold, -, hcd8, hpre⟩ :=
    (hQ hr I hI _ σ bufs kids hIt w hw1 hw4).2.2 c hc rfl
  have hpre' : PathPre w cd r.img.read (σ' ppLeaf) (σ' ppRec) (σ' ppPrev) (σ' ppLinks) (σ' ppXi) (σ' ppTabs) j ws
      folds q row wins fold := by
    rw [hag ppLeaf (by decide), hag ppRec (by decide), hag ppPrev (by decide), hag ppLinks (by decide),
      hag ppXi (by decide), hag ppTabs (by decide)]
    exact hpre
  have hBk : BlockOkC (fun _ _ _ ↦ True) r.img.read σ' (pcsPathA c w) :=
    block_of_walk (by rw [← hbody]; exact hw0) (hB.holds _ _ hw0)
  -- the part's arm
  have harm : 3 ≤ c → ppB (c - 3) ≠ 0 → ∀ a < 62,
      σ' (.n (ppPartV (ppB (c - 3)) (ppMergeX (c - 3) w))) = ofK (addressOfIndex a) →
        partLevels a = ppB (c - 3) := fun hc3 hb0 ↦ by
    have h2 : ¬ c < 2 := by omega
    have h3 : ¬ c = 2 := by omega
    have hd : c - 3 < qw * w := by
      rw [qw_eq]
      omega
    unfold pcsPathA at hBk
    rw [ite_eq_right h2, ite_eq_right h3] at hBk
    exact part_levels hκ rfl hw4 hd hcd8 hBk hpre' hb0
  refine pcsPath_semF r.img rfl hκ hw4 hc hbody hpar (by rw [hsm, hid]; exact hsmP)
    (fun g hg ↦ by rw [hsm]; exact sems_window g hg) (fun a ha ↦ by rw [hsm]; exact sems_part a ha)
    (by rw [hsm]; exact sem_sameDigest) (fun q hq ↦ ?_)
    (List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpost q hq)) (fun hc3 ↦ ?_)
    ⟨es0, vs0, hw0⟩ hB.holds harm
  · -- the exempt runs are a merge's
    have h := hxpre q hq
    unfold pathXpre at h
    by_cases h3 : c < 3
    · rw [ite_eq_left h3] at h
      exact absurd h Bool.false_ne_true
    · rw [ite_eq_right h3] at h
      exact ⟨by omega, h⟩
  · -- the ghost words
    obtain ⟨hlk, ho, hy⟩ := hvgP hc3
    obtain ⟨hgn, hσg⟩ := hvg [ppOwner (c - 3), ppMergeY (c - 3) w] (by rw [vgK, hid]; exact hlk)
    exact ⟨hgn, (hσg 0 _ rfl).trans (hag (.n _) ho).symm, (hσg 1 _ rfl).trans (hag (.n _) hy).symm⟩

/-! ## The obligations -/

/-- **The semantic contracts' obligations** of `pcs_path`'s specialisations (`pcsPath_semAt`) and of `shake_window`'s
and `shake_part`'s (`shake_semAt`), from the level at the honest instances. -/
theorem semFns_ok_of (hQ : PqQAll) : ∀ c ∈ semFns, SemFnOk c := by
  intro c hc
  simp only [semFns, List.mem_append, List.mem_map] at hc
  rcases hc with ⟨p, hp, rfl⟩ | ⟨f, hf, rfl⟩
  · intro r hr I hI σ bufs kids hIt Cf hfind hsm hxpre hxpost _ _ _ σ' hag hvg hB
    exact pcsPath_semAt hQ hr hI hp hIt hfind hsm hxpre hxpost hag hvg hB
  · intro r hr I hI σ bufs kids hIt Cf hfind hsm hxpre hxpost hfa _ _ σ' _ _ hB
    have hnl := shake_notLoop f (List.mem_append.mpr hf)
    rcases hf with hf | hf
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hf
      have hk64 : k < 64 := hk
      obtain ⟨fn, hfn, hpar, hbody⟩ := shake_window_fn hk64
      rw [List.getD_eq_getElem _ 0 hk] at hfn
      obtain rfl : fn = Cf.fn := Option.some.inj (hfn.symm.trans hfind)
      exact shake_semAt (le_refl 6) hnl hfind hpar hbody (by rw [hsm]; exact sems_window _ hf) hxpre hxpost hfa hB
    · obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hf
      have ha62 : a < 62 := ha
      obtain ⟨fn, hfn, hpar, hbody⟩ := shake_part_fn ha62
      have hsmA := sems_part a ha62
      rw [List.getD_eq_getElem _ 0 ha] at hfn hsmA
      obtain rfl : fn = Cf.fn := Option.some.inj (hfn.symm.trans hfind)
      exact shake_semAt (partLevels_le a) hnl hfind hpar hbody (by rw [hsm]; exact hsmA) hxpre hxpost hfa hB

/-- **The merged paths' divisors are nonzero** (`divisor_ne_zero`), from the level at the honest instances. -/
theorem nzs_ok_of (hQ : PqQAll) : ∀ c ∈ nzs, NzOk c := by
  intro c hc r hr I hI σ bufs kids ht
  have hκ : r.κ ≤ 32 := le_trans (logMemorySize_le_28 (e := r.exec) hr.size) (by norm_num)
  obtain ⟨args, rets, hv⟩ := hr.instValid hI ht
  obtain ⟨⟨name, c', w⟩, hp, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hp, hflt⟩ := List.mem_filter.mp hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hflt
  obtain ⟨⟨hc3, hb0⟩, htop⟩ := hflt
  obtain ⟨hw1, hw4, hcw, hname⟩ : 1 ≤ w ∧ w ≤ 4 ∧ c' < 3 + 6 * w ∧ name = pcsPathName c' w := rows_ok _ hp
  subst hname
  obtain ⟨f', hf', -, hbody⟩ := pcsPath_shape hw1 hw4 hcw
  obtain ⟨-, hb⟩ := Res.holds_of_valid Res.fs_pos hv hf'
  rw [hbody] at hb
  obtain ⟨hB, -⟩ := pcsPathT_holds hb
  obtain ⟨cd, j, ws, folds, q, row, wins, fold, -, hcd8, hpre⟩ :=
    (hQ hr I hI _ σ bufs kids ht w hw1 hw4).2.2 c' hcw rfl
  exact divisor_ne_zero hκ rfl hw4 hcw hcd8 hB hpre hc3 hb0 htop

/-- **The merged paths' divisors are nonzero** at every honest instance (`nzs_ok_of`, `pqQ_honest`). -/
theorem nzs_ok : ∀ c ∈ nzs, NzOk c := nzs_ok_of pqQ_honest

/-- **Its family holds** at every honest instance (`fams_ok_of`, `pqQ_honest`). -/
theorem fams_ok : ∀ c ∈ fams, OwnOk c := fams_ok_of pqQ_honest

/-- **Its semantic contracts' obligations hold**, the shake functions' with them (`semFns_ok_of`, `pqQ_honest`). -/
theorem semFns_ok : ∀ c ∈ semFns, SemFnOk c := semFns_ok_of pqQ_honest

end

end LeanVM.Guest.CoreMode.Own.pcs_path
