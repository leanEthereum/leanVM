/-
  LeanVM.Guest.B1.Digest.AnyBody

  `child_claim_list_any`'s body as the runs its branches select, and what each places, calls, loads
  and pops, by the kernel.
-/

module

public import LeanVM.Guest.B1.Digest.ChildAny
public import LeanVM.Guest.B1.Digest.ClaimChainPlaced
public import LeanVM.Guest.B1.Digest.PlacedPops
public import LeanVM.Guest.B1.Digest.ListShapes
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.child_claim_list_any
import LeanVM.KernelRfl
import LeanVM.Guest.Value.Bits

/-!
# `child_claim_list_any`'s body

As `claim_list_chain`'s: a straight run, a branch on `bigs + 1` (the fresh last claims or a first
group frame on `groups + 1`, else a first big frame), a straight run (`an_body`). Under a valuation it
runs `anSel0` (fresh), `anSel1` (a first group frame), `anSel2` (a first big frame) (`an_walk`); each
run's dispatch on `rest` calls the last claims.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (flEvs DispOk)

@[expose] public section

/-- `child_claim_list_any`'s statements before its branch. -/
noncomputable def anPre : List Stmt := (fn% «child_claim_list_any»).body.takeWhile notIte
/-- Its branch. -/
noncomputable def anIt : Stmt := ((fn% «child_claim_list_any»).body.dropWhile notIte).headD (.ret [])
/-- Its statements after the branch, before the `ret`. -/
noncomputable def anPost : List Stmt := (((fn% «child_claim_list_any»).body.dropWhile notIte).drop 1).dropLast
/-- The arm at `bigs = 1`: before the inner branch. -/
noncomputable def anZpre : List Stmt := (iteParts anIt).2.1.takeWhile notIte
/-- The inner branch's arms: the fresh last claims, a first group frame. -/
noncomputable def anZ1 : List Stmt := (iteParts ((iteParts anIt).2.1.getLastD (.ret []))).2.1
/-- See `anZ1`. -/
noncomputable def anZ2 : List Stmt := (iteParts ((iteParts anIt).2.1.getLastD (.ret []))).2.2
/-- The arm at `bigs ≠ 1`: a first big frame. -/
noncomputable def anN : List Stmt := (iteParts anIt).2.2

/-- The branch's condition, `bigs + 1`. -/
abbrev anC : V := .n (val% «child_claim_list_any» "s7#1")
/-- The inner branch's condition, `groups + 1`. -/
abbrev anC2 : V := .n (val% «child_claim_list_any» "s7.e.s0#1")

theorem an_find : coreProgram.find? fn_idx% «child_claim_list_any» = some fn% «child_claim_list_any» :=
  coreProgram_find?_nth (j := idx% «child_claim_list_any») (f := fn% «child_claim_list_any») (by kernel_rfl)

theorem an_body : (fn% «child_claim_list_any»).body =
    (anPre ++ .ite anC (anZpre ++ [.ite anC2 anZ1 anZ2]) anN :: anPost) ++
      [.ret [.n (val% «child_claim_list_any» "s10#0"), .n (val% «child_claim_list_any» "s10#0[1]")]] := by
  kernel_rfl

theorem an_params : (fn% «child_claim_list_any»).params =
    [.n (val% «child_claim_list_any» "entries_ptr"), .n (val% «child_claim_list_any» "region"),
      .n (val% «child_claim_list_any» "base"), .n (val% «child_claim_list_any» "limit_g"),
      .n (val% «child_claim_list_any» "bigs"), .n (val% «child_claim_list_any» "groups"),
      .n (val% «child_claim_list_any» "rest")] := by
  kernel_rfl

theorem an_not_loop : coreProgram.loop fn_idx% «child_claim_list_any» = false := by decide +kernel

/-- The fresh last claims' run. -/
noncomputable def anSel0 : List Stmt :=
  anPre ++ .ite anC [] [] :: (anZpre ++ .ite anC2 [] [] :: anZ1 ++ anPost)
/-- A first group frame's run. -/
noncomputable def anSel1 : List Stmt :=
  anPre ++ .ite anC [] [] :: (anZpre ++ .ite anC2 [] [] :: anZ2 ++ anPost)
/-- A first big frame's run. -/
noncomputable def anSel2 : List Stmt := anPre ++ .ite anC [] [] :: (anN ++ anPost)

theorem an_brFlat : brFlatL (anPre ++ .ite anC (anZpre ++ [.ite anC2 anZ1 anZ2]) anN :: anPost) = true := by
  decide +kernel

private theorem an_notIte : anPre.all notIte = true ∧ anPost.all notIte = true ∧ anZpre.all notIte = true ∧
    anZ1.all notIte = true ∧ anZ2.all notIte = true ∧ anN.all notIte = true := by
  decide +kernel

/-- **The run under `σ`**: the branches `σ` takes. -/
theorem an_selL (σ : Val) :
    selL σ (anPre ++ .ite anC (anZpre ++ [.ite anC2 anZ1 anZ2]) anN :: anPost) =
      if σ anC = 0 then (if σ anC2 = 0 then anSel0 else anSel1) else anSel2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := an_notIte
  rw [selL_append, selL_of_notIte σ _ h1, selL, selS, selL_of_notIte σ _ h2, selL_of_notIte σ _ h6,
    selL_append, selL_of_notIte σ _ h3, selL_ite, selL_of_notIte σ _ h4, selL_of_notIte σ _ h5]
  unfold anSel0 anSel1 anSel2
  split_ifs <;> simp

/-- A dispatch on `rest` whose callees are seventeen. -/
def dispOn (x : V) : Stmt → Bool
  | .dispatch y fs _ _ => decide (y = x) && fs.length == 17
  | _ => true

theorem dispOk_on {σ : Val} {x : V} {r : ℕ} (hx : σ x = gen ^ r) (hr : r < 17) {l : List Stmt}
    (h : l.all (dispOn x) = true) : ∀ t ∈ l, DispOk σ t := by
  intro t ht
  have := List.all_eq_true.mp h t ht
  match t, this with
  | .dispatch y fs _ _, h =>
    simp only [dispOn, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨rfl, hl⟩ := h
    exact ⟨r, by omega, by omega, by rw [hx, gen_pow_eq_ofK]⟩
  | .atom _, _ | .call .., _ | .callIf .., _ | .ite .., _ | .match_ .., _ | .ret _, _ => trivial

private theorem an_disp : anSel0.all (dispOn (.n (val% «child_claim_list_any» "rest"))) = true ∧
    anSel1.all (dispOn (.n (val% «child_claim_list_any» "rest"))) = true ∧
    anSel2.all (dispOn (.n (val% «child_claim_list_any» "rest"))) = true := by
  decide +kernel

/-- **The walk under `σ`**: the run `σ`'s branches select, `rest` a power of `g` below `17`. -/
theorem an_walk (σ : Val) {r : ℕ} (hr : σ (.n (val% «child_claim_list_any» "rest")) = gen ^ r)
    (hr17 : r < 17) : walk σ (fn% «child_claim_list_any»).body =
    .ret ((if σ anC = 0 then (if σ anC2 = 0 then anSel0 else anSel1) else anSel2).flatMap (flEvs σ))
      [.n (val% «child_claim_list_any» "s10#0"), .n (val% «child_claim_list_any» "s10#0[1]")] := by
  obtain ⟨d0, d1, d2⟩ := an_disp
  have hd : ∀ t ∈ selL σ (anPre ++ .ite anC (anZpre ++ [.ite anC2 anZ1 anZ2]) anN :: anPost), DispOk σ t := by
    rw [an_selL]
    split_ifs
    exacts [dispOk_on hr hr17 d0, dispOk_on hr hr17 d1, dispOk_on hr hr17 d2]
  rw [an_body, walk_selL_ret σ _ _ an_brFlat hd, an_selL]

/-! ## What each run places, calls, loads and pops -/

theorem anSel_flat : anSel0.all Core.Stmt.flat = true ∧ anSel1.all Core.Stmt.flat = true ∧
    anSel2.all Core.Stmt.flat = true := by
  decide +kernel

theorem anSel_addrs : anSel0.filterMap Main.Stmt.addrS = [] ∧ anSel1.filterMap Main.Stmt.addrS = [] ∧
    anSel2.filterMap Main.Stmt.addrS = [] := by
  decide +kernel

theorem anSel_allocs :
    anSel0.filterMap Main.Stmt.allocSz =
      [(.n (val% «child_claim_list_any» "chain"), .inr (.n (val% «child_claim_list_any» "chain~4")))] ∧
    anSel1.filterMap Main.Stmt.allocSz =
      [(.n (val% «child_claim_list_any» "chain"), .inr (.n (val% «child_claim_list_any» "chain~4")))] ∧
    anSel2.filterMap Main.Stmt.allocSz =
      [(.n (val% «child_claim_list_any» "chain"), .inr (.n (val% «child_claim_list_any» "chain~4")))] := by
  decide +kernel

theorem anSel_noLoadIte : anSel0.all B1.noLoadIte = true ∧ anSel1.all B1.noLoadIte = true ∧
    anSel2.all B1.noLoadIte = true := by
  decide +kernel

theorem anSel_flatND : anSel0.all flatND = true ∧ anSel1.all flatND = true ∧ anSel2.all flatND = true := by
  decide +kernel

/-- **The runs' loads**: the first frame's claims' and the token stored in the record after `chain`. -/
theorem anSel_loads :
    loadsB anMap .reg .e (AnName.off 0) 0 [] (anSel0.filterMap B1.Stmt.loadS) = true ∧
    loadsB anMap .reg .e (AnName.off 1) claimGroup [(.v .chain, keccakState + fsToken)]
      (anSel1.filterMap B1.Stmt.loadS) = true ∧
    loadsB anMap .reg .e (AnName.off 2) claimBig [(.v .chain, keccakState + fsToken)]
      (anSel2.filterMap B1.Stmt.loadS) = true := by
  decide +kernel

/-- **The runs' skeletons**: the first frame's claims' indices, then the frames of the loops and the
last claims. -/
theorem anSel_pops : idxSkelB anMap (AnName.off 0) 0 1 (anSel0.filterMap popSD) = true ∧
    idxSkelB anMap (AnName.off 1) claimGroup 2 (anSel1.filterMap popSD) = true ∧
    idxSkelB anMap (AnName.off 2) claimBig 3 (anSel2.filterMap popSD) = true := by
  decide +kernel

/-- A run's statements before its dispatch, the dispatch, those after. -/
noncomputable def dPre (l : List Stmt) : List Stmt := l.takeWhile notDisp
/-- See `dPre`. -/
noncomputable def dStmt (l : List Stmt) : Stmt := (l.dropWhile notDisp).headD (.ret [])
/-- See `dPre`. -/
noncomputable def dPost (l : List Stmt) : List Stmt := (l.dropWhile notDisp).drop 1

theorem anSel_split : anSel0 = dPre anSel0 ++ dStmt anSel0 :: dPost anSel0 ∧
    anSel1 = dPre anSel1 ++ dStmt anSel1 :: dPost anSel1 ∧
    anSel2 = dPre anSel2 ++ dStmt anSel2 :: dPost anSel2 :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

theorem anSel_noDisp : (dPre anSel0).all notDisp = true ∧ (dPost anSel0).all notDisp = true ∧
    (dPre anSel1).all notDisp = true ∧ (dPost anSel1).all notDisp = true ∧
    (dPre anSel2).all notDisp = true ∧ (dPost anSel2).all notDisp = true := by
  decide +kernel

/-- The last claims' callees: `child_claim_list_last__L{k}_L{f}` at `17 f + k` in `cclNames`. -/
theorem anSel_disp :
    dStmt anSel0 = .dispatch (.n (val% «child_claim_list_any» "rest")) ((cclNames.drop 17).take 17)
      [.n (val% «child_claim_list_any» "last"), .n (val% «child_claim_list_any» "entries_ptr"),
        .n (val% «child_claim_list_any» "region"), .n (val% «child_claim_list_any» "tail_base"),
        .n (val% «child_claim_list_any» "last_g")]
      [.n (val% «child_claim_list_any» "d0@1"), .n (val% «child_claim_list_any» "d1@1")] ∧
    dStmt anSel1 = .dispatch (.n (val% «child_claim_list_any» "rest")) (cclNames.take 17)
      [.n (val% «child_claim_list_any» "last"), .n (val% «child_claim_list_any» "entries_ptr"),
        .n (val% «child_claim_list_any» "region"), .n (val% «child_claim_list_any» "tail_base"),
        .n (val% «child_claim_list_any» "last_g")]
      [.n (val% «child_claim_list_any» "d0@2"), .n (val% «child_claim_list_any» "d1@2")] ∧
    dStmt anSel2 = .dispatch (.n (val% «child_claim_list_any» "rest")) (cclNames.take 17)
      [.n (val% «child_claim_list_any» "last"), .n (val% «child_claim_list_any» "entries_ptr"),
        .n (val% «child_claim_list_any» "region"), .n (val% «child_claim_list_any» "tail_base"),
        .n (val% «child_claim_list_any» "last_g")]
      [.n (val% «child_claim_list_any» "d0@3"), .n (val% «child_claim_list_any» "d1@3")] :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

theorem anSel_calls : (dPre anSel0).filterMap Main.Stmt.callS = [] ∧ (dPost anSel0).filterMap Main.Stmt.callS = [] ∧
    (dPre anSel1).filterMap Main.Stmt.callS = [(some (.n (val% «child_claim_list_any» "s7.e.s0.t.s2#1")),
      fn_idx% «child_claim_list_any_loop0», [.n (val% «child_claim_list_any» "s7.e.s0.t.s2#2"),
        .n (val% «child_claim_list_any» "groups"), .n (val% «child_claim_list_any» "chain"),
        .n (val% «child_claim_list_any» "entries_ptr"), .n (val% «child_claim_list_any» "region"),
        .n (val% «child_claim_list_any» "base"), .n (val% «child_claim_list_any» "last_g")], [])] ∧
    (dPost anSel1).filterMap Main.Stmt.callS = [] ∧
    (dPre anSel2).filterMap Main.Stmt.callS = [(some (.n (val% «child_claim_list_any» "s7.t.s2#1")),
      fn_idx% «child_claim_list_any_loop1», [.n (val% «child_claim_list_any» "s7.t.s2#2"),
        .n (val% «child_claim_list_any» "bigs"), .n (val% «child_claim_list_any» "chain"),
        .n (val% «child_claim_list_any» "entries_ptr"), .n (val% «child_claim_list_any» "region"),
        .n (val% «child_claim_list_any» "base"), .n (val% «child_claim_list_any» "last_g")], []),
      (some (.n (val% «child_claim_list_any» "s7.t.s3#1")),
      fn_idx% «child_claim_list_any_loop2», [.n (val% «child_claim_list_any» "s7.t.s3#2"),
        .n (val% «child_claim_list_any» "groups"), .n (val% «child_claim_list_any» "mid"),
        .n (val% «child_claim_list_any» "entries_ptr"), .n (val% «child_claim_list_any» "region"),
        .n (val% «child_claim_list_any» "mid_base"), .n (val% «child_claim_list_any» "last_g")], [])] ∧
    (dPost anSel2).filterMap Main.Stmt.callS = [] := by
  decide +kernel

theorem cclNames_take (r : ℕ) (hr : r < 17) : (cclNames.take 17).getD r 0 = cclNames.getD r 0 ∧
    ((cclNames.drop 17).take 17).getD r 0 = cclNames.getD (17 + r) 0 := by
  constructor
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hr]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hr, List.getElem?_drop]

/-! ## The valuation of the names -/

/-- **The core values at a valuation of `anyRef`'s names**: their terms' words. -/
theorem anσ (ρ : AnName → E) :
    anMap.sig ρ (.n (val% «child_claim_list_any» "entries_ptr")) = ρ .e ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "region")) = ρ .reg ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "base")) = ρ .base ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "bigs")) = ρ .b ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "groups")) = ρ .g ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "rest")) = ρ .r ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "last_g")) = ρ .lastg ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "chain")) = ρ .chain ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "chain~4")) =
      ρ .b * ρ .g * word 2 0 * (ρ .b * ρ .g * word 2 0) * (ρ .b * ρ .g * word 2 0) ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "mid")) = anMid.eval ρ ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "mid_base")) = anMidB.eval ρ ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "last")) = anLast.eval ρ ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "tail_base")) = anLastB.eval ρ ∧
    anMap.sig ρ anC = ρ .b + word 1 0 ∧ anMap.sig ρ anC2 = ρ .g + word 1 0 ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "s7.e.s0.t.s2#1")) = word 2 0 + ρ .g ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "s7.e.s0.t.s2#2")) = word 2 0 ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "s7.t.s2#1")) = word 2 0 + ρ .b ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "s7.t.s2#2")) = word 2 0 ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "s7.t.s3#1")) = word 1 0 + ρ .g ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "s7.t.s3#2")) = word 1 0 ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "d0@1")) = ρ (.res 0 0) ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "d1@1")) = ρ (.res 0 1) ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "d0@2")) = ρ (.res 1 0) ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "d1@2")) = ρ (.res 1 1) ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "d0@3")) = ρ (.res 2 0) ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "d1@3")) = ρ (.res 2 1) :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

end
end LeanVM.Guest.B1.Digest
