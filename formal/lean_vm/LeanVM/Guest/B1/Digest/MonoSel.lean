/-
  LeanVM.Guest.B1.Digest.MonoSel

  `child_claim_list_mono`'s body under a valuation: the three runs its branches select, what each places, calls,
  loads and pops, and the core values' words at a valuation of `mbRef`'s names.
-/

module

public import LeanVM.Guest.B1.Digest.MonoBody
public import LeanVM.Guest.B1.Digest.ClaimChainPlaced
public import LeanVM.Guest.B1.Digest.PlacedPops
public import LeanVM.Guest.B1.Digest.RefLoads
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.child_claim_list_mono
import LeanVM.KernelRfl

/-!
# `child_claim_list_mono`'s runs

The body is a straight run, a branch on `bigs + 1` (the fresh last claims or a first group frame on
`groups + 1`, else a first big frame) and a straight run (`mb_body`). Under a valuation whose `rest` names one of
the `CLAIM_GROUP` last claims it runs one of three flat lists, `mbSel0` (fresh), `mbSel1` (a first group),
`mbSel2` (a first big frame) (`mb_walk`), whose placed parts the kernel evaluates (`mbSel_*`): their buffer, their
loads (`mbLoads`, the terms of `mbRef`), their frames (the loops' calls, then the last claims' dispatch,
`callSF_lastDisp`), their skeletons (`hintSkelB`: the first frame's gap hints, of the names `.gap br j`, then the
frames). `mbσ`: the words of the values the runs compute, at a valuation of `mbRef`'s names.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (flEvs DispOk)
open LeanVM.Guest.B1.Main (spliceS)

@[expose] public section

/-! ## Skeletons of hints -/

section Skel

variable {X : Type} [DecidableEq X]

/-- An entry naming `x`. -/
def ownerIs (x : X) : Tm X × Bool → Bool
  | (.v y, _) => decide (y = x)
  | _ => false

theorem ownerIs_eq {x : X} {e : Tm X × Bool} (h : ownerIs x e = true) : e.1 = .v x := by
  obtain ⟨t, b⟩ := e
  cases t with
  | v y => simp only [ownerIs, decide_eq_true_eq] at h; rw [h]
  | _ => simp [ownerIs] at h

/-- A hint of the stream `s` into one value the map names `x`. -/
noncomputable def hintB (s : String) (m : Map X) (x : X) : Option (String × Dest) → Bool
  | some (s', .stack [v]) => decide (s' = s) && ownerIs x (m.e v.idx)
  | _ => false

theorem hintB_sound {s : String} {m : Map X} {x : X} {e : Option (String × Dest)} (h : hintB s m x e = true) :
    ∃ v, e = some (s, .stack [v]) ∧ ∀ ρ, m.sig ρ v = ρ x := by
  unfold hintB at h
  split at h
  · rename_i s' v
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨v, rfl, fun ρ => by rw [Map.sig, Map.h, ownerIs_eq h]; rfl⟩
  · exact absurd h Bool.false_ne_true

/-- **A skeleton of `k` hints of the stream `s`, hint `j` of the name `off j`, then `r` frames.** -/
noncomputable def hintSkelB (s : String) (m : Map X) (off : ℕ → X) (k r : ℕ) (sk : List (Option (String × Dest))) :
    Bool :=
  decide (sk.length = k + r) && (List.range k).all (fun j => hintB s m (off j) (sk.getD j none)) &&
    (sk.drop k).all Option.isNone

theorem spliceS_hints {s : String} {m : Map X} {rd : Reader} {ρ : X → E} (ks : List (List Pop)) :
    ∀ (k : ℕ) (off : ℕ → X) (sk : List (Option (String × Dest))), k ≤ sk.length →
      (∀ j < k, hintB s m (off j) (sk.getD j none) = true) →
      spliceS rd (m.sig ρ) sk ks = (List.range k).map (fun j => (s, [ρ (off j)])) ++
        spliceS rd (m.sig ρ) (sk.drop k) ks
  | 0, _, _, _, _ => rfl
  | k + 1, off, e :: sk, hl, hh => by
    obtain ⟨v, rfl, hv⟩ := hintB_sound (hh 0 (by omega))
    rw [spliceS, spliceS_hints ks k (fun j => off (j + 1)) sk (by simp at hl; omega)
      (fun j hj => by simpa using hh (j + 1) (by omega)), List.range_succ_eq_map, List.map_cons, List.map_map,
      List.drop_succ_cons, List.cons_append]
    simp only [Dest.words, List.map_cons, List.map_nil, hv]
    rfl

/-- **The skeleton's entries**: the hints' words, then the `r` callees'. -/
theorem hintSkelB_spliceS {s : String} {m : Map X} {off : ℕ → X} {k r : ℕ} {sk : List (Option (String × Dest))}
    (h : hintSkelB s m off k r sk = true) (rd : Reader) (ρ : X → E) (ks : List (List Pop)) :
    spliceS rd (m.sig ρ) sk ks = (List.range k).map (fun j => (s, [ρ (off j)])) ++
      ((List.range r).map fun i => ks.getD i []).flatten := by
  simp only [hintSkelB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hl, hh⟩, hn⟩ := h
  have hd : sk.drop k = List.replicate r none := by
    refine List.eq_replicate_iff.mpr ⟨by simp [hl], fun x hx => ?_⟩
    have := hn x hx
    cases x <;> simp_all
  rw [spliceS_hints ks k off sk (by omega) hh, hd, spliceS_nones]

end Skel

/-! ## Frames with a last dispatch -/

/-- A dispatch's selector, callees, arguments and returns. -/
def dispOf : Stmt → Option (V × List FnId × List V × List V)
  | .dispatch x fs args rets => some (x, fs, args, rets)
  | _ => none

/-- Every dispatch comes after every other frame. -/
def lastDispOk : List Stmt → Bool
  | [] => true
  | s :: l => (match s with
      | .dispatch .. => (l.filterMap Main.Stmt.callS).isEmpty && (l.filterMap dispOf).isEmpty
      | _ => true) && lastDispOk l

/-- **The frames of a run whose dispatches come last**: its calls, then its dispatches' callees at `σ`. -/
theorem callSF_lastDisp {σ : Val} : ∀ l : List Stmt, lastDispOk l = true →
    l.filterMap (Stmt.callSF σ) = l.filterMap Main.Stmt.callS ++
      (l.filterMap dispOf).map fun d => (none, d.2.1.getD (logG (σ d.1)) 0, d.2.2.1, d.2.2.2)
  | [], _ => rfl
  | s :: l, h => by
    simp only [lastDispOk, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    cases s with
    | dispatch x fs args rets =>
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h1
      have e1 := callSF_lastDisp (σ := σ) l h2
      rw [h1.1, h1.2, List.nil_append, List.map_nil] at e1
      simp only [List.filterMap_cons, Stmt.callSF, Main.Stmt.callS, dispOf, e1, h1.1, h1.2]
      rfl
    | _ =>
      simp only [List.filterMap_cons, Stmt.callSF, dispOf, callSF_lastDisp (σ := σ) l h2]
      split <;> simp

/-- A dispatch on `x` among `CLAIM_GROUP` callees, or another statement. -/
def dispRest (x : V) : Stmt → Bool
  | .dispatch y fs _ _ => decide (y = x) && decide (fs.length = claimGroup)
  | _ => true

theorem dispOk_of_rest {σ : Val} {x : V} {c : ℕ} (hc : c < claimGroup) (hx : σ x = gen ^ c) {l : List Stmt}
    (h : l.all (dispRest x) = true) : ∀ t ∈ l, DispOk σ t := by
  intro t ht
  have := List.all_eq_true.mp h t ht
  cases t with
  | dispatch y fs _ _ =>
    simp only [dispRest, Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨rfl, hl⟩ := this
    exact ⟨c, by rw [hl]; exact hc, by simp only [claimGroup] at hc; omega, by rw [hx, gen_pow_eq_ofK]⟩
  | _ => trivial

/-! ## The body -/

/-- `child_claim_list_mono`'s statements before its branch. -/
noncomputable def mbPre : List Stmt := (fn% «child_claim_list_mono»).body.takeWhile notIte
/-- Its branch. -/
noncomputable def mbIt : Stmt := ((fn% «child_claim_list_mono»).body.dropWhile notIte).headD (.ret [])
/-- Its statements after the branch, before the `ret`. -/
noncomputable def mbPost : List Stmt := (((fn% «child_claim_list_mono»).body.dropWhile notIte).drop 1).dropLast
/-- The arm at `bigs = 1`: before the inner branch. -/
noncomputable def mbZpre : List Stmt := (iteParts mbIt).2.1.takeWhile notIte
/-- The inner branch's arms: the fresh last claims, a first group frame. -/
noncomputable def mbZ1 : List Stmt := (iteParts ((iteParts mbIt).2.1.getLastD (.ret []))).2.1
/-- See `mbZ1`. -/
noncomputable def mbZ2 : List Stmt := (iteParts ((iteParts mbIt).2.1.getLastD (.ret []))).2.2
/-- The arm at `bigs ≠ 1`: a first big frame. -/
noncomputable def mbN : List Stmt := (iteParts mbIt).2.2

/-- The branch's condition, `bigs + 1`. -/
abbrev mbC : V := .n (val% «child_claim_list_mono» "s4#1")
/-- The inner branch's condition, `groups + 1`. -/
abbrev mbC2 : V := .n (val% «child_claim_list_mono» "s4.e.s0#1")
/-- The last claims' selector, `rest`. -/
abbrev mbR : V := .n (val% «child_claim_list_mono» "rest")

theorem mb_find : coreProgram.find? fn_idx% «child_claim_list_mono» = some fn% «child_claim_list_mono» :=
  coreProgram_find?_nth (j := idx% «child_claim_list_mono») (f := fn% «child_claim_list_mono») (by kernel_rfl)

theorem mb_body : (fn% «child_claim_list_mono»).body =
    (mbPre ++ .ite mbC (mbZpre ++ [.ite mbC2 mbZ1 mbZ2]) mbN :: mbPost) ++
      [.ret [.n (val% «child_claim_list_mono» "s7#0"), .n (val% «child_claim_list_mono» "s7#0[1]")]] := by
  kernel_rfl

theorem mb_params : (fn% «child_claim_list_mono»).params =
    [.n (val% «child_claim_list_mono» "entries_ptr"), .n (val% «child_claim_list_mono» "region"),
      .n (val% «child_claim_list_mono» "base"), .n (val% «child_claim_list_mono» "limit_g"),
      .n (val% «child_claim_list_mono» "bigs"), .n (val% «child_claim_list_mono» "groups"), mbR] := by
  kernel_rfl

theorem mb_not_loop : coreProgram.loop fn_idx% «child_claim_list_mono» = false := by decide +kernel

/-- The fresh last claims' run. -/
noncomputable def mbSel0 : List Stmt :=
  mbPre ++ .ite mbC [] [] :: (mbZpre ++ .ite mbC2 [] [] :: mbZ1 ++ mbPost)
/-- A first group frame's run. -/
noncomputable def mbSel1 : List Stmt :=
  mbPre ++ .ite mbC [] [] :: (mbZpre ++ .ite mbC2 [] [] :: mbZ2 ++ mbPost)
/-- A first big frame's run. -/
noncomputable def mbSel2 : List Stmt := mbPre ++ .ite mbC [] [] :: (mbN ++ mbPost)

theorem mb_brFlat : brFlatL (mbPre ++ .ite mbC (mbZpre ++ [.ite mbC2 mbZ1 mbZ2]) mbN :: mbPost) = true := by
  decide +kernel

private theorem mb_notIte : mbPre.all notIte = true ∧ mbPost.all notIte = true ∧ mbZpre.all notIte = true ∧
    mbZ1.all notIte = true ∧ mbZ2.all notIte = true ∧ mbN.all notIte = true := by
  decide +kernel

/-- **The run under `σ`**: the branches `σ` takes. -/
theorem mb_selL (σ : Val) :
    selL σ (mbPre ++ .ite mbC (mbZpre ++ [.ite mbC2 mbZ1 mbZ2]) mbN :: mbPost) =
      if σ mbC = 0 then (if σ mbC2 = 0 then mbSel0 else mbSel1) else mbSel2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mb_notIte
  rw [selL_append, selL_of_notIte σ _ h1, selL, selS, selL_of_notIte σ _ h2, selL_of_notIte σ _ h6,
    selL_append, selL_of_notIte σ _ h3, selL_ite, selL_of_notIte σ _ h4, selL_of_notIte σ _ h5]
  unfold mbSel0 mbSel1 mbSel2
  split_ifs <;> simp

theorem mbSel_disp : mbSel0.all (dispRest mbR) = true ∧ mbSel1.all (dispRest mbR) = true ∧
    mbSel2.all (dispRest mbR) = true := by
  decide +kernel

/-- **The walk under `σ`**, its last claims' selector `rest` naming one: the run `σ`'s branches select. -/
theorem mb_walk {σ : Val} {c : ℕ} (hc : c < claimGroup) (hr : σ mbR = gen ^ c) :
    walk σ (fn% «child_claim_list_mono»).body =
      .ret ((if σ mbC = 0 then (if σ mbC2 = 0 then mbSel0 else mbSel1) else mbSel2).flatMap (flEvs σ))
        [.n (val% «child_claim_list_mono» "s7#0"), .n (val% «child_claim_list_mono» "s7#0[1]")] := by
  obtain ⟨d0, d1, d2⟩ := mbSel_disp
  have hd : ∀ t ∈ selL σ (mbPre ++ .ite mbC (mbZpre ++ [.ite mbC2 mbZ1 mbZ2]) mbN :: mbPost), DispOk σ t := by
    rw [mb_selL]
    split_ifs
    exacts [dispOk_of_rest hc hr d0, dispOk_of_rest hc hr d1, dispOk_of_rest hc hr d2]
  rw [mb_body, walk_selL_ret σ _ _ mb_brFlat hd, mb_selL]

/-! ## What each run places, calls, loads and pops -/

theorem mbSel_flat : mbSel0.all Core.Stmt.flat = true ∧ mbSel1.all Core.Stmt.flat = true ∧ mbSel2.all Core.Stmt.flat = true := by
  decide +kernel

theorem mbSel_addrs : mbSel0.filterMap Main.Stmt.addrS = [] ∧ mbSel1.filterMap Main.Stmt.addrS = [] ∧
    mbSel2.filterMap Main.Stmt.addrS = [] := by
  decide +kernel

/-- The chain buffer, its size `chain~5`. -/
abbrev mbAlloc : List (V × (ℕ ⊕ V)) :=
  [(.n (val% «child_claim_list_mono» "chain"), .inr (.n (val% «child_claim_list_mono» "chain~5")))]

theorem mbSel_allocs : mbSel0.filterMap Main.Stmt.allocSz = mbAlloc ∧ mbSel1.filterMap Main.Stmt.allocSz = mbAlloc ∧
    mbSel2.filterMap Main.Stmt.allocSz = mbAlloc := by
  decide +kernel

theorem mbSel_noLoadIte : mbSel0.all B1.noLoadIte = true ∧ mbSel1.all B1.noLoadIte = true ∧
    mbSel2.all B1.noLoadIte = true := by
  decide +kernel

theorem mbSel_flatND : mbSel0.all flatND = true ∧ mbSel1.all flatND = true ∧ mbSel2.all flatND = true := by
  decide +kernel

theorem mbSel_lastDisp : lastDispOk mbSel0 = true ∧ lastDispOk mbSel1 = true ∧ lastDispOk mbSel2 = true := by
  decide +kernel

/-- The last claims' specializations at `fresh = f`. -/
def mlSlice (f : ℕ) : List FnId := (List.range claimGroup).map fun k => mlNames.getD (17 * f + k) 0

/-- The last claims' arguments and returns in run `i`: `last`, its slot and entry (or `region`, `entries`), the
caller's `region`, `base`, `limit_g`. -/
abbrev mbLastArgs (cov ent : V) : List V :=
  [.n (val% «child_claim_list_mono» "last"), cov, ent, .n (val% «child_claim_list_mono» "region"),
    .n (val% «child_claim_list_mono» "base"), .n (val% «child_claim_list_mono» "limit_g")]

theorem mbSel_calls0 : mbSel0.filterMap Main.Stmt.callS = [] := by decide +kernel

theorem mbSel_disp0 : mbSel0.filterMap dispOf = [(mbR, mlSlice 1,
      mbLastArgs (.n (val% «child_claim_list_mono» "region")) (.n (val% «child_claim_list_mono» "entries_ptr")),
      [.n (val% «child_claim_list_mono» "d0@1"), .n (val% «child_claim_list_mono» "d1@1")])] := by
  decide +kernel

theorem mbSel_calls1 : mbSel1.filterMap Main.Stmt.callS = [(some (.n (val% «child_claim_list_mono» "s4.e.s0.t.s2#1")),
      fn_idx% «child_claim_list_mono_loop0»,
      [.n (val% «child_claim_list_mono» "s4.e.s0.t.s2#2"), .n (val% «child_claim_list_mono» "groups"),
        .n (val% «child_claim_list_mono» "chain"), .n (val% «child_claim_list_mono» "base")], [])] := by
  decide +kernel

theorem mbSel_disp1 : mbSel1.filterMap dispOf = [(mbR, mlSlice 0,
      mbLastArgs (.n (val% «child_claim_list_mono» "s4.e.s0.t.s3#0")) (.n (val% «child_claim_list_mono» "s4.e.s0.t.s4#0")),
      [.n (val% «child_claim_list_mono» "d0@2"), .n (val% «child_claim_list_mono» "d1@2")])] := by
  decide +kernel

theorem mbSel_calls2 : mbSel2.filterMap Main.Stmt.callS = [(some (.n (val% «child_claim_list_mono» "s4.t.s2#1")),
      fn_idx% «child_claim_list_mono_loop1»,
      [.n (val% «child_claim_list_mono» "s4.t.s2#2"), .n (val% «child_claim_list_mono» "bigs"),
        .n (val% «child_claim_list_mono» "chain"), .n (val% «child_claim_list_mono» "base")], []),
      (some (.n (val% «child_claim_list_mono» "s4.t.s3#1")), fn_idx% «child_claim_list_mono_loop2»,
      [.n (val% «child_claim_list_mono» "s4.t.s3#2"), .n (val% «child_claim_list_mono» "groups"),
        .n (val% «child_claim_list_mono» "mid"), .n (val% «child_claim_list_mono» "base")], [])] := by
  decide +kernel

theorem mbSel_disp2 : mbSel2.filterMap dispOf = [(mbR, mlSlice 0,
      mbLastArgs (.n (val% «child_claim_list_mono» "s4.t.s4#0")) (.n (val% «child_claim_list_mono» "s4.t.s5#0")),
      [.n (val% «child_claim_list_mono» "d0@3"), .n (val% «child_claim_list_mono» "d1@3")])] := by
  decide +kernel

/-- A first frame's loads in branch `br`, `G` claims: its claims' slots and cells, the next record's slot and
entry, its token, then `last`'s slot and entry. -/
def mbLoads (br G : ℕ) : List (Tm MbName × ℕ) :=
  (List.range G).flatMap (fun j => (mbCov br (j + 1), j) ::
    (List.range claimCells).map fun c => (mbEnt br (j + 1), claimCells * j + c)) ++
    [(.v .chain, monoRec + keccakState), (.v .chain, monoRec + keccakState + 1), (.v .chain, monoRec + fsToken),
      (mbLast, keccakState), (mbLast, keccakState + 1)]

theorem mbSel_loads : mbSel0.filterMap B1.Stmt.loadS = [] ∧
    mapLoadsOk mbMap (mbSel1.filterMap B1.Stmt.loadS) (mbLoads 0 claimGroup) = true ∧
    mapLoadsOk mbMap (mbSel2.filterMap B1.Stmt.loadS) (mbLoads 1 claimBig) = true := by
  decide +kernel

theorem mbSel_pops : mbSel0.filterMap popSD = [none] ∧
    hintSkelB "child_claim_gap" mbMap (fun j => .gap 0 j) claimGroup 2 (mbSel1.filterMap popSD) = true ∧
    hintSkelB "child_claim_gap" mbMap (fun j => .gap 1 j) claimBig 3 (mbSel2.filterMap popSD) = true := by
  decide +kernel

/-- The names the runs' calls return into. -/
def mbOwners : List (ℕ × MbName) :=
  [(val% «child_claim_list_mono» "chain", .chain),
    (val% «child_claim_list_mono» "s4.e.s0.t.s3#0", .lc 1), (val% «child_claim_list_mono» "s4.e.s0.t.s4#0", .le 1),
    (val% «child_claim_list_mono» "s4.t.s4#0", .lc 2), (val% «child_claim_list_mono» "s4.t.s5#0", .le 2),
    (val% «child_claim_list_mono» "d0@1", .res 0 0), (val% «child_claim_list_mono» "d1@1", .res 0 1),
    (val% «child_claim_list_mono» "d0@2", .res 1 0), (val% «child_claim_list_mono» "d1@2", .res 1 1),
    (val% «child_claim_list_mono» "d0@3", .res 2 0), (val% «child_claim_list_mono» "d1@3", .res 2 1)]

theorem mb_owners : ownersAt mbMap mbOwners = true := by decide +kernel

/-! ## The values the runs compute -/

/-- **The core values at a valuation of `mbRef`'s names**: their terms' words. -/
theorem mbσ (ρ : MbName → E) :
    mbMap.sig ρ (.n (val% «child_claim_list_mono» "chain~5")) =
      ρ .b * ρ .g * word 2 0 * (ρ .b * ρ .g * word 2 0) * (ρ .b * ρ .g * word 2 0 * (ρ .b * ρ .g * word 2 0)) *
        (ρ .b * ρ .g * word 2 0) ∧
    mbMap.sig ρ (.n (val% «child_claim_list_mono» "mid")) = mbMid.eval ρ ∧
    mbMap.sig ρ (.n (val% «child_claim_list_mono» "last")) = mbLast.eval ρ ∧
    mbMap.sig ρ mbC = ρ .b + word 1 0 ∧ mbMap.sig ρ mbC2 = ρ .g + word 1 0 ∧
    mbMap.sig ρ (.n (val% «child_claim_list_mono» "s4.e.s0.t.s2#1")) = word 2 0 + ρ .g ∧
    mbMap.sig ρ (.n (val% «child_claim_list_mono» "s4.e.s0.t.s2#2")) = word 2 0 ∧
    mbMap.sig ρ (.n (val% «child_claim_list_mono» "s4.t.s2#1")) = word 2 0 + ρ .b ∧
    mbMap.sig ρ (.n (val% «child_claim_list_mono» "s4.t.s2#2")) = word 2 0 ∧
    mbMap.sig ρ (.n (val% «child_claim_list_mono» "s4.t.s3#1")) = word 1 0 + ρ .g ∧
    mbMap.sig ρ (.n (val% «child_claim_list_mono» "s4.t.s3#2")) = word 1 0 :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

end
end LeanVM.Guest.B1.Digest
