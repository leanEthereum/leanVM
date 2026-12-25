/-
  LeanVM.Guest.B1.Digest.ChildDigestPlaced

  `child_claim_list_digest` complete, placed, by a tree of honest shape popping the split, the hint
  `child_mono` and its walk's entries, on either walk (`ChildDigestAny`, `ChildDigestMono`).
-/

module

public import LeanVM.Guest.B1.Digest.ChildDigestStmt
public import LeanVM.Guest.B1.Digest.ChildDigest
public import LeanVM.Guest.B1.Digest.AnyPlaced
public import LeanVM.Guest.B1.Digest.MonoPlaced
public import LeanVM.Guest.B1.Digest.ClaimPops
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Digest.CompleteSmall
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«child_claim_list_digest__L»
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.FieldBits
import LeanVM.KernelRfl
import Mathlib.Tactic.NormNum

/-!
# `child_claim_list_digest`, placed

The body: the empty list's hash, or `list_split`, the hint `child_mono` and a branch on it to the
gap walk or the walk by hinted indices (`cc_body`). `cc_completeAt`: given its walk complete with its
pops and its relation on the memory, the digest is complete, placed, by a tree of honest shape popping
`ccPopsW`; `childDigestAny_ok` instantiates it with `child_claim_list_any_completeAtTB`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (flEvs DispOk LowDef Kid KidsDTBR kidsBoundL CompleteAtDTBR Returns flatCalls bufL)
open LeanVM.Guest.B1.Main (Layout MemL RegionL memL_append spliceS ccHonest ccHint)

@[expose] public section

variable {nc : ℕ} {W : ListFns}

/-! ## The body -/

/-- `child_claim_list_digest`'s core function at a compiled size. -/
noncomputable def ccFn (W : ListFns) : Fn := W.pick (fn% «child_claim_list_digest__L5») (fn% «child_claim_list_digest__L3»)

/-- Its link map at a compiled size. -/
noncomputable def ccdMap (W : ListFns) : Map CcdName := W.pick ccdMap5 ccdMap3

/-- **The core function is linked to `ccdRef`**, at a compiled size. -/
theorem ccd_linked (hW : W ∈ listFnsAll) : (ccdMap W).checkC (ccFn W) (ccdRef W) = true := by
  rcases W.eq_of_mem hW with rfl | rfl
  · exact ccd_linked5
  · exact ccd_linked3

noncomputable def ccPre (W : ListFns) : List Stmt := (ccFn W).body.takeWhile notIte
noncomputable def ccIt (W : ListFns) : Stmt := ((ccFn W).body.dropWhile notIte).headD (.ret [])
noncomputable def ccPost (W : ListFns) : List Stmt := (((ccFn W).body.dropWhile notIte).drop 1).dropLast
noncomputable def ccZ (W : ListFns) : List Stmt := (iteParts (ccIt W)).2.1
noncomputable def ccN (W : ListFns) : List Stmt := (iteParts (ccIt W)).2.2
noncomputable def ccNpre (W : ListFns) : List Stmt := (ccN W).takeWhile notIte
noncomputable def ccM (W : ListFns) : List Stmt := (iteParts ((ccN W).getLastD (.ret []))).2.1
noncomputable def ccA (W : ListFns) : List Stmt := (iteParts ((ccN W).getLastD (.ret []))).2.2

/-- The branch's condition, `n_g + 1`. -/
abbrev ccC : V := .n (valf% «child_claim_list_digest» "s1#1")
/-- The walk's condition, `child_mono + g`. -/
abbrev ccC2 : V := .n (valf% «child_claim_list_digest» "s1.e.s2#1")

theorem cc_find (hW : W ∈ listFnsAll) : coreProgram.find? W.childDigest = some (ccFn W) := by
  rcases W.eq_of_mem hW with rfl | rfl
  · exact find% «child_claim_list_digest__L5»
  · exact find% «child_claim_list_digest__L3»

theorem cc_body (hW : W ∈ listFnsAll) : (ccFn W).body =
    ((ccPre W) ++ .ite ccC (ccZ W) ((ccNpre W) ++ [.ite ccC2 (ccM W) (ccA W)]) :: (ccPost W)) ++
      [.ret [.n (valf% «child_claim_list_digest» "s2#0"), .n (valf% «child_claim_list_digest» "s2#0[1]")]] := by
  rcases W.eq_of_mem hW with rfl | rfl <;> kernel_rfl

theorem cc_not_loop (hW : W ∈ listFnsAll) : coreProgram.loop W.childDigest = false := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

/-- The empty list's run. -/
noncomputable def ccSel0 (W : ListFns) : List Stmt := (ccPre W) ++ .ite ccC [] [] :: ((ccZ W) ++ (ccPost W))
/-- The gap walk's run. -/
noncomputable def ccSelM (W : ListFns) : List Stmt := (ccPre W) ++ .ite ccC [] [] :: ((ccNpre W) ++ .ite ccC2 [] [] :: (ccM W) ++ (ccPost W))
/-- The walk by hinted indices' run. -/
noncomputable def ccSelA (W : ListFns) : List Stmt := (ccPre W) ++ .ite ccC [] [] :: ((ccNpre W) ++ .ite ccC2 [] [] :: (ccA W) ++ (ccPost W))

private theorem cc_shape (hW : W ∈ listFnsAll) : brFlatL ((ccPre W) ++ .ite ccC (ccZ W) ((ccNpre W) ++ [.ite ccC2 (ccM W) (ccA W)]) :: (ccPost W)) = true ∧
    (ccPre W).all notIte = true ∧ (ccPost W).all notIte = true ∧ (ccZ W).all notIte = true ∧ (ccNpre W).all notIte = true ∧
    (ccM W).all notIte = true ∧ (ccA W).all notIte = true ∧ (ccSel0 W).all notDisp = true ∧ (ccSelM W).all notDisp = true ∧
    (ccSelA W).all notDisp = true := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

theorem cc_walk (hW : W ∈ listFnsAll) (σ : Val) : walk σ (ccFn W).body =
    .ret ((if σ ccC = 0 then (ccSel0 W) else if σ ccC2 = 0 then (ccSelM W) else (ccSelA W)).flatMap (flEvs σ))
      [.n (valf% «child_claim_list_digest» "s2#0"), .n (valf% «child_claim_list_digest» "s2#0[1]")] := by
  obtain ⟨hb, h1, h2, h3, h4, h5, h6, d0, d1, d2⟩ := cc_shape hW
  have hs : selL σ ((ccPre W) ++ .ite ccC (ccZ W) ((ccNpre W) ++ [.ite ccC2 (ccM W) (ccA W)]) :: (ccPost W)) =
      if σ ccC = 0 then (ccSel0 W) else if σ ccC2 = 0 then (ccSelM W) else (ccSelA W) := by
    rw [selL_append, selL_of_notIte σ _ h1, selL, selS, selL_of_notIte σ _ h2, selL_of_notIte σ _ h3,
      selL_append, selL_of_notIte σ _ h4, selL_ite, selL_of_notIte σ _ h5, selL_of_notIte σ _ h6]
    unfold ccSel0 ccSelM ccSelA
    split_ifs <;> simp
  have hd : ∀ t ∈ selL σ ((ccPre W) ++ .ite ccC (ccZ W) ((ccNpre W) ++ [.ite ccC2 (ccM W) (ccA W)]) :: (ccPost W)), DispOk σ t := by
    rw [hs]
    split_ifs
    exacts [dispOk_of d0, dispOk_of d1, dispOk_of d2]
  rw [cc_body hW, walk_selL_ret σ _ _ hb hd, hs]

theorem ccSel_parts (hW : W ∈ listFnsAll) : (ccSel0 W).all Core.Stmt.flat = true ∧ (ccSelM W).all Core.Stmt.flat = true ∧
    (ccSelA W).all Core.Stmt.flat = true ∧
    (ccSel0 W).filterMap Main.Stmt.addrS = [] ∧ (ccSelM W).filterMap Main.Stmt.addrS = [] ∧
    (ccSelA W).filterMap Main.Stmt.addrS = [] ∧
    (ccSel0 W).filterMap Main.Stmt.allocSz = [] ∧ (ccSelM W).filterMap Main.Stmt.allocSz = [] ∧
    (ccSelA W).filterMap Main.Stmt.allocSz = [] ∧
    (ccSel0 W).all B1.noLoadIte = true ∧ (ccSelM W).all B1.noLoadIte = true ∧ (ccSelA W).all B1.noLoadIte = true ∧
    (ccSel0 W).filterMap B1.Stmt.loadS = [] ∧ (ccSelM W).filterMap B1.Stmt.loadS = [] ∧
    (ccSelA W).filterMap B1.Stmt.loadS = [] ∧
    (ccSel0 W).all flatND = true ∧ (ccSelM W).all flatND = true ∧ (ccSelA W).all flatND = true := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

theorem ccSel_calls (hW : W ∈ listFnsAll) : (ccSel0 W).filterMap Main.Stmt.callS = [] ∧
    (ccSelM W).filterMap Main.Stmt.callS = [(none, fn_idx% «list_split», [.n (valf% «child_claim_list_digest» "n_g")],
        [.n (valf% «child_claim_list_digest» "bigs"), .n (valf% «child_claim_list_digest» "groups"),
          .n (valf% «child_claim_list_digest» "rest")]),
      (none, W.mono, [.n (valf% «child_claim_list_digest» "entries_ptr"),
          .n (valf% «child_claim_list_digest» "region"), .n (valf% «child_claim_list_digest» "base"),
          .n (valf% «child_claim_list_digest» "limit_g"), .n (valf% «child_claim_list_digest» "bigs"),
          .n (valf% «child_claim_list_digest» "groups"), .n (valf% «child_claim_list_digest» "rest")],
        [.n (valf% «child_claim_list_digest» "d0@1"), .n (valf% «child_claim_list_digest» "d1@1")])] ∧
    (ccSelA W).filterMap Main.Stmt.callS = [(none, fn_idx% «list_split», [.n (valf% «child_claim_list_digest» "n_g")],
        [.n (valf% «child_claim_list_digest» "bigs"), .n (valf% «child_claim_list_digest» "groups"),
          .n (valf% «child_claim_list_digest» "rest")]),
      (none, W.any, [.n (valf% «child_claim_list_digest» "entries_ptr"),
          .n (valf% «child_claim_list_digest» "region"), .n (valf% «child_claim_list_digest» "base"),
          .n (valf% «child_claim_list_digest» "limit_g"), .n (valf% «child_claim_list_digest» "bigs"),
          .n (valf% «child_claim_list_digest» "groups"), .n (valf% «child_claim_list_digest» "rest")],
        [.n (valf% «child_claim_list_digest» "d0@2"), .n (valf% «child_claim_list_digest» "d1@2")])] := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

/-- The runs' skeletons: nothing for the empty list; the split, the hint, the walk. -/
theorem ccSel_pops (hW : W ∈ listFnsAll) : (ccSel0 W).filterMap popSD = [] ∧
    (ccSelM W).filterMap popSD = [none, some ("child_mono", .stack [.n (valf% «child_claim_list_digest» "mono")]), none] ∧
    (ccSelA W).filterMap popSD = [none, some ("child_mono", .stack [.n (valf% «child_claim_list_digest» "mono")]), none] := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

/-! ## The valuation of the names -/

/-- A valuation of `ccdRef`'s names. -/
def ccRho (e reg base lim ng b g r mono d0 d1 : E) (run : ℕ → E) : CcdName → E
  | .e => e | .reg => reg | .base => base | .lim => lim | .ng => ng | .b => b | .g => g | .r => r
  | .mono => mono | .d0 => d0 | .d1 => d1 | .res _ j => [d0, d1].getD j 0 | .run j => run j

theorem ccσ (hW : W ∈ listFnsAll) (ρ : CcdName → E) :
    (ccdMap W).sig ρ (.n (valf% «child_claim_list_digest» "entries_ptr")) = ρ .e ∧
    (ccdMap W).sig ρ (.n (valf% «child_claim_list_digest» "region")) = ρ .reg ∧
    (ccdMap W).sig ρ (.n (valf% «child_claim_list_digest» "base")) = ρ .base ∧
    (ccdMap W).sig ρ (.n (valf% «child_claim_list_digest» "limit_g")) = ρ .lim ∧
    (ccdMap W).sig ρ (.n (valf% «child_claim_list_digest» "n_g")) = ρ .ng ∧
    (ccdMap W).sig ρ ccC = ρ .ng + word 1 0 ∧
    (ccdMap W).sig ρ (.n (valf% «child_claim_list_digest» "bigs")) = ρ .b ∧
    (ccdMap W).sig ρ (.n (valf% «child_claim_list_digest» "groups")) = ρ .g ∧
    (ccdMap W).sig ρ (.n (valf% «child_claim_list_digest» "rest")) = ρ .r ∧
    (ccdMap W).sig ρ (.n (valf% «child_claim_list_digest» "mono")) = ρ .mono ∧
    (ccdMap W).sig ρ ccC2 = ρ .mono + word 2 0 ∧
    (ccdMap W).sig ρ (.n (valf% «child_claim_list_digest» "d0@1")) = ρ (.res 0 0) ∧
    (ccdMap W).sig ρ (.n (valf% «child_claim_list_digest» "d1@1")) = ρ (.res 0 1) ∧
    (ccdMap W).sig ρ (.n (valf% «child_claim_list_digest» "d0@2")) = ρ (.res 1 0) ∧
    (ccdMap W).sig ρ (.n (valf% «child_claim_list_digest» "d1@2")) = ρ (.res 1 1) := by
  rcases W.eq_of_mem hW with rfl | rfl <;>
  exact ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl⟩

/-- The returned words are the digest's names. -/
theorem ccσ_rets (hW : W ∈ listFnsAll) (ρ : CcdName → E) :
    (ccdMap W).sig ρ (.n (valf% «child_claim_list_digest» "s2#0")) = ρ .d0 ∧
    (ccdMap W).sig ρ (.n (valf% «child_claim_list_digest» "s2#0[1]")) = ρ .d1 := by
  rcases W.eq_of_mem hW with rfl | rfl <;>
  exact ⟨by kernel_rfl, by kernel_rfl⟩

theorem ccd_callsOk (rd : Reader) : Cmd.CallsOk (coreProgram.Rel rd) rd (ccdRef W).body :=
  ⟨⟨Cmd.callsOk_of_noCalls _ (by decide +kernel), fun _ _ => Iff.rfl,
    ⟨⟨fun _ _ => Iff.rfl, trivial, trivial, trivial⟩, ⟨fun _ _ => Iff.rfl, trivial, trivial, trivial⟩⟩,
    trivial⟩, trivial⟩

/-! ## Placed -/

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

theorem completeAtDTBR_lowMono {k k' : ℕ} {f : FnId} {Lin : Layout} {args : List E}
    {Out : List E → Layout → Prop} {T : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtDTBR fs cert k f Lin args Out T B) (hk : k ≤ k') : CompleteAtDTBR fs cert k' f Lin args Out T B :=
  fun fp =>
    let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
    ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm => hr rd (hl.mono hk) hm⟩

/-- **A node's valid trees of its name satisfy the predicate**, from their validity. -/
theorem completeAtDTBR_nameValid {k : ℕ} {f : FnId} {Lin : Layout} {args : List E} {Out : List E → Layout → Prop}
    {T T' : Reader → Tree → Prop} {B : ℕ} (h : CompleteAtDTBR fs cert k f Lin args Out T B)
    (hT : ∀ rd t rets Lout, Out rets Lout → t.name = f → t.Valid coreProgram rd args rets → T rd t → T' rd t) :
    CompleteAtDTBR fs cert k f Lin args Out T' B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ht, hT'⟩ := hr rd hl hm
    ⟨t, ht, hT rd t rets Lout ho ht.1 ht.2.1 hT'⟩⟩

/-- The walk's function. -/
def walkF (W : ListFns) (mono : Bool) : FnId := if mono then W.mono else W.any

/-- The run on `n` claims and the walk `mono`. -/
noncomputable def ccSelOf (W : ListFns) (mono : Bool) (n : ℕ) : List Stmt :=
  if n = 0 then (ccSel0 W) else if mono then (ccSelM W) else (ccSelA W)

/-- `child_claim_list_digest`'s callees: `list_split`, the walk. -/
noncomputable def ccKids (W : ListFns) (Lin : Layout) (eP rg L n : ℕ) (base : E) (mono : Bool) (d0 d1 : E) : List Kid :=
  if n = 0 then [] else
    [⟨fn_idx% «list_split», true, [gen ^ n], [], Returns [gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)]⟩,
      ⟨walkF W mono, true, [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)],
        Lin, Returns [d0, d1]⟩]

/-- What the tree's valuation exposes: the honest words, its calls, its skeleton's entries. -/
def CcQ (W : ListFns) (mono : Bool) (n : ℕ) (rd : Reader) (σ : Val) : Prop :=
  ccQH n (ccHint mono) σ ∧ flatCalls (ccSelOf W mono n) σ = ccCallsM W mono n σ ∧
    (σ ccC = 0 ↔ n = 0) ∧ (n ≠ 0 → (σ ccC2 = 0 ↔ mono = true)) ∧ ∀ ks : List (List Pop),
      spliceS rd σ ((ccSelOf W mono n).filterMap popSD) ks =
        if n = 0 then [] else ks.headD [] ++ ("child_mono", [ccHint mono]) :: ks.tail.headD []

theorem ccHint_ne (mono : Bool) : ccHint mono + word 2 0 = 0 ↔ mono = true := by
  cases mono
  · simp only [Bool.false_eq_true, iff_false]; exact Main.ccHint_any.1
  · simp only [Main.ccHint, ↓reduceIte, word_gen, iff_true]; exact e_add_eq_zero_iff.mpr rfl

/-- **`cc_completeAt` by a tree satisfying `Every Q`**, `Q` holding at the node, on `list_split`'s valid trees and
the walk's. -/
theorem cc_completeAtQ (hW : W ∈ listFnsAll) (mono : Bool) {κ : ℕ} (hκ : 23 ≤ κ) {Lin : Layout} {eP rg L n : ℕ} {base : E}
    {ws : List Pop} {WB : ℕ} {SB : FnId → ℕ} (hn : n < 2 ^ 23)
    (hLS : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»)) (d0 d1 : E)
    (hd : n = 0 → [d0, d1] = Protocol.KeccakHash.digestCells (Protocol.KeccakHash.keccak256 []))
    {Q : Reader → FnId → Val → Prop} (hQcc : ∀ rd σ, Q rd W.childDigest σ)
    (hQs : ∀ rd (t : Tree) args rets, t.name = fn_idx% «list_split» → t.Valid coreProgram rd args rets →
      t.Every (Q rd))
    (hWk : n ≠ 0 → CompleteAtDTBR fs cert κ (walkF W mono) Lin
      [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)]
      (Returns [d0, d1])
      (fun rd t => ((if mono then monoHonest W n else anyHonest W n) t ∧ t.pops coreProgram rd = ws) ∧ t.Every (Q rd))
      WB) :
    CompleteAtDTBR fs cert κ W.childDigest Lin [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ n]
      (Returns [d0, d1])
      (fun rd t => (ccHonestH W n mono (ccHint mono) t ∧ t.pops coreProgram rd = ccPopsW n (ccHint mono) ws) ∧
        t.Every (Q rd))
      (if n = 0 then fs W.childDigest else
        fs W.childDigest + (SB fn_idx% «list_split» + (WB + 0))) := by
  have hn' : n = claimBig * bigsOf n + claimGroup * groupsOf n + n % claimGroup := by
    simp only [bigsOf, groupsOf, claimBig, claimGroup]; omega
  obtain ⟨f0, fM, fA, a0, aM, aA, b0, bM, bA, l0, lM, lA, o0, oM, oA, n0, nM, nA⟩ := ccSel_parts hW
  have hparts : (ccSelOf W mono n).all Core.Stmt.flat = true ∧ (ccSelOf W mono n).filterMap Main.Stmt.addrS = [] ∧
      (ccSelOf W mono n).filterMap Main.Stmt.allocSz = [] ∧ (ccSelOf W mono n).all B1.noLoadIte = true ∧
      (ccSelOf W mono n).filterMap B1.Stmt.loadS = [] ∧ (ccSelOf W mono n).all flatND = true := by
    unfold ccSelOf; split_ifs
    exacts [⟨f0, a0, b0, l0, o0, n0⟩, ⟨fM, aM, bM, lM, oM, nM⟩, ⟨fA, aA, bA, lA, oA, nA⟩]
  obtain ⟨hst, haddrs, hall, hnl, hlds, hnd⟩ := hparts
  let Ts : Reader → List (Tree → Prop) := fun rd => if n = 0 then [] else
    [fun t => t.pops coreProgram rd = [("signers_split", [gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)])] ∧
        t.Every (Q rd),
      fun t => ((if mono then monoHonest W n else anyHonest W n) t ∧ t.pops coreProgram rd = ws) ∧ t.Every (Q rd)]
  have key := completeAt_selDTBRK (fs := fs) (cert := cert) (cc_find hW) (cc_not_loop hW) κ Lin
    [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ n] [d0, d1] (pre := ccSelOf W mono n)
    (vs := [.n (valf% «child_claim_list_digest» "s2#0"), .n (valf% «child_claim_list_digest» "s2#0[1]")])
    hst haddrs [] (fun _ => []) (fun _ => List.Forall₂.nil) (fun _ => ccKids W Lin eP rg L n base mono d0 d1)
    (CcQ W mono n) Ts (if n = 0 then [] else [SB fn_idx% «list_split», WB])
    (kidsBoundL fs (ccKids W Lin eP rg L n base mono d0 d1) (if n = 0 then [] else [SB fn_idx% «list_split», WB]))
    (fun _ => by
      by_cases h0 : n = 0
      · simp only [ccKids, h0, ↓reduceIte]; trivial
      · simp only [ccKids, Ts, h0, ↓reduceIte]
        refine ⟨fun _ => ?_, fun _ => hWk h0, trivial⟩
        have := list_split_completeAtDTB (fs := fs) (cert := cert) (κ := κ) (a := bigsOf n) (b := groupsOf n)
          (c := n % claimGroup) (by omega) (by simp only [bigsOf, bigFramesCap]; omega)
          (by simp only [groupsOf, bigGroups]; omega) (by simp only [claimGroup]; omega) hLS
        rw [← hn'] at this
        exact completeAtDTBR_nameValid (B1.CompleteAtDTB.toR this) fun rd t rets Lout ho hnm hv _ => by
          obtain ⟨rfl, -⟩ := ho
          exact ⟨list_split_pops hnm hv, hQs rd t _ _ hnm hv⟩)
    (fun _ => le_rfl) (fun _ rd => by unfold ccKids; simp only [Ts]; split_ifs <;> simp)
    (fun _ k hk _ i hi => by
      unfold ccKids at hk; split_ifs at hk
      · simp at hk
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl
        · obtain ⟨q, hq, -⟩ := hi; simp at hq
        · exact Or.inl hi)
    (fun _ rd _ hLin k hk => by
      unfold ccKids at hk; split_ifs at hk
      · simp at hk
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl
        · intro q hq; simp at hq
        · exact hLin)
    ?_
  · refine B1.CompleteAtDTBR.mono (completeAtDTBR_nameValid key fun rd t rets _ _ hnm hv hH => ?_) ?_ fun _ _ h => h
    · obtain ⟨σ, ks, rfl, hQ, hcs, hlen, hkT⟩ := hH
      obtain ⟨hQa, hfc, hC1, hC2, hsk⟩ := hQ
      obtain ⟨fn', hf', -, es, vs, hw, -, -, hk⟩ := hv
      rw [cc_find hW] at hf'
      obtain rfl := Option.some.inj hf'
      have hcs' := hcs _ es vs (cc_find hW) hw
      rw [hcs', hfc] at hk
      rw [hfc] at hkT hlen
      have hw' := hw
      rw [cc_walk hW] at hw'
      obtain ⟨rfl, -⟩ := Out.ret.inj hw'
      have hsel : (if σ ccC = 0 then (ccSel0 W) else if σ ccC2 = 0 then (ccSelM W) else (ccSelA W)) = ccSelOf W mono n := by
        unfold ccSelOf
        by_cases h0 : n = 0
        · rw [ite_eq_left (hC1.mpr h0), ite_eq_left h0]
        · rw [ite_eq_right (fun h => h0 (hC1.mp h)), ite_eq_right h0]
          cases mono
          · rw [ite_eq_right (fun h => absurd ((hC2 h0).mp h) (by simp))]; rfl
          · rw [ite_eq_left ((hC2 h0).mpr rfl)]; rfl
      rw [Tree.pops_node (cc_find hW) hw, hsel, splice_flatND _ hnd, hsk]
      by_cases h0 : n = 0
      · simp only [ccCallsM, h0, ↓reduceIte] at hk hkT hlen
        obtain rfl : ks = [] := by
          match ks, hk with
          | [], _ => rfl
        refine ⟨⟨⟨σ, [], rfl, hQa, fun fn es' vs' hf hw'' => (hcs fn es' vs' hf hw'').trans hfc, ?_, ?_⟩, ?_⟩,
          Tree.every_node.mpr ⟨hQcc rd σ, by rw [Tree.EveryKids]; trivial⟩⟩
        · simp [ccCallsM, h0]
        · rw [show ccCallsM W mono n σ = [] by simp [ccCallsM, h0]]; trivial
        · simp [ccPopsW, h0]
      · simp only [ccCallsM, h0, ↓reduceIte] at hk hkT hlen
        obtain ⟨k1, k2, rfl⟩ : ∃ k1 k2, ks = [k1, k2] := by
          match ks, hk with
          | [k1, k2], _ => exact ⟨k1, k2, rfl⟩
        simp only [Ts, h0, ↓reduceIte] at hkT
        obtain ⟨hk1, hk2, -⟩ := hkT
        obtain ⟨p1, e1⟩ := hk1 rfl
        obtain ⟨⟨hwt, p2⟩, e2⟩ := hk2 (by unfold ccWalkCall; split_ifs <;> rfl)
        refine ⟨⟨⟨σ, [k1, k2], rfl, hQa, fun fn es' vs' hf hw'' => (hcs fn es' vs' hf hw'').trans hfc,
          by simp [ccCallsM, h0, ccTsM], ?_⟩, ?_⟩, Tree.every_node.mpr ⟨hQcc rd σ, ?_⟩⟩
        · simp only [ccCallsM, h0, ↓reduceIte, ccTsM]
          exact ⟨fun _ => trivial, fun _ => by cases mono <;> simpa using hwt, trivial⟩
        · simp only [Tree.popsKids, h0, ↓reduceIte, List.headD_cons, List.tail_cons, p1, p2, ccPopsW,
            List.cons_append, List.nil_append]
        · exact ⟨e1, e2, trivial⟩
    · by_cases h0 : n = 0 <;> simp [ccKids, kidsBoundL, h0]
  intro fp outs ho rd hlow _ hLin hKF
  have hlow20 : ∀ i < 2 ^ 20, (rd (addressOfIndex i)).isSome := fun i hi => hlow i (by
    have : (2 : ℕ) ^ 20 ≤ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega)
  -- the names' words, by branch
  obtain ⟨run, b, g, r, hz, hnz, hsp⟩ : ∃ (run : ℕ → E) (b g r : E), (n = 0 → b = 0 ∧ g = 0 ∧ r = 0) ∧
      (n ≠ 0 → b = gen ^ bigsOf n ∧ g = gen ^ groupsOf n ∧ r = gen ^ (n % claimGroup)) ∧
      (n = 0 → Cmd.SatList rd (ccRho (gen ^ eP) (gen ^ rg) base (gen ^ L) (gen ^ n) b g r (ccHint mono) d0 d1 run)
        (sponge (fun j => .v (.run j)) [] 0 [.v .d0, .v .d1])) := by
    by_cases h0 : n = 0
    · obtain ⟨f, hf'⟩ := sponge_of_hashR (rd := rd) (tk := fun j => .v (CcdName.run j)) (msg := [])
        (out := [.v .d0, .v .d1]) rfl rfl (HashR.honest [] (by simp) (m := 2) rfl)
      exact ⟨f, 0, 0, 0, fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd h0 h, fun _ => hf' _ rfl
        (by simp only [List.map_cons, List.map_nil, Tm.eval, ccRho]; rw [hd h0]; rfl) fun _ => rfl⟩
    · exact ⟨fun _ => 0, _, _, _, fun h => absurd h h0, fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd h h0⟩
  set ρ := ccRho (gen ^ eP) (gen ^ rg) base (gen ^ L) (gen ^ n) b g r (ccHint mono) d0 d1 run with hρ
  obtain ⟨s0, s1, s2, s3, s4, sC, s5, s6, s7, sm, sC2, r1, r1', r2, r2'⟩ := ccσ hW ρ
  obtain ⟨rq0, rq1⟩ := ccσ_rets hW ρ
  simp only [hρ, ccRho] at s0 s1 s2 s3 s4 sC s5 s6 s7 sm sC2 r1 r1' r2 r2' rq0 rq1
  set σ := (ccdMap W).sig ρ with hσ
  have hC : σ ccC = 0 ↔ n = 0 := by rw [sC, word_one]; exact gen_add_one_eq_zero (by omega)
  have hC2 : σ ccC2 = 0 ↔ mono = true := by rw [sC2]; exact ccHint_ne mono
  obtain ⟨-, -, -, -, -, -, -, d0', dM', dA'⟩ := cc_shape hW
  obtain ⟨c0', cM', cA'⟩ := ccSel_calls hW
  obtain ⟨q0, qM, qA⟩ := ccSel_pops hW
  have hfc : flatCalls (ccSelOf W mono n) σ = ccCallsM W mono n σ := by
    unfold flatCalls ccCallsM ccSelOf ccWalkCall
    split_ifs with h0 hm
    · rw [filterMap_callSF _ d0', c0']; rfl
    · rw [filterMap_callSF _ dM', cM']; rfl
    · rw [filterMap_callSF _ dA', cA']; rfl
  have hcm : CallsMatch σ (flatCalls (ccSelOf W mono n) σ) (ccKids W Lin eP rg L n base mono d0 d1) outs := by
    rw [hfc]
    by_cases h0 : n = 0
    · simp only [ccKids, ccCallsM, h0, ↓reduceIte] at ho ⊢
      match outs, ho with
      | [], _ => trivial
    · obtain ⟨hb, hg, hr⟩ := hnz h0
      simp only [ccKids, ccCallsM, h0, ↓reduceIte] at ho ⊢
      match outs, ho with
      | [o1, o2], ⟨h1, h2, _⟩ =>
        refine ⟨rfl, rfl, fun _ => ⟨by simp [s4], ?_⟩, by unfold ccWalkCall walkF; split_ifs <;> rfl,
          by unfold ccWalkCall; split_ifs <;> rfl, fun _ => ⟨?_, ?_⟩, trivial⟩
        · rw [(h1 rfl).1]; simp [s5, s6, s7, hb, hg, hr]
        · unfold ccWalkCall; split_ifs <;> simp [s0, s1, s2, s3, s5, s6, s7, hb, hg, hr]
        · rw [(h2 rfl).1]; unfold ccWalkCall; split_ifs <;> simp [r1, r1', r2, r2']
  -- the walk's relation, from its placed tree
  have hRel : n ≠ 0 → coreProgram.Rel rd (walkF W mono)
      [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)] [d0, d1] := by
    intro h0
    obtain ⟨hb, hg, hr⟩ := hnz h0
    obtain ⟨R, Dacc, Dk, b', N', hk⟩ := hKF σ hcm
    rw [hfc] at hk
    simp only [ccCallsM, h0, ↓reduceIte] at hk
    obtain ⟨m1, n1, Rk1, Dk1, -, -, -, m2, n2, Rk2, Dk2, -, -, h2, -⟩ := hk
    cases mono
    all_goals
      simp only [ccWalkCall, Bool.false_eq_true, ↓reduceIte] at h2
      obtain ⟨t, ⟨htn, hv, -⟩, -⟩ := h2
      have := Tree.Valid.rel t hv
      simp only [List.map_cons, List.map_nil, s0, s1, s2, s3, s5, s6, s7, hb, hg, hr, r1, r1', r2, r2', htn,
        List.getD_cons_zero, List.getD_cons_succ] at this
      simpa [walkF] using this
  have hsat : Cmd.SatList rd ρ (ccdRef W).body := by
    by_cases h0 : n = 0
    · subst h0
      refine ⟨⟨?_, fun _ => hsp rfl, fun h => ?_⟩, trivial⟩
      · show IsInK (gen ^ 0 + word 1 0); rw [word_one]; exact gen_isInK_one 0
      · exact absurd (show gen ^ 0 + word 1 0 = 0 by rw [pow_zero, word_one]; exact e_add_eq_zero_iff.mpr rfl) h
    · obtain ⟨hb, hg, hr⟩ := hnz h0
      refine ⟨⟨?_, fun h => ?_, fun _ => ⟨?_, ?_, trivial⟩⟩, trivial⟩
      · show IsInK (gen ^ n + word 1 0); rw [word_one]; exact gen_isInK_one n
      · change gen ^ n + word 1 0 = 0 at h
        rw [word_one] at h
        exact absurd ((gen_add_one_eq_zero (by omega)).mp h) h0
      · show coreProgram.Rel rd fn_idx% «list_split» [gen ^ n] [b, g, r]
        rw [hb, hg, hr]
        exact list_split_complete' rd hlow20 _ _ ⟨bigsOf n, by simp only [bigsOf, bigFramesCap]; omega,
          groupsOf n, by simp only [groupsOf, bigGroups]; omega, n % claimGroup, by simp only [claimGroup]; omega,
          by show gen ^ n = _; rw [← hn'], rfl⟩
      · have hR := hRel h0
        rw [← hb, ← hg, ← hr] at hR
        refine ⟨?_, fun h => ?_, fun h => ?_⟩
        · show IsInK (ccHint mono + word 2 0)
          cases mono
          · exact Main.ccHint_any.2
          · simp only [Main.ccHint, ↓reduceIte, word_gen]
            have := isInK_gen_add 1 1
            rwa [pow_one] at this
        · have hm : mono = true := (ccHint_ne mono).mp h
          subst hm
          exact ⟨hR, rfl, rfl, trivial⟩
        · have hm : mono = false := by cases mono; rfl; exact absurd ((ccHint_ne true).mpr rfl) h
          subst hm
          exact ⟨hR, rfl, rfl, trivial⟩
  obtain ⟨hp, -, hh⟩ := Map.checkC_bwd_at (m := (ccdMap W)) (pos := []) (kret := fun x => x = [d0, d1])
    (ccd_linked hW) rfl hsat rfl (ccd_callsOk rd)
  refine ⟨σ, hp, ?_, hh, by simp [hall], by simp [hall, bases], hcm, ?_, ⟨s4, fun h => ?_, fun h1 => ?_⟩, hfc, hC,
    fun _ => hC2, fun ks => ?_⟩
  · rw [cc_walk hW]
    unfold ccSelOf
    by_cases h0 : n = 0
    · rw [ite_eq_left (hC.mpr h0), ite_eq_left h0]
    · rw [ite_eq_right (fun h => h0 (hC.mp h)), ite_eq_right h0]
      cases mono
      · rw [ite_eq_right (fun h => absurd (hC2.mp h) (by simp))]; rfl
      · rw [ite_eq_left (hC2.mpr rfl)]; rfl
  · rw [B1.flatMap_loadsEv σ _ hnl, hlds]; simp
  · obtain ⟨hb, hg, hr⟩ := hnz h
    exact ⟨s5.trans hb, s6.trans hg, s7.trans hr, sm⟩
  · have h0 : n = 0 := by
      rw [s4, ← pow_zero gen] at h1
      exact gen_pow_inj (lt_trans hn (by decide)) (by decide) h1
    rw [rq0, rq1]
    exact hd h0
  · unfold ccSelOf
    split_ifs with h0 hm
    · rw [q0]; rfl
    · rw [qM]; simp [spliceS, Dest.words, sm]
    · rw [qA]; simp [spliceS, Dest.words, sm]

/-- **`child_claim_list_digest` is complete, placed, on the walk `mono`, by a tree of honest shape popping the
split, the hint and the walk's entries `ws`**, given the walk complete with its pops `ws` and its relation on
the memory. -/
theorem cc_completeAt (hW : W ∈ listFnsAll) (mono : Bool) {κ : ℕ} (hκ : 23 ≤ κ) {Lin : Layout} {eP rg L n : ℕ} {base : E}
    {ws : List Pop} {WB : ℕ} {SB : FnId → ℕ} (hn : n < 2 ^ 23)
    (hLS : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»)) (d0 d1 : E)
    (hd : n = 0 → [d0, d1] = Protocol.KeccakHash.digestCells (Protocol.KeccakHash.keccak256 []))
    (hWk : n ≠ 0 → CompleteAtDTBR fs cert κ (walkF W mono) Lin
      [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)]
      (Returns [d0, d1]) (fun rd t => (if mono then monoHonest W n else anyHonest W n) t ∧ t.pops coreProgram rd = ws)
      WB) :
    CompleteAtDTBR fs cert κ W.childDigest Lin [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ n]
      (Returns [d0, d1])
      (fun rd t => ccHonestH W n mono (ccHint mono) t ∧ t.pops coreProgram rd = ccPopsW n (ccHint mono) ws)
      (if n = 0 then fs W.childDigest else
        fs W.childDigest + (SB fn_idx% «list_split» + (WB + 0))) :=
  (cc_completeAtQ hW mono hκ hn hLS d0 d1 hd (Q := fun _ _ _ => True) (fun _ _ => trivial)
    (fun _ t _ _ _ _ => Tree.every_true t)
    fun h0 => (hWk h0).mono le_rfl fun _ t h => ⟨h, Tree.every_true t⟩).mono le_rfl fun _ _ h => h.1

/-! ## The walk by hinted indices -/

/-- The empty list's digest is the empty string's. -/
theorem cc_empty {n : ℕ} {cells : List E} {d0 d1 : E} (hl : cells.length = nc * n)
    (hd : [d0, d1] = Protocol.KeccakHash.digestCells (Protocol.KeccakHash.keccak256 (Keccak.cellsBytes cells))) :
    n = 0 → [d0, d1] = Protocol.KeccakHash.digestCells (Protocol.KeccakHash.keccak256 []) := fun h0 => by
  rw [hd, List.eq_nil_of_length_eq_zero (by rw [hl, h0, Nat.mul_zero] : cells.length = 0)]
  rfl

/-- **`child_claim_list_digest` is complete on the walk by hinted indices.** -/
theorem childDigestAny_ok (hW : W ∈ listFnsAll) (fs : FnId → ℕ) (cert : FnId → V → ℕ) : ChildDigestAny W fs cert := by
  intro κ Lin eP rg L n base o cells SB hκ hn hl hcs hL hmem hR2 hR3 hLS d0 d1 hd
  exact cc_completeAt hW false hκ hn hLS d0 d1 (cc_empty hl hd)
    (fun h0 => completeAtDTBR_lowMono (child_claim_list_any_completeAtTB hW fs cert (Nat.pos_of_ne_zero h0) hn hL hl hcs
      hmem
      hR2 hR3 hd) hκ)

/-- **`child_claim_list_digest` is complete on the gap walk.** -/
theorem childDigestMono_ok (hW : W ∈ listFnsAll) (fs : FnId → ℕ) (cert : FnId → V → ℕ) : ChildDigestMono W fs cert := by
  intro κ Lin eP rg L n base o cells SB hκ hn hl hcs hL hinc hend hmem hR2 hR3 hLS d0 d1 hd
  exact cc_completeAt hW true hκ hn hLS d0 d1 (cc_empty hl hd)
    (fun h0 => completeAtDTBR_lowMono (child_claim_list_mono_completeAtTB hW fs cert hn hL hl hcs hmem hinc hend
      hR2 hR3 hd) hκ)

end
end LeanVM.Guest.B1.Digest
