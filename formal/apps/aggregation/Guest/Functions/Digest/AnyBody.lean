/-
  Guest.Functions.Digest.AnyBody

  `child_claim_list_any`'s body as one straight run, and what it places, calls, loads and pops, by the
  kernel.
-/

module

public import Guest.Functions.Digest.ChildAny
public import Guest.Functions.Digest.ClaimChainPlaced
public import Guest.Functions.Digest.PlacedPops
public import Guest.Functions.Digest.ListShapes
import Guest.Functions.Common.Find
import Guest.ValRef
import Guest.Data.ValNames.child_claim_list_any
import Common.KernelRfl
import Guest.Value.Bits

/-!
# `child_claim_list_any`'s body

As `claim_list_chain`'s: one straight run (`an_body`, `an_walk`), the zero record, the big frames' loop, the groups'
loop and the dispatch on `rest` calling the last claims (`dStmt anPre`).
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Ref
open Common.Parameters (gen)
open LeanVM.Guest.Functions (flEvs DispOk)

@[expose] public section

/-- `child_claim_list_any`'s statements before its `ret`. -/
noncomputable def anPre : List Stmt := (fn% «child_claim_list_any»).body.dropLast

theorem an_find : coreProgram.find? fn_idx% «child_claim_list_any» = some fn% «child_claim_list_any» :=
  coreProgram_find?_nth (j := idx% «child_claim_list_any») (f := fn% «child_claim_list_any») (by kernel_rfl)

theorem an_body : (fn% «child_claim_list_any»).body =
    anPre ++ [.ret [.n (val% «child_claim_list_any» "s11#0"), .n (val% «child_claim_list_any» "s11#0[1]")]] := by
  kernel_rfl

theorem an_params : (fn% «child_claim_list_any»).params =
    [.n (val% «child_claim_list_any» "entries_ptr"), .n (val% «child_claim_list_any» "region"),
      .n (val% «child_claim_list_any» "base"), .n (val% «child_claim_list_any» "limit_g"),
      .n (val% «child_claim_list_any» "bigs"), .n (val% «child_claim_list_any» "groups"),
      .n (val% «child_claim_list_any» "rest")] := by
  kernel_rfl

theorem an_not_loop : coreProgram.loop fn_idx% «child_claim_list_any» = false := by decide +kernel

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

private theorem an_shape : brFlatL anPre = true ∧ anPre.all notIte = true ∧
    anPre.all (dispOn (.n (val% «child_claim_list_any» "rest"))) = true := by
  decide +kernel

/-- **The walk under `σ`**, `rest` a power of `g` below `17`. -/
theorem an_walk (σ : Val) {r : ℕ} (hr : σ (.n (val% «child_claim_list_any» "rest")) = gen ^ r)
    (hr17 : r < 17) : walk σ (fn% «child_claim_list_any»).body =
    .ret (anPre.flatMap (flEvs σ))
      [.n (val% «child_claim_list_any» "s11#0"), .n (val% «child_claim_list_any» "s11#0[1]")] := by
  obtain ⟨hb, h1, h2⟩ := an_shape
  rw [an_body, walk_selL_ret σ _ _ hb (by rw [selL_of_notIte σ _ h1]; exact dispOk_on hr hr17 h2),
    selL_of_notIte σ _ h1]

/-! ## What the run places, calls, loads and pops -/

theorem anPre_parts : anPre.all Core.Stmt.flat = true ∧ anPre.filterMap Main.Stmt.addrS = [] ∧
    anPre.filterMap Main.Stmt.allocSz =
      [(.n (val% «child_claim_list_any» "chain"), .inr (.n (val% «child_claim_list_any» "chain~7")))] ∧
    anPre.all Functions.noLoadIte = true ∧ anPre.all flatND = true := by
  decide +kernel

/-- **The run's loads**: the zero record's. -/
theorem anPre_loads : anPre.filterMap Functions.Stmt.loadS =
    (List.range keccakState).map fun i => ((.n (val% «child_claim_list_any» "chain") : V), i) := by
  decide +kernel

/-- **The run's skeleton**: the frames of the loops and the last claims. -/
theorem anPre_pops : anPre.filterMap popSD = [none, none, none] := by
  decide +kernel

/-- A run's statements before its dispatch, the dispatch, those after. -/
noncomputable def dPre (l : List Stmt) : List Stmt := l.takeWhile notDisp
/-- See `dPre`. -/
noncomputable def dStmt (l : List Stmt) : Stmt := (l.dropWhile notDisp).headD (.ret [])
/-- See `dPre`. -/
noncomputable def dPost (l : List Stmt) : List Stmt := (l.dropWhile notDisp).drop 1

theorem anPre_split : anPre = dPre anPre ++ dStmt anPre :: dPost anPre := by kernel_rfl

theorem anPre_noDisp : (dPre anPre).all notDisp = true ∧ (dPost anPre).all notDisp = true := by
  decide +kernel

/-- The last claims' callees: `child_claim_list_last__L{k}` at `k` in `cclNames`. -/
theorem anPre_disp :
    dStmt anPre = .dispatch (.n (val% «child_claim_list_any» "rest")) cclNames
      [.n (val% «child_claim_list_any» "last"), .n (val% «child_claim_list_any» "entries_ptr"),
        .n (val% «child_claim_list_any» "region"), .n (val% «child_claim_list_any» "s8#6"),
        .n (val% «child_claim_list_any» "last_g")]
      [.n (val% «child_claim_list_any» "d0"), .n (val% «child_claim_list_any» "d1")] := by
  kernel_rfl

theorem anPre_calls : (dPre anPre).filterMap Main.Stmt.callS =
    [(some (.n (val% «child_claim_list_any» "s3#1")), fn_idx% «child_claim_list_any_loop0»,
        [.n (val% «child_claim_list_any» "s3#2"), .n (val% «child_claim_list_any» "bigs"),
          .n (val% «child_claim_list_any» "entries_ptr"), .n (val% «child_claim_list_any» "region"),
          .n (val% «child_claim_list_any» "base"), .n (val% «child_claim_list_any» "last_g"),
          .n (val% «child_claim_list_any» "chain")], []),
      (some (.n (val% «child_claim_list_any» "s6#1")), fn_idx% «child_claim_list_any_loop1»,
        [.n (val% «child_claim_list_any» "s6#2"), .n (val% «child_claim_list_any» "groups"),
          .n (val% «child_claim_list_any» "entries_ptr"), .n (val% «child_claim_list_any» "region"),
          .n (val% «child_claim_list_any» "mid_base"), .n (val% «child_claim_list_any» "last_g"),
          .n (val% «child_claim_list_any» "mid")], [])] ∧
    (dPost anPre).filterMap Main.Stmt.callS = [] := by
  decide +kernel

/-! ## The valuation of the names -/

/-- A valuation of `anyRef`'s names. -/
def anRho (e reg base lim b g r lastg chain tb tg d0 d1 : E) : AnName → E
  | .e => e | .reg => reg | .base => base | .lim => lim | .b => b | .g => g | .r => r | .lastg => lastg
  | .chain => chain | .tb => tb | .tg => tg | .d0 => d0 | .d1 => d1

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
    anMap.sig ρ (.n (val% «child_claim_list_any» "chain~7")) = chSize (ρ .b) (ρ .g) ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "mid")) = anMid.eval ρ ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "mid_base")) = anMidB.eval ρ ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "last")) = anLast.eval ρ ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "s8#6")) = anLastB.eval ρ ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "s3#1")) = word 1 0 + ρ .b ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "s3#2")) = word 1 0 ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "s6#1")) = word 1 0 + ρ .g ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "s6#2")) = word 1 0 ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "d0")) = ρ .d0 ∧
    anMap.sig ρ (.n (val% «child_claim_list_any» "d1")) = ρ .d1 :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

end
end LeanVM.Guest.Functions.Digest
