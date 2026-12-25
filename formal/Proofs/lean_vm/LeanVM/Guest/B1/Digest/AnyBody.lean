/-
  LeanVM.Guest.B1.Digest.AnyBody

  `child_claim_list_any`'s body as one straight run, and what it places, calls, loads and pops, by the
  kernel.
-/

module

public import LeanVM.Guest.B1.Digest.ChildAny
public import LeanVM.Guest.B1.Digest.ClaimChainPlaced
public import LeanVM.Guest.B1.Digest.PlacedPops
public import LeanVM.Guest.B1.Digest.ListShapes
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«child_claim_list_any__L»
import LeanVM.KernelRfl
import LeanVM.Core.Value.Bits

/-!
# `child_claim_list_any`'s body

As `claim_list_chain`'s: one straight run (`an_body`, `an_walk`), the zero record, the big frames' loop, the groups'
loop and the dispatch on `rest` calling the last claims (`dStmt anPre`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (flEvs DispOk)

@[expose] public section

variable {nc : ℕ} {W : ListFns}

/-- `child_claim_list_any`'s core function at a compiled size. -/
noncomputable def anFn (W : ListFns) : Fn := W.pick (fn% «child_claim_list_any__L5») (fn% «child_claim_list_any__L3»)

/-- Its link map at a compiled size. -/
noncomputable def anMap (W : ListFns) : Map AnName := W.pick anMap5 anMap3

/-- **The core function is linked to `anyRef`**, at a compiled size. -/
theorem an_linked (hW : W ∈ listFnsAll) : (anMap W).checkC (anFn W) (anyRef W) = true := by
  rcases W.eq_of_mem hW with rfl | rfl
  · exact an_linked5
  · exact an_linked3

/-- `child_claim_list_any`'s statements before its `ret`. -/
noncomputable def anPre (W : ListFns) : List Stmt := (anFn W).body.dropLast

theorem an_find (hW : W ∈ listFnsAll) : coreProgram.find? W.any = some (anFn W) := by
  rcases W.eq_of_mem hW with rfl | rfl
  · exact find% «child_claim_list_any__L5»
  · exact find% «child_claim_list_any__L3»

theorem an_body (hW : W ∈ listFnsAll) : (anFn W).body =
    (anPre W) ++ [.ret [.n (valf% «child_claim_list_any» "s11#0"), .n (valf% «child_claim_list_any» "s11#0[1]")]] := by
  rcases W.eq_of_mem hW with rfl | rfl <;> kernel_rfl

theorem an_not_loop (hW : W ∈ listFnsAll) : coreProgram.loop W.any = false := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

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

private theorem an_shape (hW : W ∈ listFnsAll) : brFlatL (anPre W) = true ∧ (anPre W).all notIte = true ∧
    (anPre W).all (dispOn (.n (valf% «child_claim_list_any» "rest"))) = true := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

/-- **The walk under `σ`**, `rest` a power of `g` below `17`. -/
theorem an_walk (hW : W ∈ listFnsAll) (σ : Val) {r : ℕ} (hr : σ (.n (valf% «child_claim_list_any» "rest")) = gen ^ r)
    (hr17 : r < 17) : walk σ (anFn W).body =
    .ret ((anPre W).flatMap (flEvs σ))
      [.n (valf% «child_claim_list_any» "s11#0"), .n (valf% «child_claim_list_any» "s11#0[1]")] := by
  obtain ⟨hb, h1, h2⟩ := an_shape hW
  rw [an_body hW, walk_selL_ret σ _ _ hb (by rw [selL_of_notIte σ _ h1]; exact dispOk_on hr hr17 h2),
    selL_of_notIte σ _ h1]

/-! ## What the run places, calls, loads and pops -/

theorem anPre_parts (hW : W ∈ listFnsAll) : (anPre W).all Core.Stmt.flat = true ∧ (anPre W).filterMap Main.Stmt.addrS = [] ∧
    (anPre W).filterMap Main.Stmt.allocSz =
      [(.n (valf% «child_claim_list_any» "chain"), .inr (.n (valf% «child_claim_list_any» "chain~7")))] ∧
    (anPre W).all B1.noLoadIte = true ∧ (anPre W).all flatND = true := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

/-- **The run's loads**: the zero record's. -/
theorem anPre_loads (hW : W ∈ listFnsAll) : (anPre W).filterMap B1.Stmt.loadS =
    (List.range keccakState).map fun i => ((.n (valf% «child_claim_list_any» "chain") : V), i) := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

/-- **The run's skeleton**: the frames of the loops and the last claims. -/
theorem anPre_pops (hW : W ∈ listFnsAll) : (anPre W).filterMap popSD = [none, none, none] := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

/-- A run's statements before its dispatch, the dispatch, those after. -/
noncomputable def dPre (l : List Stmt) : List Stmt := l.takeWhile notDisp
/-- See `dPre`. -/
noncomputable def dStmt (l : List Stmt) : Stmt := (l.dropWhile notDisp).headD (.ret [])
/-- See `dPre`. -/
noncomputable def dPost (l : List Stmt) : List Stmt := (l.dropWhile notDisp).drop 1

theorem anPre_split (hW : W ∈ listFnsAll) : (anPre W) = dPre (anPre W) ++ dStmt (anPre W) :: dPost (anPre W) := by
  rcases W.eq_of_mem hW with rfl | rfl <;> kernel_rfl

theorem anPre_noDisp (hW : W ∈ listFnsAll) : (dPre (anPre W)).all notDisp = true ∧ (dPost (anPre W)).all notDisp = true := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

/-- The last claims' callees: `child_claim_list_last__L{k}` at `k` in `W.childLast`. -/
theorem anPre_disp (hW : W ∈ listFnsAll) :
    dStmt (anPre W) = .dispatch (.n (valf% «child_claim_list_any» "rest")) W.childLast
      [.n (valf% «child_claim_list_any» "last"), .n (valf% «child_claim_list_any» "entries_ptr"),
        .n (valf% «child_claim_list_any» "region"), .n (valf% «child_claim_list_any» "s8#6"),
        .n (valf% «child_claim_list_any» "last_g")]
      [.n (valf% «child_claim_list_any» "d0"), .n (valf% «child_claim_list_any» "d1")] := by
  rcases W.eq_of_mem hW with rfl | rfl <;> kernel_rfl

theorem anPre_calls (hW : W ∈ listFnsAll) : (dPre (anPre W)).filterMap Main.Stmt.callS =
    [(some (.n (valf% «child_claim_list_any» "s3#1")), W.anyLoop0,
        [.n (valf% «child_claim_list_any» "s3#2"), .n (valf% «child_claim_list_any» "bigs"),
          .n (valf% «child_claim_list_any» "entries_ptr"), .n (valf% «child_claim_list_any» "region"),
          .n (valf% «child_claim_list_any» "base"), .n (valf% «child_claim_list_any» "last_g"),
          .n (valf% «child_claim_list_any» "chain")], []),
      (some (.n (valf% «child_claim_list_any» "s6#1")), W.anyLoop1,
        [.n (valf% «child_claim_list_any» "s6#2"), .n (valf% «child_claim_list_any» "groups"),
          .n (valf% «child_claim_list_any» "entries_ptr"), .n (valf% «child_claim_list_any» "region"),
          .n (valf% «child_claim_list_any» "mid_base"), .n (valf% «child_claim_list_any» "last_g"),
          .n (valf% «child_claim_list_any» "mid")], [])] ∧
    (dPost (anPre W)).filterMap Main.Stmt.callS = [] := by
  rcases W.eq_of_mem hW with rfl | rfl <;> decide +kernel

/-! ## The valuation of the names -/

/-- A valuation of `anyRef`'s names. -/
def anRho (e reg base lim b g r lastg chain tb tg d0 d1 : E) : AnName → E
  | .e => e | .reg => reg | .base => base | .lim => lim | .b => b | .g => g | .r => r | .lastg => lastg
  | .chain => chain | .tb => tb | .tg => tg | .d0 => d0 | .d1 => d1

/-- **The core values at a valuation of `anyRef`'s names**: their terms' words. -/
theorem anσ (hW : W ∈ listFnsAll) (ρ : AnName → E) :
    (anMap W).sig ρ (.n (valf% «child_claim_list_any» "entries_ptr")) = ρ .e ∧
    (anMap W).sig ρ (.n (valf% «child_claim_list_any» "region")) = ρ .reg ∧
    (anMap W).sig ρ (.n (valf% «child_claim_list_any» "base")) = ρ .base ∧
    (anMap W).sig ρ (.n (valf% «child_claim_list_any» "bigs")) = ρ .b ∧
    (anMap W).sig ρ (.n (valf% «child_claim_list_any» "groups")) = ρ .g ∧
    (anMap W).sig ρ (.n (valf% «child_claim_list_any» "rest")) = ρ .r ∧
    (anMap W).sig ρ (.n (valf% «child_claim_list_any» "last_g")) = ρ .lastg ∧
    (anMap W).sig ρ (.n (valf% «child_claim_list_any» "chain")) = ρ .chain ∧
    (anMap W).sig ρ (.n (valf% «child_claim_list_any» "chain~7")) = chSize (ρ .b) (ρ .g) ∧
    (anMap W).sig ρ (.n (valf% «child_claim_list_any» "mid")) = anMid.eval ρ ∧
    (anMap W).sig ρ (.n (valf% «child_claim_list_any» "mid_base")) = anMidB.eval ρ ∧
    (anMap W).sig ρ (.n (valf% «child_claim_list_any» "last")) = anLast.eval ρ ∧
    (anMap W).sig ρ (.n (valf% «child_claim_list_any» "s8#6")) = anLastB.eval ρ ∧
    (anMap W).sig ρ (.n (valf% «child_claim_list_any» "s3#1")) = word 1 0 + ρ .b ∧
    (anMap W).sig ρ (.n (valf% «child_claim_list_any» "s3#2")) = word 1 0 ∧
    (anMap W).sig ρ (.n (valf% «child_claim_list_any» "s6#1")) = word 1 0 + ρ .g ∧
    (anMap W).sig ρ (.n (valf% «child_claim_list_any» "s6#2")) = word 1 0 ∧
    (anMap W).sig ρ (.n (valf% «child_claim_list_any» "d0")) = ρ .d0 ∧
    (anMap W).sig ρ (.n (valf% «child_claim_list_any» "d1")) = ρ .d1 := by
  rcases W.eq_of_mem hW with rfl | rfl <;>
  exact ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

end
end LeanVM.Guest.B1.Digest
