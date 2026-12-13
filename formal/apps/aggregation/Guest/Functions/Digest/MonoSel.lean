/-
  Guest.Functions.Digest.MonoSel

  `child_claim_list_mono`'s body as one straight run, what it places, calls, loads and pops, and the core values'
  words at a valuation of `mbRef`'s names.
-/

module

public import Guest.Functions.Digest.MonoBody
public import Guest.Functions.Digest.AnyBody
public import Guest.Functions.Digest.MonoLast
import Guest.Functions.Common.Find
import Guest.Value.Bits
import Guest.ValRef
import Guest.Data.ValNames.child_claim_list_mono
import Common.KernelRfl

/-!
# `child_claim_list_mono`'s body

As `child_claim_list_any`'s: one straight run (`mb_body`, `mb_walk`), the zero record and the walk's first slot and
entry, the big frames' loop, the groups' loop and the dispatch on `rest` calling the last claims (`dStmt mbPre`).
`mbσ`: the words of the values the run computes, at a valuation of `mbRef`'s names.
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Ref
open Common.Parameters (gen)
open LeanVM.Guest.Functions (flEvs DispOk)

@[expose] public section

private theorem callsOkArms_map {C : CallRel} {rd : Reader} (f : ℕ → List (Cmd MbName)) :
    ∀ l : List ℕ, (∀ x ∈ l, Cmd.CallsOk C rd (f x)) → Cmd.CallsOkArms C rd (l.map f)
  | [], _ => trivial
  | x :: l, h => ⟨h x (by simp), callsOkArms_map f l fun y hy => h y (by simp [hy])⟩

/-- `mbRef`'s calls name their callees' relations. -/
theorem mb_callsOk (rd : Reader) : Cmd.CallsOk (coreProgram.Rel rd) rd mbRef.body := by
  show Cmd.CallsOk _ rd (zeroLoads (.v MbName.chain) ++ _)
  rw [Cmd.callsOk_append]
  exact ⟨Cmd.callsOk_of_noCalls _ (by decide +kernel), trivial, trivial, ⟨trivial, fun _ _ => Iff.rfl, trivial⟩,
    ⟨trivial, fun _ _ => Iff.rfl, trivial⟩,
    callsOkArms_map _ _ fun k hk => ⟨ml_iff rd k (List.mem_range.mp hk), trivial⟩, trivial, trivial, trivial⟩

/-- `child_claim_list_mono`'s statements before its `ret`. -/
noncomputable def mbPre : List Stmt := (fn% «child_claim_list_mono»).body.dropLast

theorem mb_find : coreProgram.find? fn_idx% «child_claim_list_mono» = some fn% «child_claim_list_mono» :=
  coreProgram_find?_nth (j := idx% «child_claim_list_mono») (f := fn% «child_claim_list_mono») (by kernel_rfl)

theorem mb_body : (fn% «child_claim_list_mono»).body =
    mbPre ++ [.ret [.n (val% «child_claim_list_mono» "s11#0"), .n (val% «child_claim_list_mono» "s11#0[1]")]] := by
  kernel_rfl

theorem mb_not_loop : coreProgram.loop fn_idx% «child_claim_list_mono» = false := by decide +kernel

private theorem mb_shape : brFlatL mbPre = true ∧ mbPre.all notIte = true ∧
    mbPre.all (dispOn (.n (val% «child_claim_list_mono» "rest"))) = true := by
  decide +kernel

/-- **The walk under `σ`**, `rest` a power of `g` below `17`. -/
theorem mb_walk (σ : Val) {r : ℕ} (hr : σ (.n (val% «child_claim_list_mono» "rest")) = gen ^ r)
    (hr17 : r < 17) : walk σ (fn% «child_claim_list_mono»).body =
    .ret (mbPre.flatMap (flEvs σ))
      [.n (val% «child_claim_list_mono» "s11#0"), .n (val% «child_claim_list_mono» "s11#0[1]")] := by
  obtain ⟨hb, h1, h2⟩ := mb_shape
  rw [mb_body, walk_selL_ret σ _ _ hb (by rw [selL_of_notIte σ _ h1]; exact dispOk_on hr hr17 h2),
    selL_of_notIte σ _ h1]

/-! ## What the run places, calls, loads and pops -/

theorem mbPre_parts : mbPre.all Core.Stmt.flat = true ∧ mbPre.filterMap Main.Stmt.addrS = [] ∧
    mbPre.filterMap Main.Stmt.allocSz =
      [(.n (val% «child_claim_list_mono» "chain"), .inr (.n (val% «child_claim_list_mono» "chain~8")))] ∧
    mbPre.all Functions.noLoadIte = true ∧ mbPre.all flatND = true := by
  decide +kernel

/-- **The run's loads**: the zero record's, then the walk's first slot and entry. -/
theorem mbPre_loads : mbPre.filterMap Functions.Stmt.loadS =
    (List.range monoRec).map fun i => ((.n (val% «child_claim_list_mono» "chain") : V), i) := by
  decide +kernel

/-- **The run's skeleton**: the frames of the loops and the last claims. -/
theorem mbPre_pops : mbPre.filterMap popSD = [none, none, none] := by
  decide +kernel

theorem mbPre_split : mbPre = dPre mbPre ++ dStmt mbPre :: dPost mbPre := by kernel_rfl

theorem mbPre_noDisp : (dPre mbPre).all notDisp = true ∧ (dPost mbPre).all notDisp = true := by
  decide +kernel

/-- The last claims' callees: `child_claim_list_mono_last__L{k}` at `k` in `mlNames`. -/
theorem mbPre_disp :
    dStmt mbPre = .dispatch (.n (val% «child_claim_list_mono» "rest")) mlNames
      [.n (val% «child_claim_list_mono» "last"), .n (val% «child_claim_list_mono» "region"),
        .n (val% «child_claim_list_mono» "base"), .n (val% «child_claim_list_mono» "limit_g")]
      [.n (val% «child_claim_list_mono» "d0"), .n (val% «child_claim_list_mono» "d1")] := by
  kernel_rfl

theorem mbPre_calls : (dPre mbPre).filterMap Main.Stmt.callS =
    [(some (.n (val% «child_claim_list_mono» "s4#1")), fn_idx% «child_claim_list_mono_loop0»,
        [.n (val% «child_claim_list_mono» "s4#2"), .n (val% «child_claim_list_mono» "bigs"),
          .n (val% «child_claim_list_mono» "chain"), .n (val% «child_claim_list_mono» "base")], []),
      (some (.n (val% «child_claim_list_mono» "s6#1")), fn_idx% «child_claim_list_mono_loop1»,
        [.n (val% «child_claim_list_mono» "s6#2"), .n (val% «child_claim_list_mono» "groups"),
          .n (val% «child_claim_list_mono» "mid"), .n (val% «child_claim_list_mono» "base")], [])] ∧
    (dPost mbPre).filterMap Main.Stmt.callS = [] := by
  decide +kernel

/-! ## The valuation of the names -/

/-- The chain buffer's size, `(bigs · groups · g)^MONO_REC` as the core IR computes it. -/
def monoSize (b g : E) : E :=
  let x := b * g * word 2 0
  x * x * x * (x * x * x) * x * (x * x * x * (x * x * x) * x) * x

/-- **The core values at a valuation of `mbRef`'s names**: their terms' words. -/
theorem mbσ (ρ : MbName → E) :
    mbMap.sig ρ (.n (val% «child_claim_list_mono» "entries_ptr")) = ρ .e ∧
    mbMap.sig ρ (.n (val% «child_claim_list_mono» "region")) = ρ .reg ∧
    mbMap.sig ρ (.n (val% «child_claim_list_mono» "base")) = ρ .base ∧
    mbMap.sig ρ (.n (val% «child_claim_list_mono» "limit_g")) = ρ .lim ∧
    mbMap.sig ρ (.n (val% «child_claim_list_mono» "bigs")) = ρ .b ∧
    mbMap.sig ρ (.n (val% «child_claim_list_mono» "groups")) = ρ .g ∧
    mbMap.sig ρ (.n (val% «child_claim_list_mono» "rest")) = ρ .r ∧
    mbMap.sig ρ (.n (val% «child_claim_list_mono» "chain")) = ρ .chain ∧
    mbMap.sig ρ (.n (val% «child_claim_list_mono» "chain~8")) = monoSize (ρ .b) (ρ .g) ∧
    mbMap.sig ρ (.n (val% «child_claim_list_mono» "mid")) = mbMid.eval ρ ∧
    mbMap.sig ρ (.n (val% «child_claim_list_mono» "last")) = mbLast.eval ρ ∧
    mbMap.sig ρ (.n (val% «child_claim_list_mono» "s4#1")) = word 1 0 + ρ .b ∧
    mbMap.sig ρ (.n (val% «child_claim_list_mono» "s4#2")) = word 1 0 ∧
    mbMap.sig ρ (.n (val% «child_claim_list_mono» "s6#1")) = word 1 0 + ρ .g ∧
    mbMap.sig ρ (.n (val% «child_claim_list_mono» "s6#2")) = word 1 0 ∧
    mbMap.sig ρ (.n (val% «child_claim_list_mono» "d0")) = ρ .d0 ∧
    mbMap.sig ρ (.n (val% «child_claim_list_mono» "d1")) = ρ .d1 :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

end
end LeanVM.Guest.Functions.Digest
