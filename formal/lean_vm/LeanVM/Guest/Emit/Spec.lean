/-
  LeanVM.Guest.Emit.Spec

  What the verified emitter's checks must give the guest's proofs: the target theorems, stated as
  propositions over the existing interfaces their consumers read, so that `Sound`, `B2`, `B2Final`
  and `End` keep their statements.
-/

module

public import LeanVM.Guest.Emit.Check
public import LeanVM.Guest.Glob
public import LeanVM.Guest.SoundBase
public import LeanVM.Guest.Local.FnSound
public import LeanVM.Guest.B2C.CplOk
public import LeanVM.Guest.B2C.ShareOk
public import LeanVM.Guest.CheckStatic

/-!
# The emitter's targets

A glue module, not a check: it reads the program (`Glob`), so no per-function check imports it.

**The premise.** `EmitAt j X A`: function `j`'s context is `X` (`CtxOf`), its code is the
emitted code at choices `A` (`emitOk`), the jump-table slots it reads hold what it assumes
(`tablesOk`), its choices' cells are its certificate's (`A.locs = (certOf j).locs`, the
certificate's cuts and contracts kept as they are), and the certificate's windows pass their static
checks (`staticFast`: cells consecutive, insertions, the parameters at cells `2, 3, …`), and
every `ret` returns the certificate's number of words, with no bounds after (`retOk`), and every
call names one of its certificate's callees of its arity (`arityOk`), and its entry's cells are the
certificate's (`entryOk`: the parameters, a loop helper's own frame pointer), and its callees are
functions the program checks, with contracts the emitter's calls establish (`calleesOk`), and
each cut's statements before it end at most at its offset (`cutsOk`).
`FreshAt j X A` adds the freshness walk and the frame size, for completeness and sharing.

**The targets**, each implying an interface a consumer reads today:

* `EmitSound`: `EmitAt j X A → RunSound j`. `RunSound j` is `Local.localOk_run`'s conclusion
  under its hypotheses, at function `j` (`Sound.lean`'s `b2_step` and `b2_mainL` read exactly
  that, today from `Checked.localOk_of`); `runSound_of_localPass` derives it from today's local
  check, so the glue can take either per function.
* `EmitCpl`: `EmitAt j X A → FreshAt j X A → B2C.CplOk j` (`B2C/CplAll.lean`'s `cplOk_all`).
* `EmitShare`: `EmitAt j X A → FreshAt j X A → B2C.ShareOk j` (`B2C/KFacts.lean`'s `shareOk_of`).
* `EmitStatic`: `EmitAt j X A → StaticOk (coreOf j) (certOf j)` (`SoundFacts.staticOk_of`, read by
  `B2C/Frame*`, `B2C/Chain`), from `EmitAt`'s `staticFast` (`Emit/EmitStatic.lean`).

The plan (`notes/emit-plan.md`) says which track proves which, the side conditions a track may
add to `EmitAt` (the selectors' bounds at a `match`, the callees' contracts at a call), and the
route's `PairSpec`/`FrameSpec` targets.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Check
open LeanVM.Guest.Exec

@[expose] public section

/-! ## The premise -/

/-- **Function `j`'s context**: its entry pc, whether it is `main`, powers of `g` that are, its
callees' entries those of the program's functions of those names, its precondition bounds, tagged
tuples, memory bounds and bounds after the certificate's, its cuts some of the certificate's (which
the selector and call tests read, `selOk`, `semCallOk`). The jump tables' base needs no
condition: `tablesOk` reads the program's table from it, and `JTHolds` places the table. -/
def CtxOf (j : ℕ) (X : Ctx) : Prop :=
  X.entry = (fnOf j).entryPc ∧ X.main = (j == 1) ∧ X.pows.Ok ∧
    (∀ f e, entryOf X f = some e → ∃ i, 1 ≤ i ∧ i < nFns ∧ (coreOf i).id = f ∧ (fnOf i).entryPc = e) ∧
    (X.main = true → (Registers.final guestProgram).pc = addressOfIndex X.halt) ∧ X.pre = (certOf j).pre ∧
    X.sem = (certOf j).sem ∧ X.mem = (certOf j).mem ∧ (∀ c ∈ X.cuts, c ∈ (certOf j).cuts) ∧
    X.post = (certOf j).post

/-- **Function `j`'s emitter checks** at choices `A` in context `X`. -/
def EmitAt (j : ℕ) (X : Ctx) (A : Choices) : Prop :=
  CtxOf j X ∧ emitOk X (coreOf j) A (fnOf j).code = true ∧ tablesOk X glob.jt (coreOf j) A = true ∧
    A.locs = (certOf j).locs ∧ (certOf j).facts.fpOne = (j == 1) ∧ staticFast (coreOf j) (certOf j) = true ∧
    retOk (coreOf j) (certOf j) = true ∧ arityOk (coreOf j) ((certOf j).callees.map glob.sig) = true ∧
    entryOk (coreOf j) (certOf j) A = true ∧ calleesOk X ((certOf j).callees.map glob.sig) = true ∧
    (certOf j).callees.all good = true ∧ cutsOk X (coreOf j) A = true

/-- **Function `j`'s freshness**, for completeness and sharing. -/
def FreshAt (j : ℕ) (X : Ctx) (A : Choices) : Prop :=
  freshOk X (coreOf j) A = true ∧ A.fs = B2C.fsN j

/-! ## Soundness -/

/-- **What B2's soundness reads of function `j`**: `Local.localOk_run`'s conclusion under its
hypotheses, at `glob`, `fnOf j`, `coreOf j`, `certOf j`, `main = (j == 1)`; with whether its
frame is `main`'s. -/
def RunSound (j : ℕ) : Prop :=
  (certOf j).facts.fpOne = (j == 1) ∧
  ∀ {κ : ℕ} (L : MemoryImage κ) (fp : K) (k : ℕ) (Prog : Program) (cert : FnId → Cert)
    (A : FnId → K → List E → List E → Prop),
    Prog.find? (coreOf j).id = some (coreOf j) → (certOf j).facts.pows.Ok → κ ≤ 32 →
    ((certOf j).facts.fpOne = true → fp = 1) → cert (coreOf j).id = certOf j →
    (∀ i, FunSpecLtReached guestProgram L k (glob.sig i).entry (Pre glob L i)
      (Post Prog glob L cert A i)) →
    JTHolds glob L → EnvHolds L fp (certOf j).facts.entryEnv → BndHolds L fp (certOf j).pre →
    MemPre L fp (certOf j).mem → SemHolds glob L fp (certOf j).sem →
    (∀ i ≤ (certOf j).cuts.length, 0 < i → Stmt.HoldsList (RL Prog L cert A) L.read
      (valG L fp (certOf j)) ((coreOf j).body.take ((certOf j).cutAt i).start) True (fun _ ↦ True) →
        Local.CutKn glob L fp (certOf j) i) →
    SafeReached guestProgram L k ⟨addressOfIndex (fnOf j).entryPc, fp⟩ →
    BodyHoldsAt Prog L cert A (coreOf j).id fp (frameWords L fp 2 (coreOf j).params.length)
        (frameWords L fp (2 + (coreOf j).params.length) (certOf j).nret) ∧
      BndHolds L fp (certOf j).post ∧
      ((j == 1) = false → ∃ k' < k, ∃ r, retRegs L fp = some r ∧ SafeReached guestProgram L k' r) ∧
      InMem κ fp ∧ (coreOf j).params.map (valG L fp (certOf j)) = frameWords L fp 2 (coreOf j).params.length ∧
      Stmt.HoldsList (RL Prog L cert A) L.read (valG L fp (certOf j)) (coreOf j).body False
        (fun rs ↦ rs = frameWords L fp (2 + (coreOf j).params.length) (certOf j).nret)

/-- `RunSound` from today's local check (`Checked.LocalPassAt j`): the glue may take either per
function, and `Sound.lean` reads `RunSound` alone. -/
theorem runSound_of_localPass {j : ℕ} (hj : j < nFns)
    (h : (∃ D, Local.LocalPass D glob (fnOf j) (coreOf j) (certOf j)) ∧ (certOf j).facts.fpOne = (j == 1)) :
    RunSound j := by
  refine ⟨h.2, fun L fp k Prog cert A hfind hpows hκ hfp hcert hC hjt henv hpre hmem hsem hknown hsafe ↦ ?_⟩
  obtain ⟨⟨D, hpass⟩, hfp1⟩ := h
  exact Local.localOk_run (main := (j == 1)) hpass (End.fnOf_mem hj) hfind hpows hκ hfp hcert hC hjt henv
    hpre hmem hsem hknown hfp1.symm hsafe

/-- **Target (tracks B1 to B3)**: the emitter's checks give B2's soundness interface. -/
def EmitSound : Prop := ∀ j, 1 ≤ j → j < nFns → ∀ X A, EmitAt j X A → RunSound j

/-- **Target (track B, with the cuts kept)**: the emitter's checks give the windows' static
checks, which `B2C/Frame*` and `B2C/Chain` read. -/
def EmitStatic : Prop := ∀ j, 1 ≤ j → j < nFns → ∀ X A, EmitAt j X A → StaticOk (coreOf j) (certOf j)

/-! ## Completeness and sharing -/

/-- **Target (track C)**: the emitter's checks and freshness give B2's completeness interface. -/
def EmitCpl : Prop := ∀ j, 1 ≤ j → j < nFns → ∀ X A, EmitAt j X A → FreshAt j X A → B2C.CplOk j

/-- **Target (track D)**: the emitter's checks and freshness give the sharing interface. -/
def EmitShare : Prop := ∀ j, 1 ≤ j → j < nFns → ∀ X A, EmitAt j X A → FreshAt j X A → B2C.ShareOk j

end
end LeanVM.Guest.Emit
