/-
  LeanVM.Guest.Compiled.Obl.Lq

  The obligations of `level_queries`' specializations: their call of `opening_queries` hands on
  the records' windows they assume, `n_last` the constant `g^n`.
-/

module

public import LeanVM.Guest.Compiled.Obl.Walk

/-!
# `level_queries`

`level_queries__L{q}_…_L{d}_L{cd}_…` assumes `QWins` at path depth `pd = d - cd` on its argument
`queries` below `g^n`, `n = q - 1` (`XSpec.lq pd q n`, which `open_stacked` gets from its
`level_positions`, `Obl.Os`). Its call of an `opening_queries` specialization hands on `queries`
as the callee's and the constant `g^n` as its `n_last` (`XSpec.qw pd _ _`). `lqOk` decides the
calls, `lq_obl` gives `OblFn`.
-/

namespace LeanVM.Guest.Compiled.Obl

open LeanVM.Compiler LeanVM.Compiler.Obl LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.B1
open LeanVM.Protocol.Verifier LeanVM.Core.Value

@[expose] public section

/-- A function's own records' windows below a constant: its `XSpec.lq pd q n`, `q` its parameter. -/
def ownLq (g : Fn) : Option (ℕ × V × ℕ) :=
  match xSpecOf g.id with
  | some (.lq pd q n) =>
    if (guestTab.sig g.id).ext && Nat.blt q g.params.length then
      some (pd, g.params.getD q default, n)
    else none
  | _ => none

theorem ownLq_spec {g : Fn} {pd n : ℕ} {qv : V} (h : ownLq g = some (pd, qv, n)) {rd : Reader}
    {σ : Val} (hpre : guestU rd g.id (g.params.map σ)) : QWins rd pd (σ qv) (gen ^ n) := by
  unfold ownLq at h
  split at h
  · rename_i pd' q n' hx
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Nat.blt_eq] at hc
      obtain ⟨he, hq⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have := own_spec hpre he hx
      simp only [XSpec.Holds] at this
      rwa [getD_map_lt hq] at this
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- A call of `f` on `args`, after the statements `pre`, hands on `queries` (`qv`) and the constant
`g^n` as `f`'s records' windows at path depth `pd`. -/
def calleeLq (pre : List Stmt) (pd : ℕ) (qv : V) (n : ℕ) (f : FnId) (args : List V) : Bool :=
  match xSpecOf f with
  | some (.qw pd' q m) => Nat.beq pd' pd && Nat.blt q args.length && Nat.blt m args.length &&
      veq (args.getD q default) qv && gpConst pre (args.getD m default) n
  | _ => false

/-- **A site of `level_queries`**: a call `calleeLq`, the statements before it returning nowhere. -/
def lqSiteOk (pre : List Stmt) (pd : ℕ) (qv : V) (n : ℕ) : Stmt → Bool
  | .call f args _ => Stmt.noRetList pre && calleeLq pre pd qv n f args
  | _ => false

theorem lqSiteOk_spec {C : CallRel} {rd : Reader} {σ : Val} {pre : List Stmt} {pd n : ℕ} {qv : V}
    {s : Stmt} (h : lqSiteOk pre pd qv n s = true) (hQ : QWins rd pd (σ qv) (gen ^ n))
    (hl : Stmt.HoldsList C rd σ pre True (fun _ => True)) : XSite guestX guestTab rd σ s := by
  match s, h with
  | .call f args rets, h =>
    simp only [lqSiteOk, Bool.and_eq_true] at h
    obtain ⟨hnr, h⟩ := h
    intro _ sp hsp
    unfold calleeLq at h
    rw [hsp] at h
    match sp, h with
    | .qw pd' q m, h =>
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
      obtain ⟨⟨⟨⟨rfl, hq⟩, hm⟩, hqv⟩, hc⟩ := h
      simp only [XSpec.Holds]
      rw [getD_map_lt hq, getD_map_lt hm, eq_of_veq hqv, gpConst_spec hnr hl hc]
      exact hQ

/-- **A `level_queries` specialization's decided check**: its records' windows its own, each site
an `lqSiteOk`, and the analysis accepts it with the sites. -/
def lqOkF (g : Fn) (sites : List ℕ) : Bool :=
  match ownLq g with
  | some (pd, qv, n) =>
    sites.all (fun i => lqSiteOk (g.body.take i) pd qv n (g.body.getD i (.ret []))) &&
      chkFnX guestTab [] sites g
  | none => false

/-- `lqOkF` of function `j`. -/
noncomputable def lqOk (j : ℕ) (sites : List ℕ) : Bool := lqOkF (coreProgram.getD j default) sites

/-- **A `level_queries` specialization's obligations**, from its decided check. -/
theorem lq_obl {j : ℕ} {sites : List ℕ} (hok : lqOk j sites = true) :
    OblFn (coreProgram.getD j default) := by
  unfold lqOk lqOkF at hok
  split at hok
  · rename_i pd qv n hown
    simp only [Bool.and_eq_true, List.all_eq_true] at hok
    obtain ⟨hs, hc⟩ := hok
    apply oblFn_of_chkX hc (fun _ _ _ _ _ _ _ p hp => absurd hp List.not_mem_nil)
    intro κ L _ _ C σ _ hpre i hi s ss hd hl
    have := hs i hi
    rw [getD_of_drop hd] at this
    exact lqSiteOk_spec this (ownLq_spec hown hpre) hl
  · exact absurd hok (by simp)

end
end LeanVM.Guest.Compiled.Obl
