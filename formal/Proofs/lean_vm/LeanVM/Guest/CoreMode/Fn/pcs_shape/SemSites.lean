/-
  LeanVM.Guest.CoreMode.Fn.pcs_shape.SemSites

  The semantic contracts' obligations of a function (`CoreMode.SemF`) from one check of its body's call sites.
-/

module

public import LeanVM.Guest.CoreMode.Fn.pcs_shape.SiteX
public import LeanVM.Guest.CoreMode.Route
import LeanVM.Guest.CoreMode.CoreFacts

/-!
# The obligations, from the call sites

`SemF` asks, of a function and of each call on a path, that a contract's slot counts are the function's and the
call's. `semSiteB known` checks one call site: its callee has no contract in the registry (`semsBits`), or is one of
`known` with the site's argument and return counts. Checked on the body (`sitesXB`, decided by the kernel), it gives
those counts at every call of a returning path (`site_known`). `semF_sites` assembles `SemF` from it: the own
contract's counts from the parameters and the `ret` statements, the sets a contract asks written (`call`, `tail`,
`ret`) and the runs exempt at entry as given, none exempt at return. `semF_quiet` is its case where no contract in
sight asks anything written and no run is exempt.
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_shape

open LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- **A call site that meets the contracts' slot counts**: its callee has no contract, or is one of `known`, each
`(g, np, nr)`, with `np` arguments and `nr` returned words. -/
noncomputable def semSiteB (known : List (FnId × ℕ × ℕ)) (_ : Option (V × ℕ)) (g : FnId) (args rets : List V) :
    Bool :=
  !semsBits.testBit g ||
    known.any fun k ↦ Nat.beq k.1 g && Nat.beq k.2.1 args.length && Nat.beq k.2.2 rets.length

end

public section

/-- **A call of a returning path whose callee has a contract is at a site of `known`** with its slot counts, in a
body whose sites meet them. -/
theorem site_known {known : List (FnId × ℕ × ℕ)} {body : List Stmt}
    (hsites : EndExec.sitesXB (semSiteB known) body = true) {σ : Val} {pre es : List Ev} {vs : List V} {g : FnId}
    {args rets : List V} (hw : walk σ body = .ret (pre ++ Ev.call g args rets :: es) vs) {S : SemC}
    (hS : FnReg.semOf g = some S) : (g, args.length, rets.length) ∈ known := by
  obtain ⟨o, ho, -⟩ := EndExec.calls_sitesX hsites hw _
    (mem_calls_of_call (List.mem_append_right _ List.mem_cons_self))
  simp only [semSiteB, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, Bool.and_eq_true] at ho
  rcases ho with hb | ⟨⟨k1, k2, k3⟩, hk, ⟨hkg, hka⟩, hkr⟩
  · have h := semOf_isNone g
    rw [hS, hb] at h
    cases h
  · obtain rfl : k1 = g := Nat.eq_of_beq_eq_true hkg
    obtain rfl : k2 = args.length := Nat.eq_of_beq_eq_true hka
    obtain rfl : k3 = rets.length := Nat.eq_of_beq_eq_true hkr
    exact hk

/-- **The semantic contracts' obligations, from the call sites.** For core data with the registry's contracts
whose body's sites meet the slot counts (`hsites`, `hknown`), the own contract's counts those of the parameters and
of every `ret` (`hown`), and no run exempt at return: given the sets a contract asks written before a call (`hcall`),
before the tail call (`htail`) and at return (`hret`), and the runs exempt at entry (`hxpre`). -/
theorem semF_sites {Cf : CFun} {rd : Reader} {σ : Val} {known : List (FnId × ℕ × ℕ)}
    (hsm : Cf.sm = FnReg.semOf) (hsites : EndExec.sitesXB (semSiteB known) Cf.fn.body = true)
    (hknown : ∀ k ∈ known, ∀ S, FnReg.semOf k.1 = some S → S.np = k.2.1 ∧ S.nr = k.2.2)
    (hown : ∀ S, FnReg.semOf Cf.fn.id = some S → S.np = Cf.fn.params.length ∧
      stmtsAll (retIs S.nr) Cf.fn.body = true)
    (hcall : ∀ g, g ≠ Cf.fn.id → ∀ pre args rets es vs S,
      walk σ Cf.fn.body = .ret (pre ++ Ev.call g args rets :: es) vs → Cf.sm g = some S →
      ∀ y, S.pre rd (args.map σ) y →
        WrittenS Cf.sigOf Cf.H σ (Cf.fn.params.map σ) pre y ∨ SemW Cf rd σ pre y)
    (htail : ∀ pre args es vs S, walk σ Cf.fn.body = .ret (pre ++ Ev.call Cf.fn.id args [] :: es) vs →
      Cf.sm Cf.fn.id = some S → ∀ y, S.pre rd (args.map σ) y →
        WrittenS Cf.sigOf Cf.H σ (Cf.fn.params.map σ) pre y ∨ SemW Cf rd σ pre y ∨ FaS σ pre y)
    (hret : ∀ es vs S, walk σ Cf.fn.body = .ret es vs → Cf.sm Cf.fn.id = some S → ∀ y,
      S.post rd (Cf.fn.params.map σ ++ vs.map σ) y →
        WrittenS Cf.sigOf Cf.H σ (Cf.fn.params.map σ) es y ∨ SemW Cf rd σ es y ∨
          (faNeed Cf = true ∧ FAW σ Cf.H.fas es y))
    (hxpre : ∀ q ∈ Cf.xpre, ∀ y, q.Set (slotW (Cf.fn.params.map σ ++ ownG Cf.H.sig σ)) y → SemW Cf rd σ [] y)
    (hxpost : Cf.xpost = []) : SemF Cf rd σ where
  own S hS := by
    rw [hsm] at hS
    obtain ⟨h1, h2⟩ := hown S hS
    exact ⟨h1, fun es vs hw ↦ (retIs_len h2 hw).symm⟩
  call t g _ hg pre args rets es vs S hw hS := by
    obtain ⟨h1, h2⟩ := hknown _ (site_known hsites hw (by rw [← hsm]; exact hS)) S (by rw [← hsm]; exact hS)
    exact ⟨h1, h2, hcall g hg pre args rets es vs S hw hS⟩
  tail pre args es vs S hw hS := by
    obtain ⟨h1, h2⟩ := hknown _ (site_known hsites hw (by rw [← hsm]; exact hS)) S (by rw [← hsm]; exact hS)
    exact ⟨h1, h2, htail pre args es vs S hw hS⟩
  ret := hret
  xpre := hxpre
  xpost _ _ _ q hq := by rw [hxpost] at hq; cases hq

/-- **The obligations where no contract in sight asks anything written**: `semF_sites` for a body whose callees'
contracts have no entry set (`hknown`), the own contract no set at all (`hown`). -/
theorem semF_quiet {Cf : CFun} {rd : Reader} {σ : Val} {known : List (FnId × ℕ × ℕ)}
    (hsm : Cf.sm = FnReg.semOf) (hsites : EndExec.sitesXB (semSiteB known) Cf.fn.body = true)
    (hknown : ∀ k ∈ known, ∀ S, FnReg.semOf k.1 = some S → S.np = k.2.1 ∧ S.nr = k.2.2 ∧
      ∀ rd ws y, ¬ S.pre rd ws y)
    (hown : ∀ S, FnReg.semOf Cf.fn.id = some S → S.np = Cf.fn.params.length ∧
      stmtsAll (retIs S.nr) Cf.fn.body = true ∧ (∀ rd ws y, ¬ S.pre rd ws y) ∧ ∀ rd ws y, ¬ S.post rd ws y)
    (hxpre : Cf.xpre = []) (hxpost : Cf.xpost = []) : SemF Cf rd σ := by
  refine semF_sites hsm hsites (fun k hk S hS ↦ ⟨(hknown k hk S hS).1, (hknown k hk S hS).2.1⟩)
    (fun S hS ↦ ⟨(hown S hS).1, (hown S hS).2.1⟩) (fun g _ pre args rets es vs S hw hS y hy ↦ ?_)
    (fun pre args es vs S _ hS y hy ↦ ?_) (fun es vs S _ hS y hy ↦ ?_)
    (fun q hq ↦ by rw [hxpre] at hq; cases hq) hxpost
  · have hS' : FnReg.semOf g = some S := by rw [← hsm]; exact hS
    exact ((hknown _ (site_known hsites hw hS') S hS').2.2 _ _ _ hy).elim
  · exact ((hown S (by rw [← hsm]; exact hS)).2.2.1 _ _ _ hy).elim
  · exact ((hown S (by rw [← hsm]; exact hS)).2.2.2 _ _ _ hy).elim

end

end LeanVM.Guest.CoreMode.Own.pcs_shape
