/-
  LeanVM.Guest.EndExecCoreLk

  The core route's linked streams at the honest instances: the obligations of a function with a linked stream in
  sight (`CoreMode.LkF`), from its family's soundness (`EndExec.LkFnOk`).
-/

module

public import LeanVM.Guest.EndExecCoreFn
public import LeanVM.Guest.CoreMode.CoreResG
import LeanVM.Guest.CoreMode.CoreJump
import LeanVM.Guest.CoreMode.HeapCRun

/-!
# Linked streams, sound

A function with a linked stream (`CoreMode.lkK`; `Core.lean`'s "Linked streams") reads a run `[M]·[0, L)` whose base
`M` is a word of a frame above its own. Its checks (`CoreMode.lkGl`, unfolded by `lkGl_spec`) say its heap signature
has that run over its last ghost slot, and no other exempt run that may be a linked stream's. Its family's soundness
(`LkFnOk`) gives the word `M` its link names, the residuals at a valuation whose last ghost is `M`, and the callees'
runs at its calls. `lkF_of` assembles them into the obligations the route asks of the honest valuation
(`CoreMode.LkF`): the exempt run is the link's (`own`), the callees' runs are written (`call`), and the own run at the
word the link names is among the preconditions (`self`). A function that only calls functions with a link (the one
that hints the run) has a family too, with no link of its own: `lkF_of` at `lkK = none`.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.CoreMode (CFun CRes CRun GB vw ownG slotW lkK lkB lkRun lkGl lkFam LkAt LkF SemW SigSet WrittenS)
open LeanVM.Prover.Exec

public section

/-- **What `lkGl` says**: the run's length `L`; the exempt runs that may be a linked stream's are the run `[0, L)`
over the last ghost slot, a precondition of the heap signature; no linked cell; the ghost slots the own parameter
words then one more; the function names no ghost value, has a family and is of no other ghost family. -/
theorem lkGl_spec {Cf : CFun} (h : lkGl Cf = true) :
    ∃ L, lkK Cf.fn = some L ∧ L < 2 ^ 62 ∧
      (∀ q ∈ Cf.xpre, lkB Cf q = true → q = lkRun (Cf.fn.params.length + Cf.H.sig.gw.length) L) ∧
      lkRun (Cf.fn.params.length + Cf.H.sig.gw.length) L ∈ Cf.H.sig.preR ∧ Cf.gl = [] ∧
      Cf.H.sig.ghosts = Cf.H.sig.gw.length + 1 ∧ Cf.H.sig.gw.map (·.2) = List.range Cf.H.sig.gw.length ∧
      (∀ x ∈ Cf.H.sig.gw, ∀ b ∈ x.1.bases, b.1 < GB) ∧ CoreMode.ngB Cf.fn = true ∧
      (lkFam Cf.fn).isSome = true ∧ CoreMode.vgK Cf.fn = none ∧ CoreMode.cmK Cf.fn = none ∧
      CoreMode.stK Cf.fn = none ∧ CoreMode.mlK Cf.fn = none := by
  simp only [lkGl, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq, List.all_eq_true, Nat.blt_eq,
    List.isEmpty_iff, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL, hgl⟩, hgh⟩, hix⟩, hlt⟩, hng⟩, hfam⟩, hvg⟩, hcm⟩, hst⟩, hml⟩ := h
  cases hk : lkK Cf.fn with
  | none => rw [hk] at hL; cases hL
  | some L =>
    rw [hk, Option.any_some] at hL
    simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.any_eq_true] at hL
    obtain ⟨⟨hLc, hx⟩, q, hq, he⟩ := hL
    refine ⟨L, rfl, by rw [← CoreMode.capE_eq]; exact hLc, fun q hq hb ↦ ?_, ?_, hgl, hgh, hix, hlt, hng, hfam, hvg,
      hcm, hst, hml⟩
    · rcases hx q hq with h0 | h1
      · rw [hb] at h0; cases h0
      · exact CRun.eqK_iff.mp h1
    · rw [CRun.eqK_iff.mp he]
      exact hq

/-- **The obligations of a function with a linked stream in sight** (`LkF`), at a valuation `σ'`, from what its
family's soundness gives at it (`LkFnOk`: the word `M`, the link or its absence, the callees' runs) and its checks:
an exempt run that may be a linked stream's is given by the semantic contract or is the run of length `L` (`lkK`),
and then the last ghost word is `M`, with the run among the heap signature's preconditions. -/
theorem lkF_of {r : Ref} {Cf : CFun} {fp : ℕ} {σ' : Val} {M : E} (hsm : Cf.sm = CoreMode.FnReg.semOf)
    (hcons : ∀ L, lkK Cf.fn = some L → ∃ S h D, CoreMode.FnReg.semOf Cf.fn.id = some S ∧ S.lk = some (h, D, L) ∧
      h ≠ 0 ∧ LkAt r.img.read h fp D M)
    (hnone : lkK Cf.fn = none → ∀ S, CoreMode.FnReg.semOf Cf.fn.id = some S → S.lk = none)
    (hown : ∀ q ∈ Cf.xpre, lkB Cf q = true →
      (∀ y, q.Set (slotW (Cf.fn.params.map σ' ++ ownG Cf.H.sig σ')) y → SemW Cf r.img.read σ' [] y) ∨
      ∃ L, lkK Cf.fn = some L ∧ q = lkRun (Cf.fn.params.length + Cf.H.sig.gw.length) L)
    (hpre : ∀ L, lkK Cf.fn = some L → L < 2 ^ 62 ∧
      lkRun (Cf.fn.params.length + Cf.H.sig.gw.length) L ∈ Cf.H.sig.preR ∧
      Cf.H.sig.ghosts = Cf.H.sig.gw.length + 1 ∧ vw σ' (GB + Cf.H.sig.gw.length) = M)
    (hcall : (∀ L, lkK Cf.fn = some L → ∀ j < L,
        SigSet Cf.H.sig.pre Cf.H.sig.preR (Cf.fn.params.map σ' ++ ownG Cf.H.sig σ')
          ((M * ofK (addressOfIndex j)).limb 0)) →
      ∀ t f, Check.getF Cf.X.ents t = some f → f ≠ Cf.fn.id → ∀ pre args rets es vs S p,
        walk σ' Cf.fn.body = .ret (pre ++ Ev.call f args rets :: es) vs → Cf.sm f = some S → S.lk = some p →
        ∃ h, p.1 = h + 1 ∧ ∀ M', LkAt r.img.read h fp p.2.1 M' → ∀ j < p.2.2,
          WrittenS Cf.sigOf Cf.H σ' (Cf.fn.params.map σ') pre ((M' * ofK (addressOfIndex j)).limb 0) ∨
            SemW Cf r.img.read σ' pre ((M' * ofK (addressOfIndex j)).limb 0)) :
    LkF r.img Cf fp σ' := by
  -- the own run at `M`, among the heap signature's preconditions
  have hself : ∀ L, lkK Cf.fn = some L → ∀ j < L,
      SigSet Cf.H.sig.pre Cf.H.sig.preR (Cf.fn.params.map σ' ++ ownG Cf.H.sig σ')
        ((M * ofK (addressOfIndex j)).limb 0) := fun L hL j hj ↦ by
    obtain ⟨hlt, hmem, hgh, hM⟩ := hpre L hL
    refine .inr ⟨_, hmem, ?_⟩
    have := CoreMode.lkRun_mem (w := slotW (Cf.fn.params.map σ' ++ ownG Cf.H.sig σ'))
      (s := Cf.fn.params.length + Cf.H.sig.gw.length) hlt hj
    rwa [CoreMode.slotW_lk hgh, hM] at this
  refine ⟨fun q hq hb ↦ ?_, hcall hself, fun S p hS hp ↦ ?_⟩
  · rcases hown q hq hb with h | ⟨L, hL, rfl⟩
    · exact .inl h
    · obtain ⟨S, h, D, hS, hlk, -, hat⟩ := hcons L hL
      obtain ⟨hlt, -, -, hM⟩ := hpre L hL
      exact .inr ⟨S, h, D, L, by rw [hsm]; exact hS, hlk, hlt, rfl, by rw [hM]; exact hat⟩
  · rw [hsm] at hS
    cases hk : lkK Cf.fn with
    | none => rw [hnone hk S hS] at hp; cases hp
    | some L =>
      obtain ⟨S', h, D, hS', hlk, h0, hat⟩ := hcons L hk
      obtain rfl : S' = S := Option.some.inj (hS'.symm.trans hS)
      obtain rfl : p = (h, D, L) := Option.some.inj (hp.symm.trans hlk)
      exact ⟨h0, fun M' hM' j hj ↦ by rw [CoreMode.LkAt.unique hM' hat]; exact hself L hk j hj⟩

end

end LeanVM.Guest.EndExec
