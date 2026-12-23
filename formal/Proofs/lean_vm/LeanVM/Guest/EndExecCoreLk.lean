/-
  LeanVM.Guest.EndExecCoreLk

  The core route's linked streams at the honest instances: the obligations of a function with a
  linked stream in sight (`CoreMode.LkF`), from its family's soundness (`EndExec.LkFnOk`).
-/

module

public import LeanVM.Guest.EndExecCoreFn
public import LeanVM.Guest.CoreMode.CoreResG
public import LeanVM.Guest.CoreMode.CoreGhost
import LeanVM.Guest.CoreMode.CoreJump
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Guest.Memory.Fresh

/-!
# Linked streams, sound

A function with a linked stream (`CoreMode.lkK`; `Core.lean`'s "Linked streams") reads a run
`[M]·[0, L)` whose base `M` is a word of a frame above its own. Its checks (`CoreMode.lkGl`,
unfolded by `lkGl_spec`) say its heap signature has that run over its last ghost slot, and no other
exempt run that may be a linked stream's. Its family's soundness (`LkFnOk`) gives the word `M` its
link names, the residuals at a valuation whose last ghost is `M`, and the callees' runs at its
calls. `lkF_of` assembles them into the obligations the route asks of the honest valuation
(`CoreMode.LkF`): the exempt run is the link's (`own`), the callees' runs are written (`call`), and
the own run at the word the link names is among the preconditions (`self`). A function that only
calls functions with a link (the one that hints the run) has a family too, with no link of its own:
`lkF_of` at `lkK = none`. `honF_lk`: the honest valuation of a function with a linked stream, its
ghost words its own parameter words then `M`, from the instance's path, its residuals' generic
families, its semantic obligations and its family's soundness.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.CoreMode
    (CFun CRes CRun GB vw ownG slotW lkK lkB lkRun lkGl lkFam LkAt LkF SemW SigSet WrittenS)
open LeanVM.Prover.Exec

public section

/-- The path of a valuation with ghost words is the valuation's, in a function naming no ghost
value. -/
theorem walk_setG {fn : Fn} (hng : CoreMode.ngB fn = true) (σ : Val) (gw : List E) :
    walk (CoreMode.setG σ gw) fn.body = walk σ fn.body :=
  walk_congr _ fun v hv ↦
      CoreMode.setG_eq ((CoreMode.ngB_spec hng).1.2 v (List.mem_append_left _ hv))

/-- **What `lkGl` says**: the run's length `L`; the exempt runs that may be a linked stream's are
the run `[0, L)` over the last ghost slot, a precondition of the heap signature; no linked cell; the
ghost slots the own parameter words then one more; the function names no ghost value, has a family
and is of no other ghost family. -/
theorem lkGl_spec {Cf : CFun} (h : lkGl Cf = true) :
    ∃ L, lkK Cf.fn = some L ∧ L < 2 ^ 62 ∧
      (∀ q ∈ Cf.xpre, lkB Cf q = true → q = lkRun (Cf.fn.params.length + Cf.H.sig.gw.length) L) ∧
      lkRun (Cf.fn.params.length + Cf.H.sig.gw.length) L ∈ Cf.H.sig.preR ∧ Cf.gl = [] ∧
      Cf.H.sig.ghosts = Cf.H.sig.gw.length + 1 ∧ Cf.H.sig.gw.map (·.2) =
          List.range Cf.H.sig.gw.length ∧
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
    refine ⟨L, rfl, by rw [← CoreMode.capE_eq]; exact hLc, fun q hq hb ↦ ?_, ?_, hgl, hgh, hix, hlt,
        hng, hfam, hvg,
      hcm, hst, hml⟩
    · rcases hx q hq with h0 | h1
      · rw [hb] at h0; cases h0
      · exact CRun.eqK_iff.mp h1
    · rw [CRun.eqK_iff.mp he]
      exact hq

/-- **The obligations of a function with a linked stream in sight** (`LkF`), at a valuation `σ'`,
from what its family's soundness gives at it (`LkFnOk`: the word `M`, the link or its absence, the
callees' runs) and its checks: an exempt run that may be a linked stream's is given by the semantic
contract or is the run of length `L` (`lkK`), and then the last ghost word is `M`, with the run
among the heap signature's preconditions. -/
theorem lkF_of {r : Ref} {Cf : CFun} {fp : ℕ} {σ' : Val} {M : E}
    (hsm : Cf.sm = CoreMode.FnReg.semOf)
    (hcons : ∀ L, lkK Cf.fn = some L → ∃ S h D, CoreMode.FnReg.semOf Cf.fn.id = some S ∧ S.lk =
        some (h, D, L) ∧
      h ≠ 0 ∧ LkAt r.img.read h fp D M)
    (hnone : lkK Cf.fn = none → ∀ S, CoreMode.FnReg.semOf Cf.fn.id = some S → S.lk = none)
    (hown : ∀ q ∈ Cf.xpre, lkB Cf q = true →
      (∀ y, q.Set (slotW (Cf.fn.params.map σ' ++ ownG Cf.H.sig σ')) y →
          SemW Cf r.img.read σ' [] y) ∨
      ∃ L, lkK Cf.fn = some L ∧ q = lkRun (Cf.fn.params.length + Cf.H.sig.gw.length) L)
    (hpre : ∀ L, lkK Cf.fn = some L → L < 2 ^ 62 ∧
      lkRun (Cf.fn.params.length + Cf.H.sig.gw.length) L ∈ Cf.H.sig.preR ∧
      Cf.H.sig.ghosts = Cf.H.sig.gw.length + 1 ∧ vw σ' (GB + Cf.H.sig.gw.length) = M)
    (hcall : (∀ L, lkK Cf.fn = some L → ∀ j < L,
        SigSet Cf.H.sig.pre Cf.H.sig.preR (Cf.fn.params.map σ' ++ ownG Cf.H.sig σ')
          ((M * ofK (addressOfIndex j)).limb 0)) →
      ∀ t f, Check.getF Cf.X.ents t = some f → f ≠ Cf.fn.id → ∀ pre args rets es vs S p,
        walk σ' Cf.fn.body = .ret (pre ++ Ev.call f args rets :: es) vs → Cf.sm f = some S →
            S.lk = some p →
        ∃ h, p.1 = h + 1 ∧ ∀ M', LkAt r.img.read h fp p.2.1 M' → ∀ j < p.2.2,
          WrittenS Cf.sigOf Cf.H r.img.read σ' (Cf.fn.params.map σ') pre
              ((M' * ofK (addressOfIndex j)).limb 0) ∨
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

/-- **The honest valuation of a function with a linked stream** (`lkK`, `lkGl`) in frame `fp`, from
its instance's path, cells and jumps at `σ` (`hB`): its ghost words are its own parameter words,
then the word `M` its family's soundness names (`hok`, what `LkFnOk` gives at the instance). Given
its residuals of the other families at such a valuation (`hres`, `hgwF`) and its semantic
obligations but for the linked run (`hsem`). -/
theorem honF_lk {r : Ref} {Cf : CFun} {fp : ℕ} {σ : Val} {L : ℕ} {fam : Fn → ℕ → CRes → Bool}
    (hsm : Cf.sm = CoreMode.FnReg.semOf) (hlk : lkK Cf.fn = some L) (hgl : lkGl Cf = true)
    (hlf : lkFam Cf.fn = some fam) (hB : CoreMode.HonB r.img Cf fp σ)
    (hres : CoreMode.ExpW r.img Cf.xc fp → ∀ σ' : Val, (∀ m < GB, σ' (V.n m) = σ (V.n m)) →
      (∀ x, CoreMode.mlSub Cf.fn x = true → x.Holds σ') →
          (∀ x, CoreMode.stSub Cf.fn x = true → x.Holds σ') →
      (∀ x, CoreMode.cmSub Cf.fn x = true → x.Holds σ') →
      (∀ x, CoreMode.gwFam Cf.fn Cf.H.sig.gw x = true → x.Holds σ') →
      (∀ x, CoreMode.vgSub Cf.fn x = true → x.Holds σ') →
      (∀ x, CoreMode.lkSub Cf.fn Cf.H.sig.gw.length x = true → x.Holds σ') → CoreMode.ResF Cf.H σ')
    (hgwF : ∀ σ' : Val, (∀ v : V, v.idx < GB → σ' v = σ v) → CoreMode.GwR r.img Cf.H.sig σ' →
      ∀ x, CoreMode.gwFam Cf.fn Cf.H.sig.gw x = true → x.Holds σ')
    (hsem : ∀ σ' : Val, (∀ v : V, v.idx < GB → σ' v = σ v) → CoreMode.HonB r.img Cf.semV fp σ' →
      CoreMode.SemF Cf.semV r.img.read σ')
    (hok : ∃ M : E,
      (∀ L, lkK Cf.fn = some L → ∃ S h D, CoreMode.FnReg.semOf Cf.fn.id = some S ∧ S.lk =
          some (h, D, L) ∧
        h ≠ 0 ∧ LkAt r.img.read h fp D M) ∧
      (lkK Cf.fn = none → ∀ S, CoreMode.FnReg.semOf Cf.fn.id = some S → S.lk = none) ∧
      ∀ σ' : Val, (∀ x : V, x.idx < GB → σ' x = σ x) →
        (∀ v, GB ≤ v → σ' (.n v) = M → ∀ x, fam Cf.fn v x = true → x.Holds σ') ∧
        (walk σ' Cf.fn.body = walk σ Cf.fn.body → CoreMode.HonB r.img Cf fp σ' →
          (∀ L, lkK Cf.fn = some L → ∀ j < L,
            SigSet Cf.H.sig.pre Cf.H.sig.preR (Cf.fn.params.map σ' ++ ownG Cf.H.sig σ')
              ((M * ofK (addressOfIndex j)).limb 0)) →
          ∀ t f, Check.getF Cf.X.ents t = some f → f ≠ Cf.fn.id → ∀ pre args rets es vs S p,
            walk σ' Cf.fn.body = .ret (pre ++ Ev.call f args rets :: es) vs → Cf.sm f = some S →
            S.lk = some p → ∃ h, p.1 = h + 1 ∧ ∀ M', LkAt r.img.read h fp p.2.1 M' → ∀ j < p.2.2,
              WrittenS Cf.sigOf Cf.H r.img.read σ' (Cf.fn.params.map σ') pre
                  ((M' * ofK (addressOfIndex j)).limb 0) ∨
                SemW Cf r.img.read σ' pre ((M' * ofK (addressOfIndex j)).limb 0))) :
    ∃ σ', CoreMode.HonF r.img Cf fp σ' := by
  obtain ⟨L', hL', hLlt, hxp, hpreR, hgle, hgh, hix, hlt, hng, -, hvk, hck, hsk,
      hmk⟩ := lkGl_spec hgl
  obtain rfl : L = L' := Option.some.inj (hlk.symm.trans hL')
  obtain ⟨M, hcons, hnone, hall⟩ := hok
  generalize hgws : (Cf.H.sig.gw.map fun x ↦ (r.img.read (x.1.addrW (vw σ))).getD 0) ++ [M] = gws
  have hag : ∀ v : V, v.idx < GB → CoreMode.setG σ gws v = σ v := fun v hv ↦ CoreMode.setG_eq hv
  have hgwR : CoreMode.GwR r.img Cf.H.sig (CoreMode.setG σ gws) := by
    rw [← hgws]
    exact CoreMode.gwR_setG_app (by rw [hgh]; rfl) hix hlt
  -- the last ghost word, the word the link names
  have hM : vw (CoreMode.setG σ gws) (GB + Cf.H.sig.gw.length) = M := by
    have hO := CoreMode.ownG_setG (G := Cf.H.sig) (σ := σ) (gw := gws)
      (by rw [← hgws, List.length_append, List.length_map, hgh]; rfl)
    have h2 := congrArg (·[Cf.H.sig.gw.length]?) hO
    simp only [ownG, List.getElem?_map,
      List.getElem?_range (show Cf.H.sig.gw.length < Cf.H.sig.ghosts by omega),
          Option.map_some] at h2
    have hlast : gws[Cf.H.sig.gw.length]? = some M := by
      rw [← hgws, List.getElem?_append_right (by simp), List.length_map, Nat.sub_self,
          List.getElem?_cons_zero]
    rw [hlast] at h2
    exact Option.some.inj h2
  have hB' : CoreMode.HonB r.img Cf fp (CoreMode.setG σ gws) := CoreMode.honB_setG hB hng
  have hW : walk (CoreMode.setG σ gws) Cf.fn.body = walk σ Cf.fn.body := walk_setG hng σ gws
  refine ⟨CoreMode.setG σ gws, hB', fun hxw ↦ ?_, (fun d b k h ↦ by rw [hgle] at h; cases h), hgwR,
    hsem _ hag hB'.semV, ?_⟩
  · refine hres hxw _ (fun m hm ↦ hag (.n m) hm) (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      (hgwF _ hag hgwR) (fun x hx ↦ ?_) fun x hx ↦ ?_
    · cases x <;> simp [CoreMode.mlSub, hmk] at hx
    · cases x <;> simp [CoreMode.stSub, hsk] at hx
    · rw [CoreMode.cmSub_none hck] at hx; cases hx
    · rw [CoreMode.vgSub_none hvk] at hx; cases hx
    · simp only [CoreMode.lkSub, hlf, Option.any_some, Bool.and_eq_true] at hx
      exact (hall _ hag).1 _ (Nat.le_add_right _ _) hM x hx.2
  · refine lkF_of hsm hcons hnone (fun q hq hb ↦ .inr ⟨L, hlk, hxp q hq hb⟩) (fun L1 hL1 ↦ ?_)
      fun hself ↦ (hall _ hag).2 hW hB' hself
    obtain rfl : L = L1 := Option.some.inj (hlk.symm.trans hL1)
    exact ⟨hLlt, hpreR, hgh, hM⟩

end

end LeanVM.Guest.EndExec
