/-
  LeanVM.Guest.CoreMode.Fam.RefAll

  What every family's proof over the honest instances uses: frames have a word, the root instance is
  `main`'s, and a fact carried down from the root to every honest instance.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefDefs
public import LeanVM.Guest.CoreMode.Fam.Down
import LeanVM.Guest.Memory.HonestX
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B2C.Cells
import Mathlib.Tactic.NormNum

/-!
# Carried down from the root

`Res.fs_pos`: every frame has a word. `root_main`: the honest tree's root instance is `main`'s.
`insts_all`: a fact each instance passes to its callees (`Res.KidStep`) and that `main`'s instance has
holds at every honest instance (`Res.insts_down` from the root). `kid_fn`, `params_get`: a callee's parameter words, the
call's arguments'.
-/

namespace LeanVM.Guest.Res

open LeanVM.Guest

public section

theorem fs_pos (f : FnId) : 1 ≤ B2C.fs f := le_trans (by norm_num) (B2C.two_le_fs f)

end

end LeanVM.Guest.Res

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

public section

variable {r : Ref}

/-- **The root's instance is `main`'s.** -/
theorem root_main (hr : r.Ok) {J : Inst} {rest : List Inst}
    (he : r.T.insts B2C.fs coreProgram.loop B2C.H (0, r.T.block B2C.fs coreProgram.loop) r.hdr = J :: rest)
    {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} (hJt : J.t = .node f σ bufs kids) : f = fn_idx% «main» := by
  obtain ⟨J', rest', he', ht, -⟩ := head_insts (fs := B2C.fs) (lp := coreProgram.loop) (H := B2C.H) r.T
    (0, r.T.block B2C.fs coreProgram.loop) r.hdr
  rw [he'] at he
  obtain ⟨rfl, -⟩ := List.cons.inj he
  have hn := hr.name
  rw [← ht, hJt] at hn
  simpa only [Tree.name] using hn

/-- **A fact carried down to every honest instance**: passed from each instance to its callees, and had by
an instance of `main`. -/
theorem insts_all (hr : r.Ok) {Q : Inst → Prop}
    (hs : Res.KidStep coreProgram r.rd0 B2C.H (honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) Q)
    (hroot : ∀ J, (∀ f σ bufs kids, J.t = .node f σ bufs kids → f = fn_idx% «main») → Q J) :
    ∀ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, Q J := by
  obtain ⟨rd, hH, hXh⟩ := hr.honest
  have hv := Covers.valid hH.toHonest hXh.covers
  exact Res.insts_down hs r.T _ r.hdr (Tree.Valid.toFree _ hv) (fun J h ↦ h) fun J rest he ↦
    hroot J fun _ _ _ _ hJt ↦ root_main hr he hJt

/-- **An honest instance is valid on the table reader**, as the reference tree is (`Ref.Ok.validT`). -/
theorem Ref.Ok.instValidT (hr : r.Ok) {I : Inst} (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T)
    {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node f σ bufs kids) :
    ∃ args rets, (Memory.Tree.node f σ bufs kids).Valid coreProgram r.rdT args rets := by
  rcases insts_good r.T _ r.hdr hr.validT I hI with ⟨args, rets, hval⟩ | ⟨_, _, hph⟩
  · rw [ht] at hval; exact ⟨args, rets, hval⟩
  · rw [ht] at hph; cases hph

/-- **A fact carried down to every honest instance on the table reader** (`insts_all` on `Ref.rdT`). -/
theorem Ref.Ok.instsAllT (hr : r.Ok) {Q : Inst → Prop}
    (hs : Res.KidStep coreProgram r.rdT B2C.H (honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) Q)
    (hroot : ∀ J, (∀ f σ bufs kids, J.t = .node f σ bufs kids → f = fn_idx% «main») → Q J) :
    ∀ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, Q J :=
  Res.insts_down hs r.T _ r.hdr hr.validT (fun _ h ↦ h) fun J _ he ↦
    hroot J fun _ _ _ _ hJt ↦ root_main hr he hJt

/-- **A callee's frame, at a call entered**: its parameters are the call's argument words. -/
theorem kid_fn {P : Core.Program} {rd : Reader} {c : Call} {σI : Val} {J : Inst} {g : FnId} {σ : Val}
    {bufs : List ℕ} {kids : List Tree} (hJt : J.t = .node g σ bufs kids)
    (hval : c.taken = true → J.t.Valid P rd (c.args.map σI) (c.rets.map σI))
    (hph : c.taken = false → ∃ g σ', J.t = .phantom g σ') :
    ∃ fn, P.find? g = some fn ∧ fn.params.map σ = c.args.map σI := by
  have hct : c.taken = true := by
    cases h : c.taken
    · obtain ⟨g', σ', h'⟩ := hph h
      rw [hJt] at h'; cases h'
    · rfl
  have hJv := hval hct
  rw [hJt] at hJv
  obtain ⟨fn, hfn, hpar, -⟩ := hJv
  exact ⟨fn, hfn, hpar⟩

/-- **A callee's parameter word**: from its parameters `v_0 .. v_(n-1)` matched to a call's argument words. -/
theorem params_get {σ : Val} {n : ℕ} {l : List E} (h : ((List.range n).map V.n).map σ = l) {k : ℕ} (hk : k < n)
    {x : E} (hx : l[k]? = some x) : σ (.n k) = x := by
  have := congrArg (·[k]?) h
  simpa [List.getElem?_map, List.getElem?_range hk, hx] using this

end

end LeanVM.Guest.EndExec
