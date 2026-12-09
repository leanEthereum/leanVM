/-
  LeanVM.Guest.B1.VerifySub.H.Slots

  `verify_sub`'s three callees whose completeness their owners state, on an honest child:
  `verify_tables`, `open_stacked`'s arm of the stack log and `check_opening_terminal`.
-/

module

public import LeanVM.Guest.B1.VerifySub.H.Sig
public import LeanVM.Guest.B1.Tables.VtC.AMain
public import LeanVM.Guest.B1.Terminal.TermKids
public import LeanVM.Guest.B1.Place.OsSpec
public import LeanVM.Guest.B1.Whir.Split
public import LeanVM.Guest.B1.VerifySub.H.Lin

/-!
# The slots

`ChildSegs.honQ bs sqE tk`: the slots of `VsKidSlots` on an honest child, its own buffers' first
words `bs` (`vb bs i`, `vsAllocVars`' order), the exponent tables at `sqE`, the tokens it makes
`tk`:

- `verify_tables` at its bases `vtB` (the GKR's leaves where `verify_bus_gkr` returned them,
  `leavesB`), returning `VtHonest.retsH`;
- `open_stacked`'s arm of the stack log on the opening's stream words and the exponent tables, its
  token `tk 5`, returning `OsOut`;
- `check_opening_terminal`, entered when `certify_placement` and `open_stacked` returned what their
  `Out`s say (`termOk`), at the bases those results give (`termB`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c) (bs : List ℕ)

/-- `certify_placement`'s result among the results before. -/
def cpRes (pv : List (List E × Main.Layout)) : List E × Main.Layout := pv.getD 3 ([], [])

/-- `open_stacked`'s result among the results before. -/
def osRes (pv : List (List E × Main.Layout)) : List E × Main.Layout := pv.getD 13 ([], [])

open Classical in
/-- Where `verify_bus_gkr` returned the GKR leaves (`VbgOut`). -/
noncomputable def leavesB (pv : List (List E × Main.Layout)) : ℕ :=
  if h : ∃ b, (gkRes pv).1.getD 2 0 = ptr b ∧ (b, S.rG.2.2) ∈ (gkRes pv).2 then
    Classical.choose h else 0

/-- `verify_tables`' bases: its token `verify_bus_gkr`'s, the stream's cursor past the GKR, the own
buffers, the exponent tables, the GKR's leaves. -/
noncomputable def vtB (sqE : ℕ) (pv : List (List E × Main.Layout)) : Tables.VtBases :=
  ⟨(gkRes pv).1.getD 0 0, S.cT bs, vb bs 5, vb bs 3, vb bs 2, sqE, vb bs 8, vb bs 0, vb bs 9,
    vb bs 10, S.leavesB pv, vb bs 11, vb bs 1, 0⟩

/-- The terminal is entered on what `certify_placement` and `open_stacked` return. -/
def termOk (pv : List (List E × Main.Layout)) : Prop :=
  Tables.cpOut S.logMem S.hs (cpRes pv).1 (cpRes pv).2 ∧ OsOut S.μs S.w (osRes pv).1 (osRes pv).2

/-- The bases the terminal reads `certify_placement`'s and `open_stacked`'s buffers at: the
offsets' buffer, the two point buffers, as those callees return them. -/
def termBs (pv : List (List E × Main.Layout)) : ℕ × ℕ × ℕ :=
  (((cpRes pv).2.getD 4 (0, [])).1, ((osRes pv).2.getD 0 (0, [])).1,
    ((osRes pv).2.getD 1 (0, [])).1)

/-- The terminal's bases. -/
def termB (sqE : ℕ) (pv : List (List E × Main.Layout)) : TermBases :=
  ⟨sqE, vb bs 5, vb bs 9, vb bs 4, (termBs pv).1, vb bs 12, vb bs 17, (termBs pv).2.1,
    (termBs pv).2.2, vb bs 6⟩

/-- The terminal's own words: `zeta`, `chi`, `kappa_base`, the exponent tables, `z_vals`,
`c_table`, `ood_z`. -/
noncomputable def termLin (sqE : ℕ) : Main.Layout :=
  [(vb bs 5, S.rG.2.1), (vb bs 9, S.H.chiW), (vb bs 4, 1 :: gen ^ S.logMem :: S.hs.map (gen ^ ·)),
    (sqE, expTabAllWords), (vb bs 12, S.kc.2.1), (vb bs 17, S.ctab), (vb bs 6, S.oodZ)]

/-- **The slots on an honest child.** -/
noncomputable def honQ (sqE : ℕ) (tk : ℕ → E) : VsKidSlots where
  vt := fun pv ↦ ⟨fn_idx% «verify_tables», true, S.H.args (S.vtB bs sqE pv),
    S.H.linL (S.vtB bs sqE pv), Returns (S.H.retsH (S.vtB bs sqE pv))⟩
  os := fun _ ↦ ⟨Whir.openName S.μs, true,
    [Whir.rateSel S.rate, tk 5, S.target, (digestHalves S.root).1, (digestHalves S.root).2,
      gen ^ Tables.stackTotal S.kappas, ptr (S.cW bs), ptr sqE * gen ^ winTabAt, ptr sqE],
    [(S.cW bs, S.xsW), (sqE, expTabAllWords)], OsOut S.μs S.w⟩
  term := fun pv ↦
    open Classical in
    ⟨fn_idx% «check_opening_terminal», decide (S.termOk pv),
      termArgs (termB bs sqE pv) S.H.rm (gen ^ S.d) (gen ^ S.nT) (gen ^ S.logMem) (gen ^ S.τ) S.lam
        S.w.inner S.w.residual S.w.target (gen ^ max 16 (log2Ceil (Tables.stackTotal S.kappas))),
      if S.termOk pv then (cpRes pv).2 ++ (osRes pv).2 ++ S.termLin bs sqE else [],
      Returns []⟩

end ChildSegs

end
end LeanVM.Guest.B1.VerifySub
