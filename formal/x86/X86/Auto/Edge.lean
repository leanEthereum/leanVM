module

public import X86.Auto.Lin
public import X86.Cfg.Sim2HeapCall

/-!
# Edges modulo affine forms

A leaf's register holds the value a target cut names when the two have one affine form (`linEq`). `relin tg S`
rewrites each register of `tg` that `S` holds in another form to the target's term, and keeps `Match`
(`relin_match`). `relinE σ0 A B S` is the target cut's registers, rewritten into the source's environment by the
edge's substitution; an edge is then the existing check `edgeOk2H` on `relinE σ0 A B S`, so a template survives
operand order, strength reduction and `lea` versus `add`.
-/

namespace X86.Auto

open X86.Sym X86.Cfg

@[expose] public section

/-- Each register `(r, e)` of `tg` whose value in `S` has `e`'s form, given `e`. -/
def relin (tg : List (Reg64 × Sym)) (S : SState) : SState :=
  tg.foldl (fun S p => match S.reg p.1 with
    | some v => if linEq v p.2 then S.setReg p.1 (some p.2) else S
    | none => S) S

theorem relin_match [Labels] {env : Env} {m : MachineData} :
    ∀ (tg : List (Reg64 × Sym)) {S : SState}, Match env S m → Match env (relin tg S) m
  | [], _, hm => hm
  | p :: tg, S, hm => by
    unfold relin
    rw [List.foldl_cons]
    refine relin_match tg ?_
    split
    · rename_i v hv
      split
      · rename_i he
        exact hm.withReg ((hm.regs p.1 v hv).trans (linEq_eval env he))
      · exact hm
    · exact hm

/-- The target cut's registers in the source's environment, by the edge's substitution. -/
def relinTg (σ0 : List (Nat × Sym)) (A B : Cut) (S : SState) : List (Reg64 × Sym) :=
  B.regs.filterMap fun p => (tsub (infer σ0 [] A B S) [] A B p.2).map (p.1, ·)

/-- **A leaf, its registers in the target's forms.** -/
def relinE (σ0 : List (Nat × Sym)) (A B : Cut) (S : SState) : SState := relin (relinTg σ0 A B S) S

theorem relinE_match [Labels] {env : Env} {m : MachineData} (σ0 : List (Nat × Sym)) (A B : Cut) {S : SState}
    (hm : Match env S m) : Match env (relinE σ0 A B S) m :=
  relin_match _ hm

end

end X86.Auto
