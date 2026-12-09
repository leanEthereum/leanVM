/-
  LeanVM.Guest.Memory.RetokAffine

  A program uses its token values affinely: along each path every token value is consumed at most once, and a
  linked `KECCAK` continues a token value defined before it.
-/

module

public import LeanVM.Guest.Memory.Retok

/-!
# Affine token use

`evUses tkf D e`: the token values the event `e` consumes, those `D` defined before it: a linked `KECCAK`'s token,
a token copy's source, a call's or a skip's token arguments, a token load's value when it stores it. `PathAff`:
along a path, a linked `KECCAK`'s token is defined before it, and the values consumed, the returned token values
with them, are distinct. `TokAffine P tk`: every path of every function of `P` is affine.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

/-- **The token values an event consumes**, those `D` defined before it: a linked `KECCAK`'s token, a token copy's
source, a call's or a skip's token arguments, a token load's value it stores. -/
def evUses (tkf : V → Bool) (D : List V) : Ev → List V
  | .atom (.keccak _ tok _ _ fl) => if fl.linked = true then [tok] else []
  | .atom (.copy d x) => if tkf d = true then [x] else []
  | .atom (.load d _ _) => if tkf d = true ∧ d ∈ D then [d] else []
  | .call _ args _ => args.filter tkf
  | .skip _ args => args.filter tkf
  | _ => []

/-- **An affine path** from the consumed tokens `U` and the defined `D`: a linked `KECCAK`'s token defined before it,
and the tokens consumed, the returned ones last, distinct. -/
def PathAff (tkf : V → Bool) : List V → List V → List Ev → List V → Prop
  | U, _, [], vs => (U ++ vs.filter tkf).Nodup
  | U, D, e :: es, vs =>
      (∀ msgs tok outs imm fl, e = .atom (.keccak msgs tok outs imm fl) → fl.linked = true → tok ∈ D) ∧
        PathAff tkf (U ++ evUses tkf D e) (D ++ evDefs tkf D e) es vs

/-- **A program using its tokens affinely**: every path of every function, from its token parameters. -/
def TokAffine (P : Core.Program) (tk : FnId → V → Bool) : Prop :=
  ∀ fn ∈ P, ∀ σ es vs, walk σ fn.body = .ret es vs → PathAff (tk fn.id) [] (fn.params.filter (tk fn.id)) es vs

theorem PathAff.nodup {tkf : V → Bool} : ∀ {U D : List V} {es : List Ev} {vs : List V}, PathAff tkf U D es vs →
    U.Nodup
  | _, _, [], _, h => (List.nodup_append.mp h).1
  | _, _, _ :: _, _, h => (List.nodup_append.mp h.2.nodup).1

end

end LeanVM.Guest.Memory
