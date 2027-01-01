/-
  LeanVM.Guest.B1.Digest.ChildDigestRef

  `child_claim_list_digest`'s reference function.
-/

module

public import LeanVM.Guest.B1.Digest.Chain
public import LeanVM.Guest.B1.Digest.ClaimSpecs
public import LeanVM.Guest.Ref.Link

/-!
# `child_claim_list_digest(entries, base, limit_g, n_g)`, from its source

`ccdRef` is `child_claim_list_digest` of `LeanVM/Guest/Program/` read line by line
(`LeanVM.Guest.Ref.Lang`): at `n_g = 1` one `KECCAK` of the empty message; else `list_split`, the
hint `child_mono`, and at `child_mono = g` the gap walk (`child_claim_list_mono`), else the walk by
hinted indices (`child_claim_list_any`), the digest the walk's. Every call is the program's
relation.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref

@[expose] public section

/-- The names of `child_claim_list_digest`. Branch `br`: `0` the gap walk, `1` the hinted indices. -/
inductive CcdName where
  | e | base | lim | ng | b | g | r | mono | d0 | d1
  | res (br j : ℕ)
  /-- Cell `j` of the empty message's blocks' states. -/
  | run (j : ℕ)
  /-- The halves of the cells two blocks share: cell `j` of them `half (2 j)` and `half (2 j + 1)`. -/
  | half (j : ℕ)
  deriving DecidableEq

instance : Coded CcdName where
  code
    | .e => 0
    | .base => 1
    | .lim => 2
    | .ng => 3
    | .b => 4
    | .g => 5
    | .r => 6
    | .mono => 7
    | .d0 => 8
    | .d1 => 9
    | .res br j => 4 * j + 10 + br
    | .run j => 4 * j + 12
    | .half j => 4 * j + 13

/-- The walk `f` in branch `br`, its digest returned. -/
def ccdWalk (br : ℕ) (f : FnId) : List (Cmd CcdName) :=
  [.call f (fun rd => coreProgram.Rel rd f) [.v .e, .v .base, .v .lim, .v .b, .v .g, .v .r]
      [.v (.res br 0), .v (.res br 1)],
    .eq (.v .d0) (.v (.res br 0)), .eq (.v .d1) (.v (.res br 1))]

/-- **`child_claim_list_digest(entries, base, limit_g, n_g)`.** -/
def ccdRef : Func CcdName where
  params := [.e, .base, .lim, .ng]
  body := [.ifNz (.add (.v .ng) (.const (word 1 0)))
      (sponge (fun j => .v (.run j)) (fun j => .v (.half j)) [] 0 [.v .d0, .v .d1])
      [.call fn_idx% «list_split» (fun rd => coreProgram.Rel rd fn_idx% «list_split») [.v .ng]
          [.v .b, .v .g, .v .r],
        .ifNz (.add (.v .mono) (.const (word 2 0))) (ccdWalk 0 fn_idx% «child_claim_list_mono»)
          (ccdWalk 1 fn_idx% «child_claim_list_any»)]]
  rets := [.v .d0, .v .d1]

theorem ccdWalk_fwd {rd : Reader} {ρ : CcdName → E} {br : ℕ} {f : FnId}
    (h : Cmd.SatList rd ρ (ccdWalk br f)) :
    coreProgram.Rel rd f [ρ .e, ρ .base, ρ .lim, ρ .b, ρ .g, ρ .r] [ρ .d0, ρ .d1] := by
  simp only [ccdWalk, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval, List.map_cons,
    List.map_nil] at h
  obtain ⟨hc, h0, h1⟩ := h
  rw [h0, h1]; exact hc

end
end LeanVM.Guest.B1.Digest
