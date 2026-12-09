/-
  LeanVM.Guest.B1.Whir.OsRunK

  The honest data's sponges at the levels' positions and the closing rounds.
-/

module

public import LeanVM.Guest.B1.Place.OsProtoSpec
public import LeanVM.Guest.B1.Place.LpKSpec

/-!
# The positions' and closing rounds' sponges

`OsRunK H`: on the honest data `H`, a non-final level's positions start from its commitment's permutation and the
final level's from the state its message leaves; each level's positions end at its `λ` state (at the final level the
closing rounds' start); the closing rounds' words one pair a round.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **The honest data's sponges at the positions and the closing rounds.** -/
structure OsRunK {c : OsCfg} {args : List E} {cur tabs : E} {xs : List E} {tgt inn res : E} {pt pt1 : List E}
    (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) : Prop where
  commit : ∀ l < c.yrLevel,
    (H.D l).S = (⟨(H.sp l).P, [((H.sp l).y0, dsObserve), ((H.sp l).nq, dsPowNonce)]⟩ : Fs).perm
  fin : (H.D c.yrLevel).S = osMsgOutA c H.A0 H.sp (H.msg c.yrLevel) c.yrLevel
  lam : ∀ l < c.levels.length, (H.sp l).Q = lpR (H.D l).S ((osLvA c l).squeezes - 1)
  tw_len : H.tw.length = c.yrLog

end
end LeanVM.Guest.B1.Whir
