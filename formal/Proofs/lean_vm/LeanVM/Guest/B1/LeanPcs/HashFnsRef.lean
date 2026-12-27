/-
  LeanVM.Guest.B1.LeanPcs.HashFnsRef

  `lean_pcs_shake`: its reference function and what it means.
-/

module

public import LeanVM.Guest.B1.LeanPcs.AbsorbRef
public import LeanVM.Guest.B1.LeanPcs.TailRef
import LeanVM.Core.Value.Bits
import Mathlib.Data.List.GetD

/-!
# A hash of message cells: the pairs, then the tail

`lean_pcs_shake(msg, pairs_g, sel, pad)` absorbs the pairs of whole blocks (`lean_pcs_absorb`), range checks
`sel` and runs the tail `sel` on the record and the cells `lean_pcs_absorb` returned, by a `match` of
calls.

* `shRef`: the function read line by line, its callees' relations a parameter.
* `HashM`: its meaning on the callees' relations (`shRef_sem`): the pairs' call, the range check's
  reads, and the tail `s` at `sel = g^s`, which returns three words.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Guest.Ref
open LeanVM.Guest.B1.Digest LeanVM.Core.Value
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

variable {rd : Reader}

/-- The names of `lean_pcs_shake`. -/
inductive HashName where
  | msg | pg | sel | pad | st | blk | y | t1 | t2 | d0 | d1 | d2
  deriving DecidableEq

instance : Coded HashName where
  code
    | .msg => 0
    | .pg => 1
    | .sel => 2
    | .pad => 3
    | .st => 4
    | .blk => 5
    | .y => 6
    | .t1 => 7
    | .t2 => 8
    | .d0 => 9
    | .d1 => 10
    | .d2 => 11

/-- The tails' calls, one an arm, on the record, the cells after the pairs and the pad. -/
def tailArms (tails : List FnId) (R : FnId → Reader → List E → List E → Prop) :
    List (List (Cmd HashName)) :=
  tails.map fun f => [.call f (R f) [.v .st, .v .blk, .v .pad] [.v .d0, .v .d1, .v .d2]]

/-- The pairs' call, then the range check of `sel`. -/
def hashHead (absorb : FnId) (R : FnId → Reader → List E → List E → Prop) : List (Cmd HashName) :=
  [.call absorb (R absorb) [.v .msg, .v .pg] [.v .st, .v .blk],
    .range (.v .sel) (.v .y) (.v .t1) (.v .t2) (.const (word (2 ^ (leanPcsTails - 1)) 0))]

/-- **`lean_pcs_shake(msg, pairs_g, sel, pad)`**, its callees' relations `R`. -/
def shRef (absorb : FnId) (tails : List FnId) (R : FnId → Reader → List E → List E → Prop) :
    Func HashName where
  params := [.msg, .pg, .sel, .pad]
  body := hashHead absorb R ++ [.match_ (.v .sel) (tailArms tails R)]
  rets := [.v .d0, .v .d1, .v .d2]

/-- The words the range check of a tail's `sel` reads. -/
def TailRange (rd : Reader) (sel : E) : Prop :=
  ∃ y t1 t2, LoadHolds rd sel 0 t1 ∧ word (2 ^ (leanPcsTails - 1)) 0 = sel * y ∧ LoadHolds rd y 0 t2

/-- **`lean_pcs_shake`'s meaning**, on its callees' relations `R`: the pairs' call returns a record and
the cells after the pairs, the range check reads its words, and the tail `s`, `sel = g^s`, on the
record, the cells and the pad returns the three words. -/
def HashM (absorb : FnId) (tails : List FnId) (R : FnId → List E → List E → Prop) (rd : Reader)
    (msg pg sel pad : E) (rets : List E) : Prop :=
  rets.length = 3 ∧ ∃ st blk, R absorb [msg, pg] [st, blk] ∧ TailRange rd sel ∧
    ∃ s, ∃ h : s < tails.length, sel = gen ^ s ∧ R tails[s] [st, blk, pad] rets

theorem tailArms_iff (ρ : HashName → E) (tails : List FnId)
    (R : FnId → Reader → List E → List E → Prop) (w : E) :
    Cmd.SatArms rd ρ w 0 (tailArms tails R) ↔
      ∃ s, ∃ h : s < tails.length, w = gen ^ s ∧
        R tails[s] rd [ρ .st, ρ .blk, ρ .pad] [ρ .d0, ρ .d1, ρ .d2] := by
  rw [Cmd.satArms_iff]
  simp only [tailArms, List.length_map, List.getElem_map, Cmd.satList_cons, Cmd.satList_nil,
    and_true, Cmd.Sat, List.map_cons, List.map_nil, Tm.eval, Nat.zero_add, gen_pow_eq_ofK]

theorem hashHead_iff (ρ : HashName → E) (absorb : FnId)
    (R : FnId → Reader → List E → List E → Prop) :
    Cmd.SatList rd ρ (hashHead absorb R) ↔
      R absorb rd [ρ .msg, ρ .pg] [ρ .st, ρ .blk] ∧ LoadHolds rd (ρ .sel) 0 (ρ .t1) ∧
        word (2 ^ (leanPcsTails - 1)) 0 = ρ .sel * ρ .y ∧ LoadHolds rd (ρ .y) 0 (ρ .t2) := by
  simp only [hashHead, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, List.map_cons,
    List.map_nil, Tm.eval]

/-- The honest valuation of the names. -/
def hashVal (msg pg sel pad st blk y t1 t2 d0 d1 d2 : E) : HashName → E
  | .msg => msg
  | .pg => pg
  | .sel => sel
  | .pad => pad
  | .st => st
  | .blk => blk
  | .y => y
  | .t1 => t1
  | .t2 => t2
  | .d0 => d0
  | .d1 => d1
  | .d2 => d2

/-- **`shRef`'s relation is `HashM`.** -/
theorem shRef_sem (absorb : FnId) (tails : List FnId)
    (R : FnId → Reader → List E → List E → Prop) (msg pg sel pad : E) (rets : List E) :
    (shRef absorb tails R).Sem rd [msg, pg, sel, pad] rets ↔
      HashM absorb tails (fun f => R f rd) rd msg pg sel pad rets := by
  constructor
  · rintro ⟨ρ, hp, hb, rfl⟩
    simp only [shRef, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
    rw [shRef, Cmd.satList_append, hashHead_iff, Cmd.satList_cons, Cmd.Sat, tailArms_iff] at hb
    obtain ⟨⟨hab, h1, h2, h3⟩, ⟨s, hs, hsel, ht⟩, -⟩ := hb
    exact ⟨rfl, _, _, hab, ⟨_, _, _, h1, h2, h3⟩, s, hs, hsel, ht⟩
  · rintro ⟨hl, st, blk, hab, ⟨y, t1, t2, h1, h2, h3⟩, s, hs, hsel, ht⟩
    obtain ⟨d0, d1, d2, rfl⟩ := List.length_eq_three.mp hl
    refine ⟨hashVal msg pg sel pad st blk y t1 t2 d0 d1 d2, rfl, ?_, rfl⟩
    rw [shRef, Cmd.satList_append, hashHead_iff, Cmd.satList_cons, Cmd.Sat, tailArms_iff]
    exact ⟨⟨hab, h1, h2, h3⟩, ⟨s, hs, hsel, ht⟩, trivial⟩

/-- The pairs' call and the tails' name their callees' relations. -/
theorem hash_callsOk {C : CallRel} {R : FnId → Reader → List E → List E → Prop}
    (hR : ∀ f args rets, C f args rets ↔ R f rd args rets) (absorb : FnId) (tails : List FnId) :
    Cmd.CallsOk C rd (hashHead absorb R ++ [.match_ (.v .sel) (tailArms tails R)]) := by
  refine (Cmd.callsOk_append _ _).mpr ⟨⟨hR absorb, trivial, trivial⟩, ?_, trivial⟩
  show Cmd.CallsOkArms C rd (tailArms tails R)
  unfold tailArms
  induction tails with
  | nil => trivial
  | cons f fs ih => exact ⟨⟨hR f, trivial⟩, ih⟩

end
end LeanVM.Guest.B1.LeanPcs
