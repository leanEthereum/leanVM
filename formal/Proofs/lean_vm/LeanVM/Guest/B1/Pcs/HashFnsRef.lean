/-
  LeanVM.Guest.B1.Pcs.HashFnsRef

  `pcs_keccak` and `pcs_shake`: their reference functions and what they mean.
-/

module

public import LeanVM.Guest.B1.Pcs.AbsorbRef
public import LeanVM.Guest.B1.Pcs.TailRef
import LeanVM.Core.Value.Bits
import Mathlib.Data.List.GetD

/-!
# A hash of message cells: the pairs, then the tail

`pcs_keccak(msg, pairs_g, sel, pad0, pad1)` and `pcs_shake(msg, pairs_g, sel, pad)` absorb the
pairs of whole blocks (`pcs_absorb`), range check `sel` and run the tail `sel` on the record and
the cells `pcs_absorb` returned, by a `match` of calls.

* `khRef`, `shRef`: the two functions read line by line, their callees' relations a parameter.
* `HashM`: their meaning on the callees' relations (`khRef_sem`, `shRef_sem`): the pairs' call, the
  range check's reads, and the tail `s` at `sel = g^s`, which returns three words.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Guest.Ref LeanVM.Guest.Memory
open LeanVM.Guest.B1.Digest LeanVM.Core.Value
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

variable {rd : Reader}

/-- The names of `pcs_keccak` and `pcs_shake`. -/
inductive KhName where
  | msg | pg | sel | pad0 | pad1 | st | blk | y | t1 | t2 | d0 | d1 | d2
  deriving DecidableEq

instance : Coded KhName where
  code
    | .msg => 0
    | .pg => 1
    | .sel => 2
    | .pad0 => 3
    | .pad1 => 4
    | .st => 5
    | .blk => 6
    | .y => 7
    | .t1 => 8
    | .t2 => 9
    | .d0 => 10
    | .d1 => 11
    | .d2 => 12

/-- The tails' calls, one an arm, on the arguments `args`. -/
def tailArms (tails : List FnId) (R : FnId → Reader → List E → List E → Prop)
    (args : List (Tm KhName)) : List (List (Cmd KhName)) :=
  tails.map fun f => [.call f (R f) args [.v .d0, .v .d1, .v .d2]]

/-- The pairs' call, then the range check of `sel`. -/
def hashHead (absorb : FnId) (R : FnId → Reader → List E → List E → Prop) : List (Cmd KhName) :=
  [.call absorb (R absorb) [.v .msg, .v .pg] [.v .st, .v .blk],
    .range (.v .sel) (.v .y) (.v .t1) (.v .t2) (.const (word (2 ^ (pcsTails - 1)) 0))]

/-- **`pcs_keccak(msg, pairs_g, sel, pad0, pad1)`**, its callees' relations `R`. -/
def khRef (absorb : FnId) (tails : List FnId) (R : FnId → Reader → List E → List E → Prop) :
    Func KhName where
  params := [.msg, .pg, .sel, .pad0, .pad1]
  body := hashHead absorb R ++
    [.match_ (.v .sel) (tailArms tails R [.v .st, .v .blk, .v .pad0, .v .pad1])]
  rets := [.v .d0, .v .d1, .v .d2]

/-- **`pcs_shake(msg, pairs_g, sel, pad)`**, its callees' relations `R`. -/
def shRef (absorb : FnId) (tails : List FnId) (R : FnId → Reader → List E → List E → Prop) :
    Func KhName where
  params := [.msg, .pg, .sel, .pad0]
  body := hashHead absorb R ++ [.match_ (.v .sel) (tailArms tails R [.v .st, .v .blk, .v .pad0])]
  rets := [.v .d0, .v .d1, .v .d2]

/-- The words the range check of a tail's `sel` reads. -/
def TailRange (rd : Reader) (sel : E) : Prop :=
  ∃ y t1 t2, LoadHolds rd sel 0 t1 ∧ word (2 ^ (pcsTails - 1)) 0 = sel * y ∧ LoadHolds rd y 0 t2

/-- **`pcs_keccak`'s and `pcs_shake`'s meaning**, on their callees' relations `R`: the pairs' call
returns a record and the cells after the pairs, the range check reads its words, and the tail `s`,
`sel = g^s`, on the record, the cells and the pads returns the three words. -/
def HashM (absorb : FnId) (tails : List FnId) (R : FnId → List E → List E → Prop) (rd : Reader)
    (msg pg sel : E) (pads rets : List E) : Prop :=
  rets.length = 3 ∧ ∃ st blk, R absorb [msg, pg] [st, blk] ∧ TailRange rd sel ∧
    ∃ s, ∃ h : s < tails.length, sel = gen ^ s ∧ R tails[s] (st :: blk :: pads) rets

theorem tailArms_iff (ρ : KhName → E) (tails : List FnId)
    (R : FnId → Reader → List E → List E → Prop) (args : List (Tm KhName)) (w : E) :
    Cmd.SatArms rd ρ w 0 (tailArms tails R args) ↔
      ∃ s, ∃ h : s < tails.length, w = gen ^ s ∧
        R tails[s] rd (args.map (Tm.eval ρ)) [ρ .d0, ρ .d1, ρ .d2] := by
  rw [Cmd.satArms_iff]
  simp only [tailArms, List.length_map, List.getElem_map, Cmd.satList_cons, Cmd.satList_nil,
    and_true, Cmd.Sat, List.map_cons, List.map_nil, Tm.eval, Nat.zero_add, gen_pow_eq_ofK]

theorem hashHead_iff (ρ : KhName → E) (absorb : FnId)
    (R : FnId → Reader → List E → List E → Prop) :
    Cmd.SatList rd ρ (hashHead absorb R) ↔
      R absorb rd [ρ .msg, ρ .pg] [ρ .st, ρ .blk] ∧ LoadHolds rd (ρ .sel) 0 (ρ .t1) ∧
        word (2 ^ (pcsTails - 1)) 0 = ρ .sel * ρ .y ∧ LoadHolds rd (ρ .y) 0 (ρ .t2) := by
  simp only [hashHead, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, List.map_cons,
    List.map_nil, Tm.eval]

/-- The honest valuation of the names. -/
def khVal (msg pg sel pad0 pad1 st blk y t1 t2 d0 d1 d2 : E) : KhName → E
  | .msg => msg
  | .pg => pg
  | .sel => sel
  | .pad0 => pad0
  | .pad1 => pad1
  | .st => st
  | .blk => blk
  | .y => y
  | .t1 => t1
  | .t2 => t2
  | .d0 => d0
  | .d1 => d1
  | .d2 => d2

/-- **`khRef`'s relation is `HashM`** on the two pads. -/
theorem khRef_sem (absorb : FnId) (tails : List FnId)
    (R : FnId → Reader → List E → List E → Prop) (msg pg sel pad0 pad1 : E) (rets : List E) :
    (khRef absorb tails R).Sem rd [msg, pg, sel, pad0, pad1] rets ↔
      HashM absorb tails (fun f => R f rd) rd msg pg sel [pad0, pad1] rets := by
  constructor
  · rintro ⟨ρ, hp, hb, rfl⟩
    simp only [khRef, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hp
    rw [khRef, Cmd.satList_append, hashHead_iff, Cmd.satList_cons, Cmd.Sat, tailArms_iff] at hb
    obtain ⟨⟨hab, h1, h2, h3⟩, ⟨s, hs, hsel, ht⟩, -⟩ := hb
    exact ⟨rfl, _, _, hab, ⟨_, _, _, h1, h2, h3⟩, s, hs, hsel, ht⟩
  · rintro ⟨hl, st, blk, hab, ⟨y, t1, t2, h1, h2, h3⟩, s, hs, hsel, ht⟩
    obtain ⟨d0, d1, d2, rfl⟩ := List.length_eq_three.mp hl
    refine ⟨khVal msg pg sel pad0 pad1 st blk y t1 t2 d0 d1 d2, rfl, ?_, rfl⟩
    rw [khRef, Cmd.satList_append, hashHead_iff, Cmd.satList_cons, Cmd.Sat, tailArms_iff]
    exact ⟨⟨hab, h1, h2, h3⟩, ⟨s, hs, hsel, ht⟩, trivial⟩

/-- **`shRef`'s relation is `HashM`** on the pad. -/
theorem shRef_sem (absorb : FnId) (tails : List FnId)
    (R : FnId → Reader → List E → List E → Prop) (msg pg sel pad : E) (rets : List E) :
    (shRef absorb tails R).Sem rd [msg, pg, sel, pad] rets ↔
      HashM absorb tails (fun f => R f rd) rd msg pg sel [pad] rets := by
  constructor
  · rintro ⟨ρ, hp, hb, rfl⟩
    simp only [shRef, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
    rw [shRef, Cmd.satList_append, hashHead_iff, Cmd.satList_cons, Cmd.Sat, tailArms_iff] at hb
    obtain ⟨⟨hab, h1, h2, h3⟩, ⟨s, hs, hsel, ht⟩, -⟩ := hb
    exact ⟨rfl, _, _, hab, ⟨_, _, _, h1, h2, h3⟩, s, hs, hsel, ht⟩
  · rintro ⟨hl, st, blk, hab, ⟨y, t1, t2, h1, h2, h3⟩, s, hs, hsel, ht⟩
    obtain ⟨d0, d1, d2, rfl⟩ := List.length_eq_three.mp hl
    refine ⟨khVal msg pg sel pad 0 st blk y t1 t2 d0 d1 d2, rfl, ?_, rfl⟩
    rw [shRef, Cmd.satList_append, hashHead_iff, Cmd.satList_cons, Cmd.Sat, tailArms_iff]
    exact ⟨⟨hab, h1, h2, h3⟩, ⟨s, hs, hsel, ht⟩, trivial⟩

/-- The pairs' call and the tails' name their callees' relations. -/
theorem hash_callsOk {C : CallRel} {R : FnId → Reader → List E → List E → Prop}
    (hR : ∀ f args rets, C f args rets ↔ R f rd args rets) (absorb : FnId) (tails : List FnId)
    (args : List (Tm KhName)) :
    Cmd.CallsOk C rd (hashHead absorb R ++ [.match_ (.v .sel) (tailArms tails R args)]) := by
  refine (Cmd.callsOk_append _ _).mpr ⟨⟨hR absorb, trivial, trivial⟩, ?_, trivial⟩
  show Cmd.CallsOkArms C rd (tailArms tails R args)
  unfold tailArms
  induction tails with
  | nil => trivial
  | cons f fs ih => exact ⟨⟨hR f, trivial⟩, ih⟩

end
end LeanVM.Guest.B1.Pcs
