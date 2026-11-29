/-
  LeanVM.Guest.B1.Sig.SpWotsLayout

  Where `sp_wots`'s template (`SpWotsT`) puts its groups, its arms and its chains' starts: the
  groups' running product, encoding and base, the arms' bases, and the value each chain's start is
  hinted into, for given arms, in the guest's numbering.
-/

module

public import LeanVM.Guest.B1.Sig.SpWotsT
public import LeanVM.Guest.B1.Sig.WotsGroup
public import LeanVM.Guest.B1.Sig.WotsSound

/-!
# `sp_wots`'s layout

Group `p`'s dispatch selects on its digit word `n(16 + p)` among the `64` arms `armsM spW`, laid out
from its base `vb + 6`: arm `k` is `armM spW`. This layout is what the signature's decoder reads
(`SphincsSig.lean`, `Guest/Fast/`).

The body is tied to it through `Guest/Fast`'s tables (`spBase`, `spFirst`, `spRest`, `spLastOff`,
equal to this layout by `Fast/SpWotsTablesCheck.lean`): `sp_owners` (`SpWotsLinks1`) checks that
the values they name own the reference function's hints. So `B1/Sig/SpWotsLinks` imports
`Guest/Fast`, a layer above it; nothing is trusted of the tables, which are checked.

* `spArmK`, `spArmBase`, `spArmB`: arm `k` of the group from base `vb`, from base `b`; the base arm
  `k + j` starts from; the base of arm `k`;
* `spState`: group `p`'s running product, encoding and base;
* `spStartAt K i`: the value chain `i`'s start is hinted into when group `p = i / 3` takes arm `K p`;
* `spZero`, `spR`, `spRen`: the steps without an address constant (chain `0`'s first, in the first
  group's arms `k` with `k % 4 = 0`), each leaving two of its template's three values unused, and
  the guest's numbering: the template's with those removed.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters

@[expose] public section

/-! ## The arms -/

/-- Arm `k` of the group from base `vb`, from base `b`: `armM spW`. -/
def spArmK (first n : Nat) (fold : Bool) (vb : Nat) (prodIn encIn : V) (k b : Nat) : List Stmt × Nat :=
  armM spW (spSlot fold vb) first n fold prodIn encIn (.n (spProd fold n vb)) (.n (spEnc fold n vb)) k b

/-- The base arm `k + j` of the group from base `vb`, arm `k` at `b`, starts from. -/
def spArmBase (first n : Nat) (fold : Bool) (vb : Nat) (prodIn encIn : V) (k j b : Nat) : Nat :=
  armBaseM spW (spSlot fold vb) first n fold prodIn encIn (.n (spProd fold n vb)) (.n (spEnc fold n vb))
    k j b

/-- The base of arm `k` of the group from base `vb`. -/
def spArmB (first n : Nat) (fold : Bool) (vb : Nat) (prodIn encIn : V) (k : Nat) : Nat :=
  spArmBase first n fold vb prodIn encIn 0 k (vb + 6)

/-! ## The groups -/

/-- Group `p`'s running product's and encoding's cells and its base. -/
def spState : Nat → V × V × Nat
  | 0 => (.n 0, .n 0, spPad)
  | p + 1 =>
      let st := spState p
      (.n (spProd (p == 0) (spN p) st.2.2), .n (spEnc (p == 0) (spN p) st.2.2),
        (spGroupArms p st.1 st.2.1 st.2.2).2 - 6)

/-- **Where chain `i`'s start is hinted** when group `p = i / 3` takes arm `K p`: arm `K p`'s start
of chain `i % 3` (`armStart`). -/
def spStartAt (K : Nat → Nat) (i : Nat) : V :=
  let p := i / 3
  let st := spState p
  let k := K p
  armStart spW (spSlot (p == 0) st.2.2) (p == 0) k (spArmB (3 * p) (spN p) (p == 0) st.2.2 st.1 st.2.1 k)
    (i % 3)

/-! ## The guest's numbering -/

/-- The constant cells of the steps without an address constant: chain `0`'s first step in the
first group's arm `4j`, one above the arm's base (the chain's hint). -/
def spZero : List Nat :=
  [133, 245, 334, 411, 472, 561, 638, 703, 752, 829, 894, 947, 984, 1045, 1094, 1131]

/-- The guest's number of the template's value `i`: two fewer for each step without an address
constant below it. -/
def spR (i : Nat) : Nat := i - 2 * spZero.countP (· < i)

/-- The guest's numbering, on values. -/
def spRen (v : V) : V := ⟨v.path, v.tag, spR v.idx⟩

end
end LeanVM.Guest.B1.Sig
