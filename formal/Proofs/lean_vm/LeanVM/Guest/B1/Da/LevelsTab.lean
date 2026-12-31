/-
  LeanVM.Guest.B1.Da.LevelsTab

  `da_levels`' specializations and their level loops, and the soundness of a checked
  specialization.
-/

module

public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Data.Names
import LeanVM.Guest.B1.Digest.Loops
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.da_levels__L
public import LeanVM.Guest.B1.Main.Loops
public import LeanVM.Guest.B1.Da.Tree
import LeanVM.Core.Value.Bits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# The specializations of `da_levels`

`da_levels(tree, n, log_n)` for `n = 2^k`: the nodes of level `lvl` (three cells each, `digestOdd`)
sit at `tree·g^(off k lvl)`, `off k lvl = 6·2^k - 6·2^(k - lvl)`, the leaves at level `0`. Level
`lvl`'s loop (`lvlOk`, one helper per `(k, lvl)`) hashes nodes `2p`, `2p + 1` into node `p` of the
next level for `p < 2^(k - lvl - 1)` (`LvlStep`, `lvl_step`), and the specialization's body (`dlOk`)
runs the `k` loops in order and returns the cells of the last level's node.

A loop's body is its pointers, then `lvlAtoms`: the same at every level but for its values'
numbers. `lvl_cells` reads its `KECCAK`'s input as the two children's block, `lvl_out` its output as
their node.

`dlTab` lists, for each depth `k` of `DlDepth`, the specialization `da_levels__L{2^k}_L{k}`, its
core function and its `k` level loops; `dlEntryOk k` checks entry `k` (`dlOk`, every loop's
`lvlOk`, the names), the `LevelsChk*` modules evaluate it, and `dl_sound` turns a checked entry
into `MeaningDaLevels k`.
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Guest.B1.Main
open LeanVM.Guest.B1.LeanPcs (nodeOfCells nodeOfCells_digestOdd capPairCells capCells_eq
  stateOfCells_capPairCells digestOdd_digest320Of_cells shFlagsL)

@[expose] public section

variable {rd : Reader} {σ : Val} {atoms : List Atom}

/-! ## Constants and pointers -/

/-- `c` is the constant `g^k` (its word evaluated in `K`). -/
def isConstPowAt (c : V) (k : ℕ) : Atom → Bool
  | .const d w => decide (d = c) && eEqb w (word (gpowK k).toBitVec.toNat 0)
  | _ => false

theorem constPow_sound {c : V} {k : ℕ} (h : atoms.any (isConstPowAt c k) = true)
    (hat : ∀ a ∈ atoms, a.Holds rd σ) (hk : k < 2 ^ 64) : σ c = gen ^ k := by
  obtain ⟨a, hp, ha⟩ := any_holds h hat
  cases a <;> simp only [isConstPowAt, Bool.false_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hp
  rename_i d w
  obtain ⟨hd, he⟩ := hp
  have e1 : σ d = w := ha
  rw [← hd, e1, eEqb_sound he, word_eOfNat, eOfNat, K.ofBits_toNat,
    gpowK_eq (by unfold u128Bound; omega), gen_pow_eq_ofK]

/-- `p = tree · g^k · x^e`, by its `MUL` factors. -/
def ptrOk (atoms : List Atom) (p tree x : V) (k e : ℕ) : Bool :=
  if k = 0 then (monoOf atoms 40 p).isPerm (tree :: List.replicate e x)
  else (monoOf atoms 40 p).any fun c =>
    atoms.any (isConstPowAt c k) && (monoOf atoms 40 p).isPerm (tree :: c :: List.replicate e x)

theorem ptr_sound {p tree x : V} {k e : ℕ} (h : ptrOk atoms p tree x k e = true)
    (hat : ∀ a ∈ atoms, a.Holds rd σ) (hk : k < 2 ^ 64) :
    σ p = σ tree * gen ^ k * σ x ^ e := by
  unfold ptrOk at h
  split at h
  · rename_i hk0
    rw [mono_sound hat 40 p, (List.isPerm_iff.mp h).map σ |>.prod_eq, hk0]
    simp
  · obtain ⟨c, -, hc⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at hc
    rw [mono_sound hat 40 p, (List.isPerm_iff.mp hc.2).map σ |>.prod_eq]
    simp only [List.map_cons, List.prod_cons, List.map_replicate, List.prod_replicate,
      constPow_sound hc.1 hat hk]
    ring

/-! ## A level loop's atoms -/

/-- The loop's loads: the left child's cells, then the right child's, through `pa`. -/
def lvlLoads (pa c0 : ℕ) : List Atom :=
  [.load (.n (c0 + 0)) (.n pa) 0, .load (.n (c0 + 1)) (.n pa) 1, .load (.n (c0 + 2)) (.n pa) 2,
    .load (.n (c0 + 13)) (.n pa) 3, .load (.n (c0 + 3)) (.n pa) 4, .load (.n (c0 + 8)) (.n pa) 5]

/-- The hinted low limbs of the right child's last two cells. -/
def lvlHints (c0 : ℕ) : List Atom :=
  [.hint (.limbs (.n (c0 + 3)) [.n (c0 + 4)]), .hint (.limbs (.n (c0 + 8)) [.n (c0 + 9)])]

/-- The constants, sums and products that form the block the loop hashes. -/
def lvlPure (c0 : ℕ) : List Atom :=
  [.add (.n (c0 + 5)) (.n (c0 + 3)) (.n (c0 + 4)), .const (.n (c0 + 6)) (word 1 0 1),
    .mul (.n (c0 + 7)) (.n (c0 + 5)) (.n (c0 + 6)),
    .add (.n (c0 + 10)) (.n (c0 + 8)) (.n (c0 + 9)), .const (.n (c0 + 11)) (word 1 0 1),
    .mul (.n (c0 + 12)) (.n (c0 + 10)) (.n (c0 + 11)),
    .const (.n (c0 + 14)) (word 1 0 1), .mul (.n (c0 + 15)) (.n (c0 + 13)) (.n (c0 + 14)),
    .const (.n (c0 + 16)) (word 0 1), .mul (.n (c0 + 17)) (.n (c0 + 16)) (.n (c0 + 4)),
    .add (.n (c0 + 18)) (.n (c0 + 15)) (.n (c0 + 17)),
    .const (.n (c0 + 19)) (word 0 1), .mul (.n (c0 + 20)) (.n (c0 + 19)) (.n (c0 + 9)),
    .add (.n (c0 + 21)) (.n (c0 + 7)) (.n (c0 + 20)),
    .const (.n (c0 + 22)) (word 0 31), .add (.n (c0 + 23)) (.n (c0 + 12)) (.n (c0 + 22)),
    .const (.n (c0 + 24)) (word 0 0), .const (.n (c0 + 25)) (word 0 0),
    .const (.n (c0 + 26)) (word 0 9223372036854775808),
    .const (.n (c0 + 28)) (word 0 0), .const (.n (c0 + 29)) (word 0 0),
    .const (.n (c0 + 30)) (word 0 0), .const (.n (c0 + 31)) (word 0 0)]

/-- The two splits' range checks. -/
def lvlAsserts (c0 : ℕ) : List Atom :=
  [.assertInK (.n (c0 + 4)) (.n (c0 + 7)), .assertInK (.n (c0 + 9)) (.n (c0 + 12))]

/-- The thirteen state cells the loop's `KECCAK` reads. -/
def lvlIns (c0 : ℕ) : List V :=
  [.n (c0 + 0), .n (c0 + 1), .n (c0 + 2), .n (c0 + 18), .n (c0 + 21), .n (c0 + 23), .n (c0 + 24),
    .n (c0 + 25), .n (c0 + 26), .n (c0 + 28), .n (c0 + 29), .n (c0 + 30), .n (c0 + 31)]

def lvlKec (c0 : ℕ) : Atom :=
  .keccak (lvlIns c0 ++ [.n (c0 + 28), .n (c0 + 29), .n (c0 + 28), .n (c0 + 29)])
    ((List.range 13).map fun j => .n (c0 + 32 + j)) shFlagsL

/-- The stores of the node's three cells through `pb`. -/
def lvlStores (pb c0 : ℕ) : List Atom :=
  [.load (.n (c0 + 32)) (.n pb) 0, .load (.n (c0 + 33)) (.n pb) 1, .load (.n (c0 + 34)) (.n pb) 2]

def lvlAtoms (pa pb c0 : ℕ) : List Atom :=
  lvlLoads pa c0 ++ lvlHints c0 ++ lvlPure c0 ++ lvlAsserts c0 ++ [lvlKec c0] ++ lvlStores pb c0

theorem forall_lvlAtoms {P : Atom → Prop} {pa pb c0 : ℕ} :
    (∀ a ∈ lvlAtoms pa pb c0, P a) ↔ (∀ a ∈ lvlLoads pa c0, P a) ∧ (∀ a ∈ lvlHints c0, P a) ∧
      (∀ a ∈ lvlPure c0, P a) ∧ (∀ a ∈ lvlAsserts c0, P a) ∧ P (lvlKec c0) ∧
      (∀ a ∈ lvlStores pb c0, P a) := by
  simp only [lvlAtoms, List.forall_mem_append, List.forall_mem_singleton, and_assoc]

/-- The loads hold exactly when the children's cells are the loaded values. -/
theorem lvl_loads {pa c0 : ℕ} (h : ∀ a ∈ lvlLoads pa c0, a.Holds rd σ) {l r : LeanPcs.Digest320}
    (hl : ReadsAt rd (σ (.n pa)) (digestOdd l)) (hr : ReadsAt rd (σ (.n pa) * gen ^ 3) (digestOdd r)) :
    σ (.n (c0 + 0)) = E.ofLimbs 0 (K.ofLane l[0]) 0 ∧
      σ (.n (c0 + 1)) = E.ofLimbs (K.ofLane l[1]) (K.ofLane l[2]) 0 ∧
      σ (.n (c0 + 2)) = E.ofLimbs (K.ofLane l[3]) (K.ofLane l[4]) 0 ∧
      σ (.n (c0 + 13)) = E.ofLimbs 0 (K.ofLane r[0]) 0 ∧
      σ (.n (c0 + 3)) = E.ofLimbs (K.ofLane r[1]) (K.ofLane r[2]) 0 ∧
      σ (.n (c0 + 8)) = E.ofLimbs (K.ofLane r[3]) (K.ofLane r[4]) 0 := by
  simp only [lvlLoads, List.forall_mem_cons, Atom.Holds] at h
  obtain ⟨a0, a1, a2, a3, a4, a5, -⟩ := h
  have left : ∀ i (hi : i < 3), LoadHolds rd (σ (.n pa)) i ((digestOdd l)[i]'hi) := fun i hi => hl i hi
  have right : ∀ i (hi : i < 3), LoadHolds rd (σ (.n pa)) (3 + i) ((digestOdd r)[i]'hi) := fun i hi =>
    (loadHolds_mul_gen_pow _ _ _ _ _).mp (hr i hi)
  exact ⟨loadHolds_unique a0 (left 0 (by decide)), loadHolds_unique a1 (left 1 (by decide)),
    loadHolds_unique a2 (left 2 (by decide)), loadHolds_unique a3 (right 0 (by decide)),
    loadHolds_unique a4 (right 1 (by decide)), loadHolds_unique a5 (right 2 (by decide))⟩

/-- **The block the loop hashes is the two children's**, its hints the low limbs. -/
theorem lvl_cells {c0 : ℕ} (h : ∀ a ∈ lvlPure c0, a.Holds rd σ) {l r : LeanPcs.Digest320}
    (h0 : σ (.n (c0 + 0)) = E.ofLimbs 0 (K.ofLane l[0]) 0)
    (h1 : σ (.n (c0 + 1)) = E.ofLimbs (K.ofLane l[1]) (K.ofLane l[2]) 0)
    (h2 : σ (.n (c0 + 2)) = E.ofLimbs (K.ofLane l[3]) (K.ofLane l[4]) 0)
    (h3 : σ (.n (c0 + 13)) = E.ofLimbs 0 (K.ofLane r[0]) 0)
    (h4 : σ (.n (c0 + 3)) = E.ofLimbs (K.ofLane r[1]) (K.ofLane r[2]) 0)
    (h5 : σ (.n (c0 + 8)) = E.ofLimbs (K.ofLane r[3]) (K.ofLane r[4]) 0)
    (lo4 : σ (.n (c0 + 4)) = ofK (K.ofLane r[1])) (lo5 : σ (.n (c0 + 9)) = ofK (K.ofLane r[3])) :
    (lvlIns c0).map σ = capPairCells l r := by
  simp only [lvlPure, List.forall_mem_cons, Atom.Holds] at h
  obtain ⟨e5, e6, e7, e10, e11, e12, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25,
    e26, e28, e29, e30, e31, -⟩ := h
  simp only [lvlIns, List.map_cons, List.map_nil]
  rw [e18, e15, e17, e21, e7, e20, e23, e12, e5, e10, e6, e11, e14, e16, e19, e22, e24, e25, e26,
    e28, e29, e30, e31, h0, h1, h2, h3, h4, h5, lo4, lo5]
  refine (capCells_eq (k0 := E.ofLimbs 0 (K.ofLane l[0]) 0)
    (k1 := E.ofLimbs (K.ofLane l[1]) (K.ofLane l[2]) 0)
    (k2 := E.ofLimbs (K.ofLane l[3]) (K.ofLane l[4]) 0) (k3 := E.ofLimbs 0 (K.ofLane r[0]) 0)
    (k4 := E.ofLimbs (K.ofLane r[1]) (K.ofLane r[2]) 0)
    (k5 := E.ofLimbs (K.ofLane r[3]) (K.ofLane r[4]) 0) rfl rfl rfl rfl rfl rfl rfl rfl).trans ?_
  exact congr (congrArg capPairCells (nodeOfCells_digestOdd l)) (nodeOfCells_digestOdd r)

/-- The input of the loop's `KECCAK` exists, its slots zero. -/
theorem lvl_input {c0 : ℕ} {l r : LeanPcs.Digest320} (hc : (lvlIns c0).map σ = capPairCells l r)
    (z28 : σ (.n (c0 + 28)) = 0) (z29 : σ (.n (c0 + 29)) = 0) :
    ∃ input, keccakInput shFlagsL (cellsOf ((lvlIns c0 ++ [V.n (c0 + 28), V.n (c0 + 29),
      V.n (c0 + 28), V.n (c0 + 29)]).map σ)) = some input := by
  have e : (lvlIns c0 ++ [V.n (c0 + 28), V.n (c0 + 29), V.n (c0 + 28), V.n (c0 + 29)]).map σ =
      capPairCells l r ++ [0, 0, 0, 0] := by
    rw [List.map_append, hc]
    simp only [List.map_cons, List.map_nil, z28, z29]
  rw [e]
  refine ⟨_, (keccakInput_noVal (by rfl) _ _).mpr ⟨fun c => ?_, fun k => ?_, rfl⟩⟩
  · fin_cases c <;> rfl
  · fin_cases k <;> rfl

/-- **The `KECCAK` over the two children's block writes their node.** -/
theorem lvl_out {c0 : ℕ} (h : (lvlKec c0).Holds rd σ) {l r : LeanPcs.Digest320}
    (hc : (lvlIns c0).map σ = capPairCells l r) :
    [σ (.n (c0 + 32)), σ (.n (c0 + 33)), σ (.n (c0 + 34))] = digestOdd (nodeOf l r) := by
  obtain ⟨-, -, hk⟩ := h
  rw [List.map_append, hc, keccakHolds_noVal (by rfl)] at hk
  obtain ⟨-, -, hw⟩ := hk
  have e : ∀ s : List E,
      stateOfCells (cells13 (capPairCells l r ++ s)) shFlagsL.odd = LeanPcs.pairBlock l r := fun s => by
    rw [show cells13 (capPairCells l r ++ s) = cells13 (capPairCells l r) from
      funext fun c => by fin_cases c <;> rfl]
    exact stateOfCells_capPairCells l r
  rw [e] at hw
  rw [nodeOf_eq, digestOdd_digest320Of_cells]
  generalize keccakF1600 (LeanPcs.pairBlock l r) = O at hw ⊢
  change ∀ c : Fin 13, c.val < 13 → _ at hw
  have w0 : σ (.n (c0 + 32)) = cellsOfState O true 0 := hw 0 (by decide)
  have w1 : σ (.n (c0 + 33)) = cellsOfState O true 1 := hw 1 (by decide)
  have w2 : σ (.n (c0 + 34)) = cellsOfState O true 2 := hw 2 (by decide)
  rw [w0, w1, w2]

/-! ## A level loop -/

/-- The level offsets: level `lvl`'s nodes of a tree over `2^k` leaves. -/
def off (k lvl : ℕ) : ℕ := 6 * 2 ^ k - 6 * 2 ^ (k - lvl)

/-- **A level loop's body, checked**: its pointers `tree·g^offA·x^6` and `tree·g^offB·x^3`, then
`lvlAtoms`. -/
noncomputable def lvlOk (fn : Fn) (f : FnId) (offA offB : ℕ) : Bool :=
  let A := atomsIn (loopPre fn)
  let pa := if offA = 0 then 6 else 8
  let pb := if offA = 0 then 11 else 13
  loopShapeF fn f && decide (fn.params.length = 3) &&
  ptrOk A (.n pa) (.n 2) (.n 0) offA 6 && ptrOk A (.n pb) (.n 2) (.n 0) offB 3 &&
  (lvlAtoms pa pb (pb + 1)).all (fun a => decide (a ∈ A))

/-- **One node of the next level**: the node of the two children at `tree·g^offA·x^6`, at
`tree·g^offB·x^3`. -/
def LvlStep (rd : Reader) (tree : E) (offA offB : ℕ) (x : E) : Prop :=
  ∀ l r : LeanPcs.Digest320, ReadsAt rd (tree * gen ^ offA * x ^ 6) (digestOdd l) →
    ReadsAt rd (tree * gen ^ offA * x ^ 6 * gen ^ 3) (digestOdd r) →
      ReadsAt rd (tree * gen ^ offB * x ^ 3) (digestOdd (nodeOf l r))

theorem lvl_step {f : FnId} {j offA offB : ℕ} (hidx : f = j + 1)
    (hj : j < coreProgram.length) (hok : lvlOk (coreProgram.getD j default) f offA offB = true)
    (hA : offA < 2 ^ 64) (hB : offB < 2 ^ 64) {x : E} {ps : List E}
    (h : coreProgram.Rel rd f (x :: ps) []) :
    (∀ N tree, ps = [N, tree] → LvlStep rd tree offA offB x) ∧
      (x * gen + ps.headD 0 ≠ 0 → coreProgram.Rel rd f (x * gen :: ps) []) := by
  have hf : coreProgram.find? f = some (coreProgram.getD j default) := by rw [hidx]; exact find_of_idx hj
  simp only [lvlOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hshape, hlen⟩, hpa⟩, hpb⟩, hmem⟩ := hok
  obtain ⟨σ, hx, hps, hall, hnext⟩ := loop_stepF hf hshape h
  refine ⟨fun N tree hN l r hl hr => ?_, hnext⟩
  have hat := atoms_of_flat hall
  have hpar : (coreProgram.getD j default).params = [V.n 0, V.n 1, V.n 2] := loopShapeF_params hshape hlen
  rw [hpar, hN] at hps
  simp only [List.tail_cons, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hps
  obtain ⟨-, h2⟩ := hps
  have ea := ptr_sound hpa hat hA
  have eb := ptr_sound hpb hat hB
  rw [h2, hx] at ea eb
  obtain ⟨hld, -, hpure, hass, hk, hst⟩ := forall_lvlAtoms.mp fun a ha => hat a (hmem a ha)
  rw [← ea] at hl hr
  obtain ⟨h0, h1, h2', h3, h4, h5⟩ := lvl_loads hld hl hr
  have hpure' := hpure
  simp only [lvlPure, List.forall_mem_cons, Atom.Holds] at hpure'
  obtain ⟨e5, e6, e7, e10, e11, e12, -⟩ := hpure'
  simp only [lvlAsserts, List.forall_mem_cons, Atom.Holds] at hass
  obtain ⟨⟨k4, k7⟩, ⟨k9, k12⟩, -⟩ := hass
  rw [e7, e5, e6, word_y_inv] at k7
  rw [e12, e10, e11, word_y_inv] at k12
  have lo4 := ((split_iff _ _).mp ⟨k4, k7⟩).2
  have lo5 := ((split_iff _ _).mp ⟨k9, k12⟩).2
  rw [h4] at lo4
  rw [h5] at lo5
  have hout := lvl_out hk (lvl_cells hpure h0 h1 h2' h3 h4 h5 lo4 lo5)
  simp only [lvlStores, List.forall_mem_cons, Atom.Holds] at hst
  obtain ⟨s0, s1, s2, -⟩ := hst
  rw [← eb, ← hout]
  exact readsAt_three.mpr ⟨s0, s1, s2⟩

/-! ## A specialization's body -/

/-- A body's block and returned values: the body is the block, then `ret vs`. -/
def splitRet (b : List Stmt) : Option (List Stmt × List V) :=
  match b.getLast? with
  | some (.ret vs) => some (b.dropLast, vs)
  | _ => none

theorem splitRet_eq {b P : List Stmt} {vs : List V} (h : splitRet b = some (P, vs)) :
    b = P ++ [Stmt.ret vs] := by
  unfold splitRet at h
  split at h
  · rename_i vs' hl
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact (List.dropLast_append_getLast? _ hl).symm
  · exact absurd h (by simp)

/-- **A guarded loop on a constant bound** `g^k`: `callIf (1 + g^k) f [1, g^k, rest…]`. -/
def guardPowOk (P : List Stmt) (gc : V) (f : FnId) (one N : V) (rest : List V) (k : ℕ) : Bool :=
  P.any (stmtEqb · (.callIf gc f (one :: N :: rest))) &&
    (match addOf (atomsIn P) gc with
     | some (p, q) => (atomsIn P).any (isConstAt p 1 0) && (atomsIn P).any (isConstPowAt q k)
     | none => false) &&
    (atomsIn P).any (isConstAt one 1 0) && (atomsIn P).any (isConstPowAt N k)

theorem guardPow_sound {P : List Stmt} {gc : V} {f : FnId} {one N : V} {rest : List V} {k : ℕ}
    (h : guardPowOk P gc f one N rest k = true) {kret : List E → Prop}
    (hall : ∀ s ∈ P, Stmt.Holds (coreProgram.Rel rd) rd σ s True kret)
    (hk : k < 2 ^ 64) :
    1 + gen ^ k ≠ 0 → coreProgram.Rel rd f (1 :: gen ^ k :: rest.map σ) [] := by
  simp only [guardPowOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hc, ha⟩, h1⟩, hN⟩ := h
  have hat := atoms_of_flat hall
  have hcall := callIf_of_flat hall hc
  split at ha
  · rename_i p q hpq
    simp only [Bool.and_eq_true] at ha
    intro hne
    have hgc : σ gc = 1 + gen ^ k := by
      rw [addOf_sound hpq hat, const_sound ha.1 hat, word_one, constPow_sound ha.2 hat hk]
    have := hcall.2 (by rw [hgc]; exact hne)
    rwa [List.map_cons, List.map_cons, const_sound h1 hat, word_one, constPow_sound hN hat hk]
      at this
  · exact absurd ha (by simp)

/-- **`da_levels__L{2^k}_L{k}`'s body, checked**, its level loops `loops`. -/
def dlOk (fn : Fn) (k : ℕ) (loops : List FnId) : Bool :=
  decide (fn.params = [.n (valf% «da_levels» "tree")]) && decide (loops.length = k) &&
  match splitRet fn.body with
  | some (P, vs) =>
    decide (vs = [.n (5 * k + 1), .n (5 * k + 2), .n (5 * k + 3)]) && P.all Stmt.flat &&
    (List.range k).all (fun lvl => guardPowOk P (.n (5 * lvl + 3)) (loops.getD lvl 0)
      (.n (5 * lvl + 4)) (.n (5 * lvl + 5)) [.n (valf% «da_levels» "tree")] (2 ^ (k - lvl - 1))) &&
    (atomsIn P).any (isLoadAt (.n (5 * k + 1)) (.n (valf% «da_levels» "tree")) (6 * 2 ^ k - 6)) &&
    (atomsIn P).any (isLoadAt (.n (5 * k + 2)) (.n (valf% «da_levels» "tree")) (6 * 2 ^ k - 5)) &&
    (atomsIn P).any (isLoadAt (.n (5 * k + 3)) (.n (valf% «da_levels» "tree")) (6 * 2 ^ k - 4))
  | none => false

/-! ## The specializations -/

/-- The specializations, one per depth of `DlDepth`: `k`, the name, the core function, the level
loops. -/
def dlTab : List (ℕ × FnId × ℕ × List FnId) :=
  [(5, fn_idx% «da_levels__L32_L5», idx% «da_levels__L32_L5», [fn_idx% «da_levels__L32_L5_loop0»,
        fn_idx% «da_levels__L32_L5_loop1», fn_idx% «da_levels__L32_L5_loop2»,
        fn_idx% «da_levels__L32_L5_loop3», fn_idx% «da_levels__L32_L5_loop4»]),
    (7, fn_idx% «da_levels__L128_L7», idx% «da_levels__L128_L7», [fn_idx% «da_levels__L128_L7_loop0»,
        fn_idx% «da_levels__L128_L7_loop1», fn_idx% «da_levels__L128_L7_loop2»,
        fn_idx% «da_levels__L128_L7_loop3», fn_idx% «da_levels__L128_L7_loop4»,
        fn_idx% «da_levels__L128_L7_loop5», fn_idx% «da_levels__L128_L7_loop6»])]

/-- The entry of depth `k`. -/
def dlEntry (k : ℕ) : ℕ × FnId × ℕ × List FnId := (dlTab.find? (·.1 == k)).getD (0, 0, 0, [])

/-- Entry `k`'s first level loop's core function, by depth; the others follow it. -/
def dlLoop0 : List (ℕ × ℕ) :=
  [(5, idx% «da_levels__L32_L5_loop0»), (7, idx% «da_levels__L128_L7_loop0»)]

/-- Entry `k`'s level loop `lvl`'s core function. -/
def dlLoopAt (k lvl : ℕ) : ℕ := ((dlLoop0.find? (·.1 == k)).map (·.2)).getD 0 + lvl

/-- A level loop, at core function `j0`, found and checked. -/
noncomputable def loopOk (f : FnId) (j0 offA offB : ℕ) : Bool :=
  decide (f = j0 + 1) && decide (j0 < coreProgram.length) && lvlOk (coreProgram.getD j0 default) f offA offB

/-- **Entry `k` of `dlTab`, checked.** -/
noncomputable def dlEntryOk (k : ℕ) : Bool :=
  let e := dlEntry k
  decide (e.1 = k) && decide (e.2.1 = daLevelsName k) &&
  decide (e.2.1 = e.2.2.1 + 1) && decide (e.2.2.1 < coreProgram.length) &&
  dlOk (coreProgram.getD e.2.2.1 default) k e.2.2.2 &&
  (List.range k).all fun lvl =>
    loopOk (e.2.2.2.getD lvl 0) (dlLoopAt k lvl) (off k lvl) (off k (lvl + 1))

end
end LeanVM.Guest.B1.Da
