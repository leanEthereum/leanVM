/-
  LeanVM.Guest.B1.Digest.ClaimListCChk

  `claim_list_digest`'s branches, `claim_list_chain` and its group loop `claim_list_chain_loop1`, evaluated (by
  kernel evaluation), for their completeness.
-/

module

public import LeanVM.Guest.B1.Digest.ClaimList
public import LeanVM.Guest.B1.Fwd.Canon
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.claim_list_digest
import LeanVM.Guest.Data.ValNames.claim_list_chain
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Digest.LoopsDefs
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# `claim_list_digest`, evaluated

`grpcOk`: a frame loop's block (`claim_list_chain_loop1` here, the big `claim_list_chain_loop0` in
`ClaimListCBig`) evaluates in order (`Fwd.chk`), its atoms are `loopAtoms`, its stores write the
chain's last state at `.n 9` from offset `13`, its side conditions are its loads. `clBrOk`: each
the empty branch of `claim_list_digest`, its values padded by hints up to the final check (`fillH`),
evaluates in order, storing nothing, its atoms needing nothing but the check of `n_g`; the nonempty
one calls `list_split` and `claim_list_chain`. `chainOk`:
`claim_list_chain` evaluates in order; its stores are the zero state's, its other atoms need nothing
but its checks of `bigs`, `groups`, `rest`, `n_g` (`DEREF`s) and of `list_split`'s identity.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.B1.Fwd

@[expose] public section

/-- A load through `.n p` at an offset below `bound`. -/
def isLoadBelow (p bound : ℕ) : Atom → Bool
  | .load _ q o => decide (q = .n p) && decide (o < bound)
  | _ => false

/-- A statement is an atom. -/
def isAtomS : Stmt → Bool
  | .atom _ => true
  | _ => false

/-- Atom lists compared, words limb by limb. -/
def atomsEqbL : List Atom → List Atom → Bool
  | [], [] => true
  | x :: xs, y :: ys => atomEqb x y && atomsEqbL xs ys
  | _, _ => false

theorem atomsEqbL_sound : ∀ {xs ys : List Atom}, atomsEqbL xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [atomsEqbL] at h
  | _ :: _, [], h => by simp [atomsEqbL] at h
  | x :: xs, y :: ys, h => by
    simp only [atomsEqbL, Bool.and_eq_true] at h
    rw [atomEqb_sound h.1, atomsEqbL_sound h.2]

theorem atomsEqbL_self : ∀ as : List Atom, atomsEqbL as as = true
  | [] => rfl
  | a :: as => by simp only [atomsEqbL, atomEqb_self, atomsEqbL_self as, Bool.and_self]

/-! ## A loop helper's flat head, from its split -/

theorem splitLoopF_cons (s : Stmt) {l : List Stmt} (hl : 2 ≤ l.length) :
    splitLoopF (s :: l) = if Stmt.flat s then (splitLoopF l).map fun p => (s :: p.1, p.2) else none :=
  match l, hl with
  | _ :: _ :: _, _ => rfl

theorem splitLoopF_atoms (c : V) (f : FnId) (args : List V) : ∀ as : List Atom,
    splitLoopF (as.map Stmt.atom ++ [.callIf c f args, .ret []]) = some (as.map Stmt.atom, c, f, args)
  | [] => rfl
  | a :: as => by
    rw [List.map_cons, List.cons_append, splitLoopF_cons _ (by simp), splitLoopF_atoms c f args as]
    rfl

theorem atomsIn_map_atom (as : List Atom) : atomsIn (as.map Stmt.atom) = as := by
  simp [atomsIn, List.filterMap_map]

/-- **A loop helper's flat head is its split's**: once its body splits into atoms and the call
(`splitLoop`), its flat block is those atoms and its flat shape its shape, so the checks that walk
the flat block reduce to `loopShape`, which searches the atoms' index (`loopShapeK_eq`). -/
theorem loopHeadF_eq {fn : Fn} (f : FnId) (c : ℕ) (h : (splitLoop fn.body).isSome = true) :
    (loopShapeF fn f && (chk c fn.body).isSome && (loopPre fn).all isAtomS &&
      atomsEqbL (atomsIn (loopPre fn)) (loopAtoms fn)) = (loopShape fn f && (chk c fn.body).isSome) := by
  obtain ⟨⟨as, x, g, args⟩, hs⟩ := Option.isSome_iff_exists.mp h
  have hF : splitLoopF fn.body = some (as.map Stmt.atom, x, g, args) := by
    rw [splitLoop_eq hs, splitLoopF_atoms]
  have hpre : loopPre fn = as.map Stmt.atom := by rw [loopPre, hF]; rfl
  have hA : loopAtoms fn = as := by rw [loopAtoms, hs]; rfl
  have hshape : loopShapeF fn f = loopShape fn f := by
    unfold loopShapeF loopShape
    rw [hF, hs]
    simp only [atomsIn_map_atom]
    rcases addOf as x with _ | ⟨p, q⟩ <;> dsimp only <;> congr
  have hall : (as.map Stmt.atom).all isAtomS = true := by simp [isAtomS]
  rw [hshape, hpre, hA, atomsIn_map_atom, hall, atomsEqbL_self, Bool.and_true, Bool.and_true]

/-- Hints defining the values `.n c`, …, `.n (m - 1)`. -/
def fillH (c m : ℕ) : List Stmt := (List.range (m - c)).map fun i => .atom (.hint (.alloc (.n (c + i)) 0))

/-- **`claim_list_last__L{k}`, evaluated**: in order, its stores its claims' tail cells', its
claims' tails among its atoms (`tailsAll`), its other side conditions its loads of the state and
the cells. -/
def clcOk (k : ℕ) (f : Fn) : Bool :=
  (chk 3 f.body).isSome && (storesOf 3 f.body).all (fun a => decide (a ∈ tailStores (.n 1) 3 k)) &&
  match splitBody f.body with
  | some (atoms, _) =>
    (tailsAll (.n 2) (.n 1) 3 k).all (fun a => decide (a ∈ atoms)) &&
    atoms.all (fun a => !needsSide a || decide (a ∈ tailsAll (.n 2) (.n 1) 3 k) || isLoadBelow 0 13 a ||
      (isLoadBelow 1 (6 * k) a && decide (a ∉ tailStores (.n 1) 3 k)))
  | none => false

/-- `grpcOk`'s head: the loop's shape and order, its block its atoms. -/
noncomputable def grpcHead (fn : Fn) (f : FnId) : Bool :=
  loopShapeF fn f && (chk 5 fn.body).isSome && (loopPre fn).all isAtomS &&
    atomsEqbL (atomsIn (loopPre fn)) (loopAtoms fn)

/-- `grpcOk`'s stores: the tail cells' and the next state's. -/
noncomputable def grpcStores (fn : Fn) (m c0 st0 ep : ℕ) : Bool :=
  (storesOf 5 fn.body).all (fun a => decide (a ∈ tailStores (.n ep) (ep + 1) m) ||
    (List.range 13).any fun c => atomEqb a (.load ((grpSpec m c0 st0 (loopAtoms fn)).outV
      ((grpSpec m c0 st0 (loopAtoms fn)).nb - 1) c) (.n 10) (13 + c)))

/-- `grpcOk`'s tails: their atoms among the loop's. -/
noncomputable def grpcTails (fn : Fn) (m ep : ℕ) : Bool :=
  (tailsAll (.n 4) (.n ep) (ep + 1) m).all (fun a => decide (a ∈ loopAtoms fn))

/-- `grpcOk`'s side conditions: a tail's, a store's, a load of the state or of the cells. -/
noncomputable def grpcSides (fn : Fn) (m ep : ℕ) : Bool :=
  (loopAtoms fn).all (fun a => !needsSide a || decide (a ∈ tailsAll (.n 4) (.n ep) (ep + 1) m) ||
    decide (a ∈ storesOf 5 fn.body) || isLoadBelow 10 13 a ||
    (isLoadBelow ep (6 * m) a && decide (a ∉ tailStores (.n ep) (ep + 1) m)))

/-- `grpcOk`'s loads of the state and its pointers. -/
noncomputable def grpcLoads (fn : Fn) (m st0 ep : ℕ) : Bool :=
  stLoadsOk ((loopAtoms fn).filter fun a => decide (a ∉ storesOf 5 fn.body)) (.n 10) (grpSt st0) 0 &&
    monoIs ((loopAtoms fn).filter pureB) (.n 10) (.n 2) (.n 0) 13 &&
    monoIs ((loopAtoms fn).filter pureB) (.n ep) (.n 3) (.n 0) (6 * m)

/-- **A frame loop of `m` claims, evaluated** (`grpOk`'s loop): in order, its atoms `loopAtoms`, its
stores the next state's cells at `.n 10` from offset `13` and its claims' tail cells', its claims'
tails among its atoms (`tailsAll`, the byte table at `.n 4`, the marks from `.n (ep + 1)`), its
other side conditions the loads of the state and the cells (`.n c0 …` through `.n ep`), its
offsets and pointers products of pure atoms. -/
noncomputable def grpcOk (fn : Fn) (f : FnId) (m c0 st0 ep : ℕ) : Bool :=
  grpcHead fn f && grpcStores fn m c0 st0 ep && grpcTails fn m ep && grpcSides fn m ep &&
    grpcLoads fn m st0 ep

/-- The head of `claim_list_digest`'s body. -/
def clHead : List Stmt := [.atom (.const (.n (val% «claim_list_digest» "s1#0")) (word 1 0)), .atom (.add (.n (val% «claim_list_digest» "s1#1")) (.n (val% «claim_list_digest» "n_g")) (.n (val% «claim_list_digest» "s1#0")))]

/-- The end of `claim_list_digest`: the check of `n_g`, the final copies. -/
def clTail : List Stmt := [.atom (.touch (.n (val% «claim_list_digest» "s2#0")) (.n (val% «claim_list_digest» "n_g"))), .atom (.copy (.n (val% «claim_list_digest» "s3#0")) (.n (val% «claim_list_digest» "digest[0]"))), .atom (.copy (.n (val% «claim_list_digest» "s3#0[1]")) (.n (val% «claim_list_digest» "digest[1]")))]

/-- The empty list's run, evaluated. -/
noncomputable def clZEval : List Stmt :=
  clHead ⧺ cl23Zero ⧺ fillH ((chk 3 (clHead ++ cl23Zero)).getD 0) (val% «claim_list_digest» "s2#0") ⧺ clTail

/-- `list_split`'s call in `claim_list_digest`. -/
def clSplitS : Stmt := .call fn_idx% «list_split» [.n (val% «claim_list_digest» "n_g")] [.n (val% «claim_list_digest» "bigs"), .n (val% «claim_list_digest» "groups"), .n (val% «claim_list_digest» "rest")]

/-- `claim_list_chain`'s call in `claim_list_digest`. -/
def clChainS : Stmt := .call fn_idx% «claim_list_chain» [.n (val% «claim_list_digest» "entries_ptr"), .n (val% «claim_list_digest» "n_g"), .n (val% «claim_list_digest» "bigs"), .n (val% «claim_list_digest» "groups"), .n (val% «claim_list_digest» "rest"),
    .n (val% «claim_list_digest» "byte_bits")]
  [.n (val% «claim_list_digest» "d0"), .n (val% «claim_list_digest» "d1")]

/-- **`claim_list_digest`'s branches**: the nonempty one `list_split` then `claim_list_chain`, its digest copied; the
empty one, evaluated, storing nothing, its only side condition the check of `n_g`. -/
noncomputable def clBrOk : Bool :=
  stmtsEqb cl23Else [clSplitS, clChainS, .atom (.copy (.n (val% «claim_list_digest» "digest[0]")) (.n (val% «claim_list_digest» "d0"))), .atom (.copy (.n (val% «claim_list_digest» "digest[1]")) (.n (val% «claim_list_digest» "d1")))] &&
  (chk 3 clZEval).isSome && (storesOf 3 clZEval).isEmpty &&
  (atomsIn clZEval).all (fun a => !needsSide a || atomEqb a (.touch (.n (val% «claim_list_digest» "s2#0")) (.n (val% «claim_list_digest» "n_g")))) && cl23Zero.all isAtomS

/-- The big frames' loop call. -/
def clBigS : Stmt := .callIf (.n (val% «claim_list_chain» "s2#1")) fn_idx% «claim_list_chain_loop0» [.n (val% «claim_list_chain» "s2#2"), .n (val% «claim_list_chain» "bigs"), .n (val% «claim_list_chain» "chain"), .n (val% «claim_list_chain» "entries_ptr"),
  .n (val% «claim_list_chain» "byte_bits")]

/-- The groups' loop call. -/
def clGrpS : Stmt := .callIf (.n (val% «claim_list_chain» "s5#1")) fn_idx% «claim_list_chain_loop1» [.n (val% «claim_list_chain» "s5#2"), .n (val% «claim_list_chain» "groups"), .n (val% «claim_list_chain» "mid"), .n (val% «claim_list_chain» "mid_entries"),
  .n (val% «claim_list_chain» "byte_bits")]

/-- `claim_list_tail` on the rest. -/
def clDispS : Stmt := .call fn_idx% «claim_list_tail» [.n (val% «claim_list_chain» "last"), .n (val% «claim_list_chain» "d0~11"), .n (val% «claim_list_chain» "rest"),
  .n (val% «claim_list_chain» "byte_bits")] [.n (val% «claim_list_chain» "d0"), .n (val% «claim_list_chain» "d1")]

/-- **`claim_list_chain`, evaluated**: in order, its stores the zero state's, its other side conditions its checks of
`bigs`, `groups`, `rest`, `n_g` (`DEREF`s) and of `list_split`'s identity. -/
noncomputable def chainOk : Bool :=
  let SE := storesOf 6 chainFlat
  (chk 6 chainFlat).isSome &&
  SE.all (fun a => (List.range 13).any fun c => atomEqb a (.load (.n ((val% «claim_list_chain» "s1.i0:zero_state.s0.u0.s0#0") + c)) (.n (val% «claim_list_chain» "chain")) c)) &&
  (atomsIn chainFlat).all (fun a => !needsSide a || decide (a ∈ SE) || atomEqb a (.touch (.n (val% «claim_list_chain» "s8#0")) (.n (val% «claim_list_chain» "bigs"))) ||
    atomEqb a (.touch (.n (val% «claim_list_chain» "s9#0")) (.n (val% «claim_list_chain» "groups"))) || atomEqb a (.touch (.n (val% «claim_list_chain» "s10#0")) (.n (val% «claim_list_chain» "rest"))) ||
    atomEqb a (.assertEq (.n (val% «claim_list_chain» "s11#14")) (.n (val% «claim_list_chain» "n_g"))) || atomEqb a (.touch (.n (val% «claim_list_chain» "s12#0")) (.n (val% «claim_list_chain» "n_g")))) &&
  chainFlat.all (fun s => isAtomS s || stmtEqb s clBigS || stmtEqb s clGrpS || stmtEqb s clDispS) &&
  chainFlat.any (stmtEqb · clBigS) && chainFlat.any (stmtEqb · clGrpS) && chainFlat.any (stmtEqb · clDispS) &&
  (List.range 13).all (fun c => (atomsIn chainFlat).any (isConstAt (.n ((val% «claim_list_chain» "s1.i0:zero_state.s0.u0.s0#0") + c)) 0 0)) &&
  (atomsIn chainFlat).any (fun a => match a with
    | .hint (.allocDyn d _) => decide (d = .n (val% «claim_list_chain» "chain"))
    | _ => false)

theorem clbr_ok : clBrOk = true := by decide +kernel

theorem chain_ok : chainOk = true := by
  simp only [chainOk, Digest.decide_mem_eq]
  decide +kernel

theorem grpc_ok : grpcOk (coreProgram.getD idx% «claim_list_chain_loop1» default)
    fn_idx% «claim_list_chain_loop1» 17 599 701 20 = true := by
  simp only [grpcOk, grpcHead, grpcStores, grpcTails, grpcSides, grpcLoads, decide_not,
    Digest.decide_mem_eq]
  decide +kernel

theorem clc_lo : ∀ k < 9, clcOk k (coreProgram.getD (idx% «claim_list_last__L0» + k) default) =
    true := by
  simp only [clcOk, decide_not, Digest.decide_mem_eq]
  decide +kernel

theorem clc_hi : ∀ k < 8, clcOk (9 + k) (coreProgram.getD (idx% «claim_list_last__L9» + k) default)
    = true := by
  simp only [clcOk, decide_not, Digest.decide_mem_eq]
  decide +kernel

end
end LeanVM.Guest.B1.Digest
