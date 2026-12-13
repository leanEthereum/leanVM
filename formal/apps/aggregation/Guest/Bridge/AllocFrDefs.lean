/-
  Guest.Bridge.AllocFrDefs

  The callee frames' sizes checked against the core IR: each frame hint reserves what its call
  site's callee needs.
-/

module

public import Guest.Bridge.AllocFast
public import Guest.Bridge.PairDefs
public import Guest.BytecodeLevel.Defs
public import Guest.Memory.Static
public import Guest.CoreMode.Fam.LoopDefs

/-!
# The frame hints' sizes

`frChk X n cs ps body d`: every call statement of the body (`callsSpL`, nested ones too) at the site a
frame hint's pointer names fits that hint (`frFits`), the callees' frame sizes, loop flags
and ends read off the listed compiled functions `cs` (`calTbl`, by name). The atoms `sp` and the values `nm` a statement reads
facts from are those on every path through it: each enclosing block's spine (`spine`), and the returns of its spine's calls
(`spineNamed`).

* `alloc _ n` at a `call f`: `f` no loop helper, of frame size `n`; or a loop helper from `g^e` (`e ≤ 1`) to a constant end
  `g^K`, its `K - e` frames and the untaken call's tail (`BytecodeLevel.tailN`);
* `allocArm _ sel sizes` at a `dispatch x fs`: `sel` the cell of `x`, a parameter (`ps`) at a certificate cell, a value a
  spine atom names or a spine call returns, and arm `j`'s size `sizes[j]` the frame size of `fs[j]`, no loop helper;
* `allocFrames _ size stop si tail` at a `callIf b f (a0 :: a1 :: _)`: `f` a loop helper ending at its
  second parameter (`loopTail`), of frame size `size` and tail `tail`, `stop` the cell of `a1`; the spine sets
  `a0` to `g^e`, `si` its inverse (`e ≤ 1`), and `b` to `c + a1` with `c` set to `g^e` too (or a value
  loaded where `a1` is, through an equal product, `spEq`), or to the sum of two distinct constants.

Callees are found by index (`calFind`). `frChkT`, over a table of the callees' facts, reads each
frame hint's call site once (`frSites`) instead of at every call statement; over `calTbl` it is `frChk`
(`frChk_of_tbl`), and the generated checks decide it over the rows computed once for the whole program
(`Bridge/CalRows.lean`).
-/

namespace LeanVM.Guest.Bridge

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory Common.Parameters
open LeanVM.Guest.Check (getF)

@[expose] public section

/-- A call statement's arguments. -/
def stArgs : Stmt → List V
  | .call _ args _ | .callIf _ _ args | .dispatch _ _ args _ => args
  | _ => []

/-- A call statement's returns. -/
def stRets : Stmt → List V
  | .call _ _ rets | .dispatch _ _ _ rets => rets
  | _ => []

/-- The listed callees' indices, frame sizes, loop flags, loop ends (`Res.endOfFn`) and tails
(`BytecodeLevel.tailN`). -/
noncomputable def calTbl (cs : List ℕ) : List (FnId × ℕ × Bool × Option (Option ℕ) × ℕ) :=
  cs.map fun c ↦ ((coreOf c).id, BytecodeLevel.fsN c, (coreOf c).loop, Res.endOfFn (coreOf c), BytecodeLevel.tailN c)

/-- Compiled function `c`'s facts as a listed callee: `calTbl`'s entry. -/
noncomputable def calRow (c : ℕ) : FnId × ℕ × Bool × Option (Option ℕ) × ℕ :=
  ((coreOf c).id, BytecodeLevel.fsN c, (coreOf c).loop, Res.endOfFn (coreOf c), BytecodeLevel.tailN c)

/-- The facts of the callee `f`. -/
def calFind (tbl : List (FnId × ℕ × Bool × Option (Option ℕ) × ℕ)) (f : FnId) :
    Option (ℕ × Bool × Option (Option ℕ) × ℕ) :=
  (tbl.find? fun x ↦ Nat.beq x.1 f).map (·.2)

/-- The values the calls on a block's spine return. -/
noncomputable def spineNamed : List Stmt → List V
  | .atom _ :: ss => spineNamed ss
  | .call _ _ rets :: ss => rets ++ spineNamed ss
  | .callIf .. :: ss => spineNamed ss
  | .dispatch .. :: ss => spineNamed ss
  | .ite _ z n :: ss => bif noRet z && noRet n then spineNamed ss else []
  | .match_ _ arms :: ss => bif noRetArms arms then spineNamed ss else []
  | _ => []

/-- Every call statement of a statement passes `p` with the atoms and values on every path through it,
each block adding its spine's, by the recursor. -/
noncomputable def callsSpS (p : List Atom → List V → Stmt → Bool) (s : Stmt) : List Atom → List V → Bool :=
  Stmt.rec (motive_1 := fun _ => List Atom → List V → Bool) (motive_2 := fun _ => List Atom → List V → Bool)
    (motive_3 := fun _ => List Atom → List V → Bool)
    (fun _ _ _ => true)
    (fun _ z n bz bn sp nm => bz (sp ++ spine z) (nm ++ spineNamed z) && bn (sp ++ spine n) (nm ++ spineNamed n))
    (fun _ _ ba sp nm => ba sp nm)
    (fun f args rets sp nm => p sp nm (.call f args rets))
    (fun c f args sp nm => p sp nm (.callIf c f args))
    (fun x fs args rets sp nm => p sp nm (.dispatch x fs args rets))
    (fun _ _ _ => true)
    (fun _ _ => true)
    (fun _ _ b bs sp nm => b sp nm && bs sp nm)
    (fun _ _ => true)
    (fun a _ ba bas sp nm => ba (sp ++ spine a) (nm ++ spineNamed a) && bas sp nm) s

/-- `callsSpS` of a block. -/
noncomputable def callsSpL (p : List Atom → List V → Stmt → Bool) (ss : List Stmt) : List Atom → List V → Bool :=
  Stmt.rec_1 (motive_1 := fun _ => List Atom → List V → Bool) (motive_2 := fun _ => List Atom → List V → Bool)
    (motive_3 := fun _ => List Atom → List V → Bool)
    (fun _ _ _ => true)
    (fun _ z n bz bn sp nm => bz (sp ++ spine z) (nm ++ spineNamed z) && bn (sp ++ spine n) (nm ++ spineNamed n))
    (fun _ _ ba sp nm => ba sp nm)
    (fun f args rets sp nm => p sp nm (.call f args rets))
    (fun c f args sp nm => p sp nm (.callIf c f args))
    (fun x fs args rets sp nm => p sp nm (.dispatch x fs args rets))
    (fun _ _ _ => true)
    (fun _ _ => true)
    (fun _ _ b bs sp nm => b sp nm && bs sp nm)
    (fun _ _ => true)
    (fun a _ ba bas sp nm => ba (sp ++ spine a) (nm ++ spineNamed a) && bas sp nm) ss

/-- `callsSpS` of arms. -/
noncomputable def callsSpA (p : List Atom → List V → Stmt → Bool) (as : List (List Stmt)) : List Atom → List V → Bool :=
  Stmt.rec_2 (motive_1 := fun _ => List Atom → List V → Bool) (motive_2 := fun _ => List Atom → List V → Bool)
    (motive_3 := fun _ => List Atom → List V → Bool)
    (fun _ _ _ => true)
    (fun _ z n bz bn sp nm => bz (sp ++ spine z) (nm ++ spineNamed z) && bn (sp ++ spine n) (nm ++ spineNamed n))
    (fun _ _ ba sp nm => ba sp nm)
    (fun f args rets sp nm => p sp nm (.call f args rets))
    (fun c f args sp nm => p sp nm (.callIf c f args))
    (fun x fs args rets sp nm => p sp nm (.dispatch x fs args rets))
    (fun _ _ _ => true)
    (fun _ _ => true)
    (fun _ _ b bs sp nm => b sp nm && bs sp nm)
    (fun _ _ => true)
    (fun a _ ba bas sp nm => ba (sp ++ spine a) (nm ++ spineNamed a) && bas sp nm) as

/-- `v` set to `g^e` by an atom of `sp`. -/
def spConst (sp : List Atom) (v : V) (e : ℕ) : Bool :=
  sp.any fun
    | .const x w => vBeq x v && constOk w e
    | _ => false

/-- The constant an atom of `sp` sets `v` to. -/
def spWord (sp : List Atom) (v : V) : Option E :=
  sp.findSome? fun
    | .const x w => if vBeq x v then some w else none
    | _ => none

/-- `g⁻¹`. -/
def gInv : K := K.ofBits 0x800000000000000d

/-- `p` and `q` the same value, or products of the same two values by atoms of `sp`. -/
def spEqPtr (sp : List Atom) (p q : V) : Bool :=
  vBeq p q || sp.any fun
    | .mul p' u w => vBeq p' p && sp.any fun
      | .mul q' u' w' => vBeq q' q && vBeq u u' && vBeq w w'
      | _ => false
    | _ => false

/-- `x` and `y` one word on `sp`: the same value, or loads at one offset through equal pointers (`spEqPtr`). -/
def spEq (sp : List Atom) (x y : V) : Bool :=
  vBeq x y || sp.any fun
    | .load x' p o => vBeq x' x && sp.any fun
      | .load y' q o' => vBeq y' y && o == o' && spEqPtr sp p q
      | _ => false
    | _ => false

/-- A loop entry's guard `b`: `c + a1` with `c` set to `g^e` (`a1` up to `spEq`), or the sum of two
distinct constants. -/
def guardOk (sp : List Atom) (b a1 : V) (e : ℕ) : Bool :=
  sp.any fun
    | .add d x y => vBeq d b && ((spConst sp x e && spEq sp y a1) || (spConst sp y e && spEq sp x a1) ||
        match spWord sp x, spWord sp y with
        | some w1, some w2 => w1 != w2
        | _, _ => false)
    | _ => false

/-- Arm `j` and those after it: each callee no loop helper, of the size its arm lists. -/
def armsFit (tbl : List (FnId × ℕ × Bool × Option (Option ℕ) × ℕ)) (sizes : List ℕ) : List FnId → ℕ → Bool
  | [], _ => true
  | f :: fs, j => (match calFind tbl f with
      | some (m, lp, _) => sizes[j]? == some m && !lp
      | none => false) && armsFit tbl sizes fs (j + 1)

/-- **A frame hint fits a call statement at its site.** -/
noncomputable def frFits (X : AlignCtx) (n : ℕ) (ps : List V) (sp : List Atom) (nm : List V)
    (tbl : List (FnId × ℕ × Bool × Option (Option ℕ) × ℕ)) : Prover.Exec.Hint → Stmt → Bool
  | .alloc _ m, .call f args _ => match calFind tbl f with
    | some (k, lp, en, t) => (k == m && !lp) || (lp && match en, args with
      | some (some K), a0 :: _ => (spConst sp a0 0 && Nat.blt 0 K && K * k + t == m) ||
          (spConst sp a0 1 && Nat.blt 1 K && (K - 1) * k + t == m)
      | _, _ => false)
    | none => false
  | .allocArm _ sel sizes, .dispatch x fs _ _ =>
      X.locAt x.idx == sel && allocCellOk X n x &&
        ((ps.contains x && (X.extra.lookup x.idx).isNone) || sp.any (fun a ↦ (atomUses a).contains x) ||
          nm.contains x) &&
        Nat.blt sizes.length (2 ^ 28) && armsFit tbl sizes fs 0
  | .allocFrames _ size stop si tail, .callIf b f (a0 :: a1 :: _) => match calFind tbl f with
    | some (k, lp, en, t) => lp && en == some none && k == size && t == tail && X.locAt a1.idx == stop && allocCellOk X n a1 &&
        ((spConst sp a0 0 && si == 1 && guardOk sp b a1 0) || (spConst sp a0 1 && si == gInv && guardOk sp b a1 1))
    | none => false
  | _, _ => false

/-- `l.contains x` by the recursor and raw comparisons (`hasV_eq`). -/
noncomputable def hasV (x : V) (l : List V) : Bool := ListK.anyK l (vBeq x)

/-- `frFits` with the values' memberships by `hasV` (`frFitsK_eq`), for the kernel. -/
noncomputable def frFitsK (X : AlignCtx) (n : ℕ) (ps : List V) (sp : List Atom) (nm : List V)
    (tbl : List (FnId × ℕ × Bool × Option (Option ℕ) × ℕ)) (h : Prover.Exec.Hint) (st : Stmt) : Bool :=
  match h, st with
  | .allocArm _ sel sizes, .dispatch x fs _ _ =>
      X.locAt x.idx == sel && allocCellOk X n x &&
        ((hasV x ps && (X.extra.lookup x.idx).isNone) ||
          ListK.anyK sp (fun a ↦ hasV x (atomUses a)) || hasV x nm) &&
        Nat.blt sizes.length (2 ^ 28) && armsFit tbl sizes fs 0
  | h, st => frFits X n ps sp nm tbl h st

/-- **The frame hints' sizes check** of a function: its context, frame size, listed callees,
parameters, body and advice. -/
noncomputable def frChk (X : AlignCtx) (n : ℕ) (cs : List ℕ) (ps : List V) (body : List Stmt)
    (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) : Bool :=
  (frames X d).isEmpty || (cs.all (fun c ↦ Nat.ble 1 c && Nat.blt c nFns) &&
    callsSpL (fun sp nm st ↦ (frames X d).all fun q ↦ match allocPtr q.2 with
      | some p => (X.siteAt p (stArgs st) (stRets st)).isNone || frFits X n ps sp nm (calTbl cs) q.2 st
      | none => true) body (spine body) (spineNamed body))

/-- The frame hints `fr` with their call sites. -/
noncomputable def frSites (X : AlignCtx) (fr : List (ℕ × Prover.Exec.Hint)) : List (BytecodeLevel.Site × Prover.Exec.Hint) :=
  fr.filterMap fun q ↦ (allocPtr q.2).bind fun p ↦ (getF X.sites p).map fun s ↦ (s, q.2)

/-- `frChk` with the frame hints' call sites read once, over the callees' facts `tbl`, the frame hints
from `allocHintsK`. -/
noncomputable def frChkT (X : AlignCtx) (n : ℕ) (cs : List ℕ) (tbl : List (FnId × ℕ × Bool × Option (Option ℕ) × ℕ))
    (ps : List V) (body : List Stmt) (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) : Bool :=
  Exec.listSeq ((allocHintsK d).filter fun q ↦ isFrame X q.2) fun frs ↦
  frs.isEmpty || (cs.all (fun c ↦ Nat.ble 1 c && Nat.blt c nFns) &&
    Exec.listSeq (frSites X frs) fun fr ↦ Exec.listSeq tbl fun tbl ↦
    callsSpL (fun sp nm st ↦ fr.all fun q ↦
      !(BytecodeLevel.natsBeqOn V.idx q.1.args (stArgs st) && BytecodeLevel.natsBeqOn V.idx q.1.rets (stRets st)) ||
        frFitsK X n ps sp nm tbl q.2 st)
      body (spine body) (spineNamed body))

end

public section

theorem hasV_eq (x : V) (l : List V) : hasV x l = l.contains x := by
  rw [hasV, ListK.anyK_eq]
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.any_cons, ih, List.contains_cons]
    congr 1
    exact Bool.eq_iff_iff.mpr (by rw [vBeq_iff, beq_iff_eq])

theorem frFitsK_eq (X : AlignCtx) (n : ℕ) (ps : List V) (sp : List Atom) (nm : List V)
    (tbl : List (FnId × ℕ × Bool × Option (Option ℕ) × ℕ)) : frFitsK X n ps sp nm tbl = frFits X n ps sp nm tbl := by
  funext h st
  cases h <;> cases st <;> try rfl
  simp only [frFitsK, frFits, hasV_eq, ListK.anyK_eq]

/-- **`frChk` from its fast form** over the listed callees' table. -/
theorem frChk_of_tbl {X : AlignCtx} {n : ℕ} {cs : List ℕ} {ps : List V} {body : List Stmt}
    {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)} (h : frChkT X n cs (calTbl cs) ps body d = true) :
    frChk X n cs ps body d = true := by
  rw [← h]
  simp only [frChk, frChkT, Exec.listSeq_eq, frSites, List.all_filterMap, allocHintsK_eq, frames,
    frFitsK_eq, BytecodeLevel.natsBeqOn_eq]
  congr; funext sp nm st; congr; funext q
  rcases allocPtr q.2 with _ | p
  · rfl
  simp only [Option.bind_some, AlignCtx.siteAt]
  rcases getF X.sites p with _ | s
  · rfl
  dsimp only [Option.map_some]
  cases s.args == (stArgs st).map (·.idx) && s.rets == (stRets st).map (·.idx) <;> rfl

end

end LeanVM.Guest.Bridge
