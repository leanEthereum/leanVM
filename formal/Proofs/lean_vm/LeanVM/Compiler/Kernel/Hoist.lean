/-
  LeanVM.Compiler.Kernel.Hoist

  `hoistFn` in a form the kernel evaluates in about linear time on a function with no late
  `HeapBuf`, and its equality with `hoistFn`.
-/

module

public import LeanVM.Compiler.Hoist
public import LeanVM.Compiler.Kernel.Trie
public import LeanVM.Compiler.Kernel.Seq

/-!
# Hoisting, for the kernel

The kernel evaluates an `Array` as the list it wraps, so `shapeOf`'s appends and `CodeShape.path`'s
reads walk the arrays built so far, quadratic in the function's length. `shapeOfK` builds the same
shape at the end of lists (`Rev`, `shapeOfK_toShape`), and `hoistFnK` reads the instructions'
paths from a trie (`listAt`): when no `HeapBuf` reservation is late (`lateSitesK`, which is
`lateSites`), the pass leaves the code as `emitFn` gives it (`hoistFn_of_lateFree`); otherwise
`hoistFnK` is `hoistFn`. `hoistFnK_eq`: they agree on every function. The cells written before the
hoisting point are read by `writtenInK`, which keeps its loop's writes in chunks (`writtenInG_eq_K`).
-/

namespace LeanVM.Compiler

open LeanVM.Core

@[expose] public section

/-! ## The shape at the end of lists -/

/-- `CodeShape`, its lists built at their end. -/
structure ShapeK where
  paths : Rev CodePath := {}
  starts : Rev Nat := {}
  arms : Rev Nat := {}
  rets : Rev Nat := {}
  top : Nat := 0

namespace ShapeK

/-- The shape it holds. -/
def toShape (s : ShapeK) : CodeShape :=
  ⟨s.paths.toList.toArray, s.starts.toList.toArray, s.arms.toList.toArray, s.rets.toList.toArray, s.top⟩

/-- `CodeShape.push`. -/
def push (s : ShapeK) (p : CodePath) (n : Nat) : ShapeK :=
  { s with paths := s.paths.appendList (List.replicate n p),
           starts := s.starts.appendList (List.replicate n s.top) }

/-- `CodeShape.branch`. -/
def branch (s : ShapeK) (n : Nat) : Nat × ShapeK := (s.arms.size, { s with arms := s.arms.push n })

theorem toShape_push (s : ShapeK) (p : CodePath) (n : Nat) :
    (s.push p n).toShape = s.toShape.push p n := by
  simp [toShape, push, CodeShape.push]

theorem branch_fst (s : ShapeK) (n : Nat) : (s.branch n).1 = (s.toShape.branch n).1 := by
  simp [branch, CodeShape.branch, toShape, Rev.size_eq_length]

theorem toShape_branch (s : ShapeK) (n : Nat) : (s.branch n).2.toShape = (s.toShape.branch n).2 := by
  simp [branch, CodeShape.branch, toShape]

theorem toShape_ret (s : ShapeK) (k : Nat) :
    ({ s with rets := s.rets.push (s.paths.size + k) } : ShapeK).toShape =
      { s.toShape with rets := s.toShape.rets.push (s.toShape.paths.size + k) } := by
  simp [toShape, Rev.size_eq_length]

end ShapeK

mutual
/-- `shapeStmt`. -/
def shapeStmtK (p : CodePath) : PStmt → ShapeK → ShapeK
  | .ite _ _ _ _ zero hasElse _ _ nonzero, s =>
      let (b, s) := (s.push p 2).branch 2
      let s := shapeBlockK (p ++ [(b, 0)]) zero s
      if hasElse then shapeBlockK (p ++ [(b, 1)]) nonzero (s.push (p ++ [(b, 0)]) 2) else s
  | .chain _ _ _ _ _ _ _ stages, s => shapeStagesK p stages (s.push p 3)
  | .ret _ _, s => ({ s with rets := s.rets.push (s.paths.size + 0) }).push p 1
  | .halt _ _ _, s => ({ s with rets := s.rets.push (s.paths.size + 1) }).push p 2
  | st, s => s.push p (stmtSize st)

/-- `shapeBlock`. -/
def shapeBlockK (p : CodePath) : List PStmt → ShapeK → ShapeK
  | [], s => s
  | st :: sts, s => shapeBlockK p sts (shapeStmtK p st s)

/-- `shapeArms`. -/
def shapeArmsK (p : CodePath) (b : Nat) : List (List PStmt) → Nat → ShapeK → ShapeK
  | [], _, s => s
  | a :: as, j, s => shapeArmsK p b as (j + 1) (shapeBlockK (p ++ [(b, j)]) a s)

/-- `shapeStages`. -/
def shapeStagesK (p : CodePath) : List (List (List PStmt)) → ShapeK → ShapeK
  | [], s => s
  | st :: sts, s =>
      let (b, s) := s.branch st.length
      shapeStagesK p sts (shapeArmsK p b st 0 s)
end

/-- `shapeTop`. -/
def shapeTopK : List PStmt → ShapeK → ShapeK
  | [], s => s
  | st :: sts, s => shapeTopK sts (shapeStmtK [] st { s with top := s.paths.size })

/-- `shapeOf`. -/
def shapeOfK (pf : PFn) : ShapeK := shapeTopK pf.body {}

mutual
theorem shapeStmtK_toShape (p : CodePath) :
    ∀ (st : PStmt) (s : ShapeK), (shapeStmtK p st s).toShape = shapeStmt p st s.toShape
  | .op h o, s => by rw [shapeStmtK, shapeStmt, ShapeK.toShape_push] <;> simp
  | .ite h c bd sfp zero hasElse ed one nonzero, s => by
      rw [shapeStmtK, shapeStmt]
      simp only [ShapeK.branch_fst, ShapeK.toShape_push]
      cases hasElse
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [shapeBlockK_toShape, ShapeK.toShape_branch, ShapeK.toShape_push]
      · simp only [↓reduceIte]
        rw [shapeBlockK_toShape, ShapeK.toShape_push, shapeBlockK_toShape, ShapeK.toShape_branch,
          ShapeK.toShape_push]
  | .chain h join x entry one sfp firsts stages, s => by
      rw [shapeStmtK, shapeStmt, shapeStagesK_toShape, ShapeK.toShape_push]
  | .call h c, s => by rw [shapeStmtK, shapeStmt, ShapeK.toShape_push] <;> simp
  | .loopNext h callee nfp entry oc one args consts, s => by
      rw [shapeStmtK, shapeStmt, ShapeK.toShape_push] <;> simp
  | .dispatch h callees nfp joinCell x entry one first args rets, s => by
      rw [shapeStmtK, shapeStmt, ShapeK.toShape_push] <;> simp
  | .ret h one, s => by
      rw [shapeStmtK, shapeStmt, ShapeK.toShape_push, ShapeK.toShape_ret]
      rfl
  | .halt h one dest, s => by
      rw [shapeStmtK, shapeStmt, ShapeK.toShape_push, ShapeK.toShape_ret]

theorem shapeBlockK_toShape (p : CodePath) :
    ∀ (b : List PStmt) (s : ShapeK), (shapeBlockK p b s).toShape = shapeBlock p b s.toShape
  | [], s => by rw [shapeBlockK, shapeBlock]
  | st :: sts, s => by
      rw [shapeBlockK, shapeBlock, shapeBlockK_toShape p sts, shapeStmtK_toShape p st]

theorem shapeArmsK_toShape (p : CodePath) (b : Nat) :
    ∀ (as : List (List PStmt)) (j : Nat) (s : ShapeK),
      (shapeArmsK p b as j s).toShape = shapeArms p b as j s.toShape
  | [], j, s => by rw [shapeArmsK, shapeArms]
  | a :: as, j, s => by
      rw [shapeArmsK, shapeArms, shapeArmsK_toShape p b as, shapeBlockK_toShape]

theorem shapeStagesK_toShape (p : CodePath) :
    ∀ (ss : List (List (List PStmt))) (s : ShapeK),
      (shapeStagesK p ss s).toShape = shapeStages p ss s.toShape
  | [], s => by rw [shapeStagesK, shapeStages]
  | st :: sts, s => by
      rw [shapeStagesK, shapeStages]
      simp only [ShapeK.branch_fst]
      rw [shapeStagesK_toShape p sts, shapeArmsK_toShape, ShapeK.toShape_branch]
end

theorem shapeTopK_toShape :
    ∀ (b : List PStmt) (s : ShapeK), (shapeTopK b s).toShape = shapeTop b s.toShape
  | [], s => by rw [shapeTopK, shapeTop]
  | st :: sts, s => by
      rw [shapeTopK, shapeTop, shapeTopK_toShape sts, shapeStmtK_toShape]
      simp [ShapeK.toShape, Rev.size_eq_length]

/-- **`shapeOfK` builds `shapeOf`.** -/
theorem shapeOfK_toShape (pf : PFn) : (shapeOfK pf).toShape = shapeOf pf := by
  rw [shapeOfK, shapeOf, shapeTopK_toShape]
  rfl

/-! ## Late reservations, the paths read from a trie -/

/-- `CodeShape.runsOnTo`, the paths given by `path`, the `return` jumps by `rets`. -/
def runsOnToK (path : Nat → CodePath) (rets : List Nat) (a b : Nat) : Bool :=
  !pathsApart (path a) (path b) &&
    !rets.any fun r => a ≤ r && r < b && (path r).isPrefixOf (path a)

/-- `lateSites`, the paths given by `path`, the `return` jumps by `rets`. -/
def lateSitesK (path : Nat → CodePath) (rets : List Nat) (sites : List ResSite) : List ResSite :=
  let frames := sites.filter (·.frame)
  sites.filter fun x => !x.frame && frames.any fun f => codeBefore (f.i, f.j) (x.i, x.j) && runsOnToK path rets f.i x.i

/-- `sitesOf`, on a list. -/
def sitesOfL (hs : List (List LHint)) : List ResSite :=
  hs.zipIdx.flatMap fun (l, i) =>
    l.zipIdx.filterMap fun (h, j) => (reservation h).map fun (ptr, frame) => ⟨i, j, ptr, frame⟩

theorem lateSites_eq (s : CodeShape) (sites : List ResSite) :
    lateSites s sites = lateSitesK s.path s.rets.toList sites := by
  simp only [lateSites, lateSitesK, CodeShape.runsOnTo, runsOnToK, Array.any_toList]

/-- The path of instruction `i` of `s`, read from the trie of the paths (`listAt`). -/
def pathOf (s : ShapeK) : Nat → CodePath := listAt s.paths.toList []

theorem pathOf_eq (s : ShapeK) : pathOf s = s.toShape.path := by
  funext i
  simp [pathOf, listAt_eq, CodeShape.path, ShapeK.toShape, Array.getD_eq_getD_getElem?,
    List.getD_eq_getElem?_getD]

/-- Whether no `HeapBuf` reservation of `pf`'s code as `emitFn` gives it is late. -/
def lateFreeK (pf : PFn) : Bool :=
  let s := shapeOfK pf
  (lateSitesK (pathOf s) s.rets.toList
    (sitesOfL ((emitFn pf).1.code.toList.map (·.hints)))).isEmpty

theorem lateFreeK_eq (pf : PFn) :
    lateFreeK pf = (lateSites (shapeOf pf) (sitesOf ((emitFn pf).1.code.map (·.hints)))).isEmpty := by
  rw [lateFreeK, lateSites_eq, ← shapeOfK_toShape, pathOf_eq]
  simp [sitesOf, sitesOfL, ShapeK.toShape]

theorem withHints_self (code : Array LInstr) : withHints code (code.map (·.hints)) = code := by
  apply Array.ext
  · simp [withHints]
  · intro i h1 h2
    simp [withHints, Array.getElem?_eq_getElem h2]

/-- **With no late `HeapBuf`, the pass leaves the code as `emitFn` gives it.** -/
theorem hoistFn_of_lateFree {n : Nat} {pf : PFn} (h : lateFreeK pf = true) :
    hoistFn n pf = .ok (emitFn pf).1 := by
  rw [lateFreeK_eq, List.isEmpty_iff] at h
  unfold hoistFn hoistHints moveLate
  simp [h, pure, Except.pure, withHints_self]

/-! ## Moving the late reservations, by index from tries -/

/-- What `moveLate` reads of a shape: each instruction's path, the start of the statement at depth
`0` holding it, each branch's arms, the `return` jumps, the deepest path's length. -/
structure ShapeR where
  path : Nat → CodePath
  start : Nat → Nat
  arm : Nat → Nat
  rets : List Nat
  depth : Nat

/-- What `moveLate` reads of `s`, from its arrays. -/
def CodeShape.reader (s : CodeShape) : ShapeR :=
  ⟨s.path, fun i => s.starts.getD i 0, fun b => s.arms.getD b 0, s.rets.toList,
    s.paths.foldl (fun n p => max n p.length) 0⟩

/-- The longest of the paths `ps`, `n` if longer, by the recursor: each length compared by
`Nat.ble`, the running maximum evaluated at each step. -/
noncomputable def depthK (ps : List CodePath) (n : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun n => n)
    (fun p _ ih n => natSeqK (Bool.rec n p.length (Nat.ble n p.length)) ih) ps n

theorem depthK_eq : ∀ (ps : List CodePath) (n : Nat),
    depthK ps n = ps.foldl (fun n p => max n p.length) n
  | [], _ => rfl
  | p :: ps, n => by
      have hm : Bool.rec n p.length (Nat.ble n p.length) = max n p.length := by
        rw [Nat.max_def]
        cases h : Nat.ble n p.length
        · have : ¬ n ≤ p.length := fun hle => by simp [Nat.ble_eq.mpr hle] at h
          simp only [this, ↓reduceIte]
        · simp only [Nat.ble_eq.mp h, ↓reduceIte]
      change natSeqK _ (depthK ps) = _
      rw [natSeqK_eq, hm, depthK_eq ps, List.foldl_cons]

/-- `depthK`, compiled. -/
def depthC (ps : List CodePath) (n : Nat) : Nat := ps.foldl (fun n p => max n p.length) n

@[csimp] theorem depthK_eq_depthC : @depthK = @depthC := by
  funext ps n
  exact depthK_eq ps n

/-- What `moveLate` reads of `s`, from tries, the deepest path's length evaluated once. -/
def ShapeK.reader (s : ShapeK) : ShapeR :=
  natSeqK (depthK s.paths.toList 0) fun d =>
    ⟨pathOf s, listAt s.starts.toList 0, listAt s.arms.toList 0, s.rets.toList, d⟩

theorem ShapeK.reader_eq (s : ShapeK) : s.reader = s.toShape.reader := by
  simp only [ShapeK.reader, natSeqK_eq, depthK_eq, CodeShape.reader, pathOf_eq]
  simp only [ShapeK.toShape, Array.getD_eq_getD_getElem?, ShapeR.mk.injEq, List.getElem?_toArray]
  refine ⟨trivial, ?_, ?_, trivial, by simp⟩ <;> funext i <;> simp [listAt_eq, List.getD_eq_getElem?_getD]

/-- `runEnd`, the paths given by `path`. -/
def runEndG (path : Nat → CodePath) (level : Nat) (x : Nat × Nat) (k hi : Nat) : Nat :=
  ((List.range' k (hi - k)).find? fun e => (path e)[level]? != some x).getD hi

/-- `writtenIn`, the shape read by `R`, the code by `codeAt`, its loop over a list (the kernel does
not unfold `Std.Range`'s, by well-founded recursion). -/
def writtenInG (R : ShapeR) (codeAt : Nat → LInstr) : Nat → Nat → Nat → Nat → List Cell
  | 0, _, _, _ => []
  | fuel + 1, lo, hi, level => Id.run do
      let mut out : List Cell := []
      let mut arms : ArmWrites := []
      let mut k := lo
      for _ in List.range' lo (hi - lo) do
        if hi ≤ k then break
        match (R.path k)[level]? with
        | none =>
            let ins := codeAt k
            out := out ++ ins.hints.flatMap hintWrites ++ touched ins.op
            k := k + 1
        | some x =>
            let e := runEndG R.path level x k hi
            arms := arms.add x.1 x.2 (writtenInG R codeAt fuel k e (level + 1))
            k := e
      return arms.foldl (fun acc (b, as) => acc ++ ArmWrites.every (R.arm b) as) out

theorem writtenIn_eq (s : CodeShape) (code : Array LInstr) : ∀ fuel lo hi level,
    writtenIn s code fuel lo hi level = writtenInG s.reader (fun k => code.getD k default) fuel lo hi level
  | 0, _, _, _ => by rw [writtenIn, writtenInG]
  | fuel + 1, lo, hi, level => by
      rw [writtenIn, writtenInG]
      simp only [writtenIn_eq s code fuel, Std.Legacy.Range.forIn_eq_forIn_range',
        Std.Legacy.Range.size, Nat.add_sub_cancel, Nat.div_one]
      rfl

/-- `writtenInG`'s loop: the writes at the level read in chunks, latest first (`outR`). -/
def writtenLoop (R : ShapeR) (codeAt : Nat → LInstr) (sub : Nat → Nat → List Cell) (hi level : Nat) :
    List Nat → List (List Cell) → ArmWrites → Nat → List (List Cell) × ArmWrites
  | [], outR, arms, _ => (outR, arms)
  | _ :: rest, outR, arms, k =>
      if hi ≤ k then (outR, arms)
      else match (R.path k)[level]? with
        | none =>
            let ins := codeAt k
            writtenLoop R codeAt sub hi level rest ((ins.hints.flatMap hintWrites ++ touched ins.op) :: outR) arms (k + 1)
        | some x =>
            let e := runEndG R.path level x k hi
            writtenLoop R codeAt sub hi level rest outR (arms.add x.1 x.2 (sub k e)) e

/-- **`writtenInG`, linear in the kernel**: its loop's writes kept in chunks, latest first, flattened once;
`writtenInG`'s `out ++ …` copies them at every instruction. -/
def writtenInK (R : ShapeR) (codeAt : Nat → LInstr) : Nat → Nat → Nat → Nat → List Cell
  | 0, _, _, _ => []
  | fuel + 1, lo, hi, level =>
      let r := writtenLoop R codeAt (fun k e => writtenInK R codeAt fuel k e (level + 1)) hi level
        (List.range' lo (hi - lo)) [] [] lo
      r.2.foldl (fun acc (b, as) => acc ++ ArmWrites.every (R.arm b) as) r.1.reverse.flatten

/-- `writtenInG`'s loop body. -/
def writtenBody (R : ShapeR) (codeAt : Nat → LInstr) (sub : Nat → Nat → List Cell) (hi level : Nat) (_ : Nat)
    (s : List Cell × ArmWrites × Nat) : Id (ForInStep (List Cell × ArmWrites × Nat)) :=
  if hi ≤ s.2.2 then pure (.done (s.1, s.2.1, s.2.2))
  else match (R.path s.2.2)[level]? with
    | none => pure (.yield (s.1 ++ List.flatMap hintWrites (codeAt s.2.2).hints ++ touched (codeAt s.2.2).op,
        s.2.1, s.2.2 + 1))
    | some x => pure (.yield (s.1, s.2.1.add x.1 x.2 (sub s.2.2 (runEndG R.path level x s.2.2 hi)),
        runEndG R.path level x s.2.2 hi))

theorem writtenLoop_eq (R : ShapeR) (codeAt : Nat → LInstr) (sub : Nat → Nat → List Cell) (hi level : Nat) :
    ∀ (l : List Nat) (outR : List (List Cell)) (arms : ArmWrites) (k : Nat),
      (forIn (m := Id) l (outR.reverse.flatten, arms, k) (writtenBody R codeAt sub hi level)).1 =
          (writtenLoop R codeAt sub hi level l outR arms k).1.reverse.flatten ∧
        (forIn (m := Id) l (outR.reverse.flatten, arms, k) (writtenBody R codeAt sub hi level)).2.1 =
          (writtenLoop R codeAt sub hi level l outR arms k).2
  | [], _, _, _ => ⟨rfl, rfl⟩
  | _ :: rest, outR, arms, k => by
    by_cases h : hi ≤ k
    · simp only [List.forIn_cons, writtenBody, writtenLoop, h, ite_true]
      exact ⟨rfl, rfl⟩
    · cases hp : (R.path k)[level]? with
      | none =>
        have ih := writtenLoop_eq R codeAt sub hi level rest
          ((List.flatMap hintWrites (codeAt k).hints ++ touched (codeAt k).op) :: outR) arms (k + 1)
        simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] at ih
        simpa [List.forIn_cons, writtenBody, writtenLoop, h, hp, List.append_assoc] using ih
      | some x =>
        have ih := writtenLoop_eq R codeAt sub hi level rest outR
          (arms.add x.1 x.2 (sub k (runEndG R.path level x k hi))) (runEndG R.path level x k hi)
        simpa [List.forIn_cons, writtenBody, writtenLoop, h, hp] using ih

theorem writtenInG_eq_K (R : ShapeR) (codeAt : Nat → LInstr) : ∀ fuel lo hi level,
    writtenInG R codeAt fuel lo hi level = writtenInK R codeAt fuel lo hi level
  | 0, _, _, _ => by rw [writtenInG, writtenInK]
  | fuel + 1, lo, hi, level => by
      rw [writtenInG, writtenInK]
      simp only [writtenInG_eq_K R codeAt fuel]
      have h := writtenLoop_eq R codeAt (fun k e => writtenInK R codeAt fuel k e (level + 1)) hi level
        (List.range' lo (hi - lo)) [] [] lo
      simp only [List.reverse_nil, List.flatten_nil] at h
      show List.foldl _ (forIn (m := Id) (List.range' lo (hi - lo)) ([], [], lo)
          (writtenBody R codeAt (fun k e => writtenInK R codeAt fuel k e (level + 1)) hi level)).1
        (forIn (m := Id) (List.range' lo (hi - lo)) ([], [], lo)
          (writtenBody R codeAt (fun k e => writtenInK R codeAt fuel k e (level + 1)) hi level)).2.1 = _
      rw [h.1, h.2]
/-- `constantExponent`, the shape read by `R`, the code by `codeAt`. -/
def constantExponentG (R : ShapeR) (codeAt : Nat → LInstr) (cell i : Nat) : Option Nat :=
  let set := (List.range i).findSome? fun k =>
    match (codeAt k).op with
    | .set o (.const c0 c1 c2) => if o == cell && (R.path k).isEmpty then some (c0, c1, c2) else none
    | _ => none
  set.bind (smallLog loopLogLimit)

/-- `sizedBy`, the shape read by `R`, the code by `codeAt`. -/
def sizedByG (R : ShapeR) (codeAt : Nat → LInstr) (written : List Cell) (h : LHint) (i : Nat) :
    Option LHint :=
  match h with
  | .resolved (.allocDyn ptr size) =>
      if written.contains size then some h
      else (constantExponentG R codeAt size i).map fun k => .resolved (.alloc ptr k)
  | _ => some h

theorem sizedBy_eq (s : CodeShape) (code : Array LInstr) :
    sizedBy s code = sizedByG s.reader (fun k => code.getD k default) := rfl

/-- `moveHints`, on lists. -/
def moveHintsL (hs : List (List LHint)) (late : List ResSite) (moved : List LHint) (at_ : Nat × Nat) :
    List (List LHint) :=
  let kept := hs.zipIdx.map fun (l, i) =>
    (l.zipIdx.filter fun (_, j) => !late.any fun x => x.i == i && x.j == j).map (·.1)
  let l := kept.getD at_.1 []
  kept.set at_.1 (l.take at_.2 ++ moved ++ l.drop at_.2)

theorem moveHints_eq (hs : Array (List LHint)) (late : List ResSite) (moved : List LHint)
    (at_ : Nat × Nat) : moveHints hs late moved at_ = ⟨moveHintsL hs.toList late moved at_⟩ := by
  apply Array.toList_inj.mp
  simp only [moveHints, moveHintsL, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds,
    Array.toList_mapIdx, List.mapIdx_eq_zipIdx_map, Array.getD_eq_getD_getElem?,
    List.getD_eq_getElem?_getD, ← Array.getElem?_toList]

/-- `moveLate`, the shape read by `R`, the code by `codeAt`, the hints `hs` by `hsAt`. -/
def moveLateG (R : ShapeR) (codeAt : Nat → LInstr) (hsAt : Nat → List LHint) (argCells : Nat)
    (hs : Array (List LHint)) : Except String (Array (List LHint)) := do
  let sites := sitesOf hs
  let late := lateSitesK R.path R.rets sites
  if late.isEmpty then return hs
  let some first := sites.find? (·.frame) | throw "a HeapBuf follows no call"
  let at_ : Nat × Nat :=
    if (R.path first.i).isEmpty then (first.i, first.j)
    else
      let st := R.start first.i
      (st, (hsAt st).length)
  for x in late do
    let stays := sites.find? fun y => !y.frame && !codeBefore (y.i, y.j) at_ && codeBefore (y.i, y.j) (x.i, x.j) &&
      !late.any (fun m => m.i == y.i && m.j == y.j) && runsOnToK R.path R.rets y.i x.i
    if let some y := stays then
      throw s!"the HeapBuf in cell {x.ptr} follows the function's first call (instruction {first.i}), \
        so it is allocated before the statement holding that call, which would put it ahead of the \
        HeapBuf in cell {y.ptr}: allocate it before that statement, or move the code from it on into \
        a function of its own"
  let written := writtenInK R codeAt (R.depth + 1) 0 at_.1 0 ++
    cellRun 2 argCells ++ ((hsAt at_.1).take at_.2).flatMap hintWrites
  let mut moved : List LHint := []
  for x in late do
    let reached := (R.path x.i).isEmpty && !R.rets.any fun r => at_.1 ≤ r && r < x.i
    let sized := if reached then sizedByG R codeAt written ((hsAt x.i)[x.j]?.getD default) x.i else none
    match sized with
    | some h => moved := moved ++ [h]
    | none =>
        throw s!"the HeapBuf in cell {x.ptr} follows the function's first call (instruction \
          {first.i}): it must be allocated on every path, its size computed before that call"
  return ⟨moveHintsL hs.toList late moved at_⟩

theorem runsOnTo_eq (s : CodeShape) : s.runsOnTo = runsOnToK s.path s.rets.toList := by
  funext a b
  simp only [CodeShape.runsOnTo, runsOnToK, Array.any_toList]

theorem moveLate_eq (s : CodeShape) (argCells : Nat) (code : Array LInstr) (hs : Array (List LHint)) :
    moveLate s argCells code hs =
      moveLateG s.reader (fun k => code.getD k default) (fun i => hs.getD i []) argCells hs := by
  unfold moveLate moveLateG
  simp only [lateSites_eq, runsOnTo_eq, writtenIn_eq, writtenInG_eq_K, sizedBy_eq, moveHints_eq, hintAt,
    ← Array.any_toList]
  rfl

/-- `hoistHints`, the shape read by `R`, the code `cs` by `codeAt`. -/
def hoistHintsG (R : ShapeR) (codeAt : Nat → LInstr) (cs : List LInstr) (argCells : Nat) :
    Except String (Array (List LHint)) :=
  match moveLateG R codeAt (fun i => (codeAt i).hints) argCells ⟨cs.map (·.hints)⟩ with
  | .error e => .error e
  | .ok hs =>
      if hs.size == cs.length && (lateSitesK R.path R.rets (sitesOf hs)).isEmpty then .ok hs
      else .error "a HeapBuf still follows a call"

theorem hoistHints_eq (s : CodeShape) (argCells : Nat) (code : Array LInstr) :
    hoistHints s argCells code =
      hoistHintsG s.reader (fun k => code.getD k default) code.toList argCells := by
  have hm : code.map (·.hints) = ⟨code.toList.map (·.hints)⟩ := by
    apply Array.toList_inj.mp
    simp
  have hg : (fun i => (code.map (·.hints)).getD i []) = fun i => (code.getD i default).hints := by
    funext i
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases code[i]? <;> rfl
  unfold hoistHints hoistHintsG
  rw [moveLate_eq, hg, hm]
  simp only [lateSites_eq, Array.length_toList]
  rfl

theorem hoistHintsG_size {R : ShapeR} {codeAt : Nat → LInstr} {cs : List LInstr} {n : Nat}
    {hs : Array (List LHint)} (h : hoistHintsG R codeAt cs n = .ok hs) : hs.size = cs.length := by
  unfold hoistHintsG at h
  split at h
  · cases h
  · split at h
    · next hc =>
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact hc.1
    · cases h

/-- `withHints`, on lists of one length. -/
def withHintsL (cs : List LInstr) (hs : List (List LHint)) : List LInstr :=
  List.zipWith (fun ins h => { ins with hints := h }) cs hs

theorem withHints_eq {code : Array LInstr} {hs : Array (List LHint)} (h : hs.size = code.size) :
    withHints code hs = ⟨withHintsL code.toList hs.toList⟩ := by
  apply Array.ext
  · simp [withHints, withHintsL, h]
  · intro i h1 h2
    simp [withHints, withHintsL, Array.getElem?_eq_getElem (h ▸ (by simpa [withHints] using h1) : i < hs.size)]

/-- `hoistFn`, by index from tries. -/
def hoistFnR (argCells : Nat) (pf : PFn) : Except String Lowered :=
  match hoistHintsG (shapeOfK pf).reader (listAt (emitFn pf).1.code.toList default) (emitFn pf).1.code.toList
      argCells with
  | .error e => .error s!"in {pf.id}: {e}"
  | .ok hs => .ok { (emitFn pf).1 with code := ⟨withHintsL (emitFn pf).1.code.toList hs.toList⟩ }

theorem hoistFnR_eq (argCells : Nat) (pf : PFn) : hoistFnR argCells pf = hoistFn argCells pf := by
  have hc : listAt (emitFn pf).1.code.toList default = fun k => (emitFn pf).1.code.getD k default := by
    funext k
    simp [listAt_eq, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  unfold hoistFnR hoistFn
  dsimp only
  rw [hc, ShapeK.reader_eq, shapeOfK_toShape, ← hoistHints_eq]
  split
  · next e he => rw [he]
  · next hs hh =>
    rw [hh]
    have hsz := hoistHintsG_size (hoistHints_eq _ _ _ ▸ hh)
    dsimp only
    rw [withHints_eq (by simpa using hsz)]

/-- **The pass on one function**, for the kernel: `emitFn`'s code where no `HeapBuf` is late, else
`hoistFnR`. -/
def hoistFnK (argCells : Nat) (pf : PFn) : Except String Lowered :=
  if lateFreeK pf then .ok (emitFn pf).1 else hoistFnR argCells pf

/-- **`hoistFnK` is `hoistFn`.** -/
theorem hoistFnK_eq (argCells : Nat) (pf : PFn) : hoistFnK argCells pf = hoistFn argCells pf := by
  unfold hoistFnK
  split
  · next h => exact (hoistFn_of_lateFree h).symm
  · exact hoistFnR_eq argCells pf

end
end LeanVM.Compiler
