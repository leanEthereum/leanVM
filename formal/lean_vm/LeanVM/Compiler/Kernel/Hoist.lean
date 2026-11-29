/-
  LeanVM.Compiler.Kernel.Hoist

  `hoistFn` in a form the kernel evaluates in about linear time on a function with no late
  `HeapBuf`, and its equality with `hoistFn`.
-/

module

public import LeanVM.Compiler.Hoist
public import LeanVM.Compiler.Kernel.Trie

/-!
# Hoisting, for the kernel

The kernel evaluates an `Array` as the list it wraps, so `shapeOf`'s appends and `CodeShape.path`'s
reads walk the arrays built so far, quadratic in the function's length. `shapeOfK` builds the same
shape at the end of lists (`Rev`, `shapeOfK_toShape`), and `hoistFnK` reads the instructions'
paths from a trie (`NMap.ofList`): when no `HeapBuf` reservation is late (`lateSitesK`, which is
`lateSites`), the pass leaves the code as `emitFn` gives it (`hoistFn_of_lateFree`); otherwise
`hoistFnK` is `hoistFn`. `hoistFnK_eq`: they agree on every function.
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

/-- The paths of the instructions of `s`, by index. -/
def pathsK (s : ShapeK) : NMap CodePath := NMap.ofList s.paths.toList

/-- Path `i`, read from the trie `t`. -/
def pathAt (t : NMap CodePath) (i : Nat) : CodePath := (t.get? i).getD []

theorem pathAt_pathsK (s : ShapeK) : pathAt (pathsK s) = s.toShape.path := by
  funext i
  simp [pathAt, pathsK, NMap.get?_ofList, CodeShape.path, ShapeK.toShape, Array.getD_eq_getD_getElem?]

/-- Whether no `HeapBuf` reservation of `pf`'s code as `emitFn` gives it is late. -/
def lateFreeK (pf : PFn) : Bool :=
  let s := shapeOfK pf
  (lateSitesK (pathAt (pathsK s)) s.rets.toList
    (sitesOfL ((emitFn pf).1.code.toList.map (·.hints)))).isEmpty

theorem lateFreeK_eq (pf : PFn) :
    lateFreeK pf = (lateSites (shapeOf pf) (sitesOf ((emitFn pf).1.code.map (·.hints)))).isEmpty := by
  rw [lateFreeK, lateSites_eq, ← shapeOfK_toShape, pathAt_pathsK]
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

/-- **The pass on one function**, for the kernel: `emitFn`'s code where no `HeapBuf` is late, else
`hoistFn`. -/
def hoistFnK (argCells : Nat) (pf : PFn) : Except String Lowered :=
  if lateFreeK pf then .ok (emitFn pf).1 else hoistFn argCells pf

/-- **`hoistFnK` is `hoistFn`.** -/
theorem hoistFnK_eq (argCells : Nat) (pf : PFn) : hoistFnK argCells pf = hoistFn argCells pf := by
  unfold hoistFnK
  split
  · next h => exact (hoistFn_of_lateFree h).symm
  · rfl

end
end LeanVM.Compiler
