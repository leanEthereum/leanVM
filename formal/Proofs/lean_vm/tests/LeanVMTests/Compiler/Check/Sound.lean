import LeanVM.Compiler.Check.Sound.PiecesSound

/-!
# Functions the soundness check accepts and refuses

Small functions made for each construct, each accepted, then with one thing changed. Every line is evaluated by the
kernel, on the copies the generated modules evaluate.
-/

set_option maxRecDepth 100000

namespace LeanVMTests.Compiler.Check.Sound

open LeanVM LeanVM.Core LeanVM.Compiler LeanVM.Semantics LeanVM.Compiler.CheckS LeanVM.Compiler.CheckT

/-- Value `k < 100` in cell `k`; value `100 · e + k` in cell `k` with the shift `e`. -/
def P : Places := fun ⟨_, _, k⟩ => some (if k < 100 then .cell k else .shifted (k % 100) (k / 100))

def sigs : FMap (Nat × Nat) := (({} : FMap (Nat × Nat)).insert 5 (1, 1)).insert 7 (1, 0)
def loops : Loops := ({} : Loops).insert 7 ⟨true, none, []⟩

/-- The codes of the values in cells. -/
def R : V → Nat := fun ⟨_, _, k⟩ => bif Nat.blt k 100 then k else 0

/-- The verdict on a function of `n` parameters and `r` returned words, in one piece, every fact learned: with the codes
and with none. `none` if they differ. The frame's own pointer is in the cell `2 + n + r`, but in `main`, function
`1`. -/
noncomputable def ck (id : FnId) (n r : Nat) (b : List Stmt) (p : List PStmt) (sh : List (List FnId × Nat) := [])
    (sigs := sigs) : Option Bool :=
  let W := 2 ^ 100 - 1
  let params := (List.range n).map fun k => .n (2 + k)
  let cx := ctxT loops sigs id n r
  let v := fun R => runAt P params 2 && chkBT.kc cx sh R P W b none p (initFacts cx) (pieceEnd.kc W ⟨[], []⟩)
  bif v R == v (fun _ => 0) then some (v R) else none

abbrev set (o c : Nat) : PStmt := .op [] (.set o (.const c 0 0))
abbrev one : PStmt := set 12 1

/-! `assert_in_k`: the zero. -/
noncomputable def inK := fun c => ck 9 2 0 [.atom (.assertInK (.n 2) (.n 3)), .ret []]
  [set 10 c, .op [] (.jump 10 2 3), one, .ret [] 12]
example : inK 0 = some true := by decide +kernel
example : inK 1 = some false := by decide +kernel

/-! `assert_ne`: the inverse's product is one. -/
noncomputable def ne := fun c => ck 9 3 0 [.atom (.assertNe (.n 2) (.n 3) (.n 20)), .ret []]
  [.op [] (.mul 2 3 20), set 20 c, one, .ret [] 12]
example : ne 1 = some true := by decide +kernel
example : ne 2 = some false := by decide +kernel

/-! `assert_eq`: a product with one, the cell of one before it. -/
example : ck 9 2 0 [.atom (.assertEq (.n 2) (.n 3)), .ret []] [one, .op [] (.mul 2 12 3), .ret [] 12] = some true := by
  decide +kernel
example : ck 9 2 0 [.atom (.assertEq (.n 2) (.n 3)), .ret []] [.op [] (.mul 2 12 3), one, .ret [] 12] = some false := by
  decide +kernel
example : ck 9 2 0 [.atom (.assertEq (.n 2) (.n 3)), .ret []] [one, .ret [] 12] = some false := by decide +kernel

/-! A shifted pointer: a load's offset is the sum, and a cell made for the pointer holds the power of its shift. -/
noncomputable def ld := fun e => ck 9 1 0 [.atom (.load (.n 20) (.n 302) 1), .ret []] [.op [] (.deref 2 e 20),
    one, .ret [] 12]
example : ld 4 = some true := by decide +kernel
example : ld 3 = some false := by decide +kernel
noncomputable def mt := fun c => ck 9 1 1 [.call 5 [.n 302] [.n 20], .atom (.copy (.n 3) (.n 20)), .ret [.n 3]]
  [one, set 10 c, .op [] (.mul 2 10 11), .call [] ⟨5, 30, 31, 12, 4, 32, [11], [20], none, false⟩,
    .op [] (.mul 20 12 3), .ret [] 12]
example : mt 8 = some true := by decide +kernel
example : mt 16 = some false := by decide +kernel

/-! `touch`, and a load the facts hold already. -/
example : ck 9 1 0 [.atom (.load (.n 20) (.n 2) 1), .atom (.load (.n 20) (.n 2) 1), .atom (.touch (.n 21) (.n 2)),
    .ret []]
  [.op [] (.deref 2 1 20), .op [] (.deref 2 0 21), one, .ret [] 12] = some true := by decide +kernel
example : ck 9 1 0 [.atom (.load (.n 20) (.n 2) 1), .atom (.load (.n 20) (.n 2) 2), .atom (.touch (.n 21) (.n 2)),
    .ret []]
  [.op [] (.deref 2 1 20), .op [] (.deref 2 0 21), one, .ret [] 12] = some false := by decide +kernel

/-! A sum computed once, its value used by two; two sums, one instruction, refused where the operands differ. -/
noncomputable def cse := fun b => ck 9 3 0 [.atom (.add (.n 20) (.n 2) (.n 3)), .atom (.add (.n 20) (.n 2) (.n b)),
    .ret []]
  [.op [] (.xor 2 3 20), one, .ret [] 12]
example : cse 3 = some true := by decide +kernel
example : cse 4 = some false := by decide +kernel

/-! `frame_addr`: the run's cells and the pointer's shift from the frame's own, in the cell `2`. -/
noncomputable def fa := fun p r => ck 9 0 0 [.atom (.frameAddr (.n p) [.n 40, .n r]), .ret []] [one, .ret [] 12]
example : fa 4002 41 = some true := by decide +kernel
example : fa 3902 41 = some false := by decide +kernel
example : fa 4002 42 = some false := by decide +kernel
example : fa 4012 41 = some false := by decide +kernel

/-! What a block computes is not known after it. -/
noncomputable def leak := fun (b : Bool) => ck 9 1 0 [.ite (.n 2) [] [], .ret []]
  (if b then [one, .ite [] 2 30 3 [] false 0 0 [], .ret [] 12] else [.ite [] 2 30 3 [one] false 0 0 [], .ret [] 12])
example : leak true = some true := by decide +kernel
example : leak false = some false := by decide +kernel

/-! A registered loop's closing call: the frame's own pointer, in the cell `3`, times the frame's size. -/
noncomputable def lp := fun (id : FnId) (fs : PStmt) (a t : Nat) (rest : List Stmt) => ck id 1 0 ([.callIf (.n 2) 7
    [.n 2]] ++ rest)
  [one, fs, .op [] (.mul a 10 11), .loopNext [] 7 11 30 2 12 [2] [], .ret [] t]
abbrev fsz : PStmt := .op [] (.set 10 .frameSize)
example : lp 7 fsz 3 12 [.ret []] = some true := by decide +kernel
example : lp 7 (set 10 99) 3 12 [.ret []] = some false := by decide +kernel
example : lp 7 fsz 2 12 [.ret []] = some false := by decide +kernel
example : lp 9 fsz 3 12 [.ret []] = some false := by decide +kernel
example : lp 7 fsz 3 12 [.atom (.hint (.bitsExp (.n 2) 0 (.stack []))), .ret []] = some false := by decide +kernel
-- the limbs a `SET` writes into the next frame are those of the function's constant parameters
example : ck 7 1 0 [.callIf (.n 2) 7 [.n 2], .ret []]
  [one, fsz, .op [] (.mul 3 10 11), .loopNext [] 7 11 30 2 12 [2] [(0, 1, 0, 0)], .ret [] 12] = some false :=
    by decide +kernel

/-! A tail call: only before a bare `return`. A call that returns has the frame's own pointer, in `main` the `1`. -/
def sigs9 : FMap (Nat × Nat) := sigs.insert 9 (1, 0)
example : ck 9 1 0 [.callIf (.n 2) 9 [.n 2], .ret []]
    [one, .call [] ⟨9, 30, 31, 2, 0, 0, [2], [], none, true⟩, .ret [] 12] (sigs := sigs9) = some true := by
  decide +kernel
example : ck 9 1 0 [.callIf (.n 2) 9 [.n 2], .atom (.touch (.n 2) (.n 2)), .ret []]
    [one, .call [] ⟨9, 30, 31, 2, 0, 0, [2], [], none, true⟩, .op [] (.deref 2 0 2), .ret [] 12] (sigs := sigs9) =
    some false := by decide +kernel
noncomputable def cl := fun (id : FnId) (sfp : Nat) (last : PStmt) =>
  ck id 1 0 [.call 7 [.n 2] [], .ret []] [one, .call [] ⟨7, 30, 31, 12, sfp, 32, [2], [], none, false⟩, last]
example : cl 9 3 (.ret [] 12) = some true := by decide +kernel
example : cl 9 12 (.ret [] 12) = some false := by decide +kernel
example : cl 9 2 (.ret [] 12) = some false := by decide +kernel
example : cl 1 12 (.halt [] 12 33) = some true := by decide +kernel
example : cl 1 3 (.halt [] 12 33) = some false := by decide +kernel

/-! A `match`: selector, the arms' jumps to the join, the last arm's end, their number. -/
noncomputable def mc := fun (lx j : Nat) (last : List PStmt) (n : Nat) =>
  ck 9 1 0 [.match_ (.n 2) (List.replicate n []), .ret []]
    [one, .chain [] 30 lx 31 12 3 [0] [[[.op [] (.jump 12 j 3)], [.op [] (.jump 12 j 3)], last]], .ret [] 12]
example : mc 2 30 [] 3 = some true := by decide +kernel
example : mc 3 30 [] 3 = some false := by decide +kernel
example : mc 2 31 [] 3 = some false := by decide +kernel
example : mc 2 30 [.op [] (.jump 12 30 3)] 3 = some false := by decide +kernel
example : mc 2 30 [] 2 = some false := by decide +kernel

/-! Two `match`es, one chain: the first's arms read the second's table at its selector. -/
noncomputable def ch := fun (x nf e e' : Nat) (stages : Nat) =>
  ck 9 2 0 [.match_ (.n 2) [[]], .match_ (.n 3) [[], []], .ret []]
    [one, .chain [] 30 2 31 12 4 [0, 1]
      ([[[.op [] (.slot x nf e), .op [] (.jump 12 e' 4)]], [[.op [] (.jump 12 30 4)], []]].take stages), .ret [] 12]
example : ch 3 1 32 32 2 = some true := by decide +kernel
example : ch 2 1 32 32 2 = some false := by decide +kernel
example : ch 3 0 32 32 2 = some false := by decide +kernel
example : ch 3 1 32 33 2 = some false := by decide +kernel
example : ch 3 1 32 32 1 = some false := by decide +kernel

/-! `dispatch`: the shared table, the callees, the selector, the frame's own pointer, in the cell `4`. -/
noncomputable def ds := fun (sh : List (List FnId × Nat)) (cs : List FnId) (x sfp : Nat) =>
  ck 9 2 0 [.dispatch (.n 2) [5, 5] [.n 3] [.n 20], .ret []]
    [one, .dispatch [] cs 30 31 x 32 12 sfp 7 [3] [20], .ret [] 12] sh
example : ds [([5, 5], 7)] [5, 5] 2 4 = some true := by decide +kernel
example : ds [([5, 5], 6)] [5, 5] 2 4 = some false := by decide +kernel
example : ds [] [5, 5] 2 4 = some false := by decide +kernel
example : ds [([5, 5], 7)] [5] 2 4 = some false := by decide +kernel
example : ds [([5, 5], 7)] [5, 5] 3 4 = some false := by decide +kernel
example : ds [([5, 5], 7)] [5, 5] 2 12 = some false := by decide +kernel

/-! `KECCAK`: the inputs in order, the outputs consecutive, the flags. -/
def fl : KeccakFlags := { state := true }
def fl' : KeccakFlags := { state := true, odd := true }
noncomputable def kc := fun (m o : Nat) (f : KeccakFlags) =>
  ck 9 0 0 [.atom (.keccak ((List.range 17).map fun k => .n (40 + k)) ((List.range (keccakOutCount fl)).map fun k =>
    .n (70 + k)) fl), .ret []]
    [.op [] (.keccak m 41 42 43 44 48 49 o 53 55 f), one, .ret [] 12]
example : kc 40 70 fl = some true := by decide +kernel
example : kc 41 70 fl = some false := by decide +kernel
example : kc 40 71 fl = some false := by decide +kernel
example : kc 40 70 fl' = some false := by decide +kernel

/-! `main` halts, and nothing else does. -/
noncomputable def hl := fun id => ck id 0 0 [.ret []] [one, .halt [] 12 30]
example : hl 1 = some true := by decide +kernel
example : hl 9 = some false := by decide +kernel

/-! ## Pieces -/

/-- Two leaves: value `k` in cell `k + 2`. -/
noncomputable def tab : PlaceTable := .ofRow 2 ((List.range 128).map fun k => packLoc (some (.cell (k + 2))))

/-- A function in one piece, from its check to its soundness. -/
example : SoundFn loops sigs [] tab.locs ⟨9, [], [.ret []]⟩ 0 [one, .ret [] 12] :=
  have hP := fun v l h => PlaceTable.locs_of_places (t := tab) (v := v) (l := l) h
  SoundFn.of_seg (F := tab.places) hP (by decide +kernel)
    (Seg.of_kc (F := tab.places) (R := fun _ => 0) (W := 2 ^ 100 - 1) (k := ⟨[], []⟩) hP
    (fun _ _ h h1 _ => absurd h1 (by omega)) (by decide +kernel))

/-- The leaves `0` and `1` side by side. -/
noncomputable def codes : Nat := leafAt tab 0 + 2 ^ 2560 * leafAt tab 1

example : [winOk tab ⟨0, 2, codes⟩, winOk tab ⟨0, 1, leafAt tab 0⟩, winOk tab ⟨64, 1, leafAt tab 1⟩] =
    [true, true, true] := by decide +kernel
/-- Moved; from no multiple of 64; another code; a leaf more than it says; a leaf fewer. -/
example : [winOk tab ⟨64, 1, leafAt tab 0⟩, winOk tab ⟨1, 1, leafAt tab 0⟩, winOk tab ⟨0, 1, leafAt tab 0 + 1⟩,
    winOk tab ⟨0, 1, codes⟩, winOk tab ⟨0, 2, leafAt tab 0⟩] = [false, false, false, false, false] := by
  decide +kernel
/-- The last window from below the value is read; none says nothing. -/
example : [rRec [⟨64, 1, leafAt tab 1⟩, ⟨0, 1, leafAt tab 0⟩] (.n 70), rRec [⟨0, 1, leafAt tab 0⟩] (.n 7),
    rRec [⟨64, 1, leafAt tab 1⟩] (.n 7)] = [72, 9, 0] := by decide +kernel

/-- The piece `one; r10 = r2 + r3; r11 = [r2 + 1]` ends with the facts `k`. -/
noncomputable def piece (k : CheckT.Known) : Bool :=
  let cx := ctxT loops sigs 9 2 0
  chkBT.kc cx [] R P (2 ^ 100 - 1) [.atom (.add (.n 10) (.n 2) (.n 3)), .atom (.load (.n 11) (.n 2) 1)] none
    [one, .op [] (.xor 2 3 10), .op [] (.deref 2 1 11)] (initFacts cx) (pieceEnd.kc (2 ^ 100 - 1) k)

example : [(⟨[], []⟩ : CheckT.Known), ⟨[(12, .const 1 0 0), (10, .xor 2 3)], [(2, 1, 11)]⟩,
    ⟨[(4, .selfFp)], []⟩].map piece = [true, true, true] := by
  decide +kernel
/-- Facts the piece does not have. -/
example : [(⟨[(12, .const 2 0 0)], []⟩ : CheckT.Known), ⟨[(10, .mul 2 3)], []⟩, ⟨[(11, .const 1 0 0)], []⟩, ⟨[], [(2,
    1, 12)]⟩,
    ⟨[], [(2, 2, 11)]⟩, ⟨[(5, .selfFp)], []⟩].map piece = [false, false, false, false, false, false] := by decide +kernel

end LeanVMTests.Compiler.Check.Sound

/-- info: 'LeanVM.Compiler.CheckT.SoundFn.of_seg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.CheckT.SoundFn.of_seg

/-- info: 'LeanVM.Compiler.CheckT.Seg.of_kc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.CheckT.Seg.of_kc

/-- info: 'LeanVM.Compiler.CheckT.ArmsSeg.of_kc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.CheckT.ArmsSeg.of_kc
