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
and with none. `none` if they differ. Parameter `k` is the value `3 + k`, in the cell `3 + k`, and the frame's own
pointer is in the cell `2`, where `main`, function `1`, sets it itself. -/
noncomputable def ck (id : FnId) (n r : Nat) (b : List Stmt) (p : List PStmt) (sh : List (List FnId × Nat) := [])
    (sigs := sigs) : Option Bool :=
  let W := 2 ^ 100 - 1
  let params := (List.range n).map fun k => .n (3 + k)
  let cx := ctxT loops sigs id n r
  let v := fun R => runAt P params 3 && chkBT.kc cx sh R P W b none p (initFacts cx) (pieceEnd.kc W ⟨[], []⟩)
  bif v R == v (fun _ => 0) then some (v R) else none

abbrev set (o c : Nat) : PStmt := .op [] (.set o (.const c 0 0))
abbrev one : PStmt := set 12 1

/-! `assert_in_k`: the zero. -/
noncomputable def inK := fun c => ck 9 2 0 [.atom (.assertInK (.n 3) (.n 4)), .ret []]
  [set 10 c, .op [] (.jump 10 3 4), one, .ret [] 12]
example : inK 0 = some true := by decide +kernel
example : inK 1 = some false := by decide +kernel

/-! `assert_ne`: the inverse's product is one. -/
noncomputable def ne := fun c => ck 9 3 0 [.atom (.assertNe (.n 3) (.n 4) (.n 20)), .ret []]
  [.op [] (.mul 3 4 20), set 20 c, one, .ret [] 12]
example : ne 1 = some true := by decide +kernel
example : ne 2 = some false := by decide +kernel

/-! `assert_eq`: a product with one, the cell of one before it. -/
example : ck 9 2 0 [.atom (.assertEq (.n 3) (.n 4)), .ret []] [one, .op [] (.mul 3 12 4), .ret [] 12] = some true := by
  decide +kernel
example : ck 9 2 0 [.atom (.assertEq (.n 3) (.n 4)), .ret []] [.op [] (.mul 3 12 4), one, .ret [] 12] = some false := by
  decide +kernel
example : ck 9 2 0 [.atom (.assertEq (.n 3) (.n 4)), .ret []] [one, .ret [] 12] = some false := by decide +kernel

/-! A shifted pointer: a load's offset is the sum, and a cell made for the pointer holds the power of its shift. -/
noncomputable def ld := fun e => ck 9 1 0 [.atom (.load (.n 20) (.n 303) 1), .ret []] [.op [] (.deref 3 e 20),
    one, .ret [] 12]
example : ld 4 = some true := by decide +kernel
example : ld 3 = some false := by decide +kernel
noncomputable def mt := fun c => ck 9 1 1 [.call 5 [.n 303] [.n 20], .atom (.copy (.n 4) (.n 20)), .ret [.n 4]]
  [one, set 10 c, .op [] (.mul 3 10 11), .call [] ⟨5, 30, 31, 12, 2, 32, [11], [20], none, false⟩,
    .op [] (.mul 20 12 4), .ret [] 12]
example : mt 8 = some true := by decide +kernel
example : mt 16 = some false := by decide +kernel

/-! `touch`, and a load the facts hold already. -/
example : ck 9 1 0 [.atom (.load (.n 20) (.n 3) 1), .atom (.load (.n 20) (.n 3) 1), .atom (.touch (.n 21) (.n 3)),
    .ret []]
  [.op [] (.deref 3 1 20), .op [] (.deref 3 0 21), one, .ret [] 12] = some true := by decide +kernel
example : ck 9 1 0 [.atom (.load (.n 20) (.n 3) 1), .atom (.load (.n 20) (.n 3) 2), .atom (.touch (.n 21) (.n 3)),
    .ret []]
  [.op [] (.deref 3 1 20), .op [] (.deref 3 0 21), one, .ret [] 12] = some false := by decide +kernel

/-! A sum computed once, its value used by two; two sums, one instruction, refused where the operands differ. -/
noncomputable def cse := fun b => ck 9 3 0 [.atom (.add (.n 20) (.n 3) (.n 4)), .atom (.add (.n 20) (.n 3) (.n b)),
    .ret []]
  [.op [] (.xor 3 4 20), one, .ret [] 12]
example : cse 4 = some true := by decide +kernel
example : cse 5 = some false := by decide +kernel

/-! `frame_addr`: the run's cells and the pointer's shift from the frame's own, in the cell `2`, and from no other
cell. -/
noncomputable def fa := fun p r => ck 9 1 0 [.atom (.frameAddr (.n p) [.n 40, .n r]), .ret []] [one, .ret [] 12]
example : fa 4002 41 = some true := by decide +kernel
example : fa 3902 41 = some false := by decide +kernel
example : fa 4002 42 = some false := by decide +kernel
example : fa 4012 41 = some false := by decide +kernel
example : fa 4003 41 = some false := by decide +kernel

/-! What a block computes is not known after it. -/
noncomputable def leak := fun (b : Bool) => ck 9 1 0 [.ite (.n 3) [] [], .ret []]
  (if b then [one, .ite [] 3 30 2 [] false 0 0 [], .ret [] 12] else [.ite [] 3 30 2 [one] false 0 0 [], .ret [] 12])
example : leak true = some true := by decide +kernel
example : leak false = some false := by decide +kernel

/-! A registered loop's closing call: the frame's own pointer, in the cell `2`, times the frame's size. -/
noncomputable def lp := fun (id : FnId) (fs : PStmt) (a t : Nat) (rest : List Stmt) => ck id 1 0 ([.callIf (.n 3) 7
    [.n 3]] ++ rest)
  [one, fs, .op [] (.mul a 10 11), .loopNext [] 7 11 30 3 12 [3] [], .ret [] t]
abbrev fsz : PStmt := .op [] (.set 10 .frameSize)
example : lp 7 fsz 2 12 [.ret []] = some true := by decide +kernel
example : lp 7 (set 10 99) 2 12 [.ret []] = some false := by decide +kernel
example : lp 7 fsz 3 12 [.ret []] = some false := by decide +kernel
example : lp 9 fsz 2 12 [.ret []] = some false := by decide +kernel
example : lp 7 fsz 2 12 [.atom (.hint (.bitsExp (.n 3) 0 (.stack []))), .ret []] = some false := by decide +kernel
-- the limbs a `SET` writes into the next frame are those of the function's constant parameters
example : ck 7 1 0 [.callIf (.n 3) 7 [.n 3], .ret []]
  [one, fsz, .op [] (.mul 2 10 11), .loopNext [] 7 11 30 3 12 [3] [(0, 1, 0, 0)], .ret [] 12] = some false :=
    by decide +kernel

/-! A tail call: only before a bare `return`, its return target the frame's own, the cells `1` and `0`. -/
def sigs9 : FMap (Nat × Nat) := sigs.insert 9 (1, 0)
noncomputable def tl := fun (sfp back : Nat) (tail : Bool) (rest : List Stmt) (ops : List PStmt) =>
  ck 9 1 0 ([.callIf (.n 3) 9 [.n 3]] ++ rest ++ [.ret []])
    ([one, .call [] ⟨9, 30, 31, 3, sfp, back, [3], [], none, tail⟩] ++ ops ++ [.ret [] 12]) (sigs := sigs9)
example : tl 1 0 true [] [] = some true := by decide +kernel
example : tl 2 0 true [] [] = some false := by decide +kernel
example : tl 1 32 true [] [] = some false := by decide +kernel
example : tl 1 0 true [.atom (.touch (.n 3) (.n 3))] [.op [] (.deref 3 0 3)] = some false := by decide +kernel
example : tl 2 32 false [.atom (.touch (.n 3) (.n 3))] [.op [] (.deref 3 0 3)] = some true := by decide +kernel

/-! A call that returns has the frame's own pointer: the cell `2`, which `main` sets to `1` itself. -/
noncomputable def cl := fun (id : FnId) (sfp : Nat) (head : List PStmt) (last : PStmt) =>
  ck id 1 0 [.call 7 [.n 3] [], .ret []]
    (head ++ [one, .call [] ⟨7, 30, 31, 12, sfp, 32, [3], [], none, false⟩, last])
example : cl 9 2 [] (.ret [] 12) = some true := by decide +kernel
example : cl 9 12 [] (.ret [] 12) = some false := by decide +kernel
example : cl 9 3 [] (.ret [] 12) = some false := by decide +kernel
example : cl 1 2 [set 2 1] (.halt [] 12 33) = some true := by decide +kernel
example : cl 1 12 [set 2 1] (.halt [] 12 33) = some true := by decide +kernel
example : cl 1 2 [] (.halt [] 12 33) = some false := by decide +kernel
example : cl 1 2 [set 2 2] (.halt [] 12 33) = some false := by decide +kernel
example : cl 1 3 [set 2 1] (.halt [] 12 33) = some false := by decide +kernel

/-! A `match`: selector, the arms' jumps to the join, the last arm's end, their number. -/
noncomputable def mc := fun (lx j : Nat) (last : List PStmt) (n : Nat) =>
  ck 9 1 0 [.match_ (.n 3) (List.replicate n []), .ret []]
    [one, .chain [] 30 lx 31 12 2 [0] [[[.op [] (.jump 12 j 2)], [.op [] (.jump 12 j 2)], last]], .ret [] 12]
example : mc 3 30 [] 3 = some true := by decide +kernel
example : mc 4 30 [] 3 = some false := by decide +kernel
example : mc 3 31 [] 3 = some false := by decide +kernel
example : mc 3 30 [.op [] (.jump 12 30 2)] 3 = some false := by decide +kernel
example : mc 3 30 [] 2 = some false := by decide +kernel

/-! Two `match`es, one chain: the first's arms read the second's table at its selector. -/
noncomputable def ch := fun (x nf e e' : Nat) (stages : Nat) =>
  ck 9 2 0 [.match_ (.n 3) [[]], .match_ (.n 4) [[], []], .ret []]
    [one, .chain [] 30 3 31 12 2 [0, 1]
      ([[[.op [] (.slot x nf e), .op [] (.jump 12 e' 2)]], [[.op [] (.jump 12 30 2)], []]].take stages), .ret [] 12]
example : ch 4 1 32 32 2 = some true := by decide +kernel
example : ch 3 1 32 32 2 = some false := by decide +kernel
example : ch 4 0 32 32 2 = some false := by decide +kernel
example : ch 4 1 32 33 2 = some false := by decide +kernel
example : ch 4 1 32 32 1 = some false := by decide +kernel

/-! `dispatch`: the shared table, the callees, the selector, the frame's own pointer, in the cell `2`. -/
noncomputable def ds := fun (sh : List (List FnId × Nat)) (cs : List FnId) (x sfp : Nat) =>
  ck 9 2 0 [.dispatch (.n 3) [5, 5] [.n 4] [.n 20], .ret []]
    [one, .dispatch [] cs 30 31 x 32 12 sfp 7 [4] [20], .ret [] 12] sh
example : ds [([5, 5], 7)] [5, 5] 3 2 = some true := by decide +kernel
example : ds [([5, 5], 6)] [5, 5] 3 2 = some false := by decide +kernel
example : ds [] [5, 5] 3 2 = some false := by decide +kernel
example : ds [([5, 5], 7)] [5] 3 2 = some false := by decide +kernel
example : ds [([5, 5], 7)] [5, 5] 4 2 = some false := by decide +kernel
example : ds [([5, 5], 7)] [5, 5] 3 12 = some false := by decide +kernel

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

/-- The piece `one; r10 = r3 + r4; r11 = [r3 + 1]` ends with the facts `k`. -/
noncomputable def piece (k : CheckT.Known) : Bool :=
  let cx := ctxT loops sigs 9 2 0
  chkBT.kc cx [] R P (2 ^ 100 - 1) [.atom (.add (.n 10) (.n 3) (.n 4)), .atom (.load (.n 11) (.n 3) 1)] none
    [one, .op [] (.xor 3 4 10), .op [] (.deref 3 1 11)] (initFacts cx) (pieceEnd.kc (2 ^ 100 - 1) k)

example : [(⟨[], []⟩ : CheckT.Known), ⟨[(12, .const 1 0 0), (10, .xor 3 4)], [(3, 1, 11)]⟩,
    ⟨[(2, .selfFp)], []⟩].map piece = [true, true, true] := by
  decide +kernel
/-- Facts the piece does not have. -/
example : [(⟨[(12, .const 2 0 0)], []⟩ : CheckT.Known), ⟨[(10, .mul 3 4)], []⟩, ⟨[(11, .const 1 0 0)], []⟩, ⟨[], [(3,
    1, 12)]⟩,
    ⟨[], [(3, 2, 11)]⟩, ⟨[(3, .selfFp)], []⟩].map piece = [false, false, false, false, false, false] := by decide +kernel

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
