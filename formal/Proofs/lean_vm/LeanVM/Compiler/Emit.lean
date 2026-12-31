/-
  LeanVM.Compiler.Emit

  Emission: a placed function to its labelled code, each placed statement to its
  instructions.
-/

module

public import LeanVM.Compiler.Ir
public import LeanVM.Compiler.Map

/-!
# Emission

`emitBlock` writes a block of placed statements onto the code so far, by structural recursion.
It allocates nothing and reads no pool: the only thing it computes is positions. A `SET` of a
jump target names the instruction it jumps to by its index in the function (`KVal.local`), which
is the length of the code before the target: `size` gives the length of a statement's code, so
every target is known where its `SET` is written, with no backpatching.

The calling convention: a frame's cells `0` and `1` hold the return pc and the caller's frame pointer, the cell
`selfFp` the frame's own frame pointer, the arguments follow from the cell `argBase`, then the return cells, then the
locals. A caller writes all but the return cells and the locals (`callStores`), then one `JUMP` enters the callee, with
the callee's frame pointer; `main`, which no function calls, sets its own frame pointer. A `return` is one `JUMP` to the
return pc with the caller's frame pointer, and every other jump stays in the frame, with the frame pointer of the cell
`selfFp`. One call hands its return target on: a loop helper's closing call (`emitLoopNext`) copies it into the next
frame of its run, which returns in its place.

Invariants: `(emitBlock f b acc).1.size = acc.size + blockSize b`
(`size_emitBlock`, `Sound/Fills.lean`), which is what makes every `KVal.local` the index of the instruction meant;
and the slots a `chain` fills are those of its tables, each once.
-/

namespace LeanVM.Compiler

open LeanVM.Core LeanVM.Semantics

@[expose] public section

/-- A jump table slot's value: the slot and the instruction it enters. -/
abbrev Fill := Nat × KVal

mutual
/-- The number of instructions of a placed statement. -/
def stmtSize : PStmt → Nat
  | .op _ _ => 1
  | .ite _ _ _ zero hasElse _ _ nonzero =>
      2 + blockSize zero + (if hasElse then 2 + blockSize nonzero else 0)
  | .chain _ _ _ _ _ _ stages => 3 + stagesSize stages
  | .call _ c => c.args.length + 6 + c.rets.length
  | .loopNext _ _ _ _ _ _ args _ => 1 + args.length + 4
  | .dispatch _ _ _ _ _ _ _ _ args rets => args.length + 6 + rets.length
  | .ret _ _ => 1
  | .halt _ _ _ => 2

def blockSize : List PStmt → Nat
  | [] => 0
  | s :: ss => stmtSize s + blockSize ss

def armsSize : List (List PStmt) → Nat
  | [] => 0
  | a :: as => blockSize a + armsSize as

def stagesSize : List (List (List PStmt)) → Nat
  | [] => 0
  | s :: ss => armsSize s + stagesSize ss
end

/-- An instruction with no hint. -/
def bare (o : LOp) : LInstr := ⟨o, []⟩

/-- The instructions `os`, the hints `hs` before the first. -/
def hintFirst (hs : List LHint) : List LOp → List LInstr
  | [] => []
  | o :: os => ⟨o, hs⟩ :: os.map bare

/-- **A callee's frame, stored through its frame pointer in `nfp`**: the arguments from the cell `argBase`, the callee's
own frame pointer, the caller's frame pointer, and the return pc, the word of the cell `back`. -/
def callStores (nfp back : Cell) (args : List Cell) : List LOp :=
  (args.zipIdx.map fun (a, k) => LOp.deref nfp (argBase + k) a) ++
    [.deref nfp selfFp nfp, .deref nfp 1 selfFp, .deref nfp 0 back]

/-- The returned words read back through the callee's frame pointer, into the cells `rets`. -/
def callRets (nfp : Cell) (nargs : Nat) (rets : List Cell) : List LOp :=
  rets.zipIdx.map fun (r, i) => LOp.deref nfp (argBase + nargs + i) r

/-- The reservation of a callee's frame at a call. -/
def callRes (c : CallSite) : LHint :=
  match c.loop with
  | some count => .allocLoopFrames c.nfp c.callee count (argBase + c.args.length)
  | none => .allocFrame c.nfp c.callee

/-- The instructions of a call, the first at instruction `pos`: `SET entry`, the return address
set to the instruction past the jump, the callee's frame stored (`callStores`, the frame's reservation on the first
store), the jump, and the returned words read back. -/
def emitCall (pos : Nat) (hints : List LHint) (c : CallSite) : List LInstr :=
  [⟨.set c.entry (.entry c.callee), hints⟩, bare (.set c.back (.local (pos + c.args.length + 6)))] ++
    hintFirst [callRes c] (callStores c.nfp c.back c.args) ++ [bare (.jump c.oc c.entry c.nfp)] ++
    (callRets c.nfp c.args.length c.rets).map bare

/-- Argument `k` of a loop helper's closing call, in cell `a`, into the next frame: a `SET` of the
limbs `consts` names for position `k`, else a copy. -/
def nextArg (one : Cell) (consts : List (Nat × Nat × Nat × Nat)) (x : Cell × Nat) : LOp :=
  match consts.lookup x.2 with
  | some (c0, c1, c2) => .setNextFrame (argBase + x.2) c0 c1 c2
  | none => .mulNextFrame x.1 one (argBase + x.2)

/-- The instructions of a loop helper's closing call: the arguments (`nextArg`), the next frame's
pointer and the return registers copied into the next frame, then the jump. -/
def emitLoopNext (hints : List LHint) (callee : FnId) (nfp entry oc one : Cell)
    (args : List Cell) (consts : List (Nat × Nat × Nat × Nat)) : List LInstr :=
  [⟨.set entry (.entry callee), hints⟩] ++
    (args.zipIdx.map fun x => bare (nextArg one consts x)) ++
    [bare (.mulNextFrame nfp one selfFp), bare (.mulNextFrame 1 one 1),
     bare (.mulNextFrame 0 one 0), bare (.jump oc entry nfp)]

/-- The instructions of a fused `match` of calls, the first at instruction `pos`: the return address set to the
instruction past the jump, the shared frame stored (`callStores`, the frame's reservation on the first store), the
jump through the table, and the returned words read back. -/
def emitDispatch (pos : Nat) (hints : List LHint) (callees : List FnId)
    (nfp back x entry one : Cell) (first : Nat) (args rets : List Cell) : List LInstr :=
  [⟨.set back (.local (pos + args.length + 6)), hints⟩] ++
    hintFirst [.allocFrameSel nfp x callees] (callStores nfp back args) ++
    [bare (.slot x first entry), bare (.jump one entry nfp)] ++
    (callRets nfp args.length rets).map bare

mutual
/-- The code of a placed statement of the function `f`, onto the code so far, and the jump
table slots it fills. -/
def emitStmt (f : FnId) : PStmt → Rev LInstr × Rev Fill → Rev LInstr × Rev Fill
  | .op hints o, (code, fills) => (code.push ⟨o, hints⟩, fills)
  | .ite hints c bdest zero hasElse edest one nonzero, (code, fills) =>
      let pos := code.size
      let afterZero := pos + 2 + blockSize zero
      let elseAt := if hasElse then afterZero + 2 else afterZero
      let code := (code.push ⟨.set bdest (.local elseAt), hints⟩).push (bare (.jump c bdest selfFp))
      let (code, fills) := emitBlock f zero (code, fills)
      if !hasElse then (code, fills)
      else
        let code := (code.push (bare (.set edest (.local (elseAt + blockSize nonzero))))).push
          (bare (.jump one edest selfFp))
        emitBlock f nonzero (code, fills)
  | .chain hints join x entry one firsts stages, (code, fills) =>
      let pos := code.size
      let code := ((code.push ⟨.set join (.local (pos + 3 + stagesSize stages)), hints⟩).push
        (bare (.slot x (firsts.headD 0) entry))).push (bare (.jump one entry selfFp))
      emitStages f firsts stages (code, fills)
  | .call hints c, (code, fills) => (code.appendList (emitCall code.size hints c), fills)
  | .loopNext hints callee nfp entry oc one args consts, (code, fills) =>
      (code.appendList (emitLoopNext hints callee nfp entry oc one args consts), fills)
  | .dispatch hints callees nfp back x entry one first args rets, (code, fills) =>
      (code.appendList (emitDispatch code.size hints callees nfp back x entry one first args rets), fills)
  | .ret hints one, (code, fills) => (code.push ⟨.jump one 0 1, hints⟩, fills)
  | .halt hints one dest, (code, fills) =>
      ((code.push ⟨.set dest .endSentinel, hints⟩).push (bare (.jump one dest one)), fills)

def emitBlock (f : FnId) : List PStmt → Rev LInstr × Rev Fill → Rev LInstr × Rev Fill
  | [], acc => acc
  | s :: ss, acc => emitBlock f ss (emitStmt f s acc)

/-- The arms of a `match` whose table is at `first`, from arm `j`: each fills its slot with its
first instruction. -/
def emitArms (f : FnId) (first : Nat) :
    List (List PStmt) → Nat → Rev LInstr × Rev Fill → Rev LInstr × Rev Fill
  | [], _, acc => acc
  | a :: as, j, (code, fills) =>
      emitArms f first as (j + 1) (emitBlock f a (code, fills.push (first + j, .at f code.size)))

def emitStages (f : FnId) : List Nat → List (List (List PStmt)) →
    Rev LInstr × Rev Fill → Rev LInstr × Rev Fill
  | _, [], acc => acc
  | firsts, s :: ss, acc => emitStages f firsts.tail ss (emitArms f (firsts.headD 0) s 0 acc)
end

/-- The labelled code of a placed function, and the jump table slots it fills. -/
def emitFn (p : PFn) : Lowered × Array Fill :=
  let (code, fills) := emitBlock p.id p.body ({}, {})
  ({ id := p.id, code := code.toList.toArray, frameSize := p.frameSize }, fills.toList.toArray)

/-- Emission adds exactly a block's size to the code. -/
def EmitBlockSize : Prop :=
  ∀ (f : FnId) (b : List PStmt) (acc : Rev LInstr × Rev Fill),
    (emitBlock f b acc).1.size = acc.1.size + blockSize b

end
end LeanVM.Compiler
