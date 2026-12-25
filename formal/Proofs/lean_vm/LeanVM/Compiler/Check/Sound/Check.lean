/-
  LeanVM.Compiler.Check.Sound.Check

  The soundness check of a placed function.
-/

module

public import LeanVM.Compiler.Place
public import LeanVM.Parameters.MulN
public import LeanVM.Compiler.Check.Sound.Parts

/-!
# The soundness check of a placed function

`chkBT ctx shared R P W ss none body f k` walks the statements `ss` of a core function and their placed code `body`
together from the facts `f`, and ends with `k` on what is left. A core atom is accepted when the next instruction gives
it, or when the facts do (a pooled result: no instruction), and an instruction no atom takes is passed and its fact
learned: the plumbing (a pooled `1`, the frame's own pointer, a shifted pointer made a product). Facts learned in a
branch or an arm are dropped at its end.

* `P` is any lookup that agrees with the function's places where it answers.
* `R : V → Nat` is a second one, cheaper for the kernel, that builds no `Option`: `n` for cell `n` where `1 ≤ n <
  2^20`. Any other number says nothing, and there `P` is read.
* `W : Nat` is the cells whose facts are worth keeping, one bit each: the walk learns no other. Any `W` is sound.

An instruction is first compared with the relation through `R` alone (`fastOp`). The general comparison
(`CheckS.miOp`: shifted places, products, commuted operands) runs where that fails.

`SoundFn` (`Sound/Fn.lean`) is what a function's checks give, by pieces (`Sound/PiecesSound.lean`).
-/

namespace LeanVM.Compiler.CheckT

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Compiler LeanVM.Compiler.CheckS

@[expose] public section

/-- Bit `i` of `S`. -/
def bit (S i : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight S i) 1) 1

/-- `learn`, for a cell of `W` only. -/
def learnW (W : Nat) (f : Facts) (o : LOp) (k : Facts → Bool) : Bool :=
  match o with
  | .set c _ => bif bit W c then learn f o k else k f
  | .xor _ _ c => bif bit W c then learn f o k else k f
  | .mul _ _ c => bif bit W c then learn f o k else k f
  | .deref p _ c m => match m with
      | .cell => bif bit W c then learn f o k else k f
      | .fp => bif bit W p then learn f o k else k f
      | .pc => k f
  | _ => k f

section
variable (R : V → Nat) (F : Places) (W : Nat)

/-- The place of `v` is cell `x`, by `R` alone. -/
def rAt (v : V) (x : Cell) : Bool := Nat.beq (R v) x && (Nat.ble 1 x && Nat.ble x 1048575)

def rAre : List V → List Cell → Bool
  | [], cs => match cs with
      | [] => true
      | _ => false
  | v :: vs, cs => match cs with
      | [] => false
      | c :: cs => rAt R v c && rAre vs cs

/-- The values are in the consecutive cells from `b`. -/
def rRun : List V → Nat → Bool
  | [], _ => true
  | v :: vs, b => rAt R v b && rRun vs (Nat.succ b)

/-- The instruction gives the relation, the places all cells and in order. -/
def fastOp (f : Facts) (m : Mi) (o : LOp) : Bool :=
  match m with
  | .set d k => match o with
      | .set o v => match v with
          | .const a b c => rAt R d o && (Nat.beq a k.1 && (Nat.beq b k.2.1 && Nat.beq c k.2.2))
          | _ => false
      | _ => false
  | .add d a b => match o with
      | .xor x y z => rAt R d z && (rAt R a x && rAt R b y)
      | _ => false
  | .mul d a b => match o with
      | .mul x y z => rAt R d z && (rAt R a x && rAt R b y)
      | _ => false
  | .load d p off => match o with
      | .deref x off' y mode => match mode with
          | .cell => rAt R p x && (Nat.beq off off' && rAt R d y)
          | _ => false
      | _ => false
  | .eq a b => match o with
      | .mul x y z => rAt R a x && (rAt R b z && isOne f y)
      | _ => false
  | .inK _ _ => false
  | .frame _ _ => false
  | .kec ins outs fl => match o with
      | .keccak m0 m1 m2 m3 t b8 cap out x0 x1 fl' =>
          rRun R outs out && (rAre R ins [m0, m1, m2, m3, t, Nat.succ t, Nat.add t 2, Nat.add t 3, b8, cap,
            Nat.succ cap, Nat.add cap 2, Nat.add cap 3, x0, Nat.succ x0, x1, Nat.succ x1] &&
          (sameFlags fl' fl && Nat.beq outs.length (keccakOutCount fl)))
      | _ => false

/-- One relation: from the next instruction, or the facts, or after passing the next instruction. -/
def miStepT (main : Bool) (m : Mi) : List PStmt → Facts → Cont → Bool
  | [], f, k => miPool F main f m && k [] f
  | s :: ps, f, k =>
      match s with
      | .op _ o =>
          bif fastOp R f m o then learnW W f o fun f => k ps f
          else bif miOp F f m o then learnW W f o fun f => k ps f
          else bif miPool F main f m then k (s :: ps) f
          else plain o && learnW W f o fun f => miStepT main m ps f k
      | _ => miPool F main f m && k (s :: ps) f

def miStepsT (main : Bool) : List Mi → List PStmt → Facts → Cont → Bool
  | [], ps, f, k => k ps f
  | m :: ms, ps, f, k => miStepT R F W main m ps f fun ps f => miStepsT main ms ps f k

/-- Pass the instructions before the next statement that is none, learning them. -/
def skipT : List PStmt → Facts → Cont → Bool
  | [], f, k => k [] f
  | s :: ps, f, k =>
      match s with
      | .op _ o => plain o && learnW W f o fun f => skipT ps f k
      | _ => k (s :: ps) f

/-- `cellIs`, by `R` first. -/
def cellT (f : Facts) (v : V) (x : Cell) : Bool := bif rAt R v x then true else cellIs F f v x

def cellsT (f : Facts) (vs : List V) (cs : List Cell) : Bool := bif rAre R vs cs then true else cellsAre F f vs cs

def areT (vs : List V) (cs : List Cell) : Bool := bif rAre R vs cs then true else areAt F vs cs

def runT (vs : List V) (base : Nat) : Bool := bif rRun R vs base then true else runAt F vs base

end

section
variable (ctx : Ctx) (shared : List (List FnId × Nat)) (R : V → Nat) (F : Places) (W : Nat)

def retT (vs : List V) : Bool := Nat.beq vs.length ctx.retCells && runT R F vs (2 + ctx.argCells)

mutual
/-- A block, from an open chain or none, then `k` on what is left. -/
def chkBT : List Stmt → Option Open → List PStmt → Facts → Cont → Bool
  | [], o, ps, f, k => match o with
      | none => k ps f
      | some _ => false
  | s :: ss, o, ps, f, k =>
      chkST s (bareRet ss) (nextSel ss) o ps f fun o ps f => chkBT ss o ps f k

def chkST : Stmt → Bool → Option V → Option Open → List PStmt → Facts → (Option Open → Cont) → Bool
  | .atom a, _, _, o, ps, f, k => match o with
      | none => miStepsT R F W ctx.isMain (atomMi a) ps f fun ps f => k none ps f
      | some _ => false
  | .ite c z nz, _, _, o, ps, f, k => match o with
      | some _ => false
      | none => skipT W ps f fun ps f => match ps with
        | .ite _ lc _ sfp zero hasElse _ one nonzero :: ps =>
            cellT R F f c lc && (isSelf f ctx.isMain sfp &&
            (chkBT z none zero f (fun ps _ => exitOk .last ps) &&
            ((match hasElse with
              | true => isOne f one && chkBT nz none nonzero f (fun ps _ => exitOk .last ps)
              | false => nz.isEmpty) && k none ps f)))
        | _ => false
  | .match_ x arms, _, nx, o, ps, f, k => match o with
      | some o => stageOk F nx (fun e e' bs => chkArmsT arms bs f e e') (fun o => k o ps f) o
      | none => skipT W ps f fun ps f => match ps with
        | .chain _ join lx _ one sfp firsts stages :: ps =>
            cellT R F f x lx && (isSelf f ctx.isMain sfp && (isOne f one &&
              stageOk F nx (fun e e' bs => chkArmsT arms bs f e e') (fun o => k o ps f)
                ⟨join, one, sfp, firsts, stages⟩))
        | _ => false
  | .call g args rets, _, _, o, ps, f, k => match o with
      | some _ => false
      | none => skipT W ps f fun ps f => match ps with
        | .call _ c :: ps =>
            callOk ctx g args.length rets.length c && (!c.tail && (isOne f c.oc &&
              (cellsT R F f args c.args && (areT R F rets c.rets && k none ps f))))
        | _ => false
  | .callIf c g args, bare, _, o, ps, f, k => match o with
      | some _ => false
      | none => skipT W ps f fun ps f => match ps with
        | .call _ cs :: ps =>
            callOk ctx g args.length 0 cs && ((!cs.tail || (bare && Nat.beq ctx.retCells 0)) &&
              (cs.rets.isEmpty && (cellT R F f c cs.oc && (cellsT R F f args cs.args && k none ps f))))
        | .loopNext _ callee nfp _ oc one las consts :: ps =>
            Nat.beq callee g && (Nat.beq g ctx.id && (isCallee ctx.sigs args.length 0 g &&
              ((bare && Nat.beq ctx.retCells 0) && (isOne f one && (isNext ctx f nfp &&
              (cellT R F f c oc && (cellsT R F f args las &&
              (decide (consts = nextConsts (constsOf ctx.loops g) las) && k none ps f))))))))
        | _ => false
  | .dispatch x fs args rets, _, _, o, ps, f, k => match o with
      | some _ => false
      | none => skipT W ps f fun ps f => match ps with
        | .dispatch _ cs _ _ lx _ one first las lrs :: ps =>
            decide (cs = fs) && (decide ((fs, first) ∈ shared) &&
              ((fs.all fun g => isCallee ctx.sigs args.length rets.length g && !registered ctx g) &&
              (isOne f one && (cellT R F f x lx && (cellsT R F f args las &&
              (areT R F rets lrs && k none ps f))))))
        | _ => false
  | .ret vs, _, _, o, ps, f, k => match o with
      | some _ => false
      | none => skipT W ps f fun ps f => match ps with
        | .ret _ one :: ps => !ctx.isMain && (isOne f one && (retT ctx R F vs && k none ps f))
        | .halt _ _ _ :: ps => ctx.isMain && (retT ctx R F vs && k none ps f)
        | _ => false

/-- The arms of a `match`, all but the last leaving by `ex`, the last by `exLast`. -/
def chkArmsT : List (List Stmt) → List (List PStmt) → Facts → Exit → Exit → Bool
  | [], bs, _, _, _ => match bs with
      | [] => true
      | _ => false
  | a :: as, bs, f, ex, exLast => match bs with
      | [] => false
      | b :: bs =>
          chkBT a none b f (fun ps _ => exitOk (match as with | [] => exLast | _ => ex) ps) &&
            chkArmsT as bs f ex exLast
end

end

/-- What the check takes of a function: nothing of its trace. -/
def ctxT (loops : Loops) (sigs : FMap (Nat × Nat)) (id args rets : Nat) : Ctx :=
  { name := "", id, isMain := id == 1, argCells := args, retCells := rets, loops, sigs, fuel := 0 }

end
end LeanVM.Compiler.CheckT
