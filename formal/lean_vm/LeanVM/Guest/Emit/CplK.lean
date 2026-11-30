/-
  LeanVM.Guest.Emit.CplK

  Completeness's checks of the emitter's choices, riding the kernel's walk (`EmitK.lean`): a
  companion state threaded beside the emitter's, one run.
-/

module

public import LeanVM.Guest.Emit.EmitKH
public import LeanVM.Guest.Emit.EmitK2
public import LeanVM.Guest.B2C.Types
public import LeanVM.Guest.B2C.Tail
public import LeanVM.Guest.Memory.Fresh
public import LeanVM.Guest.Memory.Alloc

/-!
# Completeness's checks on the kernel's walk

The completeness hooks (`hooks`, `EmitKH.lean`'s `Hooks`) update a companion `CS` beside the
emitter's state, from each statement, its site and the states before and after it; the emitter's
state is `walkL`'s (`walkLH_fst`), so the companion never changes what is emitted.

The companion holds the path's instruction counts by opcode (`cnt`, the most over a branch's
paths at its join), the renumbered values named on every path (`nm`, a bitset, scoped), and the
conjunction of the checks of `Emit/Plumb.lean`'s `plumbOk` (`ok`) against the completeness data,
given per function (`Q`): the fixed cells (a trie by cell), the call sites, the table reads, the
callees' self cells (a small list by callee), the next frame's cells of a loop's tail arguments.

`emitOkKC` is `emitOkK` and the companion's verdict, from one run: `emitOkKC_spec`; `emitOkK2C` is a
pack's `emitOkK2` (the emitter, the cuts, returns, arities, entry) and the verdict, from one run
(`walkCutsH`, `walkLH` with the cuts' tests): `emitOkK2C_spec`.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
open LeanVM.Guest.Memory

@[expose] public section

namespace CplK

/-! ## Counts -/

/-- Counts by opcode, in `Opcode`'s order. -/
structure C6 where
  xor : ℕ := 0
  mul : ℕ := 0
  set : ℕ := 0
  deref : ℕ := 0
  jump : ℕ := 0
  keccak : ℕ := 0

def C6.add (a b : C6) : C6 :=
  ⟨Nat.add a.xor b.xor, Nat.add a.mul b.mul, Nat.add a.set b.set, Nat.add a.deref b.deref,
    Nat.add a.jump b.jump, Nat.add a.keccak b.keccak⟩

def C6.max (a b : C6) : C6 :=
  ⟨Nat.max a.xor b.xor, Nat.max a.mul b.mul, Nat.max a.set b.set, Nat.max a.deref b.deref,
    Nat.max a.jump b.jump, Nat.max a.keccak b.keccak⟩

/-- At most the list `l`, in `Opcode`'s order, `0` past its end. -/
def C6.le (a : C6) (l : List ℕ) : Bool :=
  Nat.ble a.xor (l.getD 0 0) && Nat.ble a.mul (l.getD 1 0) && Nat.ble a.set (l.getD 2 0) &&
    Nat.ble a.deref (l.getD 3 0) && Nat.ble a.jump (l.getD 4 0) && Nat.ble a.keccak (l.getD 5 0)

/-- `c` with one more instruction like `i`. -/
def C6.inc (i : EInstr) (c : C6) : C6 :=
  C6.casesOn (motive := fun _ ↦ C6) c fun a b d e f g ↦
  EInstr.casesOn (motive := fun _ ↦ C6) i
    (fun _ _ _ ↦ ⟨Nat.succ a, b, d, e, f, g⟩) (fun _ _ _ ↦ ⟨a, Nat.succ b, d, e, f, g⟩)
    (fun _ _ ↦ ⟨a, b, Nat.succ d, e, f, g⟩) (fun _ _ _ _ ↦ ⟨a, b, d, Nat.succ e, f, g⟩)
    (fun _ _ _ ↦ ⟨a, b, d, Nat.succ e, f, g⟩) (fun _ _ _ ↦ ⟨a, b, d, e, Nat.succ f, g⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ ↦ ⟨a, b, d, e, f, Nat.succ g⟩) (fun _ ↦ ⟨a, b, d, e, f, g⟩)

/-- `c` plus the counts of the first `n` instructions of `out`. -/
def outCnt (out : List EInstr) : ℕ → C6 → C6 :=
  List.rec (motive := fun _ ↦ ℕ → C6 → C6) (fun _ c ↦ c)
    (fun i _ r n c ↦ Nat.rec (motive := fun _ ↦ C6) c (fun m _ ↦ r m (C6.inc i c)) n) out

/-- `c` plus what was emitted from `st` to `st'`. -/
def spanAdd (st st' : St) (c : C6) : C6 := outCnt st'.out (Nat.sub st'.pc st.pc) c

/-! ## The completeness data -/

/-- **Completeness's data of a function**: its fixed cells by cell, its call sites, its table
reads `(selector, target cell, base)`, its callees' self cells, the next frame's cells of its tail
arguments, its frame size and whether it is a loop helper. -/
structure Q where
  stat : Trie B2C.PC
  sites : List B2C.Site
  arms : List (ℕ × ℕ × ℕ)
  selfs : List (FnId × List ℕ)
  nx : List ℕ
  fs : ℕ
  loop : Bool
  name : FnId
  /-- The values a `match` or a dispatch selects on, by number, as a bitset (`0`: none). -/
  sels : ℕ
  /-- The `match`es whose arms are counted separately, by selector: each arm's counts (`B2C.armRaw`). -/
  acs : List (ℕ × List (List ℕ))
  /-- The chained `match`es (`B2C.Plumb.chains`). -/
  chains : List (ℕ × ℕ × List ℕ × ℕ × ℕ)

/-- **The companion**: the path's counts up to the state `base`, the selectors named, the checks so
far, and two fields running between a `match`'s arms: the counts of the arms to come if counted
separately (`ac`), and `pend`: `0`, or the path stands past a `match` chained into the next one's arms
(between its arms: one more than the chain's target cells the arms to come may still use). -/
structure CS where
  cnt : C6
  /-- The state the counts reach. -/
  base : St
  nm : ℕ
  ok : Bool
  ac : List (List ℕ)
  pend : ℕ

def memN (c : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ ↦ Bool) false (fun d _ r ↦ Nat.beq c d || r) l

def beqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && beqL as bs
  | _, _ => false

def idxs (vs : List Core.V) : List ℕ := vs.map (·.idx)

/-- A callee's self cells, by index. -/
def selfsOf (l : List (FnId × List ℕ)) (f : FnId) : List ℕ :=
  match l.find? (fun p ↦ p.1 == f) with
  | some p => p.2
  | none => []

section Checks

variable (X : Ctx) (cl : Core.V → ℕ) (q : Q)

def inF (c : ℕ) : Bool := Nat.ble 2 c && Nat.blt c q.fs
def vOk (v : Core.V) : Bool := inF q (cl v) || memN (cl v) q.nx
def vsOk (vs : List Core.V) : Bool :=
  List.rec (motive := fun _ ↦ Bool) true (fun v _ r ↦ vOk cl q v && r) vs
noncomputable def statImm (c : ℕ) (k : Imm) : Bool :=
  inF q c && (match getF q.stat c with
    | some (.k k0 k1) => immOk X k0 k1 k
    | _ => false)
noncomputable def statFpg (c e : ℕ) : Bool :=
  inF q c && (match getF q.stat c with
    | some (.fpg e') => Nat.beq e e'
    | _ => false)
noncomputable def plumbOk1 : Plumb → Bool
  | .const c k0 k1 => statImm X q c (.lit k0 k1)
  | .gp c e => statImm X q c (.gp e)
  | .selfFp a o => statFpg q a o && statFpg q o 0
  | .fa _ _ _ => true
noncomputable def plumbsOk (ps : List Plumb) : Bool :=
  List.rec (motive := fun _ ↦ Bool) true (fun p _ r ↦ plumbOk1 X q p && r) ps
def atomOk (s : Site) : Core.Atom → Bool
  | .const d _ => bif Nat.beq s.form 1 then true else vOk cl q d
  | .add d a b => bif Nat.beq s.form 1 then true else vsOk cl q [d, a, b]
  | .mul d a b => bif Nat.beq s.form 1 then true else vsOk cl q [d, a, b]
  | .copy d s' => bif Nat.beq (cl d) (cl s') then true else vsOk cl q [d, s']
  | .load d p _ => bif Nat.beq s.form 1 then true else vsOk cl q [d, p]
  | .assertEq a b => vsOk cl q [a, b]
  | .assertNe x i p => vsOk cl q [x, i, p]
  | .rangeCheck x y t1 t2 k => vsOk cl q [x, y, k] && inF q (cl t1) && inF q (cl t2)
  | .assertInK a b => vsOk cl q [a, b]
  | .keccak ins outs _ _ => vsOk cl q ins && vsOk cl q outs
  | .frameAddr p _ => vOk cl q p
  | .hint _ => true
  | .touch t p => vOk cl q p && inF q (cl t)
def isN (v : Core.V) : Bool := v.path.isEmpty && Nat.beq v.tag 0
/-- The selectors among `vs` named. -/
def addN (nm : ℕ) (vs : List Core.V) : ℕ :=
  bif Nat.beq q.sels 0 then nm else
    List.rec (motive := fun _ ↦ ℕ → ℕ) (fun nm ↦ nm)
      (fun v _ r nm ↦ r (bif isN v && bit q.sels v.idx then setb nm v.idx else nm)) vs nm
def selN (nm : ℕ) (x : Core.V) : Bool := isN x && bit nm x.idx
/-- The first site with these arguments and returns (`B2C.siteOf`'s). -/
def siteBy (args rets : List Core.V) : Option B2C.Site :=
  q.sites.find? fun s ↦ beqL s.args (idxs args) && beqL s.rets (idxs rets)
def siteOk (args rets : List Core.V) (nfp tgt r : ℕ) : Bool :=
  match siteBy q args rets with
  | some s => Nat.beq s.q nfp && Nat.beq s.tgt tgt && Nat.beq s.r r
  | none => false
def noSite (args : List Core.V) : Bool :=
  match siteBy q args [] with
  | some _ => false
  | none => true
def armOk (x : Core.V) (en base : ℕ) : Bool :=
  q.arms.any fun a ↦ Nat.beq a.1 x.idx && Nat.beq a.2.1 en && Nat.beq a.2.2 base
/-- The chain of the plumbing data of the `match` on `x`, the first. -/
def chainOf (x : Core.V) : Option (ℕ × ℕ × List ℕ × ℕ × ℕ) := q.chains.find? fun ch ↦ Nat.beq ch.2.1 x.idx
/-- A chain `ch` into the next `match`'s arms through cell `en2`, the next selector in cell `xn`, its
table at `base`: each arm's target cell `en2`, the next selector named, at `xn`. -/
def chainCk (nm : ℕ) (ch : ℕ × ℕ × List ℕ × ℕ × ℕ) (en2 xn base : ℕ) : Bool :=
  ch.2.2.1.all (Nat.beq · en2) && Nat.beq ch.2.2.2.2 base && Nat.beq (cl ⟨[], 0, ch.2.2.2.1⟩) xn &&
    vOk cl q ⟨[], 0, ch.2.2.2.1⟩ && selN nm ⟨[], 0, ch.2.2.2.1⟩
/-- The arms' counts of the `match` on `x`, if counted separately (`[]` if not). -/
def armList (x : Core.V) : List (List ℕ) := (B2C.armRaw q.acs x.idx).getD []

end Checks

/-! ## The hooks -/

/-- The companion, every field evaluated. -/
def forceC (c : CS) : CS :=
  CS.casesOn (motive := fun _ ↦ CS) c fun cnt base nm ok ac pend ↦
  C6.casesOn (motive := fun _ ↦ CS) cnt fun a b d e f g ↦
  nseqK a fun a ↦ nseqK b fun b ↦ nseqK d fun d ↦ nseqK e fun e ↦ nseqK f fun f ↦ nseqK g fun g ↦
  nseqK nm fun nm ↦ bseqK ok fun ok ↦ nseqK pend fun pend ↦ ⟨⟨a, b, d, e, f, g⟩, base, nm, ok, ac, pend⟩

section Hooks

variable (X : Ctx) (cl : Core.V → ℕ) (np : ℕ) (q : Q)

/-- An atom's checks (`atomOk`) and the values it names, one dispatch. -/
def atomStep (s : Site) (nm : ℕ) (a : Core.Atom) : Bool × ℕ :=
  Core.Atom.casesOn (motive := fun _ ↦ Bool × ℕ) a
    (fun d _ ↦ (bif Nat.beq s.form 1 then true else vOk cl q d, addN q nm [d]))
    (fun d x y ↦ (bif Nat.beq s.form 1 then true else vsOk cl q [d, x, y], addN q nm [d, x, y]))
    (fun d x y ↦ (bif Nat.beq s.form 1 then true else vsOk cl q [d, x, y], addN q nm [d, x, y]))
    (fun d s' ↦ (bif Nat.beq (cl d) (cl s') then true else vsOk cl q [d, s'], addN q nm [d, s']))
    (fun d x _ ↦ (bif Nat.beq s.form 1 then true else vsOk cl q [d, x], addN q nm [d, x]))
    (fun x y ↦ (vsOk cl q [x, y], addN q nm [x, y]))
    (fun x i y ↦ (vsOk cl q [x, i, y], addN q nm [x, i, y]))
    (fun x y t1 t2 k ↦ (vsOk cl q [x, y, k] && inF q (cl t1) && inF q (cl t2), addN q nm [x, y, k]))
    (fun x y ↦ (vsOk cl q [x, y], addN q nm [x, y]))
    (fun ins outs _ _ ↦ (vsOk cl q ins && vsOk cl q outs, addN q (addN q nm ins) outs))
    (fun x run ↦ (vOk cl q x, addN q nm (x :: run)))
    (fun h ↦ (true, addN q nm (hintUses h)))
    (fun t x ↦ (vOk cl q x && inF q (cl t), addN q nm [x]))

/-- A call's checks at its site `s`, `st'` the state after it; a loop helper never calls itself but by
its tail call, its last. -/
noncomputable def callOk (s : Site) (f : FnId) (args rets : List Core.V) (st' : St) : Bool :=
  match s.cells with
  | nfp :: en :: _ => statImm X q en (.entry f) && inF q nfp && vsOk cl q args && vsOk cl q rets &&
      !(q.loop && f == q.name) &&
      (bif Nat.beq (Nat.land s.form 1) 1 then memN (Nat.add 2 args.length) (selfsOf q.selfs f) else true) &&
      siteOk q args rets nfp 0 (Nat.add X.entry (Nat.sub st'.pc rets.length))
  | _ => false

/-- A `callIf`'s checks at its site `s`: a conditional call, never a loop helper's call of itself, or
a loop helper's tail call (the emitter's `tail` keeps it before the body's `ret []`). -/
noncomputable def callIfOk (s : Site) (cv : Core.V) (f : FnId) (args : List Core.V) (st' : St) : Bool :=
  match Nat.beq (Nat.land s.form 4) 4, s.cells with
  | true, nfp :: en :: _ => statImm X q en (.entry f) && inF q nfp &&
      vOk cl q cv && vsOk cl q args && Nat.beq (Nat.land s.form 2) 0 && !(q.loop && f == q.name) &&
      (bif Nat.beq (Nat.land s.form 1) 1 then memN (Nat.add 2 args.length) (selfsOf q.selfs f) else true) &&
      siteOk q args [] nfp 0 (Nat.add X.entry st'.pc)
  | false, scale :: nfp :: en :: _ => plumbsOk X q s.mid && q.loop && !X.main &&
      statImm X q scale (.gp q.fs) && statImm X q en (.entry f) && vOk cl q cv && vsOk cl q args &&
      (statFpg q nfp q.fs || Nat.beq nfp (Nat.add q.fs (Nat.add 2 args.length))) &&
        memN (Nat.add 2 args.length) (selfsOf q.selfs f) && noSite q args
  | _, _ => false

/-- A dispatch's checks at its site `s`: a loop helper dispatches to none of itself. -/
noncomputable def dispatchOk (s : Site) (nm : ℕ) (x : Core.V) (fs' : List FnId) (args rets : List Core.V) : Bool :=
  match s.cells, s.tgts with
  | nfp :: jn :: en :: _, tJ :: _ => statImm X q jn (.pc tJ) && inF q nfp &&
      fs'.all (fun g ↦ !(q.loop && g == q.name)) &&
      inF q en && vOk cl q x && selN nm x && vsOk cl q args && vsOk cl q rets &&
      siteOk q args rets nfp en (Nat.add X.entry tJ)
  | _, _ => false

/-- A `ret`'s checks at its site `s`: `main` halts, returning nothing. -/
noncomputable def retOkC (s : Site) (vs : List Core.V) : Bool :=
  match X.main, s.cells with
  | true, d :: _ => statImm X q d .halt && vs.isEmpty
  | true, [] => false
  | false, _ => plumbsOk X q s.mid && runCells (Nat.add 2 np) (vs.map cl) && (vs.map cl).all (inF q)

/-- **A statement that does not branch**: its checks at its site and the values it names. -/
noncomputable def stmtStep (s : Site) (nm : ℕ) (st' : St) : Core.Stmt → Bool × ℕ
  | .atom a => atomStep cl q s nm a
  | .call f args rets => (callOk X cl q s f args rets st', addN q (addN q nm args) rets)
  | .callIf cv f args => (callIfOk X cl q s cv f args st', addN q nm (cv :: args))
  | .dispatch x fs' args rets => (dispatchOk X cl q s nm x fs' args rets, addN q (addN q nm args) rets)
  | .ret vs => (retOkC X cl np q s vs, nm)
  | _ => (false, nm)

/-- An `ite`'s header checks at its site `s`. -/
noncomputable def iteOk (s : Site) (cv : Core.V) : Bool :=
  plumbsOk X q s.pre && vOk cl q cv &&
    (match s.cells, s.tgts with
     | bd :: _ :: ed :: _, tB :: tJ :: _ => statImm X q bd (.pc tB) && statImm X q ed (.pc tJ)
     | bd :: _, tB :: _ => statImm X q bd (.pc tB)
     | _, _ => false)

/-- A `match_`'s header checks at its site `s`, the path at a chain's jump (`pend`) exactly when the
previous `match` chains into this one (`form` bit `2`): its selector named, its header's cells unless
chained into. -/
noncomputable def matchOk (s : Site) (pend nm : ℕ) (x : Core.V) : Bool :=
  vOk cl q x && selN nm x &&
    (bif Nat.beq (Nat.land s.form 2) 2 then false else Nat.beq (Nat.land s.form 1) 0 && Nat.beq pend 0 &&
      plumbsOk X q s.pre &&
      (match s.cells, s.tgts with
       | jn :: en :: _, tJ :: _ => statImm X q jn (.pc tJ) && inF q en && armOk q x en (Nat.add X.tblBase s.tbl)
       | _, _ => false))

/-- A `match_`'s chain at its site `s`, chained out (`form` bit `1`): the chain's checks, its target cell
in the frame, and the running `pend` past its header (one more than the chain's cells); else `0`. -/
def chainStep (s : Site) (nm : ℕ) (x : Core.V) : Bool × ℕ :=
  bif Nat.beq (Nat.land s.form 1) 1 then
    (match s.chain, chainOf q x with
     | en2 :: xn :: nf :: _, some ch => (inF q en2 && chainCk cl q nm ch en2 xn (Nat.add X.tblBase nf),
         Nat.succ ch.2.2.1.length)
     | _, _ => (false, 0))
  else (true, 0)

/-- Past an arm of a chained `match`, a chain cell was left for it: the running `pend` is `0` or at least
`2`. -/
def pendOk (pend : ℕ) : Bool := Nat.beq pend 0 || Nat.blt 1 pend

/-- **The completeness hooks.** -/
noncomputable def hooks : Hooks CS where
  stmt t st st' c :=
    match (pop st).1 with
    | s =>
      match stmtStep X cl np q s c.nm st' t with
      | (ok, nm) => ⟨spanAdd c.base st' c.cnt, st', nm, c.ok && plumbsOk X q s.pre && ok, c.ac, 0⟩
  iteIn cv st st2 c :=
    ⟨spanAdd c.base st2 c.cnt, st2, addN q c.nm [cv], c.ok && iteOk X cl q (pop st).1 cv, c.ac, 0⟩
  iteElse _ sA' c2 cA := ⟨c2.cnt, sA', c2.nm, cA.ok, c2.ac, 0⟩
  iteEnd1 _ c2 cA := ⟨cA.cnt, cA.base, c2.nm, cA.ok, c2.ac, 0⟩
  iteEnd sA sA' c2 cA cB := ⟨C6.max (spanAdd sA sA' cA.cnt) cB.cnt, cB.base, c2.nm, cB.ok, c2.ac, 0⟩
  matchIn x st st2 c := ⟨spanAdd c.base st2 c.cnt, st2, c.nm,
    c.ok && matchOk X cl q (pop st).1 c.pend c.nm x && (chainStep X cl q (pop st).1 c.nm x).1, armList q x,
    (chainStep X cl q (pop st).1 c.nm x).2⟩
  armIn c0 r := ⟨bif r.ac.isEmpty then c0.cnt else {}, r.base, c0.nm, r.ok, [], 0⟩
  armOut sA sJ c0 r a :=
    match r.ac with
    | [] => ⟨C6.max r.cnt (spanAdd sA sJ a.cnt), sJ, c0.nm, a.ok && pendOk r.pend, [], Nat.pred r.pend⟩
    | b :: bs => ⟨r.cnt, sJ, c0.nm, a.ok && pendOk r.pend && C6.le (spanAdd sA sJ a.cnt) b, bs, Nat.pred r.pend⟩
  matchOut c r := ⟨r.cnt, r.base, c.nm, r.ok, c.ac, r.pend⟩
  nil st c := ⟨spanAdd c.base st c.cnt, st, c.nm, c.ok, c.ac, 0⟩
  force := forceC

end Hooks

mutual
/-- The selectors of a block, by number, onto the bitset `acc`. -/
def selsL : List Core.Stmt → ℕ → ℕ
  | [], acc => acc
  | s :: ss, acc => selsL ss (selsS s acc)
/-- The selectors of a statement. -/
def selsS : Core.Stmt → ℕ → ℕ
  | .ite _ z n, acc => selsL n (selsL z acc)
  | .match_ x arms, acc => selsA arms (setb acc x.idx)
  | .dispatch x _ _ _, acc => setb acc x.idx
  | _, acc => acc
/-- The selectors of arms. -/
def selsA : List (List Core.Stmt) → ℕ → ℕ
  | [], acc => acc
  | a :: as, acc => selsA as (selsL a acc)
end

/-- The completeness data of function `cf` at choices `A`, from its plumbing data `P` and its
callees' self cells `selfs`. -/
noncomputable def qOf (cf : Core.Fn) (A : Choices) (P : B2C.Plumb) (selfs : List (FnId × List ℕ))
    (acs : List (ℕ × List (List ℕ))) : Q :=
  ⟨P.stat.foldl (fun t p ↦ setF p.2 indexDepth t p.1) .nil, P.sites, P.arms, selfs,
    B2C.nextCells A.locs A.fs (B2C.tailArgsL cf), A.fs, cf.loop, cf.id, selsL cf.body 0, acs, P.chains⟩

/-- The companion at a function's entry: no counts, its parameters named. -/
def c0Of (cf : Core.Fn) (A : Choices) (X : Ctx) (q : Q) : CS :=
  ⟨{}, init cf.params.length X.main A.fp0 A.sites, addN q 0 cf.params, true, [], 0⟩

/-- The companion's verdict. -/
def finalC (P : B2C.Plumb) (c : CS) : Bool := c.ok && C6.le c.cnt P.pmax

end CplK

open CplK in
/-- **The emitter's check and completeness's, for the kernel**: one run of the walk with the
completeness hooks (`emitOkKH`), the function's static conditions. -/
noncomputable def emitOkKC (X : Ctx) (jt : Trie ℕ) (cf : Core.Fn) (A : Choices) (code : List OffsetInstruction)
    (fresh : Bool) (P : B2C.Plumb) (acs : List (ℕ × List (List ℕ))) (selfs : List (FnId × List ℕ)) : Bool :=
  B2C.lastOkC cf.body &&
    (bif has A.fp0 then statFpg (qOf cf A P selfs acs) A.fp0 0 else true) &&
    emitOkKH (hooks X (cellOf (mkT indexDepth A.locs)) cf.params.length (qOf cf A P selfs acs)) X jt cf A code fresh
      (c0Of cf A X (qOf cf A P selfs acs)) (fun _ c ↦ finalC P c)

open CplK in
theorem emitOkKC_spec {X : Ctx} {jt : Trie ℕ} {cf : Core.Fn} {A : Choices} {code : List OffsetInstruction}
    {fresh : Bool} {P : B2C.Plumb} {acs : List (ℕ × List (List ℕ))} {selfs : List (FnId × List ℕ)}
    (h : emitOkKC X jt cf A code fresh P acs selfs = true) :
    emitOkK X jt cf A code fresh = true ∧ B2C.lastOkC cf.body = true ∧
      (has A.fp0 = true → statFpg (qOf cf A P selfs acs) A.fp0 0 = true) ∧
      finalC P (runKH (hooks X (cellOf (mkT indexDepth A.locs)) cf.params.length (qOf cf A P selfs acs)) X cf A
        (c0Of cf A X (qOf cf A P selfs acs))).2 = true := by
  simp only [emitOkKC, Bool.and_eq_true] at h
  obtain ⟨⟨hl, hf⟩, hk⟩ := h
  obtain ⟨h1, h2⟩ := emitOkKH_spec _ hk
  refine ⟨h1, hl, fun hh ↦ ?_, h2⟩
  simpa [hh] using hf

/-- **`walkLH` with the cuts' tests**: `walkCuts` on pairs, the body's walk with a companion. -/
noncomputable def walkCutsH {C : Type} (H : Hooks C) (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) :
    List Core.Stmt → ℕ → List Check.Cut → Bool → St × C → (St × C) × Bool :=
  List.rec (motive := fun _ ↦ ℕ → List Check.Cut → Bool → St × C → (St × C) × Bool)
    (fun i cs ok p ↦ ((lNil p.1, H.nil p.1 p.2), ok && (cutsHere i p.1 cs).1 && (cutsHere i p.1 cs).2.isEmpty))
    (fun s _ r i cs ok p ↦ bseqK (ok && (cutsHere i p.1 cs).1) fun ok' ↦
      r (Nat.succ i) (cutsHere i p.1 cs).2 ok' (walkSH H X cl fs np s (chainOk s (forceS p.1), H.force p.2)))

/-- `walkCutsH`'s pair is `walkLH`'s. -/
theorem walkCutsH_fst {C : Type} (H : Hooks C) (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) :
    ∀ (ss : List Core.Stmt) (i : ℕ) (cs : List Check.Cut) (ok : Bool) (p : St × C),
      (walkCutsH H X cl fs np ss i cs ok p).1 = walkLH H X cl fs np ss p
  | [], _, _, _, _ => rfl
  | s :: ss, i, cs, ok, p => by
    show (bseqK (ok && (cutsHere i p.1 cs).1) fun ok' ↦ walkCutsH H X cl fs np ss (Nat.succ i) (cutsHere i p.1 cs).2 ok'
      (walkSH H X cl fs np s (chainOk s (forceS p.1), H.force p.2))).1 =
        walkLH H X cl fs np ss (walkSH H X cl fs np s (chainOk s (forceS p.1), H.force p.2))
    simp only [bseqK_eq]
    exact walkCutsH_fst H X cl fs np ss _ _ _ _

/-- `walkCutsH`'s verdict is `walkCuts`' on the emitter's states. -/
theorem walkCutsH_snd {C : Type} (H : Hooks C) (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) :
    ∀ (ss : List Core.Stmt) (i : ℕ) (cs : List Check.Cut) (ok : Bool) (p : St × C),
      (walkCutsH H X cl fs np ss i cs ok p).2 = (walkCuts X cl fs np ss i cs ok p.1).2
  | [], _, _, _, _ => rfl
  | s :: ss, i, cs, ok, p => by
    show (bseqK (ok && (cutsHere i p.1 cs).1) fun ok' ↦ walkCutsH H X cl fs np ss (Nat.succ i) (cutsHere i p.1 cs).2 ok'
      (walkSH H X cl fs np s (chainOk s (forceS p.1), H.force p.2))).2 =
        (bseqK (ok && (cutsHere i p.1 cs).1) fun ok' ↦ walkCuts X cl fs np ss (Nat.succ i) (cutsHere i p.1 cs).2 ok'
          (walkS X cl fs np s (chainOk s (forceS p.1)))).2
    simp only [bseqK_eq]
    rw [walkCutsH_snd H X cl fs np ss, walkSH_fst]

open CplK in
/-- **A pack's emitter check and completeness's in one run**: `emitOkK2`'s (the emitter and the cuts on
the walk with the completeness hooks, the returns, arities, entry), and the hooks' verdict. -/
noncomputable def emitOkK2C (X : Ctx) (jt : Trie ℕ) (cf : Core.Fn) (A : Choices) (code : List OffsetInstruction)
    (fresh : Bool) (C : Cert) (ss : List Sig) (P : B2C.Plumb) (acs : List (ℕ × List (List ℕ)))
    (selfs : List (FnId × List ℕ)) : Bool :=
  B2C.lastOkC cf.body &&
    (bif has A.fp0 then statFpg (qOf cf A P selfs acs) A.fp0 0 else true) &&
    Nat.blt A.locs.length 1048576 &&
    (fun cl : Core.V → ℕ ↦
      (fun q : (St × CplK.CS) × Bool ↦ finalOk X jt code fresh q.1.1 && finalC P q.1.2 && q.2)
          (walkCutsH (hooks X cl cf.params.length (qOf cf A P selfs acs)) X cl A.fs cf.params.length cf.body 0 X.cuts
            true (init cf.params.length X.main A.fp0 A.sites, c0Of cf A X (qOf cf A P selfs acs))) &&
        retOkK cf C && arityOkK cf ss && entryOkT cf C A cl) (cellOf (mkT indexDepth A.locs))

open CplK in
/-- `emitOkK2C` on the generator's cell trie `T`, as `emitOkK2L`. -/
noncomputable def emitOkK2CL (X : Ctx) (jt : Trie ℕ) (cf : Core.Fn) (A : Choices) (code : List OffsetInstruction)
    (fresh : Bool) (C : Cert) (ss : List Sig) (P : B2C.Plumb) (acs : List (ℕ × List (List ℕ)))
    (selfs : List (FnId × List ℕ)) (T : Trie ℕ) : Bool :=
  B2C.lastOkC cf.body &&
    (bif has A.fp0 then statFpg (qOf cf A P selfs acs) A.fp0 0 else true) &&
    locOk T A.locs &&
    (fun cl : Core.V → ℕ ↦
      (fun q : (St × CplK.CS) × Bool ↦ finalOk X jt code fresh q.1.1 && finalC P q.1.2 && q.2)
          (walkCutsH (hooks X cl cf.params.length (qOf cf A P selfs acs)) X cl A.fs cf.params.length cf.body 0 X.cuts
            true (init cf.params.length X.main A.fp0 A.sites, c0Of cf A X (qOf cf A P selfs acs))) &&
        retOkK cf C && arityOkK cf ss && entryOkR cf C A cl) (cellOf T)

open CplK in
theorem emitOkK2C_of_L {X : Ctx} {jt : Trie ℕ} {cf : Core.Fn} {A : Choices} {code : List OffsetInstruction}
    {fresh : Bool} {C : Cert} {ss : List Sig} {P : B2C.Plumb} {acs : List (ℕ × List (List ℕ))}
    {selfs : List (FnId × List ℕ)} {T : Trie ℕ} (hl : A.locs = C.locs)
    (h : emitOkK2CL X jt cf A code fresh C ss P acs selfs T = true) :
    emitOkK2C X jt cf A code fresh C ss P acs selfs = true := by
  simp only [emitOkK2CL, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hl0, hf⟩, hT⟩, ⟨⟨hw, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨hn, hc, hcl⟩ := locOk_spec hT
  rw [hcl] at hw h5
  have hb : Nat.blt A.locs.length 1048576 = true := Nat.blt_eq.mpr (lt_of_lt_of_eq hn rfl)
  rw [hl] at hn hc
  simp only [emitOkK2C, hl0, hf, hb, hw, h3, h4, entryOkT_of_R hn hc h5, Bool.and_self]

open CplK in
theorem emitOkK2C_spec {X : Ctx} {jt : Trie ℕ} {cf : Core.Fn} {A : Choices} {code : List OffsetInstruction}
    {fresh : Bool} {C : Cert} {ss : List Sig} {P : B2C.Plumb} {acs : List (ℕ × List (List ℕ))}
    {selfs : List (FnId × List ℕ)} (h : emitOkK2C X jt cf A code fresh C ss P acs selfs = true) :
    emitOkK2 X jt cf A code fresh C ss = true ∧ B2C.lastOkC cf.body = true ∧
      (has A.fp0 = true → statFpg (qOf cf A P selfs acs) A.fp0 0 = true) ∧
      finalC P (runKH (hooks X (cellOf (mkT indexDepth A.locs)) cf.params.length (qOf cf A P selfs acs)) X cf A
        (c0Of cf A X (qOf cf A P selfs acs))).2 = true := by
  simp only [emitOkK2C, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hl, hf⟩, hn⟩, ⟨⟨⟨⟨⟨h1, h2⟩, hcut⟩, h3⟩, h4⟩, h5⟩⟩ := h
  rw [walkCutsH_fst] at h1 h2
  rw [walkCutsH_snd] at hcut
  have hfst := walkLH_fst (hooks X (cellOf (mkT indexDepth A.locs)) cf.params.length (qOf cf A P selfs acs)) X
    (cellOf (mkT indexDepth A.locs)) A.fs cf.params.length cf.body
    (init cf.params.length X.main A.fp0 A.sites, c0Of cf A X (qOf cf A P selfs acs))
  have hw : finalOk X jt code fresh (walkL X (cellOf (mkT indexDepth A.locs)) A.fs cf.params.length cf.body
      (init cf.params.length X.main A.fp0 A.sites)) = true := by rw [← hfst]; exact h1
  refine ⟨?_, hl, fun hh ↦ by simpa [hh] using hf, h2⟩
  unfold emitOkK2
  simp only [walkCuts_fst, hn, hw, hcut, h3, h4, h5, Bool.and_self]

end
end LeanVM.Guest.Emit
