module

public import LeanVM.Compiler.Kernel.Moded
public import LeanVM.Compiler.Kernel.Prim
public import LeanVM.Compiler.PlaceTable
public import Mathlib.Util.CompileInductive

/-!
# The modedness walk on packed state

`wL` is the walk of `chkL` with a state the kernel reads and writes in one step each: the written cells and the cells
of `1` as masks (`St.S`, `St.O`), the written heap slots as a mask of offsets for each pointer cell (`St.H`), and what a
branch gained there apart (`St.G`), for the joins. Places are read as codes (`cod`), the hints of an instruction only
where the mask `Env.HM` says there are some. Every component is evaluated before it is passed on.
-/

namespace LeanVM.Compiler.ModedWalk

open LeanVM.Compiler.Kernel LeanVM.Core LeanVM.Core.Memory LeanVM.Semantics LeanVM.Parameters

@[expose] public section

/-! ## Evaluation -/

/-! The generator runs this walk compiled too: by `casesOn` and inlined, these evaluate the branch taken only, which
`Kernel.ife`, `Kernel.band` and `Kernel.bor` do not. -/

@[macro_inline] def ife {β : Type} (c : Bool) (t e : β) : β := Bool.casesOn (motive := fun _ => β) c e t
@[macro_inline] def band (a b : Bool) : Bool := Bool.casesOn (motive := fun _ => Bool) a false b
@[macro_inline] def bor (a b : Bool) : Bool := Bool.casesOn (motive := fun _ => Bool) a b true
/-- `k b`, `b` evaluated first. -/
def seqB {β : Type} (b : Bool) (k : Bool → β) : β := Bool.casesOn (motive := fun _ => β) b (k false) (k true)

local infixr:36 " &. " => band

/-! ## Masks -/

/-- The mask of `c` alone. -/
def oneB (c : ℕ) : ℕ := Nat.shiftLeft 1 (Nat.add c 64)
/-- **The bits of `M` added to `S`.** The kernel hashes a number by its low 64 bits, and compares the terms of equal
hash in its caches one by one. A mask that grows from bit 0 soon has constant low bits, so every state of a walk that
carries it hashes alike and each step costs as much as the steps before it. So the low 64 bits of a mask here mean
nothing: bit `c` is at `c + 64`, and `mix` stirs the low ones with a residue of `M`. -/
def mix (S M : ℕ) : ℕ := Nat.lor (Nat.xor S (Nat.mod M 18446744073709551557)) M
def ins (S c : ℕ) : ℕ := mix S (oneB c)
/-- `n` ones. -/
def onesN (n : ℕ) : ℕ := Nat.pred (Nat.shiftLeft 1 n)
/-- The mask of the `n` from `b` on. -/
def runB (b n : ℕ) : ℕ := Nat.shiftLeft (onesN n) (Nat.add b 64)
def runIn (S b n : ℕ) : Bool :=
  natSeqK (onesN n) fun m => Nat.beq (Nat.land (Nat.shiftRight S (Nat.add b 64)) m) m
def insRun (S b n : ℕ) : ℕ := mix S (runB b n)
def len {α : Type} (l : List α) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ r => Nat.succ r) l
def isNil {α : Type} (l : List α) : Bool := List.casesOn (motive := fun _ => Bool) l true fun _ _ => false
def allL {α : Type} (p : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ r => band (p a) r) l

/-- The offsets written through pointer cell `o`. -/
def getH (H : Trie ℕ) (o : ℕ) : ℕ := Option.casesOn (motive := fun _ => ℕ) (H.get o) 0 fun m => m

/-! ## The state -/

/-- Slots gained: offsets by pointer cell. -/
inductive GL where
  | nil
  | c (o m : ℕ) (t : GL)

compile_inductive% GL

/-- The queues: core hints, `HeapBuf` hints fired, `HeapBuf` atoms passed. -/
inductive Q where
  | e
  | mk (hq : List Core.Hint) (bq : List RHint) (cq : List Core.Hint)

def Q.hq : Q → List Core.Hint
  | .e => []
  | .mk h _ _ => h
def Q.bq : Q → List RHint
  | .e => []
  | .mk _ b _ => b
def Q.cq : Q → List Core.Hint
  | .e => []
  | .mk _ _ c => c

structure St where
  S : ℕ
  O : ℕ
  H : Trie ℕ
  G : GL
  cur : Option Atom
  q : Q
  res : Bool

/-- What the walk returns: the state, the core statements left, the next position. -/
inductive R where
  | no
  | ok (st : St) (cs : List Stmt) (pos : ℕ)

structure Env where
  t : PlaceTable
  LC : ℕ
  MC : ℕ
  HM : ℕ
  HT : NMap (List LHint)
  pk : V → ℕ → Bool

@[macro_inline] def chk (c : Bool) (r : R) : R := Bool.casesOn (motive := fun _ => R) c .no r

def nxt (n : ℕ) (st : St) (cs : List Stmt) : R := natSeqK n fun p => .ok st cs p

def putS (st : St) (S : ℕ) (k : St → R) : R :=
  St.casesOn (motive := fun _ => R) st fun _ O H G c q r => natSeqK S fun S => k ⟨S, O, H, G, c, q, r⟩
def putO (st : St) (O : ℕ) (k : St → R) : R :=
  St.casesOn (motive := fun _ => R) st fun S _ H G c q r => natSeqK O fun O => k ⟨S, O, H, G, c, q, r⟩
def putRes (st : St) (k : St → R) : R :=
  St.casesOn (motive := fun _ => R) st fun S O H G c q _ => k ⟨S, O, H, G, c, q, true⟩
def putQ (st : St) (q : Q) (k : St → R) : R :=
  St.casesOn (motive := fun _ => R) st fun S O H G c _ r => k ⟨S, O, H, G, c, q, r⟩
def clr (st : St) (k : St → R) : R :=
  St.casesOn (motive := fun _ => R) st fun S O H G _ q r => k ⟨S, O, H, G, none, q, r⟩
/-- The offsets `m` through pointer cell `o` written. -/
def putH (st : St) (o m : ℕ) (k : St → R) : R :=
  St.casesOn (motive := fun _ => R) st fun S O H G c q r => natSeqK m fun m => natSeqK (mix (getH H o) m) fun m' =>
    (H.set o m').seq fun H => k ⟨S, O, H, .c o m G, c, q, r⟩

def mkQ (hq : List Core.Hint) (bq : List RHint) (cq : List Core.Hint) : Q :=
  ife (isNil hq) (ife (isNil bq) (ife (isNil cq) .e (.mk hq bq cq)) (.mk hq bq cq)) (.mk hq bq cq)

section
variable (E : Env)

/-! ## Places -/

/-- The code of the place of `v` (`unpackLoc`). -/
def cod (v : V) : ℕ :=
  V.casesOn (motive := fun _ => ℕ) v fun p g k => List.casesOn (motive := fun _ => ℕ) p
    (Nat.casesOn (motive := fun _ => ℕ) g (E.t.code k) fun _ => 0) fun _ _ => 0
/-- The code `x` is cell `c`. -/
def isC (x c : ℕ) : Bool := Nat.beq x c &. Nat.blt 0 c &. Nat.blt c 1048576
/-- The place of code `x`, a cell, is written. -/
def nmx (S x : ℕ) : Bool := ife (bit S x) true (ife (Nat.beq x 0) true (Nat.ble 1048576 x))
def nm (S : ℕ) (v : V) : Bool := natSeqK (cod E v) (nmx S)
def nms (S : ℕ) (vs : List V) : Bool := allL (nm E S) vs
/-- The pointer of code `x` at offset `off` is cell `c` at offset `o`. -/
def ptrTie (x off c o : ℕ) : Bool :=
  natSeqK x fun x => ife (Nat.beq (Nat.shiftRight x 20) 0) (isC x c &. Nat.beq o off)
    (Nat.beq (Nat.land x 1048575) c &. Nat.beq o (Nat.add (Nat.pred (Nat.shiftRight x 20)) off))
def cAre (vs : List V) (c : ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun v _ r c => isC (cod E v) c &. natSeqK (Nat.succ c) r) vs c
def cZip (vs : List V) (cs : List ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun _ => true)
    (fun v _ r cs => List.casesOn (motive := fun _ => Bool) cs true fun c cs => isC (cod E v) c &. r cs) vs cs

/-! ## Hints -/

def destP (d : Dest) (b : BitsDest) (n : ℕ) : Bool :=
  Dest.casesOn (motive := fun _ => Bool) d
    (fun vs => BitsDest.casesOn (motive := fun _ => Bool) b (fun base => Nat.beq (len vs) n &. cAre E vs base) fun _ =>
    false)
    fun p off n' => BitsDest.casesOn (motive := fun _ => Bool) b (fun _ => false) fun ptr =>
      Nat.beq off 0 &. Nat.beq n' n &. isC (cod E p) ptr

/-- `hintForB`, places by code. -/
def hintP : Core.Hint → RHint → Bool
  | .witness s (.stack vs), .witnessStack s' base n =>
      s == s' &. Nat.beq n (len vs) &. Nat.blt 0 n &. cAre E vs base
  | .witness s (.heap p off n), .witnessHeap s' ptr lo n' =>
      s == s' &. Nat.beq n n' &. Nat.blt 0 n &. ptrTie (cod E p) off ptr lo
  | .bits v start nbits d, .bitDecompose c b nbits' =>
      Nat.beq start 0 &. Nat.beq nbits nbits' &. Nat.blt 0 nbits &. isC (cod E v) c &. destP E d b nbits
  | .bitsExp v nbits d, .bitDecomposeExp c b nbits' =>
      Nat.beq nbits nbits' &. Nat.blt 0 nbits &. Nat.ble nbits 62 &. isC (cod E v) c &. destP E d b nbits
  | .digitsExp v nbits nd db st sc d, .digitDecomposeExp c b nbits' nd' db' st' sc' =>
      Nat.beq nbits nbits' &. Nat.beq nd nd' &. Nat.beq db db' &. Nat.beq st st' &. Nat.blt 0 nd &.
        Nat.ble nbits 62 &. isC (cod E v) c &.
        (match sc, sc' with
          | none, none => true
          | some x, some y => isC (cod E x) y
          | _, _ => false) &.
        destP E d b nd
  | .windowsExp v start width count d, .windowsExp c b skip start' width' count' =>
      Nat.beq start start' &. Nat.beq width width' &. Nat.beq count count' &. Nat.blt 0 count &. isC (cod E v) c &.
        (match d, b with
          | .stack vs, .stack base => Nat.beq (len vs) count &. natSeqK (Nat.add base skip) (cAre E vs)
          | .heap p off n, .heap ptr => Nat.beq off skip &. Nat.beq n count &. isC (cod E p) ptr
          | _, _ => false)
  | .limbs v ds, .fieldLimbs c base n => Nat.beq n (len ds) &. Nat.blt 0 n &. isC (cod E v) c &. cAre E ds base
  | .log2Ceil bits nbits floor dst, .log2Ceil b c nbits' floor' =>
      Nat.beq nbits nbits' &. Nat.beq floor floor' &. Nat.blt 0 nbits &. isC (cod E dst) c &. destP E bits b nbits
  | .inverse x dst, .inverse c d => isC (cod E x) c &. isC (cod E dst) d
  | .alloc d size, .alloc c size' => Nat.beq size size' &. isC (cod E d) c
  | .allocDyn d s, .allocDyn c cs => isC (cod E d) c &. isC (cod E s) cs
  | _, _ => false

def bufP : Core.Hint → RHint → Bool
  | .allocDyn d s, .alloc c k => isC (cod E d) c &. Nat.blt k u32Bound &. E.pk s k
  | ch, rh => hintP E ch rh

/-- `pairQ`, then `k`. -/
def pairK (k : List RHint → List Core.Hint → R) : List RHint → List Core.Hint → R
  | [], cq => k [] cq
  | rh :: bq, cq => match cq with
      | [] => k (rh :: bq) []
      | ch :: cq => chk (bufP E ch rh) (pairK k bq cq)

/-- The `HeapBuf` queues paired. -/
def pr (st : St) (k : St → R) : R :=
  Q.casesOn (motive := fun _ => R) st.q (k st) fun hq bq cq => pairK E (fun bq cq => putQ st (mkQ hq bq cq) k) bq cq

/-- A run of `n` cells from position `pos` of a destination written. -/
def destK (st : St) (d : BitsDest) (pos n : ℕ) (k : St → R) : R :=
  BitsDest.casesOn (motive := fun _ => R) d (fun b => putS st (insRun st.S (Nat.add b pos) n) k) fun p =>
    chk (bit st.S p) (putH st p (runB pos n) k)

def setC (st : St) (c : ℕ) (k : St → R) : R := putS st (ins st.S c) k
def needC (st : St) (a c : ℕ) (k : St → R) : R := chk (bit st.S a) (setC st c k)

/-- `cq` is no longer than `bq`. -/
def leLen {α β : Type} : List α → List β → Bool
  | [], _ => true
  | _ :: a, b => match b with
      | [] => false
      | _ :: b => leLen a b

/-- `bitsOk`. -/
def bitsK (st : St) (fired : List Core.Hint) (p n : ℕ) : Bool :=
  ife (runIn (getH st.H p) 0 n) true (leLen st.q.cq st.q.bq &.
    match fired with
    | .log2Ceil d nb _ _ :: _ => match d with
        | .heap q off _ => Nat.beq off 0 &. Nat.beq nb n &. isC (cod E q) p
        | _ => false
    | _ => false)

def rhintK (fired : List Core.Hint) (st : St) (h : RHint) (k : St → R) : R :=
  match h with
  | .frameAddress _ => k st
  | .allocFrames ptr _ bound _ _ => needC st bound ptr k
  | .alloc ptr _ => setC st ptr k
  | .allocDyn ptr size => needC st size ptr k
  | .allocSel ptr sel _ => needC st sel ptr k
  | .witnessStack _ base n => putS st (insRun st.S base n) k
  | .witnessHeap _ ptr lo n => chk (bit st.S ptr) (putH st ptr (runB lo n) k)
  | .log2Ceil bits dst n _ => match bits with
      | .stack base => chk (runIn st.S base n) (setC st dst k)
      | .heap ptr => chk (bit st.S ptr) (chk (bitsK E st fired ptr n) (setC st dst k))
  | .bitDecompose v d n => chk (bit st.S v) (destK st d 0 n k)
  | .bitDecomposeExp v d n => chk (bit st.S v) (destK st d 0 n k)
  | .digitDecomposeExp v d _ n _ _ sc => chk (bit st.S v) (chk (match sc with
      | none => true
      | some c => bit st.S c) (destK st d 0 n k))
  | .windowsExp v d skip _ _ n => chk (bit st.S v) (destK st d skip n k)
  | .fieldLimbs v base n => chk (bit st.S v) (putS st (insRun st.S base n) k)
  | .inverse v dst => needC st v dst k

def lhintK (fired : List Core.Hint) (st : St) (h : LHint) (k : St → R) : R :=
  match h with
  | .nextFrameAddress => k st
  | .allocLoopFrames ptr _ count _ => match count with
      | .constant _ => putRes st fun st => setC st ptr k
      | .bound c _ => putRes st fun st => needC st c ptr k
  | .allocFrame ptr _ => putRes st fun st => setC st ptr k
  | .allocFrameSel ptr sel _ => putRes st fun st => needC st sel ptr k
  | .resolved h => rhintK E fired st h k

def lhintsK (fired : List Core.Hint) (k : St → R) : List LHint → St → R
  | [], st => k st
  | h :: hs, st => lhintK E fired st h fun st => lhintsK fired k hs st

/-- The number of core hints among `hs`. -/
def nCore (hs : List LHint) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun h _ r => ife (isCoreHint h) (Nat.succ r) r) hs

/-- `firedOk`, as many core hints fired as placed. -/
def firedP : List LHint → List Core.Hint → Bool
  | [], f => isNil f
  | h :: hs, f => ife (isCoreHint h)
      (match f with
        | [] => false
        | c :: f => (match h with
            | .resolved rh => hintP E c rh
            | _ => false) &. firedP hs f)
      (firedP hs f)

/-- `fire`. -/
def fireK (hs : List LHint) (st : St) (k : St → R) : R :=
  chk (ife st.res (isNil (hs.filterMap bufHint?)) true) <| natSeqK (nCore hs) fun n =>
    let fired := st.q.hq.take n
    lhintsK E fired (fun st1 => chk (firedP E hs fired) (chk (allL (fun h => nms E st1.S (hintUses h)) fired)
      (putQ st1 (mkQ (st.q.hq.drop n) (st1.q.bq ++ hs.filterMap bufHint?) st1.q.cq) fun st => pr E st k))) hs st

/-- The hints at position `pos`. -/
def hk (pos : ℕ) : List LHint := ife (bit E.HM pos) (hintsOf E.HT pos) []
/-- No hint at the `n` positions from `pos`. -/
def noH (pos n : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight E.HM (Nat.add pos 64)) (onesN n)) 0

def fireHs (hs : List LHint) (st : St) (k : St → R) : R :=
  chk (allL opHint hs) (fireK E hs st fun st => chk (isNil st.q.hq) (k st))

/-- `fireH` at position `pos`. -/
def fireP (pos : ℕ) (st : St) (k : St → R) : R :=
  ife (bit E.HM pos) (fireHs E (hintsOf E.HT pos) st k) (pr E st fun st => chk (isNil st.q.hq) (k st))

/-! ## The core walk -/

def fLoad (S : ℕ) (H : Trie ℕ) (d p : V) (off : ℕ) : Bool :=
  nm E S d &. natSeqK (cod E p) fun x => ife (Nat.beq (Nat.shiftRight x 20) 0)
    (Nat.blt 0 x &. bit S x &. bit (getH H x) off)
    (bit (getH H (Nat.land x 1048575)) (Nat.add (Nat.pred (Nat.shiftRight x 20)) off))
def n2 (S : ℕ) (a b : V) : Bool := nm E S a &. nm E S b
def n3 (S : ℕ) (a b c : V) : Bool := nm E S a &. nm E S b &. nm E S c

/-- The values atom `a` names are written, a load's slot too. -/
def finA (S : ℕ) (H : Trie ℕ) (a : Atom) : Bool :=
  match a with
  | .const d _ => nm E S d
  | .add d a b => n3 E S d a b
  | .mul d a b => n3 E S d a b
  | .copy d s => n2 E S d s
  | .load d p off => fLoad E S H d p off
  | .assertEq a b => n2 E S a b
  | .assertNe x i p => n3 E S x i p
  | .rangeCheck x y _ _ k => n3 E S x y k
  | .assertInK a b => n2 E S a b
  | .keccak i o _ => nms E S i &. nms E S o
  | .frameAddr p _ => nm E S p
  | .hint _ => true
  | .touch _ p => nm E S p

/-- `finish` succeeds. -/
def fin (st : St) : Bool :=
  St.casesOn (motive := fun _ => Bool) st fun S _ H _ c _ _ =>
    Option.casesOn (motive := fun _ => Bool) c true (finA E S H)

def entC (st : St) (a : Atom) (k : St → R) : R :=
  St.casesOn (motive := fun _ => R) st fun S O H G _ q r => k ⟨S, O, H, G, some a, q, r⟩
def entH (st : St) (h : Core.Hint) (k : St → R) : R :=
  St.casesOn (motive := fun _ => R) st fun S O H G _ q r => k ⟨S, O, H, G, some (.hint h),
    ife (isHeapBufB h) (.mk q.hq q.bq (q.cq ++ [h])) (.mk (q.hq ++ [h]) q.bq q.cq), r⟩
/-- `enter`. -/
def ent (st : St) (a : Atom) (k : St → R) : R :=
  match a with
  | .hint h => entH st h k
  | a => entC st a k

/-- `drain`. -/
def drainK (k : List Stmt → St → R) : List Stmt → St → R
  | [], st => chk (fin E st) (clr st (k []))
  | s :: cs, st => chk (fin E st) (match s with
      | .atom a => ent st a fun st => drainK k cs st
      | s => clr st (k (s :: cs)))

/-- `fill`. -/
def fillK (n : ℕ) (k : List Stmt → St → R) : List Stmt → St → R
  | [], st => chk (Nat.ble n (len st.q.hq)) (k [] st)
  | s :: cs, st => ife (Nat.ble n (len st.q.hq)) (k (s :: cs) st) (match s with
      | .atom a => chk (fin E st) (ent st a fun st => fillK n k cs st)
      | _ => .no)

/-- `seekNext`: `k` at the atom found, `z` if none is. -/
def seekK (p : Atom → Bool) (k : List Stmt → St → R) (z : R) : List Stmt → St → R
  | [], _ => z
  | s :: cs, st => match s with
      | .atom a => ife (fin E st) (ent st a fun st => ife (p a) (k cs st) (seekK p k z cs st)) z
      | _ => z

/-- `seek`, the hints of the atoms before it fired. -/
def seekQ (p : Atom → Bool) (st : St) (cs : List Stmt) (k : List Stmt → St → R) (z : R) : R :=
  let k := fun cs st => chk (Q.casesOn (motive := fun _ => Bool) st.q true fun h b c => isNil h &. leLen c b) (k cs st)
  ife (Option.casesOn (motive := fun _ => Bool) st.cur false p) (k cs st) (seekK E p k z cs st)

/-! ## Instructions -/

/-- `loadOk`. -/
def loadT (o1 o2 o3 : ℕ) (a : Atom) : Bool :=
  match a with
  | .load d p o => isC (cod E d) o3 &. ptrTie (cod E p) o o1 o2
  | _ => false

/-- `solveAtom`, for a factor the written one gives. -/
def mulT (S x y z : ℕ) (a : Atom) : Bool :=
  match a with
  | .mul d a b => isC (cod E d) z &. isC (cod E a) x &. isC (cod E b) y &. bor (bit S y) (bit S x)
  | .rangeCheck a b _ _ k => isC (cod E k) z &. isC (cod E a) x &. isC (cod E b) y &. bit S x
  | _ => false

/-- `keccakTie`. -/
def kecT (out : ℕ) (f : KeccakFlags) (a : Atom) : Bool :=
  match a with
  | .keccak _ outs f' => decide (f' = f) &. Nat.beq (len outs) (keccakOutCount f) &. cAre E outs out
  | _ => false

section
variable (n : ℕ) (st : St) (cs : List Stmt)

/-- The cell written, the next position. -/
def fS (S : ℕ) : R := putS st S fun st => nxt n st cs

def isOne (k : KVal) : Bool :=
  KVal.casesOn (motive := fun _ => Bool) k false (fun a b c => Nat.beq a 1 &. Nat.beq b 0 &. Nat.beq c 0)
    (fun _ => false) false (fun _ => false) fun _ _ => false
def oSet (o : ℕ) (k : KVal) : R :=
  ife (isOne k) (putO st (ins st.O o) fun st => fS n st cs (ins st.S o)) (fS n st cs (ins st.S o))
def oXor (S a b c : ℕ) : R := chk (bit S a) (chk (bit S b) (fS n st cs (ins S c)))
def oMul' (S x y z : ℕ) : R :=
  chk (bit S z) (ife (bor (bit S y &. bit st.O y) (bit S x &. bit st.O x)) (fS n st cs (ins (ins S x) y))
    (chk (bit E.MC z) (seekQ E (mulT E S x y z) st cs (fun cs st => fS n st cs (ins (ins S x) y)) .no)))
def oMul (S x y z : ℕ) : R :=
  ife (bit S x &. bit S y) (fS n st cs (ins S z)) (oMul' E n st cs S x y z)
def oLd (S o1 o2 o3 : ℕ) : R :=
  seekQ E (loadT E o1 o2 o3) st cs (fun cs st => putS st (ins S o3) fun st => putH st o1 (oneB o2) fun st =>
    nxt n st cs)
    (nxt n st cs)
def oRd (S o1 o2 o3 : ℕ) : R :=
  ife (bit (getH st.H o1) o2) (fS n st cs (ins S o3)) (ife (bit E.LC o3) (oLd E n st cs S o1 o2 o3) (nxt n st cs))
def oSt (o1 o2 : ℕ) : R := putH st o1 (oneB o2) fun st => nxt n st cs
def oDer (S o1 o2 o3 : ℕ) : R :=
  chk (bit S o1) (ife (bit S o3) (oSt n st cs o1 o2) (oRd E n st cs S o1 o2 o3))
def oKec (S m0 m1 m2 m3 tail b8 cap out x0 x1 : ℕ) (f : KeccakFlags) : R :=
  chk (bit S m0 &. bit S m1 &. bit S m2 &. bit S m3 &. runIn S tail 4 &. bit S b8 &. runIn S cap 4 &. runIn S x0 2 &.
      runIn S x1 2) (natSeqK (keccakOutCount f) fun c =>
    ife (Option.casesOn (motive := fun _ => Bool) f.place true fun _ => runIn S out c) (fS n st cs (insRun S out c))
      (seekQ E (kecT E out f) st cs (fun cs st => fS n st cs (insRun S out c)) .no))

/-- `opAt`. -/
def opK (o : LOp) : R :=
  match o with
  | .mulNextFrame a b _ => chk (bit st.S a) (chk (bit st.S b) (nxt n st cs))
  | .setNextFrame .. => nxt n st cs
  | .set o k => oSet n st cs o k
  | .xor a b c => oXor n st cs st.S a b c
  | .mul x y z => oMul E n st cs st.S x y z
  | .deref o1 o2 o3 => oDer E n st cs st.S o1 o2 o3
  | .jump c d f => chk (bit st.S c) (chk (bit st.S d) (chk (bit st.S f) (nxt n st cs)))
  | .slot .. => .no
  | .keccak m0 m1 m2 m3 tail b8 cap out x0 x1 f => oKec E n st cs st.S m0 m1 m2 m3 tail b8 cap out x0 x1 f

/-- An arm's exit instruction. -/
def exitK (o : LOp) : R :=
  match o with
  | .set o k => oSet n st cs o k
  | .jump c d f => chk (bit st.S c) (chk (bit st.S d) (chk (bit st.S f) (nxt n st cs)))
  | .slot x _ d => chk (bit st.S x) (fS n st cs (ins st.S d))
  | _ => .no
end

def opHs (hs : List LHint) (o : LOp) (n : ℕ) (cs : List Stmt) (st : St) : R :=
  chk (allL opHint hs)
    (natSeqK (nCore hs) fun c => fillK E c (fun cs st => fireK E hs st fun st => opK E n st cs o) cs st)

/-- `chkS` of an instruction. -/
def sOp (o : LOp) (pos : ℕ) (ex : Bool) (cs : List Stmt) (st : St) : R :=
  ife ex (chk (bnot (bit E.HM pos)) (drainK E (fun cs st => chk (isNil cs) (exitK (Nat.succ pos) st cs o)) cs st))
    (ife (bit E.HM pos) (opHs E (hintsOf E.HT pos) o (Nat.succ pos) cs st)
      (pr E st fun st => opK E (Nat.succ pos) st cs o))

/-! ## Joins -/

/-- The meet of the ways of a branch. -/
structure J where
  S : ℕ
  O : ℕ
  G : GL
  res : Bool

/-- The gained slots `G` written in `H` too, before `acc`. -/
def meetG {β : Type} (H : Trie ℕ) (G : GL) (acc : GL) (k : GL → β) : β :=
  GL.rec (motive := fun _ => GL → β) k
    (fun o m _ r acc => natSeqK (Nat.land m (getH H o)) fun m => ife (Nat.beq m 0) (r acc) (r (.c o m acc))) G acc
def j1 (w : St) : J := St.casesOn (motive := fun _ => J) w fun S O _ G _ _ r => ⟨S, O, G, r⟩
def j2 (j : J) (w : St) (k : J → R) : R :=
  J.casesOn (motive := fun _ => R) j fun S O G r => St.casesOn (motive := fun _ => R) w fun S' O' H _ _ _ r' =>
    natSeqK (Nat.land S S') fun S => natSeqK (Nat.land O O') fun O => meetG H G .nil fun G => seqB (bor r r') fun r =>
      k ⟨S, O, G, r⟩
def addG (G : GL) (st : St) (k : St → R) : R :=
  GL.rec (motive := fun _ => St → R) k (fun o m _ r st => putH st o m r) G st
/-- `joinAll`. -/
def joinK (b : St) (j : J) (k : St → R) : R :=
  J.casesOn (motive := fun _ => R) j fun S O G r => St.casesOn (motive := fun _ => R) b fun _ _ H G' c q r' =>
    seqB (bor r r') fun r => addG G ⟨S, O, H, G', c, q, r⟩ k
def fresh (st : St) (k : St → R) : R :=
  St.casesOn (motive := fun _ => R) st fun S O H _ c q r => k ⟨S, O, H, .nil, c, q, r⟩

/-- `pairQ`. -/
def pairO : List RHint → List Core.Hint → Option (List RHint × List Core.Hint)
  | [], cq => some ([], cq)
  | rh :: bq, cq => match cq with
      | [] => some (rh :: bq, [])
      | ch :: cq => ife (bufP E ch rh) (pairO bq cq) none
/-- `sameBufs`. -/
def sameQ (a b : Q) : Bool :=
  match a, b with
  | .e, .e => true
  | a, b => match pairO E a.bq a.cq, pairO E b.bq b.cq with
      | some x, some y => y.1 == x.1 &. y.2 == x.2
      | _, _ => false
/-- `bufsDone`. -/
def doneQ (a : Q) : Bool :=
  match a with
  | .e => true
  | .mk _ b c => match pairO E b c with
      | some x => isNil x.1 &. isNil x.2
      | none => false

/-- The result of a block. -/
def onR (r : R) (k : St → ℕ → R) : R := R.casesOn (motive := fun _ => R) r .no fun st _ p => k st p

/-! ## Statements -/

abbrev WL := ℕ → List Stmt → St → R

def iteK (pos : ℕ) (c b : ℕ) (hasElse : Bool) (ed one : ℕ) (wz wn : WL) (cs : List Stmt) (st : St) : R :=
  match cs with
  | .ite cv z n :: rest => fireP E pos st fun st =>
      chk (bit st.S c &. bit st.S selfFp &. nm E st.S cv) <| setC st b fun st0 => fresh st0 fun sf =>
        onR (wz (Nat.add pos 2) z sf) fun wZ p =>
          chk (sameQ E st0.q wZ.q) <| ife hasElse
            (chk (bit wZ.S one &. bit wZ.S selfFp &. noH E p 2) <| setC wZ ed fun wZ =>
              onR (wn (Nat.add p 2) n sf) fun wN p =>
                chk (sameQ E st0.q wN.q) (j2 (j1 wZ) wN fun j => joinK st0 j fun st => nxt p st rest))
            (chk (isNil n) (j2 (j1 wZ) sf fun j => joinK st0 j fun st => nxt p st rest))
  | _ => .no

/-- `exitTied`. -/
def exitT (xv : V) (first : ℕ) (pa : List PStmt) : Bool :=
  match pa.reverse with
  | .op _ (.jump ..) :: .op _ (.slot x f _) :: _ => isC (cod E xv) x &. Nat.beq f first
  | _ => false

/-- `chainTied`. -/
def chainT : List (List (List PStmt)) → List ℕ → List Stmt → Bool
  | [], _, _ => false
  | pas :: sts, fs, cs => match sts with
      | [] => (match fs with
          | [_] => allL exitLast pas
          | _ => false)
      | _ :: _ => match fs, cs with
          | _ :: f :: fs, _ :: .match_ xv a :: cs => allL (exitT E xv f) pas &. chainT sts (f :: fs)
              (.match_ xv a :: cs)
          | _, _ => false

def chainK (pos : ℕ) (join x entry one : ℕ) (firsts : List ℕ) (stages : List (List (List PStmt)))
    (w : WL) (cs : List Stmt) (st : St) : R :=
  match cs with
  | .match_ xv _ :: _ => fireP E pos st fun st =>
      chk (bit st.S x &. bit st.S one &. bit st.S selfFp &. isC (cod E xv) x &. chainT E stages firsts cs)
        (putS st (ins (ins st.S join) entry) fun st => w (Nat.add pos 3) cs st)
  | _ => .no

/-- The reservation of the callee's frame. -/
def resOf (c : CallSite) (h : LHint) : Bool :=
  match h with
  | .allocLoopFrames p f n t => match c.loop with
      | some m => Nat.beq p c.nfp &. Nat.beq f c.callee &. n == m &. Nat.beq t (Nat.add argBase (len c.args))
      | none => false
  | .allocFrame p f => match c.loop with
      | none => Nat.beq p c.nfp &. Nat.beq f c.callee
      | some _ => false
  | _ => false

/-- `storeHints`: `HeapBuf` hints, then the reservation `res` accepts. -/
def stHints (res : LHint → Bool) : List LHint → Bool
  | [] => false
  | h :: hs => match hs with
      | [] => res h
      | _ :: _ => (match h with
          | .resolved (.alloc ..) => true
          | .resolved (.allocDyn ..) => true
          | _ => false) &. stHints res hs

def calleeB (c : CallSite) (S : ℕ) (s : Stmt) : Bool :=
  match s with
  | .call f args rets => Nat.beq f c.callee &. nms E S args &. Nat.beq (len args) (len c.args) &.
      Nat.beq (len rets) (len c.rets) &. cZip E rets c.rets
  | .callIf cv f args => Nat.beq f c.callee &. nm E S cv &. nms E S args &. Nat.beq (len args) (len c.args) &.
      isNil c.rets &. (match c.loop with | some _ => true | none => false)
  | _ => false

def insL (S : ℕ) (cs : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun S => S) (fun c _ r S => natSeqK (ins S c) r) cs S

/-- `storesSt` with the hints at the first store, position `p`: the `HeapBuf` hints moved there fire, then the
reservation, one `res` accepts, of the frame whose pointer is in `nfp`, what it reads written (`need`); the stores'
cells are written. The slots written through `nfp` are the caller's to add, with those of the returned words. -/
def storesK (p : ℕ) (res : LHint → Bool) (need : St → Bool) (nfp back : ℕ) (args : List ℕ) (st : St)
    (k : St → R) : R :=
  let hs := hintsOf E.HT p
  chk (bit E.HM p) <| chk (stHints res hs) <|
  (fun k => match hs with
    | [_] => pr E st fun st => chk (isNil st.q.hq) (k st)
    | hs => fireHs E hs.dropLast st k) fun st =>
  chk (need st) <| putRes st fun st => setC st nfp fun st =>
    chk (allL (bit st.S) args &. bit st.S selfFp &. bit st.S back) (k st)

def callK (pos : ℕ) (c : CallSite) (cs : List Stmt) (st : St) : R :=
  match cs with
  | s :: rest => fireP E pos st fun st => chk (calleeB E c st.S s) <| setC st c.entry fun st =>
      setC st c.back fun st => natSeqK (len c.args) fun n => natSeqK (len c.rets) fun m =>
      natSeqK (Nat.add pos 2) fun p2 => chk (noH E (Nat.succ pos) 1) <|
      storesK E p2 (resOf c) (fun st => match c.loop with
        | some (.bound cell _) => bit st.S cell
        | _ => true) c.nfp c.back c.args st fun st => chk (bit st.S c.oc) <|
      -- Through `nfp`: the callee's header and arguments stored, the returned words read back.
      putH st c.nfp (runB 0 (Nat.add argBase (Nat.add n m))) fun st =>
        putS st (insL st.S c.rets) fun st =>
          chk (noH E (Nat.add pos 3) (Nat.add n (Nat.add 3 m))) (nxt (Nat.add pos (Nat.add n (Nat.add 6 m))) st rest)
  | [] => .no

def loopK (pos : ℕ) (g nfp entry oc one : ℕ) (args : List ℕ) (consts : List (ℕ × ℕ × ℕ × ℕ)) (cs : List Stmt)
    (st : St) : R :=
  match cs with
  | .callIf cv f as :: rest => chk (retNext rest) <| fireP E pos st fun st =>
      chk (Nat.beq f g &. nm E st.S cv &. nms E st.S as &. Nat.beq (len as) (len args)) <| setC st entry fun st =>
      chk ((args.zipIdx.all fun q => (consts.lookup q.2).isSome || (bit st.S q.1 && bit st.S one)) &. bit st.S nfp &.
        bit st.S one &. bit st.S 0 &. bit st.S 1 &. bit st.S oc &. doneQ E st.q &.
        noH E (Nat.succ pos) (Nat.add (len args) 4)) (nxt (Nat.add pos (Nat.add (len args) 5)) st rest)
  | _ => .no

def dispK (pos : ℕ) (gs : List FnId) (nfp back x entry one : ℕ) (args rets : List ℕ) (cs : List Stmt) (st : St) :
    R :=
  match cs with
  | .dispatch xv fs as rs :: rest => fireP E pos st fun st =>
      chk (decide (fs = gs) &. isC (cod E xv) x &. nms E st.S as &. Nat.beq (len as) (len args) &.
        Nat.beq (len rs) (len rets) &. cZip E rs rets) <| setC st back fun st => natSeqK (Nat.succ pos) fun p1 =>
      storesK E p1 (fun h => h == .allocFrameSel nfp x gs) (fun st => bit st.S x) nfp back args st fun st =>
      chk (bit st.S x &. bit st.S one &. noH E (Nat.add pos 2) (Nat.add (len args) (Nat.add 4 (len rets)))) <|
      setC st entry fun st =>
      -- Through `nfp`: the shared frame's header and arguments stored, the returned words read back.
      putS st (insL st.S rets) fun st =>
        putH st nfp (runB 0 (Nat.add argBase (Nat.add (len args) (len rets)))) fun st =>
          nxt (Nat.add pos (Nat.add (len args) (Nat.add 6 (len rets)))) st rest
  | _ => .no

def retK (pos one : ℕ) (cs : List Stmt) (st : St) : R :=
  match cs with
  | .ret vs :: rest => fireP E pos st fun st =>
      chk (bit st.S one &. bit st.S 0 &. bit st.S 1 &. nms E st.S vs &. doneQ E st.q)
      (nxt (Nat.succ pos) st rest)
  | _ => .no

def haltK (pos one dest : ℕ) (cs : List Stmt) (st : St) : R :=
  match cs with
  | .ret vs :: rest => chk (noH E (Nat.succ pos) 1) <| fireP E pos st fun st =>
      chk (bit st.S one &. nms E st.S vs &. doneQ E st.q) (setC st dest fun st => nxt (Nat.add pos 2) st rest)
  | _ => .no

/-- The first way of a stage, or the meet with the ways before. -/
def meetO (j : Option J) (w : St) (k : J → R) : R :=
  Option.casesOn (motive := fun _ => R) j (k (j1 w)) fun j => j2 j w k

mutual
/-- `chkS`. -/
def wS : PStmt → ℕ → Bool → List Stmt → St → R
  | .op _ o, pos, ex, cs, st => sOp E o pos ex cs st
  | .ite _ c b zero hasElse ed one nonzero, pos, _, cs, st => chk (noH E (Nat.succ pos) 1)
      (drainK E (fun cs st => iteK E pos c b hasElse ed one (fun p cs st => wL zero 0 p cs st)
        (fun p cs st => wL nonzero 0 p cs st) cs st) cs st)
  | .chain _ join x entry one firsts stages, pos, _, cs, st => chk (noH E (Nat.succ pos) 2)
      (drainK E (fun cs st => chainK E pos join x entry one firsts stages (fun p cs st => wSts stages p cs st)
        cs st) cs st)
  | .call _ c, pos, _, cs, st => drainK E (fun cs st => callK E pos c cs st) cs st
  | .loopNext _ g nfp entry oc one args consts, pos, _, cs, st =>
      drainK E (fun cs st => loopK E pos g nfp entry oc one args consts cs st) cs st
  | .dispatch _ gs nfp back x entry one _ args rets, pos, _, cs, st =>
      drainK E (fun cs st => dispK E pos gs nfp back x entry one args rets cs st) cs st
  | .ret _ one, pos, _, cs, st => drainK E (fun cs st => retK E pos one cs st) cs st
  | .halt _ one dest, pos, _, cs, st => drainK E (fun cs st => haltK E pos one dest cs st) cs st

/-- `chkL`, the position before the core statements. -/
def wL : List PStmt → ℕ → ℕ → List Stmt → St → R
  | [], _, pos, cs, st => drainK E (fun cs st => chk (isNil cs) (chk (isNil st.q.hq) (.ok st [] pos))) cs st
  | s :: ps, ex, pos, cs, st => R.casesOn (motive := fun _ => R)
      (wS s pos (Nat.casesOn (motive := fun _ => Bool) ex false fun _ => shorter ps ex) cs st) .no
      fun st cs pos => wL ps ex pos cs st

/-- `chkArms`, the ways met as they come: each arm leaves as `ex` says, the last as `exl`. -/
def wArms : List (List PStmt) → List (List Stmt) → ℕ → ℕ → ℕ → St → St → Option J → (ℕ → J → R) → R
  | [], as, pos, _, _, _, _, j, k => match as with
      | [] => Option.casesOn (motive := fun _ => R) j .no (k pos)
      | _ :: _ => .no
  | pa :: pas, as, pos, ex, exl, b, bf, j, k => match as with
      | [] => .no
      | a :: as => onR (wL pa (ife (isNil pas) exl ex) pos a bf) fun w pos =>
          chk (sameQ E b.q w.q) (meetO j w fun j => wArms pas as pos ex exl b bf (some j) k)

/-- `chkStages`. -/
def wSts : List (List (List PStmt)) → ℕ → List Stmt → St → R
  | [], pos, cs, st => .ok st cs pos
  | pas :: sts, pos, cs, st => match cs with
      | .match_ _ arms :: cs => fresh st fun sf => wArms pas arms pos (ife (isNil sts) 1 2)
          (ife (isNil sts) 0 2) st sf none fun pos j =>
          joinK st j fun st => wSts sts pos cs st
      | _ => .no
end

end

/-! ## The check -/

/-- `p` is not kept shifted, or its frame address was seen (`F`, a mask of the values' indices). -/
def faN (E : Env) (F : ℕ) (p : V) : Bool := ife (Nat.blt (cod E p) 1048576) true (bit F p.idx)

/-- `x` added to the mask `L`, if it is a cell. -/
def insC (L x : ℕ) (k : ℕ → R) : R := ife (Nat.blt 0 x &. Nat.blt x 1048576) (natSeqK (ins L x) k) (k L)

/-- The pointer of a hint's heap destination. -/
def hintDest (h : Core.Hint) : Option V :=
  match h with
  | .witness _ (.heap p _ _) => some p
  | .bits _ _ _ (.heap p _ _) => some p
  | .bitsExp _ _ (.heap p _ _) => some p
  | .digitsExp _ _ _ _ _ _ (.heap p _ _) => some p
  | .windowsExp _ _ _ _ (.heap p _ _) => some p
  | _ => none

/-- What the walk reads of the core body, by atom: the masks `L`, `M` of the cells of the loads' destinations and of the
products, and the pointers kept shifted whose frame address was seen, `F`; no atom goes through such a pointer before
(`ptrsB`). -/
def cellsA (E : Env) (a : Atom) (L M F : ℕ) (k : ℕ → ℕ → ℕ → R) : R :=
  match a with
  | .load d p _ => chk (faN E F p) (insC L (cod E d) fun L => k L M F)
  | .mul d _ _ => insC M (cod E d) fun M => k L M F
  | .rangeCheck _ _ _ _ d => insC M (cod E d) fun M => k L M F
  | .frameAddr p _ => ife (Nat.blt (cod E p) 1048576) (k L M F) (natSeqK (ins F p.idx) fun F => k L M F)
  | .hint h => chk (Option.casesOn (motive := fun _ => Bool) (hintDest h) true fun p => faN E F p) (k L M F)
  | _ => k L M F

mutual
def cellsL (E : Env) : List Stmt → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → R) → R
  | [], L, M, F, k => k L M F
  | s :: ss, L, M, F, k => cellsS E s L M F fun L M F => cellsL E ss L M F k
def cellsS (E : Env) : Stmt → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → R) → R
  | .atom a, L, M, F, k => cellsA E a L M F k
  | .ite _ z n, L, M, F, k => cellsL E z L M F fun L M _ => cellsL E n L M F fun L M _ => k L M F
  | .match_ _ arms, L, M, F, k => cellsAs E arms L M F fun L M => k L M F
  | _, L, M, F, k => k L M F
def cellsAs (E : Env) : List (List Stmt) → ℕ → ℕ → ℕ → (ℕ → ℕ → R) → R
  | [], L, M, _, k => k L M
  | a :: as, L, M, F, k => cellsL E a L M F fun L M _ => cellsAs E as L M F k
end

/-- The mask of the positions of sparse hints. -/
def hintMask (hs : List (ℕ × List LHint)) (M : ℕ) (k : ℕ → R) : R :=
  List.rec (motive := fun _ => ℕ → R) k (fun x _ r M => natSeqK (ins M x.1) r) hs M

/-- `entryS`. -/
def entryN (tf : TracedFn) : ℕ :=
  runB 0 (ife (Nat.beq tf.core.id 1) selfFp (Nat.add argBase (len tf.core.params)))

/-! ## Parts

A large function is walked in parts, each its own check from a state written out. `runT`, `chainT0`, `armsJ` and `joinT`
walk a run of statements, the head of a chain, a run of a stage's arms and the end of a stage; `cellsR` reads a
run of core statements. The gained slots are read by the joins only, which are inside a part: `cut` drops them. -/

def cut (r : R) : R := R.casesOn (motive := fun _ => R) r .no fun st cs p =>
  St.casesOn (motive := fun _ => R) st fun S O H _ c q r => .ok ⟨S, O, H, .nil, c, q, r⟩ cs p

/-- The walk of the statements `ps`, and what is left. -/
def runT (E : Env) : List PStmt → ℕ → List Stmt → St → R
  | [], pos, cs, st => .ok st cs pos
  | s :: ps, pos, cs, st => R.casesOn (motive := fun _ => R) (wS E s pos false cs st) .no fun st cs pos =>
      runT E ps pos cs st

/-- The head of a chain. -/
def chainT0 (E : Env) (s : PStmt) (pos : ℕ) (cs : List Stmt) (st : St) : R :=
  match s with
  | .chain _ join x entry one firsts stages => chk (noH E (Nat.succ pos) 2)
      (drainK E (fun cs st => chainK E pos join x entry one firsts stages (fun p cs st => .ok st cs p) cs st) cs st)
  | _ => .no

/-- The meet `j` as a state. -/
def stJ (j : J) (p : ℕ) : R := J.casesOn (motive := fun _ => R) j fun S O G r => .ok ⟨S, O, .nil, G, none, .e, r⟩ [] p

/-- The arms `pas` of a stage from the state `b`, the ways before them met in `j`. -/
def armsJ (E : Env) (pas : List (List PStmt)) (as : List (List Stmt)) (pos ex exl : ℕ) (b : St) (j : Option J) : R :=
  wArms E pas as pos ex exl b b j fun p j => stJ j p

/-- A stage, whole. -/
def stageT (E : Env) (pas : List (List PStmt)) (as : List (List Stmt)) (pos ex exl : ℕ) (b : St) : R :=
  wArms E pas as pos ex exl b b none fun p j => joinK b j fun st => .ok st [] p

/-- The state after a stage. -/
def joinT (b : St) (j : J) : R := joinK b j fun st => .ok st [] 0

/-- The arms of the `match` a list of statements begins with. -/
def armsHd (cs : List Stmt) : List (List Stmt) :=
  match cs with
  | .match_ _ arms :: _ => arms
  | _ => []

def retC (L M F : ℕ) : R := .ok ⟨L, M, .nil, .nil, none, .e, false⟩ [] F
def cellsR (E : Env) (ss : List Stmt) (L M F : ℕ) : R := cellsL E ss L M F retC
def isOk (r : R) (n : ℕ) : Bool := R.casesOn (motive := fun _ => Bool) r false fun _ _ p => Nat.beq p n

/-- The walk over the body, the hints `hs` by position, `n` instructions. -/
def walkN (t : PlaceTable) (hs : List (ℕ × List LHint)) (n : ℕ) (tf : TracedFn) (body : List PStmt) : Bool :=
  isOk (hintMask hs 0 fun HM => NMap.casesOn (motive := fun _ => R) (hintsTrieS hs) fun T => T.seq fun T =>
    cellsL ⟨t, 0, 0, HM, ⟨T⟩, constPow tf.core.body⟩ tf.core.body 0 0 0 fun L M _ => natSeqK (entryN tf) fun S =>
      wL ⟨t, L, M, HM, ⟨T⟩, constPow tf.core.body⟩ body 0 0 tf.core.body
        ⟨S, 0, .nil, .nil, none, .e, false⟩) n

end
end LeanVM.Compiler.ModedWalk
