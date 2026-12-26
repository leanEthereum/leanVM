module

public import Elf.X64.Sym.Affine
public import Elf.X64.Sym.Exec
public import Elf.X64.Sym.Smart
public import Bridge.ProverAsm.Statement.Runtime.Machine

/-!
# A dispatch site's window from the opening to `drain`'s call: the check

After a site has opened `Pool::entry` workers join and run claims. Until it calls `drain` the site adds one to the generation and goes once over the workers' array:
where a worker sleeps (its flag) and has started (its `Once` word), it exchanges the parker word and may call the futex wake. `ok` runs these instructions with the symbolic
executor, one at a time: a register's value is a `Sym` over variables (`Env.vars`), the memory operand's affine normal form says which word it is, and that word is the
instruction's only region. The loop is cut at the read of the flag. `OpenKit` proves the contract's `QuietOpen` from it.

This module has the check (`ok`, `check`) and the certificates that it takes; `OpenVal` says what its values mean.
-/

namespace ProverAsm.Runtime.Open

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- What a site gives: `drain`'s call, the instruction that reads a worker's flag (the loop's cut), the registers that go up by 24 in each round, the own slots
that are only read, those that are written, and where the labels are. Positions are indices of the ingested directives. -/
structure Cert where
  call : Nat
  head : Nat
  inc : List Reg64
  rd : List Nat
  wr : List Nat
  lab : List (Label × Nat)

/-! Values are the executor's over variables only: 0 RSP, 1 the pool, 2 the number of workers `T`, 3 the array, 4 the loop's index `t`, 5 the record of worker
`t + 1`, 6 the generation at the opening, 7 worker `t + 1`'s `Once` word as last read; `20 + i` register `i` at the opening; `100 + o` own slot `o` there. -/

/-- A shift by a literal as a product, for the affine form. -/
def norm : Sym → Sym
  | .bin .add .W64 a b => .bin .add .W64 (norm a) (norm b)
  | .bin .sub .W64 a b => .bin .sub .W64 (norm a) (norm b)
  | .bin .mul .W64 a b => .bin .mul .W64 (norm a) (norm b)
  | .bin .shl .W64 a (.lit k) => if k < 64 then .bin .mul .W64 (norm a) (.lit (2 ^ k)) else .bin .shl .W64 a (.lit k)
  | s => s

/-- The affine normal form. -/
def form (s : Sym) : Nat × Terms := let x := aff (norm s); (x.1 % M64, cleanTerms x.2)

def ofForm : Nat × Terms → Sym
  | (0, [(s, 1)]) => s
  | (k, l) => l.foldr (fun x acc ↦ .bin .add .W64 (if x.2 = 1 then x.1 else .bin .mul .W64 x.1 (.lit x.2)) acc) (.lit k)


/-- Only variables, none of `vs`. -/
def pureS (vs : List Nat) : Sym → Bool
  | .var i => !vs.contains i
  | .lit _ | .label _ => true
  | .bin _ _ a b => pureS vs a && pureS vs b
  | .un _ _ a => pureS vs a
  | _ => false

/-- The value in its normal form, if it has only variables, none of `vs`. -/
def cn (vs : List Nat) (s : Sym) : Option Sym := if pureS vs (ofForm (form s)) then some (ofForm (form s)) else none

/-- The registers' values changed by `g`, those that have only variables then. -/
def onRegs (vs : List Nat) (g : Sym → Sym) (l : List (Reg64 × Sym)) : List (Reg64 × Sym) := l.filterMap fun x ↦ (cn vs (g x.2)).map fun v ↦ (x.1, v)

def pureB (vs : List Nat) : SBool → Bool
  | .lit _ => true
  | .not c => pureB vs c
  | .cmp _ _ a b => pureS vs a && pureS vs b
  | _ => false

/-- `e` for the index. -/
def sub4 (e : Sym) : Sym → Sym
  | .var i => if i = 4 then e else .var i
  | .bin o w a b => .bin o w (sub4 e a) (sub4 e b)
  | .un o w a => .un o w (sub4 e a)
  | s => s

/-- Before the loop, at a round's start, after the test of the index (for the next one), after the loop. -/
inductive Ph | pre | loop | round | post
  deriving DecidableEq, Repr

structure St where
  regs : List (Reg64 × Sym)
  slots : List (Nat × Sym)
  gen : Sym
  zf : Option SBool
  started : Bool
  ph : Ph
  deriving Repr

inductive Word | gen | wp | len | hdl | once | flag | park | got | slot (o : Nat)
  deriving DecidableEq, Repr

def neg (c : Nat) : Nat := M64 - c

/-- The word at an address. -/
def word (C : Cert) (a : Sym) : Option Word :=
  if a = .label (gotLabel "syscall") then some .got else
  match form a with
  | (0, [(.var 1, 1)]) => some .gen
  | (576, [(.var 1, 1)]) => some .wp
  | (584, [(.var 1, 1)]) => some .len
  | (k, [(.var 0, 1)]) => if k ∈ C.rd ∨ k ∈ C.wr then some (.slot k) else none
  | (24, [(.var 3, 1), (.var 4, 24)]) => some .hdl
  | (32, [(.var 3, 1), (.var 4, 24)]) => some .once
  | (40, [(.var 3, 1), (.var 4, 24)]) => some .flag
  | (40, [(.var 5, 1)]) => some .park
  | _ => none

def Word.size : Word → Nat
  | .flag => 1
  | .once | .park => 4
  | _ => 8

/-- The word's value, where it has one. -/
def Word.val (s : St) : Word → Option Sym
  | .gen => some s.gen
  | .wp => some (.var 3)
  | .len => some (.var 2)
  | .hdl => some (.var 5)
  | .once => some (.var 7)
  | .flag | .park => none
  | .got => some (.label "syscall")
  | .slot o => s.slots.lookup o

def Word.rw (C : Cert) : Word → Bool
  | .gen | .park => true
  | .slot o => C.wr.contains o
  | _ => false

/-- The word may be used here. -/
def Word.here (s : St) : Word → Bool
  | .hdl | .park => decide (s.ph = .loop) && s.started
  | .once | .flag => decide (s.ph = .loop)
  | _ => true

/-- The memory operand. -/
def memOp : Instr → Option AddrExpr
  | .regular _ _ o => match o with
    | .mov (.mem a) _ | .mov _ (.regOrMem (.mem a)) | .movzx _ (.mem a) | .cmp (.mem a) _ | .cmp _ (.regOrMem (.mem a))
    | .test (.mem a) _ | .lock _ a | .xchg (.mem a) _ => some a
    | _ => none
  | _ => none

/-- The operand of a locked instruction or of an exchange, and its size. -/
def atomOp : Instr → Option (AddrExpr × Nat)
  | .regular .W64 w (.lock _ a) | .regular .W64 w (.xchg (.mem a) _) => some (a, w.bytes)
  | _ => none

/-- The executor's state: the known registers and ZF, the rest atoms. -/
def mk (s : St) (rs ro : List Nat) (lb : List (Label × Nat)) (al : List (Sym × Nat × Int)) (kn : List Write) : SState :=
  { init rs s.regs lb [] al with flags := ⟨some .flagCF, some (s.zf.getD .flagZF), some .flagSF, some .flagOF⟩, known := kn, roRegions := ro }

/-- The word of the instruction's memory operand and its address. -/
def access (C : Cert) (s : St) (ins : Instr) : Option (Option (Word × Sym)) :=
  match memOp ins with
  | none => some none
  | some e => match (mk s [] [] [] [] []).addr e with
    | some a => (word C a).map fun w ↦ some (w, a)
    | none => none

/-- The start of an instruction that uses the word `w` at `a` only. -/
def atWord (C : Cert) (s : St) (w : Word) (a : Sym) : SState :=
  mk s [w.size] (if w.rw C then [] else [0]) (if w = .got then [(gotLabel "syscall", 0)] else []) [(a, 0, 0)] (((w.val s).map fun v ↦ (⟨0, 0, w.size, v⟩ : Write)).toList)

/-- The state without what mentions the variables `vs`. -/
def St.drop (s : St) (vs : List Nat) : St :=
  { s with regs := s.regs.filter fun x ↦ pureS vs x.2, zf := s.zf.filter (pureB vs) }

/-- The registers and ZF after a step. -/
def St.upd (s : St) (S : SState) : St :=
  { s with regs := allRegs.filterMap fun r ↦ (S.reg r).bind fun v ↦ (cn [] v).map fun v ↦ (r, v), zf := S.flags.zf.filter (pureB []) }

/-- What the step wrote. -/
def St.wrote (s : St) (w : Option Word) (l : List Write) : Option St :=
  match w, l with
  | _, [] => some s
  | some .park, _ => some s
  | some .gen, [⟨0, 0, 8, v⟩] => (cn [4, 5, 7] v).map fun v ↦ { s with gen := v }
  | some (.slot o), [⟨0, 0, 8, v⟩] => (cn [4, 5, 7] v).map fun v ↦ { s with slots := (o, v) :: s.slots.filter fun x ↦ decide (x.1 ≠ o) }
  | _, _ => none

inductive Dec | yes | no | last | once0 | any
  deriving Repr, DecidableEq

/-- The `Once` word's value, through moves of 32 bits. -/
def isOnce : Sym → Bool
  | .var 7 => true
  | .un (.bytes 0 4) _ a => isOnce a
  | .un .trunc .W32 a => isOnce a
  | .bin .and .W32 a b => isOnce a && isOnce b
  | _ => false

/-- `c (T - k)` with `k` 0 or 1 is not 0; a literal is known. -/
def nonzero : Nat × Terms → Option Bool
  | (0, []) => some false
  | (k, []) => some (decide (k ≠ 0))
  | (k, [(.var 2, c)]) => if (c = 1 ∨ c = 8 ∨ c = 24) ∧ (k = 0 ∨ k = neg c) then some true
    else if (neg c = 1 ∨ neg c = 8 ∨ neg c = 24) ∧ (k = 0 ∨ k = neg c) then some true else none
  | _ => none

/-- `24 (T - t - 2)`, or its negative. -/
def isLast : Nat × Terms → Bool
  | (k, [(.var 2, c), (.var 4, e)]) => (c = 24 && e = neg 24 && k = neg 48) || (c = neg 24 && e = 24 && k = 48)
  | _ => false

/-- What an equality says. -/
def decEq : SBool → Dec
  | .lit true => .yes
  | .lit false => .no
  | .cmp .eq .W64 a b =>
    let a := match a, b with
      | .bin .and .W64 x y, .lit 0 => if form x = form y then x else a
      | _, _ => a
    let f := form (.bin .sub .W64 a b)
    if isLast f then .last else match nonzero f with
      | some true => .no
      | some false => .yes
      | none => .any
  | .cmp .eq .W32 a (.lit 0) => if isOnce a then .once0 else .any
  | _ => .any

/-- The state for the next index. -/
def St.next (s : St) : St :=
  { s with regs := onRegs [5, 7] (sub4 (.bin .sub .W64 (.var 4) (.lit 1))) (s.drop [5, 7]).regs, zf := none, started := false, ph := .round }

/-- The states after an equality holds and fails: the possible ones. -/
def split (s : St) (c : SBool) : List St × List St :=
  match decEq c with
  | .yes => ([s], [])
  | .no => ([], [s])
  | .last => if s.ph = .loop then ([{ s with regs := onRegs [] (sub4 (.bin .sub .W64 (.var 2) (.lit 2))) s.regs, ph := .post, started := false, zf := none }], [s.next]) else ([s], [s])
  | .once0 => ([{ s with started := true }], [s])
  | .any => ([s], [s])

def branch (s : St) : SBool → List St × List St
  | .not c => ((split s c).2, (split s c).1)
  | c => split s c

/-- The directive at the label. -/
def Cert.at (C : Cert) (f : List Directive) (l : Label) : Option Nat :=
  match C.lab.lookup l with
  | some j => match f[j]? with
    | some (.label l') => if l' = l then some j else none
    | _ => none
  | none => none

def saved : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15, .rsp]

/-- After the futex wake: RSP and the callee-saved registers. -/
def St.woke (s : St) : St := { s with regs := (.rsp, .var 0) :: s.regs.filter fun x ↦ saved.contains x.1 && decide (x.1 ≠ .rsp), zf := none }

inductive Out | done | next (l : List (Nat × St)) | bad

/-- Where an instruction that is no call goes on. -/
def exits (C : Cert) (f : List Directive) (i : Nat) (s : St) : Exit → Out
  | .fall => .next [(i + 1, s)]
  | .jump l => match C.at f l with
    | some j => .next [(j, s)]
    | none => .bad
  | .cond c l => match C.at f l with
    | some j => .next ((branch s c).1.map (fun s ↦ (j, s)) ++ (branch s c).2.map fun s ↦ (i + 1, s))
    | none => .bad
  | _ => .bad

/-- The word may be used here, and the words that other threads write are used by an atomic access. -/
def useOk (s : St) (ins : Instr) (w : Word) : Bool :=
  w.here s && (!(decide (w = .gen) || decide (w = .park)) || (atomOp ins).any fun x ↦ decide (x.2 = w.size))

/-- An instruction that is no call, with its memory operand's word. -/
def body (C : Cert) (f : List Directive) (i : Nat) (s : St) (ins : Instr) : Option (Word × Sym) → Out
  | none => match stepD (.instr ins) (mk s [] [] [] [] []) with
    | some (S, x) => exits C f i (s.upd S) x
    | none => .bad
  | some (w, a) =>
    if useOk s ins w then
      match stepD (.instr ins) (atWord C s w a) with
      | some (S, x) => match (s.upd S).wrote w S.mem with
        | some s' => exits C f i s' x
        | none => .bad
      | none => .bad
    else .bad

def plain (C : Cert) (f : List Directive) (i : Nat) (s : St) (ins : Instr) : Out :=
  match access C s ins with
  | none => .bad
  | some none => body C f i s ins none
  | some (some (w, a)) => body C f i (if w = .once then s.drop [7] else s) ins (some (w, a))

/-- RSP less 8, and the start of a call: the return address's place, and `syscall`'s GOT slot. -/
def sp8 : Sym := mkSub64 (.var 0) (.lit 8)
def atCall (s : St) : SState := mk s [8] [] [] [(sp8, 0, 0)] []
def atSys (s : St) : SState := mk s [8, 8] [1] [(gotLabel "syscall", 1)] [(sp8, 0, 0)] [⟨1, 0, 8, .label "syscall"⟩]

/-- What the site's view of the call has, over the opening's variables: the slots that the window writes, and the callee-saved registers. -/
structure Vals where
  slots : List (Nat × Sym)
  regs : List (Reg64 × Sym)

def callee : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- `drain`'s call: RDI, the generation, the written slots and the callee-saved registers as in the view. -/
def callDrain (C : Cert) (fin : Vals) (s : St) (t : RelRegOrMem) : Out :=
  match t, stepD (.instr (.regular .W64 .W64 (.call t))) (atCall s) with
  | .rel _, some (S, .call l) =>
    if l = drainLabel ∧ (S.reg .rdi).map form = some (form (.var 1)) ∧ (S.reg .rsp).map form = some (form sp8) ∧ S.mem = [⟨0, 0, 8, .retAddr⟩] ∧
      form s.gen = form (.bin .add .W64 (.var 6) (.lit 1)) ∧ C.wr.all (fun o ↦ (s.slots.lookup o).isSome && decide ((s.slots.lookup o).map form = (fin.slots.lookup o).map form)) ∧
      callee.all (fun r ↦ (S.reg r).isSome && decide ((S.reg r).map form = (fin.regs.lookup r).map form))
    then .done else .bad
  | _, _ => .bad

/-- The call's target is read from `syscall`'s GOT slot, or not from memory. -/
def gotOnly (s : St) : RelRegOrMem → Bool
  | .mem a => decide ((atSys s).addr a = some (.label (gotLabel "syscall")))
  | _ => true

/-- The futex wake's call. -/
def callSys (i : Nat) (s : St) (t : RelRegOrMem) : Out :=
  match stepD (.instr (.regular .W64 .W64 (.call t))) (atSys s) with
  | some (S, .call l) =>
    if l = "syscall" ∧ gotOnly s t = true ∧ (S.reg .rdi).map form = some (form (.lit 202)) ∧ (S.reg .rdx).map form = some (form (.lit 129)) ∧
      (S.reg .rsp).map form = some (form sp8) ∧ S.mem = [⟨0, 0, 8, .retAddr⟩] ∧
      (s.woke.regs.drop 1).all (fun x ↦ decide ((S.reg x.1).map form = some (form x.2))) then .next [(i + 1, s.woke)] else .bad
  | _ => .bad

def step (C : Cert) (fin : Vals) (f : List Directive) (i : Nat) (s : St) : Out :=
  match f[i]? with
  | some (.label _) => .next [(i + 1, s)]
  | some (.align _ p) => if p = some 0x90 then .next [(i + 1, s)] else .bad
  | some (.instr (.regular .W64 .W64 (.call t))) => if i = C.call then callDrain C fin s t else callSys i s t
  | some (.instr ins) => plain C f i s ins
  | _ => .bad

/-- The state at the loop's cut for the index `t`, from the one before the loop. -/
def St.head (C : Cert) (s : St) : St :=
  { s with
    regs := (s.regs.filter fun x ↦ saved.contains x.1 && pureS [4, 5, 7] x.2).map fun x ↦
      if C.inc.contains x.1 then (x.1, ofForm (form (.bin .add .W64 x.2 (.bin .mul .W64 (.var 4) (.lit 24))))) else x
    zf := none
    started := false
    ph := .loop }

/-- The state `s` is `h` at the index that `e` gives. -/
def meets (e : Sym) (s h : St) : Bool :=
  h.regs.all (fun x ↦ decide ((s.regs.lookup x.1).map form = some (form (sub4 e x.2)))) &&
    h.slots.all (fun x ↦ decide ((s.slots.lookup x.1).map form = some (form x.2))) && decide (form s.gen = form h.gen)

/-- **All ways from the directive `i` in the state `s` reach `drain`'s call or the loop's cut, within `n` directives**, with RSP the frame's at each of them. -/
def ok (C : Cert) (fin : Vals) (f : List Directive) (h : St) : Nat → Nat × St → Bool
  | 0, _ => false
  | n + 1, (i, s) =>
    decide ((s.regs.lookup .rsp).map form = some (form (.var 0))) &&
    if i = C.head ∧ s.ph ≠ .loop then
      match s.ph with
      | .pre => meets (.lit 0) s h
      | .round => meets (.var 4) s h
      | _ => false
    else match step C fin f i s with
      | .done => true
      | .next l => l.all (ok C fin f h n)
      | .bad => false

/-- The state at the cut is one for each index: no value of the loop but the index itself. -/
def St.isHead (C : Cert) (h : St) : Bool :=
  h.regs.all (fun x ↦ pureS [5, 7] x.2) && h.slots.all (fun x ↦ pureS [4, 5, 7] x.2 && decide (x.1 ∈ C.rd ++ C.wr)) && pureS [4, 5, 7] h.gen &&
    h.zf.isNone && !h.started && decide (h.ph = .loop)

/-- The address of `Pool::entry`. -/
def entrySym : Sym := .bin .add .W64 (.var 1) (.lit 256)

/-- **The opening**: a store of the literal 0 to `Pool::entry`. The state after it. -/
def opening (f : List Directive) (i : Nat) (s : St) : Option St :=
  match f[i]? with
  | some (.instr (.regular .W64 .W64 (.mov (.mem e) (.imm c)))) =>
    match (mk s [] [] [] [] []).addr e with
    | some a =>
      if form a = form entrySym then
        match stepD (.instr (.regular .W64 .W64 (.mov (.mem e) (.imm c)))) (mk s [8] [] [] [(a, 0, 0)] []) with
        | some (S, .fall) => match S.mem with
          | [⟨0, 0, 8, v⟩] => if form v = form (.lit 0) then some (s.upd S) else none
          | _ => none
        | _ => none
      else none
    | none => none
  | _ => none

/-- **The check of a site**, its opening at the directive `i`, from the state `s` before it: within `M` directives from there and from the loop's cut. -/
def check (C : Cert) (fin : Vals) (f : List Directive) (h : St) (M i : Nat) (s : St) : Bool :=
  match opening f i s with
  | some s1 => h.isHead C && ok C fin f h M (i + 1, s1) && ok C fin f h M (C.head, h) && decide (s.ph = .pre)
  | none => false

/-- The check's state at the opening: the pool in `pR` and in the own slots `ps`. -/
def openSt (pR : Reg64) (ps : List Nat) (C : Cert) : St :=
  ⟨(.rsp, .var 0) :: allRegs.zipIdx.filterMap fun x ↦ if x.1 = .rsp then none else if x.1 = pR then some (x.1, .var 1) else some (x.1, .var (20 + x.2)),
    C.rd.map fun o ↦ (o, if ps.contains o then .var 1 else .var (100 + o)), .var 6, none, false, .pre⟩

/-- The first state at the cut. -/
def cutFrom (C : Cert) (f : List Directive) : Nat → List (Nat × St) → Option St
  | 0, _ | _, [] => none
  | n + 1, (i, s) :: l => if i = C.head then some s else match step C ⟨[], []⟩ f i s with
    | .next o => cutFrom C f n (o ++ l)
    | _ => cutFrom C f n l

/-- The state at the loop's cut, from the opening at `i`. -/
def cutOf (C : Cert) (f : List Directive) (M i : Nat) (s : St) : St := ((cutFrom C f M [(i + 1, s)]).getD s).head C

/-- The callee-saved registers at `drain`'s call, on the first way there. -/
def finalsFrom (C : Cert) (f : List Directive) : Nat → List (Nat × St) → List (Reg64 × Sym)
  | 0, _ | _, [] => []
  | n + 1, (i, s) :: l => if i = C.call then callee.filterMap fun r ↦ (s.regs.lookup r).map fun v ↦ (r, v) else match step C ⟨[], []⟩ f i s with
    | .next o => finalsFrom C f n (o ++ l)
    | _ => finalsFrom C f n l

/-- The certificate of the call's view: `sl` the values of the slots that the window writes. -/
def finalsOf (C : Cert) (f : List Directive) (M : Nat) (sl : List (Nat × Sym)) (h : St) : Vals := ⟨sl, finalsFrom C f M [(C.head, h)]⟩

/-- The value of a normal form. -/
def den [Kraken.Labels] (E : Env) (x : Nat × Terms) : BitVec 64 := BitVec.ofNat 64 x.1 + evalTerms E x.2

end

end ProverAsm.Runtime.Open
