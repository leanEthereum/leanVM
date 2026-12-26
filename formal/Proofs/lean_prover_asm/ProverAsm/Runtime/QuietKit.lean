module

public import Elf.X64.Sym.WalkIn
public import Elf.X64.Sym.Cfg.Step1
public import Elf.X64.Sym.Cfg.Cut
public import Elf.X64.Sym.ReplaceLow
public import ProverAsm.Runtime.Bytes
public import Bridge.ProverAsm.Statement.Runtime.Machine

/-!
# A dispatch site's wait for the workers, checked by a table (`QuietWait`)

After `drain` returns, a site closes `Pool::entry` (a `lock cmpxchg` loop) and spins until `Pool::exited` is the count of
the workers that joined, while other workers may still run claims. `quietWait_of` proves the contract's `QuietWait` for such a
site from one computed check of its code (`check`):

- an abstract state (`AS`) says what the counts are (`Ph`), what ZF means (`Fl`) and what registers hold (`AV`), all in terms of
  the ticket `t`: the count that the site read last from `entry`;
- `succ` runs one instruction by the symbolic executor from a state that knows nothing, with the two counts and the
  slots as its only regions, and reads the next abstract states from the result;
- `explore` collects the reachable ones; they are closed under `succ`, and only a state with the wait over is at `out`;
- `runs` is the site alone, all workers gone (`AllLeft`): from each reachable state it comes to `out`;
- `used`: each instruction uses the site's slots only, or it is an atomic access (`AtomicAt`) to one of the two counts. This is proved
  from the directive itself (`used_ok`): its form, the address that its operand names, and the accesses that the semantics asks for.

What another thread writes (`OthersWait`) keeps each abstract state (`Sat.others`), so the invariant (`Inv`) holds between any two
instructions. `Inv.out` gives the registers at `out`.
-/

namespace ProverAsm.Runtime.Quiet

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-! ## Abstract states -/

/-- What the two counts are: `entry` open; `entry` the ticket; `entry` closed at the ticket; the wait over. -/
inductive Ph
  | opened | openCur | closed | waited
  deriving DecidableEq

/-- What ZF says: set; clear; if set, the wait is over; nothing. -/
inductive Fl
  | tt | ff | eqx | unk
  deriving DecidableEq

/-- What a register holds: the ticket; the ticket with the closing bit; a literal; a low byte `63`; a value of `exited`; register
`r`'s value at the site plus `c`; the word of slot `j`. -/
inductive AV
  | tick | tickC | lit (n : Nat) | low63 | exd | ini (r : Reg64) (c : Nat) | slot (j : Nat)
  deriving DecidableEq

/-- An abstract state. -/
structure AS where
  ph : Ph
  zf : Fl
  regs : List (Reg64 × AV)
  deriving DecidableEq

/-- The value listed for `r`. -/
def getR (l : List (Reg64 × AV)) (r : Reg64) : Option AV := (l.find? fun x ↦ decide (x.1 = r)).map (·.2)

/-! ## The checker -/

/-- The addresses of the two counts and of the slots, as the executor computes them, with their regions. -/
def aliases (pR : Reg64) (offs : List Nat) : List (Sym × Nat × Int) :=
  (.bin .add .W64 (.reg pR) (.lit poolEntry), 0, 0) :: (.bin .add .W64 (.reg pR) (.lit poolExited), 1, 0) ::
    offs.zipIdx.map fun x ↦ (.bin .add .W64 (.reg .rsp) (.lit x.1), x.2 + 2, 0)

/-- The state before an instruction: nothing known, the counts and the slots the only regions, `entry` the only writable one. -/
def S0 (pR : Reg64) (offs : List Nat) : SState :=
  { init (8 :: 8 :: offs.map fun _ ↦ 8) [] [] [] (aliases pR offs) with roRegions := List.range' 1 (offs.length + 1) }

/-- The abstract value of a register or a literal. -/
def atv (l : List (Reg64 × AV)) : Sym → Option AV
  | .reg r => getR l r
  | .lit n => some (.lit n)
  | _ => none

/-- `OR` of the ticket and the closing bit. -/
def orV : Option AV → Option AV → Option AV
  | some .tick, some (.lit n) => if n = entryClosed then some .tickC else none
  | _, _ => none

/-- The sum of two literals, or of a register's value at the site and a literal. -/
def addV : Option AV → Option AV → Option AV
  | some (.lit x), some (.lit y) => some (.lit ((x + y) % 2 ^ 64))
  | some (.ini r c), some (.lit y) => some (.ini r (c + y))
  | _, _ => none

/-- `BZHI` of the ticket at `63`. -/
def bzhiV : Option AV → Option AV → Option AV
  | some .tick, some .low63 => some .tick
  | _, _ => none

/-- The abstract value of what one instruction computes. -/
def ev (l : List (Reg64 × AV)) : Sym → Option AV
  | .bin .or .W64 a b => orV (atv l a) (atv l b)
  | .bin .add .W64 a b => addV (atv l a) (atv l b)
  | .bin .bzhi .W64 a b => bzhiV (atv l a) (atv l b)
  | .bin .merge .W8 _ (.lit n) => if n = 63 then some .low63 else none
  | s => atv l s

/-- `ev`, a load of region `j`'s word `ld j`. -/
def val (l : List (Reg64 × AV)) (ld : Nat → Option AV) : Sym → Option AV
  | .load j off n => if off = 0 ∧ n = 8 then ld j else none
  | s => ev l s

/-- The registers after an instruction. -/
def regsOf (l : List (Reg64 × AV)) (ld : Nat → Option AV) (S : SState) : List (Reg64 × AV) :=
  allRegs.filterMap fun r ↦ ((S.reg r).bind (val l ld)).map fun v ↦ (r, v)

/-- The words of `exited` and of the slots, the counts as `ph` says. -/
def ldOf (ph : Ph) (n : Nat) : Nat → Option AV
  | 0 => none
  | 1 => match ph with
    | .waited => some .tick
    | .closed => some .exd
    | _ => none
  | j + 2 => if j < n then some (.slot j) else none

/-- The word of `entry`: the new ticket. -/
def ldTick : Nat → Option AV
  | 0 => some .tick
  | _ => none

/-- Whether a value means the same for another ticket and another memory. -/
def AV.free : AV → Bool
  | .tick | .tickC | .exd => false
  | _ => true

/-- The registers whose values do not speak of the ticket. -/
def dropT (l : List (Reg64 × AV)) : List (Reg64 × AV) := l.filter fun x ↦ x.2.free

/-- The registers whose values do not speak of the memory. -/
def dropE (l : List (Reg64 × AV)) : List (Reg64 × AV) := l.filter fun x ↦ decide (x.2 ≠ .exd)

/-- ZF after an instruction. -/
def zfOf (a : AS) : Option SBool → Fl
  | some .flagZF => a.zf
  | some (.cmp .eq .W64 x y) => match atv a.regs x, atv a.regs y with
    | some .exd, some .tick => .eqx
    | some .tick, some .tick => .tt
    | _, _ => .unk
  | _ => .unk

/-- The states after a branch on ZF: `u` where it is set, `v` where clear. -/
def forks (z : Fl) (u v : Nat × AS) : List (Nat × AS) :=
  match z with
  | .tt => [u]
  | .ff => [v]
  | _ => [u, v]

/-- The state where ZF is set. -/
def AS.setZ (a : AS) : AS := { a with zf := .tt, ph := if a.zf = .eqx then .waited else a.ph }

/-- The state where ZF is clear. -/
def AS.clrZ (a : AS) : AS := { a with zf := .ff }

/-- A branch at `i` to `tl`. -/
def br (a : AS) (i tl : Nat) : SBool → Option (List (Nat × AS))
  | .flagZF => some (forks a.zf (tl, a.setZ) (i + 1, a.clrZ))
  | .not .flagZF => some (forks a.zf (i + 1, a.setZ) (tl, a.clrZ))
  | _ => none

/-- Whether a directive is the label `l`. -/
def isLbl (l : Label) : Directive → Bool
  | .label l' => decide (l' = l)
  | _ => false

/-- Whether an instruction loaded `entry` into a register. -/
def usesE (S : SState) : Bool := allRegs.any fun r ↦ decide (S.reg r = some (.load 0 0 8))

/-- `entry` open: with the site alone, it is the ticket just read. -/
def cur (al : Bool) : Ph := if al then .openCur else .opened

/-- `entry` closed: with the site alone, the wait is over. -/
def clo (al : Bool) : Ph := if al then .waited else .closed

/-- The states after an instruction that writes no memory. -/
def plain (al : Bool) (n : Nat) (f : List Directive) (i : Nat) (a : AS) (S : SState) : Exit → Option (List (Nat × AS))
  | .fall =>
    if S.mem ≠ [] then none
    else if usesE S = true then
      if a.ph = .opened ∨ a.ph = .openCur then some [(i + 1, ⟨cur al, .unk, regsOf (dropT a.regs) ldTick S⟩)] else none
    else some [(i + 1, ⟨a.ph, zfOf a S.flags.zf, regsOf a.regs (ldOf a.ph n) S⟩)]
  | .cond c l =>
    if S.mem ≠ [] ∨ S.flags.zf ≠ some .flagZF then none
    else match f.findIdx? (isLbl l) with
      | some tl => br ⟨a.ph, a.zf, regsOf a.regs (ldOf a.ph n) S⟩ i tl c
      | none => none
  | _ => none

/-- Whether the only write is the ticket with the closing bit to `entry`. -/
def closes (l : List (Reg64 × AV)) : List Write → Bool
  | [w] => decide (w.r = 0 ∧ w.off = 0 ∧ w.n = 8 ∧ ev l w.v = some .tickC)
  | _ => false

/-- The states after the `lock cmpxchg`. -/
def cas (al : Bool) (i : Nat) (a : AS) (St Sf : SState) (c : SBool) : Option (List (Nat × AS)) :=
  if c = .cmp .eq .W64 (.reg .rax) (.load 0 0 8) ∧ getR a.regs .rax = some .tick ∧ Sf.mem = [] ∧ closes a.regs St.mem = true ∧
      St.flags.zf = some (.lit true) ∧ Sf.flags.zf = some (.lit false) then
    let u := (i + 1, (⟨clo al, .tt, regsOf (dropE a.regs) (fun _ ↦ none) St⟩ : AS))
    let v := (i + 1, (⟨cur al, .ff, regsOf (dropT a.regs) ldTick Sf⟩ : AS))
    match a.ph with
    | .opened => some [u, v]
    | .openCur => some [u]
    | _ => none
  else none

/-- **The states after the directive** at `x.1` from `x.2`; `al` for the site alone, all workers gone. -/
def succ (al : Bool) (pR : Reg64) (offs : List Nat) (f : List Directive) (x : Nat × AS) : Option (List (Nat × AS)) :=
  if getR x.2.regs pR = some (.ini pR 0) ∧ getR x.2.regs .rsp = some (.ini .rsp 0) then
    match f[x.1]? with
    | some (.label _) => some [(x.1 + 1, x.2)]
    | some (.align _ pad) => if pad = some 0x90 then some [(x.1 + 1, x.2)] else none
    | some (.instr ins) =>
      match stepD (.instr ins) (S0 pR offs) with
      | some (S, e) => plain al offs.length f x.1 x.2 S e
      | none =>
        match stepCmpxchg (.instr ins) (S0 pR offs) with
        | some (St, Sf, c) => cas al x.1 x.2 St Sf c
        | none => none
    | _ => none
  else none

/-- The states reachable from the work list `w`. -/
def explore (pR : Reg64) (offs : List Nat) (f : List Directive) (o : Nat) :
    Nat → List (Nat × AS) → List (Nat × AS) → List (Nat × AS)
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | n + 1, x :: w, seen =>
    if x ∈ seen then explore pR offs f o n w seen
    else explore pR offs f o n ((if x.1 = o then [] else (succ false pR offs f x).getD []) ++ w) (x :: seen)

/-- Whether a state is at `out` with the wait over. -/
def atOut (o : Nat) (x : Nat × AS) : Bool := decide (x.1 = o ∧ x.2.ph = .waited)

/-- The address of a count, as the executor computes it. -/
def cntSym (pR : Reg64) (o : Nat) : Sym := .bin .add .W64 (.reg pR) (.lit o)

/-- The memory operand of an atomic form on 8 bytes (`AtomicForm`). -/
def atomOp : Instr → Option AddrExpr
  | .regular .W64 .W64 (.lock _ e) => some e
  | .regular .W64 .W64 (.xchg (.mem e) _) => some e
  | .regular .W64 .W64 (.mov (.reg _) (.regOrMem (.mem e))) => some e
  | _ => none

/-- An exit that is no call. -/
def noCall : Exit → Bool
  | .call _ => false
  | _ => true

/-- The state before an instruction with the slots the only regions, all read-only. -/
def Ss (offs : List Nat) : SState :=
  { init (offs.map fun _ ↦ 8) [] [] [] (offs.zipIdx.map fun x ↦ (.bin .add .W64 (.reg .rsp) (.lit x.1), x.2, 0)) with
    roRegions := List.range' 0 offs.length }

/-- Whether an instruction uses the slots only. -/
def slotOnly (offs : List Nat) (ins : Instr) : Bool :=
  match stepD (.instr ins) (Ss offs) with
  | some (_, x) => noCall x
  | none => false

/-- Whether an instruction is an atomic form on one of the counts, and uses nothing else. -/
def onCount (pR : Reg64) (ins : Instr) : Bool :=
  (match atomOp ins with
    | some e => match (S0 pR []).addr e with
      | some x => decide (x = cntSym pR poolEntry ∨ x = cntSym pR poolExited)
      | none => false
    | none => false) &&
  match stepD (.instr ins) (S0 pR []) with
  | some (_, x) => noCall x
  | none => (stepCmpxchg (.instr ins) (S0 pR [])).isSome

/-- Whether the directive uses what the wait may use, as it may use it. -/
def used (pR : Reg64) (offs : List Nat) : Option Directive → Bool
  | some (.instr ins) => slotOnly offs ins || onCount pR ins
  | _ => true

/-- Whether all of `succ`'s states are in the table, and the directive uses only what it may. -/
def closedAt (pR : Reg64) (offs : List Nat) (f : List Directive) (o : Nat) (tb : List (Nat × AS)) (x : Nat × AS) : Bool :=
  decide (x.1 ≤ o ∧ x.2.ph ≠ .openCur) &&
    (atOut o x || used pR offs f[x.1]? && match succ false pR offs f x with
      | some l => l.all fun y ↦ decide (y ∈ tb)
      | none => false)

/-- Whether the site alone comes to `out` in `n` directives. -/
def runs (pR : Reg64) (offs : List Nat) (f : List Directive) (o : Nat) : Nat → Nat × AS → Bool
  | 0, x => atOut o x
  | n + 1, x => atOut o x || match succ true pR offs f x with
    | some l => l.all (runs pR offs f o n)
    | none => false

/-- With all workers gone, a closed `entry` means that the wait is over. -/
def AS.gone (a : AS) : AS := { a with ph := if a.ph = .closed then .waited else a.ph }

/-- The states of a site's wait, from `a0` at its first directive. -/
def table (pR : Reg64) (offs : List Nat) (f : List Directive) (o : Nat) (a0 : AS) : List (Nat × AS) :=
  explore pR offs f o 120 [(0, a0)] []

/-- Whether a directive is an instruction. -/
def isInstr : Option Directive → Bool
  | some (.instr _) => true
  | _ => false

/-- **The check of a site**: `f` its wait's directives, the last one, `o`, at `out`. -/
def check (pR : Reg64) (offs : List Nat) (f : List Directive) (o : Nat) (a0 : AS) : Bool :=
  let tb := table pR offs f o a0
  decide ((0, a0) ∈ tb) && tb.all (closedAt pR offs f o tb) && tb.all (fun x ↦ runs pR offs f o 40 (x.1, x.2.gone))

/-- The registers the calling convention keeps. -/
def saved : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- The state at `drain`'s return: the kept registers as at the call, `kn` those of known value. -/
def start (kn : List (Reg64 × Nat)) : AS :=
  ⟨.opened, .unk, (.rsp, .ini .rsp 0) :: saved.map fun r ↦ (r, match kn.lookup r with
    | some n => .lit n
    | none => .ini r 0)⟩

/-! ## Their meaning -/

/-- A site: its call entered at `m`, for the pool at `p`, which the kept register `pR` holds; its slots at `offs` from RSP after
the call. -/
structure Ctx where
  p : BitVec 64
  m : MachineData
  pR : Reg64
  offs : List Nat

namespace Ctx
variable (K : Ctx)

/-- RSP after the call. -/
def sp : BitVec 64 := rspOf K.m + 8#64

/-- The registers at the site. -/
def ini (r : Reg64) : BitVec 64 := if r = .rsp then K.sp else K.m.regs.get64 r

/-- The bytes of the slots. -/
def Slot (q : BitVec 64) : Prop := ∃ o ∈ K.offs, InRange (K.sp + BitVec.ofNat 64 o) 8 q

/-- The memory that the wait uses. -/
def regions : List (BitVec 64 × Nat) :=
  (K.p + BitVec.ofNat 64 poolEntry, 8) :: (K.p + BitVec.ofNat 64 poolExited, 8) ::
    K.offs.map fun o ↦ (K.sp + BitVec.ofNat 64 o, 8)

/-- The environment of one instruction from `d`. -/
def env (d : MachineData) : Env := { Env.ofMachine d K.regions with roRegions := List.range' 1 (K.offs.length + 1) }

/-- What a site must know: its register holds the pool, the counts do not wrap around, and the slots are data memory at the call,
do not wrap around and are apart from `entry`. -/
structure Ok : Prop where
  pool : K.m.regs.get64 K.pR = K.p
  pne : K.pR ≠ .rsp
  nw : K.p.toNat + (poolExited + 8) ≤ 2 ^ 64
  slotNw : ∀ o ∈ K.offs, (K.sp + BitVec.ofNat 64 o).toNat + 8 ≤ 2 ^ 64
  slotMap : ∀ o ∈ K.offs, Mapped K.m.dmem (K.sp + BitVec.ofNat 64 o) 8
  slotApart : ∀ o ∈ K.offs, Apart (K.p + BitVec.ofNat 64 poolEntry) 8 (K.sp + BitVec.ofNat 64 o) 8

end Ctx

/-- The meaning of a register's abstract value, `x` its value. -/
def AV.Ok (K : Ctx) (t : Nat) (d : DataMem) (x : BitVec 64) : AV → Prop
  | .tick => x = BitVec.ofNat 64 t
  | .tickC => x = BitVec.ofNat 64 (entryClosed + t)
  | .lit n => x = BitVec.ofNat 64 n
  | .low63 => (low .W8 x).toNat = 63
  | .exd => x = BitVec.ofNat 64 t → Waited K.p t d
  | .ini r c => x = K.ini r + BitVec.ofNat 64 c
  | .slot j => ∃ o, K.offs[j]? = some o ∧ x = BitVec.ofNat 64 (wordOf K.m.dmem (K.sp + BitVec.ofNat 64 o) 8)

/-- The meaning of a phase. -/
def Ph.Ok (p : BitVec 64) (t : Nat) (d : DataMem) : Ph → Prop
  | .opened => ∃ k < entryClosed, WordAt d (p + BitVec.ofNat 64 poolEntry) 8 k
  | .openCur => WordAt d (p + BitVec.ofNat 64 poolEntry) 8 t
  | .closed => WordAt d (p + BitVec.ofNat 64 poolEntry) 8 (entryClosed + t)
  | .waited => Waited p t d

/-- The meaning of ZF, `z` its value. -/
def Fl.Ok (p : BitVec 64) (t : Nat) (d : DataMem) (z : Bool) : Fl → Prop
  | .tt => z = true
  | .ff => z = false
  | .eqx => z = true → Waited p t d
  | .unk => True

/-- The meaning of the listed registers. -/
def RegsOk (K : Ctx) (t : Nat) (d : DataMem) (R : Reg64 → BitVec 64) (l : List (Reg64 × AV)) : Prop :=
  ∀ x ∈ l, x.2.Ok K t d (R x.1)

/-- **The machine state is one that the abstract state describes**, for the ticket `t`. -/
structure Sat (K : Ctx) (t : Nat) (a : AS) (d : MachineData) : Prop where
  lt : t < entryClosed
  ph : a.ph.Ok K.p t d.dmem
  zf : a.zf.Ok K.p t d.dmem d.status.zf
  regs : RegsOk K t d.dmem d.regs.get64 a.regs
  slots : ∀ q, K.Slot q → d.dmem.get? q = K.m.dmem.get? q
  cnt : ∀ q, Counts K.p q → (d.dmem.get? q).isSome
  df : d.df = false

/-- **The invariant of a site's wait**: at a directive of the table, in a state it describes. -/
def Inv [Host] (K : Ctx) (k : Nat) (tb : List (Nat × AS)) (st : MachineState) : Prop :=
  ∃ x ∈ tb, st.pc = Host.addrOf (k + x.1) ∧ ∃ t, Sat K t x.2 st.data

/-- The directives `f` are the program's from `k` on, and their labels are there. -/
structure Frag [Host] (f : List Directive) (k : Nat) : Prop where
  get : ∀ i d, f[i]? = some d → Host.prog[k + i]? = some d
  label : ∀ i l, f[i]? = some (.label l) → Kraken.Labels.label! l = Host.addrOf (k + i)

/-- A piece of a placed function. -/
theorem Frag.of_placed [Host] {code : List Directive} {k0 : Nat} (hp : NativeRustcX64.Placed code k0) (a n : Nat) :
    Frag ((code.drop a).take n) (k0 + a) := by
  have hget : ∀ {i d}, ((code.drop a).take n)[i]? = some d → code[a + i]? = some d := by
    intro i d h
    rw [List.getElem?_take] at h
    split at h
    · rwa [List.getElem?_drop] at h
    · cases h
  exact ⟨fun i d h ↦ hp.1.getElem?_of (hget h) (Nat.add_assoc _ _ _).symm,
    fun i l h ↦ by rw [Nat.add_assoc]; exact hp.label (hget h)⟩

/-! ## Words and values -/

theorem WordAt.eq_of {d : DataMem} {a : BitVec 64} {n v w : Nat} (h : WordAt d a n v) (h' : WordAt d a n w) : v = w :=
  h.2.symm.trans h'.2

theorem WordAt.lt64 {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : v < 2 ^ 64 :=
  h.2 ▸ wordOf_lt_pow d a 8

theorem ofNat_inj {v w : Nat} (hv : v < 2 ^ 64) (hw : w < 2 ^ 64) (h : BitVec.ofNat 64 v = BitVec.ofNat 64 w) : v = w := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hw] at this

theorem ofBytes_range (g : Nat → UInt8) (n : Nat) :
    Nat.ofBytes ((List.range n).map g) = ((List.range n).map fun i ↦ (g i).toNat * 256 ^ i).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, natOfBytes_append_single, ih, List.map_append,
      List.map_singleton, List.sum_append, List.sum_singleton, List.length_map, List.length_range, Nat.mul_comm (g n).toNat]

/-- The word that the executor loads. -/
theorem load_eq (E : Env) (r : Nat) : E.load r 0 8 = BitVec.ofNat 64 (wordOf E.mem0 (E.base r) 8) := by
  unfold Env.load
  rw [ofBytes_natCast, BitVec.ofInt_natCast, ofBytes_range]
  unfold wordOf
  simp only [Nat.zero_add]

theorem or_closed {t : Nat} (h : t < entryClosed) :
    BinOp.apply .or .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 entryClosed) = BitVec.ofNat 64 (entryClosed + t) := by
  have h63 : t < 2 ^ 63 := h
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq]
  apply BitVec.eq_of_toNat_eq
  have hor := Nat.two_pow_add_eq_or_of_lt h63 1
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.or_comm,
    show entryClosed = 2 ^ 63 from rfl, Nat.mod_eq_of_lt (by decide : 2 ^ 63 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : t < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 ^ 63 + t < 2 ^ 64)]
  simpa using hor.symm

theorem bzhi_tick {t : Nat} (h : t < entryClosed) {y : BitVec 64} (hy : (low .W8 y).toNat = 63) :
    BinOp.apply .bzhi .W64 (BitVec.ofNat 64 t) y = BitVec.ofNat 64 t := by
  have h63 : t < 2 ^ 63 := h
  change ((((BitVec.ofNat 64 t).setWidth 64).setWidth (low .W8 y).toNat).setWidth 64).setWidth 64 = _
  rw [hy]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem add_lit (x y : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 ((x + y) % 2 ^ 64) := by
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq]
  change BitVec.ofNat 64 x + BitVec.ofNat 64 y = _
  rw [← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]

theorem add_ini (x : BitVec 64) (c y : Nat) :
    BinOp.apply .add .W64 (x + BitVec.ofNat 64 c) (BitVec.ofNat 64 y) = x + BitVec.ofNat 64 (c + y) := by
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq]
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem merge63 (x : BitVec 64) : (low .W8 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 63))).toNat = 63 := by
  have : low .W8 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 63)) = low .W8 (BitVec.ofNat 64 63) := setWidth_replaceLow x _
  rw [this]
  rfl

/-! ## The checker's values are the machine's -/

theorem getR_mem {l : List (Reg64 × AV)} {r : Reg64} {v : AV} (h : getR l r = some v) : (r, v) ∈ l := by
  unfold getR at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.mem_of_find?_eq_some hx
  have h2 : x.1 = r := by simpa using List.find?_some hx
  subst h2
  exact h1

section
variable [Kraken.Labels] {K : Ctx} {t : Nat} {d : DataMem} {E : Env} {l : List (Reg64 × AV)}

theorem atv_ok (hl : RegsOk K t d E.regs l) {s : Sym} {v : AV} (h : atv l s = some v) : v.Ok K t d (s.eval E) := by
  unfold atv at h
  split at h
  · exact hl _ (getR_mem h)
  · cases h; rfl
  · cases h

theorem ev_ok (hl : RegsOk K t d E.regs l) (ht : t < entryClosed) {s : Sym} {v : AV} (h : ev l s = some v) :
    v.Ok K t d (s.eval E) := by
  unfold ev at h
  split at h
  · rename_i a b
    unfold orV at h
    split at h
    · rename_i h1 h2
      split at h
      · rename_i hn
        cases h
        have e1 : a.eval E = _ := atv_ok hl h1
        have e2 : b.eval E = _ := atv_ok hl h2
        change BinOp.apply .or .W64 (a.eval E) (b.eval E) = _
        rw [e1, e2, hn, or_closed ht]
      · cases h
    · cases h
  · rename_i a b
    unfold addV at h
    split at h
    · rename_i h1 h2
      cases h
      have e1 : a.eval E = _ := atv_ok hl h1
      have e2 : b.eval E = _ := atv_ok hl h2
      change BinOp.apply .add .W64 (a.eval E) (b.eval E) = _
      rw [e1, e2, add_lit]
    · rename_i h1 h2
      cases h
      have e1 : a.eval E = _ := atv_ok hl h1
      have e2 : b.eval E = _ := atv_ok hl h2
      change BinOp.apply .add .W64 (a.eval E) (b.eval E) = _
      rw [e1, e2, add_ini]
    · cases h
  · rename_i a b
    unfold bzhiV at h
    split at h
    · rename_i h1 h2
      cases h
      have e1 : a.eval E = _ := atv_ok hl h1
      have e2 : (low .W8 (b.eval E)).toNat = 63 := atv_ok hl h2
      change BinOp.apply .bzhi .W64 (a.eval E) (b.eval E) = _
      rw [e1, bzhi_tick ht e2]
    · cases h
  · split at h
    · rename_i hn
      cases h
      subst hn
      exact merge63 _
    · cases h
  · exact atv_ok hl h

theorem regsOf_ok {S : SState} {d' : MachineData} (hm : Match E S d') (hl : RegsOk K t d E.regs l) (ht : t < entryClosed)
    {ld : Nat → Option AV} (hld : ∀ j v, ld j = some v → v.Ok K t d (E.load j 0 8)) :
    RegsOk K t d d'.regs.get64 (regsOf l ld S) := by
  intro x hx
  obtain ⟨r, -, hr⟩ := List.mem_filterMap.mp hx
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨s, hs, hv⟩ := Option.bind_eq_some_iff.mp hv
  change v.Ok K t d (d'.regs.get64 r)
  rw [hm.regs r s hs]
  unfold val at hv
  split at hv
  · split at hv
    · rename_i h0
      obtain ⟨rfl, rfl⟩ := h0
      exact hld _ _ hv
    · cases hv
  · exact ev_ok hl ht hv

end

/-- A value that speaks of no ticket holds for each. -/
theorem AV.Ok.free {K : Ctx} {t t' : Nat} {d d' : DataMem} {x : BitVec 64} {v : AV} (h : v.Ok K t d x) (hf : v.free = true) :
    v.Ok K t' d' x := by
  cases v <;> first | exact h | cases hf

theorem RegsOk.dropT {K : Ctx} {t t' : Nat} {d d' : DataMem} {R : Reg64 → BitVec 64} {l : List (Reg64 × AV)}
    (h : RegsOk K t d R l) : RegsOk K t' d' R (dropT l) := fun x hx ↦ by
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
  exact (h x h1).free h2

theorem RegsOk.dropE {K : Ctx} {t : Nat} {d d' : DataMem} {R : Reg64 → BitVec 64} {l : List (Reg64 × AV)}
    (h : RegsOk K t d R l) : RegsOk K t d' R (dropE l) := fun x hx ↦ by
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
  have h3 := h x h1
  have h4 : x.2 ≠ .exd := of_decide_eq_true h2
  generalize x.2 = v at h3 h4
  cases v <;> first | exact absurd rfl h4 | exact h3

/-! ## The memory of the wait -/

theorem inRange_add (a : BitVec 64) {i n : Nat} (hi : i < n) (hn : n ≤ 2 ^ 64) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [toNat_add_ofNat_sub a (by omega)]
  exact hi

theorem not_inRange_of_apart {a b q : BitVec 64} (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64) (h : Apart a 8 b 8)
    (hq : InRange b 8 q) : ¬ InRange a 8 q := by
  unfold InRange at hq ⊢
  unfold Apart at h
  rw [BitVec.toNat_sub] at hq ⊢
  have := q.isLt
  omega

namespace Ctx
variable {K : Ctx}

theorem toNat_off (hK : K.Ok) {o : Nat} (ho : o ≤ poolExited) : (K.p + BitVec.ofNat 64 o).toNat = K.p.toNat + o := by
  have := hK.nw
  have he : poolExited = 384 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The regions, by their index. -/
theorem region_cases {r n : Nat} {b : BitVec 64} (h : K.regions[r]? = some (b, n)) :
    n = 8 ∧ (r = 0 ∧ b = K.p + BitVec.ofNat 64 poolEntry ∨ r = 1 ∧ b = K.p + BitVec.ofNat 64 poolExited ∨
      ∃ j o, r = j + 2 ∧ K.offs[j]? = some o ∧ b = K.sp + BitVec.ofNat 64 o) := by
  match r with
  | 0 => cases h; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | 1 => cases h; exact ⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩
  | j + 2 =>
    have h' : (K.offs.map fun o ↦ (K.sp + BitVec.ofNat 64 o, 8))[j]? = some (b, n) := h
    rw [List.getElem?_map] at h'
    obtain ⟨o, ho, he⟩ := Option.map_eq_some_iff.mp h'
    cases he
    exact ⟨rfl, .inr (.inr ⟨j, o, rfl, ho, rfl⟩)⟩

/-- `exited` is apart from `entry`. -/
theorem exited_off {i : Nat} (hi : i < 8) :
    ¬ InRange (K.p + BitVec.ofNat 64 poolEntry) 8 (K.p + BitVec.ofNat 64 poolExited + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [add_ofNat_add, show poolExited + i = poolEntry + (128 + i) by unfold poolExited poolEntry; omega, ← add_ofNat_add,
    toNat_add_ofNat_sub _ (by omega)]
  omega

theorem slot_off (hK : K.Ok) {q : BitVec 64} (hq : K.Slot q) : ¬ InRange (K.p + BitVec.ofNat 64 poolEntry) 8 q := by
  obtain ⟨o, ho, hq⟩ := hq
  refine not_inRange_of_apart ?_ (hK.slotNw o ho) (hK.slotApart o ho) hq
  rw [toNat_off hK (by decide)]
  have := hK.nw
  have he : poolExited = 384 := rfl
  have he' : poolEntry = 256 := rfl
  omega

/-- The environment of an instruction is well formed. -/
theorem wf {d : MachineData} (hK : K.Ok) (hcnt : ∀ q, Counts K.p q → (d.dmem.get? q).isSome)
    (hsl : ∀ q, K.Slot q → d.dmem.get? q = K.m.dmem.get? q) : (K.env d).WFRo where
  noWrap r b n h := by
    obtain ⟨rfl, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨j, o, -, ho, rfl⟩⟩ := region_cases h
    · rw [toNat_off hK (by decide)]
      have := hK.nw
      have he : poolExited = 384 := rfl
      have he' : poolEntry = 256 := rfl
      omega
    · rw [toNat_off hK (Nat.le_refl _)]
      have := hK.nw
      omega
    · exact hK.slotNw o (List.mem_of_getElem? ho)
  mapped r b n h i hi := by
    obtain ⟨rfl, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨j, o, -, ho, rfl⟩⟩ := region_cases h
    · exact hcnt _ (.inl (inRange_add _ hi (by decide)))
    · exact hcnt _ (.inr (inRange_add _ hi (by decide)))
    · have hm := List.mem_of_getElem? ho
      change (d.dmem.get? _).isSome
      rw [hsl _ ⟨o, hm, inRange_add _ hi (by decide)⟩]
      exact hK.slotMap o hm i hi
  disjointOf r r' b b' n n' hro hne h h' := by
    have hr : r = 0 := by
      have hlt : r < K.offs.length + 2 := by
        have := (List.getElem?_eq_some_iff.mp h).1
        simpa [Ctx.env, Env.ofMachine, regions] using this
      have hro' : ¬ r ∈ List.range' 1 (K.offs.length + 1) := hro
      rw [List.mem_range'_1] at hro'
      omega
    subst hr
    obtain ⟨rfl, ⟨-, rfl⟩ | ⟨h1, -⟩ | ⟨j, o, h1, -, -⟩⟩ := region_cases h
    · obtain ⟨rfl, ⟨rfl, -⟩ | ⟨-, rfl⟩ | ⟨j, o, -, ho, rfl⟩⟩ := region_cases h'
      · exact absurd rfl hne
      · rw [toNat_off hK (by decide), toNat_off hK (Nat.le_refl _)]
        have he : poolExited = 384 := rfl
        have he' : poolEntry = 256 := rfl
        omega
      · exact hK.slotApart o (List.mem_of_getElem? ho)
    · cases h1
    · cases h1

theorem regionsOk (offs : List Nat) (g : Nat → BitVec 64) :
    RegionsOk (offs.map fun _ ↦ 8) (offs.map fun o ↦ (g o, 8)) := by
  induction offs with
  | nil => trivial
  | cons o offs ih => exact ⟨rfl, ih⟩

theorem base_slot (d : MachineData) {j o : Nat} (h : K.offs[j]? = some o) :
    (K.env d).base (j + 2) = K.sp + BitVec.ofNat 64 o := by
  have : K.regions[j + 2]? = some (K.sp + BitVec.ofNat 64 o, 8) := by
    change (K.offs.map fun o ↦ (K.sp + BitVec.ofNat 64 o, 8))[j]? = _
    rw [List.getElem?_map, h]
    rfl
  change ((K.regions[j + 2]?).map (·.1)).getD 0 = _
  rw [this]
  rfl

theorem add_eval (x : BitVec 64) (o : Nat) :
    BinOp.apply .add .W64 x (BitVec.ofNat 64 o) = x + BitVec.ofNat 64 o := by
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq]

/-- The checker's first state describes each machine state with the pool and RSP in place. -/
theorem match0 [Kraken.Labels] {d : MachineData} (hp : d.regs.get64 K.pR = K.p) (hsp : d.regs.get64 .rsp = K.sp) :
    Match (K.env d) (S0 K.pR K.offs) d :=
  match_ofMachine_ro (ro := List.range' 1 (K.offs.length + 1)) ⟨rfl, rfl, regionsOk K.offs _⟩ trivial trivial trivial
    (Cfg.allOf_of_forall fun x hx ↦ by
      have h0 : BitVec.ofInt 64 0 = 0#64 := rfl
      rcases List.mem_cons.mp hx with rfl | hx
      · change BinOp.apply .add .W64 (d.regs.get64 K.pR) (BitVec.ofNat 64 poolEntry) = _ + BitVec.ofInt 64 0
        rw [add_eval, hp, h0, BitVec.add_zero]
        rfl
      · rcases List.mem_cons.mp hx with rfl | hx
        · change BinOp.apply .add .W64 (d.regs.get64 K.pR) (BitVec.ofNat 64 poolExited) = _ + BitVec.ofInt 64 0
          rw [add_eval, hp, h0, BitVec.add_zero]
          rfl
        · obtain ⟨⟨o, j⟩, hoj, rfl⟩ := List.mem_map.mp hx
          have hj := List.mem_zipIdx_iff_getElem?.mp hoj
          change BinOp.apply .add .W64 (d.regs.get64 .rsp) (BitVec.ofNat 64 o) = (K.env d).base (j + 2) + BitVec.ofInt 64 0
          rw [add_eval, hsp, h0, BitVec.add_zero, base_slot d hj])

theorem rd_sub {d : MachineData} {q : BitVec 64} (h : (K.env d).Rd q) : Counts K.p q ∨ K.Slot q := by
  obtain ⟨r, b, n, hr, i, hi, rfl⟩ := h
  obtain ⟨rfl, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨j, o, -, ho, rfl⟩⟩ := region_cases hr
  · exact .inl (.inl (inRange_add _ hi (by decide)))
  · exact .inl (.inr (inRange_add _ hi (by decide)))
  · exact .inr ⟨o, List.mem_of_getElem? ho, inRange_add _ hi (by decide)⟩

theorem wr_sub {d : MachineData} {q : BitVec 64} (h : (K.env d).Wr q) :
    InRange (K.p + BitVec.ofNat 64 poolEntry) 8 q := by
  obtain ⟨r, b, n, hr, hro, i, hi, rfl⟩ := h
  have hlt : r < K.offs.length + 2 := by
    have := (List.getElem?_eq_some_iff.mp hr).1
    simpa [Ctx.env, Env.ofMachine, regions] using this
  have hro' : ¬ r ∈ List.range' 1 (K.offs.length + 1) := hro
  rw [List.mem_range'_1] at hro'
  obtain ⟨rfl, ⟨-, rfl⟩ | ⟨h1, -⟩ | ⟨j, o, h1, -, -⟩⟩ := region_cases hr
  · exact inRange_add _ hi (by decide)
  · omega
  · omega

/-- The environment of an instruction that uses the slots only. -/
def envS (K : Ctx) (d : MachineData) : Env :=
  { Env.ofMachine d (K.offs.map fun o ↦ (K.sp + BitVec.ofNat 64 o, 8)) with roRegions := List.range' 0 K.offs.length }

theorem regionS {d : MachineData} {r n : Nat} {b : BitVec 64} (h : (K.envS d).regions[r]? = some (b, n)) :
    r ∈ (K.envS d).roRegions ∧ n = 8 ∧ ∃ o, K.offs[r]? = some o ∧ b = K.sp + BitVec.ofNat 64 o := by
  have h' : (K.offs.map fun o ↦ (K.sp + BitVec.ofNat 64 o, 8))[r]? = some (b, n) := h
  rw [List.getElem?_map] at h'
  obtain ⟨o, ho, he⟩ := Option.map_eq_some_iff.mp h'
  cases he
  refine ⟨?_, rfl, o, ho, rfl⟩
  change r ∈ List.range' 0 K.offs.length
  rw [List.mem_range'_1]
  have := (List.getElem?_eq_some_iff.mp ho).1
  omega

theorem wfS {d : MachineData} (hK : K.Ok) (hsl : ∀ q, K.Slot q → d.dmem.get? q = K.m.dmem.get? q) : (K.envS d).WFRo where
  noWrap r b n h := by
    obtain ⟨-, rfl, o, ho, rfl⟩ := regionS h
    exact hK.slotNw o (List.mem_of_getElem? ho)
  mapped r b n h i hi := by
    obtain ⟨-, rfl, o, ho, rfl⟩ := regionS h
    have hm := List.mem_of_getElem? ho
    change (d.dmem.get? _).isSome
    rw [hsl _ ⟨o, hm, inRange_add _ hi (by decide)⟩]
    exact hK.slotMap o hm i hi
  disjointOf r r' b b' n n' hro _ h _ := absurd (regionS h).1 hro

theorem matchS [Kraken.Labels] {d : MachineData} (hsp : d.regs.get64 .rsp = K.sp) : Match (K.envS d) (Ss K.offs) d :=
  match_ofMachine_ro (ro := List.range' 0 K.offs.length) (regionsOk K.offs _) trivial trivial trivial
    (Cfg.allOf_of_forall fun x hx ↦ by
      have h0 : BitVec.ofInt 64 0 = 0#64 := rfl
      obtain ⟨⟨o, j⟩, hoj, rfl⟩ := List.mem_map.mp hx
      have hj := List.mem_zipIdx_iff_getElem?.mp hoj
      have hb : (K.envS d).base j = K.sp + BitVec.ofNat 64 o := by
        have : (K.offs.map fun o ↦ (K.sp + BitVec.ofNat 64 o, 8))[j]? = some (K.sp + BitVec.ofNat 64 o, 8) := by
          rw [List.getElem?_map, hj]
          rfl
        change (((K.offs.map fun o ↦ (K.sp + BitVec.ofNat 64 o, 8))[j]?).map (·.1)).getD 0 = _
        rw [this]
        rfl
      change BinOp.apply .add .W64 (d.regs.get64 .rsp) (BitVec.ofNat 64 o) = (K.envS d).base j + BitVec.ofInt 64 0
      rw [add_eval, hsp, h0, BitVec.add_zero, hb])

theorem rdS_sub {d : MachineData} {q : BitVec 64} (h : (K.envS d).Rd q) : K.Slot q := by
  obtain ⟨r, b, n, hr, i, hi, rfl⟩ := h
  obtain ⟨-, rfl, o, ho, rfl⟩ := regionS hr
  exact ⟨o, List.mem_of_getElem? ho, inRange_add _ hi (by decide)⟩

theorem wrS_sub {d : MachineData} {q : BitVec 64} (h : (K.envS d).Wr q) : False := by
  obtain ⟨r, b, n, hr, hro, -⟩ := h
  exact hro (regionS hr).1

/-- The site without its slots. -/
def bare (K : Ctx) : Ctx := { K with offs := [] }

theorem Ok.bare (hK : K.Ok) : K.bare.Ok where
  pool := hK.pool
  pne := hK.pne
  nw := hK.nw
  slotNw := fun _ ho ↦ absurd ho List.not_mem_nil
  slotMap := fun _ ho ↦ absurd ho List.not_mem_nil
  slotApart := fun _ ho ↦ absurd ho List.not_mem_nil

theorem not_slot_bare {q : BitVec 64} : ¬ K.bare.Slot q := fun ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil

end Ctx

/-! ## One instruction -/

/-- What an instruction of the wait does to the counts: `entry` stays or is closed, `exited` stays. -/
def Eff (p : BitVec 64) (d d' : DataMem) : Prop :=
  (∀ v, WordAt d (p + BitVec.ofNat 64 poolEntry) 8 v → WordAt d' (p + BitVec.ofNat 64 poolEntry) 8 v ∨
    v < entryClosed ∧ WordAt d' (p + BitVec.ofNat 64 poolEntry) 8 (entryClosed + v)) ∧
  ∀ j, WordAt d (p + BitVec.ofNat 64 poolExited) 8 j → WordAt d' (p + BitVec.ofNat 64 poolExited) 8 j

theorem Eff.of_eq {p : BitVec 64} {d d' : DataMem} (h : d' = d) : Eff p d d' := by
  subst h
  exact ⟨fun _ h ↦ .inl h, fun _ h ↦ h⟩

theorem Eff.allLeft {p : BitVec 64} {d d' : DataMem} (h : Eff p d d') (ha : AllLeft p d) : AllLeft p d' := by
  obtain ⟨j, hj, hx, he | he⟩ := ha
  · rcases h.1 _ he with h' | ⟨-, h'⟩
    · exact ⟨j, hj, h.2 _ hx, .inl h'⟩
    · exact ⟨j, hj, h.2 _ hx, .inr h'⟩
  · rcases h.1 _ he with h' | ⟨h', -⟩
    · exact ⟨j, hj, h.2 _ hx, .inr h'⟩
    · exact absurd h' (Nat.not_lt.mpr (Nat.le_add_right _ _))

/-- What the next state is, from `d`. -/
def Next [Host] (K : Ctx) (k : Nat) (outs : List (Nat × AS)) (d : DataMem) (st : MachineState) : Prop :=
  (∃ x ∈ outs, st.pc = Host.addrOf (k + x.1) ∧ ∃ t, Sat K t x.2 st.data) ∧ Eff K.p d st.data.dmem

theorem forks_true {z : Fl} {u v : Nat × AS} {p : BitVec 64} {t : Nat} {d : DataMem} (h : z.Ok p t d true) : u ∈ forks z u v := by
  cases z <;> simp [forks]
  exact absurd h (by simp [Fl.Ok])

theorem forks_false {z : Fl} {u v : Nat × AS} {p : BitVec 64} {t : Nat} {d : DataMem} (h : z.Ok p t d false) : v ∈ forks z u v := by
  cases z <;> simp [forks]
  exact absurd h (by simp [Fl.Ok])

section
variable [Host] {K : Ctx} {f : List Directive} {k t i : Nat} {a : AS}

omit [Host] in
theorem Sat.setZ {d : MachineData} (h : Sat K t a d) (hz : d.status.zf = true) : Sat K t a.setZ d where
  lt := h.lt
  ph := by
    unfold AS.setZ
    dsimp only
    split
    · rename_i he
      have := h.zf
      rw [he, hz] at this
      exact this rfl
    · exact h.ph
  zf := hz
  regs := h.regs
  slots := h.slots
  cnt := h.cnt
  df := h.df

omit [Host] in
theorem Sat.clrZ {d : MachineData} (h : Sat K t a d) (hz : d.status.zf = false) : Sat K t a.clrZ d :=
  { h with zf := hz }

theorem br_ok {tl : Nat} {c : SBool} {outs : List (Nat × AS)} {E : Env} {st : MachineState} (h : br a i tl c = some outs)
    (hs : Sat K t a st.data) (hz : st.data.status.zf = E.flags.zf)
    (hpc : st.pc = if c.eval E then Host.addrOf (k + tl) else Host.addrOf (k + (i + 1))) :
    ∃ x ∈ outs, st.pc = Host.addrOf (k + x.1) ∧ ∃ t, Sat K t x.2 st.data := by
  have hzf := hs.zf
  unfold br at h
  split at h
  · cases h
    change st.pc = if E.flags.zf = true then _ else _ at hpc
    rw [← hz] at hpc
    cases hb : st.data.status.zf with
    | true => rw [hb] at hpc hzf; exact ⟨_, forks_true hzf, hpc, t, hs.setZ hb⟩
    | false => rw [hb] at hpc hzf; exact ⟨_, forks_false hzf, hpc, t, hs.clrZ hb⟩
  · cases h
    change st.pc = if (!E.flags.zf) = true then _ else _ at hpc
    rw [← hz] at hpc
    cases hb : st.data.status.zf with
    | true => rw [hb] at hpc hzf; exact ⟨_, forks_true hzf, hpc, t, hs.setZ hb⟩
    | false => rw [hb] at hpc hzf; exact ⟨_, forks_false hzf, hpc, t, hs.clrZ hb⟩
  · cases h

omit [Host] in
theorem isLbl_iff {l : Label} {d : Directive} (h : isLbl l d = true) : d = .label l := by
  unfold isLbl at h
  split at h
  · rw [of_decide_eq_true h]
  · cases h

theorem Frag.findLabel (hf : Frag f k) {l : Label} {tl : Nat} (h : f.findIdx? (isLbl l) = some tl) :
    Kraken.Labels.label! l = Host.addrOf (k + tl) := by
  obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  exact hf.label _ _ (by rw [List.getElem?_eq_getElem hlt, isLbl_iff hp])

omit [Host] in
/-- `exited`'s word when `entry` is closed at the ticket. -/
theorem ldOf_ok {d : MachineData} (hs : Sat K t a d) (j : Nat) (v : AV)
    (h : ldOf a.ph K.offs.length j = some v) : v.Ok K t d.dmem ((K.env d).load j 0 8) := by
  rw [load_eq]
  match j with
  | 0 => cases h
  | 1 =>
    have hmap : Mapped d.dmem (K.p + BitVec.ofNat 64 poolExited) 8 := fun i hi ↦
      hs.cnt _ (.inr (inRange_add _ hi (by decide)))
    have hph := hs.ph
    change (match a.ph with
      | .waited => some AV.tick
      | .closed => some .exd
      | _ => none) = some v at h
    split at h
    · rename_i he
      rw [he] at hph
      cases h
      change BitVec.ofNat 64 (wordOf d.dmem (K.p + BitVec.ofNat 64 poolExited) 8) = _
      rw [hph.2.2]
    · rename_i he
      rw [he] at hph
      cases h
      intro hx
      have hx' : BitVec.ofNat 64 (wordOf d.dmem (K.p + BitVec.ofNat 64 poolExited) 8) = BitVec.ofNat 64 t := hx
      have hlt : t < 2 ^ 63 := hs.lt
      exact ⟨hph, hmap, ofNat_inj (wordOf_lt_pow _ _ 8) (by omega) hx'⟩
    · cases h
  | j + 2 =>
    change (if j < K.offs.length then some (AV.slot j) else none) = some v at h
    split at h
    · rename_i hj
      cases h
      have ho : K.offs[j]? = some K.offs[j] := List.getElem?_eq_getElem hj
      refine ⟨_, ho, ?_⟩
      rw [Ctx.base_slot d ho]
      congr 1
      exact wordOf_congr fun i hi ↦ hs.slots _ ⟨_, List.getElem_mem hj, inRange_add _ hi (by decide)⟩
    · cases h

omit [Host] in
/-- `entry`'s word is the new ticket. -/
theorem ldTick_ok {d : MachineData} {d' : DataMem} {e : Nat} (he : WordAt d.dmem (K.p + BitVec.ofNat 64 poolEntry) 8 e) (j : Nat) (v : AV)
    (h : ldTick j = some v) : v.Ok K e d' ((K.env d).load j 0 8) := by
  rw [load_eq]
  match j with
  | 0 =>
    cases h
    change BitVec.ofNat 64 (wordOf d.dmem (K.p + BitVec.ofNat 64 poolEntry) 8) = _
    rw [he.2]
  | _ + 1 => cases h

omit [Host] in
/-- With all workers gone, an open `entry` is the count of those that left. -/
theorem allLeft_open {p : BitVec 64} {d : DataMem} {e : Nat} (ha : AllLeft p d) (h : WordAt d (p + BitVec.ofNat 64 poolEntry) 8 e)
    (he : e < entryClosed) : WordAt d (p + BitVec.ofNat 64 poolExited) 8 e := by
  obtain ⟨j, -, hx, h' | h'⟩ := ha
  · rwa [WordAt.eq_of h h']
  · have := WordAt.eq_of h h'
    omega

omit [Host] in
/-- With all workers gone, a closed `entry` is the count of those that left. -/
theorem allLeft_closed {p : BitVec 64} {d : DataMem} {e : Nat} (ha : AllLeft p d)
    (h : WordAt d (p + BitVec.ofNat 64 poolEntry) 8 (entryClosed + e)) : WordAt d (p + BitVec.ofNat 64 poolExited) 8 e := by
  obtain ⟨j, hj, hx, h' | h'⟩ := ha
  · have := WordAt.eq_of h h'
    omega
  · have := WordAt.eq_of h h'
    rwa [show e = j by omega]

omit [Host] in
/-- `entry` in the two open phases. -/
theorem open_entry {d : DataMem} {p : BitVec 64} (ht : t < entryClosed) (h : a.ph.Ok p t d) (ho : a.ph = .opened ∨ a.ph = .openCur) :
    ∃ e < entryClosed, WordAt d (p + BitVec.ofNat 64 poolEntry) 8 e ∧ (a.ph = .openCur → e = t) := by
  rcases ho with ho | ho <;> rw [ho] at h ⊢
  · obtain ⟨e, he, hw⟩ := h
    exact ⟨e, he, hw, nofun⟩
  · exact ⟨t, ht, h, fun _ ↦ rfl⟩

omit [Host] in
theorem cur_ok {al : Bool} {p : BitVec 64} {d : DataMem} {e : Nat} (he : e < entryClosed)
    (hw : WordAt d (p + BitVec.ofNat 64 poolEntry) 8 e) : (cur al).Ok p e d := by
  cases al
  · exact ⟨e, he, hw⟩
  · exact hw

/-- **An instruction without a write.** -/
theorem plain_ok {al : Bool} (hf : Frag f k) (hK : K.Ok) {d : MachineData} (hs : Sat K t a d) {S : SState} {x : Exit}
    {outs : List (Nat × AS)} (h : plain al K.offs.length f i a S x = some outs) {st : MachineState}
    (hm : Match (K.env d) S st.data) (hpc : PcOk (K.env d) x (Host.addrOf (k + (i + 1))) st) : Next K k outs d.dmem st := by
  have hwf := Ctx.wf hK hs.cnt hs.slots
  have hdf : st.data.df = false := hm.df.trans hs.df
  unfold plain at h
  split at h
  · -- it falls through
    split at h
    · cases h
    rename_i hmem
    have hd : st.data.dmem = d.dmem := hm.dmem_eq_ro hwf (Decidable.not_not.mp hmem)
    have hslots : ∀ q, K.Slot q → st.data.dmem.get? q = K.m.dmem.get? q := by rw [hd]; exact hs.slots
    have hcnt : ∀ q, Counts K.p q → (st.data.dmem.get? q).isSome := by rw [hd]; exact hs.cnt
    split at h
    · split at h
      · rename_i ho
        cases h
        obtain ⟨e, he, hw, -⟩ := open_entry hs.lt hs.ph ho
        refine ⟨⟨_, List.mem_singleton_self _, hpc, e, he, ?_, trivial, ?_, hslots, hcnt, hdf⟩, .of_eq hd⟩
        · rw [hd]; exact cur_ok he hw
        · exact regsOf_ok hm (RegsOk.dropT hs.regs) he (ldTick_ok hw)
      · cases h
    · cases h
      refine ⟨⟨_, List.mem_singleton_self _, hpc, t, hs.lt, ?_, ?_, ?_, hslots, hcnt, hdf⟩, .of_eq hd⟩
      · rw [hd]; exact hs.ph
      · rw [hd]
        have hz := hm.flags.2.1
        change (zfOf a S.flags.zf).Ok K.p t d.dmem st.data.status.zf
        unfold zfOf
        split
        · rename_i he
          rw [hz _ he]
          exact hs.zf
        · rename_i x y he
          have hr : RegsOk K t d.dmem (K.env d).regs a.regs := hs.regs
          split
          · rename_i h1 h2
            intro hb
            rw [hz _ he] at hb
            have hb' : (low .W64 (x.eval (K.env d)) == low .W64 (y.eval (K.env d))) = true := hb
            rw [beq_iff_eq] at hb'
            simp only [low, Width.bits, BitVec.setWidth_eq] at hb'
            have e1 : x.eval (K.env d) = BitVec.ofNat 64 t → Waited K.p t d.dmem := atv_ok hr h1
            have e2 : y.eval (K.env d) = BitVec.ofNat 64 t := atv_ok hr h2
            exact e1 (hb'.trans e2)
          · rename_i h1 h2
            change st.data.status.zf = true
            rw [hz _ he]
            have e1 : x.eval (K.env d) = BitVec.ofNat 64 t := atv_ok hr h1
            have e2 : y.eval (K.env d) = BitVec.ofNat 64 t := atv_ok hr h2
            change (low .W64 (x.eval (K.env d)) == low .W64 (y.eval (K.env d))) = true
            rw [e1, e2, beq_self_eq_true]
          · trivial
        · trivial
      · rw [hd]; exact regsOf_ok hm hs.regs hs.lt (ldOf_ok hs)
  · -- a branch
    rename_i c l
    split at h
    · cases h
    rename_i hcond
    obtain ⟨hmem, hzf⟩ := not_or.mp hcond
    have hd : st.data.dmem = d.dmem := hm.dmem_eq_ro hwf (Decidable.not_not.mp hmem)
    have hz : st.data.status.zf = (K.env d).flags.zf := hm.flags.2.1 _ (Decidable.not_not.mp hzf)
    split at h
    · rename_i tl htl
      have hpc' : st.pc = if c.eval (K.env d) then Kraken.Labels.label! l else Host.addrOf (k + (i + 1)) := hpc
      rw [hf.findLabel htl] at hpc'
      refine ⟨br_ok (t := t) h ⟨hs.lt, ?_, ?_, ?_, ?_, ?_, hdf⟩ hz hpc', .of_eq hd⟩
      · rw [hd]; exact hs.ph
      · rw [hd, hz]; exact hs.zf
      · rw [hd]; exact regsOf_ok hm hs.regs hs.lt (ldOf_ok hs)
      · rw [hd]; exact hs.slots
      · rw [hd]; exact hs.cnt
    · cases h
  · cases h

/-- **The `lock cmpxchg`**: it closes `entry` at the ticket, or reads a new one. -/
theorem cas_ok {al : Bool} (hK : K.Ok) {d : MachineData} (hs : Sat K t a d) (hal : al = true → AllLeft K.p d.dmem) {St Sf : SState}
    {c : SBool} {outs : List (Nat × AS)} (h : cas al i a St Sf c = some outs) {st : MachineState}
    (hm : (Match (K.env d) St st.data ∧ c.eval (K.env d) = true) ∨ (Match (K.env d) Sf st.data ∧ c.eval (K.env d) = false))
    (hpc : st.pc = Host.addrOf (k + (i + 1))) : Next K k outs d.dmem st := by
  have hwf := Ctx.wf hK hs.cnt hs.slots
  have hlt : t < 2 ^ 63 := hs.lt
  unfold cas at h
  split at h
  · rename_i hc
    obtain ⟨rfl, hrax, hSf, hSt, hzt, hzf⟩ := hc
    have ho : a.ph = .opened ∨ a.ph = .openCur := by
      split at h
      · rename_i e; exact .inl e
      · rename_i e; exact .inr e
      · cases h
    obtain ⟨e, he, hw, het⟩ := open_entry hs.lt hs.ph ho
    have he63 : e < 2 ^ 63 := he
    have hrt : d.regs.get64 .rax = BitVec.ofNat 64 t := hs.regs _ (getR_mem hrax)
    have hld : (K.env d).load 0 0 8 = BitVec.ofNat 64 e := by
      rw [load_eq]
      change BitVec.ofNat 64 (wordOf d.dmem (K.p + BitVec.ofNat 64 poolEntry) 8) = _
      rw [hw.2]
    have hce : SBool.eval (K.env d) (.cmp .eq .W64 (.reg .rax) (.load 0 0 8)) = decide (t = e) := by
      change (low .W64 (d.regs.get64 .rax) == low .W64 ((K.env d).load 0 0 8)) = _
      rw [hrt, hld]
      simp only [low, Width.bits, BitVec.setWidth_eq]
      by_cases hte : t = e
      · subst hte; simp
      · rw [decide_eq_false hte, beq_eq_false_iff_ne]
        exact fun h' ↦ hte (ofNat_inj (by omega) (by omega) h')
    rcases hm with ⟨hm, hev⟩ | ⟨hm, hev⟩
    · -- `entry` is closed
      have hte : t = e := by rw [hce] at hev; exact of_decide_eq_true hev
      subst hte
      have hdf : st.data.df = false := hm.df.trans hs.df
      obtain ⟨w, hwe⟩ : ∃ w, St.mem = [w] := by
        unfold closes at hSt
        split at hSt
        · exact ⟨_, by assumption⟩
        · cases hSt
      rw [hwe] at hSt
      obtain ⟨h0r, h0o, h0n, h0v⟩ := of_decide_eq_true hSt
      have hv : w.v.eval (K.env d) = BitVec.ofNat 64 (entryClosed + t) := ev_ok (show RegsOk K t d.dmem (K.env d).regs a.regs from hs.regs) hs.lt h0v
      have hsame : ∀ q, ¬ InRange (K.p + BitVec.ofNat 64 poolEntry) 8 q → st.data.dmem.get? q = d.dmem.get? q := by
        intro q hq
        refine hm.get?_mem0_ro hwf fun ⟨w', hw', b, sz, hb, h1, h2⟩ ↦ hq ?_
        rw [hwe, List.mem_singleton] at hw'
        subst hw'
        rw [h0r] at hb
        cases hb
        rw [h0o] at h1 h2
        rw [h0n] at h2
        unfold InRange
        rw [BitVec.toNat_sub]
        have := q.isLt
        omega
      have hent : WordAt st.data.dmem (K.p + BitVec.ofNat 64 poolEntry) 8 (entryClosed + t) := by
        have hcl : entryClosed = 2 ^ 63 := rfl
        refine wordAt_of_digits (by rw [hcl]; omega) fun i hi ↦ ?_
        rw [hm.mem 0 _ 8 rfl i hi, hwe]
        unfold memByte findWrite
        rw [ite_eq_left ⟨h0r, by omega, by omega⟩]
        change some (byteOf (w.v.eval (K.env d)) (i - w.off)) = _
        rw [hv, h0o, Nat.sub_zero, byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hcl]; omega), Nat.pow_mul]
      have hex : ∀ j, WordAt d.dmem (K.p + BitVec.ofNat 64 poolExited) 8 j → WordAt st.data.dmem (K.p + BitVec.ofNat 64 poolExited) 8 j :=
        fun j hj ↦ WordAt.of_agree hj fun i hi ↦ hsame _ (Ctx.exited_off hi)
      have heff : Eff K.p d.dmem st.data.dmem :=
        ⟨fun v hv ↦ .inr ⟨WordAt.eq_of hw hv ▸ hs.lt, WordAt.eq_of hw hv ▸ hent⟩, hex⟩
      have hsat : Sat K t ⟨clo al, .tt, regsOf (dropE a.regs) (fun _ ↦ none) St⟩ st.data := by
        refine ⟨hs.lt, ?_, hm.flags.2.1 _ hzt, regsOf_ok hm (RegsOk.dropE hs.regs) hs.lt nofun, fun q hq ↦ ?_, fun q hq ↦ ?_, hdf⟩
        · cases al
          · exact hent
          · exact ⟨hent, hex _ (allLeft_open (hal rfl) hw hs.lt)⟩
        · rw [hsame q (Ctx.slot_off hK hq)]; exact hs.slots q hq
        · exact hm.kept_ro hwf q (hs.cnt q hq)
      refine ⟨?_, heff⟩
      dsimp only at h
      split at h
      · cases h
        exact ⟨_, List.mem_cons_self, hpc, t, hsat⟩
      · cases h
        exact ⟨_, List.mem_cons_self, hpc, t, hsat⟩
      · cases h
    · -- another worker joined: a new ticket
      have hte : t ≠ e := by rw [hce] at hev; exact of_decide_eq_false hev
      have hd : st.data.dmem = d.dmem := hm.dmem_eq_ro hwf hSf
      have hdf : st.data.df = false := hm.df.trans hs.df
      refine ⟨?_, .of_eq hd⟩
      dsimp only at h
      split at h
      · cases h
        refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), hpc, e, he, ?_, hm.flags.2.1 _ hzf,
          regsOf_ok hm (RegsOk.dropT hs.regs) he (ldTick_ok hw), ?_, ?_, hdf⟩
        · rw [hd]; exact cur_ok he hw
        · rw [hd]; exact hs.slots
        · rw [hd]; exact hs.cnt
      · rename_i ho'
        exact absurd (het ho').symm hte
      · cases h
  · cases h

/-! ## One directive -/

omit [Host] in
theorem allAcc_imp {Rd Wr : BitVec 64 → Prop} {P Q : MachineState → Prop} (h : ∀ s, P s → Q s) {e : Effects} :
    e.AllAcc Rd Wr P → e.AllAcc Rd Wr Q := by
  induction e with
  | done s => exact h s
  | undefined _ ih => exact fun hp v ↦ ih v (hp v)
  | require_read_access _ _ ih => exact fun hp ↦ ⟨hp.1, ih () hp.2⟩
  | require_write_access _ _ ih => exact fun hp ↦ ⟨hp.1, ih () hp.2⟩
  | require_exec_access _ _ ih => exact ih ()
  | _ => exact id

/-- The bytes that the wait reads. -/
abbrev Rd (K : Ctx) (q : BitVec 64) : Prop := Counts K.p q ∨ K.Slot q

/-- The bytes that the wait writes. -/
abbrev Wr (K : Ctx) (q : BitVec 64) : Prop := InRange (K.p + BitVec.ofNat 64 poolEntry) 8 q

/-- An instruction that the executor steps, its accesses in the environment's regions. -/
theorem instr_ok {E : Env} {ins : Instr} {S S' : SState} {x : Exit} {m : MachineData} (p : Std.Rco Int64) (hwf : E.WFRo)
    (hm : Match E S m) (h : stepD (.instr ins) S = some (S', x)) (hret : ∀ l, x ≠ .call l) :
    (Directive.interp (.instr ins) m p (fun s' ↦ .done ⟨s', p.upper⟩) (fun a s' ↦ .done ⟨s', a⟩)).AllEnv E
      (fun st ↦ Match E S' st.data ∧ PcOk E x p.upper st) := by
  cases ins with
  | regular aw w op =>
    cases aw with
    | W64 => exact stepOp_ok op S S' x m p hwf hm h fun l hl ↦ absurd hl (hret l)
    | _ => cases h
  | avx aw w op =>
    cases aw with
    | W64 => exact stepAvx_ok op S S' x m p hwf hm h
    | _ => cases h

/-- A `lock cmpxchg`, its accesses in the environment's regions. -/
theorem cmpxchg_ok {E : Env} {ins : Instr} {S St Sf : SState} {c : SBool} {m : MachineData} (p : Std.Rco Int64) (hwf : E.WFRo)
    (hm : Match E S m) (h : stepCmpxchg (.instr ins) S = some (St, Sf, c)) :
    (Directive.interp (.instr ins) m p (fun s' ↦ .done ⟨s', p.upper⟩) (fun a s' ↦ .done ⟨s', a⟩)).AllEnv E
      (fun st ↦ ((Match E St st.data ∧ c.eval E = true) ∨ (Match E Sf st.data ∧ c.eval E = false)) ∧ st.pc = p.upper) := by
  cases ins with
  | regular aw w op =>
    cases aw with
    | W64 =>
      cases op with
      | lock o a =>
        cases o with
        | cmpxchg src => exact ok_lockCmpxchgFork p hwf hm h
        | _ => cases h
      | _ => cases h
    | _ => cases h
  | avx _ _ _ => cases h

omit [Host] in
theorem plain_ne_call {al : Bool} {n : Nat} {S : SState} {x : Exit} {outs : List (Nat × AS)} (h : plain al n f i a S x = some outs)
    (l : Label) : x ≠ .call l := by
  rintro rfl
  cases h

/-- **The checker's directive is the machine's.** -/
theorem succ_ok {al : Bool} (hf : Frag f k) (hK : K.Ok) {x : Nat × AS} {outs : List (Nat × AS)}
    (h : succ al K.pR K.offs f x = some outs) {d : MachineData} (hs : Sat K t x.2 d) (hal : al = true → AllLeft K.p d.dmem) :
    ∃ dir, f[x.1]? = some dir ∧
      (dir.interp d ⟨Host.addrOf (k + x.1), Host.addrOf (k + x.1 + 1)⟩ (fun s' ↦ .done ⟨s', Host.addrOf (k + x.1 + 1)⟩)
        (fun a s' ↦ .done ⟨s', a⟩)).AllAcc (Rd K) (Wr K) (Next K k outs d.dmem) := by
  unfold succ at h
  split at h
  · rename_i hr
    have hp : d.regs.get64 K.pR = K.p := by
      have h1 : d.regs.get64 K.pR = K.ini K.pR + BitVec.ofNat 64 0 := hs.regs _ (getR_mem hr.1)
      rw [h1, BitVec.add_zero, Ctx.ini, ite_eq_right hK.pne, hK.pool]
    have hsp : d.regs.get64 .rsp = K.sp := by
      have h1 : d.regs.get64 .rsp = K.ini .rsp + BitVec.ofNat 64 0 := hs.regs _ (getR_mem hr.2)
      rw [h1, BitVec.add_zero, Ctx.ini, ite_eq_left rfl]
    have hm := Ctx.match0 (K := K) hp hsp
    have hwf := Ctx.wf hK hs.cnt hs.slots
    have hnext : Next K k [(x.1 + 1, x.2)] d.dmem ⟨d, Host.addrOf (k + x.1 + 1)⟩ :=
      ⟨⟨_, List.mem_singleton_self _, rfl, t, hs⟩, .of_eq rfl⟩
    split at h
    · rename_i hd
      cases h
      exact ⟨_, hd, hnext⟩
    · rename_i hd
      split at h
      · rename_i hpad
        cases h
        subst hpad
        refine ⟨_, hd, ?_⟩
        simp only [Directive.interp]
        split
        · exact hnext
        · split
          · exact hnext
          · exact hnext
      · cases h
    · rename_i ins hd
      refine ⟨_, hd, ?_⟩
      split at h
      · rename_i S e hst
        exact ((instr_ok ⟨_, _⟩ hwf hm hst (plain_ne_call h)).mono (fun _ ↦ Ctx.rd_sub) fun _ ↦ Ctx.wr_sub) |> allAcc_imp
          fun st hst' ↦ plain_ok hf hK hs h hst'.1 hst'.2
      · split at h
        · rename_i hst
          exact ((cmpxchg_ok ⟨_, _⟩ hwf hm hst).mono (fun _ ↦ Ctx.rd_sub) fun _ ↦ Ctx.wr_sub) |> allAcc_imp
            fun st hst' ↦ cas_ok hK hs hal h hst'.1 hst'.2
        · cases h
    · cases h
  · cases h

/-- **A directive is one machine step, or nothing** (a label, an empty alignment). -/
theorem run1 {n : Nat} {dir : Directive} (hd : Host.prog[n]? = some dir) {R W : BitVec 64 → Prop} {post : MachineState → Prop}
    {s : MachineData} (h : (dir.interp s ⟨Host.addrOf n, Host.addrOf (n + 1)⟩ (fun s' ↦ .done ⟨s', Host.addrOf (n + 1)⟩)
      (fun a s' ↦ .done ⟨s', a⟩)).AllAcc R W post) :
    (Host.layout.size n = 0 ∧ Host.addrOf (n + 1) = Host.addrOf n ∧ post ⟨s, Host.addrOf n⟩) ∨
      step1Acc R W Host.exe ⟨s, Host.addrOf n⟩ post := by
  have hsucc := Host.addrOf_succ hd
  match hsize : Host.layout.size n with
  | 0 =>
    have haddr : Host.addrOf (n + 1) = Host.addrOf n := by simpa [hsize] using hsucc
    refine .inl ⟨rfl, haddr, ?_⟩
    simpa [haddr, inert_of_size_zero hd hsize _ ⟨_, _⟩ rfl, Kraken.Effects.AllAcc] using h
  | _ + 1 =>
    refine .inr ?_
    unfold step1Acc Executable.step
    dsimp only
    rw [show Host.exe = Host.prog.toExecutable from rfl,
      Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog)
        (Host.directivesAtAddress_addrOf hd (by grind only))]
    simp only [Directives.interp, hsucc, hsize] at h ⊢
    exact h

omit [Host] in
/-- A directive that is no instruction leaves the state as it is. -/
theorem succ_inert {al : Bool} {pR : Reg64} {offs : List Nat} {x : Nat × AS} {outs : List (Nat × AS)}
    (h : succ al pR offs f x = some outs) (hi : isInstr f[x.1]? = false) : outs = [(x.1 + 1, x.2)] := by
  unfold succ at h
  split at h
  · split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h
    · rename_i hd
      rw [hd] at hi
      cases hi
    · cases h
  · cases h

theorem not_instr_of_size {n i : Nat} (hf : Frag f k) (hn : n = k + i) (h0 : Host.layout.size n = 0) : isInstr f[i]? = false := by
  unfold isInstr
  split
  · rename_i hd
    have := instr_size_pos (hf.get _ _ hd)
    rw [← hn] at this
    omega
  · rfl

/-! ## What an instruction uses -/

omit [Host] in
/-- An effect keeps its outcomes under any bound on its accesses that it meets. -/
theorem allAcc_other {R₁ W₁ R₂ W₂ : BitVec 64 → Prop} {P Q : MachineState → Prop} {e : Effects} :
    e.AllAcc R₁ W₁ P → e.AllAcc R₂ W₂ Q → e.AllAcc R₂ W₂ P := by
  induction e with
  | done s => exact fun h _ ↦ h
  | undefined _ ih => exact fun hp hq v ↦ ih v (hp v) (hq v)
  | require_read_access _ _ ih => exact fun hp hq ↦ ⟨hq.1, ih () hp.2 hq.2⟩
  | require_write_access _ _ ih => exact fun hp hq ↦ ⟨hq.1, ih () hp.2 hq.2⟩
  | require_exec_access _ _ ih => exact ih ()
  | _ => exact fun h _ ↦ h

omit [Host] in
theorem noCall_ne {x : Exit} (h : noCall x = true) (l : Label) : x ≠ .call l := by
  rintro rfl
  cases h

omit [Host] in
theorem atomOp_form [Kraken.Labels] {ins : Instr} {e : AddrExpr} (h : atomOp ins = some e) {regs : Reg64s} {p : Std.Rco Int64}
    {a : BitVec 64} (ha : operandAddr .W64 e regs p = a) : AtomicForm ins regs p a 8 := by
  unfold atomOp at h
  split at h
  · cases h
    exact ⟨rfl, ha⟩
  · cases h
    exact ⟨rfl, ha⟩
  · cases h
    exact ⟨rfl, ha⟩
  · cases h

omit [Host] in
/-- A state that `succ` steps from has the pool's register and RSP in place. -/
theorem succ_regs {al : Bool} (hK : K.Ok) {x : Nat × AS} {outs : List (Nat × AS)} (h : succ al K.pR K.offs f x = some outs)
    {d : MachineData} (hs : Sat K t x.2 d) : d.regs.get64 K.pR = K.p ∧ d.regs.get64 .rsp = K.sp := by
  unfold succ at h
  split at h
  · rename_i hr
    constructor
    · have h1 : d.regs.get64 K.pR = K.ini K.pR + BitVec.ofNat 64 0 := hs.regs _ (getR_mem hr.1)
      rw [h1, BitVec.add_zero, Ctx.ini, ite_eq_right hK.pne, hK.pool]
    · have h1 : d.regs.get64 .rsp = K.ini .rsp + BitVec.ofNat 64 0 := hs.regs _ (getR_mem hr.2)
      rw [h1, BitVec.add_zero, Ctx.ini, ite_eq_left rfl]
  · cases h

/-- The words of the two counts. -/
abbrev counts (p : BitVec 64) : List (BitVec 64 × Nat) :=
  [(p + BitVec.ofNat 64 poolEntry, 8), (p + BitVec.ofNat 64 poolExited, 8)]

/-- **An instruction that `used` accepts** uses the slots only, or it is an atomic access to one of the counts and uses nothing else. -/
theorem used_ok (hK : K.Ok) {ins : Instr} {n : Nat} (hd : Host.prog[n]? = some (.instr ins)) {d : MachineData}
    (hp : d.regs.get64 K.pR = K.p) (hsp : d.regs.get64 .rsp = K.sp) (hcnt : ∀ q, Counts K.p q → (d.dmem.get? q).isSome)
    (hsl : ∀ q, K.Slot q → d.dmem.get? q = K.m.dmem.get? q) (h : used K.pR K.offs (some (.instr ins)) = true) :
    step1Acc K.Slot (fun _ ↦ False) Host.exe ⟨d, Host.addrOf n⟩ (fun _ ↦ True) ∨
      AtomicAt Host.exe (counts K.p) ⟨d, Host.addrOf n⟩ ∧
        step1Acc (Counts K.p) (InRange (K.p + BitVec.ofNat 64 poolEntry) 8) Host.exe ⟨d, Host.addrOf n⟩ (fun _ ↦ True) := by
  have hpos := instr_size_pos hd
  have go : ∀ {R W : BitVec 64 → Prop}, (Directive.interp (.instr ins) d ⟨Host.addrOf n, Host.addrOf (n + 1)⟩
      (fun s' ↦ .done ⟨s', Host.addrOf (n + 1)⟩) (fun a s' ↦ .done ⟨s', a⟩)).AllAcc R W (fun _ ↦ True) →
      step1Acc R W Host.exe ⟨d, Host.addrOf n⟩ (fun _ ↦ True) := fun h ↦ by
    rcases run1 hd h with ⟨h0, -⟩ | h
    · exact absurd h0 (Nat.ne_of_gt hpos)
    · exact h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · refine .inl (go ?_)
    unfold slotOnly at h
    split at h
    · rename_i S x hst
      exact ((instr_ok ⟨_, _⟩ (Ctx.wfS hK hsl) (Ctx.matchS hsp) hst (noCall_ne h)).mono (fun _ ↦ Ctx.rdS_sub)
        fun _ ↦ Ctx.wrS_sub) |> allAcc_imp fun _ _ ↦ True.intro
    · cases h
  · obtain ⟨ha, hs⟩ := Bool.and_eq_true_iff.mp h
    have hm : Match (K.bare.env d) (S0 K.pR []) d := Ctx.match0 (K := K.bare) hp hsp
    have hwf : (K.bare.env d).WFRo := Ctx.wf hK.bare hcnt fun q hq ↦ absurd hq Ctx.not_slot_bare
    have hrd : ∀ q, (K.bare.env d).Rd q → Counts K.p q := fun q hq ↦ (Ctx.rd_sub hq).resolve_right Ctx.not_slot_bare
    refine .inr ⟨?_, go ?_⟩
    · split at ha
      · rename_i e he
        split at ha
        · rename_i x hx
          have hA := hm.addr hx ⟨Host.addrOf n, Host.addrOf (n + 1)⟩
          have hv : ∀ o, x = cntSym K.pR o → operandAddr .W64 e d.regs ⟨Host.addrOf n, Host.addrOf (n + 1)⟩ =
              K.p + BitVec.ofNat 64 o := by
            rintro o rfl
            refine Eq.trans hA ?_
            change BinOp.apply .add .W64 (d.regs.get64 K.pR) (BitVec.ofNat 64 o) = _
            rw [Ctx.add_eval, hp]
          refine ⟨n, ins, Host.layout.size n, by rw [Host.exe_getElem?, hd]; rfl, hpos, rfl, ?_⟩
          rcases of_decide_eq_true ha with hx' | hx'
          · exact ⟨_, List.mem_cons_self, atomOp_form he (hv _ hx')⟩
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, atomOp_form he (hv _ hx')⟩
        · cases ha
      · cases ha
    · split at hs
      · rename_i S x hst
        exact ((instr_ok ⟨_, _⟩ hwf hm hst (noCall_ne hs)).mono hrd fun _ ↦ Ctx.wr_sub) |> allAcc_imp fun _ _ ↦ True.intro
      · obtain ⟨⟨St, Sf, c⟩, hst⟩ := Option.isSome_iff_exists.mp hs
        exact ((cmpxchg_ok ⟨_, _⟩ hwf hm hst).mono hrd fun _ ↦ Ctx.wr_sub) |> allAcc_imp fun _ _ ↦ True.intro

/-- A directive that is no instruction uses nothing. -/
theorem inert_used {al : Bool} {pR : Reg64} {offs : List Nat} {x : Nat × AS} {outs : List (Nat × AS)}
    (h : succ al pR offs f x = some outs) {dir : Directive} (hd : f[x.1]? = some dir) (hi : isInstr f[x.1]? = false)
    {R W : BitVec 64 → Prop} {d : MachineData} {n : Nat} :
    (dir.interp d ⟨Host.addrOf n, Host.addrOf (n + 1)⟩ (fun s' ↦ .done ⟨s', Host.addrOf (n + 1)⟩)
      (fun a s' ↦ .done ⟨s', a⟩)).AllAcc R W (fun _ ↦ True) := by
  unfold succ at h
  rw [hd] at h hi
  split at h
  · split at h
    · rename_i he
      cases he
      exact True.intro
    · rename_i he
      cases he
      split at h
      · rename_i hpad
        subst hpad
        simp only [Directive.interp]
        split
        · exact True.intro
        · split
          · exact True.intro
          · exact True.intro
      · cases h
    · rename_i he
      cases he
      cases hi
    · cases h
  · cases h

/-! ## The wait -/

omit [Host] in
/-- **What another thread does keeps the state.** -/
theorem Sat.others {d : MachineData} (h : Sat K t a d) (hph : a.ph ≠ .openCur) {d' : DataMem} (ho : OthersWait K.p K.Slot d.dmem d') :
    Sat K t a { d with dmem := d' } := by
  obtain ⟨h1, h2, h3, h4⟩ := ho
  have hz := h.zf
  have hp := h.ph
  refine ⟨h.lt, ?_, ?_, fun x hx ↦ ?_, fun q hq ↦ (h1 q hq).trans (h.slots q hq), h2, h.df⟩
  · generalize a.ph = ph at hp hph ⊢
    cases ph with
    | opened => obtain ⟨e, he, hw⟩ := hp; exact (h3 e hw).1 he
    | openCur => exact absurd rfl hph
    | closed => exact (h3 _ hp).2 (Nat.le_add_right _ _)
    | waited => exact h4 _ hp
  · change a.zf.Ok K.p t d' d.status.zf
    generalize a.zf = z at hz ⊢
    cases z with
    | eqx => exact fun hb ↦ h4 _ (hz hb)
    | tt => exact hz
    | ff => exact hz
    | unk => trivial
  · have hx' := h.regs x hx
    change x.2.Ok K t d' (d.regs.get64 x.1)
    generalize x.2 = v at hx' ⊢
    cases v with
    | exd => exact fun hb ↦ h4 _ (hx' hb)
    | _ => exact hx'

omit [Host] in
theorem Sat.gone {d : MachineData} (h : Sat K t a d) (ha : AllLeft K.p d.dmem) : Sat K t a.gone d := by
  refine { h with ph := ?_ }
  unfold AS.gone
  dsimp only
  split
  · rename_i he
    have := h.ph
    rw [he] at this
    exact ⟨this, allLeft_closed ha this⟩
  · exact h.ph

omit [Host] in
theorem atOut_iff {o : Nat} {x : Nat × AS} : atOut o x = true ↔ x.1 = o ∧ x.2.ph = .waited := by
  unfold atOut
  exact decide_eq_true_iff

/-- From each state that the check accepts, the site alone comes to `out`. -/
theorem runs_ok (hf : Frag f k) (hK : K.Ok) {o : Nat} : ∀ (n : Nat) {x : Nat × AS} {t : Nat} {st : MachineState},
    runs K.pR K.offs f o n x = true → st.pc = Host.addrOf (k + x.1) → Sat K t x.2 st.data → AllLeft K.p st.data.dmem →
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + o) ∧ ∃ j, Waited K.p j st'.data.dmem) st := by
  have hdone : ∀ {x : Nat × AS} {t : Nat} {st : MachineState}, atOut o x = true → st.pc = Host.addrOf (k + x.1) → Sat K t x.2 st.data →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + o) ∧ ∃ j, Waited K.p j st'.data.dmem) st := by
    intro x t st h hpc hs
    obtain ⟨h1, h2⟩ := atOut_iff.mp h
    have hw := hs.ph
    rw [h2] at hw
    exact .done _ ⟨h1 ▸ hpc, t, hw⟩
  intro n
  induction n with
  | zero => exact fun h hpc hs _ ↦ hdone h hpc hs
  | succ n ih =>
    intro x t st h hpc hs ha
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact hdone h hpc hs
    · split at h
      · rename_i outs hsucc
        obtain ⟨dir, hd, hi⟩ := succ_ok hf hK hsucc hs fun _ ↦ ha
        have hnext : ∀ st', Next K k outs st.data.dmem st' →
            Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + o) ∧ ∃ j, Waited K.p j st'.data.dmem) st' := by
          rintro st' ⟨⟨y, hy, hpc', t', hs'⟩, he⟩
          exact ih (List.all_eq_true.mp h y hy) hpc' hs' (he.allLeft ha)
        obtain ⟨s, pc⟩ := st
        cases hpc
        rcases run1 (hf.get _ _ hd) hi with ⟨-, -, h0⟩ | h1
        · exact hnext _ h0
        · exact .step _ _ h1.all hnext
      · cases h

/-- **Each instruction of the wait is quiet**: it uses the slots only, or it is an atomic access to a count. -/
theorem quiet_ok (hf : Frag f k) (hK : K.Ok) {o : Nat} {tb : List (Nat × AS)} (htb : ∀ x ∈ tb, closedAt K.pR K.offs f o tb x = true)
    {x : Nat × AS} {t : Nat} {st : MachineState} (hx : x ∈ tb) (hpc : st.pc = Host.addrOf (k + x.1)) (hs : Sat K t x.2 st.data) :
    (st.pc = Host.addrOf (k + o) ∧ ∃ j, Waited K.p j st.data.dmem) ∨
      step1In Host.exe K.Slot (fun _ ↦ False) st (Inv K k tb) ∨
      AtomicAt Host.exe (counts K.p) st ∧ step1In Host.exe (Counts K.p) (Wr K) st fun st' ↦ Inv K k tb st' ∧
        Eff K.p st.data.dmem st'.data.dmem := by
  induction hn : o - x.1 using Nat.strongRecOn generalizing x t with
  | ind n ih =>
    have hc := Bool.and_eq_true_iff.mp (htb x hx)
    rcases Bool.or_eq_true_iff.mp hc.2 with h | h
    · obtain ⟨h1, h2⟩ := atOut_iff.mp h
      have hw := hs.ph
      rw [h2] at hw
      exact .inl ⟨h1 ▸ hpc, t, hw⟩
    · obtain ⟨hu, h⟩ := Bool.and_eq_true_iff.mp h
      split at h
      · rename_i outs hsucc
        have hall : ∀ y ∈ outs, y ∈ tb := fun y hy ↦ of_decide_eq_true (List.all_eq_true.mp h y hy)
        obtain ⟨dir, hd, hi⟩ := succ_ok hf hK hsucc hs nofun
        obtain ⟨s, pc⟩ := st
        cases hpc
        rcases run1 (hf.get _ _ hd) hi with ⟨hz, haddr, -⟩ | h1
        · have hout := succ_inert hsucc (not_instr_of_size hf rfl hz)
          have hy : (x.1 + 1, x.2) ∈ tb := hall _ (by rw [hout]; exact List.mem_singleton_self _)
          have hle : x.1 + 1 ≤ o := (of_decide_eq_true (Bool.and_eq_true_iff.mp (htb _ hy)).1).1
          exact ih (o - (x.1 + 1)) (by omega) hy haddr.symm hs rfl
        · have hpost : ∀ st', Next K k outs s.dmem st' → Inv K k tb st' ∧ Eff K.p s.dmem st'.data.dmem := by
            rintro st' ⟨⟨y, hy, hpc', t', hs'⟩, he⟩
            exact ⟨⟨y, hall y hy, hpc', t', hs'⟩, he⟩
          by_cases hins : isInstr f[x.1]? = true
          · rw [hd] at hins hu
            cases dir with
            | instr ins =>
              obtain ⟨hp, hsp⟩ := succ_regs hK hsucc hs
              rcases used_ok hK (hf.get _ _ hd) hp hsp hs.cnt hs.slots hu with h2 | ⟨ha, h2⟩
              · exact .inr (.inl (step1Acc_iff.mp (allAcc_other (allAcc_imp (fun st' h' ↦ (hpost st' h').1) h1) h2)))
              · exact .inr (.inr ⟨ha, step1Acc_iff.mp (allAcc_other (allAcc_imp hpost h1) h2)⟩)
            | _ => cases hins
          · have hi0 := Bool.eq_false_iff.mpr hins
            rcases run1 (R := K.Slot) (W := fun _ ↦ False) (hf.get _ _ hd) (inert_used hsucc hd hi0) with ⟨-, haddr, -⟩ | h2
            · have hout := succ_inert hsucc hi0
              have hy : (x.1 + 1, x.2) ∈ tb := hall _ (by rw [hout]; exact List.mem_singleton_self _)
              have hle : x.1 + 1 ≤ o := (of_decide_eq_true (Bool.and_eq_true_iff.mp (htb _ hy)).1).1
              exact ih (o - (x.1 + 1)) (by omega) hy haddr.symm hs rfl
            · exact .inr (.inl (step1Acc_iff.mp (allAcc_other (allAcc_imp (fun st' h' ↦ (hpost st' h').1) h1) h2)))
      · cases h

omit [Host] in
/-- The state at `drain`'s return. -/
theorem start_ok (hK : K.Ok) {kn : List (Reg64 × Nat)} (hkn : ∀ r n, kn.lookup r = some n → K.m.regs.get64 r = BitVec.ofNat 64 n)
    {d : MachineData} (hsp : rspOf d = rspOf K.m + 8#64) (hsv : ∀ g, calleeSaved g = true → d.regs.get64 g = K.m.regs.get64 g)
    (hdf : d.df = false) (hsl : ∀ q, K.Slot q → d.dmem.get? q = K.m.dmem.get? q) (hcnt : ∀ q, Counts K.p q → (d.dmem.get? q).isSome)
    (hent : ∃ e < entryClosed, WordAt d.dmem (K.p + BitVec.ofNat 64 poolEntry) 8 e) : Sat K 0 (start kn) d where
  lt := by decide
  ph := hent
  zf := trivial
  regs := by
    have := hK.nw
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · change d.regs.get64 .rsp = K.ini .rsp + BitVec.ofNat 64 0
      rw [BitVec.add_zero, Ctx.ini, ite_eq_left rfl]
      exact hsp
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      have hsr : calleeSaved r = true ∧ r ≠ .rsp := by
        simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, nofun⟩
      dsimp only
      split
      · rename_i n hl
        exact (hsv r hsr.1).trans (hkn r n hl)
      · change d.regs.get64 r = K.ini r + BitVec.ofNat 64 0
        rw [BitVec.add_zero, Ctx.ini, ite_eq_right hsr.2]
        exact hsv r hsr.1
  slots := hsl
  cnt := hcnt
  df := hdf

/-- **A site that the check accepts meets the contract's `QuietWait`**: `f` its directives from the call's return at `k` to `out`, the
`o`-th; `kn` the kept registers whose value it knows. The call is entered at a state of `J`, with the kept registers of `K.m` (`hJ`). -/
theorem quietWait_of (hf : Frag f k) (hK : K.Ok) {J : MachineState → Prop}
    (hJ : ∀ st₀, J st₀ → st₀.pc = Kraken.label! drainLabel → rspOf st₀.data = rspOf K.m → reg st₀.data .rdi = K.p →
      ∀ g, calleeSaved g = true → st₀.data.regs.get64 g = K.m.regs.get64 g) {o : Nat} {kn : List (Reg64 × Nat)}
    (hkn : ∀ r n, kn.lookup r = some n → K.m.regs.get64 r = BitVec.ofNat 64 n)
    (hret : retOf K.m = Host.addrOf k) (hc : check K.pR K.offs f o (start kn) = true) :
    QuietWait Host.exe K.p K.Slot K.m J (Host.addrOf (k + o)) (Inv K k (table K.pR K.offs f o (start kn))) := by
  unfold check at hc
  obtain ⟨hc, hrun⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨h0, htb⟩ := Bool.and_eq_true_iff.mp hc
  have h0 := of_decide_eq_true h0
  have htb := List.all_eq_true.mp htb
  have hrun := List.all_eq_true.mp hrun
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro st₀ st hj hpc₀ hsp₀ hdi₀ hpc hsp hsv hdf hsl hcnt hent
    exact ⟨_, h0, hpc.trans hret, 0, start_ok hK hkn hsp (fun g hg ↦ (hsv g hg).trans (hJ st₀ hj hpc₀ hsp₀ hdi₀ g hg)) hdf hsl hcnt hent⟩
  · rintro st d ⟨x, hx, hpc, t, hs⟩ ho
    exact ⟨x, hx, hpc, t, hs.others (of_decide_eq_true (Bool.and_eq_true_iff.mp (htb x hx)).1).2 ho⟩
  · rintro st ⟨x, hx, hpc, t, hs⟩
    rcases quiet_ok hf hK htb hx hpc hs with h | h | ⟨ha, h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨ha, step1Acc_iff.mp (allAcc_imp (fun st' h' ↦ ⟨h'.1, h'.2.1⟩) (step1Acc_iff.mpr h))⟩)
  · rintro st ⟨x, hx, hpc, t, hs⟩ ha
    exact runs_ok hf hK 40 (x := (x.1, x.2.gone)) (hrun x hx) hpc (hs.gone ha) ha

/-! ## At `out` -/

omit [Host] in
theorem sizeBefore_mono (e : Executable) {i j : Nat} (h : i ≤ j) : e.sizeBefore i ≤ e.sizeBefore j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    refine Nat.le_trans ih ?_
    cases hc : e.program[j]? with
    | some c => rw [Kraken.Executable.sizeBefore_succ _ hc]; exact Nat.le_add_right _ _
    | none =>
      have hl := List.getElem?_eq_none_iff.mp hc
      simp only [Kraken.Executable.sizeBefore]
      rw [List.take_of_length_le hl, List.take_of_length_le (Nat.le_succ_of_le hl)]
      exact Nat.le_refl _

/-- **What the site has at `out`**: a state of the table at `out`, as an instruction comes just before it. -/
theorem Inv.out (hf : Frag f k) {o : Nat} {tb : List (Nat × AS)} {st : MachineState} (h : Inv K k tb st) (hpc : st.pc = Host.addrOf (k + o))
    (hle : ∀ x ∈ tb, x.1 ≤ o) (hi : isInstr f[o - 1]? = true) : ∃ x ∈ tb, x.1 = o ∧ ∃ t, Sat K t x.2 st.data := by
  obtain ⟨x, hx, hpc', hs⟩ := h
  refine ⟨x, hx, ?_, hs⟩
  refine Nat.le_antisymm (hle x hx) (Nat.le_of_not_lt fun hlt ↦ ?_)
  have he := Host.sizeBefore_eq_of_addrOf_eq (hpc'.symm.trans hpc)
  unfold isInstr at hi
  split at hi
  · rename_i ins hd
    have hd := hf.get _ _ hd
    have hpos := instr_size_pos hd
    have hsz : Host.exe.sizeBefore (k + (o - 1) + 1) = Host.exe.sizeBefore (k + (o - 1)) + Host.layout.size (k + (o - 1)) :=
      Kraken.Executable.sizeBefore_succ Host.exe (c := ⟨.instr ins, Host.layout.size (k + (o - 1))⟩) (by rw [Host.exe_getElem?, hd]; rfl)
    have hmono := sizeBefore_mono Host.exe (show k + x.1 ≤ k + (o - 1) by omega)
    rw [show k + (o - 1) + 1 = k + o by omega] at hsz
    omega
  · cases hi

end

end

end ProverAsm.Runtime.Quiet
