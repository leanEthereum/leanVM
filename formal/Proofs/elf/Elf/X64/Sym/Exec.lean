module

public import Elf.X64.Sym.Basic

open Kraken.X64 (Operation)

/-!
# The symbolic executor

`Sym.exec ds S`: the basic block `ds` run on the symbolic state `S`, with how it ends, or `none`
where the executor cannot follow it (an instruction form it does not know, an operand it does not
know, an access it cannot place in a region, a branch before the last directive, an address size
other than 64 bits). Each instruction form's symbolic step mirrors Kraken's semantics
(`Operation.interp`); the smart constructors (`mkBin`, `mkUn`, `mkCmp`, ...) fold constants and
keep addresses of the form `ptr r off` (a region's base plus a constant), which
`NativeRustcX64.Sym.Smart` proves sound; a load at a conditional address (from `CMOV`) is the
conditional of the loads. Flags Kraken leaves undefined, or that the executor does not follow (the
overflow of shifts, the carry and overflow of rotations, the flags of `IMUL`, `SHLD`, `SHRD` and
of shifts by `%cl`, the flags of `MUL` but CF and OF), become unknown. All functions are structural,
for the kernel to evaluate.
-/

namespace NativeRustcX64

@[expose] public section

namespace Sym

/-! ## Smart constructors -/

/-- The literal, if the value is one. -/
def asLit : Sym → Option Nat
  | .lit n => some n
  | _ => none

/-- The region and offset, if the value is a region pointer. -/
def asPtr : Sym → Option (Nat × Int)
  | .ptr r o => some (r, o)
  | _ => none

/-- The condition and branches, if the value is a conditional. -/
def asIte : Sym → Option (SBool × Sym × Sym)
  | .ite c x y => some (c, x, y)
  | _ => none

/-- Whether the value is below `2 ^ 32`, by its form. -/
def clean32 : Sym → Bool
  | .lit n => n < 2 ^ 32
  | .load _ _ n => n ≤ 4
  | .loadx _ _ _ n => n ≤ 4
  | .bin .merge _ _ _ => false
  | .bin _ w _ _ => w != .W64
  | .un (.bytes _ n) _ _ => n ≤ 4
  | .un .bswap _ _ => false
  | .un _ w _ => w != .W64
  | .tern _ w _ _ _ => w != .W64
  | _ => false

/-- The largest value a value can have by its form, if it has one by it: a literal; a conditional
of two such (`SETcc`, `CMOVcc`); a zero extension or truncation of one; a merge of one into the low
bits of a value below them (`SETcc` into a cleared register); one's `XOR` with a literal. -/
def symMax : Sym → Option Nat
  | .lit n => some n
  | .ite _ a b => (symMax a).bind fun x => (symMax b).map (max x)
  | .un (.zext _) _ a => symMax a
  | .un .trunc _ a => symMax a
  | .bin .merge w a b => (symMax a).bind fun x => if x < 2 ^ w.bits then symMax b else none
  | .bin .xor _ a (.lit c) => (symMax a).map fun x => 2 ^ (Nat.log2 (max x c) + 1) - 1
  | _ => none

/-- The signed reading of a 64-bit literal. -/
def litInt (c : Nat) : Int :=
  if c % 2 ^ 64 < 2 ^ 63 then (c % 2 ^ 64 : Nat) else (c % 2 ^ 64 : Nat) - 2 ^ 64

/-- The low bits of the width, zero-extended. -/
def truncTo : Width → Sym → Sym
  | .W64, a => a
  | w, .lit n => .lit (ext w (low w (BitVec.ofNat 64 n))).toNat
  | .W32, a => if a.clean32 then a else .un .trunc .W32 a
  | w, a => .un .trunc w a

/-- The value and literal, if the value is a 64-bit sum with a literal; a label is one plus `0`. -/
def asAddLit : Sym → Option (Sym × Nat)
  | .bin .add .W64 x (.lit c) => some (x, c)
  | .label l => some (.label l, 0)
  | _ => none

/-- `x` plus the literal `d`, a region pointer if `x` is one. -/
def addLit (x : Sym) (d : Nat) : Sym :=
  match x.asPtr with
  | some (r, o) => .ptr r (o + litInt d)
  | none => .bin .add .W64 x (.lit d)

/-- A 64-bit sum. A sum with literals keeps one literal, last: `x + lit c`; a conditional plus a
literal is the conditional of the sums. -/
def mkAdd64 (a b : Sym) : Sym :=
  match a.asPtr, b.asLit with
  | some (r, o), some c => .ptr r (o + litInt c)
  | _, _ =>
    match a.asLit, b.asPtr with
    | some c, some (r, o) => .ptr r (o + litInt c)
    | _, _ =>
      if b = .lit 0 then a else if a = .lit 0 then b else
      match a.asLit, b.asLit with
      | some x, some y => .lit ((x + y) % 2 ^ 64)
      | _, _ =>
        match a.asAddLit, b.asLit with
        | some (x, c), some c' => .bin .add .W64 x (.lit ((c + c') % 2 ^ 64))
        | _, _ =>
          match a.asLit, b.asAddLit with
          | some c, some (x, c') => .bin .add .W64 x (.lit ((c + c') % 2 ^ 64))
          | _, _ =>
            match a.asIte, b.asLit with
            | some (c, x, y), some d => .ite c (addLit x d) (addLit y d)
            | _, _ => .bin .add .W64 a b

/-- A 64-bit difference. -/
def mkSub64 (a b : Sym) : Sym :=
  match a.asPtr, b.asLit with
  | some (r, o), some c => .ptr r (o - litInt c)
  | _, _ =>
    match a.asPtr, b.asPtr with
    | some (r, o), some (r', o') =>
      if r = r' then .lit (BitVec.ofInt 64 (o - o')).toNat else .bin .sub .W64 a b
    | _, _ =>
      if b = .lit 0 then a else
      match a.asLit, b.asLit with
      | some x, some y => .lit ((x + (2 ^ 64 - y % 2 ^ 64)) % 2 ^ 64)
      | _, _ => .bin .sub .W64 a b

/-- A unary operation. -/
def mkUn (op : UnOp) (w : Width) (a : Sym) : Sym :=
  match a.asLit with
  | some x => .lit (op.apply w (BitVec.ofNat 64 x)).toNat
  | none =>
    match op with
    | .trunc => truncTo w a
    | .bytes 0 8 => a
    | op => .un op w a

/-- A binary operation. -/
def mkBin (op : BinOp) (w : Width) (a b : Sym) : Sym :=
  match a.asLit, b.asLit with
  | some x, some y => .lit (op.apply w (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)).toNat
  | _, _ =>
    match op, w with
    | .add, .W64 => mkAdd64 a b
    | .sub, .W64 => mkSub64 a b
    | .or, w => if a = .lit 0 then truncTo w b else if b = .lit 0 then truncTo w a
      else .bin .or w a b
    | .xor, w => if a = b then .lit 0 else if b = .lit 0 then truncTo w a else .bin .xor w a b
    | .mul, w => if b = .lit 1 then truncTo w a else .bin .mul w a b
    | op, w => .bin op w a b

/-- The `n` bytes of `v` from byte `t`. -/
def mkBytes (v : Sym) (t n : Nat) : Sym :=
  if t = 0 ∧ n = 4 ∧ v.clean32 then v else mkUn (.bytes t n) .W64 v

/-- A conditional value. -/
def mkIte (c : SBool) (a b : Sym) : Sym :=
  match c with
  | .lit true => a
  | .lit false => b
  | c => if a = b then a else .ite c a b

/-- Negation. -/
def mkNot : SBool → SBool
  | .lit b => .lit !b
  | .not b => b
  | b => .not b

/-- Conjunction. -/
def mkAnd (b c : SBool) : SBool :=
  match b, c with
  | .lit true, c => c
  | .lit false, _ => .lit false
  | b, .lit true => b
  | _, .lit false => .lit false
  | b, c => .and b c

/-- Disjunction. -/
def mkOr (b c : SBool) : SBool :=
  match b, c with
  | .lit true, _ => .lit true
  | .lit false, c => c
  | _, .lit true => .lit true
  | b, .lit false => b
  | b, c => .or b c

/-- Boolean equality. -/
def mkBeq (b c : SBool) : SBool :=
  match b, c with
  | .lit x, .lit y => .lit (x == y)
  | b, c => .beq b c

/-- A conditional boolean. -/
def mkIteB (c a b : SBool) : SBool :=
  match c with
  | .lit true => a
  | .lit false => b
  | c => if a = b then a else .ite c a b

/-- A comparison. -/
def mkCmp (op : CmpOp) (w : Width) (a b : Sym) : SBool :=
  match a.asLit, b.asLit with
  | some x, some y => .lit (op.apply w (BitVec.ofNat 64 x) (BitVec.ofNat 64 y))
  | _, _ =>
    match op, w, a.asPtr, b.asPtr with
    | .eq, .W64, some (r, o), some (r', o') =>
      if r = r' then .lit (BitVec.ofInt 64 o == BitVec.ofInt 64 o') else .cmp op w a b
    | _, _, _, _ => .cmp op w a b

/-- The most significant bit. -/
def mkMsb (w : Width) (a : Sym) : SBool :=
  match a.asLit with
  | some x => .lit (low w (BitVec.ofNat 64 x)).msb
  | none => .msb w a

/-! ## Flags -/

/-- No flag known. -/
def unknownFlags : SFlags := ⟨none, none, none, none⟩

/-- ZF and SF of a result, with CF and OF given. -/
def resultFlags (w : Width) (r : Sym) (cf of : Option SBool) : SFlags :=
  ⟨cf, some (mkCmp .eq w r (.lit 0)), some (mkMsb w r), of⟩

/-- The flags of `a + b` (`ADD`). -/
def addFlags (w : Width) (a b : Sym) : SFlags :=
  resultFlags w (mkBin .add w a b) (some (mkCmp .addC w a b)) (some (mkCmp .addV w a b))

/-- The flags of `a - b` (`SUB`, `CMP`): the carry an unsigned comparison, ZF an equality. -/
def subFlags (w : Width) (a b : Sym) : SFlags :=
  ⟨some (mkCmp .ult w a b), some (mkCmp .eq w a b), some (mkMsb w (mkBin .sub w a b)),
    some (mkCmp .subV w a b)⟩

/-- The flags of a logical result (`AND`, `OR`, `XOR`, `TEST`). -/
def logicFlags (w : Width) (r : Sym) : SFlags :=
  resultFlags w r (some (.lit false)) (some (.lit false))

/-- CF after a shift `op` (`SHL`, `SHR`, `SAR`) of `a` by a masked count `k`, `0 < k < w.bits`:
the last bit shifted out, as the MSB of `a` shifted left (by `k - 1` for `SHL`, else by
`w.bits - k`). -/
def shiftCF (op : BinOp) (w : Width) (a : Sym) (k : Nat) : Option SBool :=
  if k < w.bits then
    match op with
    | .shl => some (.msb w (.bin .shl w a (.lit (k - 1))))
    | .shr | .sar => some (.msb w (.bin .shl w a (.lit (w.bits - k))))
    | _ => none
  else none

/-- The flags after a shift `op` (`rot` false) or rotation (`rot` true) of width `w` of `a` with
result `v` and count `n`, from the flags `f`: a literal count of zero keeps them; a nonzero one
sets ZF and SF of a shift, CF by `shiftCF`, and keeps them for a rotation, CF unknown; OF
unknown; a count in a register makes them unknown. -/
def shiftFlags (f : SFlags) (op : BinOp) (rot : Bool) (w : Width) (a v n : Sym) : SFlags :=
  match n.asLit with
  | some k =>
    if shiftCount w (BitVec.ofNat 64 k) == 0 then f
    else if rot then { f with cf := none, of := none }
    else resultFlags w v (shiftCF op w a (shiftCount w (BitVec.ofNat 64 k))) none
  | none => unknownFlags

/-- A condition code on symbolic flags (`CondCode.interp`), if the flags it reads are known; the
parity conditions are not followed. -/
def condSym (cc : CondCode) (f : SFlags) : Option SBool :=
  match cc with
  | .o => f.of
  | .no => f.of.map mkNot
  | .c => f.cf
  | .nc => f.cf.map mkNot
  | .z => f.zf
  | .nz => f.zf.map mkNot
  | .be => do let c ← f.cf; let z ← f.zf; some (mkOr c z)
  | .a => do let c ← f.cf; let z ← f.zf; some (mkAnd (mkNot c) (mkNot z))
  | .s => f.sf
  | .ns => f.sf.map mkNot
  | .p => none
  | .np => none
  | .l => do let s ← f.sf; let o ← f.of; some (mkNot (mkBeq s o))
  | .ge => do let s ← f.sf; let o ← f.of; some (mkBeq s o)
  | .le => do let s ← f.sf; let o ← f.of; let z ← f.zf; some (mkOr (mkNot (mkBeq s o)) z)
  | .g => do let s ← f.sf; let o ← f.of; let z ← f.zf; some (mkAnd (mkNot z) (mkBeq s o))

/-! ## Registers -/

namespace SState

/-- Register `r` set to `v`. -/
def setReg (S : SState) (r : Reg64) (v : Option Sym) : SState :=
  { S with regs := S.regs.set r.idx v }

/-- The flags set. -/
def setFlags (S : SState) (f : SFlags) : SState := { S with flags := f }

/-- A register operand; its low `w` bits are its value: the full 64-bit register, or for a high
byte register (`AH`, `BH`, `CH`, `DH`) byte 1 of its base. -/
def getR (S : SState) {w : Width} : Reg w → Option Sym
  | .low r _ => S.reg r
  | r => (S.reg r.base).map fun v => .un (.bytes 1 1) .W64 v

/-- A write of width `w` to a register of a value already zero-extended: the whole register at 32
and 64 bits, its low bits at 8 and 16 bits. -/
def setR (S : SState) {w : Width} (r : Reg w) (u : Sym) : Option SState :=
  match r with
  | .low r w =>
    match w with
    | .W64 | .W32 => some (S.setReg r (some u))
    | w => some (S.setReg r ((S.reg r).map fun old => mkBin .merge w old u))
  | _ => none

end SState

/-! ## Memory -/

/-- An immediate. -/
def constInt : ConstExpr → Option Int64
  | .int64 k => some k
  | _ => none

/-- A position-independent symbolic constant: an immediate, a label, or a sum of them. A sum is a
label plus a constant addend, as `lea SCRATCH@DTPOFF+8(%rax), %rax` has it: an `R_X86_64_DTPOFF32`
relocation with addend `8`, for which the linker writes the label's value plus `8`, so the address is
base + label + 8 (Kraken's `ConstExpr.interp!` adds the two). -/
def constSym : ConstExpr → Option Sym
  | .int64 k => some (.lit k.toBitVec.toNat)
  | .label l => some (.label l)
  | .add a b => do
    let x ← constSym a
    let y ← constSym b
    some (.bin .add .W64 x y)
  | _ => none

/-- Only a value known to be a label can be an indirect control target. -/
def asLabel : Sym → Option Label
  | .label l => some l
  | _ => none

/-- A jump target, `l - .` relative to the address after the instruction. -/
def relTarget : RelRegOrMem → Option Label
  | .rel (.sub (.label l) .after_current_instruction) => some l
  | _ => none

namespace SState

/-- The base register of an address, `0` if none; RIP is not a base here. -/
def baseSym (S : SState) : Option RegOrRip → Option Sym
  | none => some (.lit 0)
  | some (.reg r) => S.reg r
  | some .rip => none

/-- The scaled index of an address, `0` if none. -/
def indexSym (S : SState) : Option AddrIndex → Option Sym
  | none => some (.lit 0)
  | some ⟨r, sc⟩ => (S.reg r).map fun v => mkBin .mul .W64 v (.lit sc.bytes)

/-- An address operand (`AddrExpr.interp`, 64-bit addresses): a RIP-relative label with an
optional displacement, or a base register plus a scaled index plus a constant. -/
def addr (S : SState) (a : AddrExpr) : Option Sym :=
  match a.disp with
  | .sub (.label l) .after_current_instruction =>
    match a.base, a.idx with
    | some .rip, none => some (.label l)
    | _, _ => none
  | .sub (.add (.label l) (.int64 d)) .after_current_instruction =>
    match a.base, a.idx with
    | some .rip, none => some (mkAdd64 (.label l) (.lit d.toBitVec.toNat))
    | _, _ => none
  | c => do
    let d ← constSym c
    let b ← S.baseSym a.base
    let i ← S.indexSym a.idx
    some (mkAdd64 (mkAdd64 b i) d)

/-- The region and offset an address is by itself: an alias, a region pointer, a label at a
region's base. -/
def basePtr (S : SState) (a : Sym) : Option (Nat × Int) :=
  match S.aliases.lookup a with
  | some ro => some ro
  | none =>
    match a with
    | .ptr r o => some (r, o)
    | .label l => (S.labels.lookup l).map fun r => (r, 0)
    | _ => none

/-- The region and offset an address points to: a region pointer, a label at a region's base or
an alias, possibly plus a literal. -/
def toPtr (S : SState) (a : Sym) : Option (Nat × Int) :=
  match S.basePtr a with
  | some ro => some ro
  | none =>
    match a with
    | .bin .add .W64 x (.lit c) => (S.basePtr x).map fun ro => (ro.1, ro.2 + litInt c)
    | _ => none

/-- The region and offset of an access of `n` bytes at `a`, if `a` points into a known region and
the access is within it. -/
def access (S : SState) (a : Sym) (n : Nat) : Option (Nat × Nat) :=
  match S.toPtr a with
  | some (r, o) =>
    match S.regions[r]? with
    | some sz => if 0 ≤ o ∧ o.toNat + n ≤ sz then some (r, o.toNat) else none
    | none => none
  | none => none

/-- A bound on a value: its bound `(x, B)` in `S.bounds`, else one above its form's largest value
(`symMax`). -/
def boundOf (S : SState) (x : Sym) : Option Nat :=
  match S.bounds.lookup x with
  | some B => some B
  | none => (symMax x).map (· + 1)

/-- The largest value an index can have by the bounds (`boundOf`): a value `x` below `B`,
possibly scaled (`x * s`, an index register of an address), or a 32-bit shift `x << j` of a value
below `B` (at most `2 ^ 32 - 1`, where it wraps). -/
def idxMax (S : SState) : Sym → Option Nat
  | .bin .mul .W64 x (.lit s) => (S.boundOf x).map fun B => (B - 1) * s
  | .bin .shl .W32 x (.lit j) =>
    match (if j < 32 then S.boundOf x else none) with
    | some B => some (min ((B - 1) * 2 ^ j) (2 ^ 32 - 1))
    | none => (S.boundOf (.bin .shl .W32 x (.lit j))).map fun B => B - 1
  | x => (S.boundOf x).map fun B => B - 1

/-- An indexed access of `n` bytes at `p + i + d`: the region, offset, index and index bound. -/
def accessIdxAt (S : SState) (p i : Sym) (d : Int) (n : Nat) : Option (Nat × Nat × Sym × Nat) :=
  match S.toPtr p, S.idxMax i with
  | some (r, o), some M =>
    match S.regions[r]? with
    | some sz => if 0 ≤ o + d ∧ (o + d).toNat + M + n ≤ sz then some (r, (o + d).toNat, i, M)
      else none
    | none => none
  | _, _ => none

/-- An indexed access of `n` bytes at `x + y + d`, either of `x`, `y` the pointer. -/
def accessIdx2 (S : SState) (x y : Sym) (d : Int) (n : Nat) : Option (Nat × Nat × Sym × Nat) :=
  match S.accessIdxAt x y d n with
  | some res => some res
  | none => S.accessIdxAt y x d n

/-- The region, offset, index and index bound of an indexed access of `n` bytes at `a` (a pointer
into a known region plus an index with a bound, possibly plus a literal), if the access is within
the region for every value of the index. -/
def accessIdx (S : SState) (a : Sym) (n : Nat) : Option (Nat × Nat × Sym × Nat) :=
  match a with
  | .bin .add .W64 (.bin .add .W64 x y) (.lit c) => S.accessIdx2 x y (litInt c) n
  | .bin .add .W64 x y => S.accessIdx2 x y 0 n
  | _ => none

end SState

/-- The newest write overlapping the `n` bytes at `o` in region `r`. -/
def firstOverlap (r o n : Nat) : List Write → Option Write
  | [] => none
  | w :: ws => if w.r = r ∧ w.off < o + n ∧ o < w.off + w.n then some w else firstOverlap r o n ws

/-- The byte at `i` in region `r`: of the newest write covering it, else of `env.mem0`. -/
def byteSym (ws : List Write) (r i : Nat) : Sym :=
  match findWrite r i ws with
  | some (v, t) => mkBytes v t 1
  | none => .load r i 1

/-- The `n` bytes from `o` in region `r`, little-endian, assembled byte by byte. -/
def assemble (ws : List Write) (r : Nat) : Nat → Nat → Sym
  | _, 0 => .lit 0
  | o, n + 1 =>
    mkBin .add .W64 (byteSym ws r o) (mkBin .shl .W64 (assemble ws r (o + 1) n) (.lit 8))

/-- The `n` bytes at `o` in region `r`: `env.mem0`'s if no write overlaps them, part of the newest
overlapping write if it covers them, else assembled byte by byte. -/
def loadSym (ws : List Write) (r o n : Nat) : Sym :=
  match firstOverlap r o n ws with
  | none => .load r o n
  | some w =>
    if w.off ≤ o ∧ o + n ≤ w.off + w.n then mkBytes w.v (o - w.off) n else assemble ws r o n

/-! ## Indexed accesses as slots

An access at `o + s * x` in a region, `x` a value with a bound `B` (`SState.bounds`) and the scale
`s` at least the access's size, is at one of the `B` slots `o + s * k`. A store writes each slot,
the stored value at slot `k` if `x = k`, else the bytes already there (`slotWrite`); a load is the
conditional over the slots of their bytes (`slotLoad`), where a slot's bytes conditional on `x`
(an earlier indexed store at `x`) are picked (`underEq`). -/

/-- An index as a value times a scale: `x * s` (a scaled index register, a multiplication by a
constant), `x << j` (a shift by a constant below 64, or below 32 at 32 bits, `idxCap`), `x * s + y * s`
(two indices of one scale) as `x + y` at scale `s`, else the index itself at scale `1`. -/
def idxScale : Sym → Sym × Nat
  | .bin .mul .W64 x (.lit s) => (x, s)
  | .bin .shl .W64 x (.lit j) => if j < 64 then (x, 2 ^ j) else (.bin .shl .W64 x (.lit j), 1)
  | .bin .shl .W32 x (.lit j) => if j < 32 then (x, 2 ^ j) else (.bin .shl .W32 x (.lit j), 1)
  | .bin .add .W64 (.bin .mul .W64 x (.lit s)) (.bin .mul .W64 y (.lit s')) =>
    if s = s' then (.bin .add .W64 x y, s)
    else (.bin .add .W64 (.bin .mul .W64 x (.lit s)) (.bin .mul .W64 y (.lit s')), 1)
  | x => (x, 1)

/-- The bound below which an index's scaled value (`idxScale`) must stay to be its value: `2 ^ 32`
for a 32-bit shift, which wraps there, else `2 ^ 64`. -/
def idxCap : Sym → Nat
  | .bin .shl .W32 _ (.lit _) => 2 ^ 32
  | _ => 2 ^ 64

/-- Where `x = k`: a conditional on whether `x = j` is its branch. -/
def pickEq (x : Sym) (k : Nat) : Sym → Sym
  | .ite (.cmp .eq .W64 y (.lit j)) a b =>
    if y = x ∧ j < 2 ^ 64 ∧ k < 2 ^ 64 then (if j = k then a else b)
    else .ite (.cmp .eq .W64 y (.lit j)) a b
  | v => v

/-- Where `x = k`: `pickEq`, also under a unary operation. -/
def underEq (x : Sym) (k : Nat) : Sym → Sym
  | .un op w a => .un op w (pickEq x k a)
  | v => pickEq x k v

/-- Slot `k` of a store of `v` at `o + s * x` in region `r`: `v` if `x = k`, else the bytes there. -/
def slotWrite (ws : List Write) (r o s n : Nat) (x v : Sym) (k : Nat) : Write :=
  ⟨r, o + s * k, n, mkIte (mkCmp .eq .W64 x (.lit k)) v (loadSym ws r (o + s * k) n)⟩

/-- A load of `n` bytes at `o + s * x` in region `r` for `x` from `k` to `k + c`: the conditional
over the slots, the last one where `x` is none of the others. -/
def slotLoad (ws : List Write) (r o s n : Nat) (x : Sym) : Nat → Nat → Sym
  | k, 0 => underEq x k (loadSym ws r (o + s * k) n)
  | k, c + 1 => mkIte (mkCmp .eq .W64 x (.lit k)) (underEq x k (loadSym ws r (o + s * k) n))
      (slotLoad ws r o s n x (k + 1) c)

namespace SState

/-- An indexed access of `n` bytes at `p + i + d` as slots: the region, the offset, the bounded
value `x` (`boundOf`), the scale `s` and the bound `B`, `i = s * x` (`idxScale`, `s * (B - 1)`
below `idxCap i`), `0 < n ≤ s`, every slot in the region. -/
def slotsAt (S : SState) (p i : Sym) (d : Int) (n : Nat) :
    Option (Nat × Nat × Sym × Nat × Nat) :=
  match S.toPtr p, S.boundOf (idxScale i).1 with
  | some (r, o), some B =>
    match S.regions[r]? with
    | some sz =>
      if 0 ≤ o + d ∧ n ≤ (idxScale i).2 ∧ 0 < n ∧ 0 < B ∧
          (idxScale i).2 * (B - 1) < idxCap i ∧
          (o + d).toNat + (idxScale i).2 * (B - 1) + n ≤ sz then
        some (r, (o + d).toNat, (idxScale i).1, (idxScale i).2, B)
      else none
    | none => none
  | _, _ => none

/-- An indexed access of `n` bytes at `x + y + d` as slots, either of `x`, `y` the pointer. -/
def slots2 (S : SState) (x y : Sym) (d : Int) (n : Nat) : Option (Nat × Nat × Sym × Nat × Nat) :=
  match S.slotsAt x y d n with
  | some res => some res
  | none => S.slotsAt y x d n

/-- An indexed access of `n` bytes at `x + y + d` as slots (`slots2`), else, `x` a pointer `p` plus
an index `i`, at `p + (i + y) + d`. -/
def slots3 (S : SState) (x y : Sym) (d : Int) (n : Nat) : Option (Nat × Nat × Sym × Nat × Nat) :=
  match S.slots2 x y d n with
  | some res => some res
  | none =>
    match x with
    | .bin .add .W64 p i => S.slotsAt p (.bin .add .W64 i y) d n
    | _ => none

/-- An indexed access of `n` bytes at `a` as slots (`slotsAt`): a pointer plus an index or two,
possibly plus a literal. -/
def slots (S : SState) (a : Sym) (n : Nat) : Option (Nat × Nat × Sym × Nat × Nat) :=
  match a with
  | .bin .add .W64 (.bin .add .W64 x y) (.lit c) => S.slots3 x y (litInt c) n
  | .bin .add .W64 x y => S.slots3 x y 0 n
  | _ => none

/-- An indexed load as the conditional over the slots (`slotLoad`). -/
def loadSlots (S : SState) (a : Sym) (n : Nat) : Option Sym :=
  match S.slots a n with
  | some (r, o, x, s, B) => some (slotLoad S.mem r o s n x 0 (B - 1))
  | none => none

/-- An indexed store of `v` as a write to each slot (`slotWrite`). -/
def storeSlots (S : SState) (r o s n : Nat) (x v : Sym) (B : Nat) : SState :=
  { S with mem := (List.range B).map (slotWrite S.mem r o s n x v) ++ S.mem }

/-- `S` with the alias `x ↦ (r, o)`: `x`'s value is region `r`'s base plus `o` (a fact a proof
adds, `Match.withAlias`). -/
def withAlias (S : SState) (x : Sym) (r : Nat) (o : Int) : SState :=
  { S with aliases := (x, r, o) :: S.aliases }

/-- `S` with the bound `x < B` (a fact a proof adds, `Match.withBound`). -/
def withBound (S : SState) (x : Sym) (B : Nat) : SState :=
  { S with bounds := (x, B) :: S.bounds }

/-- Record symbolic initial bytes without adding a write to the block's footprint.
`Match.withKnownBytes` proves their contents in `env.mem0`; actual stores take precedence. -/
def withKnownBytes (S : SState) (r off n : Nat) (v : Sym) : SState :=
  { S with known := ⟨r, off, n, v⟩ :: S.known }

/-- The writes with `v`'s low `n` bytes at `o` in region `r`, dropping the writes it covers. -/
def store (S : SState) (r o n : Nat) (v : Sym) : SState :=
  { S with
    mem := ⟨r, o, n, v⟩ :: S.mem.filter fun w => !(w.r = r ∧ o ≤ w.off ∧ w.off + w.n ≤ o + n) }

/-- A load of `n` bytes at `a`: at a constant offset in a region, at an indexed offset in a
region where no write overlaps the bytes the index can reach, else over the slots of an index
with a bound (`loadSlots`). -/
def loadOne (S : SState) (a : Sym) (n : Nat) : Option Sym :=
  match S.access a n with
  | some (r, o) => some (loadSym (S.mem ++ S.known) r o n)
  | none =>
    match S.accessIdx a n with
    | some (r, o, i, M) =>
      if S.mem.all (fun w => w.r != r || w.off + w.n ≤ o || o + M + n ≤ w.off) then
        some (.loadx r o i n)
      else S.loadSlots a n
    | none => S.loadSlots a n

/-- A load of `n` bytes at `a` (`loadOne`); at a conditional address, the conditional of the
loads at its branches. -/
def loadAt (S : SState) (a : Sym) (n : Nat) : Option Sym :=
  match a.asIte with
  | some (c, x, y) => do
    let vx ← S.loadOne x n
    let vy ← S.loadOne y n
    some (mkIte c vx vy)
  | none => S.loadOne a n

/-- A store of the low `n` bytes of `v` at `a`: at a constant offset in a region, else to the
slots of an index with a bound (`storeSlots`). Refuses writes to `roRegions`. -/
def storeAt (S : SState) (a : Sym) (n : Nat) (v : Sym) : Option SState :=
  match S.access a n with
  | some (r, o) => if r ∈ S.roRegions then none else some (S.store r o n v)
  | none =>
    match S.slots a n with
    | some (r, o, x, s, B) => if r ∈ S.roRegions then none else some (S.storeSlots r o s n x v B)
    | none => none

/-- A register or memory operand of width `w` (`RegOrMem.interp`); its low `w` bits are the
value. -/
def readRM (S : SState) {w : Width} : RegOrMem w → Option Sym
  | .reg r => S.getR r
  | .mem a => do
    let x ← S.addr a
    S.loadAt x w.bytes

/-- An operand of width `w` (`Operand.interp`); its low `w` bits are the value. -/
def readOp (S : SState) {w : Width} : Operand w → Option Sym
  | .regOrMem o => S.readRM o
  | .imm c => constSym c

/-- A write of width `w` of a value already zero-extended to a destination (`MachineData.set`). -/
def writeDst (S : SState) {w : Width} (d : Dst w) (u : Sym) : Option SState :=
  match d with
  | .reg r => S.setR r u
  | .mem a => do
    let x ← S.addr a
    S.storeAt x w.bytes u

/-- A shift count (`ShiftCountExpr.interp`); its low byte is the count. -/
def count (S : SState) : ShiftCountExpr → Option Sym
  | .cl => S.reg .rcx
  | .imm8 c => do
    let k ← constInt c
    some (.lit k.toBitVec.toNat)

/-- Bit offsets use the full operand-width register, but only the immediate's low byte, which has
the immediate's value modulo the width. A memory offset is not supported. -/
def bitOffset (S : SState) {w : Width} : Operand w → Option Sym
  | .regOrMem (.reg r) => S.getR r
  | .regOrMem (.mem _) => none
  | .imm c => (constSym c).map (truncTo .W8)

/-- Resolve direct and indirect control targets without guessing concrete addresses. -/
def target (S : SState) : RelRegOrMem → Option Label
  | .rel c => relTarget (.rel c)
  | .reg r => do
    let v ← S.getR r
    asLabel v
  | .mem a => do
    let v ← S.readRM (.mem a : RegOrMem .W64)
    asLabel v

/-- The value of an indirect control target: a register's, or the 8 bytes at an address
(`RelRegOrMem.interp` of `.reg` and `.mem`), as a symbolic value; none for a relative target. -/
def targetVal (S : SState) : RelRegOrMem → Option Sym
  | .rel _ => none
  | .reg r => S.getR r
  | .mem a => S.readRM (.mem a : RegOrMem .W64)

end SState

/-- An 8-bit immediate (`(imm.interp p).toBitVec.take 8`). -/
def imm8 (c : ConstExpr) : Option (BitVec 8) := (constInt c).map fun k => k.toBitVec.take 8

/-! ## Instructions -/

/-- The result of a step that falls through. -/
abbrev fall (S : SState) : Option (SState × Exit) := some (S, .fall)

namespace Step
variable {w : Width}

/-- `MOV dst, src`. -/
def mov (dst : Dst w) (src : Operand w) (S : SState) : Option (SState × Exit) := do
  let v ← S.readOp src
  let S' ← S.writeDst dst (truncTo w v)
  fall S'

/-- `MOVZX`/`MOVSX dst, src` with `op` the extension. -/
def movx (op : UnOp) {w' : Width} (dst : Dst w) (src : RegOrMem w') (S : SState) :
    Option (SState × Exit) := do
  let v ← S.readRM src
  let S' ← S.writeDst dst (mkUn op w v)
  fall S'

/-- `LEA dst, a`. -/
def lea (dst : Reg w) (a : AddrExpr) (S : SState) : Option (SState × Exit) := do
  let x ← S.addr a
  let S' ← S.setR dst (truncTo w x)
  fall S'

/-- `PUSH src`. -/
def push (src : Operand w) (S : SState) : Option (SState × Exit) := do
  let v ← S.readOp src
  let sp ← S.reg .rsp
  let sp' := mkSub64 sp (.lit w.bytes)
  let S' ← (S.setReg .rsp (some sp')).storeAt sp' w.bytes v
  fall S'

/-- `POP dst`. -/
def pop (dst : Dst w) (S : SState) : Option (SState × Exit) := do
  let sp ← S.reg .rsp
  let v ← S.loadAt sp w.bytes
  let S' ← (S.setReg .rsp (some (mkAdd64 sp (.lit w.bytes)))).writeDst dst v
  fall S'

/-- `SETcc dst`. -/
def setcc (cc : CondCode) (dst : Dst w) (S : SState) : Option (SState × Exit) := do
  let c ← condSym cc S.flags
  let S' ← S.writeDst dst (mkIte c (.lit 1) (.lit 0))
  fall S'

/-- `CMOVcc dst, src`. -/
def cmovcc (cc : CondCode) (dst : Reg w) (src : RegOrMem w) (S : SState) :
    Option (SState × Exit) := do
  let v ← S.readRM src
  let c ← condSym cc S.flags
  let old ← S.getR dst
  let S' ← S.setR dst (mkIte c (truncTo w v) (truncTo w old))
  fall S'

/-- `ADD dst, src`. -/
def add (dst : Dst w) (src : Operand w) (S : SState) : Option (SState × Exit) := do
  let a ← S.readOp src
  let b ← S.readRM dst
  let S' ← (S.setFlags (addFlags w a b)).writeDst dst (mkBin .add w a b)
  fall S'

/-- `SUB dst, src`. -/
def sub (dst : Dst w) (src : Operand w) (S : SState) : Option (SState × Exit) := do
  let a ← S.readOp src
  let b ← S.readRM dst
  let S' ← (S.setFlags (subFlags w b a)).writeDst dst (mkBin .sub w b a)
  fall S'

/-- `AND`/`OR`/`XOR dst, src`. -/
def logic (op : BinOp) (dst : Dst w) (src : Operand w) (S : SState) : Option (SState × Exit) := do
  let a ← S.readRM dst
  let b ← S.readOp src
  let v := mkBin op w a b
  let S' ← (S.setFlags (logicFlags w v)).writeDst dst v
  fall S'

/-- `CMP a, b`. -/
def cmp (a : RegOrMem w) (b : Operand w) (S : SState) : Option (SState × Exit) := do
  let x ← S.readRM a
  let y ← S.readOp b
  fall (S.setFlags (subFlags w x y))

/-- `TEST a, b`. -/
def test (a : RegOrMem w) (b : Operand w) (S : SState) : Option (SState × Exit) := do
  let x ← S.readRM a
  let y ← S.readOp b
  fall (S.setFlags (logicFlags w (mkBin .and w x y)))


/-- `BT`: CF is the selected bit, ZF is preserved, all other tracked flags are unknown. -/
def bt (base : Reg w) (offset : Operand w) (S : SState) : Option (SState × Exit) :=
  if w == .W8 then none else do
    let a ← S.getR base
    let b ← S.bitOffset offset
    fall (S.setFlags ⟨some (mkCmp .bit w a b), S.flags.zf, none, none⟩)

/-- `BTS` has `BT`'s flags and sets the selected bit in the base register. -/
def bts (base : Reg w) (offset : Operand w) (S : SState) : Option (SState × Exit) :=
  if w == .W8 then none else do
    let a ← S.getR base
    let b ← S.bitOffset offset
    let S' ← (S.setFlags ⟨some (mkCmp .bit w a b), S.flags.zf, none, none⟩).setR base
      (mkBin .bts w a b)
    fall S'

/-- `INC dst`. -/
def inc (dst : RegOrMem w) (S : SState) : Option (SState × Exit) := do
  let a ← S.readRM dst
  let v := mkBin .add w a (.lit 1)
  let S' ← (S.setFlags (resultFlags w v S.flags.cf (some (mkCmp .incV w a a)))).writeDst dst v
  fall S'

/-- `DEC dst`. -/
def dec (dst : RegOrMem w) (S : SState) : Option (SState × Exit) := do
  let a ← S.readRM dst
  let v := mkBin .sub w a (.lit 1)
  let S' ← (S.setFlags (resultFlags w v S.flags.cf (some (mkCmp .decV w a a)))).writeDst dst v
  fall S'

/-- `NEG dst`. -/
def neg (dst : RegOrMem w) (S : SState) : Option (SState × Exit) := do
  let a ← S.readRM dst
  let v := mkUn .neg w a
  let S' ← (S.setFlags (resultFlags w v (some (mkNot (mkCmp .eq w a (.lit 0))))
    (some (mkCmp .negV w a a)))).writeDst dst v
  fall S'

/-- `NOT dst`. -/
def not (dst : Dst w) (S : SState) : Option (SState × Exit) := do
  let a ← S.readRM dst
  let S' ← S.writeDst dst (mkUn .not w a)
  fall S'

/-- `IMUL` with two or three operands; its flags unknown. -/
def imul (dst : Option (Dst w)) (src1 : RegOrMem w) (src2 : Operand w) (S : SState) :
    Option (SState × Exit) := do
  let a ← S.readRM src1
  let b ← S.readOp src2
  let S' ← S.writeDst (dst.getD src1) (mkBin .mul w a b)
  fall (S'.setFlags unknownFlags)

/-- One-operand `MUL src` at a width other than 8 bits (`mul`): RDX:RAX the product of RAX and
`src`; CF and OF whether the high halfLane is nonzero, the other flags unknown. -/
def mulW (src : RegOrMem w) (S : SState) : Option (SState × Exit) := do
  let a ← S.getR (.low .rax w)
  let b ← S.readRM src
  let S₁ ← S.setR (.low .rax w) (mkBin .mul w a b)
  let S₂ ← S₁.setR (.low .rdx w) (mkBin .mulhi w a b)
  let c := mkCmp .mulC w a b
  fall (S₂.setFlags ⟨some c, none, none, some c⟩)

/-- One-operand `MUL src`; not at 8 bits (which writes AX). -/
def mul (src : RegOrMem w) (S : SState) : Option (SState × Exit) :=
  match w with
  | .W8 => none
  | _ => mulW src S

/-- The carry flag as a value, `1` or `0`. -/
def carryBit (c : SBool) : Sym := mkIte c (.lit 1) (.lit 0)

/-- `ADC dst, src`, with the carry flag known. -/
def adc (dst : Dst w) (src : Operand w) (S : SState) : Option (SState × Exit) := do
  let a ← S.readOp src
  let b ← S.readRM dst
  let c ← S.flags.cf
  let v := mkBin .add w (mkBin .add w a b) (carryBit c)
  let S' ← (S.setFlags (resultFlags w v (some (mkIteB c (mkCmp (.adcC true) w a b)
    (mkCmp (.adcC false) w a b))) (some (mkIteB c (mkCmp (.adcV true) w a b)
    (mkCmp (.adcV false) w a b))))).writeDst dst v
  fall S'

/-- `SBB dst, src`, with the carry flag known. -/
def sbb (dst : Dst w) (src : Operand w) (S : SState) : Option (SState × Exit) := do
  let a ← S.readOp src
  let b ← S.readRM dst
  let c ← S.flags.cf
  let v := mkBin .sub w (mkBin .sub w b a) (carryBit c)
  let S' ← (S.setFlags (resultFlags w v (some (mkIteB c (mkCmp (.sbbC true) w b a)
    (mkCmp (.sbbC false) w b a))) (some (mkIteB c (mkCmp (.sbbV true) w b a)
    (mkCmp (.sbbV false) w b a))))).writeDst dst v
  fall S'

/-- A shift or rotation `op dst, count`; its flags `shiftFlags`. -/
def shift (op : BinOp) (rot : Bool) (dst : Dst w) (c : ShiftCountExpr) (S : SState) :
    Option (SState × Exit) := do
  let a ← S.readRM dst
  let n ← S.count c
  let v := mkBin op w a n
  let S' ← (S.setFlags (shiftFlags S.flags op rot w a v n)).writeDst dst v
  fall S'

/-- `SHLD`/`SHRD dst, src, count` at 32 or 64 bits; the flags unknown. -/
def shiftD (op : TernOp) (dst : Dst w) (src : Reg w) (c : ShiftCountExpr) (S : SState) :
    Option (SState × Exit) :=
  match w with
  | .W32 | .W64 => do
    let a ← S.readRM dst
    let b ← S.getR src
    let n ← S.count c
    let S' ← (S.setFlags unknownFlags).writeDst dst (.tern op w a b n)
    fall S'
  | _ => none

/-- `BSWAP dst` at 32 or 64 bits. -/
def bswap (dst : Reg w) (S : SState) : Option (SState × Exit) :=
  match w with
  | .W32 | .W64 => do
    let a ← S.getR dst
    let S' ← S.setR dst (mkUn .bswap w a)
    fall S'
  | _ => none

/-- `SHLX`/`SHRX`/`SARX dst, src, cnt`; the flags unchanged. -/
def shiftX (op : BinOp) (dst : Reg w) (src : RegOrMem w) (cnt : Reg w) (S : SState) :
    Option (SState × Exit) := do
  let a ← S.readRM src
  let n ← S.getR cnt
  let S' ← S.setR dst (mkBin op w a n)
  fall S'

/-- `PDEP`/`PEXT dst, src, mask`; the flags unchanged. -/
def bitsX (op : BinOp) (dst src : Reg w) (mask : RegOrMem w) (S : SState) :
    Option (SState × Exit) := do
  let m ← S.readRM mask
  let a ← S.getR src
  let S' ← S.setR dst (mkBin op w a m)
  fall S'

/-- `BZHI dst, src, index`: CF whether the index's low byte is at least the width, OF clear, ZF and SF
of the result. -/
def bzhi (dst : Reg w) (src : RegOrMem w) (index : Reg w) (S : SState) : Option (SState × Exit) := do
  let a ← S.readRM src
  let n ← S.getR index
  let v := mkBin .bzhi w a n
  let S' ← (S.setFlags (resultFlags w v (some (mkNot (mkCmp .ult .W8 n (.lit w.bits))))
    (some (.lit false)))).setR dst v
  fall S'

/-- `RORX dst, src, imm`; the flags unchanged. -/
def rorx (dst : Reg w) (src : RegOrMem w) (imm : ConstExpr) (S : SState) :
    Option (SState × Exit) := do
  let a ← S.readRM src
  let k ← imm8 imm
  let S' ← S.setR dst (mkBin .ror w a (.lit k.toNat))
  fall S'

/-- `ANDN dst, src1, src2`: CF and OF clear, ZF and SF of the result. -/
def andn (dst src1 : Reg w) (src2 : RegOrMem w) (S : SState) : Option (SState × Exit) := do
  let b ← S.readRM src2
  let a ← S.getR src1
  let v := mkBin .and w (mkUn .not w a) b
  let S' ← (S.setFlags (logicFlags w v)).setR dst v
  fall S'

/-- `MULX hi, lo, src`: `lo` then `hi` the halves of the product of `src` and RDX; the flags
unchanged. -/
def mulx (hi lo : Reg w) (src : RegOrMem w) (S : SState) : Option (SState × Exit) := do
  let a ← S.readRM src
  let b ← S.getR (.low .rdx w)
  let S₁ ← S.setR lo (mkBin .mul w a b)
  let S₂ ← S₁.setR hi (mkBin .mulhi w a b)
  fall S₂

/-- `POPCNT dst, src` and `LZCNT dst, src` (`op` `popcnt` or `clz`); the flags unknown. -/
def count (op : UnOp) (dst : Reg w) (src : RegOrMem w) (S : SState) : Option (SState × Exit) := do
  let a ← S.readRM src
  let S' ← (S.setFlags unknownFlags).setR dst (mkUn op w a)
  fall S'

/-- `BSR dst, src` at 32 or 64 bits: the index of the highest set bit; for a zero source `dst` is as it was
(a 32-bit destination keeps its upper half too) and ZF is set; the other flags are unknown. -/
def bsr (dst : Reg w) (src : RegOrMem w) (S : SState) : Option (SState × Exit) :=
  match w with
  | .W32 | .W64 => do
    let a ← S.readRM src
    let old ← S.getR dst
    let c := mkCmp .eq w a (.lit 0)
    let S' ← (S.setFlags ⟨none, some c, none, none⟩).setR dst (mkIte c old (mkUn .bsr w a))
    fall S'
  | _ => none

/-- `LOCK INC`/`LOCK DEC` of `w` bits of memory at `a`: as `INC`/`DEC` of the word (the lock does not
matter to one thread). -/
def lockIncDec (w : Width) (inc : Bool) (a : AddrExpr) (S : SState) : Option (SState × Exit) := do
  let x ← S.addr a
  let old ← S.loadAt x w.bytes
  let v := mkBin (if inc then .add else .sub) w old (.lit 1)
  let S' ← S.storeAt x w.bytes v
  fall (S'.setFlags (resultFlags w v S.flags.cf (some (mkCmp (if inc then .incV else .decV) w old old))))

/-- `LOCK XADD src, a`: the word at `a` plus `src` stored there, `src` the old word, the flags unknown
(one thread: the lock does not matter). -/
def lockXadd (src : Reg w) (a : AddrExpr) (S : SState) : Option (SState × Exit) := do
  let x ← S.addr a
  let old ← S.loadAt x w.bytes
  let v ← S.getR src
  let S' ← S.storeAt x w.bytes (mkBin .add w old v)
  let S'' ← (S'.setFlags unknownFlags).setR src old
  fall S''

/-- `LOCK CMPXCHG src, a` when RAX is, symbolically, the word at `a` (the exchange succeeds): `src`
stored there, ZF set, the other flags unknown; none unless the word and RAX are the same value. -/
def lockCmpxchgEq (src : Reg w) (a : AddrExpr) (S : SState) : Option (SState × Exit) := do
  let x ← S.addr a
  let acc ← S.getR (.low .rax w)
  let old ← S.loadAt x w.bytes
  let v ← S.getR src
  if acc = old then
    let S' ← S.storeAt x w.bytes v
    fall (S'.setFlags { cf := none, zf := some (.lit true), sf := none, of := none })
  else none

/-- `LOCK CMPXCHG src, a` in general: two states and the condition `c` that RAX is the word at `a`. Where
`c` holds, `src` is stored there and ZF is set; where not, memory is as it was, RAX is the word
(zero-extended at 32 bits) and ZF is clear. The other flags are unknown. -/
def lockCmpxchgFork (src : Reg w) (a : AddrExpr) (S : SState) : Option (SState × SState × SBool) := do
  let x ← S.addr a
  let acc ← S.getR (.low .rax w)
  let old ← S.loadAt x w.bytes
  let v ← S.getR src
  let St ← S.storeAt x w.bytes v
  let Sf ← S.setR (.low .rax w) old
  some (St.setFlags { cf := none, zf := some (.lit true), sf := none, of := none },
    Sf.setFlags { cf := none, zf := some (.lit false), sf := none, of := none }, mkCmp .eq w acc old)

/-- `XCHG src, (a)`: the word at `a` to `src`, `src` to the word (atomic without a lock prefix). -/
def xchgMem (a : AddrExpr) (src : Reg w) (S : SState) : Option (SState × Exit) := do
  let x ← S.addr a
  let old ← S.loadAt x w.bytes
  let v ← S.getR src
  let S' ← S.storeAt x w.bytes v
  let S'' ← S'.setR src old
  fall S''

/-- `BLSR dst, src`: `a & (a - 1)`; CF whether the source is zero, OF clear, ZF and SF of the result. -/
def blsr (dst : Reg w) (src : RegOrMem w) (S : SState) : Option (SState × Exit) := do
  let a ← S.readRM src
  let v := mkBin .and w a (mkBin .sub w a (.lit 1))
  let S' ← (S.setFlags (resultFlags w v (some (mkCmp .eq w a (.lit 0))) (some (.lit false)))).setR dst v
  fall S'

/-- `CALL`: resolve the target before pushing the return address (`Sym.retAddr`). -/
def call (t : RelRegOrMem) (S : SState) : Option (SState × Exit) := do
  let l ← S.target t
  let sp ← S.reg .rsp
  let sp' := mkSub64 sp (.lit 8)
  let S' ← (S.setReg .rsp (some sp')).storeAt sp' 8 .retAddr
  some (S', .call l)

/-- `CALL` to a target that is a symbolic value `v` (not a label): the return address pushed, `v`
the address called. -/
def callVal (t : RelRegOrMem) (S : SState) : Option (SState × Sym) := do
  let v ← S.targetVal t
  let sp ← S.reg .rsp
  let sp' := mkSub64 sp (.lit 8)
  let S' ← (S.setReg .rsp (some sp')).storeAt sp' 8 .retAddr
  some (S', v)

/-- `JMP` to a target that is a symbolic value. -/
def jmpVal (t : RelRegOrMem) (S : SState) : Option Sym := S.targetVal t

/-- `RET`: to the address popped. -/
def ret (S : SState) : Option (SState × Exit) := do
  let sp ← S.reg .rsp
  let a ← S.loadAt sp 8
  some (S.setReg .rsp (some (mkAdd64 sp (.lit 8))), .ret a)

end Step

/-- One instruction's symbolic step (64-bit addresses). -/
def stepOp : {w : Width} → Operation w → SState → Option (SState × Exit)
  | _, .mov dst src, S => Step.mov dst src S
  | _, .movzx (w' := w') dst src, S => Step.movx (.zext w') dst src S
  | _, .movsx (w' := w') dst src, S => Step.movx (.sext w') dst src S
  | _, .push src, S => Step.push src S
  | _, .pop dst, S => Step.pop dst S
  | _, .setcc cc dst, S => Step.setcc cc dst S
  | _, .cmovcc cc dst src, S => Step.cmovcc cc dst src S
  | _, .lea dst a, S => Step.lea dst a S
  | _, .add dst src, S => Step.add dst src S
  | _, .sub dst src, S => Step.sub dst src S
  | _, .adc dst src, S => Step.adc dst src S
  | _, .sbb dst src, S => Step.sbb dst src S
  | _, .and dst src, S => Step.logic .and dst src S
  | _, .or dst src, S => Step.logic .or dst src S
  | _, .xor dst src, S => Step.logic .xor dst src S
  | _, .cmp a b, S => Step.cmp a b S
  | _, .test a b, S => Step.test a b S
  | _, .bt (.reg base) offset, S => Step.bt base offset S
  | _, .bts (.reg base) offset, S => Step.bts base offset S
  | _, .inc dst, S => Step.inc dst S
  | _, .dec dst, S => Step.dec dst S
  | _, .neg dst, S => Step.neg dst S
  | _, .not dst, S => Step.not dst S
  | _, .imul dst src1 src2, S => Step.imul dst src1 src2 S
  | _, .mul src, S => Step.mul src S
  | _, .shl dst c, S => Step.shift .shl false dst c S
  | _, .shr dst c, S => Step.shift .shr false dst c S
  | _, .sar dst c, S => Step.shift .sar false dst c S
  | _, .rol dst c, S => Step.shift .rol true dst c S
  | _, .ror dst c, S => Step.shift .ror true dst c S
  | _, .shld dst src c, S => Step.shiftD .shld dst src c S
  | _, .shrd dst src c, S => Step.shiftD .shrd dst src c S
  | _, .bswap dst, S => Step.bswap dst S
  | w, .lock .inc a, S => Step.lockIncDec w true a S
  | w, .lock .dec a, S => Step.lockIncDec w false a S
  | _, .lock (.cmpxchg src) a, S => Step.lockCmpxchgEq src a S
  | _, .lock (.xadd src) a, S => Step.lockXadd src a S
  | _, .xchg (.mem a) src, S => Step.xchgMem a src S
  | _, .pause, S => fall S
  | _, .fence _, S => fall S
  | _, .shlx dst src cnt, S => Step.shiftX .shl dst src cnt S
  | _, .shrx dst src cnt, S => Step.shiftX .shr dst src cnt S
  | _, .sarx dst src cnt, S => Step.shiftX .sar dst src cnt S
  | _, .rorx dst src imm, S => Step.rorx dst src imm S
  | _, .bzhi dst src index, S => Step.bzhi dst src index S
  | _, .pdep dst src mask, S => Step.bitsX .pdep dst src mask S
  | _, .pext dst src mask, S => Step.bitsX .pext dst src mask S
  | _, .andn dst src1 src2, S => Step.andn dst src1 src2 S
  | _, .mulx hi lo src, S => Step.mulx hi lo src S
  | _, .popcnt dst src, S => Step.count .popcnt dst src S
  | _, .lzcnt dst src, S => Step.count .clz dst src S
  | _, .tzcnt dst src, S => Step.count .ctz dst src S
  | _, .bsr dst src, S => Step.bsr dst src S
  | _, .blsr dst src, S => Step.blsr dst src S
  | _, .jcc cc l, S => do
    let c ← condSym cc S.flags
    some (S, .cond c l)
  | _, .jmp t, S => do
    let l ← S.target t
    some (S, .jump l)
  | _, .call t, S => Step.call t S
  | _, .ret, S => Step.ret S
  | _, .nop, S => fall S
  | _, _, _ => none

/-! ## Vector values

A vector value is the list of its 64-bit lanes, lowest first (`vlaneAt`, zero past the list). The
builders below give the lanes of a result: lane by lane (`zipL`, `zip3L`), dword by dword through
the 32-bit halves of the lanes (`dword`, `ofDwords`, `zip32`, `map32`), or picked from the lanes of
the operands (`mkLanes`). -/

/-- The 64-bit lanes of a vector width. -/
def vlanes : AvxWidth → Nat
  | .W128 => 2
  | .W256 => 4
  | .W512 => 8

/-- The `n` lanes `f 0`, ..., `f (n - 1)`. -/
def mkLanes (n : Nat) (f : Nat → Sym) : List Sym := (List.range n).map f

/-- The 32-bit halfLane `h` of a 64-bit lane (`0` the low one), zero-extended. -/
def halfLane (x : Sym) : Nat → Sym
  | 0 => mkUn .trunc .W32 x
  | _ => mkBin .shr .W64 x (.lit 32)

/-- Dword `k` of the lanes `ls`, zero-extended. -/
def dword (ls : List Sym) (k : Nat) : Sym := halfLane (vlaneAt ls (k / 2)) (k % 2)

/-- The 64-bit lane of the dwords `lo` and `hi` (their low 32 bits). -/
def join32 (lo hi : Sym) : Sym :=
  mkBin .or .W64 (mkUn .trunc .W32 lo) (mkBin .shl .W64 hi (.lit 32))

/-- The `n` lanes whose dword `k` is the low 32 bits of `f k`. -/
def ofDwords (n : Nat) (f : Nat → Sym) : List Sym :=
  mkLanes n fun j => join32 (f (2 * j)) (f (2 * j + 1))

/-- `n` lanes, lane `j` of `a` and `b` combined by `f`. -/
def zipL (n : Nat) (f : Sym → Sym → Sym) (a b : List Sym) : List Sym :=
  mkLanes n fun j => f (vlaneAt a j) (vlaneAt b j)

/-- `n` lanes, lane `j` of `a`, `b` and `c` combined by `f`. -/
def zip3L (n : Nat) (f : Sym → Sym → Sym → Sym) (a b c : List Sym) : List Sym :=
  mkLanes n fun j => f (vlaneAt a j) (vlaneAt b j) (vlaneAt c j)

/-- `n` lanes, dword `k` of `a` and `b` combined by `f`. -/
def zip32 (n : Nat) (f : Sym → Sym → Sym) (a b : List Sym) : List Sym :=
  ofDwords n fun k => f (dword a k) (dword b k)

/-- `n` lanes, dword `k` of `a` mapped by `f`. -/
def map32 (n : Nat) (f : Sym → Sym) (a : List Sym) : List Sym :=
  ofDwords n fun k => f (dword a k)

/-- `n` lanes, lane `j` of `a` mapped by `f`. -/
def mapL (n : Nat) (f : Sym → Sym) (a : List Sym) : List Sym :=
  mkLanes n fun j => f (vlaneAt a j)

/-- A 64-bit lane shifted left by the count `c`, zero from a count of 64 (`VPSLLQ`). -/
def shlLane (c : Nat) (x : Sym) : Sym := if c < 64 then mkBin .shl .W64 x (.lit c) else .lit 0

/-- A 64-bit lane shifted right by the count `c`, zero from a count of 64 (`VPSRLQ`). -/
def shrLane (c : Nat) (x : Sym) : Sym := if c < 64 then mkBin .shr .W64 x (.lit c) else .lit 0

/-- A lane of `VPMULUDQ`: the product of the low dwords of the two lanes, as a qword. -/
def muludqLane (x y : Sym) : Sym :=
  mkBin .mul .W64 (mkBin .and .W64 x (.lit 0xffffffff)) (mkBin .and .W64 y (.lit 0xffffffff))

/-- Lane `x` of `VPSRLVQ` shifted by the whole of the lane `c`: zero from 64. -/
def srlvLane (x c : Sym) : Sym := mkIte (mkCmp .ult .W64 c (.lit 64)) (mkBin .shr .W64 x c) (.lit 0)

/-- Lane `x` of `VPSLLVQ` shifted left by the whole of the lane `c`: zero from 64. -/
def sllvLane (x c : Sym) : Sym := mkIte (mkCmp .ult .W64 c (.lit 64)) (mkBin .shl .W64 x c) (.lit 0)

/-- `~~~x &&& y` of two 64-bit lanes (`VPANDN`). -/
def andnLane (x y : Sym) : Sym := mkBin .and .W64 (mkUn .not .W64 x) y

/-- The first `n` lanes of `ls` are all zero. -/
def allZero (n : Nat) (ls : List Sym) : SBool :=
  (List.range n).foldr (fun j acc => .and (.cmp .eq .W64 (vlaneAt ls j) (.lit 0)) acc) (.lit true)

/-- Byte `t` of a number. -/
def byteAt (c t : Nat) : Nat := c / 2 ^ (8 * t) % 256

/-- The literals of the lanes, if each is one. -/
def litLanes : List Sym → Option (List Nat)
  | [] => some []
  | x :: xs => do
    let c ← x.asLit
    let cs ← litLanes xs
    some (c :: cs)

/-- The source byte that byte `p` of a byte shuffle with the mask lanes `ms` picks
(`BitVec.shuffleBytes`): byte `16 (p / 16) + idx % 16` for the mask's byte `idx`, none (a zero
byte) if `idx`'s top bit is set. -/
def shufSrc (ms : List Nat) (p : Nat) : Option Nat :=
  let idx := byteAt (ms.getD (p / 8) 0) (p % 8)
  if idx < 128 then some (16 * (p / 16) + idx % 16) else none

/-- Byte `k` of the lanes `a`, zero-extended. -/
def laneByte (a : List Sym) (k : Nat) : Sym := mkBytes (vlaneAt a (k / 8)) (k % 8) 1

/-- Byte `t` of lane `j` of a byte shuffle of `a` put in place in `acc`. -/
def shufStep (a : List Sym) (ms : List Nat) (j : Nat) (acc : Sym) (t : Nat) : Sym :=
  match shufSrc ms (8 * j + t) with
  | some k => mkBin .or .W64 acc (mkBin .shl .W64 (laneByte a k) (.lit (8 * t)))
  | none => acc

/-- Lane `j` of a byte shuffle of `a`, its bytes put in place one by one. -/
def shufBytesLane (a : List Sym) (ms : List Nat) (j : Nat) : Sym :=
  (List.range 8).foldl (shufStep a ms j) (.lit 0)

/-- Whether byte `t` of lane `j` of a byte shuffle is byte `(r + t) % 8` of lane `L`. -/
def shufRot (ms : List Nat) (j L r : Nat) : Bool :=
  (List.range 8).all fun t => shufSrc ms (8 * j + t) == some (8 * L + (r + t) % 8)

/-- Lane `j` of a byte shuffle of `a` with the mask lanes `ms`: a rotation of one lane of `a`
where the shuffle is one (the rotations `VPSHUFB` does by a constant mask), else its bytes. -/
def shufLane (a : List Sym) (ms : List Nat) (j : Nat) : Sym :=
  match shufSrc ms (8 * j) with
  | some k =>
    if shufRot ms j (k / 8) (k % 8) then
      if k % 8 = 0 then vlaneAt a (k / 8)
      else mkBin .ror .W64 (vlaneAt a (k / 8)) (.lit (8 * (k % 8)))
    else shufBytesLane a ms j
  | none => shufBytesLane a ms j

/-- The conditional chain `idx = n - 1 ? f (n - 1) : idx = n - 2 ? ... : 0`: `f idx` for `idx < n`. -/
def pickByte (idx : Sym) (f : Nat → Sym) : Nat → Sym
  | 0 => .lit 0
  | n + 1 => mkIte (mkCmp .eq .W64 idx (.lit n)) (f n) (pickByte idx f n)

/-- Byte `p` of a byte shuffle of the table lanes `a` by any mask lanes `m`, zero-extended: zero where
the mask byte's top bit is set, else the table byte its low four bits pick in the 16-byte block. -/
def shufByteSym (a m : List Sym) (p : Nat) : Sym :=
  let mb := laneByte m p
  mkIte (mkCmp .ult .W64 mb (.lit 128))
    (pickByte (mkBin .and .W64 mb (.lit 15)) (fun t => laneByte a (16 * (p / 16) + t)) 16) (.lit 0)

/-- Lane `j` of a vector whose byte `p` is the value `f p` (zero-extended): its bytes put in place. -/
def assembleLane (f : Nat → Sym) (j : Nat) : Sym :=
  (List.range 8).foldl
    (fun acc t => mkBin .or .W64 acc (mkBin .shl .W64 (f (8 * j + t)) (.lit (8 * t))))
    (.lit 0)

/-- Byte `p` of `VPCMPEQB`'s result, zero-extended: `0xff` where the bytes `p` of `a` and `b` are
equal, else zero. -/
def cmpeqByteSym (a b : List Sym) (p : Nat) : Sym :=
  mkIte (mkCmp .eq .W64 (laneByte a p) (laneByte b p)) (.lit 0xff) (.lit 0)

/-- Byte `p` of `BitVec.alignBytes hi lo imm` (`c` the immediate), zero-extended: within each 16-byte block,
`hi` above `lo`, shifted right by `c` bytes. -/
def alignByteSym (hi lo : List Sym) (c : Nat) (p : Nat) : Sym :=
  if p % 16 + c < 16 then laneByte lo (16 * (p / 16) + (p % 16 + c))
  else if p % 16 + c < 32 then laneByte hi (16 * (p / 16) + (p % 16 + c) - 16)
  else .lit 0

/-- Qword lane `j` of `BitVec.alignBytes hi lo imm` for `imm = 8 c'`: within each 128-bit block the
qword `j % 2 + c'` of `lo` then `hi`, the source lane as it is; zero shifted in past them. -/
def alignQLane (hi lo : List Sym) (c' j : Nat) : Sym :=
  if j % 2 + c' < 2 then vlaneAt lo (2 * (j / 2) + (j % 2 + c'))
  else if j % 2 + c' < 4 then vlaneAt hi (2 * (j / 2) + (j % 2 + c') - 2)
  else .lit 0

/-- The lanes of `VPALIGNR` and `VPSRLDQ` (`BitVec.alignBytes`): a shift by whole qwords moves the lanes
as they are (`alignQLane`), any other is built byte by byte. -/
def alignBLanes (k : Nat) (hi lo : List Sym) (c : Nat) : List Sym :=
  if c % 8 = 0 then mkLanes k (alignQLane hi lo (c / 8))
  else mkLanes k (assembleLane (alignByteSym hi lo c))

/-- The lanes of `VPCMPEQB` of the lanes `a` and `b`. -/
def cmpeqBLanes (k : Nat) (a b : List Sym) : List Sym :=
  mkLanes k (assembleLane (cmpeqByteSym a b))

/-- Byte `p` of `VPCMPGTB`'s result, zero-extended: `0xff` where the signed byte `p` of `a` is
greater than that of `b`, else zero. The signed order of bytes is the unsigned order of the bytes with
their top bit flipped. -/
def cmpgtByteSym (a b : List Sym) (p : Nat) : Sym :=
  mkIte (mkCmp .ult .W8 (mkBin .xor .W64 (laneByte b p) (.lit 0x80))
    (mkBin .xor .W64 (laneByte a p) (.lit 0x80))) (.lit 0xff) (.lit 0)

/-- The lanes of `VPCMPGTB` of the lanes `a` and `b`. -/
def cmpgtBLanes (k : Nat) (a b : List Sym) : List Sym :=
  mkLanes k (assembleLane (cmpgtByteSym a b))

/-- A qword lane of `VPCMPEQQ`: all ones where the qwords are equal. -/
def cmpeqQ (x y : Sym) : Sym := mkIte (mkCmp .eq .W64 x y) (.lit 18446744073709551615) (.lit 0)

/-- A qword lane of `VPCMPGTQ`: all ones where the signed qword `x` is greater than `y`. The signed
order of qwords is the unsigned order of the qwords plus `2^63`, their top bit flipped. -/
def cmpgtQ (x y : Sym) : Sym :=
  mkIte (mkCmp .ult .W64 (mkBin .add .W64 y (.lit 0x8000000000000000))
    (mkBin .add .W64 x (.lit 0x8000000000000000))) (.lit 18446744073709551615) (.lit 0)

/-- A qword lane of `VBLENDVPD`: `b` where the top bit of the mask lane `c` is set, else `a`. -/
def blendvQ (a b c : Sym) : Sym := mkIte (mkCmp .ult .W64 c (.lit 0x8000000000000000)) a b

/-- A dword of `VBLENDVPS`: `b` where the top bit of the mask dword `c` is set, else `a`. -/
def blendvD (a b c : Sym) : Sym := mkIte (mkCmp .ult .W32 c (.lit 0x80000000)) a b

/-- The lanes of `VBLENDVPD` (`n` 64) and `VBLENDVPS` (`n` 32) of the lanes `a`, `b` and the mask
lanes `c`. -/
def blendvLanes (n : Width) (k : Nat) (a b c : List Sym) : Option (List Sym) :=
  match n with
  | .W64 => some (zip3L k blendvQ a b c)
  | .W32 => some (ofDwords k fun i => blendvD (dword a i) (dword b i) (dword c i))
  | _ => none

/-- The byte `t` (zero-extended) in each of the eight bytes of a lane. -/
def rep8 (t : Sym) : Sym :=
  let u := mkBin .or .W64 t (mkBin .shl .W64 t (.lit 8))
  let v := mkBin .or .W64 u (mkBin .shl .W64 u (.lit 16))
  mkBin .or .W64 v (mkBin .shl .W64 v (.lit 32))

/-- The mask of the top bits of the first `n` bytes of the lanes `ls` (`VPMOVMSKB`): bit `p` is the top
bit of byte `p`. -/
def movmskB (n : Nat) (ls : List Sym) : Sym :=
  (List.range n).foldl
    (fun acc p => mkBin .or .W64 acc (mkBin .shl .W64 (mkBin .shr .W64 (laneByte ls p) (.lit 7)) (.lit p)))
    (.lit 0)

/-- The mask of the top bits of the first `n` qword lanes of `ls` (`VMOVMSKPD`): bit `j` is the top
bit of lane `j`. -/
def movmskQ (n : Nat) (ls : List Sym) : Sym :=
  (List.range n).foldl
    (fun acc j => mkBin .or .W64 acc (mkBin .shl .W64 (mkBin .shr .W64 (vlaneAt ls j) (.lit 63)) (.lit j)))
    (.lit 0)

/-- Whether the first `n` qword lanes of `ls` are all zero (`VPTEST`'s ZF and CF). -/
def zeroLanes (n : Nat) (ls : List Sym) : SBool :=
  (List.range n).foldl (fun acc j => mkAnd acc (mkCmp .eq .W64 (vlaneAt ls j) (.lit 0))) (.lit true)

/-- Lane `j` of a byte shuffle by any mask lanes: its bytes put in place. -/
def shufLaneSym (a m : List Sym) (j : Nat) : Sym := assembleLane (shufByteSym a m) j

/-- The lanes of a byte shuffle of `a` by the mask lanes `m`: the literal-mask lanes (`shufLane`)
where the mask is literal, else `shufLaneSym`. -/
def shufLanes (k : Nat) (a m : List Sym) : List Sym :=
  match litLanes (mkLanes k (vlaneAt m)) with
  | some ms => mkLanes k (shufLane a ms)
  | none => mkLanes k (shufLaneSym a m)

/-- The bitwise function of three 64-bit values whose truth table is `imm`
(`BitVec.ternaryLogic`): bit `4x + 2y + z` of `imm` is the output for the input bits `x`, `y`, `z`. -/
def ternSym (imm : BitVec 8) (a b c : Sym) : Sym :=
  let pick (bit : Bool) (v : Sym) := if bit then v else mkUn .not .W64 v
  (List.range 8).foldl (fun acc k =>
    if imm.getLsbD k then
      mkBin .or .W64 acc (mkBin .and .W64 (mkBin .and .W64 (pick (k / 4 % 2 == 1) a)
        (pick (k / 2 % 2 == 1) b)) (pick (k % 2 == 1) c))
    else acc) (.lit 0)

/-- The bound that says region `r`'s base is a multiple of `n`, a power of two: its low bits
`base &&& (n - 1)` are below `1`. -/
def alignFact (r n : Nat) : Sym × Nat := (.bin .and .W64 (.ptr r 0) (.lit (n - 1)), 1)

/-- The bound that says that offset `o` of region `r` is a multiple of `n`, a power of two: for a
region whose base is aligned only up to an offset (a frame below a return address). -/
def alignFactAt (r o n : Nat) : Sym × Nat := (.bin .and .W64 (.ptr r o) (.lit (n - 1)), 1)

/-- Whether a vector register is one of the sixteen `VZEROUPPER` clears. -/
def _root_.RegMm.low16 : RegMm → Bool
  | .mm0 | .mm1 | .mm2 | .mm3 | .mm4 | .mm5 | .mm6 | .mm7
  | .mm8 | .mm9 | .mm10 | .mm11 | .mm12 | .mm13 | .mm14 | .mm15 => true
  | _ => false

namespace SState

/-- Vector register `r` set to the lanes `ls`. -/
def setVReg (S : SState) (r : RegMm) (ls : List Sym) : SState :=
  { S with vregs := (r, ls) :: S.vregs.filter fun e => !decide (e.1 = r) }

/-- `VZEROUPPER`: the lanes from 2 up of registers 0 to 15 cleared. -/
def zeroUpper (S : SState) : SState :=
  { S with vregs := S.vregs.map fun e => (e.1, if e.1.low16 then e.2.take 2 else e.2) }

/-- The `n` lanes of memory at `a`, each a load of 8 bytes. -/
def loadV (S : SState) (a : Sym) : Nat → Option (List Sym)
  | 0 => some []
  | n + 1 => do
    let v ← S.loadAt a 8
    let vs ← S.loadV (mkAdd64 a (.lit 8)) n
    some (v :: vs)

/-- The lanes `ls` stored at `a`, each a store of 8 bytes. -/
def storeV (S : SState) (a : Sym) : List Sym → Option SState
  | [] => some S
  | v :: vs => do
    let S' ← S.storeAt a 8 v
    S'.storeV (mkAdd64 a (.lit 8)) vs

/-- Whether an access of `n` bytes at `a`, `n` a power of two, is `n`-aligned: it is at an offset
that is a multiple of `n` in a region whose base is a multiple of `n` by a bound a proof adds
(`alignFact`, `Match.withBound`), or at an offset a bound says is aligned (`alignFactAt`). -/
def alignedAt (S : SState) (a : Sym) (n : Nat) : Bool :=
  match S.access a n with
  | some (r, o) => o % n == 0 && decide (alignFact r n ∈ S.bounds) ||
    decide (alignFactAt r o n ∈ S.bounds)
  | none => false

/-- The address `a` with every index of it replaced by `c ? index : 0`: where `c` holds it has the same
value (`eval_guardIdx`), and a bound the proof gives on the guarded index (`(ite c x 0, B)`, "where the lane is
selected `x` is below `B`") places the access. The pointers and literals of `a` are kept; its multiples
and shifts by a literal have their multiplicand guarded, any other leaf is guarded itself. -/
def guardIdx (c : SBool) : Sym → Sym
  | .bin op w x y =>
    match op, w, y with
    | .add, .W64, _ => .bin .add .W64 (guardIdx c x) (guardIdx c y)
    | .mul, .W64, .lit s => .bin .mul .W64 (.ite c x (.lit 0)) (.lit s)
    | .shl, .W64, .lit s => .bin .shl .W64 (.ite c x (.lit 0)) (.lit s)
    | _, _, _ => .ite c (.bin op w x y) (.lit 0)
  | .lit n => .lit n
  | .ptr r o => .ptr r o
  | x => .ite c x (.lit 0)

/-- Lane `j` of a masked load of qwords at `a` with the mask lanes `ms` (`MachineData.loadMasked`),
which reads only the lanes whose mask's top bit is set. A literal mask lane gives a load where the
bit is set and zero, with no read, where it is clear. Any other mask lane gives the conditional of
its top bit between the lane's load and zero. The load must be placed; where it is not placed as it
stands (an unselected lane past the end of its region), it is placed with the index guarded by the
lane's condition (`guardIdx`), which the proof's bounds on the guarded index make a load in a region:
the memory of a lane that is not selected is never read, so only its selected case needs the bound. -/
def maskLane (S : SState) (a : Sym) (ms : List Sym) (j : Nat) : Option Sym :=
  match (vlaneAt ms j).asLit with
  | some x => if (BitVec.ofNat 64 x).msb then S.loadAt (mkAdd64 a (.lit (8 * j))) 8 else some (.lit 0)
  | none =>
    let c := mkMsb .W64 (vlaneAt ms j)
    let aj := mkAdd64 a (.lit (8 * j))
    match S.loadAt aj 8 with
    | some v => some (mkIte c v (.lit 0))
    | none => (S.loadAt (guardIdx c aj) 8).map fun v => mkIte c v (.lit 0)

/-- A vector register or memory operand of width `w` (`AvxRegOrMem.interp`): its lanes; of a
register, all it holds, of which the instruction reads the low `w`. With `ca`, a memory operand
must be aligned (`alignedAt`). -/
def readV (S : SState) {w : AvxWidth} (o : AvxRegOrMem w) (ca : Bool := false) :
    Option (List Sym) :=
  match o with
  | .avx r => S.vreg r.base
  | .mem a => do
    let x ← S.addr a
    if !ca || S.alignedAt x w.bytes then S.loadV x (vlanes w) else none

/-- The low qword of a vector register or memory operand (`AvxRegOrMem.interpLow .W64`): of a
register its lane 0, of memory a load of 8 bytes. -/
def readLow64 (S : SState) {w : AvxWidth} : AvxRegOrMem w → Option Sym
  | .avx r => (S.vreg r.base).map (vlaneAt · 0)
  | .mem a => do
    let x ← S.addr a
    S.loadAt x 8

/-- The low byte of a vector register or memory operand (`AvxRegOrMem.interpLow .W8`): of a register
its lane 0, of memory a load of 1 byte. -/
def readLow8 (S : SState) {w : AvxWidth} : AvxRegOrMem w → Option Sym
  | .avx r => (S.vreg r.base).map (vlaneAt · 0)
  | .mem a => do
    let x ← S.addr a
    S.loadAt x 1

/-- The low 32 bits of a vector register or memory operand (`AvxRegOrMem.interpLow .W32`): of a
register its lane 0, of memory a load of 4 bytes. -/
def readLow32 (S : SState) {w : AvxWidth} : AvxRegOrMem w → Option Sym
  | .avx r => (S.vreg r.base).map (vlaneAt · 0)
  | .mem a => do
    let x ← S.addr a
    S.loadAt x 4

/-- The low 16 bits of a vector register or memory operand (`AvxRegOrMem.interpLow .W16`): of a
register its lane 0, of memory a load of 2 bytes. -/
def readLow16 (S : SState) {w : AvxWidth} : AvxRegOrMem w → Option Sym
  | .avx r => (S.vreg r.base).map (vlaneAt · 0)
  | .mem a => do
    let x ← S.addr a
    S.loadAt x 2

/-- A VEX or EVEX write of width `w` (`MachineData.setAvx`): a register's bits above the width
cleared. With `ca`, a memory destination must be aligned. -/
def writeV (S : SState) {w : AvxWidth} (d : AvxDst w) (ls : List Sym) (ca : Bool := false) :
    Option SState :=
  match d with
  | .avx r => some (S.setVReg r.base (mkLanes (vlanes w) (vlaneAt ls)))
  | .mem a => do
    let x ← S.addr a
    if !ca || S.alignedAt x w.bytes then S.storeV x (mkLanes (vlanes w) (vlaneAt ls)) else none

/-- A legacy SSE write of width `w` (`MachineData.setAvxLegacy`): a register's bits above the width
kept. With `ca`, a memory destination must be aligned. -/
def writeLegacy (S : SState) {w : AvxWidth} (d : AvxDst w) (ls : List Sym) (ca : Bool := false) :
    Option SState :=
  match d with
  | .avx r => do
    let old ← S.vreg r.base
    some (S.setVReg r.base (mkLanes (vlanes w) (vlaneAt ls) ++ old.drop (vlanes w)))
  | .mem a => do
    let x ← S.addr a
    if !ca || S.alignedAt x w.bytes then S.storeV x (mkLanes (vlanes w) (vlaneAt ls)) else none

end SState

/-- A shift count that is an immediate (`AvxShiftCount.interp`): its low byte. -/
def countImm : AvxShiftCount → Option Nat
  | .imm8 c => (imm8 c).map (·.toNat)
  | .regOrMem _ => none

/-- Lane `j` of a carry-less product by qwords (`BitVec.clmulQwords`): in each 128-bit block, the
low (`j` even) or high half of the product of the qwords of `a` and `b` the immediate's bits `0`
and `4` pick. -/
def clmulLane (a b : List Sym) (imm : BitVec 8) (j : Nat) : Sym :=
  let x := vlaneAt a (2 * (j / 2) + if imm.getLsbD 0 then 1 else 0)
  let y := vlaneAt b (2 * (j / 2) + if imm.getLsbD 4 then 1 else 0)
  if j % 2 = 0 then .bin .clmul .W64 x y else .bin .clmulhi .W64 x y

/-- Lane `i` of an unpack of qwords (`BitVec.unpack .W64`): within each 128-bit block, the low
(or with `high` the high) qword of `a`, then that of `b`. -/
def unpackLane (high : Bool) (a b : List Sym) (i : Nat) : Sym :=
  vlaneAt (if i % 2 = 0 then a else b) (2 * (i / 2) + if high then 1 else 0)

/-- Byte `p` of an unpack of words (`BitVec.unpack .W16`), zero-extended: within each 128-bit block,
the words of the low (or with `high` the high) half of `a` and `b` alternately, `a` first. -/
def unpackWByte (high : Bool) (a b : List Sym) (p : Nat) : Sym :=
  laneByte (if (p / 2) % 2 = 0 then a else b)
    (16 * (p / 16) + (if high then 8 else 0) + 2 * (p % 16 / 4) + p % 2)

/-- Lane `i` of a permutation of qwords (`BitVec.permuteQwords`) of the `k` lanes of `a`. -/
def permqLane (k : Nat) (a : List Sym) (imm : BitVec 8) (i : Nat) : Sym :=
  vlaneAt (mkLanes k (vlaneAt a)) (4 * (i / 4) + (imm.toNat >>> (2 * (i % 4))) % 4)

/-- Lane `i` of a 128-bit insertion (`VINSERTI128`): the half that bit `0` of `imm` picks is `b`. -/
def insLane (a b : List Sym) (imm : BitVec 8) (i : Nat) : Sym :=
  if i / 2 = imm.toNat % 2 then vlaneAt b (i % 2) else vlaneAt a i

/-- Lane `i` of a permutation of 128-bit halves (`BitVec.permute2Halves`, `VPERM2I128` and
`VPERM2F128`): the control `c` of four bits of `imm` for the half of lane `i` gives zero by bit 3,
else picks the half of `a`, then of `b`, by its low two bits. -/
def perm2Lane (a b : List Sym) (imm : BitVec 8) (i : Nat) : Sym :=
  let c := (imm.toNat >>> (4 * (i / 2))) % 16
  if c / 8 % 2 = 1 then .lit 0 else vlaneAt (if c / 2 % 2 = 0 then a else b) (2 * (c % 2) + i % 2)

/-- The 16-bit word `t` (zero-extended) in each of the four words of a lane. -/
def rep16 (t : Sym) : Sym :=
  let u := mkBin .or .W64 t (mkBin .shl .W64 t (.lit 16))
  mkBin .or .W64 u (mkBin .shl .W64 u (.lit 32))

/-- The bits of each 16-bit word of a lane that a shift left by `c < 16` of the lane keeps. -/
def wordMask (c : Nat) : Nat := ((0xffff <<< c) % 65536) * 0x0001000100010001

/-- The bits of each 16-bit word of a lane that a shift right by `c < 16` of the lane keeps. -/
def wordMaskR (c : Nat) : Nat := (0xffff >>> c) * 0x0001000100010001

/-- A dword lane of `VPCMPEQD`: all ones where the dwords are equal. -/
def cmpeqDword (x y : Sym) : Sym := mkIte (mkCmp .eq .W32 x y) (.lit 0xffffffff) (.lit 0)

/-- The lanes of a shift of each lane by an immediate `c` (`VPSLL`, `VPSRL`), lanes of 64 or 32 bits.
-/
def shiftLanes (left : Bool) (n : Width) (k c : Nat) (a : List Sym) : Option (List Sym) :=
  match n with
  | .W64 => some (mapL k (if left then shlLane c else shrLane c) a)
  | .W32 => some (if c < 32 then
      map32 k (fun x => mkBin (if left then .shl else .shr) .W32 x (.lit c)) a
    else mkLanes k fun _ => .lit 0)
  | .W16 => some (if c < 16 then
      mapL k (fun x => if left then mkBin .and .W64 (mkBin .shl .W64 x (.lit c)) (.lit (wordMask c))
        else mkBin .and .W64 (mkBin .shr .W64 x (.lit c)) (.lit (wordMaskR c))) a
    else mkLanes k fun _ => .lit 0)
  | _ => none

/-- The dword `k` of a vector of the literal lanes `ms`, taken modulo `2 * n` (`VPERMD`'s index). -/
def permIdx (ms : List Nat) (n k : Nat) : Nat := (ms.getD (k / 2) 0 / 2 ^ (32 * (k % 2)) % 2 ^ 32) % (2 * n)

/-- The lanes of `VPERMD` of the `k` lanes of the data `lb` by the index lanes `la`, if each is a literal:
dword `i` is the dword of `lb` that the index's dword `i` picks (modulo the number of dwords). -/
def permdLanes (k : Nat) (la lb : List Sym) : Option (List Sym) := do
  let ms ← litLanes (mkLanes k (vlaneAt la))
  some (ofDwords k fun i => dword lb (permIdx ms k i))

/-- The lanes of `VSHUFPS` (`BitVec.shufflePairs .W32`) of the lanes `a` and `b`: in each 128-bit block,
the low two dwords from `a` and the high two from `b`, each picked by two bits of `imm`. -/
def shufpsLanes (k : Nat) (imm : BitVec 8) (a b : List Sym) : List Sym :=
  ofDwords k fun i => dword (if i % 4 < 2 then a else b) (4 * (i / 4) + (imm.toNat >>> (2 * i % 8)) % 4)

/-- A lane-wise addition (`VPADD`, `PADD`) of qwords or dwords. -/
def addLanes (n : Width) (k : Nat) (a b : List Sym) : Option (List Sym) :=
  match n with
  | .W64 => some (zipL k (mkBin .add .W64) a b)
  | .W32 => some (zip32 k (mkBin .add .W32) a b)
  | _ => none

/-- A lane-wise subtraction (`VPSUB`) of qwords or dwords. -/
def subLanes (n : Width) (k : Nat) (a b : List Sym) : Option (List Sym) :=
  match n with
  | .W64 => some (zipL k (mkBin .sub .W64) a b)
  | .W32 => some (zip32 k (mkBin .sub .W32) a b)
  | _ => none

/-- A lane of `VPMAXUD`: the larger of two dwords, unsigned. -/
def maxuDword (x y : Sym) : Sym := mkIte (mkCmp .ult .W32 x y) y x

/-- A lane-wise multiplication (`VPMULL`), low half, of dwords. -/
def mulLanes (n : Width) (k : Nat) (a b : List Sym) : Option (List Sym) :=
  match n with
  | .W32 => some (zip32 k (mkBin .mul .W32) a b)
  | _ => none

/-- A lane-wise rotation right by an immediate (`VPROR`) of qwords or dwords. -/
def rorLanes (n : Width) (k : Nat) (c : BitVec 8) (a : List Sym) : Option (List Sym) :=
  match n with
  | .W64 => some (mapL k (fun x => mkBin .ror .W64 x (.lit (c.toNat % 64))) a)
  | .W32 => some (map32 k (fun x => mkBin .ror .W32 x (.lit (c.toNat % 32))) a)
  | _ => none

/-- Byte `p` of an unpack of bytes (`BitVec.unpack .W8`), zero-extended: within each 128-bit block,
the bytes of the low (or with `high` the high) half of `a` and `b` alternately, `a` first. -/
def unpackBByte (high : Bool) (a b : List Sym) (p : Nat) : Sym :=
  laneByte (if p % 2 = 0 then a else b) (16 * (p / 16) + (if high then 8 else 0) + p % 16 / 2)

/-- Dword `i` of an unpack of dwords (`BitVec.unpack .W32`): within each 128-bit block, the dwords of
the low (or with `high` the high) half of `a` and `b` alternately, `a` first. -/
def unpackDWord (high : Bool) (a b : List Sym) (i : Nat) : Sym :=
  dword (if i % 2 = 0 then a else b) (4 * (i / 4) + (if high then 2 else 0) + i % 4 / 2)

/-- The lanes of an unpack of bytes, words, dwords or qwords (`VPUNPCKL`, `VPUNPCKH`). -/
def unpackLanes (high : Bool) (n : Width) (k : Nat) (a b : List Sym) : Option (List Sym) :=
  match n with
  | .W64 => some (mkLanes k (unpackLane high a b))
  | .W16 => some (mkLanes k (assembleLane (unpackWByte high a b)))
  | .W8 => some (mkLanes k (assembleLane (unpackBByte high a b)))
  | .W32 => some (ofDwords k (unpackDWord high a b))

/-- The lanes of a dword blend (`VPBLENDD`): dword `i` from `b` where bit `i mod 8` of `imm` is
set. -/
def blendLanes (n : Width) (k : Nat) (imm : BitVec 8) (a b : List Sym) : Option (List Sym) :=
  match n with
  | .W32 => some (ofDwords k fun i => if imm.getLsbD (i % 8) then dword b i else dword a i)
  | _ => none

/-- An immediate's lanes builder, or none if it is not an immediate. -/
def withImm (imm : ConstExpr) (F : BitVec 8 → Option (List Sym)) : Option (List Sym) := do
  let k ← imm8 imm
  F k

namespace VStep
variable {w : AvxWidth}

/-- A VEX or EVEX move, `ca` its alignment check (`VMOVDQU`, `VMOVUPS`, `VMOVDQA`, ...). -/
def mov (ca : Bool) (dst : AvxDst w) (src : AvxRegOrMem w) (S : SState) :
    Option (SState × Exit) := do
  let v ← S.readV src ca
  let S' ← S.writeV dst v ca
  fall S'

/-- A legacy SSE move, `ca` its alignment check (`MOVDQU`, `MOVUPS`, `MOVDQA`, `MOVAPS`). -/
def movL (ca : Bool) (dst : AvxDst w) (src : AvxRegOrMem w) (S : SState) :
    Option (SState × Exit) := do
  let v ← S.readV src ca
  let S' ← S.writeLegacy dst v ca
  fall S'

/-- `VMOVD`/`VMOVQ` from a general register or memory: the lanes above the value cleared. -/
def movIn (n : Width) (dst : AvxReg w) (src : RegOrMem n) (S : SState) : Option (SState × Exit) := do
  let v ← S.readRM src
  fall (S.setVReg dst.base [truncTo n v])

/-- `MOVD`/`MOVQ` from a general register or memory: the lanes of `w` above the value cleared, the
register's lanes above `w` kept. -/
def movInL (n : Width) (dst : AvxReg w) (src : RegOrMem n) (S : SState) :
    Option (SState × Exit) := do
  let v ← S.readRM src
  let old ← S.vreg dst.base
  fall (S.setVReg dst.base (mkLanes (vlanes w) (vlaneAt [truncTo n v]) ++ old.drop (vlanes w)))

/-- `VMOVD`/`VMOVQ` and `MOVD`/`MOVQ` to a general register or memory: the low bits of lane 0. -/
def movOut (n : Width) (dst : Dst n) (src : AvxReg w) (S : SState) : Option (SState × Exit) := do
  let ls ← S.vreg src.base
  let S' ← S.writeDst dst (truncTo n (vlaneAt ls 0))
  fall S'

/-- `VPEXTRQ dst, src, imm` to a 64-bit register or memory: lane `imm` modulo 2 of `src`. -/
def pextrq (dst : Dst .W64) (src : AvxReg .W128) (imm : ConstExpr) (S : SState) :
    Option (SState × Exit) := do
  let ls ← S.vreg src.base
  let k ← imm8 imm
  let S' ← S.writeDst dst (vlaneAt ls (k.toNat % 2))
  fall S'

/-- `VPEXTRD dst, src, imm` to a 32-bit register or memory: dword `imm` modulo 4 of `src`. -/
def pextrd (dst : Dst .W32) (src : AvxReg .W128) (imm : ConstExpr) (S : SState) :
    Option (SState × Exit) := do
  let ls ← S.vreg src.base
  let k ← imm8 imm
  let S' ← S.writeDst dst (dword ls (k.toNat % 4))
  fall S'

/-- `VPSRAD dst, src, imm`: each dword arithmetically shifted right by the immediate, from 31 on by 31. -/
def vsrad (dst : AvxDst w) (src : AvxRegOrMem w) (count : AvxShiftCount) (S : SState) :
    Option (SState × Exit) := do
  let c ← countImm count
  let a ← S.readV src
  let S' ← S.writeV dst (map32 (vlanes w) (fun x => mkBin .sar .W32 x (.lit (min c 31))) a)
  fall S'

/-- `VPMOVSXDQ dst, src` from a vector register of at most four dwords: each dword sign-extended to a
qword. -/
def pmovsxdq {sw : AvxWidth} (dst : AvxReg w) (src : AvxRegOrMem sw) (S : SState) :
    Option (SState × Exit) :=
  match src with
  | .avx r => do
    if vlanes w ≤ 4 then
      let ls ← S.vreg r.base
      fall (S.setVReg dst.base (mkLanes (vlanes w) fun j => mkUn (.sext .W32) .W64 (dword ls j)))
    else none
  | .mem _ => none

/-- `VPSRLDQ dst, src, imm`: each 16-byte block shifted right by `imm` bytes, zero from 16 up. -/
def vsrldq (dst : AvxDst w) (src : AvxRegOrMem w) (imm : ConstExpr) (S : SState) :
    Option (SState × Exit) := do
  let a ← S.readV src
  let k ← imm8 imm
  let S' ← S.writeV dst (alignBLanes (vlanes w) [] a k.toNat)
  fall S'

/-- `VMOVQ` between vector registers: lane 0, the lanes above cleared. -/
def movq (dst src : AvxReg w) (S : SState) : Option (SState × Exit) := do
  let ls ← S.vreg src.base
  fall (S.setVReg dst.base [vlaneAt ls 0])

/-- `VBLENDVPD`/`VBLENDVPS dst, src1, src2, mask`, `src2` read first, whose lanes are `F` of the
lanes of `src1`, `src2` and the mask register. -/
def blendv (F : List Sym → List Sym → List Sym → Option (List Sym)) (dst : AvxDst w)
    (src1 src2 : AvxRegOrMem w) (mask : AvxReg w) (S : SState) : Option (SState × Exit) := do
  let b ← S.readV src2
  let a ← S.readV src1
  let c ← S.vreg mask.base
  let r ← F a b c
  let S' ← S.writeV dst r
  fall S'

/-- A VEX instruction of two sources, `src2` read first, whose lanes are `F` of the lanes of
`src1` and `src2`. -/
def vex2 (F : List Sym → List Sym → Option (List Sym)) (dst : AvxDst w) (src1 src2 : AvxRegOrMem w)
    (S : SState) : Option (SState × Exit) := do
  let b ← S.readV src2
  let a ← S.readV src1
  let r ← F a b
  let S' ← S.writeV dst r
  fall S'

/-- `VXORPS`/`VXORPD` of a register with itself, the zero idiom: zero, whatever the register held. -/
def xorSelf (dst : AvxDst w) (src1 src2 : AvxRegOrMem w) (S : SState) : Option (SState × Exit) :=
  match src1, src2 with
  | .avx r1, .avx r2 => if r1 = r2 then do
      let S' ← S.writeV dst []
      fall S'
    else none
  | _, _ => none

/-- A VEX instruction of one source, whose lanes are `F` of the source's lanes. -/
def vex1 (F : List Sym → Option (List Sym)) (dst : AvxDst w) (src : AvxRegOrMem w) (S : SState) :
    Option (SState × Exit) := do
  let a ← S.readV src
  let r ← F a
  let S' ← S.writeV dst r
  fall S'

/-- A legacy SSE instruction of a source, read first and aligned, and the destination, whose lanes
are `F` of the destination's lanes and the source's. -/
def leg2 (F : List Sym → List Sym → Option (List Sym)) (dst : AvxDst w) (src : AvxRegOrMem w)
    (S : SState) : Option (SState × Exit) := do
  let a ← S.readV src true
  let b ← S.readV dst
  let r ← F b a
  let S' ← S.writeLegacy dst r
  fall S'

/-- A legacy SSE instruction of one aligned source, whose lanes are `F` of the source's lanes. -/
def leg1 (F : List Sym → Option (List Sym)) (dst : AvxDst w) (src : AvxRegOrMem w) (S : SState) :
    Option (SState × Exit) := do
  let a ← S.readV src true
  let r ← F a
  let S' ← S.writeLegacy dst r
  fall S'

/-- `VPTERNLOGD dst, src2, src3, imm`. -/
def ternlog (dst : AvxDst w) (src2 src3 : AvxRegOrMem w) (imm : ConstExpr) (S : SState) :
    Option (SState × Exit) := do
  let c ← S.readV src3
  let b ← S.readV src2
  let a ← S.readV dst
  let k ← imm8 imm
  let S' ← S.writeV dst (zip3L (vlanes w) (ternSym k) a b c)
  fall S'

/-- A shift of each lane by an immediate count (`VPSLL`, `VPSRL`), lanes of 64 or 32 bits. -/
def vshift (left : Bool) (n : Width) (dst : AvxDst w) (src : AvxRegOrMem w) (count : AvxShiftCount)
    (S : SState) : Option (SState × Exit) := do
  let c ← countImm count
  let a ← S.readV src
  let r ← shiftLanes left n (vlanes w) c a
  let S' ← S.writeV dst r
  fall S'

/-- A legacy shift of each lane by an immediate count (`PSLL`, `PSRL`). -/
def lshift (left : Bool) (n : Width) (dst : AvxDst w) (count : AvxShiftCount) (S : SState) :
    Option (SState × Exit) := do
  let c ← countImm count
  let a ← S.readV dst
  let r ← shiftLanes left n (vlanes w) c a
  let S' ← S.writeLegacy dst r
  fall S'

/-- `PSHUFB dst, src` with a mask of literal lanes, a memory source aligned. -/
def pshufb (dst : AvxDst w) (src : AvxRegOrMem w) (S : SState) : Option (SState × Exit) := do
  let mk ← S.readV src true
  let a ← S.readV dst
  let ms ← litLanes (mkLanes (vlanes w) (vlaneAt mk))
  let S' ← S.writeLegacy dst (mkLanes (vlanes w) (shufLane a ms))
  fall S'

/-- `VPBROADCASTQ dst, src`: the source's low qword, of a register or 8 bytes of memory, in every
lane. -/
def bcastq (dst : AvxDst w) (src : AvxRegOrMem .W128) (S : SState) : Option (SState × Exit) := do
  let x ← S.readLow64 src
  let S' ← S.writeV dst (mkLanes (vlanes w) fun _ => x)
  fall S'

/-- `VPINSRQ dst, src1, src2, imm`: `src1` with the qword `src2` in lane `imm` modulo 2, the lanes
above cleared. -/
def pinsrq (dst src1 : AvxReg .W128) (src2 : RegOrMem .W64) (imm : ConstExpr) (S : SState) :
    Option (SState × Exit) := do
  let v ← S.readRM src2
  let ls ← S.vreg src1.base
  let k ← imm8 imm
  fall (S.setVReg dst.base (mkLanes 2 fun j => if j == k.toNat % 2 then v else vlaneAt ls j))

/-- `VPMASKMOVQ dst, mask, mem`: the lanes of `maskLane`, all of which must be known. -/
def maskLoad (dst mask : AvxReg w) (src : AddrExpr) (S : SState) : Option (SState × Exit) := do
  let a ← S.addr src
  let ms ← S.vreg mask.base
  if (List.range (vlanes w)).all (fun j => (S.maskLane a ms j).isSome) then
    fall (S.setVReg dst.base (mkLanes (vlanes w) fun j => (S.maskLane a ms j).getD (.lit 0)))
  else none

/-- `VPBROADCASTD dst, src`: the low dword of the source, of a register or 4 bytes of memory, in
every dword. -/
def bcastd (dst : AvxDst w) (src : AvxRegOrMem .W128) (S : SState) : Option (SState × Exit) := do
  let x ← S.readLow32 src
  let S' ← S.writeV dst (ofDwords (vlanes w) fun _ => x)
  fall S'

/-- `VPINSRD dst, src1, src2, imm`: `src1` with the dword `src2` in dword `imm` modulo 4, the lanes
above cleared. -/
def pinsrd (dst src1 : AvxReg .W128) (src2 : RegOrMem .W32) (imm : ConstExpr) (S : SState) :
    Option (SState × Exit) := do
  let v ← S.readRM src2
  let ls ← S.vreg src1.base
  let k ← imm8 imm
  fall (S.setVReg dst.base (ofDwords 2 fun j => if j == k.toNat % 4 then v else dword ls j))

/-- `VPBROADCASTW dst, src`: the low word of the source in every word. -/
def bcastw (dst : AvxDst w) (src : AvxRegOrMem .W128) (S : SState) : Option (SState × Exit) := do
  let x ← S.readLow16 src
  let S' ← S.writeV dst (mkLanes (vlanes w) fun _ => rep16 (mkUn .trunc .W16 x))
  fall S'

/-- `VPCMPEQB/W/D/Q dst, r, r` of one register with itself: every lane all ones, whatever the register
holds (the all-ones idiom). -/
def onesSelf (dst : AvxDst w) (src1 src2 : AvxRegOrMem w) (S : SState) : Option (SState × Exit) :=
  match src1, src2 with
  | .avx r1, .avx r2 => if r1 = r2 then do
      let S' ← S.writeV dst (mkLanes (vlanes w) fun _ => .lit 18446744073709551615)
      fall S'
    else none
  | _, _ => none

/-- `VPBROADCASTB dst, src`: the low byte of the source in every byte. -/
def bcastb (dst : AvxDst w) (src : AvxRegOrMem .W128) (S : SState) : Option (SState × Exit) := do
  let x ← S.readLow8 src
  let S' ← S.writeV dst (mkLanes (vlanes w) fun _ => rep8 (mkUn .trunc .W8 x))
  fall S'

/-- `VPTEST a, b`: ZF that `a &&& b` is zero, CF that `~~~a &&& b` is, SF and OF cleared. -/
def ptest (a b : AvxRegOrMem w) (S : SState) : Option (SState × Exit) := do
  let lb ← S.readV b
  let la ← S.readV a
  fall (S.setFlags ⟨some (allZero (vlanes w) (zipL (vlanes w) andnLane la lb)),
    some (allZero (vlanes w) (zipL (vlanes w) (mkBin .and .W64) la lb)), some (.lit false), some (.lit false)⟩)

/-- `VPMOVMSKB dst, src`: the top bit of each byte of `src`, in the low bits of the 32-bit `dst`. -/
def movmskb (dst : Reg .W32) (src : AvxReg w) (S : SState) : Option (SState × Exit) := do
  let ls ← S.vreg src.base
  let S' ← S.setR dst (movmskB (8 * vlanes w) ls)
  fall S'

/-- `VMOVMSKPD dst, src`: the top bit of each qword of `src`, in the low bits of the 32-bit `dst`. -/
def movmskq (dst : Reg .W32) (src : AvxReg w) (S : SState) : Option (SState × Exit) := do
  let ls ← S.vreg src.base
  let S' ← S.setR dst (movmskQ (vlanes w) ls)
  fall S'

/-- `VMOVSD dst, src1, src2` between registers: the low qword of `src2`, the rest of `src1`. -/
def movsMerge (dst src1 src2 : AvxReg w) (S : SState) : Option (SState × Exit) := do
  let l1 ← S.vreg src1.base
  let l2 ← S.vreg src2.base
  fall (S.setVReg dst.base (mkLanes (vlanes w) fun j => if j = 0 then vlaneAt l2 0 else vlaneAt l1 j))

/-- `VINSERTI128 dst, src1, src2, imm`. -/
def ins128 (dst : AvxDst w) (src1 : AvxRegOrMem w) (src2 : AvxRegOrMem .W128) (imm : ConstExpr)
    (S : SState) : Option (SState × Exit) := do
  let b ← S.readV src2
  let a ← S.readV src1
  let k ← imm8 imm
  let S' ← S.writeV dst (mkLanes (vlanes w) (insLane a b k))
  fall S'

/-- `VEXTRACTI128 dst, src, imm`: the 128-bit half of the source that bit `0` of `imm` picks. -/
def ext128 (dst : AvxDst .W128) (src : AvxRegOrMem w) (imm : ConstExpr) (S : SState) :
    Option (SState × Exit) := do
  let a ← S.readV src
  let k ← imm8 imm
  let S' ← S.writeV dst
    (mkLanes 2 fun i => vlaneAt (mkLanes (vlanes w) (vlaneAt a)) (2 * (k.toNat % 2) + i))
  fall S'

end VStep

/-- One vector instruction's symbolic step (64-bit addresses). -/
def stepAvx : {w : AvxWidth} → AvxOperation w → SState → Option (SState × Exit)
  | _, .vmovups dst src, S | _, .vmovdqu dst src, S | _, .vmovdqu32 dst src, S
  | _, .vmovupd dst src, S => VStep.mov false dst src S
  | _, .vmovaps dst src, S | _, .vmovdqa dst src, S | _, .vmovdqa32 dst src, S
  | _, .vmovapd dst src, S | _, .vmovntdq dst src, S => VStep.mov true dst src S
  | _, .movups dst src, S | _, .movdqu dst src, S => VStep.movL false dst src S
  | _, .movaps dst src, S | _, .movdqa dst src, S => VStep.movL true dst src S
  | _, .vmovIn n dst src, S => VStep.movIn n dst src S
  | _, .movIn n dst src, S => VStep.movInL n dst src S
  | _, .vmovOut n dst src, S | _, .movOut n dst src, S => VStep.movOut n dst src S
  | _, .vmovq dst src, S => VStep.movq dst src S
  | _, .vpextr .W64 (dw := .W64) dst src imm, S => VStep.pextrq dst src imm S
  | _, .vpextr .W32 (dw := .W32) dst src imm, S => VStep.pextrd dst src imm S
  | _, .vzeroupper, S => fall S.zeroUpper
  | w, .vpxor dst src1 src2, S => match VStep.xorSelf dst src1 src2 S with
    | some r => some r
    | none => VStep.vex2 (fun a b => some (zipL (vlanes w) (mkBin .xor .W64) a b)) dst src1 src2 S
  | w, .vxorp _ dst src1 src2, S => match VStep.xorSelf dst src1 src2 S with
    | some r => some r
    | none => VStep.vex2 (fun a b => some (zipL (vlanes w) (mkBin .xor .W64) a b)) dst src1 src2 S
  | w, .vpand dst src1 src2, S => VStep.vex2 (fun a b => some (zipL (vlanes w) (mkBin .and .W64) a b)) dst src1 src2 S
  | w, .vpor dst src1 src2, S => VStep.vex2 (fun a b => some (zipL (vlanes w) (mkBin .or .W64) a b)) dst src1 src2 S
  | w, .vpandn dst src1 src2, S => VStep.vex2 (fun a b => some (zipL (vlanes w) andnLane a b)) dst src1 src2 S
  | w, .pxor dst src, S => VStep.leg2 (fun b a => some (zipL (vlanes w) (mkBin .xor .W64) b a)) dst src S
  | w, .pand dst src, S => VStep.leg2 (fun b a => some (zipL (vlanes w) (mkBin .and .W64) b a)) dst src S
  | w, .por dst src, S => VStep.leg2 (fun b a => some (zipL (vlanes w) (mkBin .or .W64) b a)) dst src S
  | w, .pandn dst src, S => VStep.leg2 (fun b a => some (zipL (vlanes w) andnLane b a)) dst src S
  | w, .vpmuludq dst src1 src2, S => VStep.vex2 (fun a b => some (zipL (vlanes w) muludqLane a b)) dst src1 src2 S
  | w, .vpsllv .W64 dst src counts, S => VStep.vex2 (fun a c => some (zipL (vlanes w) sllvLane a c)) dst src counts S
  | w, .vpsrlv .W64 dst src counts, S => VStep.vex2 (fun a c => some (zipL (vlanes w) srlvLane a c)) dst src counts S
  | _, .vpmaskmovLoad .W64 dst mask src, S => VStep.maskLoad dst mask src S
  | w, .vpadd n dst src1 src2, S => VStep.vex2 (addLanes n (vlanes w)) dst src1 src2 S
  | w, .padd n dst src, S => VStep.leg2 (addLanes n (vlanes w)) dst src S
  | _, .vpternlogd dst src2 src3 imm, S => VStep.ternlog dst src2 src3 imm S
  | w, .vpror n dst src imm, S => VStep.vex1 (fun a => withImm imm fun k => rorLanes n (vlanes w) k a) dst src S
  | _, .vpsll n dst src count, S => VStep.vshift true n dst src count S
  | _, .vpsrl n dst src count, S => VStep.vshift false n dst src count S
  | _, .psll n dst count, S => VStep.lshift true n dst count S
  | _, .psrl n dst count, S => VStep.lshift false n dst count S
  | w, .vpshufb dst src1 src2, S => VStep.vex2 (fun a m => some (shufLanes (vlanes w) a m)) dst src1 src2 S
  | _, .pshufb dst src, S => VStep.pshufb dst src S
  | w, .pshufd dst src imm, S => VStep.leg1 (fun a => withImm imm fun k => some (ofDwords (vlanes w) fun i =>
      dword a (4 * (i / 4) + (k.toNat >>> (2 * (i % 4))) % 4))) dst src S
  | w, .vpshufd dst src imm, S => VStep.vex1 (fun a => withImm imm fun k => some (ofDwords (vlanes w) fun i =>
      dword a (4 * (i / 4) + (k.toNat >>> (2 * (i % 4))) % 4))) dst src S
  | w, .vpclmulqdq dst src1 src2 imm, S => VStep.vex2 (fun a b => withImm imm fun k =>
      some (mkLanes (vlanes w) (clmulLane a b k))) dst src1 src2 S
  | w, .pclmulqdq dst src imm, S => VStep.leg2 (fun a b => withImm imm fun k =>
      some (mkLanes (vlanes w) (clmulLane a b k))) dst src S
  | w, .vpunpckl n dst src1 src2, S => VStep.vex2 (unpackLanes false n (vlanes w)) dst src1 src2 S
  | w, .vpunpckh n dst src1 src2, S => VStep.vex2 (unpackLanes true n (vlanes w)) dst src1 src2 S
  | w, .vpermq dst src imm, S | w, .vpermpd dst src imm, S => VStep.vex1 (fun a => withImm imm fun k =>
      some (mkLanes (vlanes w) (permqLane (vlanes w) a k))) dst src S
  | w, .vshufp .W32 dst src1 src2 imm, S => VStep.vex2 (fun a b => withImm imm fun k =>
      some (shufpsLanes (vlanes w) k a b)) dst src1 src2 S
  | w, .vpblend n dst src1 src2 imm, S => VStep.vex2 (fun a b => withImm imm fun k =>
      blendLanes n (vlanes w) k a b) dst src1 src2 S
  | _, .vpbroadcast .W64 dst src, S => VStep.bcastq dst src S
  | _, .vpbroadcast .W32 dst src, S => VStep.bcastd dst src S
  | _, .vpbroadcast .W16 dst src, S => VStep.bcastw dst src S
  | _, .vpbroadcast .W8 dst src, S => VStep.bcastb dst src S
  | _, .vptest a b, S => VStep.ptest a b S
  | .W128, .vmovmsk .W8 dst src, S => VStep.movmskb dst src S
  | .W256, .vmovmsk .W8 dst src, S => VStep.movmskb dst src S
  | _, .vmovmsk .W64 dst src, S => VStep.movmskq dst src S
  | _, .vbroadcastsd dst src, S => VStep.bcastq dst src S
  | _, .vmovddup dst src, S => VStep.bcastq dst src S
  | _, .vpinsr (sw := .W64) .W64 dst src1 src2 imm, S => VStep.pinsrq dst src1 src2 imm S
  | _, .vpinsr (sw := .W32) .W32 dst src1 src2 imm, S => VStep.pinsrd dst src1 src2 imm S
  | _, .vinserti128 dst src1 src2 imm, S => VStep.ins128 dst src1 src2 imm S
  | _, .vinsertf128 dst src1 src2 imm, S => VStep.ins128 dst src1 src2 imm S
  | _, .vperm2i128 dst src1 src2 imm, S => VStep.vex2 (fun a b => withImm imm fun k =>
      some (mkLanes 4 (perm2Lane a b k))) dst src1 src2 S
  | _, .vperm2f128 dst src1 src2 imm, S => VStep.vex2 (fun a b => withImm imm fun k =>
      some (mkLanes 4 (perm2Lane a b k))) dst src1 src2 S
  | w, .vunpcklp n dst src1 src2, S => VStep.vex2 (unpackLanes false n (vlanes w)) dst src1 src2 S
  | w, .vunpckhp n dst src1 src2, S => VStep.vex2 (unpackLanes true n (vlanes w)) dst src1 src2 S
  | w, .vblendp n dst src1 src2 imm, S => VStep.vex2 (fun a b => withImm imm fun k =>
      blendLanes n (vlanes w) k a b) dst src1 src2 S
  | _, .vmovlhps dst src1 src2, S => VStep.vex2 (unpackLanes false .W64 2) dst src1 src2 S
  | _, .vmovsLoad n dst src, S => VStep.movIn n dst (.mem src) S
  | _, .vmovsStore n dst src, S => VStep.movOut n (.mem dst) src S
  | _, .vmovlpsStore dst src, S => VStep.movOut .W64 (.mem dst) src S
  | _, .vmovsMerge .W64 dst src1 src2, S => VStep.movsMerge dst src1 src2 S
  | w, .vpermd dst src1 src2, S => VStep.vex2 (permdLanes (vlanes w)) dst src1 src2 S
  | _, .vpsra .W32 dst src count, S => VStep.vsrad dst src count S
  | _, .vpmovsx .W32 .W64 dst src, S => VStep.pmovsxdq dst src S
  | w, .vpalignr dst src1 src2 imm, S =>
    VStep.vex2 (fun hi lo => withImm imm fun k => some (alignBLanes (vlanes w) hi lo k.toNat)) dst src1 src2 S
  | _, .vpsrldq dst src imm, S => VStep.vsrldq dst src imm S
  | w, .vpmull n dst src1 src2, S => VStep.vex2 (mulLanes n (vlanes w)) dst src1 src2 S
  | w, .vpmaxu .W32 dst src1 src2, S =>
    VStep.vex2 (fun a b => some (zip32 (vlanes w) maxuDword a b)) dst src1 src2 S
  | w, .vpsub n dst src1 src2, S => VStep.vex2 (subLanes n (vlanes w)) dst src1 src2 S
  | w, .vpcmpgt .W8 dst src1 src2, S =>
    VStep.vex2 (fun a b => some (cmpgtBLanes (vlanes w) a b)) dst src1 src2 S
  | w, .vpcmpgt .W64 dst src1 src2, S =>
    VStep.vex2 (fun a b => some (zipL (vlanes w) cmpgtQ a b)) dst src1 src2 S
  | w, .vblendvp n dst src1 src2 mask, S =>
    VStep.blendv (blendvLanes n (vlanes w)) dst src1 src2 mask S
  | w, .vpcmpeq n dst src1 src2, S => match VStep.onesSelf dst src1 src2 S with
    | some r => some r
    | none => match n with
      | .W8 => VStep.vex2 (fun a b => some (cmpeqBLanes (vlanes w) a b)) dst src1 src2 S
      | .W32 => VStep.vex2 (fun a b => some (zip32 (vlanes w) cmpeqDword a b)) dst src1 src2 S
      | .W64 => VStep.vex2 (fun a b => some (zipL (vlanes w) cmpeqQ a b)) dst src1 src2 S
      | _ => none
  | _, .vextracti128 dst src imm, S | _, .vextractf128 dst src imm, S => VStep.ext128 dst src imm S
  | _, _, _ => none

/-- One directive's symbolic step: a label and an alignment padded with no-ops are no-ops, data is
not code, only 64-bit addresses. -/
def stepD : Directive → SState → Option (SState × Exit)
  | .label _, S => some (S, .fall)
  | .align _ (some 0x90), S => some (S, .fall)
  | .instr (.regular .W64 _ op), S => stepOp op S
  | .instr (.avx .W64 _ op), S => stepAvx op S
  | _, _ => none

/-- A `call` through a symbolic target (`callq *40(%r8)`), which `stepD` does not follow: the state
after it and the address it calls. -/
def stepCallVal : Directive → SState → Option (SState × Sym)
  | .instr (.regular .W64 _ (.call t)), S => Step.callVal t S
  | _, _ => none

/-- A `jmp` through a symbolic target (a tail call `jmpq *40(%r8)`): the address it goes to. -/
def stepJmpVal : Directive → SState → Option Sym
  | .instr (.regular .W64 _ (.jmp t)), S => Step.jmpVal t S
  | _, _ => none

/-- A `lock cmpxchg` whose exchange is not known to succeed (`stepD` follows only where RAX is, symbolically,
the word): the state where RAX is the word, the state where it is not, and the condition that it is. -/
def stepCmpxchg : Directive → SState → Option (SState × SState × SBool)
  | .instr (.regular .W64 _ (.lock (.cmpxchg src) a)), S => Step.lockCmpxchgFork src a S
  | _, _ => none

/-- **The symbolic executor**: the block `ds` run on `S`, and how it ends. Only its last directive
may branch. -/
def exec : List Directive → SState → Option (SState × Exit)
  | [], S => some (S, .fall)
  | d :: ds, S =>
    match stepD d S with
    | some (S', .fall) => exec ds S'
    | some (S', x) =>
      match ds with
      | [] => some (S', x)
      | _ :: _ => none
    | none => none

end Sym

end

end NativeRustcX64
