module

public import X86.Sym.Basic

/-!
# The symbolic executor

`Sym.exec ds S`: the basic block `ds` run on the symbolic state `S`, with how it ends, or `none`
where the executor cannot follow it (an instruction form it does not know, an operand it does not
know, an access it cannot place in a region, a branch before the last directive, an address size
other than 64 bits). Each instruction form's symbolic step mirrors Kraken's semantics
(`Operation.interp`); the smart constructors (`mkBin`, `mkUn`, `mkCmp`, ...) fold constants and
keep addresses of the form `ptr r off` (a region's base plus a constant), which
`X86.Sym.Smart` proves sound; a load at a conditional address (from `CMOV`) is the
conditional of the loads. Flags Kraken leaves undefined, or that the executor does not follow (the
overflow of shifts, the carry and overflow of rotations, the flags of `IMUL`, `SHLD`, `SHRD` and
of shifts by `%cl`, the flags of `MUL` but CF and OF, of `TZCNT` and `LZCNT` but CF and ZF), become
unknown. All functions are structural, for the kernel to evaluate.
-/

namespace X86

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

/-- A register operand; its full 64-bit value. The high byte registers are not followed. -/
def getR (S : SState) {w : Width} : Reg w → Option Sym
  | .low r _ => S.reg r
  | _ => none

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

/-- An immediate's low byte. -/
def immByte (c : ConstExpr) : Option Nat := do
  let k ← constInt c
  some (k.toBitVec.take 8).toNat

/-- A position-independent symbolic constant; GOT slots remain symbolic addresses. -/
def constSym : ConstExpr → Option Sym
  | .int64 k => some (.lit k.toBitVec.toNat)
  | .label l => some (.label l)
  | .gotSlot l => some (.gotSlot l)
  | .add a b => do some (mkAdd64 (← constSym a) (← constSym b))
  | .sub a b => do some (mkSub64 (← constSym a) (← constSym b))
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

/-- The base register of an address, `0` if none; RIP and the FS segment's base are not bases here. -/
def baseSym (S : SState) : Option RegOrRip → Option Sym
  | none => some (.lit 0)
  | some (.reg r) => S.reg r
  | some .rip => none
  | some .fs => none

/-- The scaled index of an address, `0` if none. -/
def indexSym (S : SState) : Option AddrIndex → Option Sym
  | none => some (.lit 0)
  | some ⟨r, sc⟩ => (S.reg r).map fun v => mkBin .mul .W64 v (.lit sc.bytes)

/-- An address operand (`AddrExpr.interp`, 64-bit addresses): a RIP-relative label (plus a constant), or a base
register plus a scaled index plus a constant (summed in that order, the constant last). -/
def addr (S : SState) (a : AddrExpr) : Option Sym :=
  match a.disp with
  | .sub (.label l) .after_current_instruction =>
    match a.base, a.idx with
    | some .rip, none => some (.label l)
    | _, _ => none
  | .sub (.add (.label l) (.int64 k)) .after_current_instruction =>
    match a.base, a.idx with
    | some .rip, none => some (mkAdd64 (.label l) (.lit k.toBitVec.toNat))
    | _, _ => none
  | .sub (.gotSlot l) .after_current_instruction =>
    match a.base, a.idx with
    | some .rip, none => some (.gotSlot l)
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

/-- The largest value an index can have by the bounds: a value `x` with a bound `(x, B)`,
possibly scaled (`x * s`, an index register of an address). -/
def idxMax (S : SState) : Sym → Option Nat
  | .bin .mul .W64 x (.lit s) => (S.bounds.lookup x).map fun B => (B - 1) * s
  | x => (S.bounds.lookup x).map fun B => B - 1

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
constant), `x << j` (a shift by a constant below 64), else the index itself at scale `1`. -/
def idxScale : Sym → Sym × Nat
  | .bin .mul .W64 x (.lit s) => (x, s)
  | .bin .shl .W64 x (.lit j) => if j < 64 then (x, 2 ^ j) else (.bin .shl .W64 x (.lit j), 1)
  | x => (x, 1)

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
value `x`, the scale `s` and the bound `B`, `i = s * x` (`idxScale`), `0 < n ≤ s`, every slot in
the region. -/
def slotsAt (S : SState) (p i : Sym) (d : Int) (n : Nat) :
    Option (Nat × Nat × Sym × Nat × Nat) :=
  match S.toPtr p, S.bounds.lookup (idxScale i).1 with
  | some (r, o), some B =>
    match S.regions[r]? with
    | some sz =>
      if 0 ≤ o + d ∧ n ≤ (idxScale i).2 ∧ 0 < n ∧ 0 < B ∧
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

/-- An indexed access of `n` bytes at `a` as slots (`slotsAt`): a pointer plus an index, possibly
plus a literal. -/
def slots (S : SState) (a : Sym) (n : Nat) : Option (Nat × Nat × Sym × Nat × Nat) :=
  match a with
  | .bin .add .W64 (.bin .add .W64 x y) (.lit c) => S.slots2 x y (litInt c) n
  | .bin .add .W64 x y => S.slots2 x y 0 n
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

/-- `S` with region `r`'s base a multiple of `2 ^ k` (a fact a proof adds, `Match.withAlign`). -/
def withAlign (S : SState) (r k : Nat) : SState :=
  { S with aligns := (r, k) :: S.aligns }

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
slots of an index with a bound (`storeSlots`). -/
def storeAt (S : SState) (a : Sym) (n : Nat) (v : Sym) : Option SState :=
  match S.access a n with
  | some (r, o) => some (S.store r o n v)
  | none =>
    match S.slots a n with
    | some (r, o, x, s, B) => some (S.storeSlots r o s n x v B)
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

/-- Bit offsets use the full operand-width register, but only the immediate's low byte. -/
def bitOffset (S : SState) {w : Width} : BitOffset w → Option Sym
  | .reg r => S.getR r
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

end SState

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
def bt (base : Reg w) (offset : BitOffset w) (S : SState) : Option (SState × Exit) :=
  if w == .W8 then none else do
    let a ← S.getR base
    let b ← S.bitOffset offset
    fall (S.setFlags ⟨some (mkCmp .bit w a b), S.flags.zf, none, none⟩)

/-- `BTS` has `BT`'s flags and sets the selected bit in the base register. -/
def bts (base : Reg w) (offset : BitOffset w) (S : SState) : Option (SState × Exit) :=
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
`src`; CF and OF whether the high half is nonzero, the other flags unknown. -/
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

/-- `RORX dst, src, imm`; the flags unchanged. -/
def rorx (dst : Reg w) (src : RegOrMem w) (imm : ConstExpr) (S : SState) : Option (SState × Exit) := do
  let a ← S.readRM src
  let k ← immByte imm
  let S' ← S.setR dst (mkBin .ror w a (.lit k))
  fall S'

/-- `ANDN dst, src1, src2`: CF and OF clear, ZF and SF of the result. -/
def andn (dst src1 : Reg w) (src2 : RegOrMem w) (S : SState) : Option (SState × Exit) := do
  let b ← S.readRM src2
  let a ← S.getR src1
  let v := mkBin .and w (mkUn .not w a) b
  let S' ← (S.setFlags (logicFlags w v)).setR dst v
  fall S'

/-- `BLSR dst, src`: CF whether the source is zero, OF clear, ZF and SF of the result. -/
def blsr (dst : Reg w) (src : RegOrMem w) (S : SState) : Option (SState × Exit) := do
  let a ← S.readRM src
  let v := mkBin .and w a (mkBin .sub w a (.lit 1))
  let S' ← (S.setFlags (resultFlags w v (some (mkCmp .eq w a (.lit 0))) (some (.lit false)))).setR dst v
  fall S'

/-- `BZHI dst, src, index`: CF whether the index's low byte is at least the width, OF clear, ZF and SF of the
result. -/
def bzhi (dst : Reg w) (src : RegOrMem w) (index : Reg w) (S : SState) : Option (SState × Exit) := do
  let a ← S.readRM src
  let n ← S.getR index
  let v := mkBin .bzhi w a n
  let S' ← (S.setFlags (resultFlags w v (some (mkNot (mkCmp .ult .W8 n (.lit w.bits)))) (some (.lit false)))).setR
    dst v
  fall S'

/-- `TZCNT`/`LZCNT dst, src` with `op` the count: CF whether the source is zero, ZF whether the count is, the
other flags unknown. -/
def zcnt (op : UnOp) (dst : Reg w) (src : RegOrMem w) (S : SState) : Option (SState × Exit) := do
  let a ← S.readRM src
  let v := mkUn op w a
  let S' ← (S.setFlags ⟨some (mkCmp .eq w a (.lit 0)), some (mkCmp .eq w v (.lit 0)), none, none⟩).setR dst v
  fall S'

/-- `POPCNT dst, src`: ZF whether the source is zero, the other flags clear. -/
def popcnt (dst : Reg w) (src : RegOrMem w) (S : SState) : Option (SState × Exit) := do
  let a ← S.readRM src
  let f : SFlags := ⟨some (.lit false), some (mkCmp .eq w a (.lit 0)), some (.lit false), some (.lit false)⟩
  let S' ← (S.setFlags f).setR dst (mkUn .popcnt w a)
  fall S'

/-- `MULX hi, lo, src`: `lo` then `hi` the halves of the product of `src` and RDX; the flags unchanged. -/
def mulx (hi lo : Reg w) (src : RegOrMem w) (S : SState) : Option (SState × Exit) := do
  let a ← S.readRM src
  let b ← S.getR (.low .rdx w)
  let S₁ ← S.setR lo (mkBin .mul w a b)
  let S₂ ← S₁.setR hi (mkBin .mulhi w a b)
  fall S₂

/-- `MOVBE dst, src`. -/
def movbe (dst : Dst w) (src : RegOrMem w) (S : SState) : Option (SState × Exit) := do
  let a ← S.readRM src
  let S' ← S.writeDst dst (mkUn .byteSwap w a)
  fall S'

/-- `CALL`: resolve the target before pushing the return address (`Sym.retAddr`). -/
def call (t : RelRegOrMem) (S : SState) : Option (SState × Exit) := do
  let l ← S.target t
  let sp ← S.reg .rsp
  let sp' := mkSub64 sp (.lit 8)
  let S' ← (S.setReg .rsp (some sp')).storeAt sp' 8 .retAddr
  some (S', .call l)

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
  | _, .bt base offset, S => Step.bt base offset S
  | _, .bts base offset, S => Step.bts base offset S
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
  | _, .shlx dst src cnt, S => Step.shiftX .shl dst src cnt S
  | _, .shrx dst src cnt, S => Step.shiftX .shr dst src cnt S
  | _, .sarx dst src cnt, S => Step.shiftX .sar dst src cnt S
  | _, .rorx dst src imm, S => Step.rorx dst src imm S
  | _, .andn dst src1 src2, S => Step.andn dst src1 src2 S
  | _, .blsr dst src, S => Step.blsr dst src S
  | _, .bzhi dst src index, S => Step.bzhi dst src index S
  | _, .tzcnt dst src, S => Step.zcnt .tzcnt dst src S
  | _, .lzcnt dst src, S => Step.zcnt .lzcnt dst src S
  | _, .popcnt dst src, S => Step.popcnt dst src S
  | _, .mulx hi lo src, S => Step.mulx hi lo src S
  | _, .movbe dst src, S => Step.movbe dst src S
  | _, .jcc cc l, S => do
    let c ← condSym cc S.flags
    some (S, .cond c l)
  | _, .jmp t, S => do
    let l ← S.target t
    some (S, .jump l)
  | _, .call t, S => Step.call t S
  | _, .ret, S => Step.ret S
  | _, .nop _, S => fall S
  | _, .nopalign _ _, S => fall S
  | _, _, _ => none

/-! ## Vector instructions

A vector register is a `VSym` whose low bits of the instruction's width are the operand; a vector in memory is its
64-bit lanes, loaded and stored as 8-byte scalars (`vload`, `vstore`), so the scalar memory model places them and
forwards a store to a later load. -/

/-- The 64-bit lane `k` of a vector; a lane of `lanes4` is that lane's value. -/
def mkVLane (v : VSym) (k : Nat) : Sym :=
  match v, k with
  | .lanes4 a _ _ _, 0 => a
  | .lanes4 _ b _ _, 1 => b
  | .lanes4 _ _ c _, 2 => c
  | .lanes4 _ _ _ d, 3 => d
  | v, k => .vlane v k

/-- The low `w` bits of a vector, zero-extended (`VUn.low`); of `lanes4`, its lanes, the upper two zero at 128 bits, so
that moves through registers and memory keep a vector's lanes flat. -/
def mkVLow (w : AvxWidth) (v : VSym) : VSym :=
  match w, v with
  | .W256, .lanes4 a b c d => .lanes4 a b c d
  | .W128, .lanes4 a b _ _ => .lanes4 a b (.lit 0) (.lit 0)
  | w, v => .un .low w v

/-- The 128-bit lane `j` of a vector of width `w` (`VUn.extract128`); of a 256-bit `lanes4`, moved or not, that
lane's two lanes. -/
def mkExtract (j : Nat) (w : AvxWidth) (v : VSym) : VSym :=
  match w, v, j with
  | .W256, .lanes4 a b _ _, 0 | .W256, .un .low .W256 (.lanes4 a b _ _), 0 => .lanes4 a b (.lit 0) (.lit 0)
  | .W256, .lanes4 _ _ c d, 1 | .W256, .un .low .W256 (.lanes4 _ _ c d), 1 => .lanes4 c d (.lit 0) (.lit 0)
  | w, v, j => .un (.extract128 j) w v

/-- Whether a binary operation acts on each 64-bit lane alone, as `mkLane2`. -/
def laneWise : VBin → Bool
  | .and | .andn | .or | .xor | .addq => true
  | _ => false

/-- A lane-wise operation on one 64-bit lane. -/
def mkLane2 : VBin → Sym → Sym → Sym
  | .and, a, b => .bin .and .W64 a b
  | .andn, a, b => .bin .and .W64 (.un .not .W64 a) b
  | .or, a, b => .bin .or .W64 a b
  | .addq, a, b => .bin .add .W64 a b
  | _, a, b => .bin .xor .W64 a b

/-- Qword `k` of the `VPSHUFB` index vector rotating each 64-bit lane left by `r` bytes. -/
def rotMask (r k : Nat) : Nat := (List.range 8).foldl (fun acc t => acc + (8 * k + (t + 8 - r) % 8) * 256 ^ t) 0

/-- The byte rotation of each 64-bit lane a literal `VPSHUFB` index vector makes, if it makes one. -/
def rotOfMask : Sym → Sym → Sym → Sym → Option Nat
  | .lit m0, .lit m1, .lit m2, .lit m3 => (List.range 8).find? fun r =>
    m0 == rotMask r 0 && m1 == rotMask r 1 && m2 == rotMask r 2 && m3 == rotMask r 3
  | _, _, _, _ => none

/-- A closed vector, four literal lanes, as its value. -/
def litVal : VSym → Option (BitVec 512)
  | .lanes4 (.lit a) (.lit b) (.lit c) (.lit d) =>
    some (((BitVec.ofNat 64 d ++ BitVec.ofNat 64 c) ++ (BitVec.ofNat 64 b ++ BitVec.ofNat 64 a)).zeroExtend 512)
  | _ => none

/-- A value zero above 256 bits as four literal lanes. -/
def ofVal (x : BitVec 512) : Option VSym :=
  if x.toNat < 2 ^ 256 then
    some (.lanes4 (.lit (x.extractLsb' 0 64).toNat) (.lit (x.extractLsb' 64 64).toNat)
      (.lit (x.extractLsb' 128 64).toNat) (.lit (x.extractLsb' 192 64).toNat))
  else none

/-- A binary vector operation on closed operands, computed. -/
def foldVBin (op : VBin) (w : AvxWidth) (a b : VSym) : Option VSym := do
  let x ← litVal a
  let y ← litVal b
  ofVal (op.apply w x y)

/-- A unary vector operation on a closed operand, computed. -/
def foldVUn (op : VUn) (w : AvxWidth) (a : VSym) : Option VSym := do
  let x ← litVal a
  ofVal (op.apply w x)

/-- An operation zero on equal operands (`XOR`, `ANDN` of a register with itself). -/
def selfZero : VBin → Bool
  | .xor | .andn => true
  | _ => false

/-- A binary vector operation; on closed operands its value; on equal operands of `XOR` or `ANDN` zero; of two
256-bit `lanes4`, a lane-wise one or a byte rotation of each lane is its lanes. -/
def mkVBin (op : VBin) (w : AvxWidth) (a b : VSym) : VSym :=
  match foldVBin op w a b with
  | some v => v
  | none =>
  if selfZero op ∧ a = b then .lanes4 (.lit 0) (.lit 0) (.lit 0) (.lit 0) else
  match op, w, a, b with
  | .shuffleBytes, .W256, .lanes4 a0 a1 a2 a3, .lanes4 b0 b1 b2 b3 => match rotOfMask b0 b1 b2 b3 with
    | some r => .lanes4 (.bin .rol .W64 a0 (.lit (8 * r))) (.bin .rol .W64 a1 (.lit (8 * r)))
      (.bin .rol .W64 a2 (.lit (8 * r))) (.bin .rol .W64 a3 (.lit (8 * r)))
    | none => .bin .shuffleBytes .W256 (.lanes4 a0 a1 a2 a3) (.lanes4 b0 b1 b2 b3)
  | op, .W256, .lanes4 a0 a1 a2 a3, .lanes4 b0 b1 b2 b3 =>
    if laneWise op then .lanes4 (mkLane2 op a0 b0) (mkLane2 op a1 b1) (mkLane2 op a2 b2) (mkLane2 op a3 b3)
    else .bin op .W256 (.lanes4 a0 a1 a2 a3) (.lanes4 b0 b1 b2 b3)
  | op, w, a, b => .bin op w a b

/-- A unary vector operation; on a closed operand its value; of a 256-bit `lanes4`, a shift of each lane or the low
lane's broadcast is its lanes. -/
def mkVUn (op : VUn) (w : AvxWidth) (a : VSym) : VSym :=
  match foldVUn op w a with
  | some v => v
  | none =>
  match op, w, a with
  | .shlq n, .W256, .lanes4 a0 a1 a2 a3 =>
    if n < 64 then .lanes4 (.bin .shl .W64 a0 (.lit n)) (.bin .shl .W64 a1 (.lit n)) (.bin .shl .W64 a2 (.lit n))
      (.bin .shl .W64 a3 (.lit n))
    else .lanes4 (.lit 0) (.lit 0) (.lit 0) (.lit 0)
  | .shrq n, .W256, .lanes4 a0 a1 a2 a3 =>
    if n < 64 then .lanes4 (.bin .shr .W64 a0 (.lit n)) (.bin .shr .W64 a1 (.lit n)) (.bin .shr .W64 a2 (.lit n))
      (.bin .shr .W64 a3 (.lit n))
    else .lanes4 (.lit 0) (.lit 0) (.lit 0) (.lit 0)
  | .broadcast 64, .W256, .lanes4 a0 _ _ _ => .lanes4 a0 a0 a0 a0
  | op, w, a => .un op w a

namespace SState

/-- Vector register `r` set to `v` (`none`: unknown); the list padded to every register. -/
def setVReg (S : SState) (r : RegMm) (v : Option VSym) : SState :=
  { S with vregs := (S.vregs ++ List.replicate (32 - S.vregs.length) none).set r.idx v }

/-- A vector of width `w` loaded at `a`, its 64-bit lanes from the lowest. -/
def vload (S : SState) (a : Sym) : AvxWidth → Option VSym
  | .W128 => do
    let x ← S.loadAt a 8
    let y ← S.loadAt (mkAdd64 a (.lit 8)) 8
    some (.lanes4 x y (.lit 0) (.lit 0))
  | .W256 => do
    let x ← S.loadAt a 8
    let y ← S.loadAt (mkAdd64 a (.lit 8)) 8
    let z ← S.loadAt (mkAdd64 a (.lit 16)) 8
    let t ← S.loadAt (mkAdd64 a (.lit 24)) 8
    some (.lanes4 x y z t)
  | .W512 => none

/-- The low `w` bits of `v` stored at `a`, lane by lane. -/
def vstore (S : SState) (a : Sym) (v : VSym) : AvxWidth → Option SState
  | .W128 => do
    let S ← S.storeAt a 8 (mkVLane v 0)
    S.storeAt (mkAdd64 a (.lit 8)) 8 (mkVLane v 1)
  | .W256 => do
    let S ← S.storeAt a 8 (mkVLane v 0)
    let S ← S.storeAt (mkAdd64 a (.lit 8)) 8 (mkVLane v 1)
    let S ← S.storeAt (mkAdd64 a (.lit 16)) 8 (mkVLane v 2)
    S.storeAt (mkAdd64 a (.lit 24)) 8 (mkVLane v 3)
  | .W512 => none

/-- Whether an access of `n` bytes at `a` is aligned: at an offset of a region that is a multiple of `n`, the region's
base a multiple of a power of two that `n` divides (`SState.aligns`). -/
def aligned (S : SState) (a : Sym) (n : Nat) : Bool :=
  match S.access a n with
  | some (r, o) => o % n == 0 && S.aligns.any fun p => p.1 == r && 2 ^ p.2 % n == 0
  | none => false

/-- A vector operand of an aligned move (`checkAlign`): a memory one must be aligned. -/
def vreadA (S : SState) {w : AvxWidth} : AvxRegOrMem w → Option VSym
  | .avx r => S.vreg r.base
  | .mem a => do
    let x ← S.addr a
    if S.aligned x w.bytes then S.vload x w else none

/-- A destination of an aligned move (`checkAlign`): a memory one must be aligned. -/
def vwriteA (S : SState) {w : AvxWidth} (d : AvxDst w) (u : VSym) : Option SState :=
  match d with
  | .avx r => some (S.setVReg r.base (some u))
  | .mem a => do
    let x ← S.addr a
    if S.aligned x w.bytes then S.vstore x u w else none

/-- A scalar of width `n` loaded at `a`, the low end of a vector. -/
def vloadN (S : SState) (a : Sym) (n : Width) : Option VSym := do
  let v ← S.loadAt a n.bytes
  some (.lanes4 v (.lit 0) (.lit 0) (.lit 0))

/-- A narrow vector operand (`AvxRegOrMem.interpNarrow`): an XMM register, or `bits` bits from memory into the low
end. -/
def vreadN (S : SState) (bits : Nat) : AvxRegOrMem .W128 → Option VSym
  | .avx r => S.vreg r.base
  | .mem a => do
    let x ← S.addr a
    match bits with
    | 8 => S.vloadN x .W8
    | 16 => S.vloadN x .W16
    | 32 => S.vloadN x .W32
    | 64 => S.vloadN x .W64
    | _ => S.vload x .W128

/-- A vector register or memory operand of width `w` (`AvxRegOrMem.interp`, unaligned); its low `w` bits are the
value. -/
def vread (S : SState) {w : AvxWidth} : AvxRegOrMem w → Option VSym
  | .avx r => S.vreg r.base
  | .mem a => do
    let x ← S.addr a
    S.vload x w

/-- A write of width `w` of a value already zero-extended (`MachineData.setAvx`, unaligned). -/
def vwrite (S : SState) {w : AvxWidth} (d : AvxDst w) (u : VSym) : Option SState :=
  match d with
  | .avx r => some (S.setVReg r.base (some u))
  | .mem a => do
    let x ← S.addr a
    S.vstore x u w

end SState

namespace Step
variable {w : AvxWidth}

/-- A move of width `w`, unaligned. -/
def vmov (dst : AvxDst w) (src : AvxRegOrMem w) (S : SState) : Option (SState × Exit) := do
  let v ← S.vread src
  let S' ← S.vwrite dst (mkVLow w v)
  fall S'

/-- An aligned move of width `w` (`VMOVDQA`, `VMOVAPS`). -/
def vmovA (dst : AvxDst w) (src : AvxRegOrMem w) (S : SState) : Option (SState × Exit) := do
  let v ← S.vreadA src
  let S' ← S.vwriteA dst (mkVLow w v)
  fall S'

/-- A binary vector operation, `src2` read first as Kraken does. -/
def vbin (op : VBin) (dst : AvxDst w) (src1 src2 : AvxRegOrMem w) (S : SState) : Option (SState × Exit) := do
  let b ← S.vread src2
  let a ← S.vread src1
  let S' ← S.vwrite dst (mkVBin op w a b)
  fall S'

/-- A unary vector operation. -/
def vun (op : VUn) (dst : AvxDst w) (src : AvxRegOrMem w) (S : SState) : Option (SState × Exit) := do
  let a ← S.vread src
  let S' ← S.vwrite dst (mkVUn op w a)
  fall S'

/-- A unary vector operation of width `w` of a narrow operand (`interpNarrow`): broadcasts, widening moves. -/
def vunN (op : VUn) (bits : Nat) (dst : AvxDst w) (src : AvxRegOrMem .W128) (S : SState) :
    Option (SState × Exit) := do
  let a ← S.vreadN bits src
  let S' ← S.vwrite dst (mkVUn op w a)
  fall S'

/-- `VBROADCASTI128`, `VBROADCASTF128`. -/
def vbroadcast128 (dst : AvxDst w) (src : AvxRegOrMem .W128) (S : SState) : Option (SState × Exit) := do
  let a ← S.vread src
  let S' ← S.vwrite dst (.un .broadcast128 w a)
  fall S'

/-- `VEXTRACTI128` of the 128-bit lane `j`. -/
def vextract (j : Nat) (dst : AvxDst .W128) (src : AvxRegOrMem w) (S : SState) : Option (SState × Exit) := do
  let a ← S.vread src
  let S' ← S.vwrite dst (mkExtract j w a)
  fall S'

/-- `VINSERTI128`, `VINSERTF128` into the 128-bit lane `j`, `src2` read first as Kraken does. -/
def vinsert (j : Nat) (dst : AvxDst w) (src1 : AvxRegOrMem w) (src2 : AvxRegOrMem .W128) (S : SState) :
    Option (SState × Exit) := do
  let b ← S.vread src2
  let a ← S.vread src1
  let S' ← S.vwrite dst (.bin (.insert128 j) w a b)
  fall S'

/-- `VPBLENDVB`, `src2` read first as Kraken does. -/
def vblendv (dst : AvxDst w) (src1 src2 : AvxRegOrMem w) (mask : AvxReg w) (S : SState) :
    Option (SState × Exit) := do
  let b ← S.vread src2
  let a ← S.vread src1
  let c ← S.vreg mask.base
  let S' ← S.vwrite dst (.blendv w a b c)
  fall S'

/-- `VMOVD`/`VMOVQ` (`n` 32 or 64 bits) and `VMOVSD` into a vector register: the low `n` bits of a general register
or memory, zero-extended. -/
def vmovIn (n : Width) (dst : AvxReg w) (src : RegOrMem n) (S : SState) : Option (SState × Exit) := do
  let v ← S.readRM src
  fall (S.setVReg dst.base (some (.lanes4 (mkUn .trunc n v) (.lit 0) (.lit 0) (.lit 0))))

/-- `VMOVQ` between vector registers: the low 64 bits, zero-extended. -/
def vmovq (dst src : AvxReg w) (S : SState) : Option (SState × Exit) := do
  let v ← S.vreg src.base
  fall (S.setVReg dst.base (some (.lanes4 (mkVLane v 0) (.lit 0) (.lit 0) (.lit 0))))

/-- `VMOVD`/`VMOVQ` out of a vector register: its low `n` bits to a general register or memory. -/
def vmovOut (n : Width) (dst : Dst n) (src : AvxReg w) (S : SState) : Option (SState × Exit) := do
  let v ← S.vreg src.base
  let S' ← S.writeDst dst (mkUn .trunc n (mkVLane v 0))
  fall S'

/-- `VPEXTRQ` of the 64-bit lane `j`. -/
def vpextrq (j : Nat) (dst : Dst .W64) (src : AvxReg w) (S : SState) : Option (SState × Exit) := do
  let v ← S.vreg src.base
  let S' ← S.writeDst dst (mkVLane v j)
  fall S'

/-- `VPTEST`: ZF whether `src1 & src2` is zero, CF whether `~src1 & src2` is, SF and OF clear. -/
def vptest (src1 : AvxReg w) (src2 : AvxRegOrMem w) (S : SState) : Option (SState × Exit) := do
  let b ← S.vread src2
  let a ← S.vreg src1.base
  fall (S.setFlags ⟨some (.vzero w (.bin .andn w a b)), some (.vzero w (.bin .and w a b)), some (.lit false),
    some (.lit false)⟩)

end Step

/-- One vector instruction's symbolic step (64-bit addresses). -/
def stepAvx : {w : AvxWidth} → AvxOperation w → SState → Option (SState × Exit)
  | _, .vmovdqu dst src, S => Step.vmov dst src S
  | _, .vmovups dst src, S => Step.vmov dst src S
  | _, .vmovdqa dst src, S => Step.vmovA dst src S
  | _, .vmovaps dst src, S => Step.vmovA dst src S
  | _, .vpand dst a b, S => Step.vbin .and dst a b S
  | _, .vpandn dst a b, S => Step.vbin .andn dst a b S
  | _, .vpor dst a b, S => Step.vbin .or dst a b S
  | _, .vpxor dst a b, S => Step.vbin .xor dst a b S
  | _, .vxorps dst a b, S => Step.vbin .xor dst a b S
  | _, .vpunpcklbw dst a b, S => Step.vbin (.unpack 8 false) dst a b S
  | _, .vpunpckhbw dst a b, S => Step.vbin (.unpack 8 true) dst a b S
  | _, .vpunpcklwd dst a b, S => Step.vbin (.unpack 16 false) dst a b S
  | _, .vpunpckhwd dst a b, S => Step.vbin (.unpack 16 true) dst a b S
  | _, .vpunpckldq dst a b, S => Step.vbin (.unpack 32 false) dst a b S
  | _, .vpunpckhdq dst a b, S => Step.vbin (.unpack 32 true) dst a b S
  | _, .vpunpcklqdq dst a b, S => Step.vbin (.unpack 64 false) dst a b S
  | _, .vpunpckhqdq dst a b, S => Step.vbin (.unpack 64 true) dst a b S
  | _, .vmovlhps dst a b, S => Step.vbin (.unpack 64 false) dst a b S
  | _, .vpaddq dst a b, S => Step.vbin .addq dst a b S
  | _, .vpshufb dst a b, S => Step.vbin .shuffleBytes dst a b S
  | _, .vperm2i128 dst a b imm, S => do Step.vbin (.permute128 (← immByte imm)) dst a b S
  | _, .vpclmulqdq dst a b imm, S => do Step.vbin (.clmul (← immByte imm)) dst a b S
  | _, .vgf2p8affineqb dst a b imm, S => do Step.vbin (.gf2p8affine (← immByte imm)) dst a b S
  | _, .vpblendw dst a b imm, S => do Step.vbin (.blendWords (← immByte imm)) dst a b S
  | _, .vpsllq dst a imm, S => do Step.vun (.shlq (← immByte imm)) dst a S
  | _, .vpsrlq dst a imm, S => do Step.vun (.shrq (← immByte imm)) dst a S
  | _, .vpslldq dst a imm, S => do Step.vun (.shlBytes (← immByte imm)) dst a S
  | _, .vpshufd dst a imm, S => do Step.vun (.shuffleDwords (← immByte imm)) dst a S
  | _, .vpermq dst a imm, S => do Step.vun (.permq (← immByte imm)) dst a S
  | _, .vpermd dst a b, S => Step.vbin .permd dst a b S
  | _, .vpblendvb dst a b mask, S => Step.vblendv dst a b mask S
  | _, .vpbroadcast n dst src, S => Step.vunN (.broadcast n.bits) n.bits dst src S
  | _, .vbroadcastsd dst src, S => Step.vunN (.broadcast 64) 64 dst src S
  | _, .vbroadcasti128 dst src, S => Step.vbroadcast128 dst src S
  | _, .vbroadcastf128 dst src, S => Step.vbroadcast128 dst src S
  | w, .vpmovx signed n dst src, S => Step.vunN (.pmovx signed n.bits) (w.bits / n.bits * 8) dst src S
  | _, .vextracti128 dst src imm, S => do Step.vextract ((← immByte imm) % 2) dst src S
  | _, .vinserti128 dst a b imm, S => do Step.vinsert ((← immByte imm) % 2) dst a b S
  | _, .vinsertf128 dst a b imm, S => do Step.vinsert ((← immByte imm) % 2) dst a b S
  | _, .vmovIn n dst src, S => Step.vmovIn n dst src S
  | _, .vmovsd dst src, S => Step.vmovIn .W64 dst src S
  | _, .vmovOut n dst src, S => Step.vmovOut n dst src S
  | _, .vmovq dst src, S => Step.vmovq dst src S
  | _, .vpextrq dst src imm, S => do Step.vpextrq ((← immByte imm) % 2) dst src S
  | _, .vptest a b, S => Step.vptest a b S
  | _, .vzeroupper, S =>
    fall { S with vregs := S.vregs.mapIdx fun i v => if i < 16 then v.map (.un .low .W128) else v }
  | _, _, _ => none

/-- One directive's symbolic step: a label is a no-op, data is not code, only 64-bit addresses. -/
def stepD : Directive → SState → Option (SState × Exit)
  | .label _, S => some (S, .fall)
  | .instr (.regular .W64 _ op), S => stepOp op S
  | .instr (.avx .W64 _ op), S => stepAvx op S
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

end X86
