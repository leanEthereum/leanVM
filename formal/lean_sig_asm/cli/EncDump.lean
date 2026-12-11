module

import Elf.Arm.Encoding
import Elf.Binary.DecodeArm

/-!
# The fields `Encodes` gives each instruction word (`enc-dump`)

Reads lines `PC WORD` (two numbers, decimal or `0x` hexadecimal) from standard input. For each it
prints one line

    PC WORD|FORM|PARAMS|ASM

where `FORM` is the constructor of `NativeRustcArm.Encoding.Encodes` that relates the word to its
instruction, `PARAMS` are the arguments of that constructor that are not fields of the word, in
Lean syntax, and `ASM` is the instruction with every operand written out. The instruction is the
one `decodeArmWord` returns: by `decodeArmWord_sound` and `Encodes.det` it is the instruction the
word encodes. `run/enc_objdump_arm.py` compares `ASM` with the disassembly of `llvm-objdump`, and
writes `SphincsAsm/Witness/EncArmForms.lean`, where the Lean kernel checks `FORM` and `PARAMS` for
one word of each form. Nothing here is trusted by a theorem.

`ASM` writes immediates in decimal and a PC-relative target as an absolute address. An
extended-register operand whose extension is `UXTX` in a 64-bit operation, or `UXTW` in a 32-bit
one, is written `lsl` when the destination or the first source is register 31, as assemblers do.
-/

namespace EncDump

open NativeRustc.Binary.Arm NativeRustcArm.Encoding

def regIdx (r : XReg) : Nat := gprs.idxOf r

def pre (W : RegWidth) : String := match W with | .W64 => "x" | .W32 => "w"

def zrS {W : RegWidth} : RegOrZr W → String
  | .low (.reg r) _ => s!"{pre W}{regIdx r}"
  | .low .XZR _ => s!"{pre W}zr"

def spS {W : RegWidth} : RegOrSp W → String
  | .low (.reg r) _ => s!"{pre W}{regIdx r}"
  | .low .SP _ => match W with | .W64 => "sp" | .W32 => "wsp"

def isSp {W : RegWidth} : RegOrSp W → Bool
  | .low .SP _ => true
  | _ => false

def condS : CondCode → String
  | .EQ => "eq" | .NE => "ne" | .CS => "hs" | .CC => "lo" | .MI => "mi" | .PL => "pl"
  | .VS => "vs" | .VC => "vc" | .HI => "hi" | .LS => "ls" | .GE => "ge" | .LT => "lt"
  | .GT => "gt" | .LE => "le" | .AL => "al" | .NV => "nv"

def condL : CondCode → String
  | .EQ => ".EQ" | .NE => ".NE" | .CS => ".CS" | .CC => ".CC" | .MI => ".MI" | .PL => ".PL"
  | .VS => ".VS" | .VC => ".VC" | .HI => ".HI" | .LS => ".LS" | .GE => ".GE" | .LT => ".LT"
  | .GT => ".GT" | .LE => ".LE" | .AL => ".AL" | .NV => ".NV"

def shiftS : ShiftType → String
  | .LSL => "lsl" | .LSR => "lsr" | .ASR => "asr" | .ROR => "ror"

def shiftL : ShiftType → String
  | .LSL => ".LSL" | .LSR => ".LSR" | .ASR => ".ASR" | .ROR => ".ROR"

def extS : ExtendType → String
  | .UXTB => "uxtb" | .UXTH => "uxth" | .UXTW => "uxtw" | .UXTX => "uxtx"
  | .SXTB => "sxtb" | .SXTH => "sxth" | .SXTW => "sxtw" | .SXTX => "sxtx"

def extL : ExtendType → String
  | .UXTB => ".UXTB" | .UXTH => ".UXTH" | .UXTW => ".UXTW" | .UXTX => ".UXTX"
  | .SXTB => ".SXTB" | .SXTH => ".SXTH" | .SXTW => ".SXTW" | .SXTX => ".SXTX"

def memExtS : MemExtendType → String
  | .UXTW => "uxtw" | .UXTX => "lsl" | .SXTW => "sxtw" | .SXTX => "sxtx"

def memExtL : MemExtendType → String
  | .UXTW => ".UXTW" | .UXTX => ".UXTX" | .SXTW => ".SXTW" | .SXTX => ".SXTX"

/-- A literal operand as a signed number. -/
def sImm : ConstExpr → String
  | .int64 v => toString v.toInt
  | _ => "?"

/-- A literal operand as an unsigned 64-bit number: an address. -/
def uImm : ConstExpr → String
  | .int64 v => toString v.toBitVec.toNat
  | _ => "?"

/-- A logical immediate of a `W`-bit operation, unsigned. -/
def lImm (W : RegWidth) : ConstExpr → String
  | .int64 v => toString (v.toBitVec.toNat % 2 ^ W.bits)
  | _ => "?"

/-- An immediate-offset address: offset, pre-index or post-index. -/
def immAddr (b : RegOrSp .W64) (a : ImmAddrExpr) : String × String :=
  match a.index with
  | none => (s!"[{spS b}, #{sImm a.imm}]", "uimm")
  | some .Pre => (s!"[{spS b}, #{sImm a.imm}]!", "pre")
  | some .Post => (s!"[{spS b}], #{sImm a.imm}", "post")

/-- A register-offset address, and the arguments of its constructor. -/
def regAddr (b : RegOrSp .W64) (r : MemExtRegExpr) : String × String :=
  (s!"[{spS b}, {zrS r.reg.reg}, {memExtS r.ext.type} #{memAmountCode r.ext.amount}]",
   s!"{memExtL r.ext.type} .E{memAmountCode r.ext.amount}")

/-- A single-register load or store: form, arguments and text. `v` is the root of the names of
its constructors and `mn` its mnemonic. -/
def single {W : RegWidth} (v mn : String) (t : RegOrZr W) (a : AddrExpr) : String × String × String :=
  match a.off with
  | .imm ia =>
    let (s, k) := immAddr a.base ia
    (s!"{v}_{k}", "", s!"{mn} {zrS t}, {s}")
  | .reg r =>
    let (s, p) := regAddr a.base r
    (s!"{v}_reg", p, s!"{mn} {zrS t}, {s}")

def unscaled {W : RegWidth} (v mn : String) (t : RegOrZr W) (a : UnscaledAddrExpr) :
    String × String × String :=
  (v, "", s!"{mn} {zrS t}, [{spS a.base}, #{sImm a.imm}]")

def pair {W : RegWidth} (v mn : String) (t t2 : RegOrZr W) (a : AddrExpr) :
    String × String × String :=
  match a.off with
  | .imm ia =>
    let p := match ia.index with
      | none => "none" | some .Pre => "(some .Pre)" | some .Post => "(some .Post)"
    (v, p, s!"{mn} {zrS t}, {zrS t2}, {(immAddr a.base ia).1}")
  | .reg _ => ("?", "", "?")

def wsuf (W : RegWidth) : String := match W with | .W64 => "64" | .W32 => "32"

/-- The second operand of an add or subtract of an immediate or an extended register. -/
def addOperand (W : RegWidth) (v mn : String) (d n : String) (sp31 : Bool) :
    ExtOrImmReg → String × String × String
  | .imm i =>
    let (sh, n12) := match i.shift with | .S0 => (".S0", 0) | .S12 => (".S12", 12)
    (s!"{v}_imm", sh, s!"{mn} {d}, {n}, #{sImm i.imm}, lsl #{n12}")
  | .ext e =>
    let amt := extAmountCode e.ext.amount
    let plain := sp31 && (match W, e.ext.type with
      | .W64, .UXTX => true | .W32, .UXTW => true | _, _ => false)
    let x := if plain then "lsl" else extS e.ext.type
    (s!"{v}_ext", s!"{extL e.ext.type} .E{amt}", s!"{mn} {d}, {n}, {zrS e.reg.reg}, {x} #{amt}")

def shifted {W : RegWidth} (v mn : String) (d n : RegOrZr W) (s : ShiftRegExpr W) :
    String × String × String :=
  (v, shiftL s.shift, s!"{mn} {zrS d}, {zrS n}, {zrS s.reg}, {shiftS s.shift} #{s.amount.toInt}")

def movw {W : RegWidth} (v mn : String) (d : RegOrZr W) (i : ConstExpr) (s : MovShift W) :
    String × String × String :=
  (v, s!".LSL{s.toNat}", s!"{mn} {zrS d}, #{sImm i}, lsl #{s.toNat}")

/-- The form, the constructor arguments and the text of an instruction. -/
def describe : Instr → String × String × String
  | ⟨_, .NOP⟩ => ("nop", "", "nop")
  | ⟨_, .ADR d t⟩ => ("adr", "", s!"adr {zrS d}, {uImm t}")
  | ⟨_, .ADRP d t⟩ => ("adrp", "", s!"adrp {zrS d}, {uImm t}")
  | ⟨W, .ADD_e d n o⟩ => addOperand W "add" "add" (spS d) (spS n) (isSp d || isSp n) o
  | ⟨W, .ADDS_e d n o⟩ => addOperand W "adds" "adds" (zrS d) (spS n) (isSp n) o
  | ⟨W, .SUB_e d n o⟩ => addOperand W "sub" "sub" (spS d) (spS n) (isSp d || isSp n) o
  | ⟨W, .SUBS_e d n o⟩ => addOperand W "subs" "subs" (zrS d) (spS n) (isSp n) o
  | ⟨W, .AND_i d n i⟩ => ("and_imm", "_", s!"and {spS d}, {zrS n}, #{lImm W i}")
  | ⟨W, .ORR_i d n i⟩ => ("orr_imm", "_", s!"orr {spS d}, {zrS n}, #{lImm W i}")
  | ⟨W, .EOR_i d n i⟩ => ("eor_imm", "_", s!"eor {spS d}, {zrS n}, #{lImm W i}")
  | ⟨W, .ANDS_i d n i⟩ => ("ands_imm", "_", s!"ands {zrS d}, {zrS n}, #{lImm W i}")
  | ⟨_, .MOVN d i s⟩ => movw "movn" "movn" d i s
  | ⟨_, .MOVZ d i s⟩ => movw "movz" "movz" d i s
  | ⟨_, .MOVK d i s⟩ => movw "movk" "movk" d i s
  | ⟨_, .SBFM d n r s⟩ => ("sbfm", "", s!"sbfm {zrS d}, {zrS n}, #{r}, #{s}")
  | ⟨_, .BFM d n r s⟩ => ("bfm", "", s!"bfm {zrS d}, {zrS n}, #{r}, #{s}")
  | ⟨_, .UBFM d n r s⟩ => ("ubfm", "", s!"ubfm {zrS d}, {zrS n}, #{r}, #{s}")
  | ⟨_, .EXTR d n m l⟩ => ("extr", "", s!"extr {zrS d}, {zrS n}, {zrS m}, #{l}")
  | ⟨_, .B t⟩ => ("b", "", s!"b {uImm t}")
  | ⟨_, .BL t⟩ => ("bl", "", s!"bl {uImm t}")
  | ⟨_, .B_cond c t⟩ => ("b_cond", condL c, s!"b.{condS c} {uImm t}")
  | ⟨_, .CBZ r t⟩ => ("cbz", "", s!"cbz {zrS r}, {uImm t}")
  | ⟨_, .CBNZ r t⟩ => ("cbnz", "", s!"cbnz {zrS r}, {uImm t}")
  | ⟨_, .TBZ r b t⟩ => ("tbz", "", s!"tbz {zrS r}, #{b}, {uImm t}")
  | ⟨_, .TBNZ r b t⟩ => ("tbnz", "", s!"tbnz {zrS r}, #{b}, {uImm t}")
  | ⟨_, .BR r⟩ => ("br", "", s!"br {zrS r}")
  | ⟨_, .BLR r⟩ => ("blr", "", s!"blr {zrS r}")
  | ⟨_, .RET r⟩ => ("ret", "", s!"ret {zrS r}")
  | ⟨W, .LDP t t2 a⟩ => pair s!"ldp{wsuf W}" "ldp" t t2 a
  | ⟨W, .STP t t2 a⟩ => pair s!"stp{wsuf W}" "stp" t t2 a
  | ⟨_, .STRB t a⟩ => single "strb" "strb" t a
  | ⟨_, .LDRB t a⟩ => single "ldrb" "ldrb" t a
  | ⟨_, .STRH t a⟩ => single "strh" "strh" t a
  | ⟨_, .LDRH t a⟩ => single "ldrh" "ldrh" t a
  | ⟨W, .STR t a⟩ => single s!"str{wsuf W}" "str" t a
  | ⟨W, .LDR t (.addr a)⟩ => single s!"ldr{wsuf W}" "ldr" t a
  | ⟨_, .STURB t a⟩ => unscaled "sturb" "sturb" t a
  | ⟨_, .LDURB t a⟩ => unscaled "ldurb" "ldurb" t a
  | ⟨_, .STURH t a⟩ => unscaled "sturh" "sturh" t a
  | ⟨_, .LDURH t a⟩ => unscaled "ldurh" "ldurh" t a
  | ⟨W, .STUR t a⟩ => unscaled s!"stur{wsuf W}" "stur" t a
  | ⟨W, .LDUR t a⟩ => unscaled s!"ldur{wsuf W}" "ldur" t a
  | ⟨_, .AND_s d n s⟩ => shifted "and_s" "and" d n s
  | ⟨_, .BIC_s d n s⟩ => shifted "bic_s" "bic" d n s
  | ⟨_, .ORR_s d n s⟩ => shifted "orr_s" "orr" d n s
  | ⟨_, .ORN_s d n s⟩ => shifted "orn_s" "orn" d n s
  | ⟨_, .EOR_s d n s⟩ => shifted "eor_s" "eor" d n s
  | ⟨_, .EON_s d n s⟩ => shifted "eon_s" "eon" d n s
  | ⟨_, .ANDS_s d n s⟩ => shifted "ands_s" "ands" d n s
  | ⟨_, .BICS_s d n s⟩ => shifted "bics_s" "bics" d n s
  | ⟨_, .ADD_s d n s⟩ => shifted "add_s" "add" d n s
  | ⟨_, .ADDS_s d n s⟩ => shifted "adds_s" "adds" d n s
  | ⟨_, .SUB_s d n s⟩ => shifted "sub_s" "sub" d n s
  | ⟨_, .SUBS_s d n s⟩ => shifted "subs_s" "subs" d n s
  | ⟨_, .CCMN_imm n i f c⟩ => ("ccmn_imm", condL c, s!"ccmn {zrS n}, #{i}, #{f}, {condS c}")
  | ⟨_, .CCMP_imm n i f c⟩ => ("ccmp_imm", condL c, s!"ccmp {zrS n}, #{i}, #{f}, {condS c}")
  | ⟨_, .CCMN_reg n m f c⟩ => ("ccmn_reg", condL c, s!"ccmn {zrS n}, {zrS m}, #{f}, {condS c}")
  | ⟨_, .CCMP_reg n m f c⟩ => ("ccmp_reg", condL c, s!"ccmp {zrS n}, {zrS m}, #{f}, {condS c}")
  | ⟨_, .CSEL d n m c⟩ => ("csel", condL c, s!"csel {zrS d}, {zrS n}, {zrS m}, {condS c}")
  | ⟨_, .CSINC d n m c⟩ => ("csinc", condL c, s!"csinc {zrS d}, {zrS n}, {zrS m}, {condS c}")
  | ⟨_, .CSINV d n m c⟩ => ("csinv", condL c, s!"csinv {zrS d}, {zrS n}, {zrS m}, {condS c}")
  | ⟨_, .CSNEG d n m c⟩ => ("csneg", condL c, s!"csneg {zrS d}, {zrS n}, {zrS m}, {condS c}")
  | ⟨_, .UDIV d n m⟩ => ("udiv", "", s!"udiv {zrS d}, {zrS n}, {zrS m}")
  | ⟨_, .SDIV d n m⟩ => ("sdiv", "", s!"sdiv {zrS d}, {zrS n}, {zrS m}")
  | ⟨_, .LSLV d n m⟩ => ("lslv", "", s!"lslv {zrS d}, {zrS n}, {zrS m}")
  | ⟨_, .LSRV d n m⟩ => ("lsrv", "", s!"lsrv {zrS d}, {zrS n}, {zrS m}")
  | ⟨_, .ASRV d n m⟩ => ("asrv", "", s!"asrv {zrS d}, {zrS n}, {zrS m}")
  | ⟨_, .RORV d n m⟩ => ("rorv", "", s!"rorv {zrS d}, {zrS n}, {zrS m}")
  | ⟨_, .RBIT d n⟩ => ("rbit", "", s!"rbit {zrS d}, {zrS n}")
  | ⟨_, .REV16 d n⟩ => ("rev16", "", s!"rev16 {zrS d}, {zrS n}")
  | ⟨_, .CLZ d n⟩ => ("clz", "", s!"clz {zrS d}, {zrS n}")
  | ⟨_, .CLS d n⟩ => ("cls", "", s!"cls {zrS d}, {zrS n}")
  | ⟨.W32, .REV d n⟩ => ("rev_w", "", s!"rev {zrS d}, {zrS n}")
  | ⟨.W64, .REV d n⟩ => ("rev_x", "", s!"rev {zrS d}, {zrS n}")
  | ⟨_, .REV32 d n⟩ => ("rev32", "", s!"rev32 {zrS d}, {zrS n}")
  | ⟨_, .MADD d n m a⟩ => ("madd", "", s!"madd {zrS d}, {zrS n}, {zrS m}, {zrS a}")
  | ⟨_, .MSUB d n m a⟩ => ("msub", "", s!"msub {zrS d}, {zrS n}, {zrS m}, {zrS a}")
  | _ => ("?", "", "?")

end EncDump

open EncDump NativeRustc.Binary.Arm in
public def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut bad := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    match (line.trimAscii.toString.splitOn " ").filter (· ≠ "") with
    | [a, b] =>
      match a.toNat?, b.toNat? with
      | some pc, some word =>
        match decodeArmWord pc (UInt32.ofNat word) with
        | .ok i =>
          let (form, params, asm) := describe i
          stdout.putStrLn s!"{pc} {word}|{form}|{params}|{asm}"
        | .error e =>
          bad := bad + 1
          stdout.putStrLn s!"{pc} {word}|!|!|{e}"
      | _, _ => bad := bad + 1
    | _ => pure ()
  return if bad == 0 then 0 else 1
