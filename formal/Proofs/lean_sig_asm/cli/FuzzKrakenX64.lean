module

import Lean.Data.Json
import Kraken.X64.Parser
import Kraken.X64.PrintATT
import Kraken.X64.Semantics
import Bridge.NativeRustcX64.Code.Common.Memcpy
import Bridge.NativeRustcX64.Code.Common.Memset
import Bridge.NativeRustcX64.Code.Common.KeccakF
import Bridge.NativeRustcX64.Code.Common.Update
import Bridge.NativeRustcX64.Code.Common.Finalize
import Bridge.NativeRustcX64.Code.Common.Hash
import Bridge.NativeRustcX64.Code.Sphincs.SphincsVerify
import Bridge.NativeRustcX64.Code.Sphincs.WotsLeaf
import Bridge.NativeRustcX64.Code.Sphincs.TreeFold
import Bridge.NativeRustcX64.Wrapper.Code.Bool
import Bridge.NativeRustcX64.Wrapper.Code.Checked

/-!
# Instruction-Level x86-64 Kraken vs Physical Silicon Deterministic Boundary Sweep

Lists every instruction form of the eleven proved `NativeRustcX64` programs (the nine cores and the
two wrappers): its operation, its width and the shape of its operands (registers only, an
immediate, a memory operand, a `%rip`-relative operand). Evaluates Kraken's `Instr.interp` on each
fuzzed form across a deterministic boundary operand and flag matrix under dual `Kraken.Effects.undefined`
seeds (`0` and `2^64 - 1`) to derive the exact defined-flag mask (`CF`, `PF`, `AF`, `ZF`, `SF`,
`OF`), and emits JSON test vectors, with the required and the fuzzed forms, for
`fuzz_kraken_x64.py` to execute on physical x86-64 silicon. Control flow (`jmp`, `call`, `ret`) and
`nop` padding are not forms; `jcc` counts as the `setcc` of its condition, which shares its
`CondCode.interp`.
-/

namespace FuzzKrakenX64

open Lean Kraken Kraken.X64.Parser NativeRustcX64

def ccTag : CondCode → String
  | .o => "o" | .no => "no" | .c => "c" | .nc => "nc"
  | .z => "z" | .nz => "nz" | .be => "be" | .a => "a"
  | .s => "s" | .ns => "ns" | .p => "p" | .np => "np"
  | .l => "l" | .ge => "ge" | .le => "le" | .g => "g"

def opKey : Instr → Option String
  | .avx _ _ _ => some "avx_unexpected"
  | .regular _ w op =>
    let ws := toString w.bits
    match op with
    | .jmp _ | .call _ | .ret | .nop => none
    | .mov _ _ => some s!"mov_{ws}"
    | .push _ => some s!"push_{ws}"
    | .pop _ => some s!"pop_{ws}"
    | .add _ _ => some s!"add_{ws}"
    | .sub _ _ => some s!"sub_{ws}"
    | .inc _ => some s!"inc_{ws}"
    | .dec _ => some s!"dec_{ws}"
    | .neg _ => some s!"neg_{ws}"
    | .adc _ _ => some s!"adc_{ws}"
    | .sbb _ _ => some s!"sbb_{ws}"
    | .imul _ _ _ => some s!"imul_{ws}"
    | .imul1 _ => some s!"imul1_{ws}"
    | .mul _ => some s!"mul_{ws}"
    | .and _ _ => some s!"and_{ws}"
    | .or _ _ => some s!"or_{ws}"
    | .xor _ _ => some s!"xor_{ws}"
    | .not _ => some s!"not_{ws}"
    | .shl _ _ => some s!"shl_{ws}"
    | .shr _ _ => some s!"shr_{ws}"
    | .sar _ _ => some s!"sar_{ws}"
    | .rol _ _ => some s!"rol_{ws}"
    | .ror _ _ => some s!"ror_{ws}"
    | .shrd _ _ _ => some s!"shrd_{ws}"
    | .shld _ _ _ => some s!"shld_{ws}"
    | .cmp _ _ => some s!"cmp_{ws}"
    | .test _ _ => some s!"test_{ws}"
    | .bt _ _ => some s!"bt_{ws}"
    | .bts _ _ => some s!"bts_{ws}"
    | .bswap _ => some s!"bswap_{ws}"
    | .movzx (w' := w') _ _ => some s!"movzx_{w'.bits}_{ws}"
    | .movsx (w' := w') _ _ => some s!"movsx_{w'.bits}_{ws}"
    | .lea _ _ => some s!"lea_{ws}"
    | .movs _ => some s!"movs_{ws}"
    | .cmovcc cc _ _ => some s!"cmov_{ccTag cc}_{ws}"
    | .setcc cc _ => some s!"set_{ccTag cc}_{ws}"
    -- `jcc` uses the exact same `CondCode.interp` as `setcc`; map both to `cc_<cond>`.
    | .jcc cc _ => some s!"set_{ccTag cc}_8"
    | _ => some s!"other_{ws}"

/-- The shape of an instruction's operands, read from its AT&T text: `_rip` with a
`%rip`-relative operand, `_mem` with another memory operand, `_imm` with an immediate, nothing
with registers only. -/
def shapeOf (txt : String) : String :=
  if (txt.splitOn "(%rip)").length > 1 then "_rip"
  else if (txt.splitOn "(").length > 1 then "_mem"
  else if (txt.splitOn "$").length > 1 then "_imm"
  else ""

/-- The form of an instruction: its `opKey` and its operand shape. -/
def formOf (i : Instr) : Option String :=
  (opKey i).map (· ++ shapeOf (Kraken.X64.ATT.instr i))

def flagsToU64 (f : StatusFlags) : UInt64 :=
  (if f.cf then 0x001 else 0) |||
  (if f.pf then 0x004 else 0) |||
  (if f.af then 0x010 else 0) |||
  (if f.zf then 0x040 else 0) |||
  (if f.sf then 0x080 else 0) |||
  (if f.of then 0x800 else 0)

def u64ToFlags (v : UInt64) : StatusFlags :=
  { cf := (v &&& 0x001) != 0
    pf := (v &&& 0x004) != 0
    af := (v &&& 0x010) != 0
    zf := (v &&& 0x040) != 0
    sf := (v &&& 0x080) != 0
    of := (v &&& 0x800) != 0 }

def allStatusMask : UInt64 := 0x8d5

/-- Runs `instrs` in order from `regs` and `sf`, on a stack of 64 written bytes below `rsp` (the
stack of a `push`, `pop` pair). -/
def evalSeq (instrs : List Instr) (regs : Reg64s) (sf : StatusFlags) (seed : UInt64) :
    Except String MachineData :=
  let labels : Labels := { label? := fun _ => some 0 }
  let rsp : UInt64 := 0x7fff_0000
  let stack : DataMem := (List.range 64).foldl (fun m i => m.insert (BitVec.ofNat 64 (rsp.toNat - 64 + i)) 0) ∅
  instrs.foldlM (init := { regs := { regs with rsp := rsp }, status := sf, dmem := stack }) fun data instr =>
    go (@Instr.interp labels instr data ⟨0, 4⟩ (fun s' => .done ⟨s', 4⟩) (fun pc' s' => .done ⟨s', pc'⟩))
where
  go : Effects → Except String MachineData
    | .done st => .ok st.data
    | .require_exec_access _ ok => go (ok ())
    | .require_read_access _ ok => go (ok ())
    | .require_write_access _ ok => go (ok ())
    | @Kraken.Effects.undefined _ _ t cont => go (cont (t.from_hash seed))
    | .unimplemented msg => .error s!"unimplemented: {msg}"
    | .nonmem_load _ addr _ _ => .error s!"load from unwritten memory at {addr}"
    | .nonmem_store _ addr _ _ => .error s!"store to unwritten memory at {addr}"
    | .gp_unaligned addr w => .error s!"#GP unaligned {addr} width {w}"
    | .nonmem_rmw _ addr _ _ _ => .error s!"rmw of unwritten memory at {addr}"
    | .divide_error => .error "#DE divide error"
    | .invalid_opcode => .error "#UD invalid opcode"
    | .unaligned_sp sp => .error s!"unaligned rsp {sp}"

inductive CaseKind where
  | binop
  | unop
  | shiftCl
  | shiftImm
  | btReg
  | btImm
  | condFlag
  | lea

structure FuzzSpec where
  asm : String
  instr : Instr
  /-- The instructions that follow `instr` in `asm`, in order. -/
  next : List Instr := []
  kind : CaseKind

def fuzzSpecs : List FuzzSpec := [
  -- Binary arithmetic & logic (W8, W32, W64)
  { asm := "addb %bl, %al",   instr := ⸨instr| addb %bl, %al ⸩,   kind := .binop },
  { asm := "addl %ebx, %eax", instr := ⸨instr| addl %ebx, %eax ⸩, kind := .binop },
  { asm := "addq %rbx, %rax", instr := ⸨instr| addq %rbx, %rax ⸩, kind := .binop },
  { asm := "subb %bl, %al",   instr := ⸨instr| subb %bl, %al ⸩,   kind := .binop },
  { asm := "subl %ebx, %eax", instr := ⸨instr| subl %ebx, %eax ⸩, kind := .binop },
  { asm := "subq %rbx, %rax", instr := ⸨instr| subq %rbx, %rax ⸩, kind := .binop },
  { asm := "andb %bl, %al",   instr := ⸨instr| andb %bl, %al ⸩,   kind := .binop },
  { asm := "andl %ebx, %eax", instr := ⸨instr| andl %ebx, %eax ⸩, kind := .binop },
  { asm := "andq %rbx, %rax", instr := ⸨instr| andq %rbx, %rax ⸩, kind := .binop },
  { asm := "orb %bl, %al",    instr := ⸨instr| orb %bl, %al ⸩,    kind := .binop },
  { asm := "orl %ebx, %eax",  instr := ⸨instr| orl %ebx, %eax ⸩,  kind := .binop },
  { asm := "orq %rbx, %rax",  instr := ⸨instr| orq %rbx, %rax ⸩,  kind := .binop },
  { asm := "xorb %bl, %al",   instr := ⸨instr| xorb %bl, %al ⸩,   kind := .binop },
  { asm := "xorl %ebx, %eax", instr := ⸨instr| xorl %ebx, %eax ⸩, kind := .binop },
  { asm := "xorq %rbx, %rax", instr := ⸨instr| xorq %rbx, %rax ⸩, kind := .binop },
  { asm := "cmpb %bl, %al",   instr := ⸨instr| cmpb %bl, %al ⸩,   kind := .binop },
  { asm := "cmpl %ebx, %eax", instr := ⸨instr| cmpl %ebx, %eax ⸩, kind := .binop },
  { asm := "cmpq %rbx, %rax", instr := ⸨instr| cmpq %rbx, %rax ⸩, kind := .binop },
  { asm := "testb %bl, %al",  instr := ⸨instr| testb %bl, %al ⸩,  kind := .binop },
  { asm := "testl %ebx, %eax",instr := ⸨instr| testl %ebx, %eax ⸩,kind := .binop },
  { asm := "testq %rbx, %rax",instr := ⸨instr| testq %rbx, %rax ⸩,kind := .binop },

  -- Unary ALU & logic
  { asm := "incb %al",        instr := ⸨instr| incb %al ⸩,        kind := .unop },
  { asm := "incl %eax",       instr := ⸨instr| incl %eax ⸩,       kind := .unop },
  { asm := "incq %rax",       instr := ⸨instr| incq %rax ⸩,       kind := .unop },
  { asm := "notb %al",        instr := ⸨instr| notb %al ⸩,        kind := .unop },
  { asm := "notl %eax",       instr := ⸨instr| notl %eax ⸩,       kind := .unop },
  { asm := "notq %rax",       instr := ⸨instr| notq %rax ⸩,       kind := .unop },

  -- Multiply (W64, 2-op and 3-op imm)
  { asm := "imulq %rbx, %rax",      instr := ⸨instr| imulq %rbx, %rax ⸩,      kind := .binop },
  { asm := "imulq $176, %rbx, %rax",instr := ⸨instr| imulq $176, %rbx, %rax ⸩,kind := .binop },
  { asm := "imulq $-7, %rbx, %rax", instr := ⸨instr| imulq $-7, %rbx, %rax ⸩, kind := .binop },

  -- Shifts & rotates (%cl and imm8)
  { asm := "shlb %cl, %al",   instr := ⸨instr| shlb %cl, %al ⸩,   kind := .shiftCl },
  { asm := "shll %cl, %eax",  instr := ⸨instr| shll %cl, %eax ⸩,  kind := .shiftCl },
  { asm := "shlq %cl, %rax",  instr := ⸨instr| shlq %cl, %rax ⸩,  kind := .shiftCl },
  { asm := "shlb $1, %al",    instr := ⸨instr| shlb $1, %al ⸩,    kind := .shiftImm },
  { asm := "shlb $3, %al",    instr := ⸨instr| shlb $3, %al ⸩,    kind := .shiftImm },
  { asm := "shll $1, %eax",   instr := ⸨instr| shll $1, %eax ⸩,   kind := .shiftImm },
  { asm := "shll $17, %eax",  instr := ⸨instr| shll $17, %eax ⸩,  kind := .shiftImm },
  { asm := "shlq $1, %rax",   instr := ⸨instr| shlq $1, %rax ⸩,   kind := .shiftImm },
  { asm := "shlq $33, %rax",  instr := ⸨instr| shlq $33, %rax ⸩,  kind := .shiftImm },
  { asm := "shrb %cl, %al",   instr := ⸨instr| shrb %cl, %al ⸩,   kind := .shiftCl },
  { asm := "shrl %cl, %eax",  instr := ⸨instr| shrl %cl, %eax ⸩,  kind := .shiftCl },
  { asm := "shrq %cl, %rax",  instr := ⸨instr| shrq %cl, %rax ⸩,  kind := .shiftCl },
  { asm := "shrb $1, %al",    instr := ⸨instr| shrb $1, %al ⸩,    kind := .shiftImm },
  { asm := "shrb $4, %al",    instr := ⸨instr| shrb $4, %al ⸩,    kind := .shiftImm },
  { asm := "shrl $1, %eax",   instr := ⸨instr| shrl $1, %eax ⸩,   kind := .shiftImm },
  { asm := "shrl $19, %eax",  instr := ⸨instr| shrl $19, %eax ⸩,  kind := .shiftImm },
  { asm := "shrq $1, %rax",   instr := ⸨instr| shrq $1, %rax ⸩,   kind := .shiftImm },
  { asm := "shrq $37, %rax",  instr := ⸨instr| shrq $37, %rax ⸩,  kind := .shiftImm },
  { asm := "rolq %cl, %rax",  instr := ⸨instr| rolq %cl, %rax ⸩,  kind := .shiftCl },
  { asm := "rolq $1, %rax",   instr := ⸨instr| rolq $1, %rax ⸩,   kind := .shiftImm },
  { asm := "rolq $17, %rax",  instr := ⸨instr| rolq $17, %rax ⸩,  kind := .shiftImm },
  { asm := "rolq $63, %rax",  instr := ⸨instr| rolq $63, %rax ⸩,  kind := .shiftImm },
  { asm := "shrdq %cl, %rbx, %rax", instr := ⸨instr| shrdq %cl, %rbx, %rax ⸩, kind := .shiftCl },
  { asm := "shrdq $1, %rbx, %rax",  instr := ⸨instr| shrdq $1, %rbx, %rax ⸩,  kind := .binop },
  { asm := "shrdq $19, %rbx, %rax", instr := ⸨instr| shrdq $19, %rbx, %rax ⸩, kind := .binop },
  { asm := "shrdq $63, %rbx, %rax", instr := ⸨instr| shrdq $63, %rbx, %rax ⸩, kind := .binop },

  -- Bit test
  { asm := "btl %ecx, %eax",  instr := ⸨instr| btl %ecx, %eax ⸩,  kind := .btReg },
  { asm := "btl $0, %eax",    instr := ⸨instr| btl $0, %eax ⸩,    kind := .btImm },
  { asm := "btl $31, %eax",   instr := ⸨instr| btl $31, %eax ⸩,   kind := .btImm },
  { asm := "btq %rcx, %rax",  instr := ⸨instr| btq %rcx, %rax ⸩,  kind := .btReg },
  { asm := "btq $0, %rax",    instr := ⸨instr| btq $0, %rax ⸩,    kind := .btImm },
  { asm := "btq $63, %rax",   instr := ⸨instr| btq $63, %rax ⸩,   kind := .btImm },

  -- Byte swap & zero-extend
  { asm := "bswapl %eax",     instr := ⸨instr| bswapl %eax ⸩,     kind := .unop },
  { asm := "bswapq %rax",     instr := ⸨instr| bswapq %rax ⸩,     kind := .unop },
  { asm := "movzbl %bl, %eax",instr := ⸨instr| movzbl %bl, %eax ⸩,kind := .binop },
  { asm := "movzwl %bx, %eax",instr := ⸨instr| movzwl %bx, %eax ⸩,kind := .binop },

  -- Address arithmetic (LEA)
  { asm := "leal 16(%rax,%rbx,4), %eax",   instr := ⸨instr| leal 16(%rax,%rbx,4), %eax ⸩,   kind := .lea },
  { asm := "leal -32(%rax,%rbx,8), %eax",  instr := ⸨instr| leal -32(%rax,%rbx,8), %eax ⸩,  kind := .lea },
  { asm := "leaq 16(%rax,%rbx,8), %rax",   instr := ⸨instr| leaq 16(%rax,%rbx,8), %rax ⸩,   kind := .lea },
  { asm := "leaq -128(%rax,%rbx,2), %rax", instr := ⸨instr| leaq -128(%rax,%rbx,2), %rax ⸩, kind := .lea },

  -- Conditional moves & conditional sets (covering all cmovcc, setcc, and jcc condition codes)
  { asm := "cmovaeq %rbx, %rax", instr := ⸨instr| cmovaeq %rbx, %rax ⸩, kind := .condFlag },
  { asm := "cmovbq %rbx, %rax",  instr := ⸨instr| cmovbq %rbx, %rax ⸩,  kind := .condFlag },
  { asm := "cmovel %ebx, %eax",  instr := ⸨instr| cmovel %ebx, %eax ⸩,  kind := .condFlag },
  { asm := "cmoveq %rbx, %rax",  instr := ⸨instr| cmoveq %rbx, %rax ⸩,  kind := .condFlag },
  { asm := "cmovneq %rbx, %rax", instr := ⸨instr| cmovneq %rbx, %rax ⸩, kind := .condFlag },
  { asm := "seta %al",           instr := ⸨instr| seta %al ⸩,           kind := .condFlag },
  { asm := "setae %al",          instr := ⸨instr| setae %al ⸩,          kind := .condFlag },
  { asm := "setb %al",           instr := ⸨instr| setb %al ⸩,           kind := .condFlag },
  { asm := "setbe %al",          instr := ⸨instr| setbe %al ⸩,          kind := .condFlag },
  { asm := "sete %al",           instr := ⸨instr| sete %al ⸩,           kind := .condFlag },
  { asm := "setne %al",          instr := ⸨instr| setne %al ⸩,          kind := .condFlag },

  -- Moves (registers and immediates) and a `push`, `pop` round trip through the stack
  { asm := "movb %bl, %al",      instr := ⸨instr| movb %bl, %al ⸩,      kind := .binop },
  { asm := "movw %bx, %ax",      instr := ⸨instr| movw %bx, %ax ⸩,      kind := .binop },
  { asm := "movl %ebx, %eax",    instr := ⸨instr| movl %ebx, %eax ⸩,    kind := .binop },
  { asm := "movq %rbx, %rax",    instr := ⸨instr| movq %rbx, %rax ⸩,    kind := .binop },
  { asm := "movb $-91, %al",     instr := ⸨instr| movb $-91, %al ⸩,     kind := .unop },
  { asm := "movw $-23131, %ax",  instr := ⸨instr| movw $-23131, %ax ⸩,  kind := .unop },
  { asm := "movl $-1515870811, %eax", instr := ⸨instr| movl $-1515870811, %eax ⸩, kind := .unop },
  { asm := "movq $-7, %rax",     instr := ⸨instr| movq $-7, %rax ⸩,     kind := .unop },
  { asm := "movq $2147483647, %rax", instr := ⸨instr| movq $2147483647, %rax ⸩, kind := .unop },
  { asm := "pushq %rbx; popq %rax", instr := ⸨instr| pushq %rbx ⸩, next := [⸨instr| popq %rax ⸩],
    kind := .binop },

  -- Arithmetic and logic with an immediate
  { asm := "addb $1, %al",       instr := ⸨instr| addb $1, %al ⸩,       kind := .unop },
  { asm := "addb $-1, %al",      instr := ⸨instr| addb $-1, %al ⸩,      kind := .unop },
  { asm := "addq $16, %rax",     instr := ⸨instr| addq $16, %rax ⸩,     kind := .unop },
  { asm := "addq $12780, %rax",  instr := ⸨instr| addq $12780, %rax ⸩,  kind := .unop },
  { asm := "subq $56, %rax",     instr := ⸨instr| subq $56, %rax ⸩,     kind := .unop },
  { asm := "subq $4096, %rax",   instr := ⸨instr| subq $4096, %rax ⸩,   kind := .unop },
  { asm := "andb $3, %al",       instr := ⸨instr| andb $3, %al ⸩,       kind := .unop },
  { asm := "andl $6, %eax",      instr := ⸨instr| andl $6, %eax ⸩,      kind := .unop },
  { asm := "xorb $7, %al",       instr := ⸨instr| xorb $7, %al ⸩,       kind := .unop },
  { asm := "xorb $126, %al",     instr := ⸨instr| xorb $126, %al ⸩,     kind := .unop },
  { asm := "cmpq $137, %rax",    instr := ⸨instr| cmpq $137, %rax ⸩,    kind := .unop },
  { asm := "cmpq $1024, %rax",   instr := ⸨instr| cmpq $1024, %rax ⸩,   kind := .unop },
  { asm := "cmpq $-1, %rax",     instr := ⸨instr| cmpq $-1, %rax ⸩,     kind := .unop },
  { asm := "testb $64, %al",     instr := ⸨instr| testb $64, %al ⸩,     kind := .unop },
  { asm := "testb $7, %al",      instr := ⸨instr| testb $7, %al ⸩,      kind := .unop }
]

def boundaryVals : Array UInt64 := #[
  0x0,
  0x1,
  0x2,
  0x7f,
  0x80,
  0xff,
  0x7fff,
  0x8000,
  0xffff,
  0x7fff_ffff,
  0x8000_0000,
  0xffff_ffff,
  0x7fff_ffff_ffff_ffff,
  0x8000_0000_0000_0000,
  0xffff_ffff_ffff_ffff,
  0x1234_5678_9abc_def0,
  0xfedc_ba98_7654_3210
]

def shiftCounts : Array UInt64 := #[
  0, 1, 2, 7, 8, 15, 16, 31, 32, 33, 63, 64, 65, 127, 255
]

def flag16Masks : Array UInt64 := Id.run do
  let mut out : Array UInt64 := #[]
  for bits in [0 : 16] do
    let cf : UInt64 := if (bits &&& 1) != 0 then 0x001 else 0
    let zf : UInt64 := if (bits &&& 2) != 0 then 0x040 else 0
    let sf : UInt64 := if (bits &&& 4) != 0 then 0x080 else 0
    let of : UInt64 := if (bits &&& 8) != 0 then 0x800 else 0
    out := out.push (cf ||| zf ||| sf ||| of)
  return out

def vectorsForKind (k : CaseKind) : Array (UInt64 × UInt64 × UInt64 × UInt64) := Id.run do
  -- Returns array of (rax, rbx, rcx, rflags)
  let mut out : Array (UInt64 × UInt64 × UInt64 × UInt64) := #[]
  match k with
  | .binop | .lea =>
    -- Pairwise boundary combinations with alternating initial flags (0 and allStatusMask)
    let sub : Array UInt64 := #[
      0x0, 0x1, 0x7f, 0x80, 0xff, 0x7fff_ffff, 0x8000_0000, 0xffff_ffff,
      0x7fff_ffff_ffff_ffff, 0x8000_0000_0000_0000, 0xffff_ffff_ffff_ffff, 0x1234_5678_9abc_def0
    ]
    for i in [0 : sub.size] do
      for j in [0 : sub.size] do
        let fl := if (i + j) % 2 == 0 then 0 else allStatusMask
        out := out.push (sub[i]!, sub[j]!, 0x55aa_55aa_55aa_55aa, fl)
  | .unop | .shiftImm | .btImm =>
    for a in boundaryVals do
      out := out.push (a, 0xdead_beef_cafe_babe, 0x1122_3344_5566_7788, 0)
      out := out.push (a, 0xdead_beef_cafe_babe, 0x1122_3344_5566_7788, allStatusMask)
  | .shiftCl | .btReg =>
    let sub : Array UInt64 := #[
      0x0, 0x1, 0x80, 0xff, 0x8000_0000, 0xffff_ffff,
      0x7fff_ffff_ffff_ffff, 0x8000_0000_0000_0000, 0xffff_ffff_ffff_ffff, 0x1234_5678_9abc_def0
    ]
    for a in sub do
      for c in shiftCounts do
        let fl := if c % 2 == 0 then 0 else allStatusMask
        out := out.push (a, 0xfedc_ba98_7654_3210, c, fl)
  | .condFlag =>
    for fl in flag16Masks do
      out := out.push (0x1111_2222_3333_4444, 0xaaaa_bbbb_cccc_dddd, 0, fl)
      out := out.push (0x0000_0000_ffff_ffff, 0xffff_ffff_0000_0000, 0, fl ||| 0x014)
  return out

/-- The forms of the proved programs, and the forms `fuzzSpecs` exercises, each sorted. -/
def forms : List String × List String := Id.run do
  let mut covered : Std.HashSet String := {}
  for sp in fuzzSpecs do
    for i in sp.instr :: sp.next do
      if let some k := formOf i then
        covered := covered.insert k
  let progs : List Program := [
    Common.Memcpy.code,
    Common.Memset.code,
    Common.KeccakF.code,
    Common.Update.code,
    Common.Finalize.code,
    Common.Hash.code,
    Sphincs.SphincsVerify.code,
    Sphincs.WotsLeaf.code,
    Sphincs.TreeFold.code,
    Wrapper.Bool.code,
    Wrapper.Checked.code
  ]
  let mut required : Std.HashSet String := {}
  for prog in progs do
    for d in prog do
      if let .instr i := d then
        if let some k := formOf i then
          required := required.insert k
  return (required.toList.mergeSort (· < ·), covered.toList.mergeSort (· < ·))

def run (outPath : String) : IO UInt32 := do
  let (required, covered) := forms
  let mut instrEntries : Array Json := #[]
  let mut totalVectors : Nat := 0

  for sp in fuzzSpecs do
    let vecs := vectorsForKind sp.kind
    let mut casesJson : Array Json := #[]
    for (rax0, rbx0, rcx0, fl0) in vecs do
      let initRegs : Reg64s := { rax := rax0, rbx := rbx0, rcx := rcx0, rdx := 0x0123_4567_89ab_cdef }
      let initSf := u64ToFlags fl0
      let st0 ← IO.ofExcept (evalSeq (sp.instr :: sp.next) initRegs initSf 0)
      let st1 ← IO.ofExcept (evalSeq (sp.instr :: sp.next) initRegs initSf 0xffff_ffff_ffff_ffff)
      if st0.regs.rax != st1.regs.rax || st0.regs.rbx != st1.regs.rbx ||
         st0.regs.rcx != st1.regs.rcx || st0.regs.rdx != st1.regs.rdx then
        IO.eprintln s!"{sp.asm}: non-deterministic GPR output under dual seeds"
        return 1
      let f0 := flagsToU64 st0.status
      let f1 := flagsToU64 st1.status
      let defMask := allStatusMask &&& ~~~(f0 ^^^ f1)
      let expFlags := f0 &&& defMask
      casesJson := casesJson.push (Json.mkObj [
        ("in_rax", Json.num rax0.toNat),
        ("in_rbx", Json.num rbx0.toNat),
        ("in_rcx", Json.num rcx0.toNat),
        ("in_rdx", Json.num initRegs.rdx.toNat),
        ("in_fl",  Json.num fl0.toNat),
        ("out_rax", Json.num st0.regs.rax.toNat),
        ("out_rbx", Json.num st0.regs.rbx.toNat),
        ("out_rcx", Json.num st0.regs.rcx.toNat),
        ("out_rdx", Json.num st0.regs.rdx.toNat),
        ("fl_mask", Json.num defMask.toNat),
        ("out_fl",  Json.num expFlags.toNat)
      ])
      totalVectors := totalVectors + 1
    instrEntries := instrEntries.push (Json.mkObj [
      ("asm", Json.str sp.asm),
      ("cases", Json.arr casesJson)
    ])

  let root := Json.mkObj [
    ("required_forms", Json.arr (required.toArray.map Json.str)),
    ("fuzzed_forms", Json.arr (covered.toArray.map Json.str)),
    ("total_vectors", Json.num totalVectors),
    ("instructions", Json.arr instrEntries)
  ]
  IO.FS.writeFile outPath root.compress
  IO.println s!"GENERATED Kraken x86_64 silicon fuzz table: instructions={fuzzSpecs.length} vectors={totalVectors} required_forms={required.length} fuzzed_forms={covered.length}"
  return 0

end FuzzKrakenX64

open FuzzKrakenX64 in
public def main (args : List String) : IO UInt32 := do
  match args with
  | ["--out", outPath] => run outPath
  | _ =>
    IO.eprintln "usage: fuzz-kraken-x64 --out FILE.json"
    return 2
