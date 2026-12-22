module

public meta import Bridge.RustcIngest.Command
public meta import Kraken.X64.Parser

/-!
# x86-64 assembly ingestion during elaboration

Loop alignment with bytes is retained as Kraken's `.align` directives, with the fill `0x90`: in a code
section the assembler pads with no-op instructions, which `checkNopPadding` checks in the linked
bytes, and Kraken runs through an alignment only with a no-op fill. Panic entries become `ud2`.
-/

open Ingest

/-- x86-64. -/
public meta def x64 : Arch Instr ConstExpr where
  ns := "NativeRustcX64"
  syntaxModule := "Kraken.X64.Syntax"
  infixModule := "Bridge.Elf.Infix"
  parse := Kraken.X64.Parser.parse
  labelConst := .label
  endsBlock
    | .regular _ _ (.jcc _ _) | .regular _ _ (.jmp _) | .regular _ _ (.call _) | .regular _ _ .ret => true
    | _ => false
  comment := "#"
  -- Call-frame and debug-line directives emit nothing in the code section: the standard library's prebuilt code
  -- carries `.loc` and `.file`.
  bodyDirective l :=
    if l.startsWith ".cfi_" || l.startsWith ".loc " || l.startsWith ".file " then pure none
    else match l.splitOn " " with
      | [".p2align", n] => match n.toNat? with
        | some k => pure (some s!".align {2 ^ k}, 0x90")
        | none => throw s!"unexpected directive {l}"
      | _ => throw s!"unexpected directive {l}"
  -- LLVM writes a `rep` string move with its prefix and implicit operands spelled out; Kraken's
  -- parser reads the bare mnemonic.
  instrLine l :=
    if l.startsWith "rep;" then
      match ["b", "w", "l", "q"].find? fun s => l == s!"rep;movs{s} (%rsi), %es:(%rdi)" with
      | some s => pure s!"rep movs{s}"
      | none => throw s!"unexpected prefixed instruction {l}"
    else pure l
  trap := #[0x0f, 0x0b]
  trapAsm := "ud2"
  dataSize d := match d with
    | ".byte" => some 1 | ".short" | ".value" | ".word" => some 2 | ".long" => some 4 | ".quad" => some 8
    | _ => none
  wordDirective n := match n with | 1 => ".byte" | 2 => ".short" | 4 => ".long" | _ => ".quad"
  jumpTarget
    | .regular _ _ (.jcc _ l) | .regular _ _ (.jmp (.rel (.sub (.label l) .after_current_instruction))) => some l
    | _ => none

elab "ingest_x64 " ns:str path:str : command =>
  Ingest.elaborateModule x64 ns.getString path.getString "rustc/asm/signatures-x86_64.s" #["xmss", "sphincs"] none
    (zeroAlignsFile := some "rustc/asm/signatures-x86_64.aligns")

/-- The `Arch.zeroAligns` table of the leanVM verifier's x86-64 assembly. Its AArch64 assembly has no
alignment directive inside a function, so its ingestion reads no table. -/
public meta def vmZeroAligns : String := "rustc_vm/ingest/vm-x86_64.aligns"

elab "ingest_x64_vm " ns:str path:str : command =>
  Ingest.elaborateModule x64 ns.getString path.getString "rustc_vm/vm/asm/vm-x86_64.s" #["leanvm"]
    (some "rustc_vm/ingest/vm-names.txt") (zeroAlignsFile := some vmZeroAligns)

/-- One function of the `x86v3clmul` prover pin (`rustc_prover/build.sh` writes the assembly, `rustc_prover/ingest/
wrappers.sh` the alignment table), in `ProverX64V3Clmul.<dir>.<short>`, with its jump table written out (`jumpTargets`,
`Ingest.jumpTargetsSrc`): all its modules, or with a fifth string
only that module of a split function (`Names`, `Part<p>`, or `<short>`). The fourth string is the prefix of its local
labels' names (`short`, or the directory and `short` when another directory has a function named `short`). -/
elab "ingest_x64_prover " dir:str fnSym:str short:str lbl:str part:(ppSpace str)? : command =>
  Ingest.elaborateFnFrom x64 "rustc_prover/shim/asm/prover-x86v3clmul.s" "rustc_prover/ingest/prover-x86_64.aligns"
    "ProverX64V3Clmul" dir.getString fnSym.getString short.getString lbl.getString (part.map (·.getString))
    (jumps := true)

elab "ingest_x64_fn " stem:str ns:str dir:str fnSym:str short:str : command =>
  Ingest.elaborateSingleFn x64 stem.getString "x86_64" ns.getString dir.getString fnSym.getString short.getString
