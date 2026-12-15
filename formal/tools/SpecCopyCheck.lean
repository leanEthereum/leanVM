import Lean

/-!
# The meaning of `stack_offsets_x64`'s copy of the statement's `stackOffsets`

Run by `spec-copy-check.sh`, which gives each mode its search path, beside the toolchain's own. Each mode reads
compiled modules, not text: equal text in two files can elaborate to different terms.

* `same PATH` imports `Statement.Keccak` and `Statement.Verifier.Layout` (the statement's) and
  `StackOffsetsX64.StackOffsetsSpec` (the copy's), each with its private part. It guarantees:
  - the kernel declarations of `LeanVM.bitLength`, `LeanVM.log2Ceil` and `LeanVM.Protocol.Verifier.stackOffsets`,
    and of every declaration they reach outside `Init` and `Std` (the auxiliary declarations named under them), are
    those of the copy, of the same kind with the same universe parameters, type and value, with each name under one
    of the three mapped to the copy's; anything else they reach (a shadow of a core name, a local instance) fails, and
    both sides load `Init` and `Std` from the one toolchain;
  - the copy's module declares nothing beyond what its three definitions reach;
  - in the statement modules it loads, only `busLayout` and `placementsOf` (`statementUsers`) and their auxiliary
    declarations name the statement's `stackOffsets`, both do, and each of their uses passes the result straight to
    a core declaration or to a `match` that names only core ones (`crookedUses`), so a wrapper that a local macro
    puts in place of their use fails. What their bodies then do with it, and the statement modules it does not
    load (`LeanVmGuestProver`, which needs the generated data), are the statement review's.
* `refers PATH MODULE THEOREM...` first imports `MODULE`'s closure with no initializer run and fails if a module under
  `StackOffsetsX64` carries code that runs when it is imported (`importHooks`), so that no code of the package runs in
  this checker; then it imports `MODULE` with its extensions, elaborates `goldenText` in that environment and
  guarantees:
  - the end theorems state exactly the golden statement: the theorems' types, and every declaration of the package
    that they reach and that states a premise or a result (`SortedEntry`, `SortedReturned`, the sort contracts and
    their calls, `WordsAt`, `Unchanged`, `FixtureAt` and the placements, ...: `pinned`), are, as kernel terms, those
    that `goldenText` elaborates to, up to the names; every other declaration of the package that they reach is an
    instruction row of `codeRows`, which the encoding replays compare with the linked bytes, or the copy's, declared
    in the copy's module. `goldenText` is elaborated here, after `MODULE`'s closure is imported, so no local macro or
    elaborator of `BodySorted` acts on it, and a hidden change to how `BodySorted` elaborates, or a visible change to
    what it states, fails unless the golden text changes with it;
  - every loaded module under `StackOffsetsX64` imports only `Init`, Kraken and modules under `StackOffsetsX64`, and
    registers no macro, elaborator, syntax category, parser or token but the tactic macros of `tacticMacroKinds` and
    the tokens of their patterns, so no global one acts on `goldenText` either.
  A change to what the end theorems state is made in `goldenText`, beside the change to the module that holds it.
-/

open Lean

private def statementStackOffsets : Name := `LeanVM.Protocol.Verifier.stackOffsets

private def copyStackOffsets : Name := `StackOffsetsX64.StackOffsetsSpec.stackOffsets

private def copyModule : Name := `StackOffsetsX64.StackOffsetsSpec

private def statementRoots : List Name := [`LeanVM.bitLength, `LeanVM.log2Ceil, statementStackOffsets]

private def copyRoots : List Name :=
  [`StackOffsetsX64.StackOffsetsSpec.bitLength, `StackOffsetsX64.StackOffsetsSpec.log2Ceil, copyStackOffsets]

/-- The statement's declarations that name its `stackOffsets`, in the modules that `same` loads: `busLayout` and
`placementsOf`, which lay out the bus and the committed columns. -/
private def statementUsers : List Name :=
  [`LeanVM.Protocol.Verifier.busLayout, `LeanVM.Protocol.Verifier.placementsOf]

/-- The syntax kinds of the tactic macros that `MachineSteps` exports, the only macros and parsers that a module under
`StackOffsetsX64` may register for the modules after it: each adds a tactic under a keyword of its own. -/
private def tacticMacroKinds : List Name :=
  [`StackOffsetsX64.MachineSteps.tacticAddress_bound, `StackOffsetsX64.MachineSteps.tacticRow_step__,
    `StackOffsetsX64.MachineSteps.tacticBody_step__, `StackOffsetsX64.MachineSteps.tacticMem_present_,
    `StackOffsetsX64.MachineSteps.tacticMem_load_, `StackOffsetsX64.MachineSteps.tacticKeep_loads]

/-- The tokens that the tactic macros' patterns register, all of them tokens of Lean's own syntax. -/
private def patternTokens : List String := ["$", "_", "(", ")", ":"]

/-- The statement that the end theorems make, as source text: the types of `stackOffsetsOutcomeUnderSortContracts`
and `stackOffsetsReturnsUnderSortContracts` (as definitions of `Prop`), and every declaration of this package that
those types reach and that states a premise or a result, with its docstrings dropped. The instruction rows that
`FixtureAt` places (`codeRows`) are pinned by the encoding replays instead, and the copy's `stackOffsets` by `same`.
A change to what the end theorems state is a change to this text, next to the change to `BodySorted` or the module
that holds the definition. -/
private def goldenText : String := r#"
namespace StackOffsetsX64.SpecCopyGolden

section
open Kraken
variable {Instr Const : Type}

-- `TextLookup` writes `(·.2 == pc)`, which its compiled `labelsAt` holds as `instBEqOfDecidableEq` on `Int64`; the
-- same text elaborated here resolves `==` by `Std`'s order package, as it also does after importing `TextLookup`
-- alone, so the golden text spells out the compiled instance.
def labelsAt (labels : List (Kraken.Label × Int64)) (pc : Int64) : List (Sized (Directive Instr Const)) :=
  (labels.filter fun x => @BEq.beq Int64 (@instBEqOfDecidableEq Int64 instDecidableEqInt64) x.2 pc).map
    fun (name, _) => ⟨.label name, 0⟩

def DirectivesAt (code : List (Int64 × Sized (Directive Instr Const))) (labels : List (Kraken.Label × Int64))
    (e : Executable Instr Const) : Prop :=
  ∀ pc instr, (pc, instr) ∈ code → e.directivesAtAddress pc = labelsAt labels pc ++ [instr]

structure RowsAt (code : List (Int64 × Sized (Directive Instr Const))) (labels : List (Kraken.Label × Int64))
    (e : Executable Instr Const) : Prop where
  directiveAt : DirectivesAt code labels e
  labelAt : ∀ name addr, (name, addr) ∈ labels → e.labels.label? name = some addr

end

def WordsAt (m : DataMem) (p : Nat) (xs : List Nat) : Prop :=
  ∀ i (h : i < xs.length), m.loadInt (BitVec.ofNat 64 (p + 8 * i)) 8 = some (xs[i] : Int)

def Unchanged (m m' : DataMem) (written : Nat → Prop) : Prop :=
  ∀ a : BitVec 64, ¬written a.toNat → m'.get? a = m.get? a

def KeepsPresent (m m' : DataMem) : Prop :=
  ∀ a : BitVec 64, (m.get? a).isSome → (m'.get? a).isSome

def keyLt (sizes : List Nat) (a b : Nat) : Bool :=
  decide (sizes.getD b 0 < sizes.getD a 0) || (decide (sizes.getD a 0 = sizes.getD b 0) && decide (a < b))

def keyLe (sizes : List Nat) (a b : Nat) : Bool := !keyLt sizes b a

abbrev RustAllocAt (e : Executable) : Prop :=
  RowsAt StackOffsetsX64.Allocator.rustAllocCode StackOffsetsX64.Allocator.rustAllocLabels e

abbrev RustAllocZeroedAt (e : Executable) : Prop :=
  RowsAt StackOffsetsX64.Allocator.rustAllocZeroedCode StackOffsetsX64.Allocator.rustAllocZeroedLabels e

abbrev MemsetAt (e : Executable) : Prop :=
  RowsAt StackOffsetsX64.Allocator.memsetCode StackOffsetsX64.Allocator.memsetLabels e

def alignUp8 (cursor : Nat) : Nat := (cursor + 7) / 8 * 8

abbrev BodyAt (e : Executable) : Prop := RowsAt StackOffsetsX64.Body.bodyCode StackOffsetsX64.Body.bodyLabels e

abbrev PanicAt (e : Executable) : Prop := DirectivesAt StackOffsetsX64.PanicPaths.panicCode [] e

abbrev FixtureAt (e : Executable) : Prop :=
  BodyAt e ∧ RustAllocAt e ∧ RustAllocZeroedAt e ∧ MemsetAt e ∧ PanicAt e

def insertionSortStackBytes : Nat := 24

def driftsortMainStackBytes (n : Nat) : Nat := if n ≤ 64 then 5160 else 7640

def Apart (a la b lb : Nat) : Prop := a + la ≤ b ∨ b + lb ≤ a

structure SortCall (s : MachineData) (sizesAt : Nat) (sizes xs : List Nat) (ret : Int64) (stackBytes : Nat) :
    Prop where
  order : WordsAt s.dmem s.regs.rdi.toNat xs
  length : s.regs.rsi.toNat = xs.length
  indices : xs.Nodup ∧ ∀ x ∈ xs, x < sizes.length
  sizesWords : WordsAt s.dmem sizesAt sizes
  direction : s.df = false
  returnSlot : s.dmem.loadInt s.regs.rsp.toBitVec 8 = some (ret.toBitVec.toNat : Int)
  window : stackBytes ≤ s.regs.rsp.toNat ∧
    (s.dmem.loadInt (BitVec.ofNat 64 (s.regs.rsp.toNat - stackBytes)) stackBytes).isSome
  stackFits : s.regs.rsp.toNat + 8 ≤ 2 ^ 64
  orderFits : s.regs.rdi.toNat + 8 * xs.length ≤ 2 ^ 64
  sizesFits : sizesAt + 8 * sizes.length ≤ 2 ^ 64
  orderApartSizes : Apart s.regs.rdi.toNat (8 * xs.length) sizesAt (8 * sizes.length)
  orderApartStack : Apart s.regs.rdi.toNat (8 * xs.length) (s.regs.rsp.toNat - stackBytes) (stackBytes + 8)
  sizesApartStack : Apart sizesAt (8 * sizes.length) (s.regs.rsp.toNat - stackBytes) (stackBytes + 8)

def SortReturned (s : MachineData) (sizes xs : List Nat) (ret : Int64) (stackBytes : Nat) (t : MachineState) :
    Prop :=
  t.pc = ret ∧ t.data.regs.rsp = s.regs.rsp + 8 ∧
    t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r12 = s.regs.r12 ∧
    t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
    t.data.df = s.df ∧
    WordsAt t.data.dmem s.regs.rdi.toNat (xs.mergeSort (keyLe sizes)) ∧
    KeepsPresent s.dmem t.data.dmem ∧
    Unchanged s.dmem t.data.dmem fun a =>
      s.regs.rdi.toNat ≤ a ∧ a < s.regs.rdi.toNat + 8 * xs.length ∨
        s.regs.rsp.toNat - stackBytes ≤ a ∧ a < s.regs.rsp.toNat

structure InsertionSortCall (s : MachineData) (sizes xs : List Nat) (ret : Int64) : Prop
    extends SortCall s s.regs.rdx.toNat sizes xs ret insertionSortStackBytes where
  sizesLength : s.regs.rcx.toNat = sizes.length
  lengthRange : 2 ≤ xs.length ∧ xs.length ≤ 20

def InsertionSortContract (step : MachineState → (MachineState → Prop) → Prop) : Prop :=
  ∀ (s : MachineData) (sizes xs : List Nat) (ret : Int64), InsertionSortCall s sizes xs ret →
    Eventually step (SortReturned s sizes xs ret insertionSortStackBytes) ⟨s, 0x401fc0⟩

def memcpySlot : Nat := 0x404d08

def memcpyEntry : Nat := 0x4005e0

structure DriftsortMainCall (s : MachineData) (captures sizesAt : Nat) (sizes xs : List Nat) (ret : Int64) :
    Prop extends SortCall s sizesAt sizes xs ret (driftsortMainStackBytes xs.length) where
  closure : s.dmem.loadInt s.regs.rdx.toBitVec 8 = some (captures : Int)
  capturedPointer : s.dmem.loadInt (BitVec.ofNat 64 captures) 8 = some (sizesAt : Int)
  capturedLength : s.dmem.loadInt (BitVec.ofNat 64 (captures + 8)) 8 = some (sizes.length : Int)
  closureApart : s.regs.rdx.toNat + 8 ≤ 2 ^ 64 ∧ captures + 16 ≤ 2 ^ 64 ∧
    Apart s.regs.rdx.toNat 8 s.regs.rdi.toNat (8 * xs.length) ∧ Apart captures 16 s.regs.rdi.toNat (8 * xs.length) ∧
    Apart s.regs.rdx.toNat 8 (s.regs.rsp.toNat - driftsortMainStackBytes xs.length)
      (driftsortMainStackBytes xs.length + 8) ∧
    Apart captures 16 (s.regs.rsp.toNat - driftsortMainStackBytes xs.length) (driftsortMainStackBytes xs.length + 8)
  memcpyGot : s.dmem.loadInt (BitVec.ofNat 64 memcpySlot) 8 = some (memcpyEntry : Int)
  memcpyGotApart : Apart memcpySlot 8 s.regs.rdi.toNat (8 * xs.length) ∧
    Apart memcpySlot 8 (s.regs.rsp.toNat - driftsortMainStackBytes xs.length) (driftsortMainStackBytes xs.length + 8)
  lengthRange : 21 ≤ xs.length ∧ xs.length ≤ 96

def DriftsortMainContract (step : MachineState → (MachineState → Prop) → Prop) : Prop :=
  ∀ (s : MachineData) (captures sizesAt : Nat) (sizes xs : List Nat) (ret : Int64),
    DriftsortMainCall s captures sizesAt sizes xs ret →
      Eventually step (SortReturned s sizes xs ret (driftsortMainStackBytes xs.length)) ⟨s, 0x4006e0⟩

def sortStackBytes (n : Nat) : Nat := if n ≤ 20 then insertionSortStackBytes else driftsortMainStackBytes n

structure SortedEntry (s : MachineData) (cursor : Nat) (sizes : List Nat) : Prop where
  stackPointer : s.regs.rsp = 0x10010ff8
  returnSlot : s.dmem.loadInt 0x10010ff8#64 8 = some 0x400449
  stack : (s.dmem.loadInt (BitVec.ofNat 64 (0x10010fa8 - sortStackBytes sizes.length))
    (sortStackBytes sizes.length + 80)).isSome
  resultPointer : s.regs.rdi = 0x405008
  result : (s.dmem.loadInt 0x405008#64 32).isSome
  length : s.regs.rdx.toNat = sizes.length
  lengthRange : 2 ≤ sizes.length ∧ sizes.length ≤ 96
  input : WordsAt s.dmem s.regs.rsi.toNat sizes
  inputBelow : s.regs.rsi.toNat + 8 * sizes.length ≤ memcpySlot
  total : (sizes.map (2 ^ ·)).sum < 2 ^ 64
  nextSlot : s.dmem.loadInt 0x405000#64 8 = some (cursor : Int)
  arena : 0x20000000 ≤ cursor ∧ cursor ≤ 0x78000000
  arenaPresent : ∀ j < 2 * sizes.length, alignUp8 cursor + 8 * (j + 1) ≤ 0x78000000 →
    (s.dmem.loadInt (BitVec.ofNat 64 (alignUp8 cursor + 8 * j)) 8).isSome
  memsetGot : s.dmem.loadInt 0x404d10#64 8 = some ((0x400640 : Int64).toBitVec.toNat : Int)
  memcpyGot : 21 ≤ sizes.length → s.dmem.loadInt (BitVec.ofNat 64 memcpySlot) 8 = some (memcpyEntry : Int)
  direction : s.df = false

def SortedReturned (s : MachineData) (cursor : Nat) (sizes : List Nat) (t : MachineState) : Prop :=
  t.pc = 0x400449 ∧ t.data.regs.rsp = 0x10011000 ∧
    t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r12 = s.regs.r12 ∧
    t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
    t.data.df = s.df ∧
    t.data.dmem.loadInt 0x405008#64 8 = some (sizes.length : Int) ∧
    t.data.dmem.loadInt 0x405010#64 8 = some ((alignUp8 cursor + 8 * sizes.length : Nat) : Int) ∧
    t.data.dmem.loadInt 0x405018#64 8 = some (sizes.length : Int) ∧
    t.data.dmem.loadInt 0x405020#64 8 = some ((StackOffsetsX64.StackOffsetsSpec.stackOffsets sizes).2 : Int) ∧
    WordsAt t.data.dmem (alignUp8 cursor + 8 * sizes.length) (StackOffsetsX64.StackOffsetsSpec.stackOffsets sizes).1 ∧
    alignUp8 cursor % 8 = 0 ∧ cursor ≤ alignUp8 cursor ∧ alignUp8 cursor + 16 * sizes.length ≤ 0x78000000 ∧
    t.data.dmem.loadInt 0x405000#64 8 = some ((alignUp8 cursor + 16 * sizes.length : Nat) : Int) ∧
    Unchanged s.dmem t.data.dmem fun a =>
      0x10010fa8 - sortStackBytes sizes.length ≤ a ∧ a < 0x10010ff8 ∨ 0x405000 ≤ a ∧ a < 0x405028 ∨
        alignUp8 cursor ≤ a ∧ a < alignUp8 cursor + 16 * sizes.length

def stackOffsetsOutcomeUnderSortContracts : Prop :=
  ∀ {e : Executable} (placed : FixtureAt e)
    (insertion : InsertionSortContract (step1 e)) (driftsort : DriftsortMainContract (step1 e))
    (s : MachineData) (cursor : Nat) (sizes : List Nat) (entry : SortedEntry s cursor sizes),
    Eventually (step1 e) (fun t =>
      alignUp8 cursor + 16 * sizes.length ≤ 0x78000000 ∧ SortedReturned s cursor sizes t ∨
        0x78000000 < alignUp8 cursor + 16 * sizes.length ∧ t.pc = 0x400580) ⟨s, 0x400120⟩

def stackOffsetsReturnsUnderSortContracts : Prop :=
  ∀ {e : Executable} (placed : FixtureAt e)
    (insertion : InsertionSortContract (step1 e)) (driftsort : DriftsortMainContract (step1 e))
    (s : MachineData) (cursor : Nat) (sizes : List Nat) (entry : SortedEntry s cursor sizes)
    (fits : alignUp8 cursor + 16 * sizes.length ≤ 0x78000000),
    Eventually (step1 e) (SortedReturned s cursor sizes) ⟨s, 0x400120⟩

end StackOffsetsX64.SpecCopyGolden
"#

/-- The golden namespace, which `goldenText` declares and `refers` maps to this package's by dropping its last part. -/
private def goldenNamespace : Name := `StackOffsetsX64.SpecCopyGolden

/-- The declarations of `goldenText`, each with its own in this package; a golden `def` of `Prop` stands for a
theorem's type. -/
private def pinned : List (String × Name) :=
  [("labelsAt", `StackOffsetsX64.TextLookup.labelsAt), ("DirectivesAt", `StackOffsetsX64.TextLookup.DirectivesAt),
    ("RowsAt", `StackOffsetsX64.TextLookup.RowsAt), ("WordsAt", `StackOffsetsX64.WordArrays.WordsAt),
    ("Unchanged", `StackOffsetsX64.WordArrays.Unchanged), ("KeepsPresent", `StackOffsetsX64.WordArrays.KeepsPresent),
    ("keyLt", `StackOffsetsX64.WordArrays.keyLt), ("keyLe", `StackOffsetsX64.WordArrays.keyLe),
    ("RustAllocAt", `StackOffsetsX64.Allocator.RustAllocAt),
    ("RustAllocZeroedAt", `StackOffsetsX64.Allocator.RustAllocZeroedAt),
    ("MemsetAt", `StackOffsetsX64.Allocator.MemsetAt), ("alignUp8", `StackOffsetsX64.Allocator.alignUp8),
    ("BodyAt", `StackOffsetsX64.Body.BodyAt), ("PanicAt", `StackOffsetsX64.PanicPaths.PanicAt),
    ("FixtureAt", `StackOffsetsX64.BodyCalls.FixtureAt),
    ("insertionSortStackBytes", `StackOffsetsX64.SortContracts.insertionSortStackBytes),
    ("driftsortMainStackBytes", `StackOffsetsX64.SortContracts.driftsortMainStackBytes),
    ("Apart", `StackOffsetsX64.SortContracts.Apart), ("SortCall", `StackOffsetsX64.SortContracts.SortCall),
    ("SortReturned", `StackOffsetsX64.SortContracts.SortReturned),
    ("InsertionSortCall", `StackOffsetsX64.SortContracts.InsertionSortCall),
    ("InsertionSortContract", `StackOffsetsX64.SortContracts.InsertionSortContract),
    ("memcpySlot", `StackOffsetsX64.SortContracts.memcpySlot),
    ("memcpyEntry", `StackOffsetsX64.SortContracts.memcpyEntry),
    ("DriftsortMainCall", `StackOffsetsX64.SortContracts.DriftsortMainCall),
    ("DriftsortMainContract", `StackOffsetsX64.SortContracts.DriftsortMainContract),
    ("sortStackBytes", `StackOffsetsX64.BodySorted.sortStackBytes),
    ("SortedEntry", `StackOffsetsX64.BodySorted.SortedEntry),
    ("SortedReturned", `StackOffsetsX64.BodySorted.SortedReturned),
    ("stackOffsetsOutcomeUnderSortContracts", `StackOffsetsX64.BodySorted.stackOffsetsOutcomeUnderSortContracts),
    ("stackOffsetsReturnsUnderSortContracts", `StackOffsetsX64.BodySorted.stackOffsetsReturnsUnderSortContracts)]

/-- The instruction rows and labels that `FixtureAt` places, which the encoding replays compare with the linked bytes
(`stack_offsets_x64/README.md`, Checks), not this text. -/
private def codeRows : List Name :=
  [`StackOffsetsX64.Allocator.rustAllocCode, `StackOffsetsX64.Allocator.rustAllocLabels,
    `StackOffsetsX64.Allocator.rustAllocZeroedCode, `StackOffsetsX64.Allocator.rustAllocZeroedLabels,
    `StackOffsetsX64.Allocator.memsetCode, `StackOffsetsX64.Allocator.memsetLabels, `StackOffsetsX64.Body.bodyCode,
    `StackOffsetsX64.Body.bodyLabels, `StackOffsetsX64.PanicPaths.panicCode, `StackOffsetsX64.DivSteps.divlEsi,
    `StackOffsetsX64.DivSteps.divqRsi]

/-- The package's declaration that a golden name stands for: the pinned one, or the same auxiliary declaration
(`match_1`, `mk`, a field) under it. -/
private def fromGolden (c : Name) : Name :=
  match pinned.find? fun (short, _) => (goldenNamespace ++ short.toName).isPrefixOf c with
  | some (short, real) => c.replacePrefix (goldenNamespace ++ short.toName) real
  | none => c

/-- The module that declares `c`, if any. -/
private def moduleOf (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).map (env.header.moduleNames[·.toNat]!)

/-- Whether `c` lies in a module under one of `roots`. -/
private def declaredUnder (env : Environment) (roots : List Name) (c : Name) : Bool :=
  (moduleOf env c).any fun m => roots.any (·.isPrefixOf m)

/-- Whether `c` lies in a module of `Init` or `Std`. -/
private def inCore (env : Environment) (c : Name) : Bool :=
  declaredUnder env [`Init, `Std] c

/-- Whether `c` is an auxiliary declaration that Lean generates for `owner`: its `match`, a proof, an equation. -/
private def auxiliaryOf (owner c : Name) : Bool :=
  match c with
  | .str p s => p == owner && ["match_", "_proof_", "eq_", "_unary", "_binary", "_sunfold"].any (s.startsWith ·)
  | _ => false

/-- The root among `roots` that `c` is, or that `c` is named under. -/
private def rootOf (roots : List Name) (c : Name) : Option Name :=
  roots.find? (·.isPrefixOf c)

/-- `c` with its root among `source` replaced by the root at the same position in `target`. -/
private def mapName (source target : List Name) (c : Name) : Name :=
  match (source.zip target).find? (·.1.isPrefixOf c) with
  | some (a, b) => c.replacePrefix a b
  | none => c

/-- The constants that the declaration `c` names: its type, its value if it has one, the constructors of an inductive
type; the proof of a theorem only when `proofs` holds. -/
private def namedBy (env : Environment) (proofs : Bool) (c : Name) : Array Name :=
  match env.find? c with
  | none => #[]
  | some ci =>
    let values := match ci with
      | .defnInfo v => [v.value]
      | .opaqueInfo v => [v.value]
      | .thmInfo v => if proofs then [v.value] else []
      | _ => []
    let ctors := match ci with
      | .inductInfo v => v.ctors.toArray
      | _ => #[]
    ((ci.type :: values).foldl (fun acc e => acc ++ e.getUsedConstants) #[]) ++ ctors

/-- The declarations reached from `roots` through `namedBy`, without entering those for which `stop` holds, and the
names they reach that the environment does not hold. -/
private def reach (env : Environment) (roots : List Name) (proofs : Bool) (stop : Name → Bool) :
    NameSet × NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut missing : NameSet := {}
  let mut todo := roots.toArray
  while 0 < todo.size do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c || stop c then continue
    if env.contains c then
      seen := seen.insert c
      todo := todo ++ namedBy env proofs c
    else
      missing := missing.insert c
  return (seen, missing)

/-- Each application of the constant `f` in `e` (or `f` alone), with the application that holds it as an argument, if
any. -/
private partial def uses (f : Name) (e : Expr) (parent : Option Expr := none) : Array (Expr × Option Expr) :=
  match e with
  | .app .. =>
    let head := e.getAppFn
    let here := if head.isConstOf f then #[(e, parent)] else #[]
    let inHead := if head.isConst then #[] else uses f head
    e.getAppArgs.foldl (fun acc a => acc ++ uses f a (some e)) (here ++ inHead)
  | .const n _ => if n == f then #[(e, parent)] else #[]
  | .lam _ t b _ | .forallE _ t b _ => uses f t ++ uses f b
  | .letE _ t v b _ => uses f t ++ uses f v ++ uses f b
  | .mdata _ b => uses f b parent
  | .proj _ _ b => uses f b (some e)
  | _ => #[]

/-- The fields of a declaration that the comparison reads: its kind, universe parameters, type, value and, for a
definition, its safety. -/
private def shape (ci : ConstantInfo) : String × List Name × Expr × Option Expr × String :=
  let kind := match ci with
    | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let safety := match ci with
    | .defnInfo v => toString (repr v.safety)
    | _ => ""
  (kind, ci.levelParams, ci.type, ci.value? (allowOpaque := true), safety)

/-- The uses of the statement's `stackOffsets` in the value of `user` that do not apply it to one argument and pass
the result straight to a core declaration or to a `match` (`match_1`, ..., which Lean shares between declarations
with the same patterns) that names only core declarations, each by the declaration it is passed to, if any. -/
private def crookedUses (env : Environment) (user : Name) : Array Name :=
  let value := ((env.find? user).bind (·.value? (allowOpaque := true))).getD (.sort .zero)
  (uses statementStackOffsets value).filterMap fun (e, parent) =>
    let head := (parent.map (·.getAppFn.constName)).getD .anonymous
    let isMatch := match head with | .str _ s => s.startsWith "match_" | _ => false
    let straight := e.getAppNumArgs == 1 && parent.isSome &&
      (inCore env head || (isMatch && (namedBy env true head).all (inCore env)))
    if straight then none else some head

private def importAll (path : List System.FilePath) (modules : Array Name) (loadExts : Bool) : IO Environment := do
  initSearchPath (← findSysroot) path
  importModules (modules.map fun m => ({ module := m, importAll := true } : Import)) {} (loadExts := loadExts)

/-- The `same` mode's failures (module docstring). -/
private def same (env : Environment) : List String := Id.run do
  let stop := inCore env
  let (stmt, stmtMissing) := reach env statementRoots true stop
  let (copy, copyMissing) := reach env copyRoots true stop
  let mut errors : List String := []
  for c in stmtMissing.toList ++ copyMissing.toList do
    errors := errors ++ [s!"`{c}` is named but not declared"]
  for c in stmt.toList do
    if (rootOf statementRoots c).isNone then
      errors := errors ++ [s!"the statement's definitions reach `{c}`, outside them and outside `Init` and `Std`"]
  for c in copy.toList do
    if (rootOf copyRoots c).isNone then
      errors := errors ++ [s!"the copy's definitions reach `{c}`, outside them and outside `Init` and `Std`"]
  let mapped := stmt.toList.map (mapName statementRoots copyRoots)
  for c in copy.toList do
    if !mapped.contains c then
      errors := errors ++ [s!"the copy declares `{c}`, which the statement's definitions do not match"]
  for c in stmt.toList do
    if (rootOf statementRoots c).isNone then continue
    let d := mapName statementRoots copyRoots c
    let some a := env.find? c | continue
    let some b := env.find? d
      | errors := errors ++ [s!"the copy has no `{d}` for the statement's `{c}`"]; continue
    let rename (e : Expr) := e.replace fun
      | .const n us => some (.const (mapName statementRoots copyRoots n) us)
      | _ => none
    let (kind, levels, type, value, safety) := shape a
    if (kind, levels, rename type, value.map rename, safety) != shape b then
      errors := errors ++ [s!"`{d}` differs from the statement's `{c}` as a kernel declaration"]
  for (c, _) in env.constants.map₁.toList do
    if moduleOf env c == some copyModule && !copy.contains c then
      errors := errors ++ [s!"the copy's module declares `{c}`, which its definitions do not reach"]
    if declaredUnder env [`Statement] c && !stmt.contains c && (namedBy env true c).contains statementStackOffsets &&
        !statementUsers.any (fun u => c == u || auxiliaryOf u c) then
      errors := errors ++ [s!"`{c}` names the statement's `stackOffsets`, beside `busLayout` and `placementsOf`"]
  for c in statementUsers do
    if !(namedBy env true c).contains statementStackOffsets then
      errors := errors ++ [s!"`{c}` does not name the statement's `stackOffsets`"]
    for head in crookedUses env c do
      errors := errors ++ [s!"`{c}` passes the result of the statement's `stackOffsets` to `{head}`, which is neither \
        core nor a `match`"]
  return errors

/-- The entry of a global or scoped registration. -/
private def entryOf {α : Type} : ScopedEnvExtension.Entry α → α
  | .global e => e
  | .«scoped» _ e => e

/-- The macros, elaborators and parsers that the modules under `StackOffsetsX64` register beyond the tactic macros of
`tacticMacroKinds`, and their imports outside `Init`, Kraken and `StackOffsetsX64`. -/
private def registrations (env : Environment) : List String := Id.run do
  let mut errors : List String := []
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    if !(`StackOffsetsX64).isPrefixOf m then continue
    for im in env.header.moduleData[i]!.imports do
      if ![`Init, `Kraken, `StackOffsetsX64].any (·.isPrefixOf im.module) then
        errors := errors ++ [s!"`{m}` imports `{im.module}`"]
    let entries {γ : Type} (keyed : KeyedDeclsAttribute γ) : List KeyedDeclsAttribute.OLeanEntry :=
      (keyed.ext.ext.getModuleEntries env i).toList.map entryOf
    for e in entries Elab.macroAttribute do
      if !tacticMacroKinds.contains e.key then
        errors := errors ++ [s!"`{m}` registers the macro `{e.declName}` for `{e.key}`"]
    for (kind, e) in [("term", entries Elab.Term.termElabAttribute),
        ("command", entries Elab.Command.commandElabAttribute), ("tactic", entries Elab.Tactic.tacticElabAttribute)] do
      for e in e do
        errors := errors ++ [s!"`{m}` registers the {kind} elaborator `{e.declName}` for `{e.key}`"]
    for e in Parser.parserExtension.ext.getModuleEntries env i do
      match entryOf e with
      | .token t =>
        if !patternTokens.contains t then errors := errors ++ [s!"`{m}` registers the token `{t}`"]
      | .kind _ => pure ()
      | .category c _ _ => errors := errors ++ [s!"`{m}` registers the syntax category `{c}`"]
      | .parser c d _ =>
        if c != `tactic || !tacticMacroKinds.contains d then
          errors := errors ++ [s!"`{m}` registers the parser `{d}` in `{c}`"]
  return errors

/-- `e` with every constant's name mapped by `fromGolden`. -/
private def renameGolden (e : Expr) : Expr :=
  e.replace fun
    | .const n us => some (.const (fromGolden n) us)
    | _ => none

/-- The fields of a declaration that the golden comparison reads, its names mapped by `fromGolden`: its kind, universe
parameters, type, value (not a theorem's), a definition's safety, and an inductive type's or constructor's arities and
constructors. -/
private def goldenShape (ci : ConstantInfo) :
    String × List Name × Expr × Option Expr × String × List Name × List Nat :=
  let (kind, levels, type, value, safety) := shape ci
  let value := if kind == "theorem" then none else value.map renameGolden
  let (names, arities) := match ci with
    | .inductInfo v => (v.ctors.map fromGolden, [v.numParams, v.numIndices])
    | .ctorInfo v => ([fromGolden v.induct], [v.cidx, v.numParams, v.numFields])
    | _ => ([], [])
  (kind, levels, renameGolden type, value, safety, names, arities)

/-- The failures of the golden comparison in `env`, which holds the package and the declarations of `goldenText`:
each golden declaration and each auxiliary one it reaches (a `match`, a constructor) is its package declaration up to
the names, a golden `def` of `Prop` for a theorem being the theorem's type; and every declaration of the package that
the end theorems' types reach is one of those, an instruction row of `codeRows` or the copy's. -/
private def compareGolden (env : Environment) (theorems : List Name) : List String := Id.run do
  let (golden, _) := reach env (pinned.map (goldenNamespace ++ ·.1.toName)) true (!goldenNamespace.isPrefixOf ·)
  let mut errors : List String := []
  for g in golden.toList do
    let r := fromGolden g
    match env.find? g, env.find? r with
    | some (.defnInfo a), some (.thmInfo b) =>
      if renameGolden a.value != b.type then
        errors := errors ++ [s!"the type of `{r}` differs from the golden statement's"]
    | some a, some b =>
      if goldenShape a != goldenShape b then
        errors := errors ++ [s!"`{r}` differs from the golden statement's"]
    | _, _ => errors := errors ++ [s!"the package has no `{r}` for the golden statement's `{g}`"]
  let pinnedNames := golden.toList.map fromGolden
  for t in theorems do
    if !env.contains t then errors := errors ++ [s!"the end theorem `{t}` is not declared"]
  let (reached, _) := reach env theorems false (!declaredUnder env [`StackOffsetsX64] ·)
  for c in reached.toList do
    if !(pinnedNames.contains c || codeRows.contains c || (rootOf copyRoots c).isSome) then
      errors := errors ++ [s!"the end theorems reach `{c}`, which the golden statement does not pin"]
    if (rootOf copyRoots c).isSome && moduleOf env c != some copyModule then
      errors := errors ++ [s!"the end theorems reach `{c}`, declared outside `{copyModule}`"]
  return errors

/-- The `refers` mode's failures (module docstring): `goldenText` elaborated in `env`, its messages, the golden
comparison and the registrations. -/
private def refers (env : Environment) (theorems : List Name) : IO (List String) := do
  let input := Parser.mkInputContext goldenText "<golden>"
  let state ← Elab.IO.processCommands input {} (Elab.Command.mkState env {} {})
  let mut errors : List String := []
  for m in state.commandState.messages.toList do
    if m.severity == .error then errors := errors ++ [s!"the golden statement: {← m.toString}"]
  return errors ++ compareGolden state.commandState.env theorems ++ registrations env

/-- The modules under `StackOffsetsX64` in `env` that carry code to run at import: `[init]` or `[builtin_init]` entries,
which `initialize` and `builtin_initialize` declare, and through which every environment extension and attribute is
registered. `env` is imported with no initializer run. -/
private def importHooks (env : Environment) : List String := Id.run do
  let mut errors : List String := []
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    let entries := [regularInitAttr, builtinInitAttr].foldl (init := 0) fun n attr =>
      n + (attr.ext.getModuleEntries env i).size + (attr.ext.getModuleIREntries env i).size
    if (`StackOffsetsX64).isPrefixOf m && entries != 0 then
      errors := errors ++ [s!"`{m}` carries code that runs when it is imported (`[init]`, `initialize`)"]
  return errors

/-- Runs `same` or `refers` and prints their failures; exits 1 on a failure and 2 on a usage error.

`refers` elaborates `goldenText`, which needs the imported modules' extensions (`loadExts`), and Lean loads them only
with initializers enabled, which then run every imported module's `[init]` code: Kraken's register its environment
extensions and attributes (`Kraken.Attribute`, `Kraken.ForLean`, `Kraken.SyntaxAffixed`). So `refers` first imports
`MODULE`'s closure with no initializer run and rejects a module of the package that carries such code
(`importHooks`), and only then enables initializers, so that no code of the package runs inside this checker; `main`
is `unsafe` for `enableInitializersExecution`. `same` loads no extension and runs no initializer. -/
unsafe def main (args : List String) : IO UInt32 := do
  let usage := "usage: lean --run SpecCopyCheck.lean same PATH | refers PATH MODULE THEOREM..."
  let (errors, what) ← match args with
    | ["same", path] =>
      let env ← importAll (System.SearchPath.parse path) #[`Statement.Keccak, `Statement.Verifier.Layout, copyModule]
        (loadExts := false)
      pure (same env, "the copy's definitions are the statement's kernel declarations")
    | "refers" :: path :: module :: theorems@(_ :: _) =>
      let path := System.SearchPath.parse path
      let hooks := importHooks (← importAll path #[module.toName] (loadExts := false))
      if hooks.isEmpty then
        enableInitializersExecution
        let env ← importAll path #[module.toName] (loadExts := true)
        pure (← refers env (theorems.map String.toName), "the end theorems state the golden statement")
      else
        pure (hooks, "")
    | _ => IO.eprintln usage; return 2
  for e in errors do IO.eprintln s!"error: {e}"
  if errors.isEmpty then IO.println what
  return if errors.isEmpty then 0 else 1
