import RiscvZkvm.Rv64.StepOn
import RiscvZkvm.Interpreter.Decode
import Statement.LeanVmVerifier

/-!
# What is proved about the RV64IM image of the verifier

The trusted statement. Three verdicts of an image, each on every input of fewer than `maxInputWords` words
(`2^24`, 128 MiB):
* `SafeVerdict image`: the loaded image runs, every step taken by `step`, to the halting `ECALL` with `a0` one of the
  guest's verdicts, and exit code `0` only when the input decodes (`decodeInput`, the format `guest/src/main.rs`
  documents) to a bytecode, a public input and a proof that the statement's verifier `verifyWith` over
  Keccak-f[1600] accepts.
* `BoolVerdict image`: `SafeVerdict`, and exit code `2` (abort) only on an input that does not decode.
* `CompleteVerdict image`: on an input that decodes to a program's bytecode (`bytecodeWords`) and a proof the
  verifier accepts, the loaded image halts with exit code `0`.
`AllDecode image`: every code word decodes to an instruction the machine runs, so that no word the decoder cannot
read, and no `EBREAK` or `CSRS`, ends a run. `HaltsSafely image` is `SafeVerdict`'s first half (every run ends at a
verdict) and `Sound image` its second for every loadable input (a run that halts with `a0 = 0` read an input the
verifier accepts).

The three verdicts, `AllDecode` and `HaltsSafely` are proved of `image` (`Rv64mc/Gen/Image.lean`) with no
hypothesis, and `Sound` for inputs of fewer than `maxInputWords` words: `headline` (`Final/Headline.lean`).

## The loader (`Loaded`)

The image (`Image`: the entry, the code words from `codeBase`, the data as 8-byte words at their addresses) is
loaded with: the program counter at the entry; the code map exactly the image's words as riscv-zkvm's `decode`
reads them, and nothing else code; every data word in memory; the input words at `inputBase = 0x10000000`, one every
8 bytes; their number in `a0`, at most `inputCapacity = 2^25`, so that they end below the heap at `0x20000000`. Every
other memory word and register is arbitrary (`_start` sets `sp` and `gp` itself).

## Where the machine stops

`step` is riscv-zkvm's `execInstrBr` of the decoded instruction at `pc`, and stops (`none`):
* at every `ECALL` (so at the halting one, which `Halts` asks for, and at any other system call), `EBREAK` and `CSRS`;
* where the code map has nothing: no code, or a word that does not decode (riscv-zkvm's `Instr` lacks `ADDW`, `SLLW`,
  `SRAW`, `SRAIW`, `MULW`, `DIVW`, `DIVUW`, `REMW`, `REMUW`, which RV64IM has; `AllDecode` excludes them);
* at a load or store that SP1 refuses (`memOkSp1`: beyond `2^37`, misaligned for its width, a store over code), or
  that is not wholly inside one of the guest's two windows (`inWindow`): `0x10000000..0x78000000` (input and heap)
  and `0xa0000000..0xc0000000` (static data and stack). Code, at `0x80000000`, is in neither, so loads from code
  stop it too.
A machine that continues where this one stops (one that runs system calls, allows misaligned or out-of-window
accesses, or loads from code) can accept runs this statement says nothing about. `TrapFree` names the theorem that
would close this: every loaded run stops only at the halting `ECALL`. It is not proved; `SafeVerdict` implies it for
the inputs it covers (`SafeVerdict.stops_at_halt`, `Final/Headline.lean`).

## Weaker than #738, or than intent

* System calls: every `ECALL` stops the machine, where #738's generic `step` hands host calls to the host.
* Windows: the two windows are narrower than riscv-zkvm's zones (`0x20..0x78000000`, `0x40000000..0x40002000`,
  `0xa0000000..0xc0000000`) that #738's machine allows, and SP1's checks are added.
* Word operations: #738's machine executes all RV64IM 32-bit operations; here those outside `Instr` stop it, and
  `AllDecode` must hold of the image instead.
* The verdict is `a0 = 0` (#738: `1`).
* Inputs: every verdict is stated for inputs of fewer than `maxInputWords` words only. The loader accepts up to
  `inputCapacity = 2^25` words, and an input from `maxInputWords` words on is covered by no verdict: a host must
  reject it. `SafeVerdict` allows any of the three verdicts: a proof the verifier accepts may be answered `1` or `2`
  (the guest aborts with `2` when memory runs out), so it is not completeness; `BoolVerdict` excludes `2` on an
  input that decodes. `CompleteVerdict` is completeness for programs' bytecodes (exactly those the Lean mirror of the
  guest's `Bytecode::new` accepts), which the bound caps at `2^19` instructions. No verdict bounds the number of
  steps.
* The image is the build of `guest/`, `crates/verifier` itself behind an entry that reads the input and halts with
  the verdict (`guest/ADAPTATIONS.md`). The end theorems are about the ELF `out/gen.elf`, read by
  `Rv64mc/ImageOfElf.lean` when `Rv64mc/Gen/Image.lean` is built. No Lean fact ties that file to `image.sha256`:
  `scripts/regen.sh --check` rebuilds the guest and compares both.
* Trusted besides this file: riscv-zkvm's `decode` (tied to Sail by no theorem, `docs/validation.md`), `execInstrBr`
  (tied to Sail for one step, under side conditions, by `step_execute_sail_sim`, for every instruction but `SUBW`,
  `SRLW`, `SLLIW`, `SRLIW`, `MV`, `LI`, `NOP` and `CSRS`; of these the image uses only `SRLIW`, and `decode` never
  produces `MV`, `LI` or `NOP`), `memOkSp1`, and the ELF reader.
-/

namespace Rv64mc

open RiscvZkvm.Rv64 RiscvZkvm.Interpreter LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## The image -/

/-- An image as the ELF gives it: its entry, its code words from `codeBase` on, and its data as (address, word)
    pairs of 8-byte words. -/
structure Image where
  /-- The address of the first instruction run. -/
  entry : Word
  /-- The address of the first code word. -/
  codeBase : Word
  /-- The code words, one every 4 bytes from `codeBase`. -/
  code : List (BitVec 32)
  /-- The memory's initial 8-byte words at their addresses. -/
  data : List (Word × Word)

/-- The image's code as a map: the word at `pc`, decoded, and none where there is no code or it does not decode. -/
def Image.codeAt (img : Image) (pc : Word) : Option Instr :=
  if img.codeBase.toNat ≤ pc.toNat ∧ (pc.toNat - img.codeBase.toNat) % 4 = 0 then
    (img.code[(pc.toNat - img.codeBase.toNat) / 4]?).bind decode
  else none

/-- A decoded word the machine runs: an instruction of `Instr`, and neither `EBREAK` nor `CSRS`, at which `step`
    stops (`ECALL` stops it too, but it is how the image halts). -/
def Runnable : Option Instr → Bool
  | none | some .EBREAK | some (.CSRS ..) => false
  | some _ => true

/-- Every code word decodes to an instruction the machine runs. -/
def AllDecode (img : Image) : Prop := ∀ w ∈ img.code, Runnable (decode w) = true

/-! ## The machine -/

/-- The guest's data windows (`guest/link.x`, `guest/src/main.rs`): the input and the heap,
    `0x10000000..0x78000000`; the static data (`.rodata`, `.data`) and the stack, `0xa0000000..0xc0000000`. -/
def inWindow (a : Word) (w : Nat) : Bool :=
  (decide (0x10000000 ≤ a.toNat) && decide (a.toNat + w ≤ 0x78000000)) ||
    (decide (0xa0000000 ≤ a.toNat) && decide (a.toNat + w ≤ 0xc0000000))

/-- A memory access passes SP1's check and lies wholly in one window. -/
def memOk (s : MachineState) (i : Instr) : Bool :=
  memOkSp1 s i && match memAccess s i with
    | none => true
    | some (a, w, _) => inWindow a w

/-- **One step**: none at `ECALL`, `EBREAK`, ZisK's `CSRS` or where there is no code; a memory access only where
    `memOk` holds; otherwise riscv-zkvm's execution of the instruction. -/
def step (s : MachineState) : Option MachineState :=
  match s.code s.pc with
  | none | some .ECALL | some .EBREAK | some (.CSRS ..) => none
  | some i => if memOk s i then some (execInstrBr s i) else none

/-- `n` steps of `step`. -/
def steps : Nat → MachineState → Option MachineState
  | 0, s => some s
  | n + 1, s => (step s).bind (steps n)

/-- From `s`, `n` steps reach the halting `ECALL` (`t0 = 0`) with `a0 = v`. -/
def Halts (s : MachineState) (n : Nat) (v : Word) : Prop :=
  ∃ t, steps n s = some t ∧ t.code t.pc = some .ECALL ∧ t.getReg .x5 = 0 ∧ t.getReg .x10 = v

/-! ## Loading -/

/-- Where the loader puts the input (`INPUT`, `guest/src/main.rs`). -/
def inputBase : Word := 0x10000000

/-- How many input words fit between `inputBase` and the heap at `0x20000000`. -/
def inputCapacity : Nat := 2 ^ 25

/-- `s` is the image loaded with the input `words`, about to run: at the entry, the code exactly the image's, the
    data words and the input words in memory, their number in `a0`, and not more than fit below the heap. -/
def Loaded (img : Image) (words : List Word) (s : MachineState) : Prop :=
  s.pc = img.entry ∧ s.code = img.codeAt ∧
  (∀ p ∈ img.data, s.getMem p.1 = p.2) ∧
  (∀ i (h : i < words.length), s.getMem (inputBase + BitVec.ofNat 64 (8 * i)) = words[i]) ∧
  s.getReg .x10 = BitVec.ofNat 64 words.length ∧ words.length ≤ inputCapacity

/-! ## The input -/

/-- A reader of input words. -/
abbrev Reader := StateT (List Word) Option

/-- The next word. -/
def readWord : Reader Word := do
  match ← get with
  | w :: ws => set ws; return w
  | [] => failure

/-- `n` items, in order. -/
def readMany {α : Type} (item : Reader α) : Nat → Reader (List α)
  | 0 => pure []
  | n + 1 => do
    let x ← item
    let xs ← readMany item n
    return x :: xs

/-- A count: one word. -/
def readCount : Reader Nat := do return (← readWord).toNat

/-- A count, then that many items. -/
def readList {α : Type} (item : Reader α) : Reader (List α) := do readMany item (← readCount)

/-- A `K` word: one word, bit `i` the coefficient of `x^i`. -/
def readK : Reader K := do return BF64.ofBitVec (← readWord)

/-- A scalar `c0 + c1·y`: two words, `c0` first (`E::new`). -/
def readScalar : Reader E := do
  let c0 ← readK
  let c1 ← readK
  return E.ofLimbs c0 c1

/-- A digest: four words, its 32 bytes little-endian. -/
def readDigest : Reader Digest := do
  let w0 ← readWord
  let w1 ← readWord
  let w2 ← readWord
  let w3 ← readWord
  return #v[⟨w0⟩, ⟨w1⟩, ⟨w2⟩, ⟨w3⟩]

/-- A Merkle path: the leaf index, the leaf's words, the siblings from the leaf up. -/
def readOpening : Reader Opening := do
  let leafIndex ← readCount
  let leaf ← readList readK
  let path ← readList readDigest
  return { leafIndex, leaf, path }

/-- The input format of `guest/src/main.rs`: the bytecode, the public input, the stream, the openings by phase. -/
def readInput : Reader (List K × Digest × Proof) := do
  let bytecode ← readList readK
  let publicInput ← readDigest
  let stream ← readList readScalar
  let openings ← readList (readList readOpening)
  return (bytecode, publicInput, { stream, openings })

/-- The whole input, nothing left over. -/
def decodeInput (words : List Word) : Option (List K × Digest × Proof) :=
  match readInput.run words with
  | some (value, []) => some value
  | _ => none

/-! ## The end statement -/

/-- The deployed verifier: `verifyWith` over Keccak-f[1600]. -/
def verify (bytecode : List K) (publicInput : Digest) (proof : Proof) : Bool :=
  Id.run (verifyWith (m := Id) keccakF1600 bytecode publicInput proof)

/-- **Accepting is sound**: a run of the loaded image that halts with `a0 = 0` read an input that decodes to a
    proof the verifier accepts. Proved for inputs of fewer than `maxInputWords` words only (`SafeVerdict.sound_below`,
    `Final/Headline.lean`): a larger input that the loader accepts is covered by no theorem. -/
def Sound (img : Image) : Prop :=
  ∀ words s n, Loaded img words s → Halts s n 0 →
    ∃ bytecode publicInput proof, decodeInput words = some (bytecode, publicInput, proof) ∧
      verify bytecode publicInput proof = true

/-- **The open obligation that would make the verdicts hold of machines that continue where `step` stops**: every
    run of the loaded image stops only at the halting `ECALL` (`t0 = 0`). Not proved. -/
def TrapFree (img : Image) : Prop :=
  ∀ words s n t, Loaded img words s → steps n s = some t → step t = none →
    t.code t.pc = some .ECALL ∧ t.getReg .x5 = 0

/-- The inputs the verdicts cover: fewer than `2^24` words (128 MiB). -/
def maxInputWords : Nat := 2 ^ 24

/-- **Every run ends at a verdict**: on every input of fewer than `maxInputWords` words, the loaded image takes `n`
    steps of `step` (so none of them traps, accesses memory outside SP1's checks or the windows, meets a missing or
    undecodable word, or is an `ECALL` other than the last) and is then at the halting `ECALL` (`t0 = 0`), with `a0`
    the guest's acceptance `0`, rejection `1` or abort `2`. Since `step` is a function and stops at every `ECALL`,
    that run is the only one (`Halts.unique`, `Final/Headline.lean`). Says nothing of which verdict. -/
def HaltsSafely (img : Image) : Prop :=
  ∀ words s, words.length < maxInputWords → Loaded img words s →
    ∃ n v, Halts s n v ∧ (v = 0 ∨ v = 1 ∨ v = 2)

/-- **Every run ends at a verdict, and accepts only a proof the verifier accepts**: on every input of fewer than
    `maxInputWords` words, the loaded image takes `n` steps of `step` (so none of them traps, accesses memory outside
    SP1's checks or the windows, meets a missing or undecodable word, or is an `ECALL` other than the last) and is
    then at the halting `ECALL` (`t0 = 0`), with `a0` the guest's acceptance `0`, rejection `1` or abort `2`; on `0`
    the input decodes to a proof the Lean verifier accepts. Since `step` is a function and stops at every `ECALL`,
    that run is the only one (`Halts.unique`, `Final/Headline.lean`). Exit codes `1` and `2` are both "not
    accepted". -/
def SafeVerdict (img : Image) : Prop :=
  ∀ words s, words.length < maxInputWords → Loaded img words s →
    ∃ n v, Halts s n v ∧ (v = 0 ∨ v = 1 ∨ v = 2) ∧
      (v = 0 → ∃ bytecode publicInput proof, decodeInput words = some (bytecode, publicInput, proof) ∧
        verify bytecode publicInput proof = true)

/-- **Boolean verdicts on well-formed inputs**: `SafeVerdict`, and the abort code `2` only on an input that does not
    decode, so that on every well-formed input the exit code is `0` or `1` (`BoolVerdict.bool`, `Final/Headline.lean`).
    It does not say that `0` is answered exactly when the verifier accepts (completeness). -/
def BoolVerdict (img : Image) : Prop :=
  ∀ words s, words.length < maxInputWords → Loaded img words s →
    ∃ n v, Halts s n v ∧ (v = 0 ∨ v = 1 ∨ (v = 2 ∧ decodeInput words = none)) ∧
      (v = 0 → ∃ bytecode publicInput proof, decodeInput words = some (bytecode, publicInput, proof) ∧
        verify bytecode publicInput proof = true)

/-- **Completeness on programs' bytecodes**: on every input of fewer than `maxInputWords` words that decodes to a
    program's bytecode (`bytecodeWords`, the encoding of any `LeanIsaProgram`), a public input and a proof the verifier
    accepts, the loaded image halts with exit code `0`. A program of `2^logSize` instructions has `16 · 2^logSize` words
    of bytecode, so the bound admits programs of at most `2^19` instructions (`2^19` itself only when the rest of the
    input, the counts, the digest and the proof, has fewer than `2^23` words). Says nothing of other bytecodes, which
    the guest rejects (`Bytecode::new`) whatever the proof. -/
def CompleteVerdict (img : Image) : Prop :=
  ∀ words s, words.length < maxInputWords → Loaded img words s →
    ∀ program publicInput proof, decodeInput words = some (LeanVM.bytecodeWords program, publicInput, proof) →
      verify (LeanVM.bytecodeWords program) publicInput proof = true → ∃ n, Halts s n 0

end Rv64mc
