module

/-!
# Pure, total ELF64 little-endian parser and layout validator

Kernel-reducible ELF64 parser operating directly on raw `ByteArray` bytes, with zero external tools
(`clang`, `objdump`, `readelf`), zero `partial` definitions, and zero panicking UTF-8 decodes.
Provides:

- Header and program header (`PT_LOAD`, `PT_DYNAMIC`, `PT_GNU_STACK`, `PT_GNU_RELRO`) parsing.
- Authoritative `PT_DYNAMIC` parsing (`DT_SYMTAB`, `DT_STRTAB`, `DT_STRSZ`, `DT_HASH`,
  `DT_GNU_HASH`, `DT_RELA`/`DT_RELASZ`, `DT_JMPREL`/`DT_PLTRELSZ`), matching Linux `ld.so` even
  when section headers are stripped (`e_shnum == 0`), while rejecting `DT_TEXTREL`, `DF_TEXTREL`,
  `DT_REL`, `DT_RELR`, PLT relocations without `DT_PLTREL = DT_RELA`, and a `PT_DYNAMIC` that ends
  before its `DT_NULL`.
- Optional section header parsing for `.symtab` discovery hints.
- Virtual-address segment mapping (`vaddrToSlice`, `vaddrFlags`) with pairwise-disjoint `PT_LOAD`
  validation (`loadSegmentsDisjoint`).
- Security checks for linked binaries: executable non-writable code (`PF_X && !PF_W`), read-only
  `.rodata` (`PF_R && !PF_W`), mandatory non-executable `PT_GNU_STACK`, absence of dynamic
  relocations overlapping verified code or `.rodata` ranges (`noRelasInRange`, each relocation
  type taking its own write width, `relaWidth`), `PT_GNU_RELRO` coverage of writable GOT slots,
  apart from the words that lazy binding writes (`lazyBindWords`), in a file that a dynamic loader
  starts (read-only GOT slots in one that may run without one, `runsWithoutLoader`), GOT slots
  outside `PT_DYNAMIC`, absence of internal verifier symbols from `PT_DYNAMIC` `.dynsym`, and
  hardened `R_X86_64_RELATIVE` (`symIdx == 0`, non-negative `addend`) or local static GOT slot
  resolution.
- Rejection of dynamic relocation types outside a per-machine allow list, and of a static
  `ET_EXEC` whose relocation sections it cannot rule out.
-/

namespace NativeRustc.Binary

@[expose] public section

namespace Elf64

-- ELF header constants
def ET_EXEC : UInt16 := 2
def ET_DYN  : UInt16 := 3

def EM_X86_64  : UInt16 := 0x3E
def EM_AARCH64 : UInt16 := 0xB7

-- Program header types
def PT_LOAD      : UInt32 := 1
def PT_DYNAMIC   : UInt32 := 2
def PT_INTERP    : UInt32 := 3
def PT_GNU_STACK : UInt32 := 0x6474E551
def PT_GNU_RELRO : UInt32 := 0x6474E552

-- Program header flags
def PF_X : UInt32 := 1
def PF_W : UInt32 := 2
def PF_R : UInt32 := 4

-- Section header types
def SHT_SYMTAB : UInt32 := 2
def SHT_RELA   : UInt32 := 4
def SHT_NOBITS : UInt32 := 8
def SHT_REL    : UInt32 := 9
def SHT_DYNSYM : UInt32 := 11
def SHT_RELR   : UInt32 := 19

-- Section header flags
def SHF_ALLOC : UInt64 := 2

-- Dynamic tags (`PT_DYNAMIC`)
def DT_NULL     : UInt64 := 0
def DT_PLTRELSZ : UInt64 := 2
def DT_PLTGOT   : UInt64 := 3
def DT_HASH     : UInt64 := 4
def DT_STRTAB   : UInt64 := 5
def DT_SYMTAB   : UInt64 := 6
def DT_RELA     : UInt64 := 7
def DT_RELASZ   : UInt64 := 8
def DT_RELAENT  : UInt64 := 9
def DT_STRSZ    : UInt64 := 10
def DT_SYMENT   : UInt64 := 11
def DT_REL      : UInt64 := 17
def DT_RELSZ    : UInt64 := 18
def DT_PLTREL   : UInt64 := 20
def DT_TEXTREL  : UInt64 := 22
def DT_JMPREL   : UInt64 := 23
def DT_BIND_NOW : UInt64 := 24
def DT_RELACOUNT : UInt64 := 0x6ffffff9
def DT_FLAGS    : UInt64 := 30
def DT_RELRSZ   : UInt64 := 35
def DT_RELR     : UInt64 := 36
def DT_GNU_HASH : UInt64 := 0x6FFFFEF5
def DT_TLSDESC_GOT : UInt64 := 0x6FFFFEF7
def DT_FLAGS_1  : UInt64 := 0x6FFFFFFB
def DF_TEXTREL  : UInt64 := 0x4
def DF_BIND_NOW : UInt64 := 0x8
def DF_1_NOW    : UInt64 := 0x1
def DF_1_PIE    : UInt64 := 0x08000000

-- Symbol constants
def SHN_UNDEF : UInt16 := 0
def STB_LOCAL : UInt8  := 0

-- Relocation types
def R_X86_64_NONE      : UInt32 := 0
def R_X86_64_64        : UInt32 := 1
def R_X86_64_COPY      : UInt32 := 5
def R_X86_64_GLOB_DAT  : UInt32 := 6
def R_X86_64_JUMP_SLOT : UInt32 := 7
def R_X86_64_RELATIVE  : UInt32 := 8
def R_X86_64_DTPMOD64  : UInt32 := 16
def R_X86_64_DTPOFF64  : UInt32 := 17
def R_X86_64_TPOFF64   : UInt32 := 18
def R_X86_64_TLSDESC   : UInt32 := 36
def R_X86_64_IRELATIVE : UInt32 := 37

def R_AARCH64_NONE       : UInt32 := 0
def R_AARCH64_ABS64      : UInt32 := 257
def R_AARCH64_COPY       : UInt32 := 1024
def R_AARCH64_GLOB_DAT   : UInt32 := 1025
def R_AARCH64_JUMP_SLOT  : UInt32 := 1026
def R_AARCH64_RELATIVE   : UInt32 := 1027
def R_AARCH64_TLS_DTPMOD : UInt32 := 1028
def R_AARCH64_TLS_DTPREL : UInt32 := 1029
def R_AARCH64_TLS_TPREL  : UInt32 := 1030
def R_AARCH64_TLSDESC    : UInt32 := 1031
def R_AARCH64_IRELATIVE  : UInt32 := 1032

/-- Read an unsigned 8-bit integer at `off`. -/
def readU8 (bs : ByteArray) (off : Nat) : Option UInt8 :=
  if h : off < bs.size then some (bs.get off h) else none

/-- Read a little-endian unsigned 16-bit integer at `off`. -/
def readU16LE (bs : ByteArray) (off : Nat) : Option UInt16 :=
  if h : off + 2 ≤ bs.size then
    let b0 := (bs.get off (by omega)).toUInt16
    let b1 := (bs.get (off + 1) (by omega)).toUInt16
    some (b0 ||| (b1 <<< 8))
  else none

/-- Read a little-endian unsigned 32-bit integer at `off`. -/
def readU32LE (bs : ByteArray) (off : Nat) : Option UInt32 :=
  if h : off + 4 ≤ bs.size then
    let b0 := (bs.get off (by omega)).toUInt32
    let b1 := (bs.get (off + 1) (by omega)).toUInt32
    let b2 := (bs.get (off + 2) (by omega)).toUInt32
    let b3 := (bs.get (off + 3) (by omega)).toUInt32
    some (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))
  else none

/-- Read a little-endian unsigned 64-bit integer at `off`. -/
def readU64LE (bs : ByteArray) (off : Nat) : Option UInt64 :=
  if h : off + 8 ≤ bs.size then
    let lo := ((bs.get off (by omega)).toUInt64) |||
              ((bs.get (off + 1) (by omega)).toUInt64 <<< 8) |||
              ((bs.get (off + 2) (by omega)).toUInt64 <<< 16) |||
              ((bs.get (off + 3) (by omega)).toUInt64 <<< 24)
    let hi := ((bs.get (off + 4) (by omega)).toUInt64) |||
              ((bs.get (off + 5) (by omega)).toUInt64 <<< 8) |||
              ((bs.get (off + 6) (by omega)).toUInt64 <<< 16) |||
              ((bs.get (off + 7) (by omega)).toUInt64 <<< 24)
    some (lo ||| (hi <<< 32))
  else none

/-- Read a little-endian signed 64-bit integer at `off`. -/
def readI64LE (bs : ByteArray) (off : Nat) : Option Int64 :=
  (readU64LE bs off).map (fun u => Int64.ofBitVec u.toBitVec)

/-- Read raw bytes of a NUL-terminated string starting at `pos`, bounded by `fuel`. -/
def readCStrBytesAux (bs : ByteArray) (pos : Nat) : Nat → List UInt8 → List UInt8
  | 0, acc => acc.reverse
  | fuel + 1, acc =>
    if h : pos < bs.size then
      let b := bs.get pos h
      if b == 0 then acc.reverse
      else readCStrBytesAux bs (pos + 1) fuel (b :: acc)
    else acc.reverse

/-- Read raw bytes of a NUL-terminated string from a string table at `[tblOff, tblOff + tblSize)`. -/
def readCStrBytes (bs : ByteArray) (tblOff tblSize nameOff : Nat) : List UInt8 :=
  if nameOff < tblSize && tblOff + nameOff < bs.size then
    readCStrBytesAux bs (tblOff + nameOff) (tblSize - nameOff) []
  else []

/-- Read a NUL-terminated string without panicking on invalid UTF-8 bytes. -/
def readCStr (bs : ByteArray) (tblOff tblSize nameOff : Nat) : String :=
  let raw := readCStrBytes bs tblOff tblSize nameOff
  match String.fromUTF8? (ByteArray.mk raw.toArray) with
  | some s => s
  | none => ""

/-- Extract a slice `[off, off + len)` from a `ByteArray` if in bounds. -/
def sliceBytes (bs : ByteArray) (off len : Nat) : Option ByteArray :=
  if off + len ≤ bs.size then some (bs.extract off (off + len)) else none

/-- Format a natural number as lowercase hexadecimal with `0x` prefix. -/
def hexNat (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- ELF64 file header (`Elf64_Ehdr`). -/
structure Ehdr where
  eType      : UInt16
  eMachine   : UInt16
  eEntry     : UInt64
  ePhoff     : Nat
  eShoff     : Nat
  ePhentsize : Nat
  ePhnum     : Nat
  eShentsize : Nat
  eShnum     : Nat
  eShstrndx  : Nat
  deriving Repr, BEq, DecidableEq

/-- ELF64 program header (`Elf64_Phdr`). -/
structure Phdr where
  pType   : UInt32
  pFlags  : UInt32
  pOffset : Nat
  pVaddr  : Nat
  pFilesz : Nat
  pMemsz  : Nat
  deriving Repr, BEq, DecidableEq

/-- ELF64 section header (`Elf64_Shdr`). -/
structure Shdr where
  shNameOff : Nat
  shName    : String
  shType    : UInt32
  shFlags   : UInt64
  shAddr    : Nat
  shOffset  : Nat
  shSize    : Nat
  shLink    : Nat
  shInfo    : Nat
  shEntsize : Nat
  deriving Repr, BEq, DecidableEq

/-- ELF64 symbol entry (`Elf64_Sym`). Stores raw `nameBytes` so lookups never panic or alias on
non-UTF-8 string table entries. -/
structure Sym where
  name      : String
  nameBytes : List UInt8
  info      : UInt8
  other     : UInt8
  shndx     : UInt16
  value     : Nat
  size      : Nat
  deriving Repr, BEq, DecidableEq

/-- Symbol binding (`ELF64_ST_BIND`). -/
def Sym.bind (s : Sym) : UInt8 := s.info >>> 4

/-- ELF64 relocation entry with explicit addend (`Elf64_Rela`). -/
structure Rela where
  offset : Nat
  symIdx : UInt32
  rType  : UInt32
  addend : Int64
  deriving Repr, BEq, DecidableEq

/-- Parsed ELF64 binary. `dynsym` and `relas` are sourced authoritatively from `PT_DYNAMIC`. -/
structure File where
  bytes  : ByteArray
  ehdr   : Ehdr
  phdrs  : List Phdr
  shdrs  : List Shdr
  symtab : List Sym
  dynsym : List Sym
  relas  : List Rela

/-- Parse `Elf64_Ehdr` from the first 64 bytes. -/
def parseEhdr (bs : ByteArray) : Except String Ehdr := do
  if bs.size < 64 then
    throw "ELF64 file shorter than 64 bytes"
  let b0 := bs.get! 0; let b1 := bs.get! 1; let b2 := bs.get! 2; let b3 := bs.get! 3
  if b0 != 0x7F || b1 != 0x45 || b2 != 0x4C || b3 != 0x46 then
    throw "invalid ELF magic"
  if bs.get! 4 != 2 then
    throw "not ELFCLASS64"
  if bs.get! 5 != 1 then
    throw "not little-endian ELFDATA2LSB"
  if bs.get! 6 != 1 then
    throw "invalid ELF header version"
  let some eType := readU16LE bs 16 | throw "failed to read e_type"
  let some eMachine := readU16LE bs 18 | throw "failed to read e_machine"
  let some eEntry := readU64LE bs 24 | throw "failed to read e_entry"
  let some ePhoff := readU64LE bs 32 | throw "failed to read e_phoff"
  let some eShoff := readU64LE bs 40 | throw "failed to read e_shoff"
  let some ePhentsize := readU16LE bs 54 | throw "failed to read e_phentsize"
  let some ePhnum := readU16LE bs 56 | throw "failed to read e_phnum"
  let some eShentsize := readU16LE bs 58 | throw "failed to read e_shentsize"
  let some eShnum := readU16LE bs 60 | throw "failed to read e_shnum"
  let some eShstrndx := readU16LE bs 62 | throw "failed to read e_shstrndx"
  pure {
    eType, eMachine, eEntry,
    ePhoff := ePhoff.toNat,
    eShoff := eShoff.toNat,
    ePhentsize := ePhentsize.toNat,
    ePhnum := ePhnum.toNat,
    eShentsize := eShentsize.toNat,
    eShnum := eShnum.toNat,
    eShstrndx := eShstrndx.toNat
  }

/-- Parse `count` consecutive program headers starting at `off + idx * entsize`. -/
def parsePhdrsAux (bs : ByteArray) (off entsize : Nat) : Nat → Nat → List Phdr → Except String (List Phdr)
  | 0, _, acc => pure acc.reverse
  | rem + 1, idx, acc => do
    let base := off + idx * entsize
    let some pType := readU32LE bs base | throw "truncated Phdr p_type"
    let some pFlags := readU32LE bs (base + 4) | throw "truncated Phdr p_flags"
    let some pOffset := readU64LE bs (base + 8) | throw "truncated Phdr p_offset"
    let some pVaddr := readU64LE bs (base + 16) | throw "truncated Phdr p_vaddr"
    let some pFilesz := readU64LE bs (base + 32) | throw "truncated Phdr p_filesz"
    let some pMemsz := readU64LE bs (base + 40) | throw "truncated Phdr p_memsz"
    let ph : Phdr := {
      pType, pFlags,
      pOffset := pOffset.toNat,
      pVaddr := pVaddr.toNat,
      pFilesz := pFilesz.toNat,
      pMemsz := pMemsz.toNat
    }
    parsePhdrsAux bs off entsize rem (idx + 1) (ph :: acc)

/-- Parse `count` consecutive section headers starting at `off + idx * entsize`. -/
def parseShdrsAux (bs : ByteArray) (off entsize : Nat) : Nat → Nat → List Shdr → Except String (List Shdr)
  | 0, _, acc => pure acc.reverse
  | rem + 1, idx, acc => do
    let base := off + idx * entsize
    let some shNameOff := readU32LE bs base | throw "truncated Shdr sh_name"
    let some shType := readU32LE bs (base + 4) | throw "truncated Shdr sh_type"
    let some shFlags := readU64LE bs (base + 8) | throw "truncated Shdr sh_flags"
    let some shAddr := readU64LE bs (base + 16) | throw "truncated Shdr sh_addr"
    let some shOffset := readU64LE bs (base + 24) | throw "truncated Shdr sh_offset"
    let some shSize := readU64LE bs (base + 32) | throw "truncated Shdr sh_size"
    let some shLink := readU32LE bs (base + 40) | throw "truncated Shdr sh_link"
    let some shInfo := readU32LE bs (base + 44) | throw "truncated Shdr sh_info"
    let some shEntsize := readU64LE bs (base + 56) | throw "truncated Shdr sh_entsize"
    let sh : Shdr := {
      shNameOff := shNameOff.toNat,
      shName := "",
      shType, shFlags,
      shAddr := shAddr.toNat,
      shOffset := shOffset.toNat,
      shSize := shSize.toNat,
      shLink := shLink.toNat,
      shInfo := shInfo.toNat,
      shEntsize := shEntsize.toNat
    }
    parseShdrsAux bs off entsize rem (idx + 1) (sh :: acc)

/-- Parse `count` ELF64 symbols from table at file offset `secOff`, using string table `(strOff, strSize)`. -/
def parseSymsAux (bs : ByteArray) (secOff strOff strSize : Nat) :
    Nat → Nat → List Sym → Except String (List Sym)
  | 0, _, acc => pure acc.reverse
  | rem + 1, idx, acc => do
    let base := secOff + idx * 24
    let some nameOff := readU32LE bs base | throw "truncated Sym st_name"
    let some info := readU8 bs (base + 4) | throw "truncated Sym st_info"
    let some other := readU8 bs (base + 5) | throw "truncated Sym st_other"
    let some shndx := readU16LE bs (base + 6) | throw "truncated Sym st_shndx"
    let some value := readU64LE bs (base + 8) | throw "truncated Sym st_value"
    let some size := readU64LE bs (base + 16) | throw "truncated Sym st_size"
    let nameBytes := readCStrBytes bs strOff strSize nameOff.toNat
    let name := match String.fromUTF8? (ByteArray.mk nameBytes.toArray) with
      | some s => s
      | none => ""
    let sym : Sym := {
      name, nameBytes,
      info, other, shndx,
      value := value.toNat,
      size := size.toNat
    }
    parseSymsAux bs secOff strOff strSize rem (idx + 1) (sym :: acc)

/-- Parse `count` dynamic ELF64 symbols from `DT_SYMTAB`, rejecting any `st_name` outside
`[0, strSize)` or lacking a NUL terminator within `DT_STRSZ` (matching glibc/musl, which
read NUL-terminated strings from `DT_STRTAB + st_name` without truncating at `DT_STRSZ`). -/
def parseDynSymsAux (bs : ByteArray) (secOff strOff strSize : Nat) :
    Nat → Nat → List Sym → Except String (List Sym)
  | 0, _, acc => pure acc.reverse
  | rem + 1, idx, acc => do
    let base := secOff + idx * 24
    let some nameOff := readU32LE bs base | throw "truncated Sym st_name"
    let some info := readU8 bs (base + 4) | throw "truncated Sym st_info"
    let some other := readU8 bs (base + 5) | throw "truncated Sym st_other"
    let some shndx := readU16LE bs (base + 6) | throw "truncated Sym st_shndx"
    let some value := readU64LE bs (base + 8) | throw "truncated Sym st_value"
    let some size := readU64LE bs (base + 16) | throw "truncated Sym st_size"
    if nameOff.toNat ≥ strSize then
      throw s!"DT_SYMTAB symbol {idx} st_name {nameOff} >= DT_STRSZ {strSize}"
    let nameBytes := readCStrBytes bs strOff strSize nameOff.toNat
    let termOff := strOff + nameOff.toNat + nameBytes.length
    if !(termOff < strOff + strSize && bs[termOff]? == some 0) then
      throw s!"DT_SYMTAB symbol {idx} name at st_name {nameOff} not NUL-terminated within DT_STRSZ {strSize}"
    let name := match String.fromUTF8? (ByteArray.mk nameBytes.toArray) with
      | some s => s
      | none => ""
    let sym : Sym := {
      name, nameBytes,
      info, other, shndx,
      value := value.toNat,
      size := size.toNat
    }
    parseDynSymsAux bs secOff strOff strSize rem (idx + 1) (sym :: acc)

/-- Parse `count` ELF64 `Rela` entries from file offset `secOff`. -/
def parseRelasAux (bs : ByteArray) (secOff : Nat) :
    Nat → Nat → List Rela → Except String (List Rela)
  | 0, _, acc => pure acc.reverse
  | rem + 1, idx, acc => do
    let base := secOff + idx * 24
    let some rOffset := readU64LE bs base | throw "truncated Rela r_offset"
    let some rInfo := readU64LE bs (base + 8) | throw "truncated Rela r_info"
    let some rAddend := readI64LE bs (base + 16) | throw "truncated Rela r_addend"
    let rela : Rela := {
      offset := rOffset.toNat,
      symIdx := (rInfo >>> 32).toUInt32,
      rType := rInfo.toUInt32,
      addend := rAddend
    }
    parseRelasAux bs secOff rem (idx + 1) (rela :: acc)

/-- Map `[vaddr, vaddr + size)` to its file offset using `PT_LOAD` segments. -/
def vaddrToFileOff (bs : ByteArray) (phdrs : List Phdr) (vaddr size : Nat) : Option Nat :=
  let loads := phdrs.filter (fun p => p.pType == PT_LOAD)
  match loads.find? fun p =>
    decide (p.pVaddr ≤ vaddr) &&
    decide (vaddr + size ≤ p.pVaddr + p.pFilesz) &&
    decide (p.pOffset + (vaddr - p.pVaddr) + size ≤ bs.size)
  with
  | some p => some (p.pOffset + (vaddr - p.pVaddr))
  | none => none

/-- Parse `Elf64_Dyn` `(d_tag, d_val)` pairs from `PT_DYNAMIC`, stopping at `DT_NULL`, which must
lie inside the segment: the loader reads entries up to the first `DT_NULL`, whatever the segment's
size. -/
def parseDynEntriesAux (bs : ByteArray) (base : Nat) :
    Nat → Nat → List (UInt64 × UInt64) → Except String (List (UInt64 × UInt64))
  | 0, _, _ => throw "PT_DYNAMIC has no DT_NULL"
  | rem + 1, idx, acc => do
    let off := base + idx * 16
    let some tag := readU64LE bs off | throw "truncated Elf64_Dyn d_tag"
    let some val := readU64LE bs (off + 8) | throw "truncated Elf64_Dyn d_val"
    if tag == DT_NULL then pure acc.reverse
    else parseDynEntriesAux bs base rem (idx + 1) ((tag, val) :: acc)

/-- Helper: read `rem` 32-bit entries and track the maximum value. -/
def scanU32MaxAux (bs : ByteArray) (off : Nat) : Nat → Nat → Nat → Except String Nat
  | 0, _, acc => pure acc
  | rem + 1, idx, acc => do
    let some v := readU32LE bs (off + idx * 4) | throw "truncated DT_HASH entry"
    scanU32MaxAux bs off rem (idx + 1) (max acc v.toNat)

/-- Determine `.dynsym` entry count from a SysV `DT_HASH` table (`nchain`), verifying that
the full `nbucket + nchain` table lies in `PT_LOAD` and no bucket or chain entry references
a symbol index `>= nchain` (glibc/musl ignore `nchain` during lookup and follow chain indices). -/
def parseSysvHashCount (bs : ByteArray) (phdrs : List Phdr) (hashVa : Nat) : Except String Nat := do
  let some off := vaddrToFileOff bs phdrs hashVa 8
    | throw s!"DT_HASH at {hexNat hashVa} not in any PT_LOAD segment"
  let some nbucket := readU32LE bs off | throw "truncated DT_HASH nbucket"
  let some nchain := readU32LE bs (off + 4) | throw "truncated DT_HASH nchain"
  let totalBytes := (2 + nbucket.toNat + nchain.toNat) * 4
  let some _ := vaddrToFileOff bs phdrs hashVa totalBytes
    | throw s!"DT_HASH table at {hexNat hashVa} (+{totalBytes} bytes) not in any PT_LOAD segment"
  let maxBucket ← scanU32MaxAux bs (off + 8) nbucket.toNat 0 0
  if (nchain.toNat == 0 && maxBucket > 0) || (nchain.toNat > 0 && maxBucket ≥ nchain.toNat) then
    throw s!"DT_HASH bucket index {maxBucket} >= nchain {nchain}"
  let maxChain ← scanU32MaxAux bs (off + 8 + nbucket.toNat * 4) nchain.toNat 0 0
  if (nchain.toNat == 0 && maxChain > 0) || (nchain.toNat > 0 && maxChain ≥ nchain.toNat) then
    throw s!"DT_HASH chain index {maxChain} >= nchain {nchain}"
  pure nchain.toNat

/-- Helper: read `rem` 32-bit bucket entries and track the maximum symbol index. -/
def scanGnuBucketsAux (bs : ByteArray) (off : Nat) : Nat → Nat → Nat → Except String Nat
  | 0, _, acc => pure acc
  | rem + 1, idx, acc => do
    let some b := readU32LE bs (off + idx * 4) | throw "truncated DT_GNU_HASH bucket"
    scanGnuBucketsAux bs off rem (idx + 1) (max acc b.toNat)

/-- Helper: scan a `DT_GNU_HASH` chain forward from `chainOff` until bit 0 is set. -/
def scanGnuChainAux (bs : ByteArray) (chainOff : Nat) : Nat → Nat → Except String Nat
  | 0, _ => throw "unterminated DT_GNU_HASH chain"
  | fuel + 1, symIdx => do
    let some w := readU32LE bs chainOff | throw "truncated DT_GNU_HASH chain entry"
    if (w &&& 1) != 0 then pure (symIdx + 1)
    else scanGnuChainAux bs (chainOff + 4) fuel (symIdx + 1)

/-- Determine `.dynsym` entry count from a `DT_GNU_HASH` table without section headers. -/
def parseGnuHashCount (bs : ByteArray) (phdrs : List Phdr) (gnuHashVa : Nat) : Except String Nat := do
  let some hdrOff := vaddrToFileOff bs phdrs gnuHashVa 16
    | throw s!"DT_GNU_HASH at {hexNat gnuHashVa} not in any PT_LOAD segment"
  let some nbuckets := readU32LE bs hdrOff | throw "truncated DT_GNU_HASH nbuckets"
  let some symoffset := readU32LE bs (hdrOff + 4) | throw "truncated DT_GNU_HASH symoffset"
  let some bloomSize := readU32LE bs (hdrOff + 8) | throw "truncated DT_GNU_HASH bloom_size"
  let bucketsVa := gnuHashVa + 16 + bloomSize.toNat * 8
  let bucketsBytes := nbuckets.toNat * 4
  let some bucketsOff := vaddrToFileOff bs phdrs bucketsVa bucketsBytes
    | throw s!"DT_GNU_HASH buckets at {hexNat bucketsVa} out of PT_LOAD bounds"
  let maxBucket ← scanGnuBucketsAux bs bucketsOff nbuckets.toNat 0 0
  if maxBucket == 0 then
    pure symoffset.toNat
  else
    if maxBucket < symoffset.toNat then
      throw "invalid DT_GNU_HASH: bucket index < symoffset"
    let chainsVa := bucketsVa + bucketsBytes
    let startVa := chainsVa + (maxBucket - symoffset.toNat) * 4
    let loads := phdrs.filter (fun p => p.pType == PT_LOAD)
    match loads.find? fun p =>
      decide (p.pVaddr ≤ startVa) && decide (startVa + 4 ≤ p.pVaddr + p.pFilesz)
    with
    | none => throw s!"DT_GNU_HASH chain at {hexNat startVa} not in any PT_LOAD segment"
    | some seg =>
      let startOff := seg.pOffset + (startVa - seg.pVaddr)
      let maxRemBytes := min (seg.pVaddr + seg.pFilesz - startVa) (bs.size - startOff)
      scanGnuChainAux bs startOff (maxRemBytes / 4) maxBucket

/-- Parse `.dynsym` and all dynamic `Rela` tables authoritatively from `PT_DYNAMIC` (matching Linux
`ld.so`), rejecting `DT_TEXTREL`, `DF_TEXTREL`, `DT_REL`, `DT_RELR`, PLT entries without
`DT_PLTREL = DT_RELA` (glibc skips `DT_JMPREL` without `DT_PLTREL`, musl takes the record size
from it), and a segment that ends before its `DT_NULL` (`parseDynEntriesAux`). -/
def parseDynamic (bs : ByteArray) (ehdr : Ehdr) (phdrs : List Phdr) (shdrs : List Shdr) :
    Except String (List Sym × List Rela) := do
  let dynPhdrs := phdrs.filter (fun p => p.pType == PT_DYNAMIC)
  if dynPhdrs.length > 1 then
    throw "multiple PT_DYNAMIC segments"
  match dynPhdrs with
  | [] =>
    if ehdr.eType == ET_DYN then
      throw "ET_DYN binary missing PT_DYNAMIC segment"
    -- A static ET_EXEC's startup code applies its `IRELATIVE` records, which it finds through
    -- link-time symbols, not program headers: only the section headers can show there are none.
    -- Without them, only the absence of a writable `PT_LOAD` leaves nothing for a record to write.
    if shdrs.isEmpty && phdrs.any (fun p => p.pType == PT_LOAD && (p.pFlags &&& PF_W) != 0) then
      throw "static ET_EXEC without section headers has a writable PT_LOAD segment"
    for sh in shdrs do
      if sh.shType == SHT_REL || sh.shType == SHT_RELR then
        throw s!"unsupported relocation section type {sh.shType} in static ET_EXEC"
      if sh.shType == SHT_RELA && sh.shSize > 0 &&
          ((sh.shFlags &&& SHF_ALLOC) != 0 || sh.shName == ".rela.dyn" || sh.shName == ".rela.plt") then
        throw s!"static ET_EXEC without PT_DYNAMIC has non-empty relocation section {sh.shName}"
    pure ([], [])
  | [dynPh] =>
    if dynPh.pFilesz != dynPh.pMemsz then
      throw "PT_DYNAMIC p_filesz != p_memsz"
    if vaddrToFileOff bs phdrs dynPh.pVaddr dynPh.pFilesz != some dynPh.pOffset then
      throw "PT_DYNAMIC p_offset disagrees with PT_LOAD mapping of p_vaddr"
    if dynPh.pOffset + dynPh.pFilesz > bs.size then
      throw "PT_DYNAMIC extends past EOF"
    if dynPh.pFilesz % 16 != 0 then
      throw "PT_DYNAMIC size not a multiple of 16"
    let entries ← parseDynEntriesAux bs dynPh.pOffset (dynPh.pFilesz / 16) 0 []
    let mut dtSymtab : Option Nat := none
    let mut dtStrtab : Option Nat := none
    let mut dtStrsz  : Option Nat := none
    let mut dtRela   : Option Nat := none
    let mut dtRelasz : Nat := 0
    let mut dtRelacount : Nat := 0
    let mut dtJmprel : Option Nat := none
    let mut dtPltrelsz : Nat := 0
    let mut pltrelRela := false
    let mut dtHash   : Option Nat := none
    let mut dtGnuHash : Option Nat := none
    for (tag, val) in entries do
      if tag == DT_TEXTREL then
        throw "DT_TEXTREL is forbidden"
      else if tag == DT_FLAGS && (val &&& DF_TEXTREL) != 0 then
        throw "DF_TEXTREL in DT_FLAGS is forbidden"
      else if tag == DT_REL || (tag == DT_RELSZ && val != 0) then
        throw "DT_REL relocations are unsupported"
      else if tag == DT_RELR || (tag == DT_RELRSZ && val != 0) then
        throw "DT_RELR packed relocations are unsupported"
      else if tag == DT_PLTREL && val != DT_RELA then
        throw s!"non-RELA DT_PLTREL type {val}"
      else if tag == DT_PLTREL then pltrelRela := true
      else if tag == DT_RELAENT && val != 24 then
        throw s!"unexpected DT_RELAENT {val} (expected 24)"
      else if tag == DT_SYMENT && val != 24 then
        throw s!"unexpected DT_SYMENT {val} (expected 24)"
      else if tag == DT_SYMTAB then dtSymtab := some val.toNat
      else if tag == DT_STRTAB then dtStrtab := some val.toNat
      else if tag == DT_STRSZ then dtStrsz := some val.toNat
      else if tag == DT_RELA then dtRela := some val.toNat
      else if tag == DT_RELASZ then dtRelasz := val.toNat
      else if tag == DT_RELACOUNT then dtRelacount := val.toNat
      else if tag == DT_JMPREL then dtJmprel := some val.toNat
      else if tag == DT_PLTRELSZ then dtPltrelsz := val.toNat
      else if tag == DT_HASH then dtHash := some val.toNat
      else if tag == DT_GNU_HASH then dtGnuHash := some val.toNat
    if dtRelacount * 24 > dtRelasz then
      throw s!"DT_RELACOUNT ({dtRelacount}) exceeds DT_RELASZ ({dtRelasz})"
    -- Parse DT_RELA
    let relaDyn ←
      if dtRelasz == 0 then pure []
      else do
        if dtRelasz % 24 != 0 then
          throw s!"DT_RELASZ ({dtRelasz}) not a multiple of 24"
        let some va := dtRela | throw "DT_RELASZ > 0 without DT_RELA"
        let some off := vaddrToFileOff bs phdrs va dtRelasz
          | throw s!"DT_RELA range [{hexNat va}, +{dtRelasz}) not in any PT_LOAD segment"
        parseRelasAux bs off (dtRelasz / 24) 0 []
    -- Parse DT_JMPREL
    let relaPlt ←
      if dtPltrelsz == 0 then pure []
      else do
        if dtPltrelsz % 24 != 0 then
          throw s!"DT_PLTRELSZ ({dtPltrelsz}) not a multiple of 24"
        if !pltrelRela then
          throw "DT_PLTRELSZ > 0 without DT_PLTREL = DT_RELA"
        let some va := dtJmprel | throw "DT_PLTRELSZ > 0 without DT_JMPREL"
        let some off := vaddrToFileOff bs phdrs va dtPltrelsz
          | throw s!"DT_JMPREL range [{hexNat va}, +{dtPltrelsz}) not in any PT_LOAD segment"
        parseRelasAux bs off (dtPltrelsz / 24) 0 []
    -- Parse DT_SYMTAB directly from PT_DYNAMIC (works even when e_shnum == 0).
    let dynsym ←
      match dtSymtab with
      | none => pure []
      | some symVa => do
        let some strVa := dtStrtab | throw "DT_SYMTAB without DT_STRTAB"
        let some strSz := dtStrsz | throw "DT_SYMTAB without DT_STRSZ"
        let some strOff := vaddrToFileOff bs phdrs strVa strSz
          | throw s!"DT_STRTAB range [{hexNat strVa}, +{strSz}) not in any PT_LOAD segment"
        let mut countOpt : Option Nat := none
        if let some hVa := dtHash then
          let n ← parseSysvHashCount bs phdrs hVa
          countOpt := some (match countOpt with | some m => max m n | none => n)
        if let some gVa := dtGnuHash then
          let n ← parseGnuHashCount bs phdrs gVa
          countOpt := some (match countOpt with | some m => max m n | none => n)
        -- If section headers also contain SHT_DYNSYM, cross-check address and take max count.
        let shDynSyms := shdrs.filter (fun s => s.shType == SHT_DYNSYM)
        for sh in shDynSyms do
          if sh.shAddr != symVa then
            throw s!"SHT_DYNSYM sh_addr {hexNat sh.shAddr} disagrees with DT_SYMTAB {hexNat symVa}"
          if sh.shSize % 24 != 0 then
            throw "SHT_DYNSYM size not a multiple of 24"
          let n := sh.shSize / 24
          countOpt := some (match countOpt with | some m => max m n | none => n)
        let some symCount := countOpt
          | throw "cannot bound DT_SYMTAB: missing DT_HASH, DT_GNU_HASH, and SHT_DYNSYM"
        let some symOff := vaddrToFileOff bs phdrs symVa (symCount * 24)
          | throw s!"DT_SYMTAB range [{hexNat symVa}, +{symCount * 24}) not in any PT_LOAD segment"
        parseDynSymsAux bs symOff strOff strSz symCount 0 []
    pure (dynsym, relaDyn ++ relaPlt)
  | _ => throw "multiple PT_DYNAMIC segments"

/-- Collect optional `.symtab` symbols from section headers (used only as discovery hints). -/
def collectSymtab (bs : ByteArray) (shdrs : List Shdr) : Except String (List Sym) :=
  shdrs.foldlM (fun acc sh => do
    if sh.shType != SHT_SYMTAB then pure acc
    else
      if sh.shOffset + sh.shSize > bs.size then
        throw "symbol section extends past EOF"
      match shdrs[sh.shLink]? with
      | none => throw "symbol section sh_link out of range"
      | some strSec =>
        if strSec.shOffset + strSec.shSize > bs.size then
          throw "string table extends past EOF"
        let syms ← parseSymsAux bs sh.shOffset strSec.shOffset strSec.shSize (sh.shSize / 24) 0 []
        pure (acc ++ syms)) []

/-- The number of bytes that the dynamic loader writes at `r.offset` for relocation `r` on
`machine`, whose dynamic symbols are `dynsym`, or `none` for a type outside the accepted ones:
`*_TLSDESC` writes a 16-byte descriptor, `*_COPY` its symbol's `st_size` bytes, every other
accepted type one 8-byte word. `*_NONE`, which the loader skips and a linker can leave after
discarding a section, writes nothing; one strictly inside a checked range still fails closed. -/
def relaWidth (machine : UInt16) (dynsym : List Sym) (r : Rela) : Option Nat :=
  let copySize := dynsym[r.symIdx.toNat]?.map (·.size)
  if machine == EM_X86_64 then
    if r.rType == R_X86_64_NONE then some 0
    else if r.rType == R_X86_64_TLSDESC then some 16
    else if r.rType == R_X86_64_COPY then copySize
    else if [R_X86_64_64, R_X86_64_GLOB_DAT, R_X86_64_JUMP_SLOT, R_X86_64_RELATIVE, R_X86_64_IRELATIVE,
        R_X86_64_DTPMOD64, R_X86_64_DTPOFF64, R_X86_64_TPOFF64].contains r.rType then some 8
    else none
  else if machine == EM_AARCH64 then
    if r.rType == R_AARCH64_NONE then some 0
    else if r.rType == R_AARCH64_TLSDESC then some 16
    else if r.rType == R_AARCH64_COPY then copySize
    else if [R_AARCH64_ABS64, R_AARCH64_GLOB_DAT, R_AARCH64_JUMP_SLOT, R_AARCH64_RELATIVE,
        R_AARCH64_IRELATIVE, R_AARCH64_TLS_DTPMOD, R_AARCH64_TLS_DTPREL, R_AARCH64_TLS_TPREL].contains r.rType
    then some 8
    else none
  else none

/-- Parse a complete little-endian ELF64 binary (`ET_EXEC` or `ET_DYN`), rejecting a dynamic
relocation whose type has no `relaWidth`. -/
def parse (bs : ByteArray) : Except String File := do
  let ehdr ← parseEhdr bs
  if ehdr.eType != ET_EXEC && ehdr.eType != ET_DYN then
    throw s!"unsupported ELF e_type {ehdr.eType} (expected ET_EXEC or ET_DYN)"
  if ehdr.ePhnum > 0 && ehdr.ePhentsize < 56 then
    throw s!"invalid e_phentsize {ehdr.ePhentsize}"
  if ehdr.ePhoff + ehdr.ePhnum * ehdr.ePhentsize > bs.size then
    throw "program header table extends past EOF"
  let phdrs ← parsePhdrsAux bs ehdr.ePhoff ehdr.ePhentsize ehdr.ePhnum 0 []
  let shdrs ←
    if ehdr.eShnum == 0 then pure []
    else do
      if ehdr.eShentsize < 64 then
        throw s!"invalid e_shentsize {ehdr.eShentsize}"
      if ehdr.eShoff + ehdr.eShnum * ehdr.eShentsize > bs.size then
        throw "section header table extends past EOF"
      let rawShdrs ← parseShdrsAux bs ehdr.eShoff ehdr.eShentsize ehdr.eShnum 0 []
      match rawShdrs[ehdr.eShstrndx]? with
      | none => pure rawShdrs
      | some shstr =>
        pure (rawShdrs.map fun sh =>
          { sh with shName := readCStr bs shstr.shOffset shstr.shSize sh.shNameOff })
  let symtab ← collectSymtab bs shdrs
  let (dynsym, relas) ← parseDynamic bs ehdr phdrs shdrs
  for r in relas do
    if r.symIdx != 0 && r.symIdx.toNat ≥ dynsym.length then
      throw s!"dynamic relocation symbol index {r.symIdx} out of range (dynsym length {dynsym.length})"
    if (relaWidth ehdr.eMachine dynsym r).isNone then
      throw s!"unsupported dynamic relocation type {r.rType} at {hexNat r.offset}"
  pure { bytes := bs, ehdr, phdrs, shdrs, symtab, dynsym, relas }

/-- Minimum Linux page size (`4096` bytes) for `PT_LOAD` and `PT_GNU_RELRO` page checks. -/
abbrev PAGE_SIZE : Nat := 4096

/-- Largest page size of a Linux AArch64 kernel (`65536` bytes): AArch64 kernels run with 4 KiB,
16 KiB or 64 KiB pages, so AArch64 `PT_LOAD` page checks use the largest. -/
abbrev AARCH64_PAGE_SIZE : Nat := 65536

/-- Round `x` down to a multiple of `page`. -/
def pageAlignDown (x : Nat) (page : Nat := PAGE_SIZE) : Nat := (x / page) * page

/-- Round `x` up to a multiple of `page`. -/
def pageAlignUp (x : Nat) (page : Nat := PAGE_SIZE) : Nat := ((x + page - 1) / page) * page

/-- All `PT_LOAD` program headers. -/
def File.loadSegments (f : File) : List Phdr :=
  f.phdrs.filter (fun p => p.pType == PT_LOAD)

/-- The executable (`PF_X`) `PT_LOAD` program headers. -/
def File.execSegments (f : File) : List Phdr :=
  f.loadSegments.filter fun p => (p.pFlags &&& PF_X) != 0

/-- The signed 32-bit little-endian integer at `off`, if `bs` holds its four bytes. -/
def readI32LE (bs : ByteArray) (off : Nat) : Option Int :=
  (readU32LE bs off).map fun w => if w.toNat < 2 ^ 31 then (w.toNat : Int) else (w.toNat : Int) - 2 ^ 32

/-- Check that every `PT_LOAD` segment has valid file/memory bounds, satisfies ELF page congruence
(`p_vaddr % page = p_offset % page`), and distinct `PT_LOAD` segments have pairwise disjoint
`page`-rounded virtual intervals `[alignDown(p_vaddr), alignUp(p_vaddr + p_memsz))`. This prevents
later `PT_LOAD` mappings from overlapping and remapping an earlier verified page in the kernel
loader, on a kernel whose page size divides `page`. -/
def File.loadSegmentsDisjoint (f : File) (page : Nat := PAGE_SIZE) : Bool :=
  let loads := f.loadSegments
  let boundsOk := loads.all fun p =>
    decide (p.pMemsz > 0) &&
    decide (p.pFilesz ≤ p.pMemsz) &&
    decide (p.pOffset + p.pFilesz ≤ f.bytes.size) &&
    decide (p.pVaddr % page == p.pOffset % page) &&
    decide (pageAlignUp (p.pVaddr + p.pMemsz) page < 2 ^ 64)
  let pairOk := (List.range loads.length).all fun i =>
    (List.range loads.length).all fun j =>
      if i == j then true
      else match loads[i]?, loads[j]? with
        | some p1, some p2 =>
          let s1 := pageAlignDown p1.pVaddr page
          let e1 := pageAlignUp (p1.pVaddr + p1.pMemsz) page
          let s2 := pageAlignDown p2.pVaddr page
          let e2 := pageAlignUp (p2.pVaddr + p2.pMemsz) page
          decide (e1 ≤ s2 ∨ e2 ≤ s1)
        | _, _ => true
  boundsOk && pairOk

/-- Find the `PT_LOAD` segment containing `[vaddr, vaddr + size)` inside its file-backed range. -/
def File.findLoadSegment (f : File) (vaddr size : Nat) : Option Phdr :=
  f.loadSegments.find? fun p =>
    decide (p.pVaddr ≤ vaddr) &&
    decide (vaddr + size ≤ p.pVaddr + p.pFilesz) &&
    decide (p.pOffset + (vaddr - p.pVaddr) + size ≤ f.bytes.size)

/-- Extract the exact bytes mapped at `[vaddr, vaddr + size)` from the unique covering `PT_LOAD`. -/
def File.vaddrToSlice (f : File) (vaddr size : Nat) : Option ByteArray :=
  match f.findLoadSegment vaddr size with
  | none => none
  | some p =>
    let fileOff := p.pOffset + (vaddr - p.pVaddr)
    sliceBytes f.bytes fileOff size

/-- Return the segment permission flags (`p_flags`) covering `[vaddr, vaddr + size)`. -/
def File.vaddrFlags (f : File) (vaddr size : Nat) : Option UInt32 :=
  (f.findLoadSegment vaddr size).map (·.pFlags)

/-- Check that `[vaddr, vaddr + size)` lies in an executable, non-writable (`PF_X && !PF_W`) segment. -/
def File.isExecNonWritable (f : File) (vaddr size : Nat) : Bool :=
  match f.vaddrFlags vaddr size with
  | some flags => (flags &&& PF_X) != 0 && (flags &&& PF_W) == 0
  | none => false

/-- Check that `[vaddr, vaddr + size)` lies in a readable, non-writable (`PF_R && !PF_W`) segment. -/
def File.isReadOnly (f : File) (vaddr size : Nat) : Bool :=
  match f.vaddrFlags vaddr size with
  | some flags => (flags &&& PF_R) != 0 && (flags &&& PF_W) == 0
  | none => false

/-- Check that exactly one `PT_GNU_STACK` header is present and does not request an executable
stack. On Linux x86-64, an absent `PT_GNU_STACK` defaults to an executable stack, and multiple
headers are ambiguous across loaders, so both are rejected. -/
def File.hasNonExecStack (f : File) : Bool :=
  match f.phdrs.filter (fun p => p.pType == PT_GNU_STACK) with
  | [p] => (p.pFlags &&& PF_X) == 0
  | _ => false

/-- Check that `[vaddr, vaddr + size)` is fully protected by a unique `PT_GNU_RELRO` segment.
Matches `glibc`/`musl` dynamic loader behavior: requires exactly one `PT_GNU_RELRO` header and
full `page` containment inside `[alignDown(p_vaddr), alignDown(p_vaddr + p_memsz))`, rejecting
duplicate RELRO headers and partial tail pages that remain writable after `mprotect`. -/
def File.inRelro (f : File) (vaddr size : Nat) (page : Nat := PAGE_SIZE) : Bool :=
  match f.phdrs.filter (fun p => p.pType == PT_GNU_RELRO) with
  | [p] =>
    let relroStart := pageAlignDown p.pVaddr page
    let relroEnd := pageAlignDown (p.pVaddr + p.pMemsz) page
    let slotStart := pageAlignDown vaddr page
    let slotEnd := pageAlignUp (vaddr + size) page
    decide (p.pVaddr ≤ vaddr) &&
    decide (vaddr + size ≤ p.pVaddr + p.pMemsz) &&
    decide (relroStart ≤ slotStart) &&
    decide (slotEnd ≤ relroEnd)
  | _ => false

/-- Whether relocation `r`, which writes `relaWidth` bytes at `r.offset`, may write a byte of
`[vaddr, vaddr + size)`. A type without a width touches every range. -/
def File.relaTouches (f : File) (vaddr size : Nat) (r : Rela) : Bool :=
  match relaWidth f.ehdr.eMachine f.dynsym r with
  | some w => !decide (r.offset + w ≤ vaddr ∨ vaddr + size ≤ r.offset)
  | none => true

/-- Check that no dynamic relocation touches `[vaddr, vaddr + size)` (`relaTouches`). -/
def File.noRelasInRange (f : File) (vaddr size : Nat) : Bool :=
  f.relas.all fun r => !f.relaTouches vaddr size r

/-- Check that no defined symbol in `PT_DYNAMIC` `.dynsym` exports `name`. Compares raw UTF-8 bytes
so non-UTF-8 string table entries never panic or alias. -/
def File.notExportedInDynsym (f : File) (name : String) : Bool :=
  let target := name.toUTF8.data.toList
  f.dynsym.all fun s => s.nameBytes != target || s.shndx == SHN_UNDEF

/-- Find a defined symbol by name in `.symtab` (`shndx != 0`, `size > 0`). -/
def File.findSym (f : File) (name : String) : Option Sym :=
  let target := name.toUTF8.data.toList
  f.symtab.find? fun s => s.nameBytes == target && s.shndx != SHN_UNDEF && s.size > 0

/-- Find a defined symbol at a given virtual address `vaddr` in `.symtab` (if any). -/
def File.findSymAt (f : File) (vaddr : Nat) : Option Sym :=
  f.symtab.find? fun s => s.value == vaddr && s.shndx != SHN_UNDEF && s.size > 0

/-- Validate a single `R_X86_64_RELATIVE` relocation entry, or one of type `relativeType` (enforcing
`symIdx == 0` per the psABI and rejecting negative addends). -/
def validateRelativeRela (slotVaddr : Nat) (r : Rela) (relativeType : UInt32 := R_X86_64_RELATIVE) :
    Except String Nat := do
  if r.offset != slotVaddr then
    throw s!"misaligned relocation at GOT slot {hexNat slotVaddr}"
  if r.rType != relativeType then
    throw s!"non-RELATIVE relocation type {r.rType} at GOT slot {hexNat slotVaddr}"
  if r.symIdx != 0 then
    throw s!"non-zero symbol index {r.symIdx} in R_X86_64_RELATIVE at GOT slot {hexNat slotVaddr}"
  if r.addend < 0 then
    throw s!"negative addend {r.addend} in R_X86_64_RELATIVE at GOT slot {hexNat slotVaddr}"
  pure r.addend.toBitVec.toNat

/-- The `PT_DYNAMIC` entries of `f` up to `DT_NULL`, or `none` without a `PT_DYNAMIC` or when they
do not parse. -/
def File.dynEntries (f : File) : Option (List (UInt64 × UInt64)) :=
  match f.phdrs.find? (·.pType == PT_DYNAMIC) with
  | some p =>
    match parseDynEntriesAux f.bytes p.pOffset (p.pFilesz / 16) 0 [] with
    | .ok es => some es
    | .error _ => none
  | none => none

/-- Whether the entry point `e_entry` lies on a `page`-sized page of an executable `PT_LOAD`
segment, where a kernel that starts `f` runs its first instruction. -/
def File.entryExecutable (f : File) (page : Nat := PAGE_SIZE) : Bool :=
  let e := f.ehdr.eEntry.toNat
  f.execSegments.any fun p =>
    decide (pageAlignDown p.pVaddr page ≤ e) && decide (e < pageAlignUp (p.pVaddr + p.pMemsz) page)

/-- Whether `f` may run without a dynamic loader: it has no `PT_INTERP`, and it is an `ET_EXEC`,
its entry point lies on an executable page (`entryExecutable`), or `DT_FLAGS_1` marks it a
position-independent executable (`DF_1_PIE`). The kernel starts such a file at its entry point, and
its own startup code alone can apply `PT_GNU_RELRO`: glibc's does, musl's (`crt1.o`, `rcrt1.o`)
does not, and the file does not show which libc it holds. A shared library that the linkers give
`e_entry = 0` on a read-only first segment faults on its first instruction there, so only a
dynamic loader runs its code. -/
def File.runsWithoutLoader (f : File) (page : Nat := PAGE_SIZE) : Bool :=
  !f.phdrs.any (·.pType == PT_INTERP) &&
    (f.ehdr.eType == ET_EXEC || f.entryExecutable page ||
      match f.dynEntries with
      | some es => es.any fun (tag, val) => tag == DT_FLAGS_1 && (val &&& DF_1_PIE) != 0
      | none => true)

/-- Whether `f` asks the dynamic loader for immediate binding (`DT_BIND_NOW`, `DF_BIND_NOW` in
`DT_FLAGS` or `DF_1_NOW` in `DT_FLAGS_1`). -/
def File.bindsNow (f : File) : Bool :=
  match f.dynEntries with
  | some es => es.any fun (tag, val) =>
    tag == DT_BIND_NOW || (tag == DT_FLAGS && (val &&& DF_BIND_NOW) != 0) ||
      (tag == DT_FLAGS_1 && (val &&& DF_1_NOW) != 0)
  | none => false

/-- The addresses of the 8-byte words that glibc's loader writes with no relocation record when it
binds `f` lazily: `GOT[1]` and `GOT[2]` past `DT_PLTGOT`, and the `DT_TLSDESC_GOT` word. None when
`f` asks for immediate binding (`bindsNow`). -/
def File.lazyBindWords (f : File) : List Nat :=
  if f.bindsNow then []
  else match f.dynEntries with
    | some es => es.foldr (init := []) fun (tag, val) acc =>
      if tag == DT_PLTGOT then (val.toNat + 8) :: (val.toNat + 16) :: acc
      else if tag == DT_TLSDESC_GOT then val.toNat :: acc
      else acc
    | none => []

/-- Resolve an 8-byte GOT slot at `slotVaddr` to the value the loader leaves in it, outside
`PT_DYNAMIC` (which glibc's loader writes with no relocation record, `DT_DEBUG` for one), enforcing
`PT_GNU_RELRO` (with `page`-sized pages) on writable segments, where the slot must not overlap a
word that lazy binding writes (`lazyBindWords`), and `relativeType`-only (`symIdx == 0`,
`addend ≥ 0`) relocations: exactly one on `ET_DYN`, at most one on `ET_EXEC`, whose slot without a
relocation holds its value in the file (never `GLOB_DAT` or `JUMP_SLOT`). In a file that may run
without a dynamic loader (`runsWithoutLoader`), whose startup code may not apply `PT_GNU_RELRO`, the
slot must lie in a segment without `PF_W`, and on `ET_EXEC`, where nothing applies `DT_RELA`, no
relocation may touch it. -/
def File.resolveGotSlot (f : File) (slotVaddr : Nat) (relativeType : UInt32 := R_X86_64_RELATIVE)
    (page : Nat := PAGE_SIZE) : Except String Nat := do
  let some flags := f.vaddrFlags slotVaddr 8
    | throw s!"GOT slot {hexNat slotVaddr} not in any PT_LOAD segment"
  if f.phdrs.any fun p =>
      p.pType == PT_DYNAMIC && !decide (p.pVaddr + p.pMemsz ≤ slotVaddr ∨ slotVaddr + 8 ≤ p.pVaddr) then
    throw s!"GOT slot {hexNat slotVaddr} overlaps PT_DYNAMIC, which the loader writes with no \
      relocation"
  if (flags &&& PF_W) != 0 then
    if f.runsWithoutLoader page then
      throw s!"GOT slot {hexNat slotVaddr} of an executable without PT_INTERP is in a writable \
        PT_LOAD segment"
    if !f.inRelro slotVaddr 8 page then
      throw s!"writable GOT slot {hexNat slotVaddr} is not covered by PT_GNU_RELRO"
    if f.lazyBindWords.any fun w => !decide (w + 8 ≤ slotVaddr ∨ slotVaddr + 8 ≤ w) then
      throw s!"writable GOT slot {hexNat slotVaddr} overlaps GOT[1], GOT[2] or the DT_TLSDESC_GOT \
        word, which lazy binding writes with no relocation"
  let touching := f.relas.filter (f.relaTouches slotVaddr 8)
  if f.ehdr.eType == ET_DYN then
    match touching with
    | [r] => validateRelativeRela slotVaddr r relativeType
    | [] =>
      throw s!"missing R_X86_64_RELATIVE relocation for ET_DYN GOT slot {hexNat slotVaddr}"
    | _ =>
      throw s!"multiple relocations touching GOT slot {hexNat slotVaddr}"
  else
    match touching with
    | [] =>
      let some slice := f.vaddrToSlice slotVaddr 8
        | throw s!"failed to read GOT slot {hexNat slotVaddr}"
      let some val := readU64LE slice 0
        | throw s!"failed to decode GOT slot {hexNat slotVaddr}"
      pure val.toNat
    | [r] =>
      if f.runsWithoutLoader page then
        throw s!"relocation at GOT slot {hexNat slotVaddr} of an executable without PT_INTERP, \
          which nothing applies"
      validateRelativeRela slotVaddr r relativeType
    | _ =>
      throw s!"multiple relocations touching ET_EXEC GOT slot"

end Elf64

end

end NativeRustc.Binary
