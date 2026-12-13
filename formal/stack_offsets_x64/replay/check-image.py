import argparse
import hashlib
import os
from pathlib import Path
import re
import signal
import struct
import subprocess
import tempfile
import time


PAGE_SIZE = 4096
STACK_RESERVATION = 0x10000000
ARENA = (0x20000000, 0x78000000)
STACK_SIZE = 0x10000
READ_ONLY = 4
READ_EXECUTE = 5
READ_WRITE = 6
STUB = (0x4002F0, 0x40051B)
STUB_OFFSET = 0x2F0
STUB_SHA256 = "a383fe100af5c52ec26dbe1efefa26aaef55111e026c76caad752aba6e43324e"
# The other byte ranges that the Lean modules model, and `memcpy` (README.md, "Linked byte ranges"): name, virtual
# address, length, segment flags and SHA-256. Each lies at file offset `address - 0x400000`. `check-digests.py`, in
# the gate, checks that the README's table and the Lean replays give these ranges the same digests. The last two,
# all four words of the case records and the inputs and expected offsets of the cases 0 to 2, are the bytes that
# `StockSmallCaseRunImage` takes in the file (`stockCaseRecordBytes`, `stockSmallCaseBytes`), which
# `replay-image-ranges.sh` compares with these digests in the gate.
LINKED_RANGES = (
    ("body", 0x400120, 452, READ_EXECUTE, "45a6bf85a0084f53d2fbbab4f8696a84677c9c92221ba0ebef0a576751271061"),
    ("case selector", 0x4003BE, 19, READ_EXECUTE, "e647c4082719d228a96739153347a36eef9327362d9622b06e087e55be91418b"),
    ("admission", 0x4003D1, 120, READ_EXECUTE, "91a8347d0d94e2faa16fd54d31962bdb0df82e5932c31883793e4005b113dea4"),
    ("__rust_alloc", 0x400520, 85, READ_EXECUTE, "dc309fbd3373068c31eb9a30a2bebeab4abfa86a03c261c77b4fb642aa9a0fe8"),
    ("allocator divq", 0x400535, 3, READ_EXECUTE, "e302eb3009bf66c7e4c4d1f8a7b84b827ffb281381a44f8e87cacd6f8a2f67a3"),
    ("allocator divl", 0x40053E, 2, READ_EXECUTE, "f58d65f32161f59fadd3b2d2b8e93b22c4b45fe740be54047754ec134a449d5a"),
    ("rust_begin_unwind ud2", 0x400580, 2, READ_EXECUTE, "54468dbf4fa476a33fda462613e3906e78c91c71147953fd83a2a92b2fcc2e32"),
    ("__rust_alloc_zeroed", 0x400590, 72, READ_EXECUTE,
     "fffa51b996e64b84f50506b28cdf1249c5690f6509e5cbb4c6b501f32892f39e"),
    ("memcpy", 0x4005E0, 82, READ_EXECUTE, "9ef211901226fb82c3fc38513cc6f5a8c19233b5dc42c1cd6bd66d094c50e708"),
    ("memset", 0x400640, 94, READ_EXECUTE, "703be714605af6c304f59d9124ceaf62968ccffbc6432ecb0aed07ae2cb812b7"),
    ("capacity_overflow", 0x4006A0, 9, READ_EXECUTE, "7a0d1cdf254f021b81a6392ccfdeac111314abdcacc010589398b642f5955d22"),
    ("slice_index_fail and panic_bounds_check", 0x4006B0, 18, READ_EXECUTE, "24cc60f22e9d1ac85b13d6e6ab1c9db535fbf6cb894bf214664c6e8cbb667e82"),
    ("panic_nounwind_fmt", 0x4006D0, 9, READ_EXECUTE, "18cd367778b8636fc83bf0471b48089a140d23f8e8cf1fc734f1666e15dfa880"),
    ("driftsort_main prefix", 0x4006E0, 100, READ_EXECUTE, "5b06bdd6d443aeda0bf88336b88bb1cbf319589d81de8ab3210ff66d1e946cfa"),
    ("drift::sort prefix", 0x4007D0, 53, READ_EXECUTE, "1ec6375c8805ffb84a81baa579606736381096bd52002ca3a057471cebb94c48"),
    ("sort divq", 0x400802, 3, READ_EXECUTE, "e302eb3009bf66c7e4c4d1f8a7b84b827ffb281381a44f8e87cacd6f8a2f67a3"),
    ("drift::sort", 0x4007D0, 1957, READ_EXECUTE, "4c6e1def672a75555200bd0757487aba8e294cf92ea1fd0b3583eb4c1c79b844"),
    ("stable::quicksort", 0x400F80, 2983, READ_EXECUTE,
     "520822c63d789afbc7b02949622108a7bf889b3a20136c81e4072c35619286a8"),
    ("stack table", 0x4049F8, 784, READ_ONLY, "84962f5710553c748f91612a0835d22b9f446ad95d435efab22cd4eb6cc73037"),
    ("case record words", 0x403000, 352, READ_ONLY, "f06ebfaca872a1ca3e1591c07c0751992322cd0bab7e7301b14e852280e39b9b"),
    ("small case data", 0x403D70, 48, READ_ONLY, "85c2737b2238cbcfae6166e905e26af2fcf9c2096f8cff01b8461f49d082a5a3"),
)
# The first 16 bytes (pointer and length) of each of the 11 case records at 0x403000, concatenated.
CASE_RECORDS = 0x403000
CASE_RECORDS_SHA256 = "4a6d830b92de6037d8444e1a16c094ab907a77d487df90aa63c975edf874e49b"
ALLOC_ZEROED = "_RNvCsGIExRX8pES_7___rustc19___rust_alloc_zeroed"
DRIFT_SORT = "_ZN4core5slice4sort6stable5drift4sort17h0dd302cc2d0979dfE"
QUICKSORT = "_ZN4core5slice4sort6stable9quicksort9quicksort17h64a99b03eded45c6E"
GOT_SITES = (
    (ALLOC_ZEROED, 0x3F, b"\xff\x25", "memset"),
    (DRIFT_SORT, 0x440, b"\xff\x15", "memcpy"),
    (DRIFT_SORT, 0x603, b"\xff\x15", "memcpy"),
    (QUICKSORT, 0x48E, b"\xff\x15", "memcpy"),
    (QUICKSORT, 0x81E, b"\xff\x15", "memcpy"),
)
# The four `call *disp(%rip)` of the sort at their fixed addresses, which all read the GOT slot `0x404d08`. It holds
# the entry of `memcpy`, the start of the pinned `memcpy` range. `check_memcpy_calls` checks this from the bytes, not
# from the symbol addresses that `nm` reports.
DRIFT_SORT_ENTRY = 0x4007D0
QUICKSORT_ENTRY = 0x400F80
MEMCPY_CALLS = tuple(
    {DRIFT_SORT: DRIFT_SORT_ENTRY, QUICKSORT: QUICKSORT_ENTRY}[source] + relative
    for source, relative, _, target in GOT_SITES
    if target == "memcpy"
)
MEMCPY_SLOT = 0x404D08
MEMCPY_ENTRY = next(start for name, start, *_ in LINKED_RANGES if name == "memcpy")
RIP_RELATIVE_FORMS = {b"\xff\x15": "call *disp(%rip)", b"\xff\x25": "jmp *disp(%rip)"}
# Two facts of the stock image about the allocator (`StackOffsetsX64.Allocator`). The tail jump of
# `__rust_alloc_zeroed`, `jmp *disp(%rip)` at its fixed address, reads the GOT slot `0x404d10`, which holds `memset`'s
# entry `0x400640`, the start of the pinned `memset` range: `rustAllocZeroedReachesMemsetOrReturnsNull` takes that
# word as a premise when the block fits. And the file-backed initial word of the bump cursor `NEXT` is `HEAP_START`
# (`src/runtime.rs`): the loaded image's initial cursor, the one that `allocatorPremisesSatisfiable`'s witness uses.
# It meets the run theorems' cursor bounds; those theorems hold for any cursor within them.
ALLOC_ZEROED_ENTRY = 0x400590
MEMSET_JUMP = ALLOC_ZEROED_ENTRY + next(relative for source, relative, *_ in GOT_SITES if source == ALLOC_ZEROED)
MEMSET_SLOT = 0x404D10
MEMSET_ENTRY = next(start for name, start, *_ in LINKED_RANGES if name == "memset")
NEXT = 0x405000
NEXT_SYMBOL = "_ZN7x1entry7runtime4NEXT17h6b462ab609bd49c9E.0"
HEAP_START = 0x20000000
# The result buffer (32 bytes) and the `selected_case` slot (8 bytes) in `.bss`, which `StockSmallCaseRunImage` takes
# as present (`bssRange`): `check_run_image` checks that they lie in the zero-fill part of the writable segment.
RESULT_BSS = (0x405008, 0x405030)
# The sections of the read-execute load segment, which `strict.ld` places, the same in both linkers' images: name,
# type, flags, address, file offset and size. Both are `PROGBITS` and allocated and executable (`AX`).
CODE_SECTIONS = ((".fixture", 1, 6, 0x400120, 0x120, 0x1C4), (".text", 1, 6, 0x4002F0, 0x2F0, 0x1D9C))
SECTION_HEADER = struct.Struct("<IIQQQQIIQQ")
SYMBOL = struct.Struct("<IBBHQQ")
SHF_EXECINSTR = 4
SHT_SYMTAB = 2
SHT_DYNSYM = 11

PROGRAM_HEADER = struct.Struct("<IIQQQQQQ")
ADMISSION_INSTRUCTIONS = (
    (0x4003D1, "48 81 fa 62 00 00 00", None),
    (0x4003D8, "0f 83 23 01 00 00", 0x400501),
    (0x4003DE, "48 8d 05 13 46 00 00", 0x4049F8),
    (0x4003E5, "48 81 3c d0 00 40 00 00", None),
    (0x4003ED, "0f 87 07 01 00 00", 0x4004FA),
    (0x4003F3, "48 8d 3d 0e 4c 00 00", 0x405008),
    (0x4003FA, "49 8b 34 24", None),
    (0x4003FE, "4c 89 25 23 4c 00 00", 0x405028),
    (0x400405, "4c 89 ec", None),
    (0x400408, "48 bb 88 77 66 55 44 33 22 11", None),
    (0x400412, "48 bd 99 88 77 66 55 44 33 22", None),
    (0x40041C, "49 bc aa 99 88 77 66 55 44 33", None),
    (0x400426, "49 bd bb aa 99 88 77 66 55 44", None),
    (0x400430, "49 be cc bb aa 99 88 77 66 55", None),
    (0x40043A, "49 bf dd cc bb aa 99 88 77 66", None),
    (0x400444, "e8 d7 fc ff ff", 0x400120),
)
CASE_ARGUMENTS = (
    (0x403D70, 0),
    (0x403D80, 1),
    (0x403D90, 1),
    (0x403DA0, 4),
    (0x403DE0, 96),
    (0x4043E0, 97),
    (0x4043E0, 98),
    (0x4043E0, 0x200000000000000),
    (0x403160, 94),
    (0x403740, 54),
    (0x403AA0, 45),
)



def load_offset(loads, start, size, expected_flags, description):
    end = start + size
    covering = [
        (flags, offset, vaddr, filesz)
        for flags, offset, vaddr, filesz, _, lo, hi in loads
        if lo < end and start < hi
    ]
    if len(covering) != 1:
        raise ValueError(f"{description} must be covered by one load segment")
    flags, offset, vaddr, filesz = covering[0]
    if flags != expected_flags or not (vaddr <= start < end <= vaddr + filesz):
        raise ValueError(
            f"{description} is outside its expected file-backed load region"
        )
    return offset + start - vaddr


def check_got_targets(data, symbols, loads):
    slots = {}
    for source, relative, opcode, target in GOT_SITES:
        instruction = symbols[source] + relative
        offset = load_offset(loads, instruction, 6, READ_EXECUTE, "GOT instruction")
        actual_opcode, displacement = struct.unpack_from("<2si", data, offset)
        if actual_opcode != opcode:
            raise ValueError(
                f"unexpected RIP-relative GOT instruction at {instruction:#x}"
            )
        slot = instruction + 6 + displacement
        slot_offset = load_offset(loads, slot, 8, READ_ONLY, f"{target} GOT slot")
        target_address = symbols[target]
        load_offset(loads, target_address, 1, READ_EXECUTE, f"private {target} entry")
        if struct.unpack_from("<Q", data, slot_offset)[0] != target_address:
            raise ValueError(
                f"linked {target} GOT slot does not point to its private symbol"
            )
        slot_location = (slot, slot_offset)
        if slots.setdefault(target, slot_location) != slot_location:
            raise ValueError(f"inconsistent GOT slots for {target}")
    return slots


def symbol_address(symbols, name):
    if name not in symbols:
        raise ValueError(f"the image has no symbol {name}")
    return symbols[name]


def check_got_transfer(data, loads, site, opcode, transfer, slot, target, entry):
    """Check, from the bytes, that the six-byte instruction at `site` (`transfer` in the error messages) is `opcode`
    with a 32-bit displacement, that it reads the GOT slot `slot`, and that the read-only load segment maps the word
    `entry` at `slot`, the entry of `target`."""
    instruction = load_offset(loads, site, 6, READ_EXECUTE, transfer)
    actual_opcode, displacement = struct.unpack_from("<2si", data, instruction)
    if actual_opcode != opcode:
        raise ValueError(f"the instruction at {site:#x} is not {RIP_RELATIVE_FORMS[opcode]}")
    if site + 6 + displacement != slot:
        raise ValueError(f"the {transfer} does not read {slot:#x}")
    word = load_offset(loads, slot, 8, READ_ONLY, f"{target} GOT slot")
    if struct.unpack_from("<Q", data, word)[0] != entry:
        raise ValueError(f"the GOT slot {slot:#x} does not hold {entry:#x}")


def check_memcpy_calls(data, symbols, layout):
    """Check, from the bytes, that each of the four calls in `MEMCPY_CALLS` reads the GOT slot `0x404d08`, which
    holds `memcpy`'s entry `0x4005e0`, the start of the pinned `memcpy` range."""
    _, _, loads = layout
    if symbol_address(symbols, DRIFT_SORT) != DRIFT_SORT_ENTRY:
        raise ValueError("drift::sort is not at its fixed address")
    if symbol_address(symbols, QUICKSORT) != QUICKSORT_ENTRY:
        raise ValueError("stable::quicksort is not at its fixed address")
    for site in MEMCPY_CALLS:
        check_got_transfer(data, loads, site, b"\xff\x15", f"GOT call at {site:#x}", MEMCPY_SLOT, "memcpy",
                           MEMCPY_ENTRY)
    if symbol_address(symbols, "memcpy") != MEMCPY_ENTRY:
        raise ValueError("memcpy's symbol is not at 0x4005e0")


def check_memcpy_call_controls(data, symbols, image, layout):
    # The first control moves `memcpy`'s symbol and its GOT word together by one byte, to 0x4005e1: the GOT check of
    # `check_image`, which takes the target from `nm`, accepts that pair, and the check from the bytes must reject it.
    # Each of the others flips one bit of one call's displacement, which moves the slot that the call reads.
    _, _, loads = layout
    slot = load_offset(loads, MEMCPY_SLOT, 8, READ_ONLY, "memcpy GOT slot")
    moved = bytearray(data)
    struct.pack_into("<Q", moved, slot, MEMCPY_ENTRY + 1)
    moved_symbols = dict(symbols, memcpy=MEMCPY_ENTRY + 1)
    check_got_targets(moved, moved_symbols, loads)
    controls = [("memcpy symbol and GOT word, both moved to 0x4005e1", moved, moved_symbols,
                 "the GOT slot 0x404d08 does not hold 0x4005e0")]
    for site in MEMCPY_CALLS:
        changed = bytearray(data)
        changed[load_offset(loads, site, 6, READ_EXECUTE, f"GOT call at {site:#x}") + 2] ^= 1
        controls.append((f"displacement of the call at {site:#x}", changed, symbols,
                         f"the GOT call at {site:#x} does not read 0x404d08"))
    check_memcpy_calls(data, symbols, layout)
    for description, changed, changed_symbols, expected_error in controls:
        try:
            check_memcpy_calls(changed, changed_symbols, layout)
        except ValueError as error:
            if str(error) != expected_error:
                raise RuntimeError(
                    f"unexpected memcpy call control failure in {image} for the {description}"
                ) from error
        else:
            raise RuntimeError(f"memcpy call check accepted a changed {description} in {image}")
        print(f"{image}: rejected the changed {description}: {expected_error}")


def section_headers(data):
    """The section headers of the ELF image `data`, each as its name followed by the other nine fields."""
    shoff = struct.unpack_from("<Q", data, 40)[0]
    size, count, names = struct.unpack_from("<HHH", data, 58)
    if size != SECTION_HEADER.size or not 0 <= names < count or shoff + size * count > len(data):
        raise ValueError("invalid section header table")
    headers = [SECTION_HEADER.unpack_from(data, shoff + size * index) for index in range(count)]
    strings = data[headers[names][4] : headers[names][4] + headers[names][5]]
    return [(strings[name : strings.index(b"\0", name)].decode(), *rest) for name, *rest in headers]


def check_code_sections(data, layout):
    """Check that the executable sections, and the sections that lie in the read-execute load segment, are exactly
    `CODE_SECTIONS`: the disassemblers sweep each section from its start, so another section header could make them
    restart at any address."""
    _, _, loads = layout
    segments = [(vaddr, vaddr + memsz) for flags, _, vaddr, _, memsz, _, _ in loads if flags == READ_EXECUTE]
    sections = tuple(
        (name, kind, flags, address, offset, size)
        for name, kind, flags, address, offset, size, *_ in section_headers(data)
        if flags & SHF_EXECINSTR or any(address < end and start < address + size for start, end in segments)
    )
    if sections != CODE_SECTIONS:
        raise ValueError("the sections of the read-execute segment are not the pinned .fixture and .text")


def instruction_starts(command, image, separator):
    """The instruction starts, as hexadecimal strings in listing order, that `command -d -z --no-show-raw-insn`
    prints for `image`, where `separator` is the character class that follows the colon of an instruction line.
    `-z` makes the tool decode runs of zero bytes instead of skipping them."""
    listing = subprocess.check_output([*command, "-d", "-z", "--no-show-raw-insn", str(image)], text=True)
    return re.findall(rf"^ *([0-9a-f]+):{separator}", listing, re.M)


def agreed_instruction_starts(image, llvm_objdump):
    """The instruction starts that three linear sweeps decode alike in a copy of `image` without symbols: GNU objdump
    in its default (AMD64) mode, GNU objdump with `-M intel64`, and `llvm-objdump`. The disassemblers restart
    decoding at every symbol, so the copy has none, and they differ from processors on some encodings (the Intel 64
    mode decodes `66 0f 8x` as a Jcc with a 32-bit displacement, as Intel processors do, and the others with a 16-bit
    one), so the three must agree. Only the starts are compared, not the operands."""
    with tempfile.TemporaryDirectory() as directory:
        stripped = Path(directory) / "stripped.elf"
        subprocess.run(["objcopy", "--strip-all", str(image), str(stripped)], check=True)
        data = stripped.read_bytes()
        if any(kind in (SHT_SYMTAB, SHT_DYNSYM) for _, kind, *_ in section_headers(data)):
            raise ValueError("the copy without symbols still has a symbol table")
        check_code_sections(data, image_layout(data, STACK_SIZE))
        original = Path(image).read_bytes()
        if any(data[offset : offset + size] != original[offset : offset + size] for *_, offset, size in CODE_SECTIONS):
            raise ValueError("the copy without symbols has other code bytes than the image")
        gnu = instruction_starts(["objdump"], stripped, "\t")
        if (not gnu or gnu != instruction_starts(["objdump", "-M", "intel64"], stripped, "\t")
                or gnu != instruction_starts([llvm_objdump], stripped, "[ \t]")):
            raise ValueError("GNU objdump, GNU objdump -M intel64 and LLVM objdump decode different instruction starts")
    return [int(start, 16) for start in gnu]


def check_memcpy_call_starts(starts):
    """Check that each of the four calls in `MEMCPY_CALLS` is among the instruction starts `starts`."""
    starts = set(starts)
    for site in MEMCPY_CALLS:
        if site not in starts:
            raise ValueError(call_start_error(site))


def check_call_starts(image, layout, llvm_objdump):
    """Check the executable sections of `image` and that a linear sweep of each, without symbols, decodes an
    instruction that starts at each of the four calls in both disassemblers. Return the agreed starts."""
    check_code_sections(Path(image).read_bytes(), layout)
    starts = agreed_instruction_starts(image, llvm_objdump)
    check_memcpy_call_starts(starts)
    return starts


def call_start_error(site):
    """The error of `check_memcpy_call_starts` for the call at `site`."""
    return f"the GOT call at {site:#x} is not among the instruction starts that the three sweeps decode"


def split_text_section(data, site):
    """A copy of `data` with `.text` cut at `site` into two section headers, appended as a new header table."""
    shoff = struct.unpack_from("<Q", data, 40)[0]
    count, names = struct.unpack_from("<HH", data, 60)
    headers = [list(SECTION_HEADER.unpack_from(data, shoff + SECTION_HEADER.size * index)) for index in range(count)]
    text = next(header for (name, *_), header in zip(section_headers(data), headers) if name == ".text")
    cut = site - text[3]
    headers.append([text[0], text[1], text[2], site, text[4] + cut, text[5] - cut, *text[6:]])
    text[5] = cut
    changed = bytearray(data) + bytes(-len(data) % 8)
    struct.pack_into("<Q", changed, 40, len(changed))
    struct.pack_into("<H", changed, 60, len(headers))
    for header in headers:
        changed += SECTION_HEADER.pack(*header)
    return changed


def move_symbol(data, symbol, site):
    """A copy of `data` whose symbol table places `symbol` at `site` in `.text`."""
    sections = section_headers(data)
    text = next(index for index, (name, *_) in enumerate(sections) if name == ".text")
    _, _, _, _, offset, size, link, *_ = next(header for header in sections if header[1] == SHT_SYMTAB)
    strings = sections[link][4]
    changed = bytearray(data)
    for entry in range(offset, offset + size, SYMBOL.size):
        name, info, other, _, _, length = SYMBOL.unpack_from(data, entry)
        if data[strings + name : data.index(b"\0", strings + name)] == symbol.encode():
            SYMBOL.pack_into(changed, entry, name, info, other, text, site, length)
            return changed
    raise RuntimeError(f"the image has no symbol {symbol}")


def check_call_start_controls(data, symbols, image, llvm_objdump):
    # Four controls of the start check alone make the processor decode an instruction that covers a call, while the
    # bytes of the four calls stay, so `check_memcpy_calls` accepts each copy. (Each also changes the pinned bytes of
    # `drift::sort` or `stable::quicksort`, which `check_linked_ranges` rejects on its own.) The first changes the
    # `mov` before the first call into an `sbb` whose immediate covers the call. The next two replace the `mov`
    # before the second call with two `nop` and the first byte of a `mov $imm32,%eax`, which covers the call, and
    # then give the disassemblers a restart at the call: a second section header that starts there, or the unused
    # symbol `input0` moved there. The last puts `66 0f 80 00 00` before the third call: a `jo` with a 16-bit
    # displacement for GNU objdump's AMD64 mode and `llvm-objdump`, and with a 32-bit one, which covers the first
    # bytes of the call, for its Intel 64 mode and Intel processors.
    controls = []
    for address, expected, replacement, extra, description, error in (
        (MEMCPY_CALLS[0] - 3, "48 89 de", "48 81 de", None,
         f"mov at {MEMCPY_CALLS[0] - 3:#x} changed into an sbb that covers the call at {MEMCPY_CALLS[0]:#x}",
         call_start_error(MEMCPY_CALLS[0])),
        (MEMCPY_CALLS[1] - 3, "48 89 df", "90 90 b8", "section",
         f"call at {MEMCPY_CALLS[1]:#x} covered by a mov, with a second .text section header starting at the call",
         "the sections of the read-execute segment are not the pinned .fixture and .text"),
        (MEMCPY_CALLS[1] - 3, "48 89 df", "90 90 b8", "symbol",
         f"call at {MEMCPY_CALLS[1]:#x} covered by a mov, with the symbol input0 moved to the call",
         call_start_error(MEMCPY_CALLS[1])),
        (MEMCPY_CALLS[2] - 6, "4c 89 f7 48 89 de", "90 66 0f 80 00 00", None,
         f"call at {MEMCPY_CALLS[2]:#x} preceded by a jo that Intel processors decode with a 32-bit displacement",
         "GNU objdump, GNU objdump -M intel64 and LLVM objdump decode different instruction starts"),
    ):
        layout = image_layout(data, STACK_SIZE)
        size = len(bytes.fromhex(expected))
        offset = load_offset(layout[2], address, size, READ_EXECUTE, f"instruction at {address:#x}")
        if data[offset : offset + size] != bytes.fromhex(expected):
            raise RuntimeError(f"the bytes at {address:#x} in {image} are not {expected}")
        changed = bytearray(data)
        changed[offset : offset + size] = bytes.fromhex(replacement)
        if extra == "section":
            changed = split_text_section(changed, address + size)
        elif extra == "symbol":
            changed = move_symbol(changed, "input0", address + size)
        check_memcpy_calls(changed, symbols, layout)
        controls.append((changed, description, error))
    with tempfile.TemporaryDirectory() as directory:
        for index, (changed, description, expected_error) in enumerate(controls):
            path = Path(directory) / f"start-control-{index}.elf"
            path.write_bytes(changed)
            try:
                check_call_starts(path, image_layout(bytes(changed), STACK_SIZE), llvm_objdump)
            except ValueError as error:
                if str(error) != expected_error:
                    raise RuntimeError(
                        f"unexpected call start control failure in {image} for the {description}"
                    ) from error
            else:
                raise RuntimeError(f"call start check accepted the {description} in {image}")
            print(f"{image}: rejected the {description}: {expected_error}")


def image_layout(data, stack_size):
    if (len(data) < 64 or data[:6] != b"\x7fELF\x02\x01"
            or struct.unpack_from("<HH", data, 16) != (2, 62)):
        raise ValueError("expected a little-endian x86-64 ET_EXEC image")
    phoff = struct.unpack_from("<Q", data, 32)[0]
    size, count = struct.unpack_from("<HH", data, 54)
    end = phoff + size * count
    if size != PROGRAM_HEADER.size or count == 0 or not 64 <= phoff < end <= len(data):
        raise ValueError("invalid program header table")
    headers = list(PROGRAM_HEADER.iter_unpack(data[phoff:end]))
    stack = (STACK_RESERVATION, STACK_RESERVATION + PAGE_SIZE + stack_size)
    if stack[1] > ARENA[0]:
        raise ValueError("stack and arena overlap")
    stack_flags = []
    loads = []
    for kind, flags, offset, vaddr, _, filesz, memsz, _ in headers:
        if kind == 1:
            if (memsz == 0 or filesz > memsz or offset + filesz > len(data)
                    or vaddr + memsz > 2**64 or (offset - vaddr) % PAGE_SIZE):
                raise ValueError("invalid PT_LOAD range")
            lo = vaddr & -PAGE_SIZE
            hi = (vaddr + memsz + PAGE_SIZE - 1) & -PAGE_SIZE
            for region_start, region_end in (stack, ARENA):
                if lo < region_end and region_start < hi:
                    raise ValueError("load segment overlaps the stack or arena")
            loads.append((flags, offset, vaddr, filesz, memsz, lo, hi))
        if kind == 0x6474E551:
            stack_flags.append(flags)
    if stack_flags != [READ_WRITE]:
        raise ValueError("expected one writable non-executable stack header")
    return phoff, headers, loads


def check_image(data, symbols, expected_table, stack_size, *, layout=None):
    if layout is None:
        layout = image_layout(data, stack_size)
    _, _, loads = layout
    start, end = symbols["stack_table"], symbols["stack_table_end"]
    if end - start != len(expected_table) or len(expected_table) != 8 * symbols["stack_table_len"]:
        raise ValueError("inconsistent stack table length")
    table_offset = load_offset(
        loads, start, end - start, READ_ONLY, "linked stack table"
    )
    if data[table_offset : table_offset + len(expected_table)] != expected_table:
        raise ValueError("linked stack table does not match the Lean-generated bytes")
    return table_offset, check_got_targets(data, symbols, loads)


def check_stub(data, symbols, layout):
    _, _, loads = layout
    if symbols["_start"] != STUB[0] or struct.unpack_from("<Q", data, 24)[0] != STUB[0]:
        raise ValueError("entry point is not the stock stub")
    stub_offset = load_offset(loads, STUB[0], STUB[1] - STUB[0], READ_EXECUTE, "linked stub")
    if stub_offset != STUB_OFFSET:
        raise ValueError("linked stub is not at its stock file offset")
    stub = data[STUB_OFFSET : STUB_OFFSET + STUB[1] - STUB[0]]
    if hashlib.sha256(stub).hexdigest() != STUB_SHA256:
        raise ValueError("linked stub does not match the pinned digest")


def linked_range_failures(data, layout):
    """The digest failures of every linked range and of the case records, each as its error message."""
    _, _, loads = layout
    failures = []
    for name, start, size, flags, digest in LINKED_RANGES:
        offset = load_offset(loads, start, size, flags, f"linked {name}")
        if offset != start - 0x400000:
            raise ValueError(f"linked {name} is not at its stock file offset")
        if hashlib.sha256(data[offset : offset + size]).hexdigest() != digest:
            failures.append(f"linked {name} does not match the pinned digest")
    offset = load_offset(loads, CASE_RECORDS, 32 * 11, READ_ONLY, "linked case records")
    words = b"".join(data[offset + 32 * index : offset + 32 * index + 16] for index in range(11))
    if hashlib.sha256(words).hexdigest() != CASE_RECORDS_SHA256:
        failures.append("linked case records do not match the pinned digest")
    return failures


def check_linked_ranges(data, layout):
    failures = linked_range_failures(data, layout)
    if failures:
        raise ValueError(failures[0])


def check_linked_range_controls(data, image, layout):
    # Each control flips one byte inside the range it names. The ranges may overlap (the allocator divides lie inside
    # "__rust_alloc", "sort divq" inside the "drift::sort prefix"), so a control must make exactly the ranges that
    # contain its byte fail, whatever the order of LINKED_RANGES, and the named range must be one of them.
    # The case records' digest covers the first 16 bytes of each 32-byte record, so a byte of words 2 and 3 fails
    # only "case record words".
    controls = (
        ("body", 0x120 + 0x10),
        ("case selector", 0x3BE + 3),
        ("admission", 0x3D1 + 3),
        ("__rust_alloc", 0x520 + 3),
        ("allocator divq", 0x535 + 2),
        ("allocator divl", 0x53E + 1),
        ("rust_begin_unwind ud2", 0x580 + 1),
        ("__rust_alloc_zeroed", 0x590 + 3),
        ("memcpy", 0x5E0 + 0x20),
        ("memset", 0x690),
        ("capacity_overflow", 0x6A0 + 5),
        ("slice_index_fail and panic_bounds_check", 0x6B9),
        ("panic_nounwind_fmt", 0x6D0 + 5),
        ("driftsort_main prefix", 0x6E0 + 0x5F),
        ("drift::sort prefix", 0x7D0 + 0x11),
        ("sort divq", 0x802),
        ("drift::sort", 0x7D0 + 0x100),
        ("stable::quicksort", 0xF80 + 0x100),
        ("stack table", 0x49F8 + 8 * 95),
        ("case records", 0x3000 + 8),
        ("case record words", 0x3000 + 16),
        ("small case data", 0x3D70 + 32),
    )
    ranges = {name: (start - 0x400000, size) for name, start, size, _, _ in LINKED_RANGES}
    ranges["case records"] = (CASE_RECORDS - 0x400000, 32 * 11)
    if linked_range_failures(data, layout):
        raise RuntimeError(f"linked range controls need an image that passes: {image}")
    for target, offset in controls:
        start, size = ranges[target]
        if not start <= offset < start + size:
            raise RuntimeError(f"linked range control for {target} lies outside it")
        expected = {
            "linked case records do not match the pinned digest"
            if name == "case records"
            else f"linked {name} does not match the pinned digest"
            for name, (lo, length) in ranges.items()
            if lo <= offset < lo + length and (name != "case records" or (offset - lo) % 32 < 16)
        }
        changed = bytearray(data)
        changed[offset] ^= 1
        failures = linked_range_failures(changed, layout)
        if set(failures) != expected or len(failures) != len(expected):
            raise RuntimeError(f"unexpected linked range control failures in {image} for {target}: {failures}")
    print(
        f"{image}: rejected a changed byte in the body, the case selector, the admission bytes, each of the three"
        " divides, __rust_alloc, __rust_alloc_zeroed, memcpy, memset, the four panic ranges, the sort entry"
        " prefixes, drift::sort, stable::quicksort, the stack table, the case records, all four words of the case"
        " records and the small case data"
    )


def check_table_pin_control(data, symbols, expected_table, table_offset, image, layout):
    # The entry for n = 95 set to zero both in the expected table and in the image: the two copies still agree, so
    # `check_image` passes, and only the table's pinned digest must reject the change.
    changed_table = bytearray(expected_table)
    struct.pack_into("<Q", changed_table, 8 * 95, 0)
    changed = bytearray(data)
    changed[table_offset : table_offset + len(changed_table)] = changed_table
    check_image(changed, symbols, bytes(changed_table), STACK_SIZE, layout=layout)
    expected_error = "linked stack table does not match the pinned digest"
    try:
        check_linked_ranges(changed, layout)
    except ValueError as error:
        if str(error) != expected_error:
            raise RuntimeError(f"unexpected stack table pin control failure in {image}") from error
    else:
        raise RuntimeError(f"linked range check accepted a stack table changed in both copies in {image}")
    print(f"{image}: rejected the table entry for n=95 set to zero in both the expected table and the image")


def check_allocator_got_and_cursor(data, symbols, layout):
    """Check, from the bytes, the GOT word that `rustAllocZeroedReachesMemsetOrReturnsNull` takes as a premise and the
    file-backed initial word of `NEXT`."""
    _, _, loads = layout
    if symbol_address(symbols, ALLOC_ZEROED) != ALLOC_ZEROED_ENTRY:
        raise ValueError("__rust_alloc_zeroed is not at its fixed address")
    check_got_transfer(data, loads, MEMSET_JUMP, b"\xff\x25", "GOT jump of __rust_alloc_zeroed", MEMSET_SLOT, "memset",
                       MEMSET_ENTRY)
    if symbol_address(symbols, "memset") != MEMSET_ENTRY:
        raise ValueError("memset's symbol is not at 0x400640")
    if symbol_address(symbols, NEXT_SYMBOL) != NEXT:
        raise ValueError("NEXT is not at 0x405000")
    cursor = load_offset(loads, NEXT, 8, READ_WRITE, "initial NEXT word")
    if struct.unpack_from("<Q", data, cursor)[0] != HEAP_START:
        raise ValueError("the initial NEXT word is not 0x20000000")


def check_allocator_got_and_cursor_controls(data, symbols, image, layout):
    # Each control changes one value and must fail at its own condition: one bit of the GOT word, one bit of the jump
    # displacement, which moves the decoded slot to 0x404d0f, one bit of the initial NEXT word, and the writable
    # segment's file size, cut so that NEXT lies in its zero-fill part.
    phoff, headers, loads = layout
    rw = next(i for i, (kind, flags, _, va, _, _, memsz, _) in enumerate(headers)
              if kind == 1 and flags == READ_WRITE and va <= NEXT < va + memsz)
    controls = (
        ("GOT word", load_offset(loads, MEMSET_SLOT, 8, READ_ONLY, "memset GOT slot"), None,
         "the GOT slot 0x404d10 does not hold 0x400640"),
        ("jump displacement", load_offset(loads, MEMSET_JUMP, 6, READ_EXECUTE, "GOT jump of __rust_alloc_zeroed") + 2,
         None, "the GOT jump of __rust_alloc_zeroed does not read 0x404d10"),
        ("NEXT initializer", load_offset(loads, NEXT, 8, READ_WRITE, "initial NEXT word") + 3, None,
         "the initial NEXT word is not 0x20000000"),
        ("writable segment's file size", phoff + rw * PROGRAM_HEADER.size + 32,
         struct.pack("<Q", NEXT - headers[rw][3]),
         "initial NEXT word is outside its expected file-backed load region"),
    )
    check_allocator_got_and_cursor(data, symbols, layout)
    for description, offset, replacement, expected_error in controls:
        changed = bytearray(data)
        if replacement is None:
            changed[offset] ^= 1
        else:
            changed[offset : offset + len(replacement)] = replacement
        try:
            check_allocator_got_and_cursor(changed, symbols, image_layout(bytes(changed), STACK_SIZE))
        except ValueError as error:
            if str(error) != expected_error:
                raise RuntimeError(
                    f"unexpected allocator GOT or cursor control failure in {image} for the {description}"
                ) from error
        else:
            raise RuntimeError(f"allocator GOT and cursor check accepted a changed {description} in {image}")
        print(f"{image}: rejected the changed {description}: {expected_error}")


def check_run_image(symbols, layout):
    """Check the facts of the stock image that `StockSmallCaseRunImage` takes and that the other checks do not give: the
    symbols `result` and `selected_case` are at the start of `RESULT_BSS` and eight bytes before its end, `RESULT_BSS`
    lies in the zero-fill part of the writable segment, and the GOT slot of `memset` and `NEXT` lie at file offset
    `address - 0x400000`, where `FileRanges.lean` names them. Their words are checked by
    `check_allocator_got_and_cursor`, and the case records' and small case data's bytes by their digests in
    `LINKED_RANGES`, at the file offsets that `linked_range_failures` checks."""
    _, _, loads = layout
    if (symbol_address(symbols, "result"), symbol_address(symbols, "selected_case")) != (RESULT_BSS[0],
                                                                                       RESULT_BSS[1] - 8):
        raise ValueError("result and selected_case are not at 0x405008 and 0x405028")
    if not any(flags == READ_WRITE and vaddr + filesz <= RESULT_BSS[0] and RESULT_BSS[1] <= vaddr + memsz
               for flags, _, vaddr, filesz, memsz, _, _ in loads):
        raise ValueError("the result buffer and selected_case are outside the writable zero-fill range")
    for description, address, flags in (("memset GOT slot", MEMSET_SLOT, READ_ONLY),
                                        ("initial NEXT word", NEXT, READ_WRITE)):
        if load_offset(loads, address, 8, flags, description) != address - 0x400000:
            raise ValueError(f"the {description} is not at file offset {address - 0x400000:#x}")


def check_run_image_controls(data, symbols, image, layout):
    # Each control changes one value and must fail at its own condition: the symbol `result` moved by eight bytes, the
    # writable segment's file size grown so that the result buffer is file-backed, the read-only segment's file offset
    # moved by one page, which moves the GOT slot's file offset but no virtual address, and the writable segment's file
    # offset moved by one page, which moves the file offset of `NEXT` but no virtual address.
    phoff, headers, loads = layout
    rw = next(i for i, (kind, flags, _, va, _, _, memsz, _) in enumerate(headers)
              if kind == 1 and flags == READ_WRITE and va <= RESULT_BSS[0] < va + memsz)
    grown = bytearray(data)
    struct.pack_into("<Q", grown, phoff + rw * PROGRAM_HEADER.size + 32, RESULT_BSS[0] + 8 - headers[rw][3])
    moved_loads = [(flags, offset + PAGE_SIZE if flags == READ_ONLY else offset, *rest)
                   for flags, offset, *rest in loads]
    moved_writable = [(flags, offset + PAGE_SIZE if flags == READ_WRITE else offset, *rest)
                      for flags, offset, *rest in loads]
    controls = (
        ("symbol result", dict(symbols, result=RESULT_BSS[0] + 8), layout,
         "result and selected_case are not at 0x405008 and 0x405028"),
        ("writable segment's file size", symbols, image_layout(bytes(grown), STACK_SIZE),
         "the result buffer and selected_case are outside the writable zero-fill range"),
        ("read-only segment's file offset", symbols, (phoff, headers, moved_loads),
         "the memset GOT slot is not at file offset 0x4d10"),
        ("writable segment's file offset", symbols, (phoff, headers, moved_writable),
         "the initial NEXT word is not at file offset 0x5000"),
    )
    check_run_image(symbols, layout)
    for description, changed_symbols, changed_layout, expected_error in controls:
        try:
            check_run_image(changed_symbols, changed_layout)
        except ValueError as error:
            if str(error) != expected_error:
                raise RuntimeError(f"unexpected run image control failure in {image} for the {description}") from error
        else:
            raise RuntimeError(f"run image check accepted a changed {description} in {image}")
        print(f"{image}: rejected the changed {description}: {expected_error}")


def check_stock_admission(data, table_offset, layout):
    _, headers, loads = layout
    if any(kind in (2, 3) for kind, *_ in headers):
        raise ValueError("expected a stock image without PT_DYNAMIC or PT_INTERP")
    pages = sorted((lo, hi) for *_, lo, hi in loads)
    if any(end > start for (_, end), (start, _) in zip(pages, pages[1:])):
        raise ValueError("overlapping PT_LOAD pages")

    code_start, code_end = 0x4003D1, 0x400449
    code_offset = load_offset(loads, code_start, code_end - code_start, READ_EXECUTE, "admission code")
    for target in (0x400120, 0x4004FA, 0x400501):
        load_offset(loads, target, 1, READ_EXECUTE, "admission control target")
    cursor = code_start
    for pc, encoding, target in ADMISSION_INSTRUCTIONS:
        expected = bytes.fromhex(encoding)
        offset = code_offset + pc - code_start
        actual = data[offset : offset + len(expected)]
        if target is not None:
            displacement = int.from_bytes(actual[-4:], "little", signed=True)
            if pc + len(actual) + displacement != target:
                raise ValueError(f"admission relative target at {pc:#x} differs")
        if pc != cursor or actual != expected:
            raise ValueError(f"admission instruction bytes at {pc:#x} differ")
        cursor += len(expected)
    if cursor != code_end:
        raise ValueError("admission instructions do not cover the checked interval")

    cases_offset = load_offset(loads, 0x403000, 32 * len(CASE_ARGUMENTS), READ_ONLY, "case records")
    for index, expected in enumerate(CASE_ARGUMENTS):
        if struct.unpack_from("<QQ", data, cases_offset + 32 * index) != expected:
            raise ValueError(f"case {index} pointer or length differs")
    referenced_table = load_offset(loads, 0x4049F8, 784, READ_ONLY, "referenced stack table")
    if (code_offset, cases_offset, referenced_table, table_offset) != (0x3D1, 0x3000, 0x49F8, 0x49F8):
        raise ValueError("unexpected stock file offsets")
    if not any(flags == READ_WRITE and vaddr + filesz <= 0x405028 and 0x405030 <= vaddr + memsz
               for flags, _, vaddr, filesz, memsz, _, _ in loads):
        raise ValueError("selected_case is outside the writable zero-fill range")


def check_stock_admission_controls(data, table_offset, image, layout):
    phoff, headers, _ = layout
    rx = next(i for i, (kind, flags, _, va, _, filesz, _, _) in enumerate(headers)
              if kind == 1 and flags == READ_EXECUTE and va <= 0x4003D1 < va + filesz)
    ro = next(i for i, (kind, flags, _, va, _, filesz, _, _) in enumerate(headers)
              if kind == 1 and flags == READ_ONLY and va <= 0x403000 < va + filesz)
    rw = next(i for i, (kind, flags, _, va, _, _, memsz, _) in enumerate(headers)
              if kind == 1 and flags == READ_WRITE and va <= 0x405028 < va + memsz)
    rx_offset = phoff + rx * PROGRAM_HEADER.size
    ro_offset = phoff + ro * PROGRAM_HEADER.size
    rw_offset = phoff + rw * PROGRAM_HEADER.size
    header_end = phoff + len(headers) * PROGRAM_HEADER.size
    controls = (
        (0x3D4, b"\x63", "admission instruction bytes at 0x4003d1 differ"),
        (0x3DA, b"\x22", "admission relative target at 0x4003d8 differs"),
        (rx_offset + 4, struct.pack("<I", 7), "admission code is outside its expected file-backed load region"),
        (rx_offset + 32, struct.pack("<Q", 0x400448 - headers[rx][3]),
         "admission code is outside its expected file-backed load region"),
        (ro_offset + 16, struct.pack("<Q", 0x400000), "overlapping PT_LOAD pages"),
        (0x3000, b"\x71", "case 0 pointer or length differs"),
        (rw_offset + 40, struct.pack("<Q", 0x405028 - headers[rw][3]),
         "selected_case is outside the writable zero-fill range"),
    )
    for offset, replacement, expected_error in controls:
        changed = data[:offset] + replacement + data[offset + len(replacement) :]
        try:
            changed_layout = image_layout(changed, STACK_SIZE) if offset < header_end else layout
            check_stock_admission(changed, table_offset, changed_layout)
        except ValueError as error:
            if str(error) != expected_error:
                raise RuntimeError(f"unexpected stock admission control failure in {image}") from error
        else:
            raise RuntimeError(f"stock admission check accepted a mutation in {image}: {expected_error}")
    print(f"{image}: rejected all {len(controls)} stock admission mutations")


def check_stub_controls(data, symbols, image, layout):
    phoff, headers, _ = layout
    rx = next(i for i, (kind, flags, _, va, _, filesz, _, _) in enumerate(headers)
              if kind == 1 and flags == READ_EXECUTE and va <= STUB[0] < va + filesz)
    rx_offset = phoff + rx * PROGRAM_HEADER.size
    rx_vaddr, rx_memsz = headers[rx][3], headers[rx][6]
    header_end = phoff + len(headers) * PROGRAM_HEADER.size
    controls = (
        (STUB_OFFSET + 0x15, bytes([data[STUB_OFFSET + 0x15] ^ 1]),
         "linked stub does not match the pinned digest"),
        (rx_offset + 40, struct.pack("<Q", rx_memsz - 1), "invalid PT_LOAD range"),
        (rx_offset + 32, struct.pack("<QQ", STUB[1] - 1 - rx_vaddr, STUB[1] - 1 - rx_vaddr),
         "linked stub is outside its expected file-backed load region"),
    )
    for offset, replacement, expected_error in controls:
        changed = data[:offset] + replacement + data[offset + len(replacement) :]
        try:
            changed_layout = image_layout(changed, STACK_SIZE) if offset < header_end else layout
            check_stub(changed, symbols, changed_layout)
        except ValueError as error:
            if str(error) != expected_error:
                raise RuntimeError(f"unexpected stub control failure in {image}") from error
        else:
            raise RuntimeError(f"stub check accepted a mutation in {image}: {expected_error}")
    print(f"{image}: rejected the changed stub byte at file offset 0x305, the shortened p_memsz, and the segment ending inside the stub")


def check_live_guard(image):
    with subprocess.Popen([f"./{image}", "4"]) as child:
        try:
            deadline = time.monotonic() + 5
            while time.monotonic() < deadline:
                pid, status = os.waitpid(child.pid, os.WUNTRACED | os.WNOHANG)
                if pid == 0:
                    time.sleep(0.01)
                    continue
                if not os.WIFSTOPPED(status):
                    child.returncode = os.waitstatus_to_exitcode(status)
                    raise RuntimeError("Mapping probe exited before stopping")
                break
            else:
                raise TimeoutError("Mapping probe did not stop after mprotect")

            lines = Path(f"/proc/{child.pid}/maps").read_text().splitlines()
            ranges = dict(line.split(maxsplit=2)[:2] for line in lines)
            assert ranges["10000000-10001000"] == "---p"
            assert ranges["10001000-10011000"] == "rw-p"
            child.send_signal(signal.SIGCONT)
            assert child.wait(timeout=5) == 0
        finally:
            if child.poll() is None:
                child.kill()
    print(f"{image}: live guard mapping is ---p, usable stack is rw-p")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--stock-admission", action="store_true")
    parser.add_argument("--llvm-objdump", required=True)
    parser.add_argument("table")
    parser.add_argument("image")
    parser.add_argument("small_image")
    parser.add_argument("inspect_image")
    arguments = parser.parse_args()
    stock_admission, image = arguments.stock_admission, arguments.image
    small_image, inspect_image = arguments.small_image, arguments.inspect_image
    expected = Path(arguments.table).read_bytes()
    for name, stack_size in (
        (image, STACK_SIZE),
        (small_image, PAGE_SIZE),
        (inspect_image, STACK_SIZE),
    ):
        data = Path(name).read_bytes()
        symbols = {}
        for line in subprocess.check_output(["nm", "-n", name], text=True).splitlines():
            value, _, symbol = line.split()
            symbols[symbol] = int(value, 16)
        layout = image_layout(data, stack_size)
        table_offset, slots = check_image(data, symbols, expected, stack_size, layout=layout)
        if stock_admission and name == image:
            check_stock_admission(data, table_offset, layout)
            print(f"{name}: checked stock admission bytes, targets, case arguments, and zero-fill")
            check_stock_admission_controls(data, table_offset, name, layout)
        if name == image:
            check_stub(data, symbols, layout)
            print(f"{name}: executable load segment maps file offset 0x2f0 at _start, stub matches pinned digest")
            check_stub_controls(data, symbols, name, layout)
            check_linked_ranges(data, layout)
            print(
                f"{name}: body, case selector, admission bytes, divides, allocator functions, memcpy, panic ranges,"
                " sort entry prefixes, drift::sort, stable::quicksort, stack table, case records, all four words of the"
                " case records and small case data match their pinned digests"
            )
            check_linked_range_controls(data, name, layout)
            check_table_pin_control(data, symbols, expected, table_offset, name, layout)
            check_memcpy_calls(data, symbols, layout)
            print(
                f"{name}: the four call *disp(%rip) of the sort read the GOT slot 0x404d08, which holds memcpy's entry"
                " 0x4005e0"
            )
            check_memcpy_call_controls(data, symbols, name, layout)
            check_allocator_got_and_cursor(data, symbols, layout)
            print(
                f"{name}: the jmp *disp(%rip) at 0x4005cf reads the GOT slot 0x404d10, which holds memset's entry"
                " 0x400640, and the file-backed initial NEXT word at 0x405000 is 0x20000000"
            )
            check_allocator_got_and_cursor_controls(data, symbols, name, layout)
            check_run_image(symbols, layout)
            print(
                f"{name}: result and selected_case lie in the zero-fill part of the writable segment at"
                " [0x405008, 0x405030), and the GOT slot of memset and NEXT at file offsets 0x4d10 and 0x5000"
            )
            check_run_image_controls(data, symbols, name, layout)
            starts = check_call_starts(name, layout, arguments.llvm_objdump)
            print(f"{name}: the only executable sections are the pinned .fixture and .text")
            print(
                f"{name}: GNU objdump, GNU objdump -M intel64 and LLVM objdump decode the same {len(starts)} instruction"
                " starts"
            )
            print(f"{name}: the four GOT calls at {', '.join(f'{site:#x}' for site in MEMCPY_CALLS)} are among them")
            check_call_start_controls(data, symbols, name, arguments.llvm_objdump)
        phoff, headers, _ = layout
        header_end = phoff + len(headers) * PROGRAM_HEADER.size
        mutations = [
            (
                table_offset + 94 * 8,
                "linked table entry for n=94",
                "linked stack table does not match the Lean-generated bytes",
            )
        ]
        for target, (_, offset) in slots.items():
            mutations.append(
                (
                    offset,
                    f"{target} GOT pointer",
                    f"linked {target} GOT slot does not point to its private symbol",
                )
            )
        for offset, description, message in mutations:
            changed = bytearray(data)
            changed[offset] ^= 1
            try:
                changed_layout = layout if offset >= header_end else None
                check_image(changed, symbols, expected, stack_size, layout=changed_layout)
            except ValueError as error:
                if str(error) != message:
                    raise
            else:
                raise RuntimeError(f"Checker accepted the mutated {description}")
            print(f"{name}: rejected changed {description}")
        print(
            f"{name}: read-only table matches Lean output, stack and arena are disjoint from ELF pages"
        )
        print(
            f"{name}: five RIP-relative GOT transfers resolve to private memset and memcpy"
        )
    check_live_guard(inspect_image)


if __name__ == "__main__":
    main()
