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
# the gate, checks that the README's table and the Lean replays give these ranges the same digests.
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
    ("stack table", 0x4049F8, 784, READ_ONLY, "84962f5710553c748f91612a0835d22b9f446ad95d435efab22cd4eb6cc73037"),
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
# The instruction before the first call, `mov %rbx,%rsi` (`48 89 de`). The start control changes its opcode byte to
# `0x81`, which makes it `sbb $imm32,%rsi`: its four-byte immediate covers the first four bytes of the call.
MEMCPY_START_CONTROL = (MEMCPY_CALLS[0] - 3, bytes.fromhex("48 89 de"), 1, 0x81)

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


def instruction_starts(tool, image, separator):
    """The instruction starts, as hexadecimal strings in listing order, that `tool -d --no-show-raw-insn` prints for
    `image`, where `separator` is the character class that follows the colon of an instruction line."""
    listing = subprocess.check_output([tool, "-d", "--no-show-raw-insn", str(image)], text=True)
    return re.findall(rf"^ *([0-9a-f]+):{separator}", listing, re.M)


def agreed_instruction_starts(image, llvm_objdump):
    """The instruction starts of `image` in every executable section, which GNU objdump and `llvm-objdump` must
    decode alike. Only the starts are compared, not the operands."""
    gnu = instruction_starts("objdump", image, "\t")
    if not gnu or gnu != instruction_starts(llvm_objdump, image, "[ \t]"):
        raise ValueError("GNU and LLVM objdump decode different instruction starts")
    return [int(start, 16) for start in gnu]


def check_memcpy_call_starts(starts):
    """Check that each of the four calls in `MEMCPY_CALLS` starts an instruction in the agreed disassembly `starts`,
    so that the six bytes that `check_memcpy_calls` reads there are the call that runs."""
    starts = set(starts)
    for site in MEMCPY_CALLS:
        if site not in starts:
            raise ValueError(
                f"the GOT call at {site:#x} is not among the instruction starts that GNU and LLVM objdump decode"
            )


def check_memcpy_call_start_control(data, symbols, image, layout, llvm_objdump):
    # The control changes the opcode of the `mov` before the first call so that its immediate covers the call. The
    # bytes of the four calls stay, so `check_memcpy_calls` accepts the copy, and both disassemblers still decode the
    # same starts. Only the check that each call starts an instruction must reject it.
    _, _, loads = layout
    address, expected, index, replacement = MEMCPY_START_CONTROL
    offset = load_offset(loads, address, len(expected), READ_EXECUTE, "instruction before the first GOT call")
    if data[offset : offset + len(expected)] != expected:
        raise RuntimeError(f"the instruction at {address:#x} in {image} is not the expected mov %rbx,%rsi")
    changed = bytearray(data)
    changed[offset + index] = replacement
    check_memcpy_calls(changed, symbols, layout)
    expected_error = (
        f"the GOT call at {MEMCPY_CALLS[0]:#x} is not among the instruction starts that GNU and LLVM objdump decode"
    )
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "start-control.elf"
        path.write_bytes(changed)
        try:
            check_memcpy_call_starts(agreed_instruction_starts(path, llvm_objdump))
        except ValueError as error:
            if str(error) != expected_error:
                raise RuntimeError(f"unexpected GOT call start control failure in {image}") from error
        else:
            raise RuntimeError(f"GOT call start check accepted a mov whose immediate covers a call in {image}")
    print(
        f"{image}: rejected the byte at {address + index:#x} changed to {replacement:#x}, which makes the mov at"
        f" {address:#x} cover the call at {MEMCPY_CALLS[0]:#x}: {expected_error}"
    )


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
        ("stack table", 0x49F8 + 8 * 95),
        ("case records", 0x3000 + 8),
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
            if lo <= offset < lo + length
        }
        changed = bytearray(data)
        changed[offset] ^= 1
        failures = linked_range_failures(changed, layout)
        if set(failures) != expected or len(failures) != len(expected):
            raise RuntimeError(f"unexpected linked range control failures in {image} for {target}: {failures}")
    print(
        f"{image}: rejected a changed byte in the body, the case selector, the admission bytes, each of the three"
        " divides, __rust_alloc, __rust_alloc_zeroed, memcpy, memset, the four panic ranges, the sort entry"
        " prefixes, the stack table and the case records"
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
                " sort entry prefixes, stack table and case records match their pinned digests"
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
            starts = agreed_instruction_starts(name, arguments.llvm_objdump)
            print(f"{name}: GNU and LLVM objdump decode the same {len(starts)} instruction starts")
            check_memcpy_call_starts(starts)
            print(f"{name}: the four GOT calls at {', '.join(f'{site:#x}' for site in MEMCPY_CALLS)} are among them")
            check_memcpy_call_start_control(data, symbols, name, layout, arguments.llvm_objdump)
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
