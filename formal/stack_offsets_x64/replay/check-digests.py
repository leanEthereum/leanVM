"""Check that the three copies of the linked ranges' digests agree, and that the check rejects a mismatch.

`check-image.py` pins each linked range by its address, length and SHA-256 (`STUB_SHA256`, `LINKED_RANGES`) and
checks those digests in the linked images, outside the gate. The encoding replays (`cli/*EncodingReplay.lean`)
compare the reassembled Lean rows with the same ranges, by digest or by the linked bytes themselves, and the
README's table "Linked byte ranges" (`replay/README.md`) lists them. This script, which the gate runs, checks that:

- the README's table lists exactly the ranges that `check-image.py` pins, with the same address, length, file
  offset and digest, where the stub's file offset is `check-image.py`'s `STUB_OFFSET` and that of every other range
  is its address minus `0x400000`, and the README states the digest of the case records that `check-image.py` pins;
- by a text check of `EntrySetup.lean` and `StubFileBinding.lean`, the files whose statements read the stub's bytes
  from a file, with their comments removed (`stub_offset_failures`): every `drop` has a number literal argument,
  in any base and parentheses, or is one of the listed forms that read no file at a fixed offset; each literal
  `drop` drops `STUB_OFFSET`, the stub's end `STUB_OFFSET + 555`, or the offset of another range these files read,
  and the `take` right after it has a number literal argument, that range's length; each file reads the stub at
  `STUB_OFFSET` at least once; and the witness's file in `EntrySetup.lean` holds `stockStubBytes` at
  `[STUB_OFFSET, STUB_OFFSET + 555)`;
- every range that a Lean replay compares (`LEAN_REPLAYED`) appears there with the address, length and digest that
  `check-image.py` pins, where a replay that holds the linked bytes counts with the SHA-256 of those bytes, and
  every digest literal of the Lean replays belongs to one of them.

It then runs controls that each change one copy of one digest, address, byte or file offset in memory, and each
must fail.
"""
import hashlib
from pathlib import Path
import re
import sys


FIXTURE = Path(__file__).resolve().parent.parent
# The pinned ranges that no Lean replay compares: `memcpy` and the whole of `drift::sort` and `stable::quicksort`,
# which hold its four GOT calls and which no Lean module models (`check-image.py` checks them by digest only), the
# stack table, whose digest `replay-stack-table.sh` compares with the output of `lake exe stack-table`, and the case
# record words and the small case data, whose digests `replay-image-ranges.sh` compares with the output of
# `lake exe image-ranges`.
NOT_REPLAYED = {"memcpy", "drift::sort", "stable::quicksort", "stack table", "case record words", "small case data"}
SOURCES = {
    "check-image.py": "replay/check-image.py",
    "README.md": "replay/README.md",
    "admission": "cli/AdmissionEncodingReplay.lean",
    "admission rows": "StackOffsetsX64/AdmissionImage.lean",
    "entry setup": "StackOffsetsX64/EntrySetup.lean",
    "stub binding": "StackOffsetsX64/StubFileBinding.lean",
    "body": "cli/BodyEncodingReplay.lean",
    "div": "cli/DivEncodingReplay.lean",
    "panic": "cli/PanicEncodingReplay.lean",
    "sort entry": "cli/SortEntryEncodingReplay.lean",
    "allocator": "cli/AllocatorEncodingReplay.lean",
}
HEX = r"0x[0-9a-f]+"
# A Lean natural number literal: hexadecimal, binary, octal or decimal, with optional `_` separators.
LEAN_NAT = r"(?:0[xX][0-9a-fA-F_]+|0[bB][01_]+|0[oO][0-7_]+|[0-9][0-9_]*)"
DIGEST = r"[0-9a-f]{64}"
BYTES = r"\[((?:0x[0-9a-f]{2}(?:, )?)+)\]"


def sha256(data):
    return hashlib.sha256(bytes(data)).hexdigest()


def byte_list(text):
    return [int(byte, 16) for byte in text.split(", ")]


def pinned_ranges(source):
    """The ranges that `check-image.py` pins, by name: address, length and digest, the case records' digest and the
    stub's file offset."""
    namespace = {"__name__": "check_image"}
    exec(compile(source, "check-image.py", "exec"), namespace)
    ranges = {"stub": (namespace["STUB"][0], namespace["STUB"][1] - namespace["STUB"][0], namespace["STUB_SHA256"])}
    for name, start, size, _, digest in namespace["LINKED_RANGES"]:
        if name in ranges:
            raise ValueError(f"check-image.py pins {name} twice")
        ranges[name] = (start, size, digest)
    return ranges, namespace["CASE_RECORDS_SHA256"], namespace["STUB_OFFSET"]


def lean_nat(literal):
    """The value of the Lean natural number literal `literal`."""
    digits = literal.replace("_", "")
    bases = {"x": 16, "b": 2, "o": 8}
    if len(digits) > 2 and digits[0] == "0" and digits[1].lower() in bases:
        return int(digits[2:], bases[digits[1].lower()])
    return int(digits, 10)


def lean_code(source):
    """`source` without its comments: line comments and nested block comments, docstrings included. Each block comment
    becomes one space, so that it still separates the tokens around it."""
    code = []
    depth = 0
    index = 0
    while index < len(source):
        if source.startswith("/-", index):
            if depth == 0:
                code.append(" ")
            depth += 1
            index += 2
        elif depth and source.startswith("-/", index):
            depth -= 1
            index += 2
        elif depth:
            index += 1
        elif source.startswith("--", index):
            end = source.find("\n", index)
            index = len(source) if end < 0 else end
        elif source[index] == '"':
            end = index + 1
            while end < len(source) and source[end] != '"':
                end += 2 if source[end] == "\\" else 1
            code.append(source[index : end + 1])
            index = end + 1
        else:
            code.append(source[index])
            index += 1
    return "".join(code)


def literal_argument(code, index):
    """The value of the natural number literal at `code[index:]`, possibly in parentheses and after spaces, and the
    index after it and its closing parentheses; `None` if the argument there is not such a literal."""
    match = re.compile(rf"\s*((?:\(\s*)*)({LEAN_NAT})\b").match(code, index)
    if match is None:
        return None
    closing = re.compile(r"(?:\s*\)){%d}" % match[1].count("(")).match(code, match.end())
    if closing is None:
        return None
    return lean_nat(match[2]), closing.end()


# The `drop`s of `EntrySetup.lean` and `StubFileBinding.lean` whose argument is not a number literal, by their exact
# text and their number of occurrences in each file: none of them reads a file at a fixed offset.
NON_LITERAL_DROPS = {
    "entry setup": {"BitVec.drop]": 3, "l.drop k =": 1, ").drop (k - 0x51b)": 1},
    "stub binding": {},
}


def stub_offset_failures(sources, pinned, stub_offset):
    """A text check of `EntrySetup.lean` and `StubFileBinding.lean` with their comments removed. Every `drop` must
    have a number literal argument (in any base, possibly in parentheses) or be one of the file's `NON_LITERAL_DROPS`,
    which must occur exactly as many times as listed, and every
    `take` right after a literal `drop` must have a number literal argument. Each literal `drop` must be at an offset
    that this check places, with the length of the range there: `STUB_OFFSET` (555 bytes, the stub), its end
    `STUB_OFFSET + 555` (with no take), the file offsets of the stack table (784 bytes) and of the admission bytes
    (120 bytes), and the admission bytes' offset in the stub (120 bytes). It does not evaluate Lean: a `drop` or
    `take` spelled without those words, such as through a definition, is not seen."""
    stub_start, stub_size, _ = pinned["stub"]
    table_start, table_size, _ = pinned["stack table"]
    admission_start, admission_size, _ = pinned["admission"]
    sizes = {stub_offset: stub_size, stub_offset + stub_size: None, table_start - 0x400000: table_size,
             admission_start - 0x400000: admission_size, admission_start - stub_start: admission_size}
    failures = []
    for key in ("entry setup", "stub binding"):
        code = lean_code(sources[key])
        stub_reads = 0
        allowed = dict.fromkeys(NON_LITERAL_DROPS[key], 0)
        for drop in re.finditer(r"\bdrop\b", code):
            argument = literal_argument(code, drop.end())
            if argument is None:
                entry = next((entry for entry in allowed
                              if code[drop.start() - entry.index("drop") :].startswith(entry)), None)
                if entry is None:
                    text = code[drop.start() : drop.end() + 20].split("\n", 1)[0]
                    failures.append(f"{SOURCES[key]} drops a count that is not a number literal: {text}")
                else:
                    allowed[entry] += 1
                continue
            offset, after = argument
            take = re.compile(r"(?:\s*\))*\s*\.take\b").match(code, after)
            if offset not in sizes:
                failures.append(f"{SOURCES[key]} reads a file from offset {offset:#x}, which check-digests.py does not"
                                f" place; STUB_OFFSET is {stub_offset:#x}")
            elif take is None:
                if sizes[offset] is not None:
                    failures.append(f"{SOURCES[key]} reads a file from offset {offset:#x} with no take")
            elif sizes[offset] is None:
                failures.append(f"{SOURCES[key]} takes bytes from offset {offset:#x}, the end of the stub")
            else:
                count = literal_argument(code, take.end())
                if count is None:
                    failures.append(f"{SOURCES[key]} takes a count that is not a number literal from offset"
                                    f" {offset:#x}")
                elif count[0] != sizes[offset]:
                    failures.append(f"{SOURCES[key]} takes {count[0]} bytes from offset {offset:#x}, not"
                                    f" {sizes[offset]}")
                stub_reads += offset == stub_offset
        if not stub_reads:
            failures.append(f"{SOURCES[key]} reads the stub's bytes from no file offset")
        for entry, count in allowed.items():
            if count != NON_LITERAL_DROPS[key][entry]:
                failures.append(f"{SOURCES[key]} has {count} drops of the form `{entry}`, not"
                                f" {NON_LITERAL_DROPS[key][entry]}")
    splices = re.findall(rf"\.take\s+({LEAN_NAT})\s*\+\+\s*stockStubBytes\s*\+\+\s*[\w.']+\.drop\s+({LEAN_NAT})\b",
                         lean_code(sources["entry setup"]))
    if not splices:
        failures.append(f"{SOURCES['entry setup']} splices stockStubBytes into no file")
    for start, end in splices:
        if (lean_nat(start), lean_nat(end)) != (stub_offset, stub_offset + stub_size):
            failures.append(f"{SOURCES['entry setup']} splices stockStubBytes into a file at [{lean_nat(start):#x},"
                            f" {lean_nat(end):#x}), while check-image.py's STUB_OFFSET is {stub_offset:#x}")
    return list(dict.fromkeys(failures))


def readme_ranges(source):
    """The rows of the README's table "Linked byte ranges": address, end, file offset, length and digest."""
    section = source.split("\n## Linked byte ranges\n", 1)[1].split("\n## ", 1)[0]
    rows = []
    for line in section.splitlines():
        if not line.startswith("| `["):
            continue
        match = re.match(rf"\| `\[({HEX}), ({HEX})\)`, [^|]*\| `({HEX})` \| (\d+) \| `({DIGEST})` \|", line)
        if match is None:
            raise ValueError(f"README.md: unexpected row of the linked-range table: {line}")
        start, end, offset = (int(match[i], 16) for i in (1, 2, 3))
        rows.append((start, end, offset, int(match[4]), match[5]))
    return rows, section


def lean_ranges(sources):
    """The ranges that the Lean replays compare, each as (address, length, digest, file), and the digest literals
    that none of them accounts for."""
    ranges = []
    literals = {}
    for key in ("admission", "body", "div", "panic", "sort entry", "allocator"):
        literals[key] = re.findall(rf'"({DIGEST})"', sources[key])

    def add(key, start, size, digest):
        ranges.append((start, size, digest, SOURCES[key]))
        if digest in literals[key]:
            literals[key].remove(digest)

    stub = re.search(rf'assembleRows directory rows \[\] ({HEX}) ({HEX})\n\s+let assembled ← assemble rows\n'
                     rf'\s+let expected := "({DIGEST})"', sources["admission"])
    if stub:
        add("admission", 0x400000 + int(stub[1], 16), int(stub[2], 16) - int(stub[1], 16), stub[3])
    selector = re.findall(rf"⟨({HEX}), {BYTES}, selectCase\w+⟩", sources["admission"])
    if selector:
        data = [byte for _, row in selector for byte in byte_list(row)]
        add("admission", int(selector[0][0], 16), len(data), sha256(data))
    rows = sources["admission rows"].split("def stockAdmissionRows", 1)[1].split("\n\n", 1)[0]
    admission = re.findall(rf"\(({HEX}), {BYTES}\)", rows)
    if admission:
        data = [byte for _, row in admission for byte in byte_list(row)]
        add("admission", int(admission[0][0], 16), len(data), sha256(data))
    fields = (("Start", "Nat", HEX), ("Stop", "Nat", HEX), ("Digest", "String", f'"{DIGEST}"'))
    body = [re.search(rf"private def body{field} : {kind} := ({pattern})", sources["body"])
            for field, kind, pattern in fields]
    if all(body):
        start, stop = int(body[0][1], 16), int(body[1][1], 16)
        add("body", 0x400000 + start, stop - start, body[2][1].strip('"'))
    for address, row in re.findall(rf"\(({HEX}), {BYTES}\)", sources["div"]):
        data = byte_list(row)
        add("div", int(address, 16), len(data), sha256(data))
    for start, stop, digest in re.findall(rf'⟨({HEX}), ({HEX}), "({DIGEST})"⟩', sources["panic"]):
        add("panic", int(start, 16), int(stop, 16) - int(start, 16), digest)
    for offset, size, digest in re.findall(rf'\("[^"]+", ({HEX}), (\d+), "({DIGEST})"\)', sources["sort entry"]):
        add("sort entry", 0x400000 + int(offset, 16), int(size), digest)
    for start, stop, digest in re.findall(rf'⟨"[^"]+", \w+, \w+, ({HEX}), ({HEX}),\s+"({DIGEST})"⟩',
                                          sources["allocator"]):
        add("allocator", int(start, 16), int(stop, 16) - int(start, 16), digest)
    unplaced = [(SOURCES[key], digest) for key, rest in literals.items() for digest in rest]
    return ranges, unplaced


def digest_failures(sources):
    """Every disagreement between the three copies, each as one message."""
    failures = []
    pinned, case_records, stub_offset = pinned_ranges(sources["check-image.py"])
    rows, section = readme_ranges(sources["README.md"])
    expected_rows = sorted((start, start + size, stub_offset if name == "stub" else start - 0x400000, size, digest)
                           for name, (start, size, digest) in pinned.items())
    for row in sorted(set(expected_rows) - set(rows)):
        failures.append(f"README.md does not list the pinned range [{row[0]:#x}, {row[1]:#x}) at file offset"
                        f" {row[2]:#x} with digest {row[4]}")
    for row in sorted(set(rows) - set(expected_rows)):
        failures.append(f"README.md lists the range [{row[0]:#x}, {row[1]:#x}) at file offset {row[2]:#x} with digest"
                        f" {row[4]}, which check-image.py does not pin")
    if len(rows) != len(set(rows)):
        failures.append("README.md lists a linked range twice")
    if f"`{case_records}`" not in section:
        failures.append(f"README.md does not state the case records' digest {case_records}")
    replayed, unplaced = lean_ranges(sources)
    for name, (start, size, digest) in sorted(pinned.items()):
        if name not in NOT_REPLAYED and not any(entry[:3] == (start, size, digest) for entry in replayed):
            failures.append(f"no Lean replay compares {name}, [{start:#x}, {start + size:#x}), with digest {digest}")
    for start, size, digest, path in replayed:
        if (start, size, digest) not in pinned.values():
            failures.append(f"{path} compares [{start:#x}, {start + size:#x}) with digest {digest}, which"
                            " check-image.py does not pin")
    for path, digest in unplaced:
        failures.append(f"{path} holds the digest {digest}, which check-digests.py does not place")
    failures += stub_offset_failures(sources, pinned, stub_offset)
    return failures


def flip(text, old, new):
    if text.count(old) != 1:
        raise RuntimeError(f"the control's text occurs {text.count(old)} times: {old}")
    return text.replace(old, new)


def check_controls(sources, pinned):
    memset = pinned["memset"][2]
    changed_memset = ("f" if memset[0] != "f" else "e") + memset[1:]
    controls = (
        ("check-image.py", "the memset digest in check-image.py", memset, changed_memset,
         f"README.md does not list the pinned range [0x400640, 0x40069e) at file offset 0x640 with digest"
         f" {changed_memset}"),
        ("README.md", "the memset digest in README.md", memset, changed_memset,
         f"README.md lists the range [0x400640, 0x40069e) at file offset 0x640 with digest {changed_memset}, which"
         " check-image.py does not pin"),
        ("allocator", "the memset digest in AllocatorEncodingReplay.lean", memset, changed_memset,
         f"no Lean replay compares memset, [0x400640, 0x40069e), with digest {memset}"),
        ("README.md", "the memcpy row's address in README.md", "| `[0x4005e0, 0x400632)`", "| `[0x4005e1, 0x400633)`",
         "README.md does not list the pinned range [0x4005e0, 0x400632) at file offset 0x5e0 with digest "
         + pinned["memcpy"][2]),
        ("div", "a byte of the divide at 0x40053e in DivEncodingReplay.lean", "(0x40053e, [0xf7, 0xf6])",
         "(0x40053e, [0xf7, 0xf1])",
         "no Lean replay compares allocator divl, [0x40053e, 0x400540), with digest " + pinned["allocator divl"][2]),
        ("panic", "the end of the ud2 range in PanicEncodingReplay.lean", "⟨0x400580, 0x400582,",
         "⟨0x400580, 0x400583,",
         "no Lean replay compares rust_begin_unwind ud2, [0x400580, 0x400582), with digest "
         + pinned["rust_begin_unwind ud2"][2]),
        ("check-image.py", "the stub's file offset in check-image.py", "STUB_OFFSET = 0x2F0", "STUB_OFFSET = 0x2F1",
         "README.md does not list the pinned range [0x4002f0, 0x40051b) at file offset 0x2f1 with digest "
         + pinned["stub"][2],
         f"{SOURCES['entry setup']} reads a file from offset 0x2f0, which check-digests.py does not place;"
         " STUB_OFFSET is 0x2f1",
         f"{SOURCES['stub binding']} reads a file from offset 0x2f0, which check-digests.py does not place;"
         " STUB_OFFSET is 0x2f1",
         f"{SOURCES['entry setup']} splices stockStubBytes into a file at [0x2f0, 0x51b), while check-image.py's"
         " STUB_OFFSET is 0x2f1"),
        ("entry setup", "the stub's file offset written in decimal in stockStubFileEntryOutcome",
         "(file.drop 0x2f0).take 555) = some e) (s : MachineData)",
         "(file.drop 753).take 555) = some e) (s : MachineData)",
         f"{SOURCES['entry setup']} reads a file from offset 0x2f1, which check-digests.py does not place;"
         " STUB_OFFSET is 0x2f0"),
        ("entry setup", "the stub's file offset adjacent to a block comment in stockStubFileEntryOutcome",
         "(file.drop 0x2f0).take 555) = some e) (s : MachineData)",
         "(file.drop/- offset -/753).take 555) = some e) (s : MachineData)",
         f"{SOURCES['entry setup']} reads a file from offset 0x2f1, which check-digests.py does not place;"
         " STUB_OFFSET is 0x2f0"),
        ("stub binding", "the stub's file offset and length written in parentheses in StubFileBinding.lean",
         "(file.drop 0x2f0).take 555) = some e) (s : MachineData)",
         "(file.drop (753)).take (555)) = some e) (s : MachineData)",
         f"{SOURCES['stub binding']} reads a file from offset 0x2f1, which check-digests.py does not place;"
         " STUB_OFFSET is 0x2f0"),
        ("entry setup", "the stub's file offset written as a sum in stockStubFileEntryOutcome",
         "(file.drop 0x2f0).take 555) = some e) (s : MachineData)",
         "(file.drop (752 + 1)).take 555) = some e) (s : MachineData)",
         f"{SOURCES['entry setup']} drops a count that is not a number literal: drop (752 + 1)).take 555"),
        ("entry setup", "a second `l.drop k =` that reads the stub at 753 in stockStubFileEntryOutcome",
         "stockStubOfSlice ((file.drop 0x2f0).take 555) = some e) (s : MachineData)",
         "stockStubOfSlice ((file.drop 0x2f0).take 555) = some e)\n    (h : let l := file; let k := 753; l.drop k = s)"
         " (s : MachineData)",
         f"{SOURCES['entry setup']} has 2 drops of the form `l.drop k =`, not 1"),
    )
    for key, description, old, new, *expected in controls:
        changed = dict(sources, **{key: flip(sources[key], old, new)})
        failures = digest_failures(changed)
        if any(message not in failures for message in expected):
            raise RuntimeError(f"the digest check did not reject {description} as expected: {failures}")
        print(f"Rejected {description}: {'; '.join(expected)}")


def main():
    sources = {key: (FIXTURE / path).read_text() for key, path in SOURCES.items()}
    failures = digest_failures(sources)
    if failures:
        sys.exit("error: " + "\nerror: ".join(failures))
    pinned, _, _ = pinned_ranges(sources["check-image.py"])
    print(f"check-image.py, the README's linked-range table and the Lean replays agree on the {len(pinned)} pinned"
          f" ranges; {len(pinned) - len(NOT_REPLAYED)} of them are compared by a Lean replay.")
    check_controls(sources, pinned)


if __name__ == "__main__":
    main()
