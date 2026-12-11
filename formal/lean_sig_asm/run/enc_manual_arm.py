#!/usr/bin/env python3
"""Compare the A64 encoding relation `Encodes` with Arm's machine-readable instruction set.

    python3 -I run/enc_manual_arm.py ISA_DIR [--encoding PATH] [--report OUT.txt]

`ISA_DIR` is an unpacked "A64 ISA XML for A-profile" release from developer.arm.com (the directory
with one `.xml` file per instruction): the source the instruction pages of the Arm Architecture
Reference Manual are built from. It is Arm's and is not in this repository.

For each constructor of `Encodes` (`formal/elf/Elf/Arm/Encoding.lean`), the script reads

- the instruction the docstring names (its first backquoted text, the manual's page heading),
- the bits the constructor fixes with a literal (`fld w hi lo = <number>`, `w.toNat = <number>`),
- every field `fld w hi lo` it reads, in a hypothesis or in the instruction it gives,

and, in the manual's page of that name, the encodings whose fixed bits agree with the
constructor's. It reports a disagreement when

- no page has that heading, or no encoding of it agrees with the constructor's fixed bits;
- a bit that every agreeing encoding fixes is not fixed by the constructor, unless the constructor
  binds that bit by a table (`fld w hi lo = code …`), which the report then lists;
- a field the constructor reads is not a field of the manual's diagram, a run of adjacent fields,
  or part of one field;
- a named field of the manual's diagram is neither read nor fixed by the constructor (but for
  `UNREAD` below).

Only a hypothesis of the form `fld w hi lo = <number> →` on its own line counts as fixing bits; a
hypothesis under an implication or a disjunction is one of the constructor's constraints.

Each `…Code` table of the statement that transcribes a table of the manual (`TABLES` below) is
compared with it, value by value.

The report lists, per constructor, the manual's encodings it agrees with, the fields it reads under
the manual's names, and the bits it fixes that the manual leaves to a field (the constructor's
constraints: a narrower relation than the manual's). It does not check what the constructor does
with a field (which operand it becomes, how an immediate is extended); `run/enc_objdump_arm.py`
checks that against a disassembler for the forms the linked file uses. Exit 1 on a disagreement.
"""
import argparse
import glob
import os
import re
import sys
import xml.etree.ElementTree as ET


def bits_of_box(box, base=None):
    """(mask, value, should-be mask) of the constant cells of a box."""
    hi = int(box.get("hibit"))
    mask = val = sb = 0
    pos = hi
    for c in box.findall("c"):
        span = int(c.get("colspan", "1"))
        text = (c.text or "").strip()
        if text in ("0", "1"):
            mask |= 1 << pos
            val |= int(text) << pos
        elif text in ("(0)", "(1)"):
            sb |= 1 << pos
        pos -= span
    return mask, val, sb


def manual(isa_dir):
    """heading -> [(encoding name, mask, value, should-be mask, [(field, hi, lo)])]."""
    out = {}
    for path in sorted(glob.glob(os.path.join(isa_dir, "*.xml"))):
        try:
            root = ET.parse(path).getroot()
        except ET.ParseError:
            continue
        if root.tag != "instructionsection" or root.get("type") != "instruction":
            continue
        heading = (root.findtext("heading") or "").strip()
        for iclass in root.iter("iclass"):
            dia = iclass.find("regdiagram")
            if dia is None or dia.get("form") != "32":
                continue
            bmask = bval = bsb = 0
            fields = []
            for box in dia.findall("box"):
                m, v, s = bits_of_box(box)
                bmask, bval, bsb = bmask | m, bval | v, bsb | s
                hi = int(box.get("hibit"))
                lo = hi - int(box.get("width", "1")) + 1
                if box.get("name"):
                    fields.append((box.get("name"), hi, lo))
            for enc in iclass.findall("encoding"):
                mask, val = bmask, bval
                for box in enc.findall("box"):
                    m, v, _ = bits_of_box(box)
                    mask, val = mask | m, (val & ~m) | v
                out.setdefault(heading, []).append((enc.get("name"), mask, val, bsb, fields))
    return out


# Fields of the manual that a constructor may leave unread, with the reason.
UNREAD = {
    # LDRB and STRB (register): `S` chooses between an absent amount and `#0`, the same shift.
    ("strb_reg", "S"), ("ldrb_reg", "S"),
}

NUM = r"(0b[01]+|0x[0-9A-Fa-f]+|\d+)"


def constructors(path):
    """[(name, heading, mask, value, table-bound mask, {(hi, lo)})] in the file's order."""
    text = open(path).read()
    text = text[text.index("inductive Encodes"):]
    end = re.search(r"^end ", text, re.M)
    text = text[:end.start()] if end else text
    out = []
    for m in re.finditer(r"^  /-- (.*?)-/\n  \| (\w+)(.*?)(?=^  /-- |\Z)", text, re.M | re.S):
        doc, name, body = m.group(1), m.group(2), m.group(3)
        heading = re.match(r"`([^`]*)`", doc).group(1)
        mask = val = table = 0
        for lit in re.finditer(r"w\.toNat = " + NUM, body):
            mask, val = 0xFFFFFFFF, int(lit.group(1), 0)
        for eq in re.finditer(r"^      fld w (\d+) (\d+) = (\S[^\n→]*)", body, re.M):
            hi, lo, rhs = int(eq.group(1)), int(eq.group(2)), eq.group(3).strip()
            fm = ((1 << (hi - lo + 1)) - 1) << lo
            if re.fullmatch(NUM, rhs):
                mask |= fm
                val |= int(rhs, 0) << lo
            elif not rhs.startswith("fld"):
                table |= fm
        # `fld w 12 12 * k = code`: a table on that bit.
        for eq in re.finditer(r"^      fld w (\d+) (\d+) \* \d+ = ", body, re.M):
            table |= ((1 << (int(eq.group(1)) - int(eq.group(2)) + 1)) - 1) << int(eq.group(2))
        reads = {(int(a), int(b)) for a, b in re.findall(r"fld w (\d+) (\d+)", body)}
        if re.search(r"\bsfW w\b|\b_ \(fld", body) or "sfW" in body:
            reads.add((31, 31))
        out.append((name, heading, mask, val, table, reads))
    return out


# The `…Code` tables of the statement, and the table of the manual each transcribes: the page's
# file, the field, and the manual's symbol for a constructor where it differs.
TABLES = [
    ("condCode", "b_cond.xml", "cond", {}),
    ("shiftCode", "and_log_shift.xml", "shift", {}),
    ("extendCode", "add_addsub_ext.xml", "option", {}),
    ("memExtendCode", "ldr_reg_gen.xml", "option", {"UXTX": "LSL"}),
    ("immShiftCode", "add_addsub_imm.xml", "sh", {"S0": "LSL #0", "S12": "LSL #12"}),
]


def check_tables(isa_dir, encoding, bad, lines):
    """Each constructor of a `…Code` table has the value the manual's table gives its symbol."""
    text = open(encoding).read()
    for name, file, field, alias in TABLES:
        m = re.search(r"^def " + name + r"\b.*?\n((?:  \|.*\n)+)", text, re.M)
        mine = {c: int(v) for c, v in re.findall(r"\.(\w+) => (\d+)", m.group(1))}
        theirs = {}
        root = ET.parse(os.path.join(isa_dir, file)).getroot()
        for d in root.iter("definition"):
            if d.get("encodedin") != field:
                continue
            for row in d.iter("row"):
                cells = ["".join(e.itertext()).strip() for e in row.iter("entry")]
                if re.fullmatch(r"[01]+", cells[0]):
                    for sym in cells[1].split("|"):
                        theirs.setdefault(sym, set()).add(int(cells[0], 2))
        for c, v in mine.items():
            if theirs.get(alias.get(c, c)) is None or v not in theirs[alias.get(c, c)]:
                bad.append(f"{name}: `.{c}` is {v}; the manual's table of `{field}` in {file} "
                           f"gives {sorted(theirs.get(alias.get(c, c), []))}")
        lines.append(f"  {name}: {len(mine)} values, the table of `{field}` in {file}")


def bitlist(mask):
    """`31, 22-21`: the set bits of a mask as ranges."""
    runs, b = [], 31
    while b >= 0:
        if mask >> b & 1:
            e = b
            while e > 0 and mask >> (e - 1) & 1:
                e -= 1
            runs.append(f"{b}" if e == b else f"{b}-{e}")
            b = e
        b -= 1
    return ", ".join(runs) or "none"


def name_field(hi, lo, fields):
    """The manual's name of bits hi..lo, or None when they are not aligned with its fields."""
    for n, fh, fl in fields:
        if fl <= lo and hi <= fh:
            return n if (fh, fl) == (hi, lo) else f"{n}<{hi - fl}:{lo - fl}>" if hi != lo else f"{n}<{hi - fl}>"
    inside = [(n, fh, fl) for n, fh, fl in fields if lo <= fl and fh <= hi]
    if inside and sum(fh - fl + 1 for _, fh, fl in inside) == hi - lo + 1:
        return ":".join(n for n, _, _ in sorted(inside, key=lambda f: -f[1]))
    return None


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("isa_dir")
    ap.add_argument("--encoding", default="../elf/Elf/Arm/Encoding.lean")
    ap.add_argument("--report")
    a = ap.parse_args()

    man = manual(a.isa_dir)
    ctors = constructors(a.encoding)
    bad, lines = [], []
    for name, heading, mask, val, table, reads in ctors:
        encs = man.get(heading)
        if not encs:
            bad.append(f"{name}: the manual has no instruction page `{heading}`")
            continue
        agree = [e for e in encs if (e[1] & mask) & (e[2] ^ val) == 0]
        if not agree:
            bad.append(f"{name}: no encoding of `{heading}` agrees with the bits it fixes")
            continue
        common = agree[0][1]
        for e in agree:
            common &= e[1] & ~(e[2] ^ agree[0][2])
        missing = common & ~mask & ~table
        if missing:
            bad.append(f"{name}: does not fix bits {bitlist(missing)}, which `{heading}` fixes")
        by_table = common & ~mask & table
        anyfix = 0
        for e in agree:
            anyfix |= e[1]
        extra = mask & ~anyfix
        fields = agree[0][4]
        named, used = [], 0
        for hi, lo in sorted(reads, reverse=True):
            fm = ((1 << (hi - lo + 1)) - 1) << lo
            if fm & ~anyfix == 0 and fm & ~(mask | table) == 0:
                continue                    # opcode bits: fixed by the manual, fixed or bound here
            n = name_field(hi, lo, fields)
            if n is None:
                bad.append(f"{name}: reads bits {hi}-{lo}, not a field of `{heading}`")
                n = "?"
            used |= fm
            named.append(f"{n}[{hi}:{lo}]" if hi != lo else f"{n}[{hi}]")
        for n, fh, fl in fields:
            fm = ((1 << (fh - fl + 1)) - 1) << fl
            if fm & ~(used | mask | common | table) and (name, n) not in UNREAD:
                bad.append(f"{name}: does not read the field {n} of `{heading}`")
        lines.append(f"  {name}: `{heading}`: {', '.join(e[0] for e in agree)}")
        lines.append(f"      fixes {mask:#010x} = {val:#010x}; reads {' '.join(named) or 'nothing'}")
        if by_table:
            lines.append(f"      bits bound by a table that the manual fixes: {bitlist(by_table)}")
        if extra:
            lines.append(f"      bits fixed that the manual leaves to a field: {bitlist(extra)}")
        if agree[0][3]:
            lines.append(f"      should-be bits of the manual: {bitlist(agree[0][3])}, "
                         f"fixed here: {bitlist(agree[0][3] & mask)}")
    lines += ["", "Tables (name: values, the manual's table):"]
    check_tables(a.isa_dir, a.encoding, bad, lines)
    release = os.path.basename(os.path.normpath(a.isa_dir))
    head = [
        "The A64 encoding relation `Encodes` against Arm's instruction set XML "
        "(run/enc_manual_arm.py)",
        f"release: {release}",
        f"constructors of Encodes: {len(ctors)}; disagreements: {len(bad)}",
        "",
        "Constructors (name: manual page: the manual's encodings it agrees with):",
    ]
    report = "\n".join(head + lines + ["", "Disagreements:"] +
                       ([f"  {b}" for b in bad] or ["  none"])) + "\n"
    if a.report:
        open(a.report, "w").write(report)
    else:
        sys.stdout.write(report)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
