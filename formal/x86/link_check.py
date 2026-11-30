#!/usr/bin/env python3
"""Checks that the functions of an object file are, byte for byte, those of a linked x86-64 binary.

Usage: link_check.py OBJECT BINARY [--entry NAME]

OBJECT is assembled from an assembly file whose every function has a `.text.<name>` section of its own (rustc's, or a
program Kraken printed), by `asm-object.sh`; BINARY is the static, non-PIE executable `formal/x86/build.sh` links.
Each function of OBJECT reachable from `--entry` (by default `leanvm_fv_prove`) through relocations must be the
function of BINARY of the same name: the same size and the same bytes, where each relocation field of OBJECT holds in
BINARY the address of the same target. A target is a function of OBJECT (the binary's address of the function of that
name), a function OBJECT leaves undefined (the binary's PLT stub for it), or data: the binary's bytes at the address
the field gives are the data's bytes, their own relocations checked the same way (in a section of merged constants or
strings, the one constant or string). A thread-local symbol's offset from the thread pointer (`sym@TPOFF`, which
OBJECT leaves undefined) is the binary's symbol's: its offset in the TLS segment less the segment's size rounded up to
its alignment, the offset `lake exe ingest` gives the program.

A data item of a program Kraken printed (a section `.rodata.<label>`) must also sit where the binary's symbol
`__fvd<label>` says (`build.sh`), the address `lake exe ingest` lays it out at; one with no such symbol is a mismatch.

What it trusts: the ELF reader below (after Kevaundray Wedderburn's `compare.py`, leanVM PR #837) and the PLT layout
(each 16-byte stub after the first jumps through its `.rela.plt` slot).
"""

import re
import struct
import sys

SHT_SYMTAB, SHT_RELA, SHT_NOBITS, SHT_DYNSYM = 2, 4, 8, 11
SHF_MERGE, SHF_STRINGS = 0x10, 0x20
STT_SECTION, STT_TLS = 3, 6
PT_TLS = 7
# Relocation types: a 32-bit field PC-relative, a 32-bit absolute field (zero- or sign-extended), a 64-bit one, a
# 32-bit offset from the thread pointer.
R_64, R_PC32, R_PLT32, R_32, R_32S, R_TPOFF32 = 1, 2, 4, 10, 11, 23


class Elf:
    def __init__(self, path):
        self.path = path
        data = self.raw = open(path, "rb").read()
        if data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1 or struct.unpack_from("<H", data, 0x12)[0] != 0x3E:
            raise SystemExit(f"{path}: not an x86-64 ELF64 file")
        shoff, = struct.unpack_from("<Q", data, 0x28)
        shentsize, shnum, shstrndx = struct.unpack_from("<HHH", data, 0x3A)
        secs = []
        for i in range(shnum):
            name, typ, flags, addr, off, size, link, info, _, entsize = struct.unpack_from(
                "<IIQQQQIIQQ", data, shoff + i * shentsize)
            secs.append(dict(name=name, type=typ, flags=flags, addr=addr, off=off, size=size, link=link, info=info,
                             entsize=entsize))
        for s in secs:
            s["name"] = self._str(secs[shstrndx]["off"], s["name"])
            s["data"] = data[s["off"]:s["off"] + s["size"]] if s["type"] != SHT_NOBITS else b"\0" * s["size"]
        self.secs = secs
        phoff, = struct.unpack_from("<Q", data, 0x20)
        phentsize, phnum = struct.unpack_from("<HH", data, 0x36)
        self.tls = None  # the TLS segment's size and alignment
        for i in range(phnum):
            typ, _, _, _, _, _, memsz, align = struct.unpack_from("<IIQQQQQQ", data, phoff + i * phentsize)
            if typ == PT_TLS:
                self.tls = (memsz, align)
        self.syms, self.dynsyms = self._symbols(SHT_SYMTAB), self._symbols(SHT_DYNSYM)
        # Relocations of each section: offset -> (type, symbol index, addend).
        self.relocs = {}
        for s in secs:
            if s["type"] == SHT_RELA:
                rs = self.relocs.setdefault(s["info"], {})
                for k in range(s["size"] // 24):
                    off, info, addend = struct.unpack_from("<QQq", data, s["off"] + 24 * k)
                    if off in rs:
                        raise SystemExit(f"{path}: two relocations at {s['name']}+{off:#x}")
                    rs[off] = (info & 0xFFFFFFFF, info >> 32, addend)

    def _str(self, base, off):
        end = self.raw.index(b"\0", base + off)
        return self.raw[base + off:end].decode()

    def _symbols(self, kind):
        out = []
        for s in self.secs:
            if s["type"] == kind:
                for k in range(s["size"] // 24):
                    name, info, _, shndx, value, size = struct.unpack_from("<IBBHQQ", self.raw, s["off"] + 24 * k)
                    out.append(dict(name=self._str(self.secs[s["link"]]["off"], name), type=info & 0xF,
                                    shndx=shndx, value=value, size=size))
        return out

    def functions(self):
        """Each named symbol at the start of a `.text.*` section: name -> section index."""
        out = {}
        for s in self.syms:
            if (s["shndx"] and s["shndx"] < len(self.secs) and self.secs[s["shndx"]]["name"].startswith(".text.")
                    and s["value"] == 0 and s["type"] != STT_SECTION and s["name"] and not s["name"].startswith(".L")):
                out[s["name"]] = s["shndx"]
        return out

    def read(self, addr, n):
        """The `n` bytes of the loaded image at `addr`, or `None`."""
        for s in self.secs:
            if s["addr"] and s["addr"] <= addr and addr + n <= s["addr"] + s["size"]:
                return s["data"][addr - s["addr"]:addr - s["addr"] + n]
        return None

    def tpoff(self, name):
        """The thread-local symbol's offset from the thread pointer (x86-64's TLS variant II), or `None`."""
        vals = {s["value"] for s in self.syms if s["type"] == STT_TLS and s["name"] == name}
        if len(vals) != 1 or self.tls is None:
            return None
        size, align = self.tls[0], max(self.tls[1], 1)
        return vals.pop() - (size + align - 1) // align * align

    def plt(self):
        """Each PLT stub's symbol name -> its address."""
        rela = next(s for s in self.secs if s["name"] == ".rela.plt")
        slots = {}
        for k in range(rela["size"] // 24):
            off, info, _ = struct.unpack_from("<QQq", self.raw, rela["off"] + 24 * k)
            slots[off] = self.dynsyms[info >> 32]["name"]
        plt = next(s for s in self.secs if s["name"] == ".plt")
        out = {}
        for a in range(plt["addr"] + 16, plt["addr"] + plt["size"], 16):
            stub = self.read(a, 6)
            if stub[:2] != b"\xff\x25":
                raise SystemExit(f"{self.path}: PLT stub at {a:#x} does not jump through a slot")
            out[slots[a + 6 + struct.unpack("<i", stub[2:])[0]]] = a
        return out


def main():
    args = sys.argv[1:]
    entry = "leanvm_fv_prove"
    if "--entry" in args:
        i = args.index("--entry")
        entry = args[i + 1]
        del args[i:i + 2]
    if len(args) != 2:
        raise SystemExit(__doc__)
    obj, binary = Elf(args[0]), Elf(args[1])
    fns = obj.functions()
    by_section = {i: n for n, i in fns.items()}
    if entry not in fns:
        raise SystemExit(f"{obj.path}: no function {entry}")
    addr = {}
    for s in binary.syms:
        if s["name"] in fns and s["type"] == 2:
            if s["name"] in addr:
                raise SystemExit(f"{binary.path}: two functions {s['name']}")
            addr[s["name"]] = (s["value"], s["size"])
    plt = binary.plt()
    fvd = {s["name"][5:]: s["value"] for s in binary.syms if s["name"].startswith("__fvd")}
    errors = []
    checked_data = set()
    at_symbol = set()
    todo, reached = [entry], {entry}

    def target_ok(where, symidx, addend, s_addr):
        """Whether the binary's address `s_addr` is the symbol's, data checked at it; `addend` added by the field."""
        sym = obj.syms[symidx]
        named = sym["type"] != STT_SECTION and sym["name"] and not sym["name"].startswith(".L")
        if named and sym["shndx"] == 0:
            if s_addr != plt.get(sym["name"]):
                errors.append(f"{where}: not the PLT stub of {sym['name']}")
            return
        sec = obj.secs[sym["shndx"]]
        if sec["name"].startswith(".text."):
            name = by_section.get(sym["shndx"])
            if name is None or name not in addr or s_addr != addr[name][0] + sym["value"]:
                errors.append(f"{where}: not {name or sec['name']}+{sym['value']:#x}")
            elif name not in reached:
                reached.add(name)
                todo.append(name)
            return
        if sec["flags"] & SHF_MERGE:
            # One constant or string of a merged section, where the field points.
            start = sym["value"] + addend
            end = sec["data"].index(b"\0", start) + 1 if sec["flags"] & SHF_STRINGS else start + sec["entsize"]
            got = binary.read(s_addr + addend, end - start)
            if got != sec["data"][start:end]:
                errors.append(f"{where}: {sec['name']}+{start:#x} is not at {s_addr + addend:#x}")
            return
        # Data: the section's bytes at the address its start lands on, which its `__fvd` symbol names.
        base = s_addr - sym["value"]
        label = sec["name"][len(".rodata."):]
        if sec["name"].startswith(".rodata."):
            if label not in fvd:
                errors.append(f"{where}: {label} has no __fvd symbol in the binary")
            elif base != fvd[label]:
                errors.append(f"{where}: {label} at {base:#x}, its __fvd symbol at {fvd[label]:#x}")
            else:
                at_symbol.add(label)
        if (sym["shndx"], base) not in checked_data:
            checked_data.add((sym["shndx"], base))
            compare(sec["name"], sym["shndx"], base)

    def compare(where, shndx, base):
        sec = obj.secs[shndx]
        got = binary.read(base, sec["size"])
        if got is None:
            errors.append(f"{where}: {sec['size']} bytes at {base:#x} are not in the binary")
            return
        want = bytearray(sec["data"])
        for o, (typ, symidx, addend) in sorted(obj.relocs.get(shndx, {}).items()):
            width = 8 if typ == R_64 else 4
            field = got[o:o + width]
            if typ == R_TPOFF32:
                name = obj.syms[symidx]["name"]
                tp = binary.tpoff(name)
                if tp is None or struct.unpack("<i", field)[0] != tp + addend:
                    errors.append(f"{where}+{o:#x}: not {name}@TPOFF+{addend}")
                want[o:o + width] = field
                continue
            if typ == R_64:
                s_addr = struct.unpack("<Q", field)[0] - addend
            elif typ in (R_PC32, R_PLT32):
                s_addr = struct.unpack("<i", field)[0] + base + o - addend
            elif typ == R_32:
                s_addr = struct.unpack("<I", field)[0] - addend
            elif typ == R_32S:
                s_addr = struct.unpack("<i", field)[0] - addend
            else:
                errors.append(f"{where}+{o:#x}: relocation type {typ}")
                continue
            want[o:o + width] = field
            target_ok(f"{where}+{o:#x}", symidx, addend, s_addr)
        if bytes(want) != got:
            k = next(k for k in range(len(got)) if want[k] != got[k])
            errors.append(f"{where}+{k:#x}: bytes {got[k:k + 8].hex()} in the binary, {bytes(want[k:k + 8]).hex()}")

    while todo:
        name = todo.pop()
        if name not in addr:
            errors.append(f"{name}: not a function of the binary")
            continue
        a, size = addr[name]
        if size != obj.secs[fns[name]]["size"]:
            errors.append(f"{name}: {obj.secs[fns[name]]['size']} bytes, {size} in the binary")
            continue
        compare(name, fns[name], a)
    for e in errors[:50]:
        print(f"MISMATCH {e}")
    if errors:
        raise SystemExit(f"{len(errors)} mismatches")
    print(f"{len(reached)} functions and {len(checked_data)} data items identical to {binary.path}, "
          f"{len(at_symbol)} data items at their __fvd symbols")


if __name__ == "__main__":
    main()
