#!/usr/bin/env python3
"""Verify that a linked Linux ELF executes the exact proved leanSPHINCS or leanXMSS machine code.

Usage:
  check-linked-elf.py --arch {x86_64,aarch64} [--scheme {sphincs,xmss}] [--asm PATH] ELF_FILE...

The steps below are written for `--scheme sphincs` (the default). With `--scheme xmss` the entry
is `xmss_verify`, and the callees are the same five and `LayerSignature::read` and `wots_leaf`.

For each linked ELF (shared library, PIE, or static executable), this script:
  1. Assembles the reference assembly (`formal/lean_sig_asm/rustc/asm/signatures-{arch}.s`)
     into a relocatable `.o` using `clang --target={arch}-unknown-linux-musl -c`.
  2. Locates `sphincs_verify` in the linked ELF's `.symtab` and confirms it is not
     exported in `.dynsym` (preventing dynamic symbol interposition in shared libraries).
  3. Recursively verifies `sphincs_verify` and every reachable non-panic callee
     (`memcpy`, `memset`, `keccak_f`, `Hasher::update`, `Hasher::finalize`):
     - Every non-relocated byte matches the reference `.o` byte-for-byte.
       On x86-64 this rejects `GOTPCRELX` relaxation rewrites (`movq@GOTPCREL` -> `lea`,
       `callq *@GOTPCREL` -> `addr32 call`).
     - Every call/jump/GOT/rodata relocation resolves to the exact corresponding proved
       callee or read-only data section (`RC`, `LAYER_HEIGHTS`), with read-only segment
       permissions (`PF_W == 0`) for `.rodata`.
     - Every reached `memcpy` and `memset` symbol is `STB_LOCAL` (never libc or dynamic).
     - On x86-64 ET_DYN (`.so`/PIE), every reached GOT slot is relocated by
       `R_X86_64_RELATIVE` (never `GLOB_DAT` or `JUMP_SLOT`) pointing directly to the
       local proved callee.
"""

import argparse
import os
import pathlib
import struct
import subprocess
import sys
import tempfile

PT_LOAD = 1
PT_DYNAMIC = 2
PT_GNU_STACK = 0x6474E551
PT_GNU_RELRO = 0x6474E552

DT_NULL = 0
DT_RELA = 7
DT_RELASZ = 8
DT_RELAENT = 9
DT_REL = 17
DT_RELSZ = 18
DT_PLTREL = 20
DT_TEXTREL = 22
DT_JMPREL = 23
DT_PLTRELSZ = 2
DT_FLAGS = 30
DF_TEXTREL = 0x4
DT_RELR = 36
DT_RELRSZ = 35
PAGE_SIZE = 0x1000

PF_X = 1
PF_W = 2
PF_R = 4

ET_EXEC = 2
ET_DYN = 3

SHT_SYMTAB = 2
SHT_RELA = 4
SHT_NOBITS = 8
SHT_DYNSYM = 11

STB_LOCAL = 0
STT_SECTION = 3
SHN_UNDEF = 0

EM_X86_64 = 0x3E
EM_AARCH64 = 0xB7

# x86-64 relocations
R_X86_64_PC32 = 2
R_X86_64_PLT32 = 4
R_X86_64_RELATIVE = 8
R_X86_64_GOTPCREL = 9
R_X86_64_GOTPCRELX = 41
R_X86_64_REX_GOTPCRELX = 42

# AArch64 relocations
R_AARCH64_ADR_PREL_PG_HI21 = 275
R_AARCH64_ADD_ABS_LO12_NC = 277
R_AARCH64_LDST8_ABS_LO12_NC = 278
R_AARCH64_JUMP26 = 282
R_AARCH64_CALL26 = 283
R_AARCH64_LDST16_ABS_LO12_NC = 284
R_AARCH64_LDST32_ABS_LO12_NC = 285
R_AARCH64_LDST64_ABS_LO12_NC = 286
R_AARCH64_LDST128_ABS_LO12_NC = 299

AARCH64_LO12_SHIFT = {
    R_AARCH64_ADD_ABS_LO12_NC: 0,
    R_AARCH64_LDST8_ABS_LO12_NC: 0,
    R_AARCH64_LDST16_ABS_LO12_NC: 1,
    R_AARCH64_LDST32_ABS_LO12_NC: 2,
    R_AARCH64_LDST64_ABS_LO12_NC: 3,
    R_AARCH64_LDST128_ABS_LO12_NC: 4,
}

PANIC_SUFFIXES = (
    "9panicking9panic_fmt",
    "9panicking5panic",
    "5slice5index16slice_index_fail",
    "6option13unwrap_failed",
    "17rust_begin_unwind",
)

# Per scheme: the entry symbol, and how many non-panic functions are reachable from it.
SCHEMES = {
    "sphincs": dict(entry="sphincs_verify", expected_count=6),
    "xmss": dict(entry="xmss_verify", expected_count=8),
}


def sign_extend(value, bits):
    sign = 1 << (bits - 1)
    return (value & (sign - 1)) - (value & sign)


class Elf:
    def __init__(self, path):
        self.path = str(path)
        self.data = open(path, "rb").read()
        if self.data[:4] != b"\x7fELF" or self.data[4] != 2 or self.data[5] != 1:
            raise SystemExit(f"{path}: not a little-endian ELF64 file")
        self.etype, self.machine = struct.unpack_from("<HH", self.data, 0x10)
        phoff, shoff = struct.unpack_from("<QQ", self.data, 0x20)
        phentsize, phnum, shentsize, shnum, shstrndx = struct.unpack_from("<HHHHH", self.data, 0x36)

        self.phdrs = []
        for i in range(phnum):
            p_type, p_flags, p_offset, p_vaddr, _, p_filesz, p_memsz, _ = struct.unpack_from(
                "<IIQQQQQQ", self.data, phoff + i * phentsize
            )
            self.phdrs.append(
                dict(
                    type=p_type,
                    flags=p_flags,
                    off=p_offset,
                    vaddr=p_vaddr,
                    filesz=p_filesz,
                    memsz=p_memsz,
                )
            )

        self.secs = []
        for i in range(shnum):
            name, typ, flags, addr, off, size, link, info, _, entsize = struct.unpack_from(
                "<IIQQQQIIQQ", self.data, shoff + i * shentsize
            )
            self.secs.append(
                dict(
                    name=name,
                    type=typ,
                    flags=flags,
                    addr=addr,
                    off=off,
                    size=size,
                    link=link,
                    info=info,
                    entsize=entsize,
                )
            )
        if shnum:
            strtab = self.secs[shstrndx]
            for s in self.secs:
                s["name"] = self._str(strtab["off"], s["name"])
                s["data"] = (
                    self.data[s["off"] : s["off"] + s["size"]]
                    if s["type"] != SHT_NOBITS
                    else b"\0" * s["size"]
                )

        self.syms = []
        self.dynsyms = []
        for s in self.secs:
            if s["type"] in (SHT_SYMTAB, SHT_DYNSYM):
                names = self.secs[s["link"]]
                dst = self.syms if s["type"] == SHT_SYMTAB else self.dynsyms
                for k in range(s["size"] // 24):
                    name, info, other, shndx, value, size = struct.unpack_from(
                        "<IBBHQQ", self.data, s["off"] + 24 * k
                    )
                    dst.append(
                        dict(
                            name=self._str(names["off"], name),
                            type=info & 0xF,
                            bind=info >> 4,
                            vis=other & 0x3,
                            shndx=shndx,
                            value=value,
                            size=size,
                        )
                    )

        # Relocations per target section (for ET_REL) and dynamic relocations by vaddr (for ET_DYN/ET_EXEC)
        self.sec_relocs = {}
        self.dyn_relocs = {}
        self.has_textrel = False
        self.dyn_errors = []
        for s in self.secs:
            if s["type"] == SHT_RELA:
                if s["name"] in (".rela.dyn", ".rela.plt"):
                    for k in range(s["size"] // 24):
                        off, info, addend = struct.unpack_from("<QQq", self.data, s["off"] + 24 * k)
                        self.dyn_relocs[off] = (info & 0xFFFFFFFF, info >> 32, addend)
                else:
                    rs = self.sec_relocs.setdefault(s["info"], {})
                    for k in range(s["size"] // 24):
                        off, info, addend = struct.unpack_from("<QQq", self.data, s["off"] + 24 * k)
                        rs.setdefault(off, []).append((info & 0xFFFFFFFF, info >> 32, addend))

        # Authoritatively parse PT_DYNAMIC (as ld.so does) to catch DT_TEXTREL / DT_REL / DT_RELR
        # and dynamic relocations even when section headers are missing or out of sync.
        dyn_phdrs = [p for p in self.phdrs if p["type"] == PT_DYNAMIC]
        if len(dyn_phdrs) > 1:
            self.dyn_errors.append("multiple PT_DYNAMIC segments")
        elif len(dyn_phdrs) == 1:
            dp = dyn_phdrs[0]
            try:
                dyn_bytes, _ = self.read_vaddr(dp["vaddr"], dp["filesz"])
            except ValueError as exc:
                self.dyn_errors.append(f"PT_DYNAMIC not mapped at p_vaddr: {exc}")
                dyn_bytes = b""
            else:
                if self.data[dp["off"] : dp["off"] + dp["filesz"]] != dyn_bytes:
                    self.dyn_errors.append("PT_DYNAMIC p_offset disagrees with PT_LOAD p_vaddr mapping")
            tags = {}
            for pos in range(0, len(dyn_bytes) - 15, 16):
                tag, val = struct.unpack_from("<QQ", dyn_bytes, pos)
                if tag == DT_NULL:
                    break
                if tag == DT_TEXTREL or (tag == DT_FLAGS and (val & DF_TEXTREL)):
                    self.has_textrel = True
                if tag in (DT_REL, DT_RELSZ, DT_RELR, DT_RELRSZ):
                    self.dyn_errors.append(f"unsupported dynamic relocation tag {tag}")
                if tag == DT_PLTREL and val != DT_RELA:
                    self.dyn_errors.append(f"unsupported non-RELA DT_PLTREL {val}")
                tags[tag] = val
            for addr_tag, sz_tag in ((DT_RELA, DT_RELASZ), (DT_JMPREL, DT_PLTRELSZ)):
                if addr_tag in tags and tags.get(sz_tag, 0) > 0:
                    rva, rsz = tags[addr_tag], tags[sz_tag]
                    if rsz % 24 != 0:
                        self.dyn_errors.append(f"dynamic RELA size {rsz} not multiple of 24")
                        continue
                    try:
                        rbytes, _ = self.read_vaddr(rva, rsz)
                    except ValueError as exc:
                        self.dyn_errors.append(f"dynamic RELA at {rva:#x}: {exc}")
                        continue
                    for k in range(rsz // 24):
                        off, info, addend = struct.unpack_from("<QQq", rbytes, 24 * k)
                        self.dyn_relocs[off] = (info & 0xFFFFFFFF, info >> 32, addend)

    def _str(self, base, off):
        end = self.data.index(b"\0", base + off)
        return self.data[base + off : end].decode()

    def named_at(self, shndx, value):
        return sorted(
            s["name"]
            for s in self.syms
            if s["shndx"] == shndx
            and s["value"] == value
            and s["type"] != STT_SECTION
            and s["name"]
            and not s["name"].startswith((".L", "$"))
        )

    def ref_functions(self):
        out = {}
        for i, s in enumerate(self.secs):
            if s["name"].startswith(".text."):
                for n in self.named_at(i, 0):
                    out[n] = i
        return out

    def ref_target(self, symidx, addend):
        sym = self.syms[symidx]
        if sym["type"] != STT_SECTION and sym["name"] and not sym["name"].startswith((".L", "$")):
            if sym["shndx"] == SHN_UNDEF:
                return ("undefined", sym["name"], addend)
            if self.secs[sym["shndx"]]["name"].startswith(".text."):
                return ("func", sym["name"], addend)
        shndx = sym["shndx"]
        sec = self.secs[shndx]
        if sec["name"].startswith(".text."):
            named = self.named_at(shndx, 0)
            if named:
                return ("func", named[0], sym["value"] + addend)
        return ("data", shndx, sym["value"] + addend)

    def read_vaddr(self, vaddr, size):
        for p in self.phdrs:
            if p["type"] == PT_LOAD and p["vaddr"] <= vaddr and vaddr + size <= p["vaddr"] + p["filesz"]:
                off = p["off"] + (vaddr - p["vaddr"])
                return self.data[off : off + size], p["flags"]
        raise ValueError(f"vaddr {vaddr:#x}..{vaddr + size:#x} not mapped in PT_LOAD of {self.path}")

    def syms_at_vaddr(self, vaddr):
        return [
            s
            for s in self.syms
            if s["value"] == vaddr and s["shndx"] != SHN_UNDEF and s["type"] != STT_SECTION
            and s["name"] and not s["name"].startswith((".L", "$"))
        ]

    def in_relro(self, vaddr, size):
        relros = [p for p in self.phdrs if p["type"] == PT_GNU_RELRO]
        if len(relros) != 1:
            return False
        p = relros[0]
        if not (p["vaddr"] <= vaddr and vaddr + size <= p["vaddr"] + p["memsz"]):
            return False
        # glibc/musl mprotect [alignDown(start, PAGE_SIZE), alignDown(end, PAGE_SIZE)).
        prot_start = p["vaddr"] & ~(PAGE_SIZE - 1)
        prot_end = (p["vaddr"] + p["memsz"]) & ~(PAGE_SIZE - 1)
        slot_start_page = vaddr & ~(PAGE_SIZE - 1)
        slot_end_page = (vaddr + size + PAGE_SIZE - 1) & ~(PAGE_SIZE - 1)
        return prot_start <= slot_start_page and slot_end_page <= prot_end

    def has_dyn_reloc_in_range(self, vaddr, size):
        end = vaddr + size
        for roff in self.dyn_relocs:
            if roff + 8 > vaddr and roff < end:
                return roff
        return None

    def gnu_stack_flags(self):
        stacks = [p for p in self.phdrs if p["type"] == PT_GNU_STACK]
        if len(stacks) != 1:
            return None
        return stacks[0]["flags"]


def _build_entry_pattern(ref, entry, allow_aarch64_adrp_relax=False):
    ref_fns = ref.ref_functions()
    if entry not in ref_fns:
        raise SystemExit(f"{ref.path}: missing {entry}")
    shndx = ref_fns[entry]
    rsym = [s for s in ref.syms if s["name"] == entry and s["shndx"] == shndx and s["value"] == 0]
    rbytes_full = ref.secs[shndx]["data"]
    rsize = rsym[0]["size"] if rsym and rsym[0]["size"] else len(rbytes_full)
    rbytes = rbytes_full[:rsize]
    rrels = {o: entries for o, entries in ref.sec_relocs.get(shndx, {}).items() if o < rsize}
    mask = bytearray(b"\xff" * rsize)

    if ref.machine == EM_X86_64:
        for off in rrels:
            for k in range(4):
                if off + k < rsize:
                    mask[off + k] = 0
    elif ref.machine == EM_AARCH64:
        for off, entries in rrels.items():
            if len(entries) != 1 or off + 4 > rsize:
                continue
            rtype = entries[0][0]
            if rtype in (R_AARCH64_CALL26, R_AARCH64_JUMP26):
                wmask = 0xFC000000
            elif rtype == R_AARCH64_ADR_PREL_PG_HI21:
                wmask = 0 if allow_aarch64_adrp_relax else 0x9F00001F
            elif rtype in AARCH64_LO12_SHIFT:
                wmask = 0 if (allow_aarch64_adrp_relax and rtype == R_AARCH64_ADD_ABS_LO12_NC) else 0xFFC003FF
            else:
                wmask = 0
            mask[off : off + 4] = struct.pack("<I", wmask)
    else:
        raise SystemExit(f"unsupported machine {ref.machine:#x}")

    return rbytes, bytes(mask)


def _find_stripped_entry(ref, linked, entry, allow_aarch64_adrp_relax=False):
    rbytes, mask = _build_entry_pattern(ref, entry, allow_aarch64_adrp_relax=allow_aarch64_adrp_relax)
    rsize = len(rbytes)

    # Pick the longest contiguous 0xFF-masked run as a fast substring anchor.
    best_start, best_len = 0, 0
    cur_start, cur_len = 0, 0
    for i, m in enumerate(mask):
        if m == 0xFF:
            if cur_len == 0:
                cur_start = i
            cur_len += 1
            if cur_len > best_len:
                best_start, best_len = cur_start, cur_len
        else:
            cur_len = 0
    if best_len < 16:
        raise SystemExit(f"{ref.path}: {entry} has no unmasked anchor >= 16 bytes")

    anchor = rbytes[best_start : best_start + best_len]
    partial_checks = [(i, rbytes[i] & mask[i], mask[i]) for i in range(rsize) if mask[i] not in (0x00, 0xFF)]
    full_runs = []
    i = 0
    while i < rsize:
        if mask[i] == 0xFF:
            j = i
            while j < rsize and mask[j] == 0xFF:
                j += 1
            full_runs.append((i, j, rbytes[i:j]))
            i = j
        else:
            i += 1

    matches = []
    for p in linked.phdrs:
        if p["type"] != PT_LOAD or (p["flags"] & PF_X) == 0 or (p["flags"] & PF_W) != 0:
            continue
        seg = linked.data[p["off"] : p["off"] + p["filesz"]]
        pos = 0
        while True:
            hit = seg.find(anchor, pos)
            if hit == -1:
                break
            pos = hit + 1
            cand = hit - best_start
            if cand < 0 or cand + rsize > len(seg):
                continue
            if ref.machine == EM_AARCH64 and ((p["vaddr"] + cand) & 3) != 0:
                continue
            ok = True
            for lo, hi, expected in full_runs:
                if seg[cand + lo : cand + hi] != expected:
                    ok = False
                    break
            if ok:
                for idx, val, m in partial_checks:
                    if (seg[cand + idx] & m) != val:
                        ok = False
                        break
            if ok:
                matches.append(p["vaddr"] + cand)

    if len(matches) != 1:
        raise SystemExit(
            f"{linked.path}: expected 1 masked pattern match for stripped {entry} in RX segments, found {len(matches)}"
        )
    return matches[0]


def check_linked_elf(
    ref,
    linked,
    entry="sphincs_verify",
    expected_count=6,
    allow_stripped=False,
    require_relro=True,
    allow_aarch64_adrp_relax=False,
):
    if linked.machine != ref.machine:
        raise SystemExit(f"{linked.path}: machine {linked.machine:#x} != expected {ref.machine:#x}")

    if linked.has_textrel:
        raise SystemExit(f"{linked.path}: DT_TEXTREL/DF_TEXTREL is forbidden")
    if linked.dyn_errors:
        raise SystemExit(f"{linked.path}: PT_DYNAMIC error: {'; '.join(linked.dyn_errors)}")

    stack_flags = linked.gnu_stack_flags()
    if stack_flags is None:
        raise SystemExit(f"{linked.path}: missing or duplicate PT_GNU_STACK (defaults to executable stack)")
    if stack_flags & PF_X:
        raise SystemExit(f"{linked.path}: PT_GNU_STACK is executable (flags={stack_flags:#x})")

    entry_aliases = (entry, f"__leanvm_proved_{entry}")
    # Confirm sphincs_verify (and its prefixed alias) is not exported dynamically.
    exported = [s for s in linked.dynsyms if s["name"] in entry_aliases and s["shndx"] != SHN_UNDEF]
    if exported:
        raise SystemExit(f"{linked.path}: {entry} is exported in .dynsym (must be hidden/local)")

    # Confirm proved memcpy/memset are not defined/exported in .dynsym.
    for helper in ("memcpy", "memset"):
        exp_helper = [s for s in linked.dynsyms if s["name"] == helper and s["shndx"] != SHN_UNDEF]
        if exp_helper:
            raise SystemExit(f"{linked.path}: {helper} is exported in .dynsym (must not be globally interposed)")

    if linked.syms:
        entry_syms = [s for s in linked.syms if s["name"] in entry_aliases and s["shndx"] != SHN_UNDEF]
        if len(entry_syms) != 1:
            raise SystemExit(f"{linked.path}: expected 1 defined {entry} in .symtab, found {len(entry_syms)}")
        entry_vaddr = entry_syms[0]["value"]
    elif allow_stripped:
        entry_vaddr = _find_stripped_entry(
            ref, linked, entry, allow_aarch64_adrp_relax=allow_aarch64_adrp_relax
        )
    else:
        raise SystemExit(
            f"{linked.path}: missing .symtab (binary is stripped); pass --allow-stripped to locate {entry} by pattern"
        )

    ref_fns = ref.ref_functions()
    if entry not in ref_fns:
        raise SystemExit(f"{ref.path}: missing {entry}")

    checked_funcs = {}
    checked_rodata = set()
    checked_got = set()
    relaxed_adrp_count = 0
    errors = []

    def verify_func(name, vaddr):
        if name.endswith(PANIC_SUFFIXES):
            return
        if name in checked_funcs:
            if checked_funcs[name] != vaddr:
                errors.append(f"{name}: linked at multiple addresses {checked_funcs[name]:#x} and {vaddr:#x}")
            return
        if name not in ref_fns:
            errors.append(f"{name}: not in reference object {ref.path}")
            return
        checked_funcs[name] = vaddr

        # Check binding of memcpy/memset in linked .symtab (when present)
        if linked.syms and name in ("memcpy", "memset"):
            at_addr = [s for s in linked.syms_at_vaddr(vaddr) if s["name"] == name]
            if not at_addr:
                errors.append(f"{name} at {vaddr:#x}: missing local symbol in .symtab")
            elif any(s["bind"] != STB_LOCAL for s in at_addr):
                errors.append(f"{name} at {vaddr:#x}: expected STB_LOCAL binding, got {at_addr}")

        shndx = ref_fns[name]
        rsym = [s for s in ref.syms if s["name"] == name and s["shndx"] == shndx and s["value"] == 0]
        rbytes_full = ref.secs[shndx]["data"]
        rsize = rsym[0]["size"] if rsym and rsym[0]["size"] else len(rbytes_full)
        rbytes = rbytes_full[:rsize]
        rrels = {o: entries for o, entries in ref.sec_relocs.get(shndx, {}).items() if o < rsize}

        try:
            lbytes, flags = linked.read_vaddr(vaddr, rsize)
        except ValueError as exc:
            errors.append(f"{name}: {exc}")
            return
        if (flags & PF_X) == 0:
            errors.append(f"{name} at {vaddr:#x}: code segment is not executable (flags={flags:#x})")
        if flags & PF_W:
            errors.append(f"{name} at {vaddr:#x}: code segment is writable (W^X violation, flags={flags:#x})")
        overlap = linked.has_dyn_reloc_in_range(vaddr, rsize)
        if overlap is not None:
            errors.append(f"{name} at {vaddr:#x}: dynamic relocation at {overlap:#x} overlaps verified code")

        if ref.machine == EM_X86_64:
            verify_x64_func(name, vaddr, rbytes, lbytes, rrels)
        elif ref.machine == EM_AARCH64:
            verify_arm64_func(name, vaddr, rbytes, lbytes, rrels)
        else:
            errors.append(f"unsupported machine {ref.machine:#x}")

    def verify_rodata(fn_name, off, ref_shndx, target_vaddr, target_offset):
        sec = ref.secs[ref_shndx]
        base_vaddr = target_vaddr - target_offset
        try:
            actual, flags = linked.read_vaddr(base_vaddr, len(sec["data"]))
        except ValueError as exc:
            errors.append(f"{fn_name}+{off:#x}: rodata {sec['name']}: {exc}")
            return
        if sec["name"].startswith(".data.rel.ro"):
            if require_relro and (flags & PF_W) and not linked.in_relro(base_vaddr, len(sec["data"])):
                errors.append(f"{fn_name}+{off:#x}: writable {sec['name']} at {base_vaddr:#x} not in PT_GNU_RELRO")
            # Relocated read-only metadata (e.g. panic::Location structs holding string pointers).
            # Check all non-relocated bytes against the reference section.
            sec_rels = ref.sec_relocs.get(ref_shndx, {})
            masked = bytearray(len(sec["data"]))
            for roff in sec_rels:
                for k in range(8):
                    if roff + k < len(masked):
                        masked[roff + k] = 1
            for i in range(len(sec["data"])):
                if not masked[i] and actual[i] != sec["data"][i]:
                    errors.append(
                        f"{fn_name}+{off:#x}: {sec['name']}+{i:#x} mismatch at {base_vaddr:#x}"
                    )
                    return
            checked_rodata.add((sec["name"], base_vaddr, len(sec["data"])))
            return
        if flags & PF_W:
            errors.append(f"{fn_name}+{off:#x}: rodata {sec['name']} at {base_vaddr:#x} is writable")
        overlap = linked.has_dyn_reloc_in_range(base_vaddr, len(sec["data"]))
        if overlap is not None:
            errors.append(f"{fn_name}+{off:#x}: dynamic relocation at {overlap:#x} overlaps rodata {sec['name']}")
        if actual != sec["data"]:
            errors.append(f"{fn_name}+{off:#x}: rodata {sec['name']} bytes at {base_vaddr:#x} do not match reference")
            return
        checked_rodata.add((sec["name"], base_vaddr, len(sec["data"])))

    def verify_x64_func(name, vaddr, rbytes, lbytes, rrels):
        masked = bytearray(len(rbytes))
        for off in rrels:
            for k in range(4):
                if off + k < len(masked):
                    masked[off + k] = 1

        for i in range(len(rbytes)):
            if not masked[i] and rbytes[i] != lbytes[i]:
                errors.append(
                    f"{name}+{i:#x}: byte mismatch (linked {lbytes[i:i + 8].hex()} != ref {rbytes[i:i + 8].hex()}; "
                    f"possible linker relaxation?)"
                )
                break

        for off, entries in sorted(rrels.items()):
            if len(entries) != 1:
                errors.append(f"{name}+{off:#x}: expected 1 relocation, got {len(entries)}")
                continue
            rtype, symidx, addend = entries[0]
            disp32, = struct.unpack_from("<i", lbytes, off)
            target = ref.ref_target(symidx, addend)

            if rtype in (R_X86_64_GOTPCREL, R_X86_64_GOTPCRELX, R_X86_64_REX_GOTPCRELX):
                if target[0] != "func":
                    errors.append(f"{name}+{off:#x}: unexpected GOT target {target}")
                    continue
                callee = target[1]
                got_vaddr = vaddr + off + disp32 - addend
                try:
                    slot_bytes, got_flags = linked.read_vaddr(got_vaddr, 8)
                except ValueError as exc:
                    errors.append(f"{name}+{off:#x}: GOT slot {got_vaddr:#x}: {exc}")
                    continue
                if require_relro and (got_flags & PF_W) and not linked.in_relro(got_vaddr, 8):
                    errors.append(
                        f"{name}+{off:#x}: writable GOT slot {got_vaddr:#x} for {callee} is not covered by PT_GNU_RELRO"
                    )
                    continue
                if linked.etype == ET_DYN:
                    dyn = linked.dyn_relocs.get(got_vaddr)
                    if dyn is None:
                        errors.append(
                            f"{name}+{off:#x}: GOT slot {got_vaddr:#x} for {callee} has no dynamic relocation"
                        )
                        continue
                    dtype, dsym, daddend = dyn
                    if dtype != R_X86_64_RELATIVE or dsym != 0:
                        errors.append(
                            f"{name}+{off:#x}: GOT slot {got_vaddr:#x} for {callee} uses reloc type {dtype} "
                            f"(expected R_X86_64_RELATIVE)"
                        )
                        continue
                    target_vaddr = daddend
                elif linked.etype == ET_EXEC:
                    if got_vaddr in linked.dyn_relocs:
                        errors.append(
                            f"{name}+{off:#x}: static EXEC GOT slot {got_vaddr:#x} has dynamic reloc"
                        )
                        continue
                    target_vaddr, = struct.unpack("<Q", slot_bytes)
                else:
                    errors.append(f"{name}+{off:#x}: unsupported ELF type {linked.etype}")
                    continue
                checked_got.add((callee, got_vaddr, target_vaddr))
                verify_func(callee, target_vaddr)

            elif rtype in (R_X86_64_PLT32, R_X86_64_PC32):
                if target[0] == "func":
                    callee, sym_addend = target[1], target[2]
                    # For call/jmp, ref addend is -4; S = P + disp32 - A.
                    target_vaddr = vaddr + off + disp32 - addend
                    if sym_addend != addend:
                        errors.append(f"{name}+{off:#x}: unexpected func addend {sym_addend} vs {addend}")
                    verify_func(callee, target_vaddr)
                elif target[0] == "data":
                    ref_shndx, sec_off_plus_a = target[1], target[2]
                    # On x86-64 RIP-relative data access, effective address is P + 4 + disp32 = S + (A + 4).
                    target_vaddr = vaddr + off + 4 + disp32
                    verify_rodata(name, off, ref_shndx, target_vaddr, sec_off_plus_a + 4)
                else:
                    errors.append(f"{name}+{off:#x}: unresolved target {target}")
            else:
                errors.append(f"{name}+{off:#x}: unsupported x86-64 relocation type {rtype}")

    def verify_arm64_func(name, vaddr, rbytes, lbytes, rrels):
        nonlocal relaxed_adrp_count
        if len(rbytes) % 4 != 0:
            errors.append(f"{name}: AArch64 size {len(rbytes)} not 4-byte aligned")
            return
        # Track ADRP resolved pages by destination register for pairing with LO12 relocs.
        adrp_pages = {}
        pending_relaxed_adrp = None  # (rd, off, target) that MUST be consumed at off + 4
        for off in range(0, len(rbytes), 4):
            if pending_relaxed_adrp is not None and pending_relaxed_adrp[1] + 4 != off:
                errors.append(
                    f"{name}+{pending_relaxed_adrp[1]:#x}: relaxed ADRP NOP not immediately followed by ADR"
                )
                pending_relaxed_adrp = None
            rw, = struct.unpack_from("<I", rbytes, off)
            lw, = struct.unpack_from("<I", lbytes, off)
            entries = rrels.get(off)
            if not entries:
                if pending_relaxed_adrp is not None:
                    errors.append(
                        f"{name}+{pending_relaxed_adrp[1]:#x}: relaxed ADRP NOP not immediately followed by ADR"
                    )
                    pending_relaxed_adrp = None
                if rw != lw:
                    errors.append(f"{name}+{off:#x}: word {lw:#010x} != ref {rw:#010x}")
                    break
                continue
            if len(entries) != 1:
                errors.append(f"{name}+{off:#x}: expected 1 relocation, got {len(entries)}")
                continue
            rtype, symidx, addend = entries[0]
            target = ref.ref_target(symidx, addend)
            if rtype in (R_AARCH64_CALL26, R_AARCH64_JUMP26):
                if (rw & 0xFC000000) != (lw & 0xFC000000):
                    errors.append(f"{name}+{off:#x}: branch opcode {lw:#010x} != ref {rw:#010x}")
                    continue
                if target[0] != "func":
                    errors.append(f"{name}+{off:#x}: unexpected branch target {target}")
                    continue
                imm26 = sign_extend(lw & 0x03FFFFFF, 26)
                target_vaddr = vaddr + off + imm26 * 4
                verify_func(target[1], target_vaddr)
            elif rtype == R_AARCH64_ADR_PREL_PG_HI21:
                if allow_aarch64_adrp_relax and lw == 0xD503201F:
                    # lld relaxed ADRP xD, sym + ADD xD, xD, :lo12:sym into NOP + ADR xD, sym.
                    # Invalidate any stale adrp_pages entry for rd and require ADR at off + 4.
                    rd = rw & 0x1F
                    adrp_pages.pop(rd, None)
                    pending_relaxed_adrp = (rd, off, target)
                    continue
                if (rw & 0x9F00001F) != (lw & 0x9F00001F):
                    errors.append(f"{name}+{off:#x}: ADRP opcode/rd {lw:#010x} != ref {rw:#010x}")
                    continue
                rd = lw & 0x1F
                immlo = (lw >> 29) & 0x3
                immhi = (lw >> 5) & 0x7FFFF
                imm21 = sign_extend((immhi << 2) | immlo, 21)
                page = ((vaddr + off) & ~0xFFF) + (imm21 << 12)
                adrp_pages[rd] = (page, target)
            elif rtype in AARCH64_LO12_SHIFT:
                if (
                    allow_aarch64_adrp_relax
                    and rtype == R_AARCH64_ADD_ABS_LO12_NC
                    and (lw & 0x9F000000) == 0x10000000
                ):
                    rd = lw & 0x1F
                    ref_rd = rw & 0x1F
                    ref_rn = (rw >> 5) & 0x1F
                    if (
                        pending_relaxed_adrp is None
                        or rd != ref_rd
                        or rd != ref_rn
                        or rd != pending_relaxed_adrp[0]
                    ):
                        errors.append(
                            f"{name}+{off:#x}: relaxed ADR {lw:#010x} does not match ref ADD rd/rn (ref {rw:#010x})"
                        )
                        pending_relaxed_adrp = None
                        continue
                    _, adrp_off, adrp_target = pending_relaxed_adrp
                    pending_relaxed_adrp = None
                    if adrp_off + 4 != off or adrp_target != target:
                        errors.append(
                            f"{name}+{off:#x}: relaxed ADR target/pair mismatch (adrp at +{adrp_off:#x})"
                        )
                        continue
                    immlo = (lw >> 29) & 0x3
                    immhi = (lw >> 5) & 0x7FFFF
                    imm21 = sign_extend((immhi << 2) | immlo, 21)
                    target_vaddr = vaddr + off + imm21
                    relaxed_adrp_count += 1
                    if target[0] == "data":
                        verify_rodata(name, off, target[1], target_vaddr, target[2])
                    elif target[0] == "func":
                        verify_func(target[1], target_vaddr)
                    else:
                        errors.append(f"{name}+{off:#x}: unresolved relaxed ADR target {target}")
                    continue
                if pending_relaxed_adrp is not None:
                    errors.append(
                        f"{name}+{pending_relaxed_adrp[1]:#x}: relaxed ADRP NOP not followed by ADR"
                    )
                    pending_relaxed_adrp = None
                if (rw & 0xFFC003FF) != (lw & 0xFFC003FF):
                    errors.append(f"{name}+{off:#x}: LO12 opcode/regs {lw:#010x} != ref {rw:#010x}")
                    continue
                rn = (lw >> 5) & 0x1F
                if rn not in adrp_pages:
                    errors.append(f"{name}+{off:#x}: LO12 reloc on x{rn} without preceding ADRP")
                    continue
                page, adrp_target = adrp_pages[rn]
                if adrp_target != target:
                    errors.append(f"{name}+{off:#x}: LO12 target {target} != ADRP target {adrp_target}")
                    continue
                imm12 = (lw >> 10) & 0xFFF
                target_vaddr = page + (imm12 << AARCH64_LO12_SHIFT[rtype])
                if target[0] == "data":
                    verify_rodata(name, off, target[1], target_vaddr, target[2])
                elif target[0] == "func":
                    verify_func(target[1], target_vaddr)
                else:
                    errors.append(f"{name}+{off:#x}: unresolved LO12 target {target}")
            else:
                errors.append(f"{name}+{off:#x}: unsupported AArch64 relocation type {rtype}")
        if pending_relaxed_adrp is not None:
            errors.append(f"{name}: unpaired relaxed ADRP NOP at +{pending_relaxed_adrp[1]:#x}")

    verify_func(entry, entry_vaddr)

    if len(checked_funcs) != expected_count:
        errors.append(
            f"expected {expected_count} verified functions, checked {len(checked_funcs)}: {sorted(checked_funcs)}"
        )

    if errors:
        for e in errors:
            print(f"FAIL {linked.path}: {e}", file=sys.stderr)
        return False

    extra = f", {relaxed_adrp_count} AArch64 ADRP+ADD->NOP+ADR pairs verified" if relaxed_adrp_count else ""
    print(
        f"OK {linked.path}: {len(checked_funcs)} functions byte-identical, "
        f"{len(checked_rodata)} rodata sections verified, "
        f"{len(checked_got)} GOT slots R_X86_64_RELATIVE/local{extra}"
    )
    return True


def main():
    parser = argparse.ArgumentParser(description="Verify linked ELF files against proved leanSPHINCS assembly")
    parser.add_argument("--arch", required=True, choices=("x86_64", "aarch64"))
    parser.add_argument("--scheme", default="sphincs", choices=sorted(SCHEMES), help="Verifier to check")
    parser.add_argument("--asm", help="Path to signatures-{arch}.s")
    parser.add_argument("--clang", default=os.environ.get("CLANG", "clang"))
    parser.add_argument(
        "--allow-stripped",
        action="store_true",
        help="Locate the entry via unique masked byte pattern when .symtab is stripped",
    )
    parser.add_argument(
        "--allow-writable-got",
        action="store_true",
        help="Do not require PT_GNU_RELRO coverage on writable x86-64 GOT slots",
    )
    parser.add_argument(
        "--allow-aarch64-adrp-relax",
        action="store_true",
        help="Allow verified AArch64 lld ADRP+ADD -> NOP+ADR pairs (e.g. cargo-zigbuild where zig cc rejects --no-relax)",
    )
    parser.add_argument("elfs", nargs="+", help="Linked ELF files to verify")
    args = parser.parse_args()

    repo_root = pathlib.Path(__file__).resolve().parents[3]
    asm_path = (
        pathlib.Path(args.asm)
        if args.asm
        else repo_root / "formal/lean_sig_asm/rustc/asm" / f"signatures-{args.arch}.s"
    )
    if not asm_path.is_file():
        raise SystemExit(f"reference assembly not found: {asm_path}")

    target = f"{args.arch}-unknown-linux-musl"
    with tempfile.TemporaryDirectory() as tmp:
        ref_obj = pathlib.Path(tmp) / f"ref-{args.arch}.o"
        subprocess.run(
            [args.clang, f"--target={target}", "-c", str(asm_path), "-o", str(ref_obj)],
            check=True,
        )
        ref = Elf(ref_obj)
        ok = True
        for path in args.elfs:
            linked = Elf(path)
            if not check_linked_elf(
                ref,
                linked,
                **SCHEMES[args.scheme],
                allow_stripped=args.allow_stripped,
                require_relro=not args.allow_writable_got,
                allow_aarch64_adrp_relax=args.allow_aarch64_adrp_relax,
            ):
                ok = False
    if not ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
