#!/usr/bin/env python3
"""Translate a checked VM ELF and its ASLR snapshot into a kernel-checked x86-64 Host.

The generated Lean checks placement and the captured address geometry, register ABI and sparse
entry memory. Hardware, not the kernel, ran this proof. In particular this does not assert that
the caller's captured prepared program equals `prepare bytecode`, or normalize the VM verifier.
"""

import argparse
import json
from pathlib import Path

CHUNK_BYTES = 8192
WIDTHS_PER_CHUNK = 48

CALLEE_SAVED = ("rbx", "rbp", "r12", "r13", "r14", "r15")
STATUS_BITS = {"cf": 0, "pf": 2, "af": 4, "zf": 6, "sf": 7, "of": 11}


def lean_list(items):
    return "[" + ", ".join(items) + "]"


def registers(regs):
    return ", ".join(f"{name} := {value:#x}" for name, value in regs.items() if name != "rip")


def status(flags):
    return ", ".join(f"{name} := {str(bool(flags & (1 << bit))).lower()}" for name, bit in STATUS_BITS.items())


def snapshot_sections(out, snapshot):
    bias = snapshot["load_bias"]
    layout = snapshot["layout"]
    code = lean_list(f"{bias + a:#x}" for a in layout["codeAddrs"])
    rodata = lean_list(f"{bias + a:#x}" for a in layout["rodataAddrs"])
    got = lean_list(f'({json.dumps(name)}, {bias + a:#x})' for name, a in layout["gotAddrs"])

    def widths(row):
        pieces = []
        for i in range(0, len(row), WIDTHS_PER_CHUNK):
            part = row[i:i + WIDTHS_PER_CHUNK]
            packed = "".join(f"{n:x}" for n in reversed(part))
            pieces.append(f"widths {len(part)} 0x{packed}")
        return "List.flatten " + lean_list(pieces)

    sizes = ",\n    ".join(map(widths, layout["instrSizes"]))
    out.write(f'''private def widths : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, data => Nat.mod data 16 :: widths n (Nat.div data 16)

private def lay : X64ElfLayout where
  codeAddrs := {code}
  instrSizes := [
    {sizes}]
  rodataAddrs := {rodata}
  gotAddrs := {got}

private theorem flat_bound : (flattenDirSizes (lay.sortedSections vmX64ElfSpec)).length ≤ 65536 := by
  decide +kernel

private theorem linear_ok : VmAsm.Witness.X64.linearSecsOk (lay.sortedSections vmX64ElfSpec) = true := by
  decide +kernel

private theorem labels_unique : allDistinct ((progLabels (lay.flatProg vmX64ElfSpec)).map labelKey) = true := by
  apply distinct_of_buckets
  decide +kernel

private theorem lay_ok : lay.structuralOk vmX64ElfSpec = true :=
  VmAsm.Witness.X64.structuralOk_of_linear vmX64ElfSpec lay
    (by native_decide) (by native_decide) (by native_decide) flat_bound linear_ok labels_unique

instance host : Host := mkX64Host vmX64ElfSpec lay lay_ok

theorem livePlacement : AllPlaced ∧
    (∀ j (hj : j < vmX64ElfSpec.rodataSecs.length),
      label vmX64ElfSpec.rodataSecs[j].1 = Int64.ofNat (lay.rodataAddrs.getD j 0)) ∧
    (∀ l, Labels.gotSlot l = Int64.ofNat ((lay.lookupGot l).getD 0)) :=
  X64ElfLayout.structuralOk_layout vmX64ElfSpec lay lay_ok

''')


def snapshot_memory(out, snapshot):
    regions = snapshot["regions"]
    names = {name: f"r{i}" for i, name in enumerate(regions)}
    spans = []
    for name, r in regions.items():
        data = r["hex"]
        size = len(data) // 2
        addr = r["addr"]
        spans.append(f"({addr:#x}, {size})")
        n = names[name]
        out.write(f"private def {n}Bytes : Array String := #[\n")
        width = 2 * CHUNK_BYTES
        for start in range(0, len(data), width):
            end = min(start + width, len(data))
            chunk = data[start:end]
            out.write(f'  "{chunk if chunk.strip("0") else ""}"{"," if end < len(data) else ""}\n')
        out.write("]\n")
        out.write(f"private def {n} : Segment := segment {addr:#x} {size} {n}Bytes\n")
    out.write(f'''private def regions : List Segment := {lean_list(names.values())}
private def ranges : List (BitVec 64 × Nat) := {lean_list(spans)}

private theorem spans_eq : regions.map span = ranges := by
  simp only [regions, {", ".join(names.values())}, ranges, List.map_cons, List.map_nil, span_segment]

private theorem separated : (regions.map span).Pairwise separate := by
  rw [spans_eq]
  decide +kernel

private theorem bounded : (regions.map span).all (fun (a, n) => decide (a.toNat + n ≤ 2 ^ 64)) = true := by
  rw [spans_eq]
  decide +kernel

private def memory : DataMem := storeRegions regions

theorem liveMemory {{x : Segment}} (hx : x ∈ regions) : HoldsAt memory x.1 x.2 :=
  holdsAt_storeRegions
    (fun x hx => by
      unfold NoWrap
      exact of_decide_eq_true (List.all_eq_true.mp bounded (span x) (List.mem_map_of_mem hx)))
    separated hx

''')
    words = snapshot["ctx_words"]
    rsp, rdi = snapshot["regs_entry"]["rsp"], snapshot["regs_entry"]["rdi"]
    context = lean_list(f"{w:#x}" for w in words)
    memcpy, memset = (regions[n] for n in ("memcpy", "memset"))
    out.write(f'''theorem liveContext :
    {names["context"]}.1 = {rdi:#x} ∧
    {names["context"]}.2 = ({context} : List UInt64).flatMap wordBytes ∧
    {names["return"]}.1 = {rsp:#x} ∧
    {names["return"]}.2 = wordBytes {snapshot["ret_addr"]:#x} := by
  decide +kernel

/-- The area lengths, pointers and stack budget at the observed entry. -/
theorem liveBudgets :
    {names["context"]}.2.length = 8 * ctxWords ∧
    {names["proof"]}.1 = {words[0]:#x} ∧ {names["proof"]}.2.length = {words[1]} ∧
    {names["program"]}.1 = {words[2]:#x} ∧ {names["program"]}.2.length = 8 * {words[3]} ∧
    {names["work"]}.1 = {words[8]:#x} ∧ {names["work"]}.2.length = 8 * workWords ∧ workWords = {words[9]} ∧
    {names["stack"]}.1 = ({rsp:#x} : BitVec 64) - BitVec.ofNat 64 leanvmStackSizeX64 ∧
    {names["stack"]}.2.length = leanvmStackSizeX64 := by
  simp only [{', '.join(names[n] for n in ('context', 'proof', 'program', 'work', 'stack'))},
    segment, List.length_ofFn]
  decide +kernel

/-- The captured live GOT slots contain the proved copy routines in the shifted layout. -/
theorem liveGot :
    (lay.lookupGot "memcpy").getD 0 = {memcpy['addr']:#x} ∧
    (lay.lookupGot "memset").getD 0 = {memset['addr']:#x} ∧
    {names['memcpy']}.2 = wordBytes (lay.codeAddrs.getD {len(snapshot['layout']['codeAddrs']) - 2} 0).toUInt64 ∧
    {names['memset']}.2 = wordBytes (lay.codeAddrs.getD {len(snapshot['layout']['codeAddrs']) - 1} 0).toUInt64 := by
  decide +kernel

''')


HEADER = '''module

import Bridge.VmAsm.Statement.BinaryX64
import all VmAsm.Witness.X64.Linear
import SphincsAsm.Witness.Mem

namespace VmAsm.LiveX64

open NativeRustc.ElfWitness

-- Partition the keys before the quadratic duplicate check to keep the kernel's working set small.
private def bucket (xs : List Nat) (i : Fin 16) : List Nat :=
  xs.filter fun x => x % 16 == i.val

private theorem nodup_of_buckets (xs : List Nat)
    (h : ∀ i, (bucket xs i).Nodup) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have htail (i : Fin 16) : (bucket xs i).Nodup :=
      ((List.sublist_cons_self x xs).filter _).nodup (h i)
    let i : Fin 16 := ⟨x % 16, Nat.mod_lt _ (by native_decide)⟩
    have hhead : (x :: bucket xs i).Nodup := by
      simpa [bucket, i] using h i
    exact List.nodup_cons.mpr ⟨fun hx =>
      (List.nodup_cons.mp hhead).1 (by simp [bucket, i, hx]), ih htail⟩

private theorem distinct_of_nodup : ∀ {xs}, List.Nodup xs → allDistinct xs = true
  | [], _ => rfl
  | a :: xs, h => by
    have ⟨ha, hx⟩ := List.nodup_cons.mp h
    simp [allDistinct, ha, distinct_of_nodup hx]

private theorem distinct_of_buckets (xs : List Nat)
    (h : ∀ i, allDistinct (bucket xs i) = true) : allDistinct xs = true :=
  distinct_of_nodup (nodup_of_buckets xs (fun i => allDistinct_sound (h i)))

open NativeRustc NativeRustcX64 NativeRustcX64.BinaryBridge
open VmAsm.Statement VmAsm.Statement.X64 VmAsm.Statement.BinaryX64
open SphincsAsm.Witness (HoldsAt storeBytes holdsAt_storeBytes holdsAt_storeBytes_other)
open LeanVM.Protocol.KeccakHash (wordBytes)

private def hexDigit (n : UInt8) : Nat := if n ≤ 57 then n.toNat - 48 else n.toNat - 87
private def hexByte (s : ByteArray) (i : Nat) : UInt8 :=
  (16 * hexDigit (s[2 * i]?.getD 48) + hexDigit (s[2 * i + 1]?.getD 48)).toUInt8

private abbrev Segment := BitVec 64 × List UInt8
private def span (x : Segment) : BitVec 64 × Nat := (x.1, x.2.length)
private def separate (x y : BitVec 64 × Nat) : Prop := Apart x.1 x.2 y.1 y.2
private instance (x y : BitVec 64 × Nat) : Decidable (separate x y) :=
  inferInstanceAs (Decidable (_ ≤ _ ∨ _ ≤ _))
-- A bounded slice into a compact snapshot literal. The size proof never expands its contents.
private def segment (base : BitVec 64) (size : Nat) (chunks : Array String) : Segment :=
  (base, List.ofFn (n := size) fun i =>
    hexByte (chunks[i.val / CHUNK_BYTES]?.getD "").toUTF8 (i.val % CHUNK_BYTES))

private theorem span_segment (base : BitVec 64) (size : Nat) (chunks : Array String) :
    span (segment base size chunks) = (base, size) := by
  simp [span, segment]

private def storeRegions : List Segment → DataMem
  | [] => ∅
  | x :: xs => storeBytes (storeRegions xs) x.1 x.2

private theorem holdsAt_storeRegions {rs : List Segment}
    (hb : ∀ x ∈ rs, NoWrap x.1 x.2.length) (hd : (rs.map span).Pairwise separate)
    {x : Segment} (hx : x ∈ rs) : HoldsAt (storeRegions rs) x.1 x.2 := by
  induction rs with
  | nil => cases hx
  | cons y ys ih =>
    have hy := hb y List.mem_cons_self
    have hb' : ∀ z ∈ ys, NoWrap z.1 z.2.length :=
      fun z hz => hb z (List.mem_cons_of_mem _ hz)
    have ⟨hsep, htail⟩ := List.pairwise_cons.mp hd
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact holdsAt_storeBytes _ _ _ (by unfold NoWrap at hy; omega)
    · have hxy := hsep (span x) (List.mem_map_of_mem hx')
      exact holdsAt_storeBytes_other (ih hb' htail hx') (hb' _ hx') hy (Or.symm hxy)

'''.replace("CHUNK_BYTES", str(CHUNK_BYTES))


def snapshot_registers(out, snapshot):
    entry, exit_ = (snapshot[f"regs_{what}"] for what in ("entry", "exit"))
    eflags, xflags = (snapshot[f"eflags_{what}"] for what in ("entry", "exit"))
    saved = " ∧\n    ".join(f"init.regs.{r} = observedReturn.regs.{r}" for r in CALLEE_SAVED)
    ret = snapshot["ret_addr"]

    def zmms(when):
        return ", ".join(f"zmm{name[3:]} := {int.from_bytes(bytes.fromhex(data), 'little'):#x}#512"
                         for name, data in snapshot[f"vectors_{when}"].items())

    out.write(f'''def init : MachineData where
  regs := {{ {registers(entry)} }}
  zmms := {{ {zmms("entry")} }}
  status := {{ {status(eflags)} }}
  df := {str(bool(eflags & (1 << 10))).lower()}
  dmem := memory

private def observedReturn : MachineData where
  regs := {{ {registers(exit_)} }}
  zmms := {{ {zmms("exit")} }}
  status := {{ {status(xflags)} }}
  df := {str(bool(xflags & (1 << 10))).lower()}

/-- The real return PC, stack pop, verdict and preserved registers/DF. -/
theorem liveAbi :
    lay.codeAddrs.getD 0 0 = {entry['rip']:#x} ∧ ({exit_['rip']:#x} : UInt64) = {ret:#x} ∧
    observedReturn.regs.rsp = init.regs.rsp + 8 ∧ observedReturn.regs.rax = 1 ∧
    {saved} ∧ init.df = observedReturn.df ∧ init.zmms = observedReturn.zmms := by
  decide +kernel

#print axioms livePlacement
#print axioms liveMemory
#print axioms liveContext
#print axioms liveBudgets
#print axioms liveGot
#print axioms liveAbi

end VmAsm.LiveX64
''')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--snapshot", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    snapshot = json.loads(args.snapshot.read_text())
    if snapshot["arch"] != "x86_64":
        parser.error("only x86-64 snapshots are supported")
    with args.out.open("w") as out:
        out.write(HEADER)
        snapshot_sections(out, snapshot)
        snapshot_memory(out, snapshot)
        snapshot_registers(out, snapshot)


if __name__ == "__main__":
    main()
