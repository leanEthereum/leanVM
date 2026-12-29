#!/usr/bin/env python3
"""Mutation tests of `rodata-closure.py --check` on the pinned assembly and the Lean's dump.

Usage: rodata-closure-test.py ASM DUMP
  DUMP: the output of `dump-tables` followed by that of `lake env lean --run cli/DumpJumpTables.lean` (as `rodata.sh`
  joins them)

Each case changes one input (the assembly, the dump or `rodata-contracts.json`), runs the check with
`--fail-on-missing` and expects its exit status and a phrase of its report. The cases:

* the base inputs pass;
* jump tables: a Lean target changed, a Lean target dropped, an extra, a missing, a foreign and a reordered assembly entry,
  a table twice in the assembly, a Lean target outside the table's function, a directive-index target that is not a
  label, a `.LJTI` label the Lean names with no table, the same in a source literal only, and the config's
  `jump_tables` missing, short of one, with an extra or a doubled label, or with `targets`;
* the inventory's jump tables: an unstated one with its entry passes; one an ingested function reads that no entry lists, an
  entry twice, without a note, of another function, of a table that no ingested function reads or that a hypothesis states,
  a label in a generated module that is neither stated nor listed, and one that a module outside the generated ones names;
* table lists: a Lean list with a label no contract states, a list the config names that the dump lacks, no dump;
* `assumes`, on lane B's fixture (`rodata-closure-fixtures/lane-b-9fe3bfaa40.json`, its values read from 9fe3bfaa40 as
  its `derivation` says): `place_value` clean, and failing with a lane B list no contract names or with `.LCPI195_0`
  at 16; `segments::run` not clean, its 85 missing labels the 5 direct reads the fixture lists and 80 others; clean
  without `assumes` (85 missing); with its callees assumed but no entries for them (MISSING), exactly the 5 direct
  reads still missing and none of the 80; with entries not clean (OUT OF SCOPE), with clean entries that fail
  (FAILING); and the rule on synthetic results (covered, a cycle).
"""

import contextlib
import copy
import importlib.util
import io
import json
import os
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("rodata_closure", os.path.join(HERE, "rodata-closure.py"))
rc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rc)

with open(os.path.join(HERE, "rodata-contracts.json"), encoding="utf-8") as f:
    CFG = json.load(f)


def check(asm, cfg: dict, dump: list[str] | None) -> tuple[int, str]:
    """The check's exit status and report (stdout and stderr) on `asm` (an `Asm`), `cfg` and the dump's lines."""
    with tempfile.TemporaryDirectory() as d:
        cp = os.path.join(d, "contracts.json")
        with open(cp, "w", encoding="utf-8") as f:
            json.dump(cfg, f)
        out, err = io.StringIO(), io.StringIO()
        try:
            lean = rc.Lean(rc.DEFAULT_LEAN)
            if dump is not None:
                dp = os.path.join(d, "tables.tsv")
                with open(dp, "w", encoding="utf-8") as f:
                    f.write("\n".join(dump) + "\n")
                lean.load_dump(dp)
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                code = rc.mode_check(asm, lean, cp, None, False, True)
        except SystemExit as e:
            return 1, out.getvalue() + err.getvalue() + str(e)
        return code, out.getvalue() + err.getvalue()


def asm_with(lines: list[str], d: str):
    p = os.path.join(d, "mutated.s")
    with open(p, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    return rc.Asm(p)


def jt_line(dump: list[str], label: str, src_part: str = "") -> int:
    return next(i for i, ln in enumerate(dump) if ln.startswith("@jt\t") and ln.split("\t")[2] == label
                and src_part in ln.split("\t")[1])


def set_targets(dump: list[str], label: str, f) -> list[str]:
    out = list(dump)
    i = jt_line(out, label)
    tag, src, lab, _, ts = out[i].split("\t")
    new = f(ts.split(" "))
    out[i] = "\t".join([tag, src, lab, str(len(new)), " ".join(new)])
    return out


def main() -> int:
    if len(sys.argv) != 3:
        print(__doc__, file=sys.stderr)
        return 2
    asm_path, dump_path = sys.argv[1:]
    with open(asm_path, encoding="utf-8", errors="replace") as f:
        text = f.read().split("\n")
    with open(dump_path, encoding="utf-8") as f:
        dump = [ln for ln in f.read().split("\n") if ln]
    asm = rc.Asm(asm_path)
    results: list[tuple[str, bool, str]] = []

    def case(name: str, got: tuple[int, str], rc_want: int, phrase: str | None = None) -> str:
        code, rep = got
        ok = code == rc_want and (phrase is None or phrase in rep)
        why = "" if ok else " | " + " | ".join(
            ln.strip() for ln in rep.split("contracts expected clean are not:", 1)[-1].splitlines()[1:7])
        results.append((name, ok, f"rc {code}, want {rc_want}" + (f", phrase {phrase!r}" if phrase else "") + why))
        return rep

    def no_jt(label):
        c = copy.deepcopy(CFG)
        c["jump_tables"] = [t for t in c["jump_tables"] if t["label"] != label]
        return c

    case("base", check(asm, CFG, dump), 0)

    # Jump tables: the Lean's side (the dump).
    case("Lean: .LJTI11_0's last target to block 9",
         check(asm, CFG, set_targets(dump, ".LJTI11_0", lambda ts: ts[:-1] + [".LIsaRHintHashMap_9"])), 1,
         "different targets")
    case("Lean: .LJTI11_0 with 15 targets", check(asm, CFG, set_targets(dump, ".LJTI11_0", lambda ts: ts[:-1])), 1,
         "extra entries")
    case("Lean: an image list's .LJTI469_0 target to block 4",
         check(asm, CFG, set_targets(dump, ".LJTI469_0", lambda ts: [".LLayoutOffsetCoords_4"] + ts[1:])), 1,
         "different targets")
    case("Lean: a .LJTI12_0 target in another function",
         check(asm, CFG, set_targets(dump, ".LJTI12_0", lambda ts: [".LIsaRHintHashMap_2"] + ts[1:])), 1,
         "not blocks of function 12")
    case("Lean: a .LJTI20_0 directive-index target that is not a label",
         check(asm, CFG, set_targets(dump, ".LJTI20_0", lambda ts: ["?directive13"] + ts[1:])), 1,
         "not blocks of function 20")
    case("Lean: a .LJTI label named with no table",
         check(asm, CFG, dump + ["@jtlabel\t.LJTI77_0\tFixture.decl"]), 1,
         "`.LJTI77_0`: named by `Fixture.decl`")
    gone = [ln for ln in dump if not (ln.startswith("@jt\t") and ln.split("\t")[2] == ".LJTI506_0")]
    case("Lean: .LJTI506_0's hypothesis gone, its label still named", check(asm, CFG, gone), 1,
         "`.LJTI506_0`: named by")
    case("Lean drift: .LJTI506_0 no longer stated, the config still lists it", check(asm, CFG, gone), 1,
         "config `jump_tables` `.LJTI506_0`: no jump-table hypothesis")

    # Jump tables: the assembly's side.
    with tempfile.TemporaryDirectory() as d:
        i11 = text.index(".LJTI11_0:")
        i18 = text.index(".LJTI18_0:")
        mut = text[:i11 + 17] + ["\t.long\t.LBB11_11-.LJTI11_0"] + text[i11 + 17:]
        case("asm: a 17th .LJTI11_0 entry", check(asm_with(mut, d), CFG, dump), 1, "extra entries")
        mut = text[:i11 + 16] + text[i11 + 17:]
        case("asm: .LJTI11_0's last entry missing", check(asm_with(mut, d), CFG, dump), 1, "entries missing")
        mut = list(text)
        mut[i11 + 1] = "\t.long\t.LBB12_8-.LJTI11_0"
        case("asm: a .LJTI11_0 entry in another function", check(asm_with(mut, d), CFG, dump), 1,
             "different targets")
        mut = list(text)
        mut[i18 + 1], mut[i18 + 2] = mut[i18 + 2], mut[i18 + 1]
        case("asm: two .LJTI18_0 entries swapped", check(asm_with(mut, d), CFG, dump), 1, "entries reordered")
        mut = text + text[i18:i18 + 17]
        case("asm: .LJTI18_0 twice", check(asm_with(mut, d), CFG, dump), 1, "2 jump tables under the label")

    # Jump tables: the config's side.
    c = copy.deepcopy(CFG)
    del c["jump_tables"]
    case("config: no jump_tables key", check(asm, c, dump), 1, "with no config `jump_tables` entry")
    case("config: no .LJTI506_0 entry", check(asm, no_jt(".LJTI506_0"), dump), 1,
         "`.LJTI506_0`: a jump table the Lean states, with no config")
    c = copy.deepcopy(CFG)
    c["jump_tables"].append({"label": ".LJTI999_0", "note": "fixture"})
    case("config: an extra label", check(asm, c, dump), 1, "`.LJTI999_0`: no jump-table hypothesis")
    c = copy.deepcopy(CFG)
    c["jump_tables"].append(dict(c["jump_tables"][0]))
    case("config: a label twice", check(asm, c, dump), 1, "lists `.LJTI11_0` twice")
    c = copy.deepcopy(CFG)
    c["jump_tables"][0]["targets"] = [11] * 16
    case("config: targets in the config", check(asm, c, dump), 1, "has `targets`")

    # A `.LJTI` literal in a source the dump does not import.
    with tempfile.TemporaryDirectory() as d:
        with open(os.path.join(d, "Stray.lean"), "w", encoding="utf-8") as f:
            f.write('def strayJt : Label := ".LJTI77_0"\n')
        lean = rc.Lean(rc.DEFAULT_LEAN)
        dp = os.path.join(d, "tables.tsv")
        with open(dp, "w", encoding="utf-8") as f:
            f.write("\n".join(dump) + "\n")
        lean.load_dump(dp)
        names = rc.function_numbers(asm_path, os.path.join(HERE, "prover-names.txt"))
        _, bad = rc.check_jump_tables(asm, lean, CFG["jump_tables"], names, rc.source_jt_labels([d]))
        results.append(("source: a .LJTI literal no hypothesis of the dump states",
                        any("`.LJTI77_0`: named at" in b for b in bad), f"{len(bad)} failures"))

    # The jump tables of the inventory that no hypothesis states. The Lean states each one that an ingested function
    # reads, so the cases take one out of the stated ones, with an entry of its own.
    unstated = {"label": ".LJTI66_0", "function": "FmtPad", "note": "fixture"}
    lean_stated = {lab for _, lab, _ in lean.jts}
    read = rc.read_jump_tables(asm, os.path.join(HERE, "prover-names.txt"))

    def inv(name, f, phrase):
        ts = [dict(unstated)]
        f(ts)
        _, bad = rc.check_inventory_jump_tables(lean_stated - {unstated["label"]}, ts, read, {})
        results.append((name, len(bad) == 1 and phrase in bad[0] if phrase else not bad, f"{bad}"))
    results.append(("inventory: the Lean states the fixture's table", unstated["label"] in lean_stated, unstated["label"]))
    inv("inventory: an unstated table with its entry", lambda ts: None, None)
    inv("inventory: a table that is read and not listed", lambda ts: ts.pop(0),
        f"`{unstated['label']}`: a jump table that the ingested")
    inv("inventory: an entry twice", lambda ts: ts.append(dict(ts[0])), "listed twice")
    inv("inventory: another function", lambda ts: ts[0].update(function="FmtWrite"), "not `FmtWrite`")
    inv("inventory: a table no ingested function reads",
        lambda ts: ts.append({"label": ".LJTI999_0", "function": "FmtPad", "note": "fixture"}),
        "`.LJTI999_0`: the ingested functions that read it are []")
    case("inventory: an entry without a note", check(asm, dict(CFG, inventory_jump_tables=[dict(unstated, note=" ")]), dump),
         1, "its fields are not")
    case("inventory: a table that a hypothesis states",
         check(asm, dict(CFG, inventory_jump_tables=[{"label": ".LJTI12_0", "function": "IsaRHintRHint",
                                                      "note": "fixture"}]), dump),
         1, "`.LJTI12_0`: a jump-table hypothesis of the Lean states it")
    with tempfile.TemporaryDirectory() as d:
        gen = os.path.join(d, "Parsed")
        os.mkdir(gen)
        with open(os.path.join(gen, "D0.lean"), "w", encoding="utf-8") as f:
            f.write('def a := ".LJTI77_0"\n')
        with open(os.path.join(d, "Proof.lean"), "w", encoding="utf-8") as f:
            f.write('def b := ".LJTI78_0"\n')
        _, bad = rc.check_inventory_jump_tables(set(), [], {}, rc.source_jt_labels([gen]))
        results.append(("inventory: an unknown label in a generated module",
                        any("`.LJTI77_0`: named at" in b for b in bad), f"{len(bad)} failures"))
        source = rc.source_jt_labels([d], gen)
        _, bad = rc.check_jump_tables(asm, lean, CFG["jump_tables"], names, source)
        results.append(("inventory: a proof module names a table and does not state it", set(source) == {".LJTI78_0"}
                        and any("named at" in b and "Proof.lean" in b for b in bad), f"{len(bad)} failures"))

    # Table lists.
    stray = asm.data[".LCPI5_0"]
    case("Lean: a list label no contract states",
         check(asm, CFG, dump + [f"strayTables\t.LCPI5_0\t16\t{len(stray['bytes'])}\t{bytes(stray['bytes']).hex()}"]),
         1, "Lean list `strayTables`: labels no contract entry states (table-specific omission): .LCPI5_0")
    case("Lean drift: a list the config names is not in the dump",
         check(asm, CFG, [ln for ln in dump if not ln.startswith("oodTables\t")]), 1, "'oodTables' is not in the dump")
    case("no dump", check(asm, CFG, None), 1, "no dump of the Lean")

    # `assumes`, on lane B's fixture.
    with open(os.path.join(HERE, "rodata-closure-fixtures", "lane-b-9fe3bfaa40.json"), encoding="utf-8") as f:
        fx = json.load(f)
    lean0 = rc.Lean(rc.DEFAULT_LEAN)

    def lines_of(name: str, align: dict[str, int] = fx["lean_align"]) -> list[str]:
        """The dump's lines of lane B's list `name` as its dump-tables prints them: its Lean alignments, and the
        assembly's bytes (the cases test the closure and `assumes`, not the bytes)."""
        out = []
        for lab in fx["lean_lists"][name]:
            b = bytes(asm.data[lab]["bytes"])
            out.append(f"{name}\t{lab}\t{align.get(lab, 1)}\t{len(b)}\t{b.hex()}")
        return out
    pv_dump = dump + lines_of("placeValueTables")
    fdump = pv_dump + lines_of("runRoData")

    def missing_of(rep: str, name: str) -> set[str]:
        """The labels the report lists as missing from contract `name`'s lists."""
        block = section(rep, name).split("**missing from the lists: ", 1)[1].split("\n- ", 1)[0]
        return {ln.split("`")[1] for ln in block.splitlines() if ln.startswith("  - `")}

    def fixture(*entries) -> dict:
        c = copy.deepcopy(CFG)
        for e in entries:
            e = copy.deepcopy(e)
            e["entry"] = fx["lean_labels"][e.pop("entry_def")]
            e.pop("lean")
            c["contracts"].append(e)
        return c

    run_e, pv_e = fx["contracts"]

    def section(rep: str, name: str) -> str:
        return rep.split(f"## {name}\n", 1)[1].split("\n## ", 1)[0]

    case("fixture: place_value clean", check(asm, fixture(pv_e), pv_dump), 0)
    case("fixture: a lane B list no contract names fails", check(asm, fixture(pv_e), fdump), 1,
         "Lean list `runRoData`: labels no contract entry states (table-specific omission): "
         ".LCPI485_0, .LCPI485_1, .LCPI485_2")
    case("fixture: place_value with .LCPI195_0 at 16, not 32, fails",
         check(asm, fixture(pv_e), dump + lines_of("placeValueTables", {".LCPI195_0": 16})), 1,
         "isa::keccak::place_value: 0 missing (), 1 alignment mismatches")
    rep = case("fixture: segments::run not clean", check(asm, fixture(run_e, pv_e), fdump), 0)
    own_missing = section(rep, "cpu::segments::run").split("**missing from the lists: ", 1)[1].split("**")[0]
    direct = set(fx["direct_reads"])
    without = missing_of(rep, "cpu::segments::run")
    callee_only = without - direct
    results.append(("fixture: without assumes, the 5 direct reads and 80 callee-only labels are missing",
                    direct <= without and len(without) == int(own_missing) == 85 and len(callee_only) == 80,
                    f"{len(without)} missing, {len(direct & without)} of the 5 direct, {len(callee_only)} others"))
    seg = asm.resolve(fx["lean_labels"]["segRunLabel"])
    stops = lean0.stops()
    callees = sorted(g for g in asm.calls[seg] if g not in stops and g in asm.reads
                     and asm.labels_of(asm.closure(g, False, stops)[0]))
    clean_run = dict(run_e, clean=True)
    case("fixture: segments::run clean, no assumes", check(asm, fixture(clean_run, pv_e), fdump), 1,
         "cpu::segments::run: " + own_missing + " missing")
    assumed = dict(clean_run, assumes=callees)
    rep = case("fixture: segments::run assumes its callees, no entries for them",
               check(asm, fixture(assumed, pv_e), fdump), 1, "MISSING: no whole-function contract entry")
    # Under `assumes` the callees' labels leave the contract; exactly the 5 direct reads stay missing.
    still = missing_of(rep, "cpu::segments::run")
    results.append(("fixture: under assumes exactly the 5 direct reads stay missing",
                    still == direct and all(lab in asm.reads[seg] for lab in still),
                    f"stay: {', '.join(sorted(still))}"))
    results.append(("fixture: under assumes none of the 80 callee-only labels stays missing",
                    len(callee_only) == 80 and not (callee_only & still), f"{len(callee_only & still)} stay"))

    def with_callees(clean: bool) -> dict:
        c = fixture(assumed, pv_e)
        c["contracts"] += [{"name": f"callee {g[:40]}", "entry": g, "tables": [], "clean": clean} for g in callees]
        return c

    case("fixture: assumed callees' entries not clean", check(asm, with_callees(False), fdump), 1, "OUT OF SCOPE")
    case("fixture: assumed callees' entries clean but failing", check(asm, with_callees(True), fdump), 1, "FAILING")

    # The rule on synthetic results.
    def res(entry, clean=True, missing=(), assumed=()):
        return dict(entry=entry, clean=clean, missing=list(missing), mism=[], assumed=list(assumed), whole=True)
    _, bad = rc.check_assumes([({"name": "a"}, res("A", assumed=["B"])), ({"name": "b"}, res("B"))])
    results.append(("assumes: a clean passing callee entry covers", not bad, f"{bad}"))
    _, bad = rc.check_assumes([({"name": "a"}, res("A", assumed=["B"])), ({"name": "b"}, res("B", assumed=["A"]))])
    results.append(("assumes: a cycle fails", len(bad) == 2 and all("FAILING" in b for b in bad), f"{bad}"))

    width = max(len(n) for n, _, _ in results)
    for name, ok, detail in results:
        print(f"{'PASS' if ok else 'FAIL'}  {name:<{width}}  {detail}")
    failed = sum(not ok for _, ok, _ in results)
    print(f"{len(results) - failed}/{len(results)} cases pass; segments::run assumes {len(callees)} callees, "
          f"{own_missing} labels missing without them")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
