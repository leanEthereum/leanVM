import LeanVM.Cli.Placed.Print
import LeanVM.Cli.Placed.Sound
import LeanVM.Cli.Placed.Fields

/-!
# `guest-placed`: the guest's placed functions, as data the kernel checks

Run from `formal/Proofs/lean_vm`.

`lake exe guest-placed` runs the back end's placement on the guest natively and writes `Guest/Compiled/Placed/`:

* `Flags.lean`: the `KECCAK` flags the guest uses, each once;
* `Data{k}.lean`: the placed functions, function `j` (entry `j` of `guestTraced`) as `pf{j} : Placed`, its places the
  packed table `tab{j} : PlaceTable`; a module holds whole functions of at most `maxModule` instructions together, or a
  part of one larger function, whose `pf{j}` is in the last of its modules;
* `List.lean`: `placedG`, every placed function in order;
* `Emission{k}.lean`: the kernel's checks that the emission of the functions of `Data{k}` is the statement's bytecode
  (`Emitted.Ok`), a function of more than `maxSlice` instructions slice by slice (`Sound/Slices.lean`);
* `All.lean`: `guest_placed`, the whole program (`PlacedProgram`);
* `Rows{k}.lean`: `row{j}`, the table `tab{j}` is the decoder's row of function `j` (`PlaceTable.IsRow`).
* `Input.lean`: the entries of `guestTraced` by name, `tf{j}`; `Offsets.lean`: where each function starts and its frame
  size;
* `Apart{k}.lean`: `ap{j}`, the temporaries' cells and the calling convention's (`Apart.Facts`);
* `Sound{k}.lean`, `Complete{k}.lean`, `Layout{k}.lean`, `Moded{k}.lean`: the fields `sound`, `complete`, `layout`
  and `moded` of `GuestChecks`, function by function (`Cli/Placed/Fields.lean`), a large function's checks in several
  modules that do not import each other;
* `Checks.lean`: `guestChecks : GuestChecks`, once the kernel has compared the functions checked with `guestTraced`.

Nothing written is trusted: the placement is a proposal, and a wrong one fails a check. `--check` writes nothing and
fails when a file is stale. `--index` prints the data module of each function. `--one J` writes `One{J}.lean`, every
check of function `J`, in place of the fields' modules.
-/

open LeanVM.Semantics LeanVM.Core LeanVM.Compiler LeanVM.Guest.Compiled.GuestInput LeanVM.Cli

namespace GuestPlaced

def dataImports : List String :=
  [imp "Flags", "public import LeanVM.Compiler.PlaceTable", "meta import LeanVM.Guest.DataLit"]

def dataOpens : String := "LeanVM.Core LeanVM.Compiler LeanVM.Guest"

/-- The definition of a slice, none for a chain's first instructions. -/
def sliceDef (p : Piece) : String :=
  match p.slice with
  | .block b => s!"noncomputable def b{p.name} : List PStmt := data% {pBlock b}\n\n"
  | .arms _ _ as => s!"noncomputable def b{p.name} : List (List PStmt) := data% {pArms as}\n\n"
  | .head .. => ""

/-- The definitions of a function past its slices. -/
def fnDef (f : FnData) : String :=
  let body := if f.parts.isEmpty then s!"data% {pBlock f.pf.fn.body}"
    else "flatR " ++ pList (f.parts.map fun
      | .block p => s!"b{p.name}"
      | .chain n .. => s!"c{n}")
  let chains := String.join (f.parts.map fun
    | .block _ => ""
    | .chain n s _ sts =>
        let stages := String.join (sts.zipIdx.map fun (ps, k) =>
          s!"noncomputable def g{n}_{k} : List (List PStmt) := flatR {pList (ps.map fun p => s!"b{p.name}")}\n\n")
        match s with
        | .chain h j x e one sfp fs _ =>
            stages ++ s!"noncomputable def c{n} : List PStmt :=\n  \
              [.chain {pHints h} {j} {x} {e} {one} {sfp} {pNats fs}\n    \
              {pList (sts.zipIdx.map fun (_, k) => s!"g{n}_{k}")}]\n\n"
        | _ => "")
  chains ++ s!"noncomputable def body{f.j} : List PStmt := {body}\n\n" ++
    s!"noncomputable def tab{f.j} : PlaceTable := data% {pTrie toString f.tab}\n\n" ++
    s!"/-- Function {f.j}, `{f.name}`: {f.size} instructions. -/\n" ++
    s!"noncomputable def pf{f.j} : Placed := ⟨⟨{f.pf.fn.id}, body{f.j}, {f.pf.fn.frameSize}⟩, tab{f.j}.locs⟩\n\n"

/-- The data module `k`; the one that ends a function imports its slices'. -/
def dataFile (k : Nat) (m : Mod) : System.FilePath × String :=
  file s!"Data{k}" s!"The placed {span (m.fns.map (·.1.j))}{if m.ends.isEmpty then ", slices" else ""}."
    (dataImports ++ if m.ends.isEmpty then [] else m.prev.map fun i => imp s!"Data{i}") dataOpens
    (String.join (m.fns.map fun (f, ps, last) => String.join (ps.map sliceDef) ++ if last then fnDef f else ""))

/-! ## The checks -/

def resolver (f : FnData) : String := s!"(resolveOp layG {f.pc} {f.frame})"

def codeOf (f : FnData) : String := s!"Data.f{f.pf.fn.id}.chunks"

/-- The slots `fl` as `(slot, instruction)`. -/
def fillsOf (fl : List Fill) : List (Nat × Nat) :=
  fl.map fun (s, k) => match k with
    | .at _ i => (s, i)
    | _ => (s, 0)

/-- The kernel's checks of a slice, and what they say of it. -/
def sliceThm (f : FnData) (p : Piece) : String :=
  let R := resolver f
  let cs := codeOf f
  let id := f.pf.fn.id
  let q' := p.pos + p.size
  let n := s!"s{p.name}"
  match p.slice with
  | .head join x entry one sfp first m =>
      s!"kernel_rfl {n} :\n    [{R} (.set {join} (.local {q' + m})), {R} (.slot {x} {first} {entry}), \
        {R} (.jump {one} {entry} {sfp})] ++\n      codeAt {cs} {q'} = codeAt {cs} {p.pos}\n\n"
  | .block b =>
      let fl := pFills (fillsOf (blockFills id b p.pos))
      s!"kernel_rfl {n}_ops :\n    \
        (blockOps b{p.name} {p.pos}).map {R} ++ codeAt {cs} {q'} = codeAt {cs} {p.pos}\n\n" ++
      s!"kernel_rfl {n}_size : blockSize b{p.name} = {p.size}\n\n" ++
      s!"kernel_rfl {n}_fills : blockFills {id} b{p.name} {p.pos} = fillsAt {id} {fl}\n\n" ++
      s!"theorem {n} : BlockAt {R} {id} {cs} b{p.name} {p.pos} {p.size} {fl} :=\n  \
        .of_codeAt wc{f.j} {n}_ops {n}_size {n}_fills rfl rfl\n\n"
  | .arms first j as =>
      let fl := pFills (fillsOf (armsFills id first as j p.pos))
      s!"kernel_rfl {n}_ops :\n    (armsOps b{p.name} {p.pos}).map {R} ++ codeAt {cs} {q'} = codeAt {cs} {p.pos}\n\n" ++
      s!"kernel_rfl {n}_len : b{p.name}.length = {as.length}\n\n" ++
      s!"kernel_rfl {n}_size : armsSize b{p.name} = {p.size}\n\n" ++
      s!"kernel_rfl {n}_fills : armsFills {id} {first} b{p.name} {j} {p.pos} = fillsAt {id} {fl}\n\n" ++
      s!"theorem {n} : ArmsAt {R} {id} {cs} {first} b{p.name} {j} {p.pos} {as.length} {p.size} {fl} :=\n  \
        .of_codeAt wc{f.j} {n}_ops {n}_len {n}_size {n}_fills rfl rfl\n\n"

/-- That a function's compiled code is in chunks of `chunkSize`. -/
def chunkedThm (f : FnData) : String :=
  s!"kernel_rfl wc{f.j} : Core.chunked chunkSize {codeOf f} {f.size} = true\n\n"

def emittedDef (f : FnData) : String :=
  s!"noncomputable def x{f.j} : Emitted := ⟨pf{f.j}, {f.pc}, {f.frame}, {pFills f.fills}, Data.f{f.pf.fn.id}⟩\n\n"

/-- The emission of a function, from its slices if it has any. -/
def fnThm (f : FnData) : String :=
  let R := resolver f
  let id := f.pf.fn.id
  let doc := s!"/-- The emission of function {f.j}, `{f.name}`. -/\n"
  if f.parts.isEmpty then
    s!"kernel_rfl e{f.j} : (blockOps body{f.j} 0).map {R} = flatR {codeOf f}\n\n" ++
    s!"kernel_rfl e{f.j}_fills : blockFills {id} body{f.j} 0 = fillsAt {id} {pFills f.fills}\n\n" ++
    emittedDef f ++ doc ++ s!"theorem ok{f.j} : x{f.j}.Ok layG := Emitted.ok_of_eqs e{f.j} e{f.j}_fills\n\n"
  else
    let steps := f.parts.reverse.map fun
      | .block p => s!"  have h := BlockAt.cons s{p.name} rfl h\n"
      | .chain n _ hd sts =>
          let q' := hd.pos + 3
          let ends := sts.map fun ps => (ps.getLast?.map fun p => p.pos + p.size).getD q'
          let stage := (sts.zip ends).reverse.map fun (ps, e) =>
            let m := (ps.map fun p => match p.slice with
              | .arms _ _ as => as.length
              | _ => 0).sum
            let first := (ps.head?.map fun p => match p.slice with
              | .arms first _ _ => first
              | _ => 0).getD 0
            s!"  have a := ArmsAt.nil (R := {R}) (f := {id}) (cs := {codeOf f}) (first := {first}) {m} {e}\n" ++
            String.join (ps.reverse.map fun p => s!"  have a := ArmsAt.cons s{p.name} rfl rfl a\n") ++
            "  have g := StagesAt.cons a rfl g\n"
          s!"  have g := StagesAt.nil (R := {R}) (f := {id}) (cs := {codeOf f}) (firsts := []) {ends.getLastD q'}\n" ++
          String.join stage ++
          s!"  have h := BlockAt.cons (show BlockAt _ _ _ c{n} _ _ _ from\n    \
            BlockAt.chain (codeAt_head wc{f.j} s{hd.name} rfl rfl) rfl g) rfl h\n"
    emittedDef f ++ doc ++ s!"theorem ok{f.j} : x{f.j}.Ok layG := by\n" ++
    s!"  have h := BlockAt.nil (R := {R}) (f := {id}) (cs := {codeOf f}) {f.size}\n" ++ String.join steps ++
    s!"  exact Emitted.ok_of_slices (x := x{f.j}) wc{f.j} h rfl (by decide +kernel)\n\n"

def checkOpens : String := "LeanVM.Core LeanVM.Compiler LeanVM.Guest LeanVM.Guest.Compiled.GuestPiece"

/-- The functions a module checks, and that they are emitted. -/
def listThm (k : Nat) (fs : List FnData) : String :=
  let proof := fs.foldr (fun f t => s!"List.forall_mem_cons.2 ⟨ok{f.j}, {t}⟩") "fun _ h => nomatch h"
  s!"/-- The functions checked here. -/\n\
    noncomputable def xs{k} : List Emitted := {pList (fs.map fun f => s!"x{f.j}")}\n\n" ++
  s!"theorem xs{k}_ok : ∀ x ∈ xs{k}, x.Ok layG :=\n  {proof}\n\n"

/-- The emission of the functions of data module `k`. A slice's checks import the function's first module, which checks
the chunks of its code; the module that ends a function imports them all. -/
def checkFile (k : Nat) (m : Mod) : System.FilePath × String :=
  let ends := m.ends
  file s!"Emission{k}" s!"The emission of {span (m.fns.map (·.1.j))} is the bytecode\
      {if ends.isEmpty then ", for slices" else ""}."
    ([imp s!"Data{k}"] ++ (if ends.isEmpty then m.prev.take 1 else m.prev).map (fun i => imp s!"Emission{i}") ++
      ["public import LeanVM.Guest.Compiled.Piece.Layout", "public import LeanVM.Compiler.Sound.Placed",
        "public import LeanVM.Guest.Data.Functions", "import all LeanVM.Guest.Data.Functions", kernelLit]) checkOpens
    (String.join (m.fns.map fun (f, ps, last) =>
      (if ps.isEmpty || !m.prev.isEmpty then "" else chunkedThm f) ++ String.join (ps.map (sliceThm f)) ++
        if last then fnThm f else "") ++
      if ends.isEmpty then "" else listThm k ends)

/-! ## The files -/

def flagsFile (fl : List (String × KeccakFlags)) : System.FilePath × String :=
  file "Flags" "The `KECCAK` flags of the guest's instructions." ["public import LeanVM.Compiler.Ir"] "LeanVM.Semantics"
    (String.join (fl.map fun (n, f) => s!"def {n} : KeccakFlags := {pFlagsLit f}\n\n"))

def listFile (mods : List Nat) (fs : List FnData) : System.FilePath × String :=
  file "List" "The guest's placed functions, in order." (mods.map fun k => imp s!"Data{k}")
    dataOpens <|
    s!"/-- **The guest's placed functions**, entry `j` that of `guestTraced`'s. -/\n\
      noncomputable def placedG : List Placed :=\n  {pList (fs.map fun f => s!"pf{f.j}")}\n\n"

def allFile (mods : List Nat) (jts : Nat) : System.FilePath × String :=
  let glue := mods.foldr (fun k t => s!"forall_mem_flatR_cons xs{k}_ok ({t})") "fun _ h => nomatch h"
  file "All" "The guest's placed functions assemble to the statement's bytecode."
    (mods.map (fun k => imp s!"Emission{k}") ++ [imp "List"] ++
      ["public import LeanVM.Guest.Compiled.Piece.Checks", "public import LeanVM.Guest.Compiled.Piece.Names",
        "public import LeanVM.Guest.FunctionTable", "public import LeanVM.Guest.Bytecode"] ++
      (List.range jts).map (fun c => s!"public import LeanVM.Guest.Compiled.Piece.Jt{c}") ++
      ["public import LeanVM.Guest.Data.Functions", "import all LeanVM.Guest.Data.Functions", kernelLit]) checkOpens <|
    s!"/-- Every function with what its emission is checked against. -/\nnoncomputable def xsG : List Emitted :=\n  \
      flatR {pList (mods.map fun k => s!"xs{k}")}\n\n" ++
    s!"theorem xsG_ok : ∀ x ∈ xsG, x.Ok layG :=\n  {glue}\n\n" ++
    "kernel_rfl xsG_pf : xsG.map (·.pf) = placedG\n\n" ++
    "kernel_rfl xsG_cf : xsG.map (·.cf) = Data.functions.tail\n\n" ++
    "kernel_rfl xsG_fills : xsG.map (·.fills) = outsG.map (·.fills)\n\n" ++
    "kernel_rfl xsG_heads : headsOk (tablesEnd outsG).len (guestTraced.map (·.core.id)) outsG\n    \
      (framesOf (tablesEnd outsG).len outsG) xsG = true\n\n" ++
    "kernel_rfl functions_pos : Data.functions.tail.all (fun cf => Nat.blt 0 cf.instructionCount) = true\n\n" ++
    "theorem jt : Data.f0 = ⟨\"\", 0, (slotsOfOuts guestTraced outsG).size,\n" ++
    "      Compiler.chunked (resolvedFn layG 0 (jtOf (baseOf outsG) (slotsOfOuts guestTraced outsG)))⟩ := by\n" ++
    "  rw [slotsOfOuts_eq]\n  refine jt_of_chunks jt_head fun c hc q hq => ?_\n" ++
    s!"  have hn : Data.f0.chunks.length = {jts} := rfl\n  rw [hn] at hc\n" ++
    (let pat (n : Nat) := " | ".intercalate ((List.range n).map fun _ => "_") ++ " | c"
     s!"  rcases c with {pat jts}\n" ++ String.join ((List.range jts).map fun c =>
      s!"  · rcases q with {pat jtParts}\n    \
        exacts [{", ".intercalate ((List.range jtParts).map fun q => s!"jt_{c}_{q}")}, \
        absurd hq (by rw [show jtParts = {jtParts} from rfl]; omega)]\n") ++
      "  · exact absurd hc (by omega)\n\n") ++
    "/-- **The guest's placed functions assemble to the statement's bytecode**, and its jump tables hold every slot \
      their\n`match`es fill and every shared table. -/\n" ++
    "theorem guest_placed : PlacedProgram guestTraced placedG (tablesEnd outsG) slotsG Data.functions 19 := by\n" ++
    "  have hw := List.all_eq_true.mp functions_wellChunked\n" ++
    "  rw [functions_eq] at hw ⊢\n  rw [← xsG_pf, ← slotsOfOuts_eq]\n" ++
    "  exact placed_assembles xsG_ok xsG_cf xsG_fills xsG_heads (fun cf h => hw cf (List.mem_cons_of_mem _ h))\n" ++
    "    (fun cf h => Nat.le_of_ble_eq_true (List.all_eq_true.mp functions_pos cf h)) loopsG_eq layG_eq checks_ok \
      outs_length\n" ++
    "    cfs_length slots_ok slots_ne jt size_ok (by norm_num)\n\n" ++
    "/-- The program they assemble to is the statement's. -/\n" ++
    "theorem guest_placed_program :\n    (Compiler.assemble (placedG.map fun pf => (emitFn pf.fn).1) slotsG).program \
      19 (by decide) = guestProgram := by\n" ++
    "  simp only [Assembled.program, guest_placed.functions]\n  exact guestProgram_eq.symm\n\n"

/-- The rows of functions. -/
def rowsFile (data : Nat → Nat) (k : Nat) (fs : List FnData) : System.FilePath × String :=
  let js := fs.map (·.j)
  file s!"Rows{k}" s!"The decoder's places: {span js}."
    (dataImps data js ++ ["public import LeanVM.Guest.PlaceRows", kernelLit]) dataOpens
    (String.join (fs.map fun f =>
      s!"kernel_rfl row{f.j}_len : PlaceTable.lenR (rowOf {f.j}) = {f.values}\n\n" ++
      s!"kernel_rfl row{f.j}_eq : tab{f.j} = .ofRow {(f.values + 63) / 64} (rowOf {f.j})\n\n" ++
      s!"theorem row{f.j} : tab{f.j}.IsRow (rowOf {f.j}) := isRow_of_eq row{f.j}_len rfl row{f.j}_eq\n\n"))

def pLimbs (c : LeanVM.Parameters.E) : String := let (c0, c1, c2) := limbsOf c; s!"LeanVM.Core.word {c0} {c1} {c2}"

/-- The program's entries by name. -/
def inputFile (fs : List FnData) : System.FilePath × String :=
  file "Input" "The entries of the back end's input, each by its own name."
    ["public import LeanVM.Guest.Compiled.Program", kernelLit]
    "LeanVM.Core LeanVM.Compiler LeanVM.Guest LeanVM.Guest.Compiled LeanVM.Guest.Compiled.GuestData"
    (String.join (fs.map fun f =>
      let hi := match f.tf.loop.2 with | none => "none" | some n => s!"(some {n})"
      let cs := pList (f.tf.consts.map fun (k, c) => s!"({k}, {pLimbs c})")
      s!"noncomputable def tf{f.j} : TracedFn :=\n  \
        ⟨Data.core{f.j}, traceOf{f.j}, {f.tf.rets}, ({pBool f.tf.loop.1}, {hi}), {cs}, {f.tf.name.quote}⟩\n\n") ++
      s!"noncomputable def tfsG : List TracedFn :=\n  {pList (fs.map fun f => s!"tf{f.j}")}\n\n" ++
      "kernel_rfl tfsG_eq : tfsG = guestTraced\n\n")

/-- The functions of the guest, placed, and the files. -/
def files (P : List TracedFn) (one : Option Nat := none) :
    Except String (List (System.FilePath × String) × List Mod) := do
  let loops := loopTable P
  let sigs := sigTable P
  let cfs := guestFunctions
  let jtLen := (cfs.headD noFunction).instructionCount
  let (pfs, tables) ← placeFns loops sigs P {}
  let mut fs : Array FnData := #[]
  let mut flags : List (String × KeccakFlags) := []
  for ((tf, pf), j) in (P.zip pfs).zipIdx do
    let cf := cfs.getD (j + 1) noFunction
    let size := blockSize pf.fn.body
    unless cf.instructionCount == size do throw s!"{tf.name}: {size} instructions, \
      the statement's has {cf.instructionCount}"
    let frame := pf.fn.frameSize + if j == 0 then jtLen else 0
    flags := flagsB flags pf.fn.body
    let row := LeanVM.Guest.DecoderTables.guestPlacesList.getD (j + 1) []
    let tab ← tableOf tf.name pf.locs row
    let parts := if size ≤ maxSlice then [] else partsOf j pf.fn.body
    fs := fs.push ⟨j, tf, tf.name, pf, tab, size, cf.entryPc, frame, fillsOf (blockFills pf.fn.id pf.fn.body 0),
      row.length, parts⟩
  let mods := modules fs.toList
  let mut out : Array (System.FilePath × String) := #[flagsFile (flags.mergeSort fun a b => a.1 ≤ b.1)]
  for (m, k) in mods.zipIdx do
    out := (out.push (dataFile k m)).push (checkFile k m)
  let whole := (mods.zipIdx.filter (!·.1.ends.isEmpty)).map (·.2)
  let dataAt := (mods.zipIdx.flatMap fun (m, k) => m.ends.map fun _ => k).toArray
  let dataOf (j : Nat) : Nat := dataAt.getD j 0
  out := out.push (inputFile fs.toList)
  let rows := (packBy maxRows (·.values) fs.toList).zipIdx
  out := out ++ rows.map fun (l, k) => rowsFile dataOf k l
  let rowOf := importOf (rows.map fun (l, k) => (s!"Rows{k}", l.map (·.j)))
  let fields := [soundField loops sigs tables.shared, completeField loops tables.shared,
    layoutField, modedField]
  out := out.push (offsetsFile fs.toList)
  let ap := apartFiles fs.toList dataOf
  let apart := importOf (ap.zipIdx.map fun ((_, js), k) => (s!"Apart{k}", js))
  match one with
  | some j =>
    let some f := fs[j]? | throw s!"no function {j}"
    out := out.push (← oneFile fields f (dataOf j) (rowOf j))
  | none =>
    out := out ++ ap.map (·.1)
    let mut ns : Array (Field × Nat) := #[]
    for (F, tasks) in fields.map (·.run fs.toList) do
      let ends : Nat → List String := match F.name with
        | "layout" => fun j => rowOf j ++ apart j
        | "complete" => apart
        | _ => fun _ => []
      let l := fieldFiles F (← tasks.mapM Task.get) dataOf ends
      out := out ++ l
      ns := ns.push (F, l.length)
    out := out.push (checksFile ns.toList fs.toList)
  out := out.push (listFile whole fs.toList)
  out := out.push (allFile whole (cfs.headD noFunction).chunks.length)
  return (out.toList, mods)

end GuestPlaced

open GuestPlaced in
def main (args : List String) : IO UInt32 := do
  let check := args == ["--check"]
  let one := match args with
    | ["--one", j] => j.toNat?
    | _ => none
  unless check || args.isEmpty || args == ["--index"] || one.isSome do
    IO.eprintln "usage: guest-placed [--check | --index | --one J]"
    return 2
  unless ← dir.parent.getD "." |>.isDir do
    IO.eprintln "run from lean_vm"
    return 2
  let (fs, mods) ← orThrow (files (← input) one)
  if args == ["--index"] then
    for (m, k) in mods.zipIdx do
      for f in m.ends do IO.println s!"{f.j} Data{k} {f.size} {f.name}"
    return 0
  let mut bad := false
  if ← dir.isDir then
    for e in ← dir.readDir do
      let p := dir / e.fileName
      unless (fs.map (·.1)).contains p do
        if check then
          IO.eprintln s!"{p} is not generated"
          bad := true
        else IO.FS.removeFile p
  for (path, text) in fs do
    let old ← if ← path.pathExists then IO.FS.readFile path else pure ""
    if old != text then
      if check then
        IO.eprintln s!"{path} is stale: run `lake exe guest-placed`"
        bad := true
      else
        IO.FS.createDirAll dir
        IO.FS.writeFile path text
  unless check do IO.println s!"wrote {fs.length} files"
  return if bad then 1 else 0
