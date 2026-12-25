import LeanVM.Cli.Placed.Print
import LeanVM.Cli.Placed.Apart
import LeanVM.Cli.Placed.Complete
import LeanVM.Cli.Placed.Moded
import LeanVM.Compiler.Hoist

/-!
# The checks `guest-placed` writes for the fields of `GuestChecks`

A `Field` gives, for a function, declarations that end in `{name}{j} : {pred} ⟨j, tf{j}, pf{j}⟩` (`Cpl/Fields.lean`).
Another check of a field is another `chunks`. The modules of a field are cut by the weight of the chunks.
-/

open LeanVM.Semantics LeanVM.Core LeanVM.Compiler LeanVM.Guest.Compiled.GuestInput LeanVM.Cli

namespace GuestPlaced

structure Field where
  /-- The field of `GuestChecks`; its modules are `{tag}{k}.lean`. -/
  name : String
  tag : String
  pred : String
  what : String
  imports : List String
  opens : String
  budget : Nat
  chunks : FnData → Except String (List Chunk)

def entry (f : FnData) : String := s!"⟨{f.j}, tf{f.j}, pf{f.j}⟩"

def fieldOpens : String :=
    "LeanVM.Core LeanVM.Compiler LeanVM.Guest LeanVM.Guest.Compiled LeanVM.Guest.Compiled.GuestPiece " ++
  "LeanVM.Guest.Compiled.Cpl"

def fieldImports : List String :=
    ["public import LeanVM.Guest.Compiled.Cpl.Fields", kernelLit]

/-! ## Soundness -/

def soundField (loops : Loops) (sigs : FMap (Nat × Nat)) (shared : List (List FnId × Nat)) : Field where
  name := "sound"
  tag := "Sound"
  pred := "SoundE"
  what := "The placed functions compute the core's, for soundness"
  imports := fieldImports ++ [natLit]
  opens := fieldOpens ++ " LeanVM.Compiler.CheckS LeanVM.Compiler.CheckT LeanVM.Semantics"
  budget := 8000
  chunks := soundChunks loops sigs shared

/-! ## Completeness -/

def completeField (loops : Loops) (slots : List KVal) (shared : List (List FnId × Nat)) (run : Bool) : Field where
  name := "complete"
  tag := "Complete"
  pred := "CompleteE"
  what := "The placed functions compute the core's, for completeness"
  imports := fieldImports ++ ["meta import LeanVM.Guest.DataLit", natLit]
  opens := fieldOpens ++ " LeanVM.Compiler.Complete"
  budget := 8000
  chunks := completeChunks loops slots shared run

/-! ## The other fields -/

def layoutField : Field where
  name := "layout"
  tag := "Layout"
  pred := "LayoutE"
  what := "The layout, the counts and the decoder's row"
  imports := fieldImports
  opens := fieldOpens
  budget := 20000
  chunks f := do
    let j := f.j
    let checks := [s!"kernel_rfl al{j} : Complete.alL body{j} tf{j}.core.body = true\n\n",
      s!"kernel_rfl pm{j} : Complete.ofCnt (Complete.pmaxP (keyedOf {j}) pf{j}) = \
        Deployed.Data.pmax.getD {j + 1} []\n\n",
      s!"kernel_rfl ar{j} : Complete.armsP (keyedOf {j}) tf{j} pf{j} = armsOf {j}\n\n"]
    let fin (vals : String) := s!"theorem layout{j} : LayoutE {entry f} :=\n  \
      LayoutE.of (t := tab{j}) ⟨ap{j}.params, ap{j}.rets, ap{j}.runsFun⟩ al{j} pm{j} ar{j} row{j} row{j}_len {vals}\n\n"
    if f.size ≤ 20000 then
      return [⟨j, f.size, String.join checks ++
        s!"kernel_rfl vw{j} : (valsAll {f.values} tf{j}.core.params && valsL {f.values} tf{j}.core.body) = true\n\n" ++
        fin s!"(valsBelow_of_vals vw{j})", true⟩]
    -- the walk of the core's values in runs of statements
    let runs := cuts 250000 namesS f.tf.core.body
    let vals := runs.zipIdx.map fun ((a, l), i) => (⟨j, f.size / 2,
      s!"kernel_rfl vw{j}_{i} : valsL {f.values} {if i + 1 == runs.length then s!"(tf{j}.core.body.drop {a})"
        else s!"((tf{j}.core.body.drop {a}).take {l.length})"} = true\n\n", false⟩ : Chunk)
    let term := (runs.zipIdx.reverse.drop 1).foldl (fun t ((_, l), i) => s!"(valsL_cut {l.length} vw{j}_{i} {t})")
      s!"vw{j}_{runs.length - 1}"
    return ⟨j, 0, "", false⟩ :: checks.map (fun t => ⟨j, f.size, t, false⟩) ++ vals ++
      [⟨j, 0, s!"kernel_rfl vp{j} : valsAll {f.values} tf{j}.core.params = true\n\n" ++
        fin s!"(valsBelow_of_cuts vp{j} {term})", true⟩]

/-- Row `r` of a table: 32 entries. -/
def tableRows (name : String) (l : List Nat) : String :=
  String.join <| (List.range ((l.length + 31) / 32)).map fun r =>
    s!"kernel_rfl {name}_{r} : ({name}.drop {32 * r}).take 32 = {pNats ((l.drop (32 * r)).take 32)}\n\n"

/-- Where the entries start and their frame sizes, computed once; a function reads its own in a row of 32. -/
def offsetsFile (fs : List FnData) : System.FilePath × String :=
  file "Offsets" "Where the entries start and their frame sizes." fieldImports fieldOpens <|
    s!"def pcsG : List ℕ :=\n  {pNats (fs.map (·.pc))}\n\n\
      kernel_rfl pcsG_eq : pcsOf slotsG.early (outsG.map (·.size)) = pcsG\n\n" ++
    s!"def framesG : List ℕ :=\n  {pNats (fs.map (·.frame))}\n\n\
      kernel_rfl framesG_eq : framesOf (tablesEnd outsG).len outsG = framesG\n\n" ++
    tableRows "pcsG" (fs.map (·.pc)) ++ tableRows "framesG" (fs.map (·.frame))

/-- The hints of a function by position, and whether the back end moves one: its placed statements do not have them
then, and they are written out. -/
def hintsOfFn (f : FnData) : Except String (List (Nat × List LHint) × Bool) := do
  let l ← hoistFn (sigOf f.tf).1 f.pf.fn
  let hs := hintsSparse 0 (l.code.toList.map (·.hints))
  return (hs, hs != hintsSparse 0 (blockHints f.pf.fn.body))

/-- The hints against the advice, then the modedness with them, the loop shape and the call sites. -/
def modedField : Field where
  name := "moded"
  tag := "Moded"
  pred := "ModedE"
  what := "What the executor asks of the placed functions"
  imports := fieldImports ++ ["meta import LeanVM.Guest.DataLit", natLit,
    "import all Spec.Data.AdviceHints", "import all Spec.Data.AdviceHints00", imp "Offsets"]
  opens := fieldOpens
  budget := 8000
  chunks f := do
    let j := f.j
    let (hs, moved) ← hintsOfFn f
    let hints := if moved then s!"hs{j}" else s!"(ModedWalk.hintsN pf{j}.fn.body)"
    let lit := if moved then s!"noncomputable def hs{j} : List (ℕ × List LHint) :=\n  \
      data% {pList (hs.map fun (k, h) => s!"({k}, {pHints h})")}\n\n" else ""
    let row (t : String) : String := s!"getElem?_of_row {t}_{j / 32} (by decide) rfl"
    let advice := s!"theorem pc{j} : pcOf {j} = {f.pc} := pcOf_of pcsG_eq ({row "pcsG"})\n\n" ++
      s!"theorem fr{j} : frameOf {j} = {f.frame} := frameOf_of framesG_eq ({row "framesG"})\n\n" ++
      s!"kernel_rfl hw{j} : sparseAre layG {f.frame} {f.pc} {hints} \
        (LeanVM.Guest.Data.adviceFns.getD {j + 1} default).2.2 = true\n\n" ++
      if moved then
        s!"kernel_rfl hp{j} : hintsSparse 0 (spread (blockSize pf{j}.fn.body) 0 hs{j}) = hs{j}\n\n" ++
        s!"theorem hk{j} : SparseOk {j} pf{j}.fn hs{j} := .of_list hp{j} pc{j} fr{j} hw{j}\n\n"
      else
        s!"theorem hk{j} : SparseOk {j} pf{j}.fn {hints} := .of_body (ModedWalk.hintsN_eq _).symm pc{j} fr{j} hw{j}\n\n"
    let sites := s!"kernel_rfl lf{j} : Complete.loopFnB loopsG tf{j} = true\n\n" ++
      s!"kernel_rfl st{j} : ModedWalk.sitesOk loopsG tf{j}.core.id tf{j}.core.loop tf{j}.core.body slotsG \
      slotsG.vals.toList \
      Deployed.Data.jtSlots pf{j}.fn.body = true\n\n"
    let fin := s!"theorem moded{j} : ModedE {entry f} := ModedE.of hk{j} mo{j} lf{j} st{j}\n\n"
    if maxModed < f.size then
      let cs ← modedParts f hints hs
      return cs.take 1 |>.map (fun c => { c with text := lit ++ c.text }) |>.append <|
        (cs.drop 1).dropLast ++ [⟨j, f.size / 4, advice ++ sites, false⟩] ++
          (cs.drop (cs.length - 1)).map fun c => { c with text := c.text ++ fin }
    return [⟨j, f.size, lit ++ advice ++
      s!"kernel_rfl lc{j} : pf{j}.locs = tab{j}.locs\n\n" ++
      s!"kernel_rfl mw{j} : ModedWalk.walkN tab{j} {hints} {f.size} tf{j} pf{j}.fn.body = true\n\n" ++
      s!"theorem mo{j} : modedB tf{j} pf{j} (hintsOf (hintsTrieS {hints})) = true :=\n  \
        ModedWalk.modedB_of_walkN lc{j} mw{j}\n\n" ++
      sites ++ fin, true⟩]

/-- A field with the checks of each function, each in a task, an error naming the function. -/
def Field.run (F : Field) (fs : List FnData) : Field × List (Task (Except String (List Chunk))) :=
  (F, fs.map fun f => Task.spawn fun _ => (F.chunks f).mapError (s!"{f.name} ({F.name}): " ++ ·))

/-- The modules of a field, from its functions' chunks: whole functions of at most the budget together; a larger one's
context, its checks, and what glues them, which imports them. With the chunks, the modules of the field each imports. -/
def fieldModules (budget : Nat) (us : List (List Chunk)) : List (List Chunk × List Nat) := Id.run do
  let size (us : List Chunk) := (us.map (·.size)).sum
  let mut mods : Array (List Chunk × List Nat) := #[]
  for l in packBy budget size us do
    let us := l.flatten
    if l.length == 1 && budget < size us && 2 < us.length then
      let h := mods.size
      let checks := packBy budget (·.size) (us.drop 1).dropLast
      mods := mods.push (us.take 1, []) ++ checks.map (·, [h])
      mods := mods.push (us.drop (us.length - 1), List.range' h (checks.length + 1))
    else mods := mods.push (us, [])
  return mods.toList

/-- The files of a field; the module that ends a function has its entry. `data j` is the data module of function `j`,
`ends_ j` what the module that ends it imports besides. -/
def fieldFiles (F : Field) (chunks : List (List Chunk)) (data : Nat → Nat) (ends_ : Nat → List String) :
    List (System.FilePath × String) :=
  (fieldModules F.budget chunks).zipIdx.map fun ((us, prev), k) =>
    let js := (us.map (·.fn)).eraseDups
    let last := (us.filter (·.last)).map (·.fn)
    let ends := s!"noncomputable def es{F.tag}{k} : List Entry :=\n  \
      {pList (last.map fun j => s!"⟨{j}, tf{j}, pf{j}⟩")}\n\n" ++
      s!"theorem es{F.tag}{k}_ok : ∀ x ∈ es{F.tag}{k}, {F.pred} x :=\n  \
        {last.foldr (fun j t => s!"List.forall_mem_cons.mpr ⟨{F.name}{j}, {t}⟩") "fun _ h => nomatch h"}\n\n"
    file s!"{F.tag}{k}" s!"{F.what}: {span js}."
      (dataImps data js ++ [imp "Input"] ++ F.imports ++ (last.flatMap ends_).eraseDups ++
        prev.map fun i => imp s!"{F.tag}{i}") F.opens
      (String.join (us.map (·.text)) ++ ends)

/-- The instance, from the last theorems of the fields' modules. -/
def checksFile (Fs : List (Field × Nat)) (fs : List FnData) : System.FilePath × String :=
  let one (F : Field) (n : Nat) : String :=
    let ks := List.range n
    let l := s!"es{F.tag}"
    s!"noncomputable def {l} : List Entry := flatR {pList (ks.map fun k => s!"{l}{k}")}\n\n" ++
    s!"theorem {l}_ok : ∀ x ∈ {l}, {F.pred} x :=\n  \
      {ks.foldr (fun k t => s!"forall_mem_flatR_cons {l}{k}_ok ({t})") "fun _ h => nomatch h"}\n\n" ++
    s!"kernel_rfl {l}_eq : {l} = esG\n\n" ++
    s!"theorem {F.name}G (i : ℕ) (hi : i < {fs.length}) : {F.pred} ⟨i, guestTraced.getD i default, \
      Cpl.placedG i⟩ :=\n  Entry.at ({l}_eq ▸ {l}_ok) esG_j (esG_tf.trans tfsG_eq) esG_pf noPlaced i hi\n\n"
  let val (F : Field) := match F.name with
    | "layout" | "moded" => s!"fun i hi => {F.name}G i hi rfl"
    | n => s!"{n}G"
  file "Checks" "Every check of every function: the instance of `GuestChecks`."
    (Fs.flatMap (fun (F, n) => (List.range n).map fun k => imp s!"{F.tag}{k}") ++
      ["public import LeanVM.Guest.Compiled.Cpl.Placed", "public import LeanVM.Compiler.Sound.Slices"] ++ fieldImports)
    fieldOpens <|
    s!"noncomputable def esG : List Entry :=\n  {pList (fs.map entry)}\n\n" ++
    s!"kernel_rfl esG_j : esG.map (·.j) = List.range {fs.length}\n\nkernel_rfl esG_tf : esG.map (·.tf) = tfsG\n\n" ++
    "kernel_rfl esG_pf : esG.map (·.pf) = GuestPlaced.placedG\n\n" ++
    String.join (Fs.map fun (F, n) => one F n) ++
    s!"/-- **The guest's placed functions, checked.** -/\ninstance guestChecks : GuestChecks where\n  \
      {"\n  ".intercalate (Fs.map fun (F, _) => s!"{F.name} := {val F}")}\n\n"

/-- The modules of `Apart.Facts`, which two fields read, with their functions. -/
def apartFiles (fs : List FnData) (data : Nat → Nat) : List ((System.FilePath × String) × List Nat) :=
  (packBy 20000 (·.size) fs).zipIdx.map fun (l, k) =>
    let js := l.map (·.j)
    (file s!"Apart{k}" s!"The temporaries' cells and the calling convention's: {span js}."
      (dataImps data js ++ [imp "Input"] ++ fieldImports ++ [natLit]) fieldOpens (String.join (l.map apartText)), js)

/-- Every field of function `f`, in one module, with the modules of its data. -/
def oneFile (Fs : List Field) (f : FnData) (data : Nat) (row : List String) :
    Except String (System.FilePath × String) := do
  let mut txt := s!"section\nopen {fieldOpens}\n\n" ++ apartText f ++ "end\n\n"
  for F in Fs do
    txt := txt ++ s!"/-! ## `{F.name}` -/\n\nsection\nopen {F.opens}\n\n" ++
      String.join ((← F.chunks f).map (·.text)) ++ "end\n\n"
  return file s!"One{f.j}" s!"Every check of function {f.j}, `{f.name}`."
    ([imp s!"Data{data}", imp "Input"] ++ row ++
      (Fs.flatMap (·.imports)).eraseDups) "LeanVM.Core" txt

end GuestPlaced
