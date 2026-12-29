module

public import Bridge.ProverAsm.StatementX64.Functions
public import Bridge.ProverAsm.StatementX64.FunctionsMore
public import ProverAsm.Bus.X64.LayoutOf.Tail.End.Format
public import ProverAsm.Witness.LayoutLinked
import ProverAsm.Heavy

/-!
# `layout_of` on a linked file

`layoutOf_spec` has as premises that 81 functions are placed (`PlacedL`, `PlacedT` and `layout_of`) and four facts
about linked addresses (`LayoutLinked`). Here they come from what a linked file gives. `layoutOf_linked` proves
`LayoutOfFormatSpec`, the contract of `layout_of`, from these:

- `ListPlaced`, `MorePlaced`: each function of the lists `proverFunctions` and `proverFunctionsMore` is in the program;
- `LayoutSecs`: three checked sections of the linked file, and that their labels are at their addresses;
- `LayoutLib`: the contracts of seven library functions, with `Sr` bytes of stack;
- the stack: `Sr + 23040` bytes for `1280 ≤ Sr ≤ 17424`.

Each function is found by its two places in the list, so the kernel compares no names.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Bus (keccakHeadLabel)
open ProverAsm.Bus.X64.LayoutTables (PlacedT inPrefixLabel)
open ProverAsm.Bus.X64.LayoutOf.Tail.End (PlacedL layoutOf_spec)

@[expose] public section

/-- **The code of `layout_of`** and of all functions that it needs is in the program. -/
structure LayoutCode [Host] : Prop where
  code : ∃ k, Placed ProverX64V3Clmul.Witness.LayoutLayoutOf.code k
  callees : PlacedL
  tables : PlacedT

/-- **The library functions that `layout_of` needs**, each with `Sr` bytes of stack. -/
structure LayoutLib [Host] (rt : Runtime) (Sr : Nat) : Prop where
  malloc : MallocSpec rt Sr
  calloc : CallocSpec rt Sr
  realloc : ReallocSpec rt Sr
  free : FreeSpec rt Sr
  memset : MemsetSpec Sr
  memcpy : MemcpySpec Sr
  memmove : MemmoveSpec Sr

/-- **What `layout_of` needs of the checked sections `secs`** of the linked file, laid out with the sizes `l`: `p`, `q`
and `v` are the sections of the prefix `"in"`, of `KECCAK_HEAD` and of `String`'s `fmt::Write` table.

- `ok`: the check of the layout accepts the sections;
- `prefixAt`, `headAt`, `writeAt`: the label of each is at its address;
- `prefixPos`, `headPos`: the first two are not at the address `0`;
- `headLen`, `writeLen`: the bytes of the last two. -/
structure LayoutSecs [Kraken.Labels] (l : Sizes) (secs : List (FlatSec Instr ConstExpr))
    (p q v : FlatSec Instr ConstExpr) : Prop where
  ok : flatSecsOk l secs 0 = true
  prefixIn : p ∈ secs
  headIn : q ∈ secs
  writeIn : v ∈ secs
  prefixAt : Kraken.label! inPrefixLabel = Int64.ofNat p.vaddr
  headAt : Kraken.label! keccakHeadLabel = Int64.ofNat q.vaddr
  writeAt : Kraken.label! strWriteVtLabel = Int64.ofNat v.vaddr
  prefixPos : 0 < p.vaddr
  headPos : 0 < q.vaddr
  headLen : 288 ≤ q.byteLen
  writeLen : 32 ≤ v.byteLen

/-- **What the call of `layout_of` needs**, with `S` bytes of stack for it and `Sr` for each library function. For
`1280 ≤ Sr ≤ 17424`, `S = Sr + 23040` is sufficient. -/
structure LayoutCall [Host] (rt : Runtime) (S Sr : Nat) (l : Sizes) (secs : List (FlatSec Instr ConstExpr))
    (p q v : FlatSec Instr ConstExpr) : Prop where
  code : LayoutCode
  lib : LayoutLib rt Sr
  linked : LayoutSecs l secs p q v
  libStack : 176 ≤ Sr
  tablesStack : 2 * Sr + 5616 ≤ S
  sortStack : Sr + 23040 ≤ S
  fixedStack : 24320 ≤ S

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {l : Sizes}
  {secs : List (FlatSec Instr ConstExpr)} {p q v : FlatSec Instr ConstExpr}

/-- **The contract of `layout_of`** from what its call needs. -/
theorem layoutOf_placed (D : LayoutCall rt S Sr l secs p q v) : LayoutOfFormatSpec rt S :=
  let ⟨C, L, E, hr, h1, h2, h3⟩ := D
  let ⟨_, hp⟩ := C.code
  layoutOf_spec hp C.callees C.tables
    (ProverAsm.Witness.LayoutLinked.layoutLinked_of_secs E.ok E.prefixIn E.headIn E.writeIn E.prefixAt E.headAt
      E.writeAt E.prefixPos E.headPos E.headLen E.writeLen)
    L.malloc L.calloc L.realloc L.free L.memset L.memcpy L.memmove hr h1 h2 h3

end

end ProverAsm.Contract.Prove.EntryImage

namespace ProverAsm.Contract.Prove.PlacedCode

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Statement.X64
open ProverAsm.Bus.X64.LayoutTables (PlacedT)
open ProverAsm.Bus.X64.LayoutOf.Tail.End (PlacedL)
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime.X64.Fmt (FmtPlaced)

set_option Elab.async false

@[expose] public section

/-- **Each function of `proverFunctions` is in the program.** -/
def ListPlaced [Host] : Prop := ∀ f ∈ proverFunctions, ∃ k, Placed f.2 k

/-- **Each function of `proverFunctionsMore` is in the program**: the six functions that `layout_of` runs and
`proverFunctions` does not have. -/
def MorePlaced [Host] : Prop := ∀ f ∈ proverFunctionsMore, ∃ k, Placed f.2 k

end

public section

variable [Host]

/-- The function at place `b` of the second list. -/
theorem MorePlaced.at (h : MorePlaced) (b : Nat) {l : String} {F : Program}
    (hb : proverFunctionsMore[b]? = some (l, F)) : ∃ k, Placed F k := h (l, F) (List.mem_of_getElem? hb)

/-- The function at place `b` of the directory at place `a`. -/
private theorem placed_at (h : ListPlaced) (a : Nat) {b : Nat} {dir : List (String × Program)} {l : String}
    {F : Program} (ha : proverDirs[a]? = some dir) (hb : dir[b]? = some (l, F)) : ∃ k, Placed F k :=
  h (l, F) (List.mem_flatten.mpr ⟨dir, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)

private theorem busAt (h : ListPlaced) (b : Nat) {l : String} {F : Program} (hb : busFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 0 rfl hb

private theorem isaAt (h : ListPlaced) (b : Nat) {l : String} {F : Program} (hb : isaFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 4 rfl hb

private theorem runtimeAt (h : ListPlaced) (b : Nat) {l : String} {F : Program} (hb : runtimeFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 10 rfl hb

private theorem verifierAt (h : ListPlaced) (b : Nat) {l : String} {F : Program} (hb : verifierFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 13 rfl hb

private theorem witnessAt (h : ListPlaced) (b : Nat) {l : String} {F : Program} (hb : witnessFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 15 rfl hb

/-- **The code of `format!`** from the list. -/
theorem fmtPlaced (h : ListPlaced) : FmtPlaced where
  inner := runtimeAt h 26 rfl
  write := runtimeAt h 24 rfl
  writeStr := runtimeAt h 57 rfl
  reserve := runtimeAt h 46 rfl
  grow := isaAt h 37 rfl
  pad := runtimeAt h 17 rfl
  padIntegral := runtimeAt h 18 rfl
  writePrefix := runtimeAt h 25 rfl
  strVerifier := runtimeAt h 20 rfl
  strCore := runtimeAt h 19 rfl
  string := runtimeAt h 21 rfl
  usize := runtimeAt h 23 rfl
  u32 := runtimeAt h 22 rfl

/-- **`layout_of`'s own callees** from the list and `MorePlaced`. -/
theorem placedL (h : ListPlaced) (e : MorePlaced) : PlacedL where
  grow := busAt h 44 rfl
  reserve := runtimeAt h 47 rfl
  finish := runtimeAt h 13 rfl
  reserveV := runtimeAt h 51 rfl
  finishV := isaAt h 38 rfl
  bytecode := witnessAt h 16 rfl
  offset := witnessAt h 17 rfl
  coordMap := busAt h 57 rfl
  extend := busAt h 45 rfl
  count1 := witnessAt h 29 rfl
  count2 := witnessAt h 25 rfl
  count3 := witnessAt h 26 rfl
  count4 := witnessAt h 27 rfl
  count5 := witnessAt h 28 rfl
  dropPairs := busAt h 60 rfl
  dropTable := verifierAt h 48 rfl
  dropForms := verifierAt h 43 rfl
  dropMap := e.at 0 rfl
  driftMain := e.at 1 rfl
  drift := e.at 4 rfl
  dropTables := verifierAt h 49 rfl
  dropFlushes := verifierAt h 27 rfl
  dropForm2 := verifierAt h 31 rfl
  fromIter := busAt h 54 rfl
  coordVec := busAt h 61 rfl
  offsets := verifierAt h 55 rfl
  insertion := verifierAt h 59 rfl
  sortMain := verifierAt h 62 rfl
  quick := verifierAt h 61 rfl
  driftSort := verifierAt h 60 rfl
  sort0 := verifierAt h 56 rfl
  sort2 := verifierAt h 57 rfl
  sort3 := verifierAt h 58 rfl

/-- **`tables()` and its callees** from the list. -/
theorem placedT (h : ListPlaced) : PlacedT where
  tables := verifierAt h 52 rfl
  keccakF := verifierAt h 16 rfl
  arith := verifierAt h 26 rfl
  col := verifierAt h 21 rfl
  stateDerived := verifierAt h 14 rfl
  named := verifierAt h 63 rfl
  addScaled := verifierAt h 15 rfl
  formAdd := verifierAt h 0 rfl
  dyingNext := verifierAt h 5 rfl
  dropForms := verifierAt h 31 rfl
  mul := verifierAt h 54 rfl
  clmul := verifierAt h 3 rfl
  square := verifierAt h 2 rfl
  prod := verifierAt h 46 rfl
  pair := verifierAt h 13 rfl
  clone := verifierAt h 6 rfl
  concat := verifierAt h 28 rfl
  extend := verifierAt h 39 rfl
  cols9 := verifierAt h 25 rfl
  cols5 := verifierAt h 24 rfl
  cols4 := verifierAt h 23 rfl
  cols3 := verifierAt h 22 rfl
  slot := verifierAt h 9 rfl
  limb := verifierAt h 8 rfl
  layoutLimb := verifierAt h 45 rfl
  iterDrop := verifierAt h 34 rfl
  valueColumn := verifierAt h 53 rfl
  memory := verifierAt h 10 rfl
  memoryIfAny := verifierAt h 12 rfl
  bytecode := verifierAt h 7 rfl
  memoryCols := verifierAt h 11 rfl
  hint := verifierAt h 18 rfl
  hintInner := verifierAt h 19 rfl
  counted := verifierAt h 1 rfl
  reserve := runtimeAt h 51 rfl
  finish := isaAt h 38 rfl
  formsGrow := verifierAt h 32 rfl
  format := fmtPlaced h

/-- **The placed code of `layout_of`** (81 functions) from the list and `MorePlaced`. -/
theorem layoutCode (h : ListPlaced) (e : MorePlaced) : LayoutCode where
  code := witnessAt h 15 rfl
  callees := placedL h e
  tables := placedT h

/-- **`layout_of` meets its contract on a linked file**: the functions of the two lists are placed (`h`, `e`), the
three sections of the file are checked (`E`), the library functions meet their contracts with `Sr` bytes of stack
(`L`), and there are `S` bytes of stack. For `1280 ≤ Sr ≤ 17424`, `S = Sr + 23040` is sufficient. -/
theorem layoutOf_linked {rt : Runtime} {S Sr : Nat} {l : Sizes} {secs : List (FlatSec Instr ConstExpr)}
    {p q v : FlatSec Instr ConstExpr} (h : ListPlaced) (e : MorePlaced) (E : LayoutSecs l secs p q v)
    (L : LayoutLib rt Sr) (hr : 176 ≤ Sr) (h1 : 2 * Sr + 5616 ≤ S) (h2 : Sr + 23040 ≤ S) (h3 : 24320 ≤ S) :
    LayoutOfFormatSpec rt S :=
  layoutOf_placed ⟨layoutCode h e, L, E, hr, h1, h2, h3⟩

end

#guard_axioms layoutCode
#guard_axioms layoutOf_linked

end ProverAsm.Contract.Prove.PlacedCode
