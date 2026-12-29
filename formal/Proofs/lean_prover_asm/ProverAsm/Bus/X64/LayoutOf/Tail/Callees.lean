module

public import ProverAsm.Bus.X64.LayoutOf.Fn.OffStep
public import ProverAsm.Bus.X64.LayoutTables.Contract
public import ProverAsm.Model.Layout.LayoutOf
import ProverAsm.Heavy

/-!
# `layout_of` from directive 305 on: the contracts of its callees

Each contract is in the form `CTo` of `Fn/Contract.lean`, and it covers only the calls that `layout_of` makes: the
tables are `tablesRs`, the map has its 108 fixed keys. The stops are in `Stp`.

| contract | function | calls (directives of `layout_of`) |
| --- | --- | --- |
| `FromTo` | `<Vec<Vec<Coord>>>::from_iter` over a slice of `Vec<Form>` | 12: each table's pushes and pulls |
| `ExtTo` | `<Vec<Block>>::extend_trusted` over a table's tuples | 12 |
| `DropTableTo` | `drop_glue::<Table>`, the prover's copy | 6 |
| `DropTablesTo` | `drop_glue::<[Table]>` | 1 |
| `DropPairsTo` | `drop_glue::<[[Vec<Vec<Coord>>; 2]]>` | 1, on no element |
| `SortedTo` | `driftsort_main` for pairs | 1, on 108 pairs in order |
| `DropMapTo` | `drop_glue::<BTreeMap<usize, u64>>` | 1, on the 108 pairs |

`hb` is always the list of the heap blocks that a value owns, in the order of its drop (`VecE`, `BufAt`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage ProverAsm.Model.Layout
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Bus.X64.LayoutTables (FormssAt FormssShape FormsAt TableAt TableShape)
open ProverAsm.Bus.X64.LayoutOf.Body (Blk BlkAt)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Model.Layout.Verifier (FormRs TableRs tablesRs)
open LeanVM.Protocol.Verifier (globalColumnBases)

@[expose] public section

/-! ## Values -/

/-- **A `Vec` whose capacity is at most `B`.** -/
def VecC {α : Type} (E : Elem α) (s B : Nat) : Elem (List α) := fun d a xs hb ↦
  ∃ cap p, cap ≤ B ∧ HdrAt d a cap p xs.length ∧ BufAt E s d cap p xs hb

/-- A tuple of coordinates: a `Vec<Coord>`. -/
abbrev TupE : Elem (List Coord) := VecE CoordE 32

/-- A form's coordinate. -/
def coordRs (f : FormRs) : Coord := coordOf ⟨f.terms⟩

/-- The coordinates of a list of tuples of forms, as `tables::flushes` makes them. -/
def coordsRs (fss : List (List FormRs)) : List (List Coord) := fss.map (·.map coordRs)

/-- The capacity that a `Vec<Block>` of `layout_of` stays below. -/
abbrev blkCap : Nat := 1024

section
variable [Kraken.Labels]

/-- **A range that a callee only reads**: data memory, none of the runtime's, off the callee's stack and off the ranges
`areas`. -/
def RoAt (σ : RtState) (S : Nat) (areas : List Blk) (m : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  0 < n ∧ NoWrap a n ∧ ∀ x, InRange a n x →
    (m.dmem.get? x).isSome ∧ ¬ σ.own x ∧ ¬ scratchRet m S x ∧ ¬ InRegions areas x

/-! ## `from_iter` -/

/-- The symbol. -/
def fromLabel : Label :=
  "_RNvXs_NtNtCsgFX3jaOk65H_5alloc3vec21spec_from_iter_nestedINtB6_3VecIBU_NtNtCsfRVUItdVKpH_23lean_vm_core_x86\
    v3clmul4leaf5CoordEEINtB4_18SpecFromIterNestedB13_INtNtNtNtCskADBYZwJmSU_4core4iter8adapters3map3MapINtNtNtB\
    2E_5slice4iter4IterIBU_NtNtCs2L9M1WNSt1a_8verifier6layout4FormEENCNCNvNtB1b_6tables7flushes00EE9from_iterB1b\
    _"

/-- **What `from_iter` takes**: RSI and RDX the start and the end of the buffer of the `Vec<Vec<Form>>` that `s` places,
whose tuples are `fss`: the pushes or the pulls of one table of `tablesRs`. Its blocks are live, off the stack and off
the result; the function reads them and leaves them. RSP is 8 past a multiple of 16. -/
def FromPre (S : Nat) (fss : List (List FormRs)) (s : FormssShape) (σ : RtState) (m : MachineData) : Prop :=
  (∃ t ∈ tablesRs, fss = t.flushes.push ∨ fss = t.flushes.pull) ∧ (rspOf m).toNat % 16 = 8 ∧
    reg m .rsi = s.buf.ptr ∧ reg m .rdx = off s.buf.ptr (24 * fss.length) ∧
    (∃ a, FormssAt m.dmem a fss s) ∧ (∀ b ∈ s.blocks, b ∈ σ.live) ∧
    ∀ x, InRegions s.blocks x → ¬ scratchRet m S x ∧ ¬ InRange (reg m .rdi) 24 x

/-- **The contract of `from_iter`**: each form a coordinate, in new blocks. The code's panics (a coefficient outside
`K`, a monomial of degree above two, a capacity overflow) do not occur for `tablesRs`. -/
def FromTo [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ (fss : List (List FormRs)) (s : FormssShape),
    CTo Stp rt S fromLabel (fun m ↦ objAt m [(.rdi, 24)]) (fun m ↦ [(reg m .rdi, 24)]) [] (FromPre S fss s)
      fun m came m' ↦ VecE TupE 24 m'.dmem (reg m .rdi) (coordsRs fss) came

/-! ## `extend_trusted` -/

/-- The symbol. -/
def extLabel : Label :=
  "_RINvMsk_NtCsgFX3jaOk65H_5alloc3vecINtB6_3VecNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf5BlockE14extend\
    _trustedINtNtNtNtCskADBYZwJmSU_4core4iter8adapters3map3MapINtNtB6_9into_iter8IntoIterIBx_NtBI_5CoordEENCNvNt\
    NtBK_3cpu6layout9layout_ofs1_0EEBK_"

/-- The blocks that table `t` adds for the tuples `css`, at height `ka` and with `ro` rows. -/
def tabBlocks (t ka ro : Nat) (css : List (List Coord)) : List Block :=
  css.map fun cs ↦ ⟨ka, ro, cs.map (offsetCoord (globalColumnBases.getD t 0))⟩

/-- The places that the closure of `extend_trusted` holds: `&taus`, `&t`, `&rows` and `&base`. -/
structure ExtRefs where
  taus : BitVec 64
  t : BitVec 64
  rows : BitVec 64
  base : BitVec 64

/-- **What `extend_trusted` takes**: at RDI the `Vec<Block>` with `bs`, its heap blocks `hv`; at RSI the
`IntoIter<Vec<Coord>>` over all of `css`, its heap blocks `hi`, and the closure's four references; the tuples are the
pushes or the pulls of table `t < 6`. The loaded image, for `offset_coords`. RSP is 8 past a multiple of 16. -/
def ExtPre (S t ka ro : Nat) (bs : List Block) (css : List (List Coord)) (hv hi : List Blk) (x : ExtRefs) (σ : RtState)
    (m : MachineData) : Prop :=
  let v := reg m .rdi; let a := reg m .rsi; let ar := (v, 24) :: (a, 64) :: (hv ++ hi)
  (rspOf m).toNat % 16 = 8 ∧ t < 6 ∧ (css = (flushesRs.getD t ([], [])).1 ∨ css = (flushesRs.getD t ([], [])).2) ∧
    bs.length + css.length ≤ 512 ∧ VecC BlkAt 40 blkCap m.dmem v bs hv ∧
    (∃ cap p, UsizeAt m.dmem a p.toNat ∧ UsizeAt m.dmem (off a 8) p.toNat ∧ UsizeAt m.dmem (off a 16) cap ∧
      UsizeAt m.dmem (off a 24) (off p (24 * css.length)).toNat ∧ BufAt TupE 24 m.dmem cap p css hi) ∧
    UsizeAt m.dmem (off a 32) x.taus.toNat ∧ UsizeAt m.dmem (off a 40) x.t.toNat ∧
    UsizeAt m.dmem (off a 48) x.rows.toNat ∧ UsizeAt m.dmem (off a 56) x.base.toNat ∧
    UsizeAt m.dmem (off x.taus (8 * t)) ka ∧ UsizeAt m.dmem x.t t ∧ UsizeAt m.dmem (off x.rows (8 * t)) ro ∧
    UsizeAt m.dmem x.base (globalColumnBases.getD t 0) ∧
    (∀ r ∈ [(x.taus, 48), (x.t, 8), (x.rows, 48), (x.base, 8)], RoAt σ S ar m r.1 r.2) ∧ ImageRead layoutImage σ S ar m

/-- **The contract of `extend_trusted`**: the `Vec` has the table's blocks at its end; the iterator is spent, its buffer
free. `panic_bounds_check` is not reached, `t < 6`. -/
def ExtTo [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ (t ka ro : Nat) (bs : List Block) (css : List (List Coord)) (hv hi : List Blk) (x : ExtRefs),
    CTo Stp rt S extLabel (fun m ↦ objAt m [(.rdi, 24), (.rsi, 64)]) (fun m ↦ [(reg m .rdi, 24), (reg m .rsi, 64)])
      (hv ++ hi) (ExtPre S t ka ro bs css hv hi x)
      fun m came m' ↦ VecC BlkAt 40 blkCap m'.dmem (reg m .rdi) (bs ++ tabBlocks t ka ro css) came

/-! ## The drops of `tables()`' result -/

/-- `drop_glue::<Table>`, the prover's copy. -/
def dropTableLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtCs2L9M1WNSt1a_8verifier6layout5TableECsfRVUItdVKpH_23lean_vm_cor\
    e_x86v3clmul"

/-- **The contract of the drop of one table of `tablesRs`**: it frees the table's blocks and writes nothing. -/
def DropTableTo [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ (t : TableRs) (s : TableShape),
    CTo Stp rt S dropTableLabel (fun m ↦ objAt m [(.rdi, 104)]) (fun _ ↦ []) s.blocks
      (fun _ m ↦ t ∈ tablesRs ∧ TableAt m.dmem (reg m .rdi) t s) fun _ came _ ↦ came = []

/-- `drop_glue::<[Table]>`, the verifier's copy. -/
def dropTablesLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueSNtNtCs2L9M1WNSt1a_8verifier6layout5TableEBG_"

/-- **The contract of the drop of the slice of all six tables.** -/
def DropTablesTo [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ ss : List TableShape,
    CTo Stp rt S dropTablesLabel (fun m ↦ objAt m [(.rdi, 624)]) (fun _ ↦ []) (ss.flatMap TableShape.blocks)
      (fun _ m ↦ (reg m .rsi).toNat = 6 ∧ ss.length = 6 ∧ ∀ i (h : i < tablesRs.length) (h' : i < ss.length),
        TableAt m.dmem (off (reg m .rdi) (104 * i)) tablesRs[i] ss[i]) fun _ came _ ↦ came = []

/-! ## The drop of the rest of the iterator over the tables -/

/-- `drop_glue::<[[Vec<Vec<Coord>>; 2]]>`. -/
def dropPairsLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueSAINtNtCsgFX3jaOk65H_5alloc3vec3VecIBE_NtNtCsfRVUItdVKpH_23lean_vm_c\
    ore_x86v3clmul4leaf5CoordEEj2_EB1i_"

/-- **Its contract on no element**: the loop over the six tables took them all. It has no stop. -/
def DropPairsTo [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  CTo Stp rt S dropPairsLabel (fun _ ↦ []) (fun _ ↦ []) [] (fun _ m ↦ reg m .rsi = 0) fun _ came _ ↦ came = []

/-! ## The sort of the pairs -/

/-- `driftsort_main` for `BTreeMap<usize, u64>::from_iter`. -/
def sortLabel : Label :=
  "_RINvNtNtNtCskADBYZwJmSU_4core5slice4sort6stable14driftsort_mainTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSBZ_7s\
    ort_byNCINvXs1o_NtNtNtB1b_11collections5btree3mapINtB1X_8BTreeMapjyEINtNtNtNtB8_4iter6traits7collect12FromIt\
    eratorBZ_E9from_iterINtNtNtB2U_8adapters3zip3ZipINtNtNtB1b_3vec9into_iter8IntoIterjEIB4e_yEEE0E0INtB4i_3VecB\
    Z_EECs2L9M1WNSt1a_8verifier"

/-- **Its contract on the 108 pairs, already in order**: the sort finds one run and writes nothing outside its stack. It
calls no function of the runtime and has no stop. -/
def SortedTo [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ ks : List Nat,
    CTo Stp rt S sortLabel (fun m ↦ objAt m [(.rdi, 1728)]) (fun _ ↦ []) []
      (fun _ m ↦ (reg m .rsi).toNat = 108 ∧ ks.length = 108 ∧ ks.Pairwise (· < ·) ∧
        ∀ i (h : i < ks.length), UsizeAt m.dmem (off (reg m .rdi) (16 * i)) ks[i]) fun _ came _ ↦ came = []

end

/-! ## The map of the offsets

`BTreeMap<usize, u64>::from_iter` puts 108 pairs in order into leaves of 11, with a pair of the root between two leaves:
nine full leaves, nine pairs in the root and a last leaf with no pair. Then `fix_right_border` moves 5 pairs to the last
leaf. So the tree is always the same: the root with 9 pairs, and 10 leaves with 8 times 11, then 6 and 5 pairs. -/

/-- The number of pairs of leaf `j`. -/
def leafLen (j : Nat) : Nat := if j < 8 then 11 else if j = 8 then 6 else 5

/-- The place of leaf `j`'s first pair. -/
def leafAt (j : Nat) : Nat := if j < 9 then 12 * j else 103

/-- The place of the root's pair `i`. -/
def rootAt (i : Nat) : Nat := if i < 8 then 12 * i + 11 else 102

/-- The first `n` pairs of a node at `a` are those of `kv` from place `p i`. -/
def PairsAt (d : DataMem) (a : BitVec 64) (n : Nat) (p : Nat → Nat) (kv : Nat → Nat × Nat) : Prop :=
  ∀ i < n, UsizeAt d (off a (8 + 8 * i)) (kv (p i)).1 ∧ UsizeAt d (off a (96 + 8 * i)) (kv (p i)).2

/-- **The tree** with the root at `r` and the leaves at `l`: a node has its parent at 0, its keys from 8, its values
from 96, its index in the parent at 184, its length at 186, and the root its children from 192. -/
structure TreeAt (d : DataMem) (r : BitVec 64) (l : Nat → BitVec 64) (kv : Nat → Nat × Nat) : Prop where
  parent : UsizeAt d r 0
  len : WordAt d (off r 186) 2 9
  pairs : PairsAt d r 9 rootAt kv
  edges : ∀ j < 10, UsizeAt d (off r (192 + 8 * j)) (l j).toNat
  leafParent : ∀ j < 10, UsizeAt d (l j) r.toNat ∧ WordAt d (off (l j) 184) 2 j ∧ WordAt d (off (l j) 186) 2 (leafLen j)
  leafPairs : ∀ j < 10, PairsAt d (l j) (leafLen j) (leafAt j + ·) kv

/-- Its blocks. -/
def treeBlocks (r : BitVec 64) (l : Nat → BitVec 64) : List Blk := (r, 288) :: (List.range 10).map fun j ↦ (l j, 192)

/-- `drop_glue::<BTreeMap<usize, u64>>`. -/
def dropMapLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtNtCsgFX3jaOk65H_5alloc11collections5btree3map8BTreeMapjyEECs2\
    L9M1WNSt1a_8verifier"

/-- **The contract of the map's drop**: at RDI the root, the height 1 and the length 108. It frees the 11 nodes. Its
`unwrap_failed` is not reached. -/
def DropMapTo [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ (r : BitVec 64) (l : Nat → BitVec 64) (kv : Nat → Nat × Nat),
    CTo Stp rt S dropMapLabel (fun m ↦ objAt m [(.rdi, 24)]) (fun _ ↦ []) (treeBlocks r l)
      (fun _ m ↦ UsizeAt m.dmem (reg m .rdi) r.toNat ∧ UsizeAt m.dmem (off (reg m .rdi) 8) 1 ∧
        UsizeAt m.dmem (off (reg m .rdi) 16) 108 ∧ TreeAt m.dmem r l kv) fun _ came _ ↦ came = []

end

end ProverAsm.Bus.X64.LayoutOf.Tail
