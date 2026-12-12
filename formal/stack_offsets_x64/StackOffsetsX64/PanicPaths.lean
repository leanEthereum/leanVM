module

public import Kraken.X64.OmniSemantics
public import Kraken.X64.Parser
public import StackOffsetsX64.Body
import StackOffsetsX64.TextLookup
import all Kraken.Mem

/-!
# The linked panic paths as Kraken directive rows

`panicCode` lays out 13 rows `(pc, Sized Directive)` from four ranges of the linked image, at the addresses where
GNU ld and LLD both place them. Each range has the same bytes in both images, while the padding between the
ranges differs. `panic_bounds_check` starts at `0x4006b9`:

| Range | Symbol | Rows |
| --- | --- | --- |
| `[0x400580, 0x400582)` | `__rustc::rust_begin_unwind`, its first `ud2` | 1 |
| `[0x4006a0, 0x4006a9)` | `alloc::raw_vec::capacity_overflow` | 3 |
| `[0x4006b0, 0x4006c2)` | `core::slice::index::slice_index_fail`, `core::panicking::panic_bounds_check` | 6 |
| `[0x4006d0, 0x4006d9)` | `core::panicking::panic_nounwind_fmt` | 3 |

The functions other than `rust_begin_unwind` are each `push %rbp; mov %rsp,%rbp; call`. The calls carry numeric
displacements, and `panicCallTargets` computes each target, `pc + size + displacement`: the three calls at
`0x4006a4`, `0x4006b4` and `0x4006bd` reach `panic_nounwind_fmt` at `0x4006d0`, and its call at `0x4006d4`
reaches `rust_begin_unwind` at `0x400580`. No row jumps to a label, so the rows bind no label.

Kraken has no `ud2`: the row at `0x400580` is the raw bytes `0f 0b`, as `EntrySetup.lean` models the stub's raw
`syscall` rows. `Directive.interp` sends a nonempty byte array to `.unimplemented`, so Kraken's `step1` does not
execute the row. The runs below therefore stop by reaching `0x400580`, not by executing the `ud2`.

`panicText` is an executable at `0x400580` that places each row at its address, with zero bytes (`panicGap`) in
place of the bytes between the ranges: other functions and padding, which the rows do not model and which differ
between the linkers (GNU ld pads with NOPs, LLD with `int3`). `PanicAt e` requires each row alone at its address,
and `panicTextAt` proves it for `panicText`. `bodyPanicTextAt` shows that `Body.BodyAt e` and `PanicAt e` hold
together, for the executable `bodyPanicText` that holds the body and the panic rows.

## The runs

For any executable that satisfies `PanicAt e`, and any machine data `s` whose RSP is `r`, the run from each entry
reaches `0x400580`, before executing the `ud2` there, in a state that the theorem gives in full, built from
`framePush`, the effect of `push %rbp; mov %rsp,%rbp`, and `callPush`, that of a `call` with its return address. The
theorems state that final state, not the order of the writes along the run:

- `panicNounwindFmtReachesUd2`, from `0x4006d0`: memory holds RBP's value at `r - 8` and the return address
  `0x4006d9` at `r - 16`, RSP is `r - 16` and RBP `r - 8`.
- `panicBoundsCheckReachesUd2`, from `0x4006b9`: memory holds RBP's value at `r - 8`, the return address
  `0x4006c2` at `r - 16`, `r - 8` at `r - 24` and the return address `0x4006d9` at `r - 32`, RSP is `r - 32` and
  RBP `r - 24`.
- `capacityOverflowReachesUd2`, from `0x4006a0`: as from `0x4006b9`, with the return address `0x4006a9` at
  `r - 16`.

The other registers, the status flags, the direction flag and every other byte of memory keep their values. Under
`Body.BodyAt e` as well, `bodyBoundsCheckCallReachesUd2` and `bodyNounwindFmtCallReachesUd2` start at the body's calls
of `panic_bounds_check` at `0x4002da` and of `panic_nounwind_fmt` at `0x4002df`: their final state is the callee's from
the call's successor, which holds the return address, `0x4002df` or `0x4002e4`, at `r - 8` with RSP `r - 8`. These final
states leave memory unchanged outside the 40 and 24 bytes below `r`. The rows of `slice_index_fail` at `0x4006b0` are
laid out and replayed with their range, but no run theorem starts there.

Each theorem's one premise on the state is that Kraken's memory holds the bytes that the run stores: the 16, 32,
40 or 24 bytes below RSP, as one `Mem.loadInt` that returns a value. Kraken's store needs that, and otherwise ends
in `nonmem_store`, which no postcondition satisfies. Kraken checks no write permission: `Effects.All` passes
every `require_write_access`. Its x86-64 `push` and `call` check no stack alignment. RSP may hold any value, and
the addresses wrap modulo `2^64`.

These theorems do not state that a run of the body reaches its call rows, that the stack below the body's frame
holds these bytes on the fixture's path, or anything about the `ud2` itself or the code after it. They do not
cover the 22 other calls of `capacity_overflow`, `panic_bounds_check`, `panic_nounwind_fmt` and `slice_index_fail`
that the disassembly of both linked images shows, in `driftsort_main`, `drift::sort`, `stable::quicksort`,
`insertion_sort_shift_left`, `bidirectional_merge`, `sort4_stable` and `median3_rec`. No Lean theorem derives
the rows from file bytes: the correspondence rests on the encoding replay (`replay/replay-panic.sh`, which runs
`cli/PanicEncodingReplay.lean`) and on the digests of the four linked ranges (`replay/README.md`).
-/

@[expose] public section

namespace StackOffsetsX64.PanicPaths

/-- The 13 rows of the four linked panic ranges: each row's address and its sized directive. The row at
`0x400580` is the raw `ud2` bytes `0f 0b`. -/
def panicCode : List (Int64 × Kraken.Sized Directive) :=
  [ (0x400580, ⟨.byteArray ⟨#[0x0f, 0x0b]⟩, 2⟩)
  , (0x4006a0, ⟨⸨dir| push %rbp⸩, 1⟩)
  , (0x4006a1, ⟨⸨dir| mov %rsp,%rbp⸩, 3⟩)
  , (0x4006a4, ⟨.instr (.regular .W64 .W64 (.call (.rel (.int64 0x27)))), 5⟩)
  , (0x4006b0, ⟨⸨dir| push %rbp⸩, 1⟩)
  , (0x4006b1, ⟨⸨dir| mov %rsp,%rbp⸩, 3⟩)
  , (0x4006b4, ⟨.instr (.regular .W64 .W64 (.call (.rel (.int64 0x17)))), 5⟩)
  , (0x4006b9, ⟨⸨dir| push %rbp⸩, 1⟩)
  , (0x4006ba, ⟨⸨dir| mov %rsp,%rbp⸩, 3⟩)
  , (0x4006bd, ⟨.instr (.regular .W64 .W64 (.call (.rel (.int64 0xe)))), 5⟩)
  , (0x4006d0, ⟨⸨dir| push %rbp⸩, 1⟩)
  , (0x4006d1, ⟨⸨dir| mov %rsp,%rbp⸩, 3⟩)
  , (0x4006d4, ⟨.instr (.regular .W64 .W64 (.call (.rel (.int64 (-0x159))))), 5⟩) ]

example : (⟨⸨dir| push %rbp⸩, 1⟩ : Kraken.Sized Directive).directive =
    .instr (.regular .W64 .W64 (.push (.reg (.low .rbp .W64)))) := rfl
example : (⟨⸨dir| mov %rsp,%rbp⸩, 3⟩ : Kraken.Sized Directive).directive =
    .instr (.regular .W64 .W64 (.mov (.reg (.low .rbp .W64)) (.reg (.low .rsp .W64)))) := rfl

/-- The zero bytes from `pc` to `next` as one byte array, or nothing if `next` is `pc`. -/
def panicGap (pc next : Int64) : List (Kraken.Sized Directive) :=
  let n := (next - pc).toBitVec.toNat
  if n = 0 then [] else [⟨.byteArray ⟨Array.replicate n 0⟩, n⟩]

/-- The panic rows as an executable at `0x400580`: each row of `panicCode`, followed by zero bytes up to the next
row's address, and the last row ending at `0x4006d9`. -/
def panicText : Executable :=
  ⟨0x400580, (panicCode.zip ((panicCode.drop 1).map (·.1) ++ [0x4006d9])).flatMap
    fun ((pc, instr), next) => instr :: panicGap (pc + .ofNat instr.size) next⟩

/-- The panic rows placed in `e`: at each row's address, `e` holds that row's directive alone. This includes the
`ud2` row at `0x400580`, which no run theorem steps: it ties the address that the runs reach to the replayed `ud2`
bytes. -/
def PanicAt (e : Executable) : Prop :=
  ∀ pc instr, (pc, instr) ∈ panicCode → e.directivesAtAddress pc = [instr]

private theorem textRows :
    panicCode.all (fun (pc, instr) =>
      decide (TextLookup.keysAt panicText pc = TextLookup.keys [instr])) = true := by
  decide +kernel

/-- `panicText` satisfies `PanicAt`. -/
theorem panicTextAt : PanicAt panicText := fun _ _ row =>
  TextLookup.directivesAtAddress_of_keys (of_decide_eq_true (List.all_eq_true.mp textRows _ row))

/-- The four call rows of the panic ranges and their targets. -/
theorem panicCallTargets :
    panicCode.filterMap Body.callTarget? =
      [(0x4006a4, 0x4006d0), (0x4006b4, 0x4006d0), (0x4006bd, 0x4006d0), (0x4006d4, 0x400580)] := by
  decide +kernel

/-- Machine data `s` after `push %rbp; mov %rsp,%rbp`: RBP's value stored at RSP - 8, and both RSP and RBP set to
RSP - 8. -/
def framePush (s : MachineData) : MachineData :=
  { s with
    regs := { s.regs with rsp := s.regs.rsp - 8, rbp := s.regs.rsp - 8 }
    dmem := s.dmem.storeInt (s.regs.rsp.toBitVec - 8) 8 s.regs.rbp.toBitVec.toInt }

/-- Machine data `s` after a `call` whose return address is `ra`: `ra` stored at RSP - 8, and RSP set to
RSP - 8. -/
def callPush (s : MachineData) (ra : Int64) : MachineData :=
  { s with
    regs := { s.regs with rsp := s.regs.rsp - 8 }
    dmem := s.dmem.storeInt (s.regs.rsp.toBitVec - 8) 8 ra.toBitVec.toInt }

private theorem pushStep [Kraken.Labels] (s : MachineData) (pc : Int64)
    (present : (s.dmem.loadInt (s.regs.rsp.toBitVec - 8) 8).isSome) (post : MachineState → Prop) :
    (Directives.interp [⟨⸨dir| push %rbp⸩, 1⟩] s pc (fun pc s => .done ⟨s, pc⟩)).All post ↔
      post ⟨{ s with
        regs := { s.regs with rsp := s.regs.rsp - 8 }
        dmem := s.dmem.storeInt (s.regs.rsp.toBitVec - 8) 8 s.regs.rbp.toBitVec.toInt }, pc + 1⟩ := by
  obtain ⟨_, old⟩ := Option.isSome_iff_exists.mp present
  simp only [Directives.interp, Directive.interp, Instr.interp, Operation.interp, Operand.interp,
    RegOrMem.interp, MachineData.store, Kraken.Effects.All, Kraken.Effects.All_require_write_access]
  have source : s.regs.get (.low .rbp .W64) = s.regs.rbp.toBitVec := by
    simp [Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, BitVec.take, BitVec.drop]
  have rsp : s.regs.get64 .rsp - Width.W64.bytesv = s.regs.rsp.toBitVec - 8 := rfl
  simp only [source, rsp, Width.bytes, old]
  rfl

private theorem movStep [Kraken.Labels] (s : MachineData) (pc : Int64) (post : MachineState → Prop) :
    (Directives.interp [⟨⸨dir| mov %rsp,%rbp⸩, 3⟩] s pc (fun pc s => .done ⟨s, pc⟩)).All post ↔
      post ⟨{ s with regs := { s.regs with rbp := s.regs.rsp } }, pc + 3⟩ := by
  simp only [Directives.interp, Directive.interp, Instr.interp, Operation.interp, Operand.interp,
    RegOrMem.interp, MachineData.set, Kraken.Effects.All]
  have source : s.regs.get (.low .rsp .W64) = s.regs.rsp.toBitVec := by
    simp [Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, BitVec.take, BitVec.drop]
  rw [source]
  rfl

private theorem callStep [Kraken.Labels] (s : MachineData) (pc rel : Int64)
    (present : (s.dmem.loadInt (s.regs.rsp.toBitVec - 8) 8).isSome) (post : MachineState → Prop) :
    (Directives.interp [⟨.instr (.regular .W64 .W64 (.call (.rel (.int64 rel)))), 5⟩] s pc
        (fun pc s => .done ⟨s, pc⟩)).All post ↔
      post ⟨callPush s (pc + 5), pc + 5 + rel⟩ := by
  obtain ⟨_, old⟩ := Option.isSome_iff_exists.mp present
  simp only [Directives.interp, Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
    ConstExpr.interp!, MachineData.store, Kraken.Effects.All, Kraken.Effects.All_require_write_access]
  have rsp : s.regs.get64 .rsp - Width.W64.bytesv = s.regs.rsp.toBitVec - 8 := rfl
  simp only [rsp, Width.bytes, old]
  rfl

/-- The `n` bytes below `top` are present in `m`. -/
private def Below (m : DataMem) (top : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, (m.get? (top - BitVec.ofNat 64 (i + 1))).isSome

private theorem mapM_isSome {α β : Type} (f : α → Option β) : ∀ {l : List α},
    (l.mapM f).isSome ↔ ∀ x ∈ l, (f x).isSome
  | [] => by simp
  | x :: l => by
    rw [List.mapM_cons]
    cases h : f x <;> simp [h, ← mapM_isSome f (l := l)]
    cases l.mapM f <;> simp

private theorem loadInt_isSome {m : DataMem} {a : BitVec 64} {n : Nat} :
    (m.loadInt a n).isSome ↔ ∀ i < n, (m.get? (a + BitVec.ofNat 64 i)).isSome := by
  simp only [Mem.loadInt, Mem.loadBytes, Option.isSome_map, List.mapM_map, Function.comp_def, id, mapM_isSome,
    List.mem_range]

private theorem below_of_loadInt {m : DataMem} {top : BitVec 64} {n : Nat}
    (present : (m.loadInt (top - BitVec.ofNat 64 n) n).isSome) : Below m top n := by
  intro i below
  have byte := loadInt_isSome.mp present (n - (i + 1)) (by omega)
  have address :
      top - BitVec.ofNat 64 n + BitVec.ofNat 64 (n - (i + 1)) = top - BitVec.ofNat 64 (i + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rwa [address] at byte

private theorem below_mono {m : DataMem} {top : BitVec 64} {n k : Nat} (present : Below m top n)
    (le : k ≤ n) : Below m top k :=
  fun i below => present i (by omega)

private theorem below_store {m : DataMem} {top : BitVec 64} {n : Nat} (b : BitVec 64) (k : Nat) (v : Int)
    (present : Below m top n) : Below (m.storeInt b k v) top n := by
  intro i below
  change ((m ∪ (Int.toBytes k v).At b)[top - BitVec.ofNat 64 (i + 1)]?).isSome
  rw [Std.ExtHashMap.getElem?_union]
  have byte := present i below
  simp only [Std.ExtHashMap.get?_eq_getElem?] at byte
  cases ((Int.toBytes k v).At b)[top - BitVec.ofNat 64 (i + 1)]? <;> simp [byte]

private theorem below_sub {m : DataMem} {top : BitVec 64} {n : Nat} (present : Below m top (n + 8)) :
    Below m (top - 8) n := by
  intro i below
  have address : top - 8 - BitVec.ofNat 64 (i + 1) = top - BitVec.ofNat 64 (i + 8 + 1) := by
    rw [BitVec.sub_sub]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  rw [address]
  exact present (i + 8) (by omega)

private theorem loadInt_of_below {m : DataMem} {top : BitVec 64} {n : Nat} (present : Below m top n)
    (fits : 8 ≤ n) : (m.loadInt (top - 8) 8).isSome := by
  refine loadInt_isSome.mpr fun i below => ?_
  have address : top - 8 + BitVec.ofNat 64 i = top - BitVec.ofNat 64 (7 - i + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat,
      show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
    omega
  rw [address]
  exact present (7 - i) (by omega)

private theorem below_callPush {s : MachineData} {n : Nat} (ra : Int64)
    (present : Below s.dmem s.regs.rsp.toBitVec (n + 8)) :
    Below (callPush s ra).dmem (callPush s ra).regs.rsp.toBitVec n := by
  simpa [callPush] using below_sub (below_store _ _ _ present)

private theorem below_framePush {s : MachineData} {n : Nat}
    (present : Below s.dmem s.regs.rsp.toBitVec (n + 8)) :
    Below (framePush s).dmem (framePush s).regs.rsp.toBitVec n := by
  simpa [framePush] using below_sub (below_store _ _ _ present)

private theorem rowStep {e : Executable} (placed : PanicAt e) {pc : Int64} {instr : Kraken.Sized Directive}
    (row : (pc, instr) ∈ panicCode) (s : MachineData) (post : MachineState → Prop) :
    step1 e ⟨s, pc⟩ post ↔
      (@Directives.interp e.labels [instr] s pc (fun pc s => .done ⟨s, pc⟩)).All post := by
  unfold step1
  simp only [Executable.step, placed pc instr row]

private theorem advance {e : Executable} {post : MachineState → Prop} {s t : MachineState}
    (step : step1 e s (· = t)) (next : Eventually (step1 e) post t) :
    Eventually (step1 e) post s :=
  .step s (· = t) step (fun _ eq => eq ▸ next)

/-- The run of `push %rbp; mov %rsp,%rbp; call` at `pc`, `mov` and `call`, to `target`. -/
private theorem frameCallRun {e : Executable} (placed : PanicAt e) {pc mov call ret target rel : Int64}
    (pushRow : (pc, ⟨⸨dir| push %rbp⸩, 1⟩) ∈ panicCode)
    (movRow : (mov, ⟨⸨dir| mov %rsp,%rbp⸩, 3⟩) ∈ panicCode)
    (callRow : (call, ⟨.instr (.regular .W64 .W64 (.call (.rel (.int64 rel)))), 5⟩) ∈ panicCode)
    (movAt : pc + 1 = mov) (callAt : mov + 3 = call) (retAt : call + 5 = ret)
    (targetAt : ret + rel = target)
    (s : MachineData) (present : Below s.dmem s.regs.rsp.toBitVec 16) (post : MachineState → Prop)
    (next : Eventually (step1 e) post ⟨callPush (framePush s) ret, target⟩) :
    Eventually (step1 e) post ⟨s, pc⟩ := by
  letI := e.labels
  refine advance ((rowStep placed pushRow s _).mpr
    ((pushStep s pc (loadInt_of_below present (by omega)) _).mpr rfl)) ?_
  rw [movAt]
  refine advance (t := ⟨framePush s, mov + 3⟩) ((rowStep placed movRow _ _).mpr ((movStep _ mov _).mpr rfl)) ?_
  rw [callAt]
  refine advance ((rowStep placed callRow _ _).mpr
    ((callStep (framePush s) call rel (loadInt_of_below (below_framePush (n := 8) present) (by omega)) _).mpr
      rfl)) ?_
  rw [retAt, targetAt]
  exact next

private theorem nounwindFmtRun {e : Executable} (placed : PanicAt e) (s : MachineData)
    (present : Below s.dmem s.regs.rsp.toBitVec 16) :
    Eventually (step1 e) (· = ⟨callPush (framePush s) 0x4006d9, 0x400580⟩) ⟨s, 0x4006d0⟩ :=
  frameCallRun placed (List.mem_of_getElem? (i := 10) rfl) (List.mem_of_getElem? (i := 11) rfl)
    (List.mem_of_getElem? (i := 12) rfl) (by decide) (by decide) (by decide) (by decide) s present _
    (.done _ rfl)

/-- The run of a wrapper `push %rbp; mov %rsp,%rbp; call` that calls `panic_nounwind_fmt`, to `0x400580`. -/
private theorem wrapperRun {e : Executable} (placed : PanicAt e) {pc mov call ret rel : Int64}
    (pushRow : (pc, ⟨⸨dir| push %rbp⸩, 1⟩) ∈ panicCode)
    (movRow : (mov, ⟨⸨dir| mov %rsp,%rbp⸩, 3⟩) ∈ panicCode)
    (callRow : (call, ⟨.instr (.regular .W64 .W64 (.call (.rel (.int64 rel)))), 5⟩) ∈ panicCode)
    (movAt : pc + 1 = mov) (callAt : mov + 3 = call) (retAt : call + 5 = ret)
    (targetAt : ret + rel = 0x4006d0) (s : MachineData) (present : Below s.dmem s.regs.rsp.toBitVec 32) :
    Eventually (step1 e)
      (· = ⟨callPush (framePush (callPush (framePush s) ret)) 0x4006d9, 0x400580⟩) ⟨s, pc⟩ :=
  frameCallRun placed pushRow movRow callRow movAt callAt retAt targetAt s (below_mono present (by omega)) _
    (nounwindFmtRun placed _ (below_callPush _ (below_framePush present)))

/-- From `panic_nounwind_fmt` at `0x4006d0`, under `PanicAt e`: if memory holds the 16 bytes below RSP, the run
reaches `0x400580` with RBP's value stored at RSP - 8, the return address `0x4006d9` at RSP - 16, RSP set to
RSP - 16 and RBP to RSP - 8, and nothing else changed. -/
theorem panicNounwindFmtReachesUd2 {e : Executable} (placed : PanicAt e) (s : MachineData)
    (present : (s.dmem.loadInt (s.regs.rsp.toBitVec - 16) 16).isSome) :
    Eventually (step1 e) (· = ⟨callPush (framePush s) 0x4006d9, 0x400580⟩) ⟨s, 0x4006d0⟩ :=
  nounwindFmtRun placed s (below_of_loadInt (n := 16) present)

private theorem boundsCheckRun {e : Executable} (placed : PanicAt e) (s : MachineData)
    (present : Below s.dmem s.regs.rsp.toBitVec 32) :
    Eventually (step1 e)
      (· = ⟨callPush (framePush (callPush (framePush s) 0x4006c2)) 0x4006d9, 0x400580⟩) ⟨s, 0x4006b9⟩ :=
  wrapperRun placed (List.mem_of_getElem? (i := 7) rfl) (List.mem_of_getElem? (i := 8) rfl)
    (List.mem_of_getElem? (i := 9) rfl) (by decide) (by decide) (by decide) (by decide) s present

/-- From `panic_bounds_check` at `0x4006b9`, under `PanicAt e`: if memory holds the 32 bytes below RSP, the run
reaches `0x400580` through `panic_nounwind_fmt`, with RBP's value stored at RSP - 8, the return address
`0x4006c2` at RSP - 16, RSP - 8 at RSP - 24 and the return address `0x4006d9` at RSP - 32, RSP set to RSP - 32 and
RBP to RSP - 24, and nothing else changed. -/
theorem panicBoundsCheckReachesUd2 {e : Executable} (placed : PanicAt e) (s : MachineData)
    (present : (s.dmem.loadInt (s.regs.rsp.toBitVec - 32) 32).isSome) :
    Eventually (step1 e)
      (· = ⟨callPush (framePush (callPush (framePush s) 0x4006c2)) 0x4006d9, 0x400580⟩) ⟨s, 0x4006b9⟩ :=
  boundsCheckRun placed s (below_of_loadInt (n := 32) present)

/-- From `capacity_overflow` at `0x4006a0`, under `PanicAt e`: if memory holds the 32 bytes below RSP, the run
reaches `0x400580` through `panic_nounwind_fmt`, with the stores of `panicBoundsCheckReachesUd2` except that the
return address at RSP - 16 is `0x4006a9`. -/
theorem capacityOverflowReachesUd2 {e : Executable} (placed : PanicAt e) (s : MachineData)
    (present : (s.dmem.loadInt (s.regs.rsp.toBitVec - 32) 32).isSome) :
    Eventually (step1 e)
      (· = ⟨callPush (framePush (callPush (framePush s) 0x4006a9)) 0x4006d9, 0x400580⟩) ⟨s, 0x4006a0⟩ :=
  wrapperRun placed (List.mem_of_getElem? (i := 1) rfl) (List.mem_of_getElem? (i := 2) rfl)
    (List.mem_of_getElem? (i := 3) rfl) (by decide) (by decide) (by decide) (by decide) s
    (below_of_loadInt (n := 32) present)

private theorem bodyCallStep {e : Executable} (body : Body.BodyAt e) {pc rel : Int64}
    (row : (pc, ⟨.instr (.regular .W64 .W64 (.call (.rel (.int64 rel)))), 5⟩) ∈ Body.bodyCode)
    (s : MachineData) (present : Below s.dmem s.regs.rsp.toBitVec 8) :
    step1 e ⟨s, pc⟩ (· = ⟨callPush s (pc + 5), pc + 5 + rel⟩) := by
  unfold step1
  rw [Body.bodyStep body row]
  letI := e.labels
  exact (callStep s pc rel (loadInt_of_below present (by omega)) _).mpr rfl

/-- From the body's call of `panic_bounds_check` at `0x4002da`, under `Body.BodyAt e` and `PanicAt e`: if memory
holds the 40 bytes below RSP, the run reaches `0x400580` in the state that `panicBoundsCheckReachesUd2` gives from
the call's successor, which holds the return address `0x4002df` at RSP - 8 with RSP lowered by 8. -/
theorem bodyBoundsCheckCallReachesUd2 {e : Executable} (body : Body.BodyAt e) (placed : PanicAt e)
    (s : MachineData) (present : (s.dmem.loadInt (s.regs.rsp.toBitVec - 40) 40).isSome) :
    Eventually (step1 e)
      (· = ⟨callPush (framePush (callPush (framePush (callPush s 0x4002df)) 0x4006c2)) 0x4006d9, 0x400580⟩)
      ⟨s, 0x4002da⟩ := by
  have below := below_of_loadInt (n := 40) present
  exact advance (bodyCallStep body (List.mem_of_getElem? (i := 114) rfl) s (below_mono below (by omega)))
    (boundsCheckRun placed _ (below_callPush _ below))

/-- From the body's call of `panic_nounwind_fmt` at `0x4002df`, under `Body.BodyAt e` and `PanicAt e`: if memory
holds the 24 bytes below RSP, the run reaches `0x400580` in the state that `panicNounwindFmtReachesUd2` gives from
the call's successor, which holds the return address `0x4002e4` at RSP - 8 with RSP lowered by 8. -/
theorem bodyNounwindFmtCallReachesUd2 {e : Executable} (body : Body.BodyAt e) (placed : PanicAt e)
    (s : MachineData) (present : (s.dmem.loadInt (s.regs.rsp.toBitVec - 24) 24).isSome) :
    Eventually (step1 e) (· = ⟨callPush (framePush (callPush s 0x4002e4)) 0x4006d9, 0x400580⟩)
      ⟨s, 0x4002df⟩ := by
  have below := below_of_loadInt (n := 24) present
  exact advance (bodyCallStep body (List.mem_of_getElem? (i := 115) rfl) s (below_mono below (by omega)))
    (nounwindFmtRun placed _ (below_callPush _ below))

/-- The body and the panic rows in one executable at `0x400120`: `bodyText`'s directives, zero bytes from the end of
the body at `0x4002e4` to `0x400580`, then `panicText`'s directives. -/
def bodyPanicText : Executable :=
  ⟨0x400120, Body.bodyText.program ++ panicGap 0x4002e4 0x400580 ++ panicText.program⟩

private theorem bodyPanicBodyRows :
    Body.bodyCode.all (fun (pc, instr) =>
      decide (TextLookup.keysAt bodyPanicText pc = TextLookup.keys (Body.bodyLabelsAt pc ++ [instr]))) = true := by
  decide +kernel

private theorem bodyPanicLabels :
    Body.bodyLabels.all (fun (name, addr) =>
      decide (TextLookup.labelAt bodyPanicText name = some addr)) = true := by
  decide +kernel

private theorem bodyPanicRows :
    panicCode.all (fun (pc, instr) =>
      decide (TextLookup.keysAt bodyPanicText pc = TextLookup.keys [instr])) = true := by
  decide +kernel

/-- The premises `Body.BodyAt e` and `PanicAt e` of `bodyBoundsCheckCallReachesUd2` and
`bodyNounwindFmtCallReachesUd2` hold together: `bodyPanicText` satisfies both. -/
theorem bodyPanicTextAt : Body.BodyAt bodyPanicText ∧ PanicAt bodyPanicText :=
  ⟨⟨fun _ _ row =>
      TextLookup.directivesAtAddress_of_keys (of_decide_eq_true (List.all_eq_true.mp bodyPanicBodyRows _ row)),
    fun _ _ label =>
      TextLookup.label?_of_labelAt (of_decide_eq_true (List.all_eq_true.mp bodyPanicLabels _ label))⟩,
   fun _ _ row =>
      TextLookup.directivesAtAddress_of_keys (of_decide_eq_true (List.all_eq_true.mp bodyPanicRows _ row))⟩

end StackOffsetsX64.PanicPaths
