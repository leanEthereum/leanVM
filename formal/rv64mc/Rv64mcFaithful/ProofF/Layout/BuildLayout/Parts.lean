/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.Parts

  **The parts of `build_layout`'s proof as statements** (C1's discipline: each a `def G… : Prop`, proved later as a
  theorem of that type), between the cuts of `Cut.lean`, and **`TotalOfPartsGoal`**: `BuildLayoutC` from them. Each
  goal is in the continuation form of `Tables/Parts.lean`: from its cut, given that every cut it reaches is total, its
  own label is total. Label `N` of the template is instruction `2 N` of its body (`At V (2 N)`).

  **The `D` discipline** (`wl3-defence.md` section 2). Every cut takes `D`, the bound on the new blocks' ends and on
  the allocator's top above `τ`. A part that allocates, from its cut at `D`, reaches its next cut at `D + c`, its
  charge `c` a closed `Nat` of the indices the cut pins: its inlined allocations' `alignSize`s, its `reserve`s at the
  capacities the cuts pin (`vcap`, `capAfter`, `pcap`) and its callees' peaks (`tablesP`, `stackOffsetsP`); frees are
  not credited. Its stops go to `Stops V (D + c)`. `budget` shows the charges' sum within `buildLayoutP`, so the
  composition turns each part's stop into the contract's `HeapStop`. A part that allocates nothing keeps `D` and
  takes no stop.

  **Loops.** Every loop head is a cut indexed by the loop's counters (`HH k`, `OT t`, `UF t j`, `UC t j k`,
  `UT t j k q`, ...); a loop's part goes from its head to the next iteration's head or to the loop's exit, and the
  composition is by downward induction on the counter (`down`), each head at the charges of what is left
  (`sumF`).

  ## Main definitions

  * `dtW`: the de Bruijn table's aligned words
  * `Ent`, `Ent.on`, `At`, `From`, `Stops`, `BLOut`, `Rets`, `Fx`, `Callees`, `Ok`
  * `sumF`, `rsvC`, the charges `cE0`, `cOT`, `cF`, `cC`, `cT`, `cB`, `cCC`, `cKS`, `cKT`, `cKD`, `cIx`, `cFP`,
    `cBI`, `cSO`, `cFR`, `cPL`; `formC`, `flushC`, `tabC`, `total`
  * the goals `GE0`, `GErr`, `GH`, `GCH`, `GOT`, `GUF`, `GUC`, `GUT`, `GLF`, `GLC`, `GLT`, `GCC`,
    `GKS`, `GKT`, `GKD`, `GFP`, `GFS`, `GBI`, `GBK`, `GSO`, `GOF`, `GFR`, `GPL`, `GCW`, `GRet`
  * `TotalOfPartsGoal`

  ## Main results

  * `down`, `sumF_succ`, `sumF_self`
  * `budget`: `total ≤ buildLayoutP`
  * `countCols_data`: `COUNT_COLUMNS` read through `Fx`'s data is `countColumnsRust` (the count reserve's link)
  * `total_of_parts`: `TotalOfPartsGoal`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.Cut
import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mcFaithful.ProofF.Alloc.Hyps

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Alloc.Hyps (RustAllocSpecT DoReserveSpecT)
open Rv64mc.ProofF.Layout.Tables (tab)
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)

/-- **The de Bruijn table of `trailing_zeros` as the image's aligned words**: the nine doublewords from `0xa0000680`,
three bytes below the table's link address `0xa0000683`, through the table's last byte. The generated
`d_c69_18e75470_words` count doublewords from the unaligned link address, which no static data word of an image has. -/
def dtW : List Word :=
  [0x03070201003a3b2a#64, 0x091c0e190413080d#64, 0x0f261a1105281422#64, 0x1536231f0a301d2e#64, 0x18120c063f392932#64,
    0x1e2f2d251027211b#64, 0x2420170b3e383135#64, 0x3c332b163d37342c#64, 0x00000000003a3b2a#64]

/-! ## The entry, the states, the continuations -/

/-- **The call's entry**: `Frame.Ent` (its `sp` the frame's base, `top - 0x240`) and the rows the contract
quantifies over. -/
structure Ent extends Frame.Ent where
  rows : List Word

/-- A cut of `Cut.lean` at `V`'s entry: its arguments up to the rows given. -/
abbrev Ent.on {α : Type} (V : Ent)
    (C : EnvH → Word → (Reg → Word) → MachineState → List Hole → Nat → List Word → α) : α :=
  C V.env V.sp V.R0 V.m0 V.live V.τ V.rows

/-- **The state at instruction `pc` of `build_layout`.** -/
abbrev At (V : Ent) (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop := Frame.At V.toEnt pc r M

/-- **Every state at the cut `C` is total from `pc`.** -/
def From (V : Ent) (C : (Reg → Word) → MachineState → LHeap → List Hole → Prop) (pc : Nat) : Prop :=
  ∀ r M g lv, C r M g lv → At V pc r M

/-- **A part's stop** (`Frame.Stops`). -/
abbrev Stops (V : Ent) (P : Nat) : Prop := Frame.Stops V.toEnt P

/-- `BuildLayoutC`'s write set beyond the stack: the result's slot (192 bytes at `a0`). -/
def BLOut (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.Layout.byteSize

/-- **The return continuation** `BuildLayoutC` gives at the rows `V.rows`. -/
def Rets (V : Ent) : Prop :=
  ∀ r' m', HoldsTH.post V.env
      (fun regs m r' m' => HeapPost V.env.alloc V.live [] V.τ buildLayoutP
        (BuildLayoutPost V.rows V.live [] V.τ regs m r' m') m')
      (HeapW V.env V.live [] BLOut) V.ret V.top V.R0 V.m0 r' m' →
    rvIsa.Total V.p stmtCtx (WinOk V.p) V.Q ⟨V.rest, r', m'⟩

/-- **The run's fixed facts**: the frame (`Frame.Ctx` over `lay`, the template at `V.i`), the link, the image's
allocator's static and the addresses of `COUNT_COLUMNS` and `TABLE_WIDTHS` (the image's, which `KT` and `CC` pin), the
constant arrays the code reads (the de Bruijn table of `trailing_zeros`, `COUNT_COLUMNS` and the per-opcode count
columns, `TABLE_WIDTHS`), the stack need, `sp = top - 0x240`, the precondition. -/
structure Fx (V : Ent) (L : Link) (need : Nat) : Prop where
  ctx : Frame.Ctx lay V.toEnt need (tmpl L)
  hL : L.WF V.p
  hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64
  hCCa : L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo = 0xa00010c0#64
  hWa : L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo = 0xa0001258#64
  dDB : DataWords V.env (L.d_c8_14ca7de5.hi + L.d_c8_14ca7de5.lo) GenF.Verifier.Layout.BuildLayout.d_c8_14ca7de5_words
  dDT : DataWords V.env (L.d_c69_18e75470.hi + L.d_c69_18e75470.lo - 3#64) dtW
  dCC : DataWords V.env (L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo)
    (GenF.Verifier.Layout.BuildLayout.d_c96_da3654e1_words L)
  dW : DataWords V.env (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo)
    GenF.Verifier.Layout.BuildLayout.d_c48_a47cc263_words
  dC0 : DataWords V.env (L.d_c32_26fb1651.hi + L.d_c32_26fb1651.lo)
    GenF.Verifier.Layout.BuildLayout.d_c32_26fb1651_words
  dC2 : DataWords V.env (L.d_c16_493630ab.hi + L.d_c16_493630ab.lo)
    GenF.Verifier.Layout.BuildLayout.d_c16_493630ab_words
  dC3 : DataWords V.env (L.d_c32_20f51232.hi + L.d_c32_20f51232.lo)
    GenF.Verifier.Layout.BuildLayout.d_c32_20f51232_words
  dC4 : DataWords V.env (L.d_c32_f1efd351.hi + L.d_c32_f1efd351.lo)
    GenF.Verifier.Layout.BuildLayout.d_c32_f1efd351_words
  dC5 : DataWords V.env (L.d_c216_55964384.hi + L.d_c216_55964384.lo)
    GenF.Verifier.Layout.BuildLayout.d_c216_55964384_words
  needLe : GenF.Needs.Verifier.Layout.BuildLayout ≤ need
  hsp : V.sp = V.top + 0xfffffffffffffdc0#64
  r0sp : V.R0 .x2 = V.top
  pre : BuildLayoutPre V.rows V.live [] V.τ V.R0 V.m0

/-- **The frozen callees' contracts**, each at a stack need that fits below the frame (`0x240` bytes) within
`need`: the allocator (`allocate_first_fit`, `__rust_alloc`, `deallocate`, `do_reserve_and_handle`), `memcpy`,
`memset`, L4's `tables`, `stack_offsets` and `halt`. The drops of the `Err` tail, `capacity_overflow` and
`panic_bounds_check` are reached from no state of the cuts. -/
structure Callees (env : EnvH) (p : Lprog (Op Reg) Reg) (L : Link) (need : Nat) : Prop where
  aff : AffSpecT env p L.allocateFirstFit.idx
  rustAlloc : ∃ n, RustAllocSpecT env p L.rustAlloc.idx n ∧ 0x240 + n ≤ need
  dealloc : ∃ n, DeallocSpecTC env p L.deallocate.idx n ∧ 0x240 + n ≤ need
  reserve : ∃ n, DoReserveSpecT env p L.doReserveAndHandleGlobal.idx n ∧ 0x240 + n ≤ need
  memcpy : ∃ n, MemcpyGH env p L.memcpy.idx n ∧ 0x240 + n ≤ need
  memset : ∃ n, MemsetGH env p L.memset.idx n ∧ 0x240 + n ≤ need
  tables : ∃ n, TablesC env p L.tables.idx n ∧ 0x240 + n ≤ need
  stackOffsets : ∃ n, StackOffsetsC env p L.stackOffsets.idx n ∧ 0x240 + n ≤ need
  halt : HaltH env p L.halt.idx

/-- **What every part may use**: the run's fixed facts, the frozen callees, the entry's `HoldsTH` precondition and
the return continuation. -/
structure Ok (V : Ent) (L : Link) (need : Nat) : Prop where
  fx : Fx V L need
  callees : Callees V.env V.p L need
  pre : HoldsTH.pre V.env need
    (fun regs m => BuildLayoutPre V.rows V.live [] V.τ regs m ∧ HeapPre V.env.alloc V.live [] V.τ m) V.ret V.top
    V.R0 V.m0
  hk : Rets V

/-! ## Sums and loops -/

/-- `f i + … + f (n - 1)`. -/
def sumF (f : Nat → Nat) (i n : Nat) : Nat := ((List.range (n - i)).map fun k => f (i + k)).sum

theorem sumF_self (f : Nat → Nat) (n : Nat) : sumF f n n = 0 := by simp [sumF]

theorem sumF_succ (f : Nat → Nat) {i n : Nat} (h : i < n) : sumF f i n = f i + sumF f (i + 1) n := by
  unfold sumF
  obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
  rw [hk, show n - (i + 1) = k by omega, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, List.sum_cons, Nat.add_zero, Function.comp_def]
  congr 2
  exact List.map_congr_left fun x _ => by congr 1; omega

/-- **Downward induction over a loop's counter**: each state below `n` from the next one's. -/
theorem down (n : Nat) {Y : Nat → Prop} (h : ∀ i, i < n → (i + 1 < n → Y (i + 1)) → Y i) :
    ∀ i, i < n → Y i := by
  suffices ∀ k i, n - i = k → i < n → Y i from fun i => this _ i rfl
  intro k
  induction k with
  | zero => intro i hk hi; omega
  | succ k ih => intro i hk hi; exact h i hi fun hi' => ih (i + 1) (by omega) hi'

/-! ## The charges, in program order -/

/-- **A `reserve(len, n)`'s allocation** for elements of `sz` bytes from capacity `c` (`DoReserveSpecT`'s new
capacity, `alignSize`-charged), none where the capacity suffices. -/
def rsvC (sz c l n : Nat) : Nat := if n ≤ c - l then 0 else alignSize (sz * max (max (2 * c) (l + n)) 4)

/-- The number of push (`sd = false`) or pull flushes of table `t`. -/
abbrev nfl (sd : Bool) (t : Nat) : Nat := (fls sd t).length

/-- The number of forms of flush `j`. -/
abbrev nfm (sd : Bool) (t j : Nat) : Nat := (cds sd t j).length

/-- The number of terms of form `k`. -/
abbrev ntm (sd : Bool) (t j k : Nat) : Nat := (tms sd t j k).length

/-- The number of count columns of table `t`. -/
abbrev ncc (t : Nat) : Nat := (tab t).countColumns.length

/-- The push, pull and count blocks of the first `t` tables, by number. -/
def lenU (t : Nat) : Nat := ((tablesRust.take t).map (·.flushes.push.length)).sum

/-- The pull blocks of the first `t` tables. -/
def lenL (t : Nat) : Nat := ((tablesRust.take t).map (·.flushes.pull.length)).sum

/-- The count blocks of the first `t` tables. -/
def lenC (t : Nat) : Nat := ((tablesRust.take t).map (·.countColumns.length)).sum

/-- E0 (labels 0 to 121): the heights' buffer (six words). -/
def cE0 : Nat := alignSize 48

/-- OT (labels 235 to 287, 719 to 731): push's `reserve` for table `t`. -/
def cOT (t : Nat) : Nat := rsvC 48 (vcap (·.flushes.push.length) t) (lenU t) (nfl false t)

/-- UF, LF: the clone's forms' buffer of flush `j`. -/
def cF (sd : Bool) (t j : Nat) : Nat := bufCost GenF.Layouts.Form.byteSize (nfm sd t j)

/-- UC, LC: the clone's terms' buffer of form `k`. -/
def cC (sd : Bool) (t j k : Nat) : Nat := bufCost GenF.Layouts.VecUsizeE.byteSize (ntm sd t j k)

/-- UT, LT: term `q`'s monomial's clone. -/
def cT (sd : Bool) (t j k q : Nat) : Nat := bufCost 8 ((tms sd t j k).getD q ([], default)).1.length

/-- UT, LT (after the last term of the last form): after the last flush, the next vector's `reserve` (pull's after push,
count's after pull). -/
def cB (sd : Bool) (t j : Nat) : Nat :=
  if j + 1 = nfl sd t then
    (if sd then rsvC 48 (vcap (·.countColumns.length) t) (lenC t) (ncc t)
      else rsvC 48 (vcap (·.flushes.pull.length) t) (lenL t) (nfl true t))
  else 0

/-- CC: a count block: `col(local, 0)`'s monomial and terms, the clone's forms', terms' and monomial's buffers. -/
def cCC : Nat := alignSize 8 + alignSize 40 + alignSize 24 + alignSize 40 + alignSize 8

/-- KS (labels 750 to 793): the kappas' first five words. -/
def cKS : Nat := alignSize 40

/-- KT: table `t`'s `vec![height; width]` and the kappas' `reserve` for it. -/
def cKT (t : Nat) : Nat :=
  alignSize (8 * (tab t).width) +
    rsvC 8 (capAfter 5 5 ((tablesRust.take t).map (·.width))) (5 + ((tablesRust.take t).map (·.width)).sum)
      (tab t).width

/-- KD (labels 1003, 1004, 904 to 928): the index list (four words). -/
def cKD : Nat := alignSize 32

/-- FP, FS: column `c` pushed onto a full index list, its `reserve` of one. -/
def cIx (c : Nat) : Nat :=
  if ownCol c ∧ (stackedBlocksRust c).length = pcap (stackedBlocksRust c).length then
    alignSize (8 * max (max (2 * pcap (stackedBlocksRust c).length) ((stackedBlocksRust c).length + 1)) 4)
  else 0

/-- FP's own charge: column `c`'s push where it is below `66` (FS charges the others). -/
def cFP (c : Nat) : Nat := if c < 66 then cIx c else 0

/-- BI (labels 961 to 982): the blocks' kappas' buffer. -/
def cBI : Nat := bufCost 8 nbk

/-- SO (labels 993 to 1058): `stack_offsets`' peak and the offsets' buffer (`158` of 16 bytes). -/
def cSO : Nat := stackOffsetsP nbk + alignSize (16 * 158)

/-- FR (labels 1076 to 1316): the placements' first buffer (`__rust_alloc` of four). -/
def cFR : Nat := alignSize 96

/-- PL: column `c`'s placement pushed onto a full vector, its `reserve` of one. -/
def cPL (c : Nat) : Nat :=
  if c = pcap c then alignSize (24 * max (max (2 * pcap c) (c + 1)) 4) else 0

/-- Form `k`'s clone: its terms' buffer and its monomials. -/
def formC (sd : Bool) (t j k : Nat) : Nat := cC sd t j k + sumF (cT sd t j k) 0 (ntm sd t j k)

/-- Flush `j`'s block: its forms' buffer, its forms, and the next vector's `reserve` after the last. -/
def flushC (sd : Bool) (t j : Nat) : Nat := cF sd t j + sumF (formC sd t j) 0 (nfm sd t j) + cB sd t j

/-- Table `t`'s pass: push's `reserve`, its push and pull blocks, its count blocks. -/
def tabC (t : Nat) : Nat :=
  cOT t + sumF (flushC false t) 0 (nfl false t) + sumF (flushC true t) 0 (nfl true t) + sumF (fun _ => cCC) 0 (ncc t)

/-- **The run's charge**: every part's in program order. -/
def total : Nat :=
  cE0 + tablesP + sumF tabC 0 6 + cKS + sumF cKT 0 6 + cKD + sumF cIx 1 158 + cBI + cSO + cFR + sumF cPL 1 158

/-! ## The goals (labels in the docstrings; `pc = 2 label`) -/

/-- **E0** (labels 0 to 121, 162): the prologue, `log2_strict`, the guards (the rows' loop 46 to 50 inside), the
iterators' slots, the heights' buffer. -/
def GE0 : Prop := ∀ V L need, Ok V L need → Stops V cE0 →
  From V (V.on CEg) 326 → From V (V.on HH cE0 0) 254 → At V 0 V.R0 V.m0

/-- **The guards' `Err`** (labels 163 to 165): the tag and the code at `sret`. -/
def GErr : Prop := ∀ V L need, Ok V L need → From V (V.on CR 0) 332 → From V (V.on CEg) 326

/-- **H** (labels 127 to 161, 122 to 126): row `k`'s height. -/
def GH : Prop := ∀ V L need, Ok V L need → ∀ D k,
  (k + 1 < 6 → From V (V.on HH D (k + 1)) 254) → (k + 1 = 6 → From V (V.on CH D) 362) → From V (V.on HH D k) 254

/-- **CH** (labels 181 to 229): `tables()`, the vectors' headers, the loop's counts. -/
def GCH : Prop := ∀ V L need, Ok V L need → ∀ D, Stops V (D + tablesP) →
  From V (V.on OT (D + tablesP) 0) 470 → From V (V.on CH D) 362

/-- **OT** (labels 235 to 262, 719 to 731): table `t`'s fields, push's `reserve`. -/
def GOT : Prop := ∀ V L need, Ok V L need → ∀ D t, Stops V (D + cOT t) →
  From V (V.on UF (D + cOT t) t 0) 576 → From V (V.on OT D t) 470

/-- **UF** (labels 288 to 320): push's flush `j`, its clone's forms' buffer. -/
def GUF : Prop := ∀ V L need, Ok V L need → ∀ D t j, Stops V (D + cF false t j) →
  From V (V.on UC (D + cF false t j) t j 0) 668 → From V (V.on UF D t j) 576

/-- **After push's flush `j`'s block** at `D`: push's next flush, or pull's first. -/
def NextU (V : Ent) (D t j : Nat) : Prop :=
  (j + 1 < nfl false t → From V (V.on UF D t (j + 1)) 576) ∧ (j + 1 = nfl false t → From V (V.on LF D t 0) 884)

/-- **After pull's flush `j`'s block** at `D`: pull's next flush, or the count blocks' first. -/
def NextL (V : Ent) (D t j : Nat) : Prop :=
  (j + 1 < nfl true t → From V (V.on LF D t (j + 1)) 884) ∧ (j + 1 = nfl true t → From V (V.on CC D t 0) 1212)

/-- **UC** (labels 334 to 359): form `k < nf`, its clone's terms' buffer (every form has a term: `counts_pos`, so
the empty form's arm, 398, is not taken). -/
def GUC : Prop := ∀ V L need, Ok V L need → ∀ D t j k, k < nfm false t j → Stops V (D + cC false t j k) →
  From V (V.on UT (D + cC false t j k) t j k 0) 746 → From V (V.on UC D t j k) 668

/-- **UT** (labels 373 to 397, 360 to 372): term `q < nt`'s clone (its monomial's buffer and `memcpy`); after the
last term the form's header (321 to 333), and after the last form flush `j`'s block (263 to 287), then the next
flush, or pull's fields and `reserve` (402 to 417, 732 to 741). -/
def GUT : Prop := ∀ V L need, Ok V L need → ∀ D t j k q, q < ntm false t j k →
  Stops V (D + cT false t j k q + cB false t j) →
  (q + 1 < ntm false t j k → From V (V.on UT (D + cT false t j k q) t j k (q + 1)) 746) →
  (q + 1 = ntm false t j k → k + 1 < nfm false t j → From V (V.on UC (D + cT false t j k q) t j (k + 1)) 668) →
  (q + 1 = ntm false t j k → k + 1 = nfm false t j → NextU V (D + cT false t j k q + cB false t j) t j) →
  From V (V.on UT D t j k q) 746

/-- **LF** (labels 442 to 475): pull's flush `j`, its clone's forms' buffer. -/
def GLF : Prop := ∀ V L need, Ok V L need → ∀ D t j, Stops V (D + cF true t j) →
  From V (V.on LC (D + cF true t j) t j 0) 978 → From V (V.on LF D t j) 884

/-- **LC** (labels 489 to 514): form `k < nf`, its clone's terms' buffer (the empty form's arm, 553, not taken). -/
def GLC : Prop := ∀ V L need, Ok V L need → ∀ D t j k, k < nfm true t j → Stops V (D + cC true t j k) →
  From V (V.on LT (D + cC true t j k) t j k 0) 1056 → From V (V.on LC D t j k) 978

/-- **LT** (labels 528 to 552, 515 to 527): term `q < nt`'s clone; after the last term the form's header (476 to
488), and after the last form flush `j`'s block (418 to 441), then the next flush, or the count columns' fields and
count's `reserve` (557 to 582, 742 to 749). -/
def GLT : Prop := ∀ V L need, Ok V L need → ∀ D t j k q, q < ntm true t j k →
  Stops V (D + cT true t j k q + cB true t j) →
  (q + 1 < ntm true t j k → From V (V.on LT (D + cT true t j k q) t j k (q + 1)) 1056) →
  (q + 1 = ntm true t j k → k + 1 < nfm true t j → From V (V.on LC (D + cT true t j k q) t j (k + 1)) 978) →
  (q + 1 = ntm true t j k → k + 1 = nfm true t j → NextL V (D + cT true t j k q + cB true t j) t j) →
  From V (V.on LT D t j k q) 1056

/-- **CC** (labels 606 to 718, 583 to 605, then 230 to 234): count column `c`'s block (`col` inlined, cloned, the
original dropped); the next column, the next table, or past the loop. -/
def GCC : Prop := ∀ V L need, Ok V L need → ∀ D t c, Stops V (D + cCC) →
  (c + 1 < ncc t → From V (V.on CC (D + cCC) t (c + 1)) 1212) →
  (c + 1 = ncc t → t + 1 < 6 → From V (V.on OT (D + cCC) (t + 1)) 470) →
  (c + 1 = ncc t → t + 1 = 6 → From V (V.on CX (D + cCC)) 1500) → From V (V.on CC D t c) 1212

/-- **KS** (labels 750 to 781, 784 to 793): `keccak_shape`, the kappas' first five. -/
def GKS : Prop := ∀ V L need, Ok V L need → ∀ D, Stops V (D + cKS) →
  From V (V.on KT (D + cKS) 0) 1588 → From V (V.on CX D) 1500

/-- **KT** (labels 794 to 893, 894 to 900; the fill loop 864 to 866 inside): table `t`'s kappas. -/
def GKT : Prop := ∀ V L need, Ok V L need → ∀ D t, Stops V (D + cKT t) →
  (t + 1 < 6 → From V (V.on KT (D + cKT t) (t + 1)) 1588) → (t + 1 = 6 → From V (V.on KD (D + cKT t)) 2006) →
  From V (V.on KT D t) 1588

/-- **KD** (labels 1003, 1004, 904 to 928): the index list with column `0`. -/
def GKD : Prop := ∀ V L need, Ok V L need → ∀ D, Stops V (D + cKD) →
  From V (V.on FP (D + cKD) 1) 1858 → From V (V.on KD D) 2006

/-- **FP** (labels 929 to 942, 953 to 960): column `c < 66` pushed, or to the skipping loop, or past the filter. -/
def GFP : Prop := ∀ V L need, Ok V L need → ∀ D c, Stops V (D + cFP c) →
  (c < 66 → From V (V.on FP (D + cFP c) (c + 1)) 1858) → (66 ≤ c → c < 158 → From V (V.on FS D c) 1888) →
  (c = 158 → From V (V.on BI D) 1922) → From V (V.on FP D c) 1858

/-- **FS** (labels 944 to 952, then 931 to 942, 953 to 960 where pushed): column `c ≥ 66` tested. -/
def GFS : Prop := ∀ V L need, Ok V L need → ∀ D c, Stops V (D + cIx c) →
  (ownCol c → From V (V.on FP (D + cIx c) (c + 1)) 1858) →
  (¬ ownCol c → c + 1 < 158 → From V (V.on FS (D + cIx c) (c + 1)) 1888) →
  (¬ ownCol c → c + 1 = 158 → From V (V.on BI (D + cIx c)) 1922) → From V (V.on FS D c) 1888

/-- **BI** (labels 961 to 982): the blocks' kappas' buffer. -/
def GBI : Prop := ∀ V L need, Ok V L need → ∀ D, Stops V (D + cBI) →
  From V (V.on BK (D + cBI) 0) 1966 → From V (V.on BI D) 1922

/-- **BK** (labels 983 to 992): block `i`'s kappa. -/
def GBK : Prop := ∀ V L need, Ok V L need → ∀ D i,
  (i + 1 < nbk → From V (V.on BK D (i + 1)) 1966) → (i + 1 = nbk → From V (V.on SO D) 1986) →
  From V (V.on BK D i) 1966

/-- **SO** (labels 993 to 1000, 1020 to 1058): `stack_offsets`, the offsets' buffer zeroed. -/
def GSO : Prop := ∀ V L need, Ok V L need → ∀ D, Stops V (D + cSO) →
  From V (V.on OF (D + cSO) 0) 2118 → From V (V.on SO D) 1986

/-- **OF** (labels 1059 to 1072): block `i`'s offset placed. -/
def GOF : Prop := ∀ V L need, Ok V L need → ∀ D i,
  (i + 1 < nbk → From V (V.on OF D (i + 1)) 2118) → (i + 1 = nbk → From V (V.on FR D) 2152) →
  From V (V.on OF D i) 2118

/-- **FR** (labels 1076 to 1114, 1190 to 1207, 1301 to 1316): three frees, the stack's log, column `0`'s
placement. -/
def GFR : Prop := ∀ V L need, Ok V L need → ∀ D, Stops V (D + cFR) →
  From V (V.on PL (D + cFR) 1) 2666 → From V (V.on FR D) 2152

/-- **PL** (labels 1333 to 1375, 1317 to 1332): column `c`'s placement pushed. -/
def GPL : Prop := ∀ V L need, Ok V L need → ∀ D c, Stops V (D + cPL c) →
  (c + 1 < 158 → From V (V.on PL (D + cPL c) (c + 1)) 2666) → (c + 1 = 158 → From V (V.on CW (D + cPL c)) 2752) →
  From V (V.on PL D c) 2666

/-- **CW** (labels 1376 to 1385, 1122 to 1189, 1295 to 1300): the `Layout` at `sret`, the offsets and the kappas
freed. -/
def GCW : Prop := ∀ V L need, Ok V L need → ∀ D, From V (V.on CR D) 332 → From V (V.on CW D) 2752

/-- **The return** (labels 166 to 180): at a bound within `buildLayoutP`, the epilogue and the `ret` to `Rets`. -/
def GRet : Prop := ∀ V L need, Ok V L need → ∀ D, D ≤ buildLayoutP → From V (V.on CR D) 332

/-! ## The budget -/

/-- **The charges' sum is within `buildLayoutP`.** -/
theorem budget : total ≤ buildLayoutP := by
  decide +kernel

/-- **The loops' counts the composition reads**: every table has push and pull flushes and count columns, and
there is a stacked block. -/
theorem counts_pos : (∀ t, t < 6 → 0 < nfl false t ∧ 0 < nfl true t ∧ 0 < ncc t ∧
    (∀ j, j < nfl false t → 0 < nfm false t j ∧ ∀ k, k < nfm false t j → 0 < ntm false t j k) ∧
    ∀ j, j < nfl true t → 0 < nfm true t j ∧ ∀ k, k < nfm true t j → 0 < ntm true t j k) ∧ 0 < nbk := by
  decide +kernel

/-! ## The facts the stops and the writes read -/

/-- A fold whose measure grows by `w` of each element. -/
theorem foldl_measure {α β : Type} (f : β → α → β) (m : β → Nat) (w : α → Nat) (h : ∀ b x, m (f b x) = m b + w x)
    (L : List α) (b : β) : m (L.foldl f b) = m b + (L.map w).sum := by
  induction L generalizing b with
  | nil => simp
  | cons x L ih => simp [ih, h]; omega

/-- **The kappas after `t` tables** number `5` and the widths so far. -/
theorem kap_length (lm lb : Nat) (rows : List Word) (t : Nat) :
    (kap lm lb rows t).length = 5 + ((tablesRust.take t).map (·.width)).sum := by
  unfold kap columnKappasRust
  rw [foldl_measure _ List.length (·.width) (fun b x => by simp)]
  rfl

/-- All `158` kappas. -/
theorem kap_length_six (lm lb : Nat) (rows : List Word) : (kap lm lb rows 6).length = 158 := by
  rw [kap_length]; decide +kernel

/-- **The blocks of the first `t` tables** number `lenU t`, `lenL t`, `lenC t`. -/
theorem blk_length (rows : List Word) (hr : rows.length = 6) (t : Nat) :
    (blk rows t).1.length = lenU t ∧ (blk rows t).2.1.length = lenL t ∧ (blk rows t).2.2.length = lenC t := by
  have hz : (((tablesRust.take t).zip (hts rows)).zip rows).map (·.1.1) = tablesRust.take t := by
    have h6 : tablesRust.length = 6 := by decide +kernel
    have hh : (hts rows).length = 6 := by simp [hts, hr, tableLogFloorsRust]
    show List.map (Prod.fst ∘ Prod.fst) _ = _
    rw [← List.map_map, List.map_fst_zip, List.map_fst_zip] <;> simp [h6, hh, hr]
  unfold blk busBlocksRust lenU lenL lenC
  refine ⟨?_, ?_, ?_⟩
  · rw [foldl_measure _ (fun b : List BusBlock × List BusBlock × List BusBlock => b.1.length)
      (fun x => x.1.1.flushes.push.length) (fun b x => by simp)]
    conv_rhs => rw [← hz, List.map_map]
    exact Nat.zero_add _
  · rw [foldl_measure _ (fun b : List BusBlock × List BusBlock × List BusBlock => b.2.1.length)
      (fun x => x.1.1.flushes.pull.length) (fun b x => by simp)]
    conv_rhs => rw [← hz, List.map_map]
    exact Nat.zero_add _
  · rw [foldl_measure _ (fun b : List BusBlock × List BusBlock × List BusBlock => b.2.2.length)
      (fun x => x.1.1.countColumns.length) (fun b x => by simp)]
    conv_rhs => rw [← hz, List.map_map]
    exact Nat.zero_add _

/-- A `reserve` leaves room for what it reserved, from a length within the capacity. -/
theorem capAfter_ge (ns : List Nat) : ∀ c l, l ≤ c → l + ns.sum ≤ capAfter c l ns := by
  induction ns with
  | nil => intro c l h; simpa [capAfter]
  | cons n ns ih =>
    intro c l h
    have := ih (rsvCap c l n) (l + n) (by unfold rsvCap; split <;> omega)
    simp only [capAfter, List.sum_cons]; omega

/-- The capacity after one more `extend`. -/
theorem capAfter_append (n : Nat) (ns : List Nat) :
    ∀ c l, capAfter c l (ns ++ [n]) = rsvCap (capAfter c l ns) (l + ns.sum) n := by
  induction ns with
  | nil => intro c l; simp [capAfter]
  | cons m ns ih => intro c l; simp [capAfter, ih, Nat.add_assoc]

/-- The first `t + 1` tables. -/
theorem take_succ_tab {t : Nat} (ht : t < 6) : tablesRust.take (t + 1) = tablesRust.take t ++ [tab t] := by
  have h6 : tablesRust.length = 6 := by decide +kernel
  rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
  simp [tab, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (h6 ▸ ht : t < tablesRust.length)]

/-- **A bus block vector's capacity** after table `t`: `reserve`'s from the one before. -/
theorem vcap_succ (f : TableRust → Nat) {t : Nat} (ht : t < 6) :
    vcap f (t + 1) = rsvCap (vcap f t) ((tablesRust.take t).map f).sum (f (tab t)) := by
  rw [vcap, vcap, take_succ_tab ht, List.map_append, List.map_singleton, capAfter_append]
  simp

/-- A bus block vector's capacity holds its blocks. -/
theorem vcap_ge (f : TableRust → Nat) (t : Nat) : ((tablesRust.take t).map f).sum ≤ vcap f t := by
  have := capAfter_ge ((tablesRust.take t).map f) 0 0 (Nat.le_refl 0)
  rw [Nat.zero_add] at this; exact this

/-- **The tables' constants the bounds checks read**: opcodes below `6`, `TABLE_WIDTHS` at each opcode the width (at
most `92`), the stacked blocks below `158`. -/
theorem tab_facts : (∀ t, t < 6 → (tab t).opcode < 6 ∧ tableWidthsRust.getD (tab t).opcode 0 = (tab t).width ∧
    (tab t).width ≤ 92) ∧ ∀ c ∈ stackedBlocksRust 158, c < 158 := by
  decide +kernel

/-- **The index list and the placements** grow one at a time from capacity `4`: within capacity, and doubled
when full. -/
theorem pcap_succ : ∀ l, l < 158 → l ≤ pcap l ∧
    pcap (l + 1) = if l = pcap l then max (max (2 * pcap l) (l + 1)) 4 else pcap l := by
  decide +kernel

/-- The columns below `66` have their own blocks. -/
theorem ownCol_lt : ∀ c, c < 66 → ownCol c = true := by decide +kernel

open Rv64mc.GenF.Verifier.Layout.BuildLayout in
/-- **`COUNT_COLUMNS` in the image** (the count reserve at 747 and `GCC`'s column reads): at opcode `o < 6`, the pair
at `d_c96_da3654e1 + 16 o` is a pointer `p` and the length of `ws`, the words at `p` are `ws`, and they are
`countColumnsRust`'s entry `o`, that is `TableRust.countColumns` of a table with opcode `o`. -/
theorem countCols_data {V : Ent} {L : Link} {need : Nat} (F : Fx V L need) {o : Nat} (ho : o < 6) :
    ∃ p ws, (L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo + BitVec.ofNat 64 (16 * o), p) ∈ V.env.data ∧
      (L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo + BitVec.ofNat 64 (16 * o + 8), BitVec.ofNat 64 ws.length) ∈
        V.env.data ∧ DataWords V.env p ws ∧ ws.map BitVec.toNat = countColumnsRust.getD o [] := by
  have h := F.dCC
  simp only [DataWords, d_c96_da3654e1_words, List.length_cons, List.length_nil] at h
  interval_cases o
  · exact ⟨_, d_c32_26fb1651_words, h 0 (by omega), h 1 (by omega), F.dC0, by decide⟩
  · exact ⟨_, d_c32_26fb1651_words, h 2 (by omega), h 3 (by omega), F.dC0, by decide⟩
  · exact ⟨_, d_c16_493630ab_words, h 4 (by omega), h 5 (by omega), F.dC2, by decide⟩
  · exact ⟨_, d_c32_20f51232_words, h 6 (by omega), h 7 (by omega), F.dC3, by decide⟩
  · exact ⟨_, d_c32_f1efd351_words, h 8 (by omega), h 9 (by omega), F.dC4, by decide⟩
  · exact ⟨_, d_c216_55964384_words, h 10 (by omega), h 11 (by omega), F.dC5, by decide⟩

/-! ## The composition -/

/-- **`build_layout` meets `BuildLayoutC`** from its parts' goals, its callees and the run's fixed facts at every
entry. -/
def TotalOfPartsGoal : Prop :=
  ∀ (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) (L : Link), Callees env p L need →
    (∀ V : Ent, V.env = env → V.p = p → V.i = i → V.sp = V.top + 0xfffffffffffffdc0#64 →
      HoldsTH.pre env need
        (fun regs m => BuildLayoutPre V.rows V.live [] V.τ regs m ∧ HeapPre env.alloc V.live [] V.τ m)
        V.ret V.top V.R0 V.m0 → Fx V L need) →
    GE0 → GErr → GH → GCH → GOT → GUF → GUC → GUT → GLF → GLC → GLT → GCC → GKS → GKT → GKD → GFP →
    GFS → GBI → GBK → GSO → GOF → GFR → GPL → GCW → GRet → BuildLayoutC env p i need

theorem formC_eq (sd : Bool) (t j k : Nat) :
    formC sd t j k = cC sd t j k + sumF (cT sd t j k) 0 (ntm sd t j k) := rfl

theorem flushC_eq (sd : Bool) (t j : Nat) :
    flushC sd t j = cF sd t j + sumF (formC sd t j) 0 (nfm sd t j) + cB sd t j := rfl

theorem tabC_eq (t : Nat) : tabC t =
    cOT t + sumF (flushC false t) 0 (nfl false t) + sumF (flushC true t) 0 (nfl true t) +
      sumF (fun _ => cCC) 0 (ncc t) := rfl

/-- **`BuildLayoutC` from the parts**: the composition backwards from the return, each loop by downward induction
on its counter at the charges left (`sumF`); each part's stop within `buildLayoutP` by `budget`. -/
theorem total_of_parts : TotalOfPartsGoal := by
  intro env p i need L hC hfx gE0 gErr gH gCH gOT gUF gUC gUT gLF gLC gLT gCC gKS gKT gKD gFP gFS gBI gBK
    gSO gOF gFR gPL gCW gR rows live own τ Qc ret top rest regs m hpre hstop hk
  have hown : own = [] := hpre.1.2.2.2.1.1.1
  subst hown
  let V : Ent := ⟨⟨env, p, i, Qc, ret, top, rest, regs, m, live, τ, top + 0xfffffffffffffdc0#64⟩, rows⟩
  have O : Ok V L need := ⟨hfx V rfl rfl rfl rfl hpre, hC, hpre, hk⟩
  have st : ∀ X, X ≤ buildLayoutP → Stops V X := fun X hX fr st r' m' h ha =>
    hstop fr st r' m' ⟨h.1, fun hR : τ + buildLayoutP + minSize ≤ env.alloc.top =>
      h.2 (show τ + X + minSize ≤ env.alloc.top by omega)⟩ ha
  have hb := budget
  unfold total at hb
  obtain ⟨hcnt, hnb⟩ := counts_pos
  -- the epilogue and the placements
  have kR : ∀ D, D ≤ buildLayoutP → From V (V.on CR D) 332 := fun D h => gR V L need O D h
  have kCW : ∀ D, D ≤ buildLayoutP → From V (V.on CW D) 2752 := fun D h => gCW V L need O D (kR D h)
  have kPL : ∀ c, c < 158 → ∀ D, D + sumF cPL c 158 ≤ buildLayoutP → From V (V.on PL D c) 2666 := by
    refine down 158 fun c hc ih D hD => ?_
    rw [sumF_succ _ hc] at hD
    refine gPL V L need O D c (st _ (by omega)) (fun h => ih h _ (by omega)) (fun h => kCW _ ?_)
    rw [h, sumF_self] at hD; omega
  have kFR : ∀ D, D + cFR + sumF cPL 1 158 ≤ buildLayoutP → From V (V.on FR D) 2152 := fun D h =>
    gFR V L need O D (st _ (by omega)) (kPL 1 (by omega) _ (by omega))
  have kOF : ∀ k, k < nbk → ∀ D, D + cFR + sumF cPL 1 158 ≤ buildLayoutP → From V (V.on OF D k) 2118 :=
    down nbk fun k hk ih D hD => gOF V L need O D k (fun h => ih h D hD) (fun _ => kFR D hD)
  have kSO : ∀ D, D + cSO + cFR + sumF cPL 1 158 ≤ buildLayoutP → From V (V.on SO D) 1986 := fun D h =>
    gSO V L need O D (st _ (by omega)) (kOF 0 hnb _ (by omega))
  have kBK : ∀ k, k < nbk → ∀ D, D + cSO + cFR + sumF cPL 1 158 ≤ buildLayoutP → From V (V.on BK D k) 1966 :=
    down nbk fun k hk ih D hD => gBK V L need O D k (fun h => ih h D hD) (fun _ => kSO D hD)
  have kBI : ∀ D, D + cBI + cSO + cFR + sumF cPL 1 158 ≤ buildLayoutP → From V (V.on BI D) 1922 := fun D h =>
    gBI V L need O D (st _ (by omega)) (kBK 0 hnb _ (by omega))
  -- the filter, both heads at column `c`
  have kF : ∀ c, c < 159 → (∀ D, D + sumF cIx c 158 + cBI + cSO + cFR + sumF cPL 1 158 ≤ buildLayoutP →
      From V (V.on FS D c) 1888) ∧ (∀ D, D + sumF cIx c 158 + cBI + cSO + cFR + sumF cPL 1 158 ≤ buildLayoutP →
      From V (V.on FP D c) 1858) := by
    refine down 159 fun c hc ih => ?_
    by_cases h158 : c = 158
    · subst h158
      refine ⟨fun D _ r M g lv h => absurd h.2.1 (by omega), fun D hD => ?_⟩
      rw [sumF_self] at hD
      exact gFP V L need O D 158 (st _ (by simp [cFP]; omega)) (fun h => absurd h (by omega))
        (fun _ h => absurd h (by omega)) (fun _ => kBI D (by omega))
    · have hs : sumF cIx c 158 = cIx c + sumF cIx (c + 1) 158 := sumF_succ _ (by omega)
      have kS : ∀ D, D + sumF cIx c 158 + cBI + cSO + cFR + sumF cPL 1 158 ≤ buildLayoutP →
          From V (V.on FS D c) 1888 := fun D hD => by
        rw [hs] at hD
        refine gFS V L need O D c (st _ (by omega)) (fun _ => (ih (by omega)).2 _ (by omega))
          (fun _ _ => (ih (by omega)).1 _ (by omega)) (fun _ h => kBI _ ?_)
        rw [show c + 1 = 158 by omega, sumF_self] at hD; omega
      refine ⟨kS, fun D hD => ?_⟩
      by_cases h66 : c < 66
      · have e : cFP c = cIx c := by simp [cFP, h66]
        rw [hs] at hD
        exact gFP V L need O D c (st _ (by omega)) (fun _ => by rw [e]; exact (ih (by omega)).2 _ (by omega))
          (fun h _ => absurd h (by omega)) (fun h => absurd h (by omega))
      · have e : cFP c = 0 := by simp [cFP, h66]
        refine gFP V L need O D c (st _ (by rw [e]; rw [hs] at hD; omega)) (fun h => absurd h h66)
          (fun _ _ => kS D hD) (fun h => absurd h (by omega))
  have kKD : ∀ D, D + cKD + sumF cIx 1 158 + cBI + cSO + cFR + sumF cPL 1 158 ≤ buildLayoutP →
      From V (V.on KD D) 2006 := fun D h =>
    gKD V L need O D (st _ (by omega)) ((kF 1 (by omega)).2 _ (by omega))
  -- the kappas
  have kKT : ∀ t, t < 6 → ∀ D, D + sumF cKT t 6 + cKD + sumF cIx 1 158 + cBI + cSO + cFR + sumF cPL 1 158 ≤
      buildLayoutP → From V (V.on KT D t) 1588 := by
    refine down 6 fun t ht ih D hD => ?_
    rw [sumF_succ _ ht] at hD
    refine gKT V L need O D t (st _ (by omega)) (fun h => ih h _ (by omega)) (fun h => kKD _ ?_)
    rw [h, sumF_self] at hD; omega
  have kCX : ∀ D, D + cKS + sumF cKT 0 6 + cKD + sumF cIx 1 158 + cBI + cSO + cFR + sumF cPL 1 158 ≤
      buildLayoutP → From V (V.on CX D) 1500 := fun D h =>
    gKS V L need O D (st _ (by omega)) (kKT 0 (by omega) _ (by omega))
  -- the tables' loop
  have kOT : ∀ t, t < 6 → ∀ D, D + sumF tabC t 6 + cKS + sumF cKT 0 6 + cKD + sumF cIx 1 158 + cBI + cSO + cFR +
      sumF cPL 1 158 ≤ buildLayoutP → From V (V.on OT D t) 470 := by
    refine down 6 fun t ht ihT D hD => ?_
    rw [sumF_succ _ ht] at hD
    obtain ⟨hu, hl, hc, hu', hl'⟩ := hcnt t ht
    -- what is left after table `t`
    generalize hRt : sumF tabC (t + 1) 6 + cKS + sumF cKT 0 6 + cKD + sumF cIx 1 158 + cBI + cSO + cFR +
      sumF cPL 1 158 = Rt
    have kNext : ∀ D, D + Rt ≤ buildLayoutP → (t + 1 < 6 → From V (V.on OT D (t + 1)) 470) ∧
        (t + 1 = 6 → From V (V.on CX D) 1500) := fun D h =>
      ⟨fun h' => ihT h' _ (by omega), fun h' => kCX _ (by rw [h', sumF_self] at hRt; omega)⟩
    -- the count loop
    have kC : ∀ c, c < ncc t → ∀ D, D + sumF (fun _ => cCC) c (ncc t) + Rt ≤ buildLayoutP →
        From V (V.on CC D t c) 1212 := by
      refine down (ncc t) fun c hc ih D hD => ?_
      rw [sumF_succ _ hc] at hD
      refine gCC V L need O D t c (st _ (by omega)) (fun h => ih h _ (by omega)) (fun h h' => ?_) (fun h h' => ?_)
      · rw [h, sumF_self] at hD; exact (kNext _ (by omega)).1 h'
      · rw [h, sumF_self] at hD; exact (kNext _ (by omega)).2 h'
    generalize hRc : sumF (fun _ => cCC) 0 (ncc t) + Rt = Rc
    -- pull's flushes
    have kLF : ∀ j, j < nfl true t → ∀ D, D + sumF (flushC true t) j (nfl true t) + Rc ≤ buildLayoutP →
        From V (V.on LF D t j) 884 := by
      refine down (nfl true t) fun j hj ihJ D hD => ?_
      rw [sumF_succ _ hj] at hD
      generalize hRj : sumF (flushC true t) (j + 1) (nfl true t) + Rc = Rj at hD
      rw [flushC_eq] at hD
      have kN : ∀ D, D + Rj ≤ buildLayoutP → NextL V D t j := fun D hD' =>
        ⟨fun h => ihJ h _ (by omega), fun h => kC 0 hc _ (by rw [h, sumF_self] at hRj; omega)⟩
      have kK : ∀ k, k < nfm true t j → ∀ D, D + sumF (formC true t j) k (nfm true t j) + cB true t j + Rj ≤
          buildLayoutP → From V (V.on LC D t j k) 978 := by
        refine down (nfm true t j) fun k hk ihK D hDk => ?_
        rw [sumF_succ _ hk, formC_eq] at hDk
        have kQ : ∀ q, q < ntm true t j k → ∀ D, D + sumF (cT true t j k) q (ntm true t j k) +
            sumF (formC true t j) (k + 1) (nfm true t j) + cB true t j + Rj ≤ buildLayoutP →
            From V (V.on LT D t j k q) 1056 := by
          refine down (ntm true t j k) fun q hq ihQ D hDq => ?_
          rw [sumF_succ _ hq] at hDq
          exact gLT V L need O D t j k q hq (st _ (by omega)) (fun h => ihQ h _ (by omega))
            (fun _ h => ihK h _ (by omega)) (fun _ _ => kN _ (by omega))
        exact gLC V L need O D t j k hk (st _ (by omega)) (kQ 0 ((hl' j hj).2 k hk) _ (by omega))
      exact gLF V L need O D t j (st _ (by omega)) (kK 0 (hl' j hj).1 _ (by omega))
    -- push's flushes
    have kUF : ∀ j, j < nfl false t → ∀ D, D + sumF (flushC false t) j (nfl false t) +
        sumF (flushC true t) 0 (nfl true t) + Rc ≤ buildLayoutP → From V (V.on UF D t j) 576 := by
      refine down (nfl false t) fun j hj ihJ D hD => ?_
      rw [sumF_succ _ hj] at hD
      generalize hRj : sumF (flushC false t) (j + 1) (nfl false t) + sumF (flushC true t) 0 (nfl true t) + Rc =
        Rj at hD
      rw [flushC_eq] at hD
      have kN : ∀ D, D + Rj ≤ buildLayoutP → NextU V D t j := fun D hD' =>
        ⟨fun h => ihJ h _ (by omega), fun h => kLF 0 hl _ (by rw [h, sumF_self] at hRj; omega)⟩
      have kK : ∀ k, k < nfm false t j → ∀ D, D + sumF (formC false t j) k (nfm false t j) + cB false t j + Rj ≤
          buildLayoutP → From V (V.on UC D t j k) 668 := by
        refine down (nfm false t j) fun k hk ihK D hDk => ?_
        rw [sumF_succ _ hk, formC_eq] at hDk
        have kQ : ∀ q, q < ntm false t j k → ∀ D, D + sumF (cT false t j k) q (ntm false t j k) +
            sumF (formC false t j) (k + 1) (nfm false t j) + cB false t j + Rj ≤ buildLayoutP →
            From V (V.on UT D t j k q) 746 := by
          refine down (ntm false t j k) fun q hq ihQ D hDq => ?_
          rw [sumF_succ _ hq] at hDq
          exact gUT V L need O D t j k q hq (st _ (by omega)) (fun h => ihQ h _ (by omega))
            (fun _ h => ihK h _ (by omega)) (fun _ _ => kN _ (by omega))
        exact gUC V L need O D t j k hk (st _ (by omega)) (kQ 0 ((hu' j hj).2 k hk) _ (by omega))
      exact gUF V L need O D t j (st _ (by omega)) (kK 0 (hu' j hj).1 _ (by omega))
    rw [tabC_eq] at hD
    exact gOT V L need O D t (st _ (by omega)) (kUF 0 hu _ (by omega))
  -- the heights and the entry
  have kCH : ∀ D, D + tablesP + sumF tabC 0 6 + cKS + sumF cKT 0 6 + cKD + sumF cIx 1 158 + cBI + cSO + cFR +
      sumF cPL 1 158 ≤ buildLayoutP → From V (V.on CH D) 362 := fun D h =>
    gCH V L need O D (st _ (by omega)) (kOT 0 (by omega) _ (by omega))
  have kHH : ∀ k, k < 6 → ∀ D, D + tablesP + sumF tabC 0 6 + cKS + sumF cKT 0 6 + cKD + sumF cIx 1 158 + cBI +
      cSO + cFR + sumF cPL 1 158 ≤ buildLayoutP → From V (V.on HH D k) 254 :=
    down 6 fun k hk ih D hD => gH V L need O D k (fun h => ih h D hD) (fun _ => kCH D hD)
  exact gE0 V L need O (st _ (by omega)) (gErr V L need O (kR 0 (Nat.zero_le _))) (kHH 0 (by omega) _ (by omega))

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.budget

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.total_of_parts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.total_of_parts

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.kap_length_six' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.kap_length_six

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.blk_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.blk_length

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.capAfter_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.capAfter_ge

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.vcap_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.vcap_succ

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.pcap_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.pcap_succ

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.ownCol_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.ownCol_lt

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.vcap_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.vcap_ge

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.tab_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.tab_facts

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.countCols_data' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.countCols_data
