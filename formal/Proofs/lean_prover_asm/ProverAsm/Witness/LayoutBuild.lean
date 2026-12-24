module

public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Witness.Commit
public import ProverAsm.Heavy
public meta import ProverAsm.Contract.Layout.Build
public meta import ProverAsm.Witness.Commit

/-!
# The build fragment's preconditions hold

One memory `dmB` and two entry states on which all the hypotheses on the entry state of the build fragment
(`Contract.Layout.BuildPre`, at `prove_execution`'s `proveBuildLoc`) and of `block_lanes_into`
(`Contract.Layout.BlockLanesIntoPre`) hold at once, so none of them is vacuous:

- `build_pre`: `136` bytes of stack (`drainFrame + 8`, `BuildSpec`'s `Sj + drainFrame + 8 ≤ S` at `Sj = 0`); a
  program of one instruction (`XOR 0 0 0`), a memory of one cell with no page, every table of the trace empty, one
  bytecode count, no `KECCAK` step, and a layout with no block, no placement and every height `0`; the pool one started thread, its scratch's block of thread-local storage at `0x37000`
  (`IN_TASK` at its `0x2000`, the `tls_index` at `0x38000`);
- `blockLanesInto_pre`: no stack (`BuildSpec`'s `Sb + 8 ≤ S` at `S = 136`), depth `12`, the slot `None`.

The labels (`labelsB`) put the runtime's GOT slots at the 13 words from `0` (each holding `0`, every function's
label), `GLOBAL_PANIC_COUNT` at `0x1000`, `TOPOLOGY` at `0x2000`, `POOL` at `0x3000`, `IN_TASK`'s `tls_index` at
`0x38000` and its `@DTPOFF` `0x2000`, `WORKER_ID`'s `@DTPOFF` `-0x31000` (the scratches' block `0x37000` plus it is
`WORKER_ID`'s word at `0x6000`), `g_pow`'s `TABLES` (not built)
at `0x7000`, the read-only tables from `0x80000` (`0x100` apart) and the fills' and paddings' from `0xA0000`
(`0x1800` apart, `tabAddr`), the round constants at `0x82800`, `g_powers`' constant at `0x82A00`, the jobs' vtables
from `0x90000`, the tables' from `0x91000` and the fills' jobs' from `0x92000`, `0x40` apart, the `TABLES`
initializer's at `0x93000`. The runtime owns nothing and has no live block.
The memory is the bytes of a list of apart regions (`storeAll`); the words of the frame, the execution, the
program and the layout are lists of numbers (`holdsAt_ws`), so no check decides over their bytes.
-/

@[expose] public section

namespace ProverAsm.Witness.LayoutBuild

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.KeccakHash XmssAsm.Witness
open ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement (TablesAt TableAt TableDataAt BufAt tableAlign tableRegions vtableRegions tlsIndexRegions
  RodataSafe stackOf)
open ProverAsm.Witness.Commit (Ent storeAll LayOk holdsAt_storeAll mapped_of mapped_at noWrap_of wordOf_at
  wordOf_base rt w z gotSlots_at gotWords_of gotApart_at mapped_inRange vtEnts
  vtablesAt_ents rcW rcW_eq length_rcW usizeAt_of OffStackD sc scr mapped_cell poolLay staticsLay statics_in
  sharedApart_regions regionsApart_of scratchPre)
open ProverAsm.Witness.TranscriptTier (wordAt8 wordAt1)

set_option maxRecDepth 100000

/-! ## Words and zeros in memory -/

theorem length_ws : ∀ l : List Nat, (l.flatMap w).length = 8 * l.length
  | [] => rfl
  | x :: l => by
    have h8 : (w x).length = 8 := NativeRustc.length_wordBytes _
    rw [List.flatMap_cons, List.length_append, h8, length_ws l, List.length_cons]
    omega

theorem getElem?_ws : ∀ (l : List Nat) (k i : Nat) (hk : k < l.length), i < 8 →
    (l.flatMap w)[8 * k + i]? = (w l[k])[i]?
  | [], _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | x :: l, 0, i, _, hi => by
    have h8 : (w x).length = 8 := NativeRustc.length_wordBytes _
    rw [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by omega)]
    rfl
  | x :: l, k + 1, i, hk, hi => by
    have h8 : (w x).length = 8 := NativeRustc.length_wordBytes _
    rw [List.flatMap_cons, List.getElem?_append_right (by omega), h8,
      show 8 * (k + 1) + i - 8 = 8 * k + i by omega]
    exact getElem?_ws l k i (by simp at hk; omega) hi

/-- Word `k` of a region holding the words `l`. -/
theorem holdsAt_ws {d : DataMem} {a : BitVec 64} {l : List Nat} (h : HoldsAt d a (l.flatMap w)) (k : Nat)
    (hk : k < l.length) : HoldsAt d (a + BitVec.ofNat 64 (8 * k)) (w l[k]) := fun i hi ↦ by
  have h8 : (w l[k]).length = 8 := NativeRustc.length_wordBytes _
  have hlen : 8 * k + i < (l.flatMap w).length := by rw [length_ws]; omega
  have := getElem?_ws l k i hk (by omega)
  rw [List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hi, Option.some.injEq] at this
  rw [ProverAsm.Runtime.add_ofNat_add, h _ hlen, this]

theorem usz_ws {d : DataMem} {a b : BitVec 64} {l : List Nat} (h : HoldsAt d a (l.flatMap w)) (k n : Nat)
    (hk : k < l.length) (hb : b = a + BitVec.ofNat 64 (8 * k)) (hn : l[k] = n) (hn' : n < 2 ^ 64) :
    UsizeAt d b n := by
  subst hb hn
  exact ⟨hn', holdsAt_ws h k hk⟩

theorem wordAt_ws {d : DataMem} {a b : BitVec 64} {l : List Nat} (h : HoldsAt d a (l.flatMap w)) (k n : Nat)
    (hk : k < l.length) (hb : b = a + BitVec.ofNat 64 (8 * k)) (hn : l[k] = n) (hn' : n < 2 ^ 64) :
    WordAt d b 8 n := by
  have hn'' : n < 18446744073709551616 := hn'
  have := wordAt8 (usz_ws h k n hk hb hn hn').2
  simpa [Nat.mod_eq_of_lt hn''] using this

theorem wordOf_ws {d : DataMem} {a b : BitVec 64} {l : List Nat} (h : HoldsAt d a (l.flatMap w)) (k n : Nat)
    (hk : k < l.length) (hb : b = a + BitVec.ofNat 64 (8 * k)) (hn : l[k] = n) (hn' : n < 2 ^ 64) :
    wordOf d b 8 = n :=
  (wordAt_ws h k n hk hb hn hn').2

theorem addr_step {a b : BitVec 64} {k : Nat} (hb : b = a + BitVec.ofNat 64 (8 * k)) (j : Nat) :
    b + BitVec.ofNat 64 (8 * j) = a + BitVec.ofNat 64 (8 * (k + j)) := by
  rw [hb, ProverAsm.Runtime.add_ofNat_add, Nat.mul_add]

/-- An empty `Vec` (capacity `0`, the dangling `8`) at words `k` to `k + 2` of a region. -/
theorem vecEmpty {d : DataMem} {a b : BitVec 64} {l : List Nat} (h : HoldsAt d a (l.flatMap w)) (k : Nat)
    (hk : k + 2 < l.length) (hb : b = a + BitVec.ofNat 64 (8 * k)) (h0 : l[k] = 0) (h1 : l[k + 1] = 8)
    (h2 : l[k + 2] = 0) : VecAt d b 8 0 :=
  ⟨0, usz_ws h k 0 (by omega) hb h0 (by decide), usz_ws h (k + 1) _ (by omega) (addr_step hb 1) h1 (by decide),
    usz_ws h (k + 2) 0 (by omega) (addr_step hb 2) h2 (by decide), le_refl _, by decide, by decide, by decide⟩

/-- No rows (an empty `Vec` of chunks, the length `0`) at words `k` to `k + 3` of a region. -/
theorem rowsEmpty {α : Type} (size : Nat) (rowAt : DataMem → BitVec 64 → α → Prop) {d : DataMem}
    {a b : BitVec 64} {l : List Nat} (h : HoldsAt d a (l.flatMap w)) (k : Nat) (hk : k + 3 < l.length)
    (hb : b = a + BitVec.ofNat 64 (8 * k)) (h0 : l[k] = 0) (h1 : l[k + 1] = 8) (h2 : l[k + 2] = 0)
    (h3 : l[k + 3] = 0) (hw : NoWrap b 32) : RowsAt size rowAt d b #[] :=
  ⟨hw, usz_ws h (k + 3) 0 hk (addr_step hb 3) h3 (by decide), 8, 0, vecEmpty h k (by omega) hb h0 h1 h2,
    fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

theorem holds_z {d : DataMem} {a b : BitVec 64} {n : Nat} (h : HoldsAt d a (z n)) (j k : Nat) (hjk : j + k ≤ n)
    (hb : b = a + BitVec.ofNat 64 j) : HoldsAt d b (z k) := fun i hi ↦ by
  have hi' : i < k := by simpa using hi
  subst hb
  rw [ProverAsm.Runtime.add_ofNat_add, h (j + i) (by simp; omega)]
  simp

theorem wordAt_z {d : DataMem} {a b : BitVec 64} {n : Nat} (h : HoldsAt d a (z n)) (j k : Nat)
    (hjk : j + k ≤ n) (hb : b = a + BitVec.ofNat 64 j) : WordAt d b k 0 := by
  have hz := holds_z h j k hjk hb
  refine ⟨mapped_of hz k (by simp), (wordOf_base hz k (by simp)).trans ?_⟩
  rw [List.map_congr_left (g := fun _ ↦ 0) fun i hi ↦ by
    simp only [List.mem_range] at hi
    simp [List.getD_eq_getElem?_getD, hi]]
  simp

theorem mapped_append {d : DataMem} {a : BitVec 64} {n k : Nat} (h1 : Mapped d a n)
    (h2 : Mapped d (a + BitVec.ofNat 64 n) k) : Mapped d a (n + k) := fun i hi ↦ by
  by_cases h : i < n
  · exact h1 i h
  · have := h2 (i - n) (by omega)
    rwa [ProverAsm.Runtime.add_ofNat_add, Nat.add_sub_cancel' (by omega)] at this

/-! ## Ranges -/

theorem toNat_off {a : BitVec 64} {A : Nat} (ha : a.toNat = A) (i : Nat) (h : A + i < 2 ^ 64) :
    (a + BitVec.ofNat 64 i).toNat = A + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, ha, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt h]

theorem inRange_bound {a p : BitVec 64} {n A : Nat} (ha : a.toNat = A) (h : InRange a n p)
    (hw : A + n ≤ 2 ^ 64) : A ≤ p.toNat ∧ p.toNat < A + n := by
  unfold InRange at h
  rw [BitVec.toNat_sub, ha] at h
  have := p.isLt
  have : A < 2 ^ 64 := ha ▸ a.isLt
  omega

theorem notIn {a p : BitVec 64} {n A : Nat} (ha : a.toNat = A) (hw : A + n ≤ 2 ^ 64)
    (hp : p.toNat < A ∨ A + n ≤ p.toNat) : ¬ InRange a n p := fun h ↦ by
  have := inRange_bound ha h hw
  omega

theorem inRange_of {a p : BitVec 64} {n A : Nat} (ha : a.toNat = A) (h1 : A ≤ p.toNat) (h2 : p.toNat < A + n) :
    InRange a n p := by
  unfold InRange
  rw [BitVec.toNat_sub, ha]
  have := p.isLt
  omega

theorem inRange_add {a : BitVec 64} {n i : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [show a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat]
  exact lt_of_le_of_lt (Nat.mod_le _ _) hi

/-! ## The labels -/

/-- The read-only tables the fragment and `block_lanes_into` state. -/
def allTables : List (Label × List UInt8) :=
  buildTables ++ blockLanesTables ++ runRodata ++ ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++
    keccakPaddingTables

/-- Table `i`'s address: the first `28` from `0x80000`, `0x100` apart; the tables' fills' and paddings' from
`0xA0000`, `0x1800` apart (`FROBENIUS`, the largest, is `6144` bytes). -/
def tabAddr (i : Nat) : Nat := if i < 28 then 0x80000 + 0x100 * i else 0xA0000 + 0x1800 * (i - 28)

/-- The tables' vtables' labels. -/
def tableVtLabels : List Label :=
  [arithVtableLabel, setVtableLabel, derefVtableLabel, jumpVtableLabel, keccakVtableLabel]

/-- The labels' addresses (see the module's docstring); every other label, every function's, at `0`. -/
instance (priority := high) labelsB : Kraken.Labels where
  label? l := some <|
    if l ∈ gotLabels then Int64.ofNat (8 * gotLabels.idxOf l)
    else if l = ProverAsm.Statement.TranscriptTier.panicCountLabel then 0x1000
    else if l = topologyLabel then 0x2000
    else if l = poolLabel then 0x3000
    else if l = inTaskTlsIndexLabel then 0x38000
    else if l = inTaskDtpoffLabel then 0x2000
    else if l = workerIdDtpoffLabel then -0x31000
    else if l = ProverAsm.Statement.Keccak.rcLabel then 0x82800
    else if l = gPowersConst then 0x82A00
    else if l = gPowTablesLabel then 0x7000
    else if l = gPowInitVtableLabel then 0x93000
    else if l ∈ buildJobVtables.map (·.1) then Int64.ofNat (0x90000 + 0x40 * (buildJobVtables.map (·.1)).idxOf l)
    else if l ∈ tableVtLabels then Int64.ofNat (0x91000 + 0x40 * tableVtLabels.idxOf l)
    else if l ∈ tableFillVtables.map (·.1) then Int64.ofNat (0x92000 + 0x40 * (tableFillVtables.map (·.1)).idxOf l)
    else if l ∈ allTables.map (·.1) then Int64.ofNat (tabAddr ((allTables.map (·.1)).idxOf l))
    else 0

/-- The read-only data `BuildPre` keeps apart: the tables, the vtables, the `tls_index`, the round constants, `g_powers`'
constant, `GLOBAL_PANIC_COUNT` and `g_pow`'s `TABLES`. -/
def roB : List (BitVec 64 × Nat) :=
  tableRegions allTables ++ (vtableRegions buildVtables ++ tlsIndexRegions [0x38000]) ++
    [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize),
    (addrOf gPowersConst, 16), (ProverAsm.Statement.TranscriptTier.panicCountAddr, 8), (addrOf gPowTablesLabel, 56)]

/-- `roB` but the counter: the regions `BuildPre`'s `PanicFree` keeps apart from it. -/
def rdB : List (BitVec 64 × Nat) :=
  tableRegions allTables ++ (vtableRegions buildVtables ++ tlsIndexRegions [0x38000]) ++
    [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize),
    (addrOf gPowersConst, 16), (addrOf gPowTablesLabel, 56)]

theorem gotAddr_B : ∀ l ∈ runtimeSyms, gotAddr l = BitVec.ofNat 64 (0 + 8 * runtimeSyms.idxOf l) := by
  decide +kernel

theorem gotLabel_B : ∀ l ∈ runtimeSyms, (Kraken.Labels.label! l).toBitVec.toNat = 0 := by decide +kernel

theorem addr_topology : addrOf topologyLabel = (0x2000 : BitVec 64) := by decide +kernel
theorem addr_pool : addrOf poolLabel = (0x3000 : BitVec 64) := by decide +kernel
theorem addr_tls : addrOf inTaskTlsIndexLabel = (0x38000 : BitVec 64) := by decide +kernel
theorem addr_dtp : addrOf inTaskDtpoffLabel = (0x2000 : BitVec 64) := by decide +kernel
theorem addr_gpc : addrOf globalPanicCountLabel = (0x1000 : BitVec 64) := by decide +kernel
theorem addr_panic : ProverAsm.Statement.TranscriptTier.panicCountAddr = (0x1000 : BitVec 64) := by decide +kernel
theorem addr_rc : ProverAsm.Statement.TranscriptTier.rcAddr = (0x82800 : BitVec 64) := by decide +kernel
theorem addr_gpow : addrOf gPowersConst = (0x82A00 : BitVec 64) := by decide +kernel
theorem addr_gpt : addrOf gPowTablesLabel = (0x7000 : BitVec 64) := by decide +kernel

/-- Table `i` at `tabAddr i`, in `[0x80000, 0xE0000)` and before the next, aligned. -/
theorem tab_ok : ∀ i (h : i < allTables.length),
    (Kraken.label! allTables[i].1).toBitVec = BitVec.ofNat 64 (tabAddr i) ∧ 0x80000 ≤ tabAddr i ∧
      tabAddr i + allTables[i].2.length ≤ 0xE0000 ∧ tabAddr i % tableAlign allTables[i].1 = 0 := by
  decide +kernel

/-- The vtables' regions in the witness. -/
def vtB : List (BitVec 64 × Nat) :=
  [(0x90000, 48), (0x90040, 48), (0x90080, 48), (0x900C0, 48), (0x90100, 48),
    (0x92000, 48), (0x92040, 48), (0x92080, 48), (0x920C0, 48), (0x92100, 48),
    (0x91000, 56), (0x91040, 56), (0x91080, 56), (0x910C0, 56), (0x91100, 56), (0x93000, 40), (0x38000, 16)]

/-- The vtables: the build's jobs' at `0x90000`, the tables' at `0x91000`, the fills' at `0x92000`, `0x40` apart;
`TABLES`' initializer's at `0x93000`; the `tls_index` at `0x38000`. -/
theorem vt_B : vtableRegions buildVtables ++ tlsIndexRegions [0x38000] = vtB := by
  decide +kernel

theorem jobVt_ok : ∀ i < buildJobVtables.length,
    addrOf (buildJobVtables.getD i default).1 = BitVec.ofNat 64 (0x90000 + 0x40 * i) := by
  decide +kernel

theorem tableVt_ok : ∀ v ∈ tableVtables, tableVtLabels.idxOf v.vtable < 5 ∧
    addrOf v.vtable = BitVec.ofNat 64 (0x91000 + 0x40 * tableVtLabels.idxOf v.vtable) ∧
    Kraken.label! v.nCommitted = 0 ∧ Kraken.label! v.padding = 0 ∧ Kraken.label! v.fill = 0 := by
  decide +kernel

theorem ro_bound : ∀ r ∈ roB, r.1.toNat + r.2 ≤ 2 ^ 64 ∧
    ((0x80000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0xE0000) ∨ (r.1.toNat = 0x1000 ∧ r.2 = 8) ∨
      (r.1.toNat = 0x7000 ∧ r.2 = 56) ∨ (r.1.toNat = 0x38000 ∧ r.2 = 16)) := by
  decide +kernel

theorem rd_bound : ∀ r ∈ rdB, r.1.toNat + r.2 ≤ 2 ^ 64 ∧
    ((0x80000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0xE0000) ∨ (r.1.toNat = 0x7000 ∧ r.2 = 56) ∨
      (r.1.toNat = 0x38000 ∧ r.2 = 16)) := by
  decide +kernel

/-! ## The memory -/

/-- The frame at `rsp`, the execution at `ex`, the program at `pg` and its instruction at `ins`, the bytecode
counts at `bc`, the steps at `bk`; `block_lanes_into`'s stack, result and slot. -/
abbrev rsp : BitVec 64 := 0x100000
abbrev ex : BitVec 64 := 0x210000
abbrev pg : BitVec 64 := 0x200000
abbrev ins : BitVec 64 := 0x201000
abbrev bc : BitVec 64 := 0x212000
abbrev bk : BitVec 64 := 0x220000
abbrev rspBL : BitVec 64 := 0x110008
abbrev resBL : BitVec 64 := 0x230000
abbrev slotBL : BitVec 64 := 0x231000
abbrev pl : BitVec 64 := 0x214000

/-- The frame's words below the layout: the program's length `1` at `112`, the execution's address at `192`. -/
def fr1Ws : List Nat :=
  List.replicate 14 0 ++ [1] ++ List.replicate 9 0 ++ [ex.toNat] ++ List.replicate 279 0

/-- The layout's 26 words: three empty `Vec<Block>`s, a `Vec<Option<Placement>>` of `N_COLUMNS = 210` at `pl`,
then `mu` `6` and `n_lanes` `16` (a committed length of `16`, the two placed columns' slots), the `taus` and the
`rows`, all `0`. -/
def layWs : List Nat := [0, 8, 0, 0, 8, 0, 0, 8, 0, 210, pl.toNat, 210, 6, 16] ++ List.replicate 12 0

/-- The execution's 37 words: no page (the dangling `8`), the memory's length `1`; no unconstrained read (the
dangling `4`); six empty tables of rows; one bytecode count at `bc`, `0`; `counts` `1`, past it; `cycles`,
`mem_used` `0`. -/
def execWs : List Nat :=
  [0, 8, 0, 1, 0, 4, 0] ++ (List.replicate 6 [0, 8, 0, 0]).flatten ++ [1, bc.toNat, 1, 1, 0, 0]

/-- The placements' words: `Some` (tag `1`), `variable_count` `3`, `index` `0` and `8`; then `None` (tag `0`). -/
def plWs : List Nat := [1, 3, 0, 0, 0, 0, 1, 3, 8, 0, 0, 0] ++ List.replicate (3 * 206) 0

/-- The program: one instruction at `ins`. -/
def pgWs : List Nat := [1, ins.toNat, 1]

/-- The steps: none (the dangling `8`). -/
def bkWs : List Nat := [0, 8, 0]

/-- The regions but the tables and the vtables. -/
def baseEnts : List Ent := [
  -- The runtime's 13 GOT slots, each holding `0`; `GLOBAL_PANIC_COUNT`, zero.
  (0, 104, z 104), (0x1000, 8, z 8),
  -- `TOPOLOGY`: one performance worker, no efficiency worker, initialized; `POOL` holds the pool at `0x4000`.
  (0x2000, 8, w 1), (0x2000 + 8#64, 8, w 0), (0x2000 + 16#64, 4, z 4), (0x3000, 8, w 0x4000), (0x3000 + 8#64, 4, z 4),
  -- The pool: free locks, no payload, one worker at `0x5000`, its thread's `Once` not complete; `WORKER_ID`.
  (0x4000, 640, z 576 ++ w 0x5000 ++ w 1 ++ z 48), (0x5000, 24, z 8 ++ [1, 0, 0, 0] ++ z 12), (0x6000, 8, w 0),
  -- The scratch's cell, its lines empty (the dangling `0x40`); the `tls_index`; `IN_TASK`.
  (sc, 8, w 0), (off sc 8, 8, w 0), (off sc 16, 8, w 0x40), (off sc 24, 8, w 0), (off sc 32, 8, z 8),
  (0x38000, 16, z 16), (0x37000 + 0x2000, 1, [0]),
  -- `keccak_f`'s round constants, `g_powers`' constant.
  (0x82800, 192, rcW), (0x82A00, 16, nibbleReduceBytes),
  -- The stack below the frame, the frame (its layout at `2432`).
  (rsp - 136#64, 136, z 136), (rsp, 2432, fr1Ws.flatMap w), (rsp + 2432#64, 208, layWs.flatMap w),
  (rsp + 2640#64, 248, z 248),
  -- The program and its instruction, the execution, the bytecode counts, the steps.
  (pg, 24, pgWs.flatMap w), (ins, 48, z 48), (ex, 296, execWs.flatMap w), (bc, 8, z 8), (bk, 24, bkWs.flatMap w),
  -- `block_lanes_into`'s stack, result and slot.
  (rspBL, 8, z 8), (resBL, 24, z 24), (slotBL, 8, w 0), (slotBL + 8#64, 16, z 16),
  -- `g_pow`'s `TABLES`, not built (its `Once` state `3`); its initializer's vtable's `call_mut` slot.
  (0x7000, 56, z 48 ++ [3, 0, 0, 0] ++ z 4), (0x93000 + 32#64, 8, z 8),
  -- The layout's placements: two blocks of `2^3` words at `0` and `8`, then `208` times `None`.
  (pl, 5040, plWs.flatMap w),
  -- The jobs' and the fills' vtables before their call slots, `TABLES`' initializer's before its `call_mut` slot.
  (0x90000, 40, z 40), (0x90040, 40, z 40), (0x90080, 40, z 40), (0x900C0, 40, z 40), (0x90100, 40, z 40),
  (0x92000, 40, z 40), (0x92040, 40, z 40), (0x92080, 40, z 40), (0x920C0, 40, z 40), (0x92100, 40, z 40),
  (0x93000, 32, z 32)]

/-- The tables' vtables, each `56` zero bytes: every slot holds `0`, every function's label. -/
def tvEnts : List Ent := (List.range 5).map fun j ↦ (BitVec.ofNat 64 (0x91000 + 0x40 * j), 56, z 56)

/-- The read-only tables. -/
def tabEnts : List Ent := (List.range allTables.length).map fun i ↦
  (BitVec.ofNat 64 (tabAddr i), (allTables.getD i default).2.length, (allTables.getD i default).2)

/-- The vtables' bytes before their `call` slots: the build's jobs' and the fills' 40, `TABLES`' initializer's 32. -/
def headEnts : List Ent :=
  (List.range 5).map (fun j ↦ (BitVec.ofNat 64 (0x90000 + 0x40 * j), 40, z 40)) ++
    (List.range 5).map (fun j ↦ (BitVec.ofNat 64 (0x92000 + 0x40 * j), 40, z 40)) ++ [(0x93000, 32, z 32)]

/-- The regions. -/
def entsB : List Ent :=
  baseEnts ++ tvEnts ++ tabEnts ++
    (vtEnts 0x90000 buildJobVtables ++ (vtEnts 0x92000 tableFillVtables ++ headEnts))

theorem layOkB : LayOk (entsB.map fun e ↦ (e.1, e.2.1)) := by decide +kernel

theorem entsB_len : ∀ e ∈ entsB, e.2.2.length = e.2.1 := by decide +kernel

/-- The memory. -/
def dmB : DataMem := storeAll {} entsB

theorem holdIn {e : Ent} (he : e ∈ entsB) : HoldsAt dmB e.1 e.2.2 :=
  holdsAt_storeAll entsB {} entsB_len layOkB e he

theorem holdB (k : Nat) (hk : k < baseEnts.length) : HoldsAt dmB baseEnts[k].1 baseEnts[k].2.2 :=
  holdIn (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem hk))))

theorem wordB (i : Nat) (hi : i < baseEnts.length) (j n : Nat) (hj : j + n ≤ baseEnts[i].2.2.length) :
    wordOf dmB (baseEnts[i].1 + BitVec.ofNat 64 j) n =
      ((List.range n).map fun k ↦ (baseEnts[i].2.2.getD (j + k) 0).toNat * 256 ^ k).sum :=
  wordOf_at (holdB i hi) j n hj

theorem word0B (i : Nat) (hi : i < baseEnts.length) (n : Nat) (hn : n ≤ baseEnts[i].2.2.length) :
    wordOf dmB baseEnts[i].1 n = ((List.range n).map fun k ↦ (baseEnts[i].2.2.getD k 0).toNat * 256 ^ k).sum :=
  wordOf_base (holdB i hi) n hn

theorem h_tls : HoldsAt dmB 0x38000 (z 16) := holdB 15 (by decide)
theorem h_intask : HoldsAt dmB (0x37000 + 0x2000) [0] := holdB 16 (by decide)
theorem h_rc : HoldsAt dmB 0x82800 rcW := holdB 17 (by decide)
theorem h_gp : HoldsAt dmB 0x82A00 nibbleReduceBytes := holdB 18 (by decide)
theorem h_st : HoldsAt dmB (rsp - 136#64) (z 136) := holdB 19 (by decide)
theorem h_fr1 : HoldsAt dmB rsp (fr1Ws.flatMap w) := holdB 20 (by decide)
theorem h_lay : HoldsAt dmB (rsp + 2432#64) (layWs.flatMap w) := holdB 21 (by decide)
theorem h_fr2 : HoldsAt dmB (rsp + 2640#64) (z 248) := holdB 22 (by decide)
theorem h_pg : HoldsAt dmB pg (pgWs.flatMap w) := holdB 23 (by decide)
theorem h_ins : HoldsAt dmB ins (z 48) := holdB 24 (by decide)
theorem h_ex : HoldsAt dmB ex (execWs.flatMap w) := holdB 25 (by decide)
theorem h_bc : HoldsAt dmB bc (z 8) := holdB 26 (by decide)
theorem h_bk : HoldsAt dmB bk (bkWs.flatMap w) := holdB 27 (by decide)
theorem h_stBL : HoldsAt dmB rspBL (z 8) := holdB 28 (by decide)
theorem h_res : HoldsAt dmB resBL (z 24) := holdB 29 (by decide)
theorem h_slot : HoldsAt dmB slotBL (w 0) := holdB 30 (by decide)
theorem h_slot2 : HoldsAt dmB (slotBL + 8#64) (z 16) := holdB 31 (by decide)
theorem h_gpt : HoldsAt dmB 0x7000 (z 48 ++ [3, 0, 0, 0] ++ z 4) := holdB 32 (by decide)
theorem h_gpi : HoldsAt dmB (0x93000 + 32#64) (z 8) := holdB 33 (by decide)
theorem h_pl : HoldsAt dmB pl (plWs.flatMap w) := holdB 34 (by decide)

theorem tvHold (j : Nat) (hj : j < 5) : HoldsAt dmB (BitVec.ofNat 64 (0x91000 + 0x40 * j)) (z 56) :=
  holdIn (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))))

theorem tabHold (i : Nat) (hi : i < allTables.length) :
    HoldsAt dmB (BitVec.ofNat 64 (tabAddr i)) allTables[i].2 := by
  have h : HoldsAt dmB (BitVec.ofNat 64 (tabAddr i)) (allTables.getD i default).2 :=
    holdIn (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))
  have hg : allTables.getD i default = allTables[i] := by simp [List.getD_eq_getElem?_getD, hi]
  rwa [hg] at h

/-! ## The runtime, the pool, the scratch -/

/-- The runtime owns nothing; the bytecode counts' buffer, the `Pool` at `0x4000` and its workers' array at
`0x5000` are live. -/
def σB : RtState := ⟨fun _ ↦ False, [(bc, 4), (0x4000, 640), (0x5000, 24)]⟩

theorem gotSlotsB : GotSlots σB dmB :=
  gotSlots_at (g := 0) (v := 0) gotAddr_B gotLabel_B
    (gotWords_of (holdB 0 (by decide) : HoldsAt dmB (BitVec.ofNat 64 0) (z 104)) (by decide) (by decide))
    (by decide) (fun _ h ↦ h) fun b hb ↦ by
      simp only [σB, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> decide

/-- The live blocks, the bytecode counts' buffer, the `Pool` and the workers' array, are mapped, pairwise apart
and apart from the runtime's memory. -/
theorem liveApartB : LiveApart σB dmB :=
  ⟨fun _ _ _ _ h ↦ h, by unfold LiveDisjoint Apart; decide, fun b hb ↦ by
    simp only [σB, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact ⟨mapped_of h_bc 4 (by decide), noWrap_of (by decide), by decide, by decide⟩
    · exact ⟨mapped_of (holdB 7 (by decide)) 640 (by decide), noWrap_of (by decide), by decide, by decide⟩
    · exact ⟨mapped_of (holdB 8 (by decide)) 24 (by decide), noWrap_of (by decide), by decide, by decide⟩⟩

theorem gotOffStackB (m : MachineData) (S : Nat) (h : 104 ≤ (rspOf m - BitVec.ofNat 64 S).toNat)
    (hw : (rspOf m - BitVec.ofNat 64 S).toNat + (S + 8) ≤ 2 ^ 64) : GotOffStack m S :=
  gotApart_at gotAddr_B hw (by decide) (Or.inl h)

theorem rtPreB (m : MachineData) (S : Nat) (hd : m.dmem = dmB) (hs : StackOk m S) (hg : GotOffStack m S) :
    RtPre rt S σB m :=
  ⟨hs, trivial, hd ▸ liveApartB, fun _ _ h ↦ h, hd ▸ gotSlotsB, hg⟩

theorem notPoolB {q : BitVec 64} (h : q.toNat < 0x4000 ∨ 0x5018 ≤ q.toNat) : ¬ PoolMem 0x4000 0x5000 1 dmB q := by
  rintro (hq | hq | ⟨j, hj, ⟨-, hz⟩, -⟩)
  · exact notIn (A := 0x4000) (by decide) (by decide) (by unfold poolBytes; omega) hq
  · exact notIn (A := 0x5000) (by decide) (by decide) (by unfold workerBytes; omega) hq
  · obtain rfl : j = 0 := by omega
    have := (wordB 8 (by decide) 8 4 (by decide)).symm.trans hz
    exact absurd this (by decide)

/-- The pool's memory is the `Pool` at `0x4000` and its worker at `0x5000`: the worker is not started (no parker
word). -/
theorem poolMemB_in {q : BitVec 64} (h : PoolMem 0x4000 0x5000 1 dmB q) : InRegions poolLay q := by
  rcases h with hq | hq | ⟨j, hj, ⟨-, hz⟩, -⟩
  · exact ⟨_, List.mem_cons_self .., hq⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), hq⟩
  · obtain rfl : j = 0 := by omega
    have := (wordB 8 (by decide) 8 4 (by decide)).symm.trans hz
    exact absurd this (by decide)

theorem notScB {q : BitVec 64} (h : q.toNat < 0x37000 ∨ 0x37028 ≤ q.toNat) : ¬ InRegions (scr.regions 1) q := by
  rintro ⟨r, hr, hin⟩
  simp only [Scratches.regions, List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact notIn (A := 0x37000) (by decide) (by decide) (by unfold scratchCellBytes; omega) hin
  · simp [InRange, lineBlock, lineBytes] at hin

theorem notRoB {q : BitVec 64}
    (h : q.toNat < 0x1000 ∨ (0x1008 ≤ q.toNat ∧ q.toNat < 0x7000) ∨ (0x7038 ≤ q.toNat ∧ q.toNat < 0x38000) ∨
      (0x38010 ≤ q.toNat ∧ q.toNat < 0x80000) ∨ 0xE0000 ≤ q.toNat) :
    ¬ InRegions roB q := by
  rintro ⟨r, hr, hin⟩
  obtain ⟨hw, hb⟩ := ro_bound r hr
  have := inRange_bound rfl hin hw
  omega

/-- The scratch: its cell at `0x37000`, its lines empty. -/
theorem scratchAtB : ScratchAt dmB (scratchCell sc 0) (0x40, 0) := by
  rw [show scratchCell sc 0 = sc by decide]
  exact ⟨⟨mapped_of (holdB 10 (by decide)) 8 (by decide), (word0B 10 (by decide) 8 (by decide)).trans (by decide)⟩,
    ⟨mapped_of (holdB 11 (by decide)) 8 (by decide), (word0B 11 (by decide) 8 (by decide)).trans (by decide)⟩,
    ⟨mapped_of (holdB 12 (by decide)) 8 (by decide), (word0B 12 (by decide) 8 (by decide)).trans (by decide)⟩,
    ⟨0, ⟨mapped_of (holdB 13 (by decide)) 8 (by decide), (word0B 13 (by decide) 8 (by decide)).trans (by decide)⟩,
      le_refl _⟩,
    ⟨0, ⟨mapped_of (holdB 14 (by decide)) 1 (by decide), (word0B 14 (by decide) 1 (by decide)).trans (by decide)⟩,
      Or.inl rfl⟩, by decide, noWrap_of (by decide), fun _ h ↦ absurd h (Nat.not_lt_zero _),
    mapped_cell fun k hk ↦ by
      interval_cases k
      · exact mapped_of (holdB 10 (by decide)) 8 (by decide)
      · exact mapped_of (holdB 11 (by decide)) 8 (by decide)
      · exact mapped_of (holdB 12 (by decide)) 8 (by decide)
      · exact mapped_of (holdB 13 (by decide)) 8 (by decide)
      · exact mapped_of (holdB 14 (by decide)) 8 (by decide),
    noWrap_of (by decide)⟩

theorem tlsScratchB : TlsScratch σB 1 scr.tbs scr.off scr.lines dmB := by
  intro i hi
  obtain rfl : i = 0 := by omega
  exact ⟨scratchAtB, fun h ↦ absurd h (Nat.lt_irrefl 0), fun j hj hij ↦ absurd (by omega) hij,
    fun _ hp ↦ ⟨fun h ↦ h, ProverAsm.Witness.Commit.gotApart_cell gotAddr_B (c := sc) (by decide)
      (by decide) (.inl (by decide)) (by rwa [show scratchCell (scr.tbs 0) scr.off = sc by decide] at hp),
      fun h ↦ absurd h (Nat.not_lt_zero _)⟩⟩

/-- The pool: one started thread, at `0x4000`, its worker at `0x5000`; `WORKER_ID` at `0x6000`, the scratches'
block `0x37000` plus its `@DTPOFF` `-0x31000`. -/
theorem poolReadyB : PoolReady σB 1 0x4000 0x5000 0x6000 scr dmB := by
  have honce : ¬ WordAt dmB (onceAddr 0x5000 0) 4 0 := by
    rintro ⟨-, hz⟩
    exact absurd ((wordB 8 (by decide) 8 4 (by decide)).symm.trans hz) (by decide)
  refine ⟨⟨1, 0, ?_, ?_, ?_, rfl, le_refl _⟩, ProverAsm.Witness.Commit.poolPre_one ?_ honce (fun _ h ↦ h)
    addr_topology addr_pool (by rw [addr_gpc]; decide) gotAddr_B (by decide) (by decide),
    ⟨0, ⟨mapped_of (holdB 9 (by decide)) 8 (by decide), (word0B 9 (by decide) 8 (by decide)).trans (by decide)⟩,
      Nat.one_pos⟩, tlsScratchB, by decide, by unfold NoWrap; decide, by decide, by decide, fun i hi ho ↦ by
      obtain rfl : i = 0 := by omega
      exact absurd ho honce⟩
  · rw [addr_topology]
    exact ⟨mapped_of (holdB 2 (by decide)) 8 (by decide), (word0B 2 (by decide) 8 (by decide)).trans (by decide)⟩
  · rw [addr_topology]
    exact ⟨mapped_of (holdB 3 (by decide)) 8 (by decide), (word0B 3 (by decide) 8 (by decide)).trans (by decide)⟩
  · rw [addr_topology]
    exact ⟨mapped_of (holdB 4 (by decide)) 4 (by decide), (word0B 4 (by decide) 4 (by decide)).trans (by decide)⟩
  · unfold PoolAt
    rw [addr_pool]
    have hp := mapped_of (holdB 7 (by decide)) 640 (by decide)
    have hw := mapped_of (holdB 8 (by decide)) 24 (by decide)
    refine ⟨⟨mapped_of (holdB 5 (by decide)) 8 (by decide), (word0B 5 (by decide) 8 (by decide)).trans (by decide)⟩,
      ⟨mapped_of (holdB 6 (by decide)) 4 (by decide), (word0B 6 (by decide) 4 (by decide)).trans (by decide)⟩,
      hp, noWrap_of (by decide),
      ⟨mapped_at (holdB 7 (by decide)) 536 5 (by decide), (wordB 7 (by decide) 536 5 (by decide)).trans (by decide)⟩,
      ⟨mapped_at (holdB 7 (by decide)) 544 5 (by decide), (wordB 7 (by decide) 544 5 (by decide)).trans (by decide)⟩,
      ⟨mapped_at (holdB 7 (by decide)) 552 8 (by decide), (wordB 7 (by decide) 552 8 (by decide)).trans (by decide)⟩,
      ⟨mapped_at (holdB 7 (by decide)) 576 8 (by decide), (wordB 7 (by decide) 576 8 (by decide)).trans (by decide)⟩,
      ⟨mapped_at (holdB 7 (by decide)) 584 8 (by decide), (wordB 7 (by decide) 584 8 (by decide)).trans (by decide)⟩,
      hw, noWrap_of (by decide), ?_, ?_⟩
    · rintro q (hq | hq | ⟨i, hi, ⟨-, hz⟩, -⟩)
      · exact mapped_inRange hp hq
      · exact mapped_inRange hw hq
      · obtain rfl : i = 0 := by omega
        have := (wordB 8 (by decide) 8 4 (by decide)).symm.trans hz
        exact absurd this (by decide)
    · rw [NoPanic, addr_gpc]
      exact ⟨mapped_of (holdB 1 (by decide)) 8 (by decide), (word0B 1 (by decide) 8 (by decide)).trans (by decide)⟩

/-- The vtables are data memory: each job's and fill's 40 bytes and its `call` slot, the tables' 56, `TABLES`'
initializer's 32 and its `call_mut` slot. -/
theorem mappedVtB : ∀ r ∈ vtB, Mapped dmB r.1 r.2 := by
  have hv : vtB = (List.range 5).map (fun j ↦ (BitVec.ofNat 64 (0x90000 + 0x40 * j), 48)) ++
      (List.range 5).map (fun j ↦ (BitVec.ofNat 64 (0x92000 + 0x40 * j), 48)) ++
      (List.range 5).map (fun j ↦ (BitVec.ofNat 64 (0x91000 + 0x40 * j), 56)) ++ [(0x93000, 40)] := by
    decide
  have hj5 : buildJobVtables.length = 5 := by decide
  have hf5 : tableFillVtables.length = 5 := by decide
  rw [hv]
  intro r hr
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hr
  rcases hr with ((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | rfl
  · have hh := holdIn (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))))))
    have hs := holdIn (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.2 ⟨j, List.mem_range.2 (hj5 ▸ hj), rfl⟩)))
    have hs8 := mapped_of hs 8 (by simp [NativeRustc.length_wordBytes])
    rw [show vtableCall = 40 from rfl, BitVec.ofNat_add] at hs8
    exact mapped_append (n := 40) (k := 8) (mapped_of hh 40 (by simp [z])) hs8
  · have hh := holdIn (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))))))
    have hs := holdIn (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.2 ⟨j, List.mem_range.2 (hf5 ▸ hj), rfl⟩))))
    have hs8 := mapped_of hs 8 (by simp [NativeRustc.length_wordBytes])
    rw [show vtableCall = 40 from rfl, BitVec.ofNat_add] at hs8
    exact mapped_append (n := 40) (k := 8) (mapped_of hh 40 (by simp [z])) hs8
  · exact mapped_of (holdIn (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))))) 56 (by simp [z])
  · have hh := holdIn (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_singleton_self _)))))
    exact mapped_append (n := 32) (k := 8) (mapped_of hh 32 (by decide))
      (mapped_of (holdB 33 (by decide)) 8 (by decide))

/-- The read-only data is data memory: table `i` at `0x80000 + 0x100 i`, the round constants, `g_powers`' constant,
`GLOBAL_PANIC_COUNT`. -/
theorem mappedRoB : ∀ r ∈ roB, Mapped dmB r.1 r.2 := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      rw [(tab_ok i hi).1]
      exact mapped_of (tabHold i hi) _ (le_refl _)
    · rw [vt_B] at h
      exact mappedVtB r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [addr_rc]; exact mapped_of h_rc 192 (by rw [length_rcW])
  · rw [addr_gpow]; exact mapped_of h_gp 16 (by decide)
  · rw [addr_panic]; exact mapped_of (holdB 1 (by decide)) 8 (by decide)
  · rw [addr_gpt]; exact mapped_of h_gpt 56 (by decide)

/-- Each read-only region but the tables does not wrap and each of its bytes is in a region of the memory. -/
theorem roTail_in : ∀ r ∈ (vtableRegions buildVtables ++ tlsIndexRegions [0x38000]) ++
    [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize),
      (addrOf gPowersConst, 16), (ProverAsm.Statement.TranscriptTier.panicCountAddr, 8), (addrOf gPowTablesLabel, 56)],
    r.1.toNat + r.2 ≤ 2 ^ 64 ∧ ∀ i < r.2,
      entsB.any (fun e ↦ decide (e.1.toNat ≤ r.1.toNat + i ∧ r.1.toNat + i < e.1.toNat + e.2.2.length)) = true := by
  decide +kernel

/-- A region whose every byte is in a region of the memory is data memory. -/
theorem mapped_in {a : BitVec 64} {n : Nat} (hn : a.toNat + n ≤ 2 ^ 64)
    (h : ∀ i < n,
      entsB.any (fun e ↦ decide (e.1.toNat ≤ a.toNat + i ∧ a.toNat + i < e.1.toNat + e.2.2.length)) = true) :
    Mapped dmB a n := by
  intro i hi
  obtain ⟨e, he, hb⟩ := List.any_eq_true.mp (h i hi)
  rw [decide_eq_true_eq] at hb
  have hq : a + BitVec.ofNat 64 i = e.1 + BitVec.ofNat 64 (a.toNat + i - e.1.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_off rfl i (by omega), BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.toNat + i - e.1.toNat < 2 ^ 64), Nat.add_sub_cancel' hb.1,
      Nat.mod_eq_of_lt (by omega)]
  rw [hq, holdIn he _ (by omega)]
  rfl

/-- The read-only data is data memory: table `i` at `0x80000 + 0x100 i`, and the vtables, the `tls_index`, the round
constants, `g_powers`' constant, `GLOBAL_PANIC_COUNT` and `TABLES` each within a region of the memory. -/
theorem mappedRoB : ∀ r ∈ roB, Mapped dmB r.1 r.2 := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      rw [(tab_ok i hi).1]
      exact mapped_of (tabHold i hi) _ (le_refl _)
    exact mapped_in (roTail_in r (List.mem_append_left _ h)).1 (roTail_in r (List.mem_append_left _ h)).2
  exact mapped_in (roTail_in r (List.mem_append_right _ h)).1 (roTail_in r (List.mem_append_right _ h)).2

/-- No byte of the read-only data is the runtime's or the pool's. -/
theorem rodataB : RodataSafe σB 0x4000 0x5000 1 dmB roB := by
  intro r hr
  refine ⟨mappedRoB r hr, fun i hi ↦ ?_⟩
  obtain ⟨hw, hb⟩ := ro_bound r hr
  have hq : (r.1 + BitVec.ofNat 64 i).toNat = r.1.toNat + i := toNat_off rfl i (by omega)
  exact ⟨fun h ↦ h, notPoolB (by omega)⟩

/-! ## The read-only data and the vtables -/

/-- The tables among `allTables` hold, apart from a stack below `0x80000` or from `0xE0000`. -/
theorem tablesAtB (m : MachineData) (hm : m.dmem = dmB) (S : Nat) (ts : List (Label × List UInt8))
    (hts : ∀ t ∈ ts, t ∈ allTables)
    (hst : 0xE0000 ≤ (stackOf m S).toNat ∨ (stackOf m S).toNat + (S + 8) ≤ 0x80000) : TablesAt m S ts := by
  intro t ht
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hts t ht)
  obtain ⟨ha, hlo, hhi, hal⟩ := tab_ok i hi
  have hh := tabHold i hi
  have hn : (BitVec.ofNat 64 (tabAddr i)).toNat = tabAddr i := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [TableAt, TableDataAt, BufAt, hm, ha]
  refine ⟨⟨hh, by rw [hn]; exact hal⟩, mapped_of hh _ (le_refl _), ?_, ?_⟩
  · unfold NoWrap; rw [hn]; omega
  · unfold Apart; rw [hn]; omega

/-- The tables among `allTables` and the round constants hold, apart from a stack below `0x80000` or from
`0xE0000`. -/
theorem tablesRcB (m : MachineData) (hm : m.dmem = dmB) (S : Nat) (ts : List (Label × List UInt8))
    (hts : ∀ t ∈ ts, t ∈ allTables)
    (hst : 0xE0000 ≤ (stackOf m S).toNat ∨ (stackOf m S).toNat + (S + 8) ≤ 0x80000) :
    TablesAt m S (ts ++ ProverAsm.Statement.Keccak.keccakFTables) := by
  intro t ht
  rcases List.mem_append.1 ht with ht | ht
  · exact tablesAtB m hm S ts hts hst t ht
  obtain rfl := List.mem_singleton.1 ht
  have hn : (0x82800 : BitVec 64).toNat = 0x82800 := rfl
  have ha : (Kraken.label! ProverAsm.Statement.Keccak.rcLabel).toBitVec = (0x82800 : BitVec 64) := addr_rc
  have hal : (0x82800 : BitVec 64).toNat % tableAlign ProverAsm.Statement.Keccak.rcLabel = 0 := by decide +kernel
  show (BytesAt m.dmem (Kraken.label! ProverAsm.Statement.Keccak.rcLabel).toBitVec ProverAsm.Statement.Keccak.rcBytes ∧
    (Kraken.label! ProverAsm.Statement.Keccak.rcLabel).toBitVec.toNat % tableAlign ProverAsm.Statement.Keccak.rcLabel = 0) ∧
    BufAt m S (Kraken.label! ProverAsm.Statement.Keccak.rcLabel).toBitVec ProverAsm.Statement.Keccak.rcBytes.length
  rw [ha, hm, ← rcW_eq, length_rcW, BufAt]
  refine ⟨⟨h_rc, hal⟩, hm ▸ mapped_of h_rc 192 (by rw [length_rcW]), ?_, ?_⟩
  · unfold NoWrap; rw [hn]; omega
  · unfold Apart; rw [hn]; omega

/-- The round constants at `0x82800`. -/
theorem rcAtB : ProverAsm.Statement.TranscriptTier.RcAt dmB := by
  unfold ProverAsm.Statement.TranscriptTier.RcAt
  rw [addr_rc, ← rcW_eq]
  exact h_rc

theorem gpowB : WordAt dmB (addrOf gPowersConst) 16 gPowersConstWord := by
  rw [addr_gpow]
  exact ⟨mapped_of h_gp 16 (by decide), (wordOf_base h_gp 16 (by decide)).trans (by decide)⟩

theorem vtablesB : VtablesAt dmB buildJobVtables :=
  vtablesAt_ents (by decide) jobVt_ok fun _ he ↦ holdIn (List.mem_append_right _ (List.mem_append_left _ he))

theorem fillVt_ok : ∀ i < tableFillVtables.length,
    addrOf (tableFillVtables.getD i default).1 = BitVec.ofNat 64 (0x92000 + 0x40 * i) := by
  decide +kernel

theorem fillVtablesB : VtablesAt dmB tableFillVtables :=
  vtablesAt_ents (by decide) fillVt_ok fun _ he ↦
    holdIn (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ he)))

theorem gPowInitB : GPowInitVtableAt dmB := by
  unfold GPowInitVtableAt VtableSlotAt
  rw [show addrOf gPowInitVtableLabel = (0x93000 : BitVec 64) by decide +kernel,
    show Kraken.label! gPowInitLabel = 0 by decide +kernel]
  exact ⟨wordAt_z h_gpi 0 8 (by decide) (by decide), noWrap_of (by decide)⟩

/-- `g_pow`'s `TABLES` at `0x7000`, not built. -/
theorem gPowTablesB : GPowTablesAt σB dmB := by
  unfold GPowTablesAt GPowTablesMem
  rw [addr_gpt]
  exact ⟨fun _ _ h ↦ h, mapped_of h_gpt 56 (by decide), noWrap_of (by decide), by decide,
    Or.inl ⟨mapped_at h_gpt 48 4 (by decide), (wordOf_at h_gpt 48 4 (by decide)).trans (by decide)⟩⟩

/-- `TABLES` not built, it has no buffers. -/
theorem gPowBlocksB : gPowBlocks dmB = [] := by
  have h3 : wordOf dmB (addrOf gPowTablesLabel + 48#64) 4 = 3 := by
    rw [addr_gpt]
    exact (wordOf_at h_gpt 48 4 (by decide)).trans (by decide)
  simp [gPowBlocks, TablesBuilt, h3]

theorem tableVtablesAtB : TableVtablesAt dmB := by
  intro v hv
  obtain ⟨hj, ha, h1, h2, h3⟩ := tableVt_ok v hv
  have hs : ∀ o, o + 8 ≤ 56 → VtableSlotAt dmB (addrOf v.vtable) o 0 := fun o ho ↦ by
    rw [ha]
    refine ⟨wordAt_z (tvHold _ hj) o 8 ho rfl, ?_⟩
    unfold NoWrap
    rw [BitVec.toNat_ofNat]
    have := Nat.mod_le (0x91000 + 0x40 * tableVtLabels.idxOf v.vtable) (2 ^ 64)
    omega
  rw [h1, h2, h3]
  exact ⟨hs _ (by decide), hs _ (by decide), hs _ (by decide)⟩

/-! ## The build's arguments -/

/-- The placements: columns `0` and `2` on blocks of `2^3` words at `0` and `8` of the stack, the other `208` of the
`N_COLUMNS` none. -/
def pls : List (Option LeanVM.Protocol.Verifier.Placement) :=
  [some ⟨3, 0⟩, none, some ⟨3, 8⟩, none] ++ List.replicate 206 none

theorem nColumns_210 : ProverAsm.Model.Layout.Verifier.nColumnsRs = 210 := by decide

/-- Placement `i`'s words: its tag, and a `Some`'s `variable_count` and `index`. -/
theorem plWs_ok : ∀ i < 210, ∀ j < 3, (j = 0 → plWs[3 * i + j]! = (pls[i]!).elim 0 (fun _ ↦ 1)) ∧
    (j = 1 → ∀ p, pls[i]! = some p → plWs[3 * i + j]! = p.variableCount) ∧
    (j = 2 → ∀ p, pls[i]! = some p → plWs[3 * i + j]! = p.index) ∧ plWs[3 * i + j]! ≤ 8 := by
  decide +kernel

/-- The layout: no block, the placements `pls`, every height and row count `0`. -/
def layout0 : ProverAsm.Model.Layout.LayoutRs :=
  ⟨[], [], [], pls, ⟨6, 16⟩, Vector.replicate 6 0, Vector.replicate 6 0⟩

/-- The empty trace. -/
def trace0 : ProverAsm.Model.Witness.Tables.Trace := ⟨#[], #[], #[], #[], #[], #[]⟩

/-- The input regions: the program and its instruction, the execution, the bytecode counts, the steps, and the
layout in the frame and its placements. -/
def inRegs : List (BitVec 64 × Nat) :=
  [(pg, 24), (ins, 48), (ex, 296), (bc, 8), (bk, 24), (rsp + 2432#64, 208), (pl, 5040)]

/-- The arguments. -/
def argsB : BuildArgs where
  mem := ⟨#[], 1⟩
  pages _ := 0
  pagesBuf := 8
  pagesCap := 0
  urBuf := 4
  urCap := 0
  trace := trace0
  bytecodeCount := #[0]
  counts := 1
  cycles := 0
  memUsed := 0
  prog := #[.xor 0 0 0]
  blocks := #[]
  blocksBuf := 8
  blocksCap := 0
  layout := layout0
  inputs p := InRegions inRegs p

/-- The fragment's entry state: the program in R12, the steps in RBX. -/
def sB : MachineData :=
  { regs := { rsp := UInt64.ofBitVec rsp, r12 := UInt64.ofBitVec pg, rbx := UInt64.ofBitVec bk }, dmem := dmB }

theorem rsp8 : (rspOf sB - BitVec.ofNat 64 8).toNat = 0xFFFF8 := by decide

theorem rspS : (rspOf sB - BitVec.ofNat 64 136).toNat = 0xFFF78 := by decide

theorem exec_sB : proveBuildLoc.exec sB = ex := by
  show BitVec.ofNat 64 (wordOf dmB (off rsp 192) 8) = ex
  rw [wordOf_ws (b := off rsp 192) h_fr1 24 ex.toNat (by decide) (by decide) (by decide) (by decide)]
  decide

theorem blocks_sB : proveBuildLoc.blocks sB = bk := rfl

theorem program_sB : proveBuildLoc.program sB = pg := rfl

/-- The arguments hold in a memory holding the input regions' bytes. -/
theorem at_of (d : DataMem) (hpg : HoldsAt d pg (pgWs.flatMap w)) (hins : HoldsAt d ins (z 48))
    (hex : HoldsAt d ex (execWs.flatMap w)) (hbc : HoldsAt d bc (z 8)) (hbk : HoldsAt d bk (bkWs.flatMap w))
    (hly : HoldsAt d (rsp + 2432#64) (layWs.flatMap w)) (hpl : HoldsAt d pl (plWs.flatMap w)) :
    argsB.At proveBuildLoc sB d := by
  rw [BuildArgs.At, exec_sB]
  refine ⟨⟨⟨by unfold NoWrap; decide, usz_ws hex 3 _ (by decide) (by decide) (by decide) (by decide),
      vecEmpty hex 0 (by decide) (by decide) (by decide) (by decide) (by decide), by unfold NoWrap; decide,
      fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
    usz_ws hex 0 _ (by decide) (by decide) (by decide) (by decide),
    usz_ws hex 4 _ (by decide) (by decide) (by decide) (by decide),
    usz_ws hex 5 _ (by decide) (by decide) (by decide) (by decide),
    usz_ws hex 6 _ (by decide) (by decide) (by decide) (by decide),
    ⟨rowsEmpty _ _ hex 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by unfold NoWrap; decide),
      rowsEmpty _ _ hex 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by unfold NoWrap; decide),
      rowsEmpty _ _ hex 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by unfold NoWrap; decide),
      rowsEmpty _ _ hex 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by unfold NoWrap; decide),
      rowsEmpty _ _ hex 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by unfold NoWrap; decide),
      rowsEmpty _ _ hex 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by unfold NoWrap; decide),
      ⟨bc, ⟨1, usz_ws hex 31 _ (by decide) (by decide) (by decide) (by decide),
        usz_ws hex 32 _ (by decide) (by decide) (by decide) (by decide),
        usz_ws hex 33 _ (by decide) (by decide) (by decide) (by decide), by decide, by decide, by decide,
        by decide⟩, fun i hi ↦ ?_⟩,
      usz_ws hex 34 _ (by decide) (by decide) (by decide) (by decide)⟩,
    usz_ws hex 35 _ (by decide) (by decide) (by decide) (by decide),
    usz_ws hex 36 _ (by decide) (by decide) (by decide) (by decide)⟩, ?_, ?_,
    usz_ws hbk 0 _ (by decide) (by decide) (by decide) (by decide), ?_⟩
  · obtain rfl : i = 0 := by simpa [argsB] using hi
    exact wordAt_z hbc 0 4 (by decide) (by decide)
  · refine ⟨ins, ⟨1, usz_ws hpg 0 _ (by decide) (by decide) (by decide) (by decide),
      usz_ws hpg 1 _ (by decide) (by decide) (by decide) (by decide),
      usz_ws hpg 2 _ (by decide) (by decide) (by decide) (by decide), by decide, by decide, by decide,
      by decide⟩, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by simpa [argsB] using hi
    exact ⟨mapped_of hins 48 (by decide), by unfold NoWrap; decide, holds_z hins 0 1 (by decide) (by decide),
      wordAt_z hins 4 4 (by decide) (by decide),
      wordAt_z hins 8 4 (by decide) (by decide), wordAt_z hins 12 4 (by decide) (by decide)⟩
  · exact ⟨vecEmpty hbk 0 (by decide) (by decide) (by decide) (by decide) (by decide),
      fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  · unfold ProverAsm.Contract.Bus.Callees.LayoutAt LBlocksVecAt Words6At
    refine ⟨⟨8, vecEmpty hly 0 (by decide) (by decide) (by decide) (by decide) (by decide),
        fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
      ⟨8, vecEmpty hly 3 (by decide) (by decide) (by decide) (by decide) (by decide),
        fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
      ⟨8, vecEmpty hly 6 (by decide) (by decide) (by decide) (by decide) (by decide),
        fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
      ⟨pl, ⟨210, usz_ws hly 9 _ (by decide) (by decide) (by decide) (by decide),
          usz_ws hly 10 _ (by decide) (by decide) (by decide) (by decide),
          usz_ws hly 11 _ (by decide) (by decide)
            (by decide) (by decide),
          by decide, by decide, by decide, by decide⟩,
        fun i hi ↦ ?_⟩,
      usz_ws hly 12 _ (by decide) (by decide) (by decide) (by decide),
      usz_ws hly 13 _ (by decide) (by decide) (by decide) (by decide), fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hi' : i < 210 := hi
      have hb : ∀ j, off (off pl (24 * i)) (8 * j) = pl + BitVec.ofNat 64 (8 * (3 * i + j)) := fun j ↦ by
        rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * i + 8 * j = 8 * (3 * i + j) by omega]
      have hw := plWs_ok i hi'
      have hl : 3 * i + 2 < plWs.length := by simp [plWs]; omega
      have u : ∀ j < 3, UsizeAt d (off (off pl (24 * i)) (8 * j)) plWs[3 * i + j]! := fun j hj ↦
        usz_ws hpl (3 * i + j) _ (by omega) (hb j) (getElem!_pos plWs _ (by omega)).symm
          (by have := (plWs_ok i hi' j hj).2.2.2; omega)
      show OptPlacementAt d (off pl (24 * i)) (pls[i]'hi)
      rw [← getElem!_pos pls i hi]
      cases hp : pls[i]! with
      | none =>
        have := u 0 (by decide); rw [(hw 0 (by decide)).1 rfl, hp] at this
        simpa [OptPlacementAt] using this
      | some p =>
        simp only [OptPlacementAt]
        refine ⟨?_, ?_, ?_⟩
        · have := u 0 (by decide); rw [(hw 0 (by decide)).1 rfl, hp] at this; simpa using this
        · have := u 1 (by decide); rw [(hw 1 (by decide)).2.1 rfl p hp] at this; simpa using this
        · have := u 2 (by decide); rw [(hw 2 (by decide)).2.2.1 rfl p hp] at this; simpa using this
    · rw [show argsB.layout.taus[i] = 0 by interval_cases i <;> rfl]
      refine usz_ws hly (14 + i) 0 (by simp [layWs]; omega) ?_ (by interval_cases i <;> rfl) (by decide)
      show off (off (rsp + BitVec.ofNat 64 2432) 112) (8 * i) = _
      simp only [off]
      bv_omega
    · rw [show argsB.layout.rows[i] = 0 by interval_cases i <;> rfl]
      refine usz_ws hly (20 + i) 0 (by simp [layWs]; omega) ?_ (by interval_cases i <;> rfl) (by decide)
      show off (off (rsp + BitVec.ofNat 64 2432) 160) (8 * i) = _
      simp only [off]
      bv_omega

/-- A region of the arguments holds in any memory that agrees with `dmB` on the inputs. -/
theorem agreeB {d : DataMem} (hd : ∀ p, argsB.inputs p → d.get? p = dmB.get? p) {a : BitVec 64}
    {bs : List UInt8} (h : HoldsAt dmB a bs) (n : Nat) (hl : bs.length = n) (hr : (a, n) ∈ inRegs) :
    HoldsAt d a bs :=
  fun i hi ↦ (hd _ ⟨_, hr, inRange_add (hl ▸ hi)⟩).trans (h i hi)

theorem inputs_bound {p : BitVec 64} (hp : argsB.inputs p) :
    (0x100980 ≤ p.toNat ∧ p.toNat < 0x100A50) ∨ (0x200000 ≤ p.toNat ∧ p.toNat < 0x220018) := by
  obtain ⟨r, hr, hin⟩ := hp
  have hb : ∀ r ∈ inRegs, (0x100980 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x100A50) ∨
      (0x200000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x220018) := by decide
  have := hb r hr
  have := inRange_bound rfl hin (by omega)
  omega

/-- The inputs are none of the runtime's, the stack's, the frame's but the layout's, the pool's, the scratch's,
the GOT's, the read-only data's or `IN_TASK`'s. -/
theorem inputsB : ∀ p, argsB.inputs p → ¬ σB.own p ∧ ¬ scratchRet sB 136 p ∧
    (InRange (rspOf sB) 2888 p → InRange (proveBuildLoc.layout sB) 208 p) ∧
    ¬ PoolMem 0x4000 0x5000 1 dmB p ∧ ¬ InRegions (scr.regions 1) p ∧ GotApart p 1 ∧ ¬ InRegions roB p ∧
    ¬ InRange (0x37000 + 0x2000) 1 p := by
  intro p hp
  have hb := inputs_bound hp
  have := p.isLt
  refine ⟨fun h ↦ h, notIn rspS (by decide) (by omega), fun hf ↦ ?_, notPoolB (by omega), notScB (by omega),
    gotApart_at gotAddr_B (by omega) (by decide) (Or.inl (by omega)), notRoB (by omega),
    notIn (by decide : (0x37000 + 0x2000 : BitVec 64).toNat = 0x39000) (by decide) (by omega)⟩
  rcases hb with hb | hb
  · exact inRange_of (by decide : (proveBuildLoc.layout sB).toNat = 0x100980) (by omega) (by omega)
  · exact absurd hf (notIn (by decide : (rspOf sB).toNat = 0x100000) (by decide) (by omega))

/-! ## The fragment's frame -/

theorem frameMapped : Mapped dmB rsp 2888 :=
  mapped_append (mapped_append (mapped_of h_fr1 2432 (by rw [length_ws]; decide))
    (mapped_of h_lay 208 (by rw [length_ws]; decide))) (mapped_of h_fr2 248 (by simp))

/-- What the fragment reads while it writes: the execution, the `Blocks`, the program's header and its
instruction. -/
theorem buildReadsB : buildReads proveBuildLoc sB = [(ex, 296), (bk, 24), (pg, 24), (ins, 48)] := by
  have h8 : wordOf sB.dmem (off pg 8) 8 = ins.toNat :=
    wordOf_ws (b := off pg 8) h_pg 1 _ (by decide) (by decide) (by decide) (by decide)
  have h16 : wordOf sB.dmem (off pg 16) 8 = 1 :=
    wordOf_ws (b := off pg 16) h_pg 2 1 (by decide) (by decide) (by decide) (by decide)
  rw [buildReads, exec_sB, blocks_sB, program_sB, h8, h16]
  rfl

/-- What the fragment writes besides the stack: the frame's slots, no freed block, `IN_TASK`; and what it reads
while it writes (`buildReadsB`). -/
theorem writesB : proveBuildLoc.frame sB ++ argsB.taken ++ [(0x37000 + 0x2000, 1)] ++
    buildReads proveBuildLoc sB ++ (vtableRegions buildVtables ++ tlsIndexRegions [0x38000]) ++
      [(addrOf gPowTablesLabel, 56)] =
    [(0x100000, 472), (0x1001E0, 2408), (0x39000, 1), (ex, 296), (bk, 24), (pg, 24), (ins, 48)] ++
      vtB ++ [(0x7000, 56)] := by
  have ht : argsB.taken = [] := by simp [BuildArgs.taken, argsB]
  rw [ht, buildReadsB, vt_B, addr_gpt]
  decide

theorem frameB : FragmentFrame σB 0x4000 0x5000 0x6000 1 scr 136 2888
    (proveBuildLoc.frame sB ++ argsB.taken ++ [(0x37000 + 0x2000, 1)] ++
      buildReads proveBuildLoc sB ++ (vtableRegions buildVtables ++ tlsIndexRegions [0x38000]) ++
      [(addrOf gPowTablesLabel, 56)]) sB := by
  refine ⟨by decide, noWrap_of (by decide), frameMapped, fun i hi ↦ ?_, ?_,
    gotApart_at gotAddr_B (by rw [rsp8]; decide) (by decide) (Or.inl (by rw [rsp8]; decide)),
    by unfold OffStack NoWrap Apart; decide⟩
  · have hq : (off (rspOf sB - BitVec.ofNat 64 8) i).toNat = 0xFFFF8 + i := toNat_off rsp8 i (by omega)
    exact ⟨fun h ↦ h, notScB (by omega)⟩
  · rw [writesB]
    exact sharedApart_regions poolLay _ (fun _ ↦ poolMemB_in) (fun _ ↦ statics_in addr_topology addr_pool addr_gpc)
      (by rw [addr_topology]; exact noWrap_of (by decide)) (by rw [addr_pool]; exact noWrap_of (by decide))
      (regionsApart_of _ _ (by decide)) (regionsApart_of _ _ (by decide)) (regionsApart_of _ _ (by decide))
      (fun _ _ h ↦ h) gotAddr_B (by decide) (by decide)

theorem stackB : StackOk sB 136 := by
  refine ⟨by decide, by decide, ?_⟩
  show Mapped dmB (rsp - 136#64) (136 + 8)
  refine mapped_append (mapped_of h_st 136 (by decide)) ?_
  rw [show rsp - 136#64 + BitVec.ofNat 64 136 = rsp by decide]
  exact mapped_of h_fr1 8 (by rw [length_ws]; decide)

theorem frameB : FragmentFrame σB 0x4000 0x5000 0x6000 1 scr 8 2888
    (proveBuildLoc.frame sB ++ argsB.taken ++ [(0x37000 + 0x2000, 1)] ++
      buildReads proveBuildLoc sB ++ vtableRegions buildVtables) sB := by
  refine ⟨by decide, noWrap_of (by decide), frameMapped, fun i hi ↦ ?_, ?_,
    gotApart_at gotAddr_B (by rw [rsp8]; decide) (by decide) (Or.inl (by rw [rsp8]; decide)),
    fun p hs hin ↦ ProverAsm.Runtime.Fragment.not_scratchRet_of_offStacks stackB
      (by unfold OffStack NoWrap Apart; decide) p hin hs, fun b hb ↦ ?_⟩
  · have hq : (off (rspOf sB - BitVec.ofNat 64 8) i).toNat = 0xFFFF8 + i := toNat_off rsp8 i (by omega)
    exact ⟨fun h ↦ h, notScB (by omega)⟩
  · rw [writesB]
    exact sharedApart_regions poolLay (staticsLay 0x6000 0x1000) (fun _ ↦ poolMemB_in)
      (fun _ ↦ statics_in addr_topology addr_pool (gp := 0x1000) (by decide +kernel)) (by rw [addr_topology]; exact noWrap_of (by decide))
      (by rw [addr_pool]; exact noWrap_of (by decide))
      (regionsApart_of _ _ (by decide)) (regionsApart_of _ _ (by decide)) (regionsApart_of _ _ (by decide))
      (fun _ _ h ↦ h) gotAddr_B (by decide) (by decide)
  · simp only [σB, List.mem_cons, List.not_mem_nil, or_false] at hb
    unfold Apart
    rw [rsp8]
    rcases hb with rfl | rfl | rfl <;> decide

theorem liveInB : proveBuildLoc.liveIn sB := by
  show wordOf dmB (off rsp 112) 8 = wordOf dmB (off pg 16) 8
  rw [wordOf_ws (b := off rsp 112) h_fr1 14 1 (by decide) (by decide) (by decide) (by decide),
    wordOf_ws (b := off pg 16) h_pg 2 1 (by decide) (by decide) (by decide) (by decide)]

theorem panicB : PanicFree 136 (rdB ++ scr.regions 1) sB := by
  rw [PanicFree, addr_panic]
  refine ⟨by unfold OffStack NoWrap Apart; decide, fun p ⟨r, hr, hin⟩ ⟨r', hr', hin'⟩ ↦ ?_⟩
  obtain rfl := List.mem_singleton.1 hr
  have := inRange_bound (by decide : (0x1000 : BitVec 64).toNat = 0x1000) hin (by decide)
  rcases List.mem_append.1 hr' with hr' | hr'
  · obtain ⟨hw, hb⟩ := rd_bound r' hr'
    have := inRange_bound rfl hin' hw
    omega
  · exact notScB (by omega) ⟨r', hr', hin'⟩

theorem rowsBlocks_nil {d : DataMem} {a : BitVec 64} {size : Nat} (h0 : wordOf d a 8 = 0)
    (h2 : wordOf d (off a 16) 8 = 0) : rowsBlocks d a size = [] := by
  simp only [rowsBlocks, ownedBlock, h0, h2, ↓reduceIte, List.range_zero, List.flatMap_nil, List.append_nil]

/-- The execution's word `k`, at `b`. -/
theorem execWord {b : BitVec 64} (k : Nat) (hk : k < execWs.length) (hb : b = ex + BitVec.ofNat 64 (8 * k)) :
    wordOf dmB b 8 = execWs[k] :=
  wordOf_ws h_ex k _ hk hb rfl ((by decide : ∀ x ∈ execWs, x < 2 ^ 64) _ (List.getElem_mem hk))

/-- The execution's trace owns one heap block: its bytecode counts' buffer (every table empty, of no capacity). -/
theorem traceBlocksB : traceBlocks sB.dmem (off (proveBuildLoc.exec sB) 56) = [(bc, 4)] := by
  rw [exec_sB]
  show traceBlocks dmB (off ex 56) = [(bc, 4)]
  have e := fun k (hk : k < execWs.length) (b : BitVec 64) (hb : b = ex + BitVec.ofNat 64 (8 * k)) ↦
    execWord k hk hb
  rw [traceBlocks,
    rowsBlocks_nil ((e 7 (by decide) (off ex 56) (by decide)).trans rfl)
      ((e 9 (by decide) (off (off ex 56) 16) (by decide)).trans rfl),
    rowsBlocks_nil ((e 11 (by decide) (off (off ex 56) 32) (by decide)).trans rfl)
      ((e 13 (by decide) (off (off (off ex 56) 32) 16) (by decide)).trans rfl),
    rowsBlocks_nil ((e 15 (by decide) (off (off ex 56) 64) (by decide)).trans rfl)
      ((e 17 (by decide) (off (off (off ex 56) 64) 16) (by decide)).trans rfl),
    rowsBlocks_nil ((e 19 (by decide) (off (off ex 56) 96) (by decide)).trans rfl)
      ((e 21 (by decide) (off (off (off ex 56) 96) 16) (by decide)).trans rfl),
    rowsBlocks_nil ((e 23 (by decide) (off (off ex 56) 128) (by decide)).trans rfl)
      ((e 25 (by decide) (off (off (off ex 56) 128) 16) (by decide)).trans rfl),
    rowsBlocks_nil ((e 27 (by decide) (off (off ex 56) 160) (by decide)).trans rfl)
      ((e 29 (by decide) (off (off (off ex 56) 160) 16) (by decide)).trans rfl),
    ownedBlock, e 31 (by decide) (off (off ex 56) 192) (by decide),
    e 32 (by decide) (off (off (off ex 56) 192) 8) (by decide)]
  decide

theorem regionsB (m : MachineData) (S : Nat) (rs : List (BitVec 64 × Nat))
    (h1 : ∀ r ∈ rs, OffStackD m S r.1 r.2)
    (h2 : rs.Pairwise fun r r' ↦ r.1.toNat + r.2 ≤ r'.1.toNat ∨ r'.1.toNat + r'.2 ≤ r.1.toNat)
    (h3 : ∀ r ∈ rs, 104 ≤ r.1.toNat) : Regions σB m S rs :=
  ⟨fun r hr ↦ ⟨h1 r hr, fun _ _ h ↦ h, gotApart_at gotAddr_B (h1 r hr).1 (by decide) (Or.inl (h3 r hr))⟩, h2⟩

/-- The regions `BuildPre` keeps apart in the witness: the execution, the steps, the program's header and its
instruction, `IN_TASK`, the trace's block, the vtables and the `tls_index`, the tables and the constants. -/
def rsB : List (BitVec 64 × Nat) :=
  [(ex, 296), (bk, 24), (pg, 24), (ins, 48)] ++ [(0x37000 + 0x2000, 1)] ++ [] ++ [(bc, 4)] ++
    (vtB ++ (tableRegions allTables ++ [(ProverAsm.Statement.TranscriptTier.rcAddr,
      ProverAsm.Statement.TranscriptTier.rcSize), (addrOf gPowersConst, 16)]))

theorem regions_rsB : Regions σB sB 136 rsB :=
  regionsB sB 136 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem frameApart_rsB : RegionsApart [(rspOf sB, proveBuildLoc.frameBytes)] rsB :=
  regionsApart_of _ _ (by decide +kernel)

theorem scratchPre_rsB : ScratchPre 1 scr (rsB ++ [(addrOf gPowTablesLabel, 56)] ++ gPowBlocks dmB) := by
  rw [addr_gpt, gPowBlocksB, List.append_nil]
  exact scratchPre _ (by decide +kernel)

theorem gptApart_rsB :
    RegionsApart [(0x7000, 56)] ((rspOf sB, proveBuildLoc.frameBytes) :: rsB) :=
  regionsApart_of _ _ (by decide +kernel)

/-- `pls`' placements: columns `0` and `2`, over `3` variables. -/
theorem pls_some {c : Nat} {p : LeanVM.Protocol.Verifier.Placement} (h : pls.getD c none = some p) :
    (c = 0 ∨ c = 2) ∧ p.variableCount = 3 := by
  rcases c with _ | _ | _ | _ | c
  · simp only [pls, List.getD_eq_getElem?_getD] at h; cases h; exact ⟨.inl rfl, rfl⟩
  · simp [pls] at h
  · simp only [pls, List.getD_eq_getElem?_getD] at h; cases h; exact ⟨.inr rfl, rfl⟩
  · simp [pls] at h
  · have h4 : pls.getD (c + 4) none = none := by
      simp only [pls, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp), List.getElem?_replicate]
      split <;> rfl
    exact absurd (h.symm.trans h4) (Option.some_ne_none _)

/-- The layout's shifts fit in 64 bits. -/
theorem shiftsFitB : ShiftsFit argsB.layout :=
  ⟨by decide, by decide, by decide, fun _ _ h => by rw [(pls_some h).2]; decide⟩

/-- No table column is placed. -/
theorem tableVarsB : TableVars argsB.layout := fun t ht i _ _ h => by
  have hb : 6 ≤ LeanVM.Protocol.Verifier.globalColumnBases.getD t 0 := by
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  rcases (pls_some h).1 with h0 | h0 <;> omega

/-- `pls`' placed columns sorted by index: `0`, then `2`. -/
theorem placedOrder_pls : ProverAsm.Model.Witness.Columns.placedOrder pls = [(0, ⟨3, 0⟩), (2, ⟨3, 8⟩)] := by
  have h : (pls.zipIdx.filterMap fun (p?, i) ↦ p?.map (i, ·)) = [(0, ⟨3, 0⟩), (2, ⟨3, 8⟩)] := by
    decide +kernel
  unfold ProverAsm.Model.Witness.Columns.placedOrder
  rw [h]
  simp

/-- `split_stack` carves the stack: columns `0` and `2` take slots `0` to `8` and `8` to `16` of the `16`. -/
theorem carveOkB : CarveOk argsB.layout := by
  have hf : (pls.zipIdx.filterMap fun (p?, i) ↦ p?.map (i, ·)) = [(0, ⟨3, 0⟩), (2, ⟨3, 8⟩)] := by decide +kernel
  have ho : ProverAsm.Model.Witness.Columns.placedOrder argsB.layout.placements = [(0, ⟨3, 0⟩), (2, ⟨3, 8⟩)] := by
    show List.mergeSort _ _ = _
    rw [show argsB.layout.placements = pls from rfl, hf]
    exact List.mergeSort_of_pairwise (by decide)
  refine ⟨16, ProverAsm.Model.Witness.Columns.carve 16 [(0, ⟨3, 0⟩), (2, ⟨3, 8⟩)]
    (Array.replicate argsB.layout.placements.length ProverAsm.Model.Witness.Columns.Win.empty) 0 |>.getD default,
    rfl, ?_⟩
  rw [ho]
  rfl

/-- The layout's placements' buffer: the block of its `Vec` at `72` is `pl`'s `5040` bytes, data memory, inputs off the frame. -/
theorem placementsB : let pb := vecBlock sB.dmem (off (proveBuildLoc.layout sB) 72) 24
    Mapped sB.dmem pb.1 pb.2 ∧ NoWrap pb.1 pb.2 ∧
      ∀ p, InRange pb.1 pb.2 p → argsB.inputs p ∧ ¬ InRange (rspOf sB) proveBuildLoc.frameBytes p := by
  have hL : proveBuildLoc.layout sB = rsp + 2432#64 := by decide
  have e1 : wordOf dmB (off (off (rsp + 2432#64) 72) 8) 8 = pl.toNat :=
    wordOf_ws h_lay 10 pl.toNat (by decide) (by decide) (by decide) (by decide)
  have e2 : wordOf dmB (off (rsp + 2432#64) 72) 8 = 210 :=
    wordOf_ws h_lay 9 210 (by decide) (by decide) (by decide) (by decide)
  have hv : vecBlock sB.dmem (off (proveBuildLoc.layout sB) 72) 24 = (pl, 5040) := by
    unfold vecBlock
    rw [hL, show sB.dmem = dmB from rfl, e1, e2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  intro pb
  rw [show pb = (pl, 5040) from hv]
  refine ⟨mapped_of h_pl 5040 (by rw [length_ws]; decide), noWrap_of (by decide), fun p hp => ?_⟩
  have := inRange_bound (by decide : pl.toNat = 0x214000) hp (by decide)
  refine ⟨⟨_, by decide, hp⟩, ?_⟩
  rw [show proveBuildLoc.frameBytes = 2888 from rfl]
  exact notIn (by decide : (rspOf sB).toNat = 0x100000) (by decide) (by omega)

/-- **The fills' read-only data placed as `Table::fill` asks** in the witness: each region at or above `0x80000`
(`Cell::UNWRITTEN` at `0`), below `2^64`, and `TABLES` at `0x7000`. -/
theorem fillRodataPlacedB : FillRodataPlaced := by
  have hb : ∀ r ∈ tableRegions (tableFillTables ++ unwrittenCellTables ++ ProverAsm.Statement.Keccak.keccakFTables) ++
      [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize),
        (addrOf gPowInitVtableLabel, 40)], ∀ r' ∈ [((0x7000 : BitVec 64), 56)],
      r.1.toNat + r.2 ≤ 2 ^ 64 ∧ r'.1.toNat + r'.2 ≤ 2 ^ 64 ∧
        (r.1.toNat + r.2 ≤ r'.1.toNat ∨ r'.1.toNat + r'.2 ≤ r.1.toNat) := by
    decide +kernel
  intro r hr
  refine ⟨(hb r hr _ List.mem_cons_self).1, fun i hi hin ↦ ?_⟩
  rw [addr_gpt] at hin
  exact regionsApart_of _ _ hb _ ⟨r, hr, inRange_add hi⟩ ⟨_, List.mem_cons_self, hin⟩

/-- The empty trace's rows fit every height. -/
theorem rowsFitB : RowsFitTaus argsB := fun t _ => by
  show fillRows _ trace0 ≤ _
  generalize ProverAsm.Model.Witness.Tables.tables.getD t .set = k
  cases k <;> simp [fillRows, trace0]

/-- **The build fragment's preconditions hold** at `prove_execution`'s location, with `136` bytes of stack, on one
started thread. -/
theorem build_pre :
    BuildPre rt 136 σB 1 0x4000 0x5000 0x6000 0x37000 scr proveBuildLoc argsB sB := by
  have ht : argsB.taken = [] := by simp [BuildArgs.taken, argsB]
  refine ⟨rfl, by decide, frameB, rtPreB sB 136 rfl stackB (gotOffStackB sB 136 (by decide) (by decide)), poolReadyB,
    liveInB, mapped_of h_tls 16 (by decide), wordAt_z h_tls 8 8 (by decide) rfl, wordAt1 h_intask,
    at_of dmB h_pg h_ins h_ex h_bc h_bk h_lay h_pl,
    fun d hd ↦ at_of d (agreeB hd h_pg 24 (by rw [length_ws]; rfl) (by decide))
      (agreeB hd h_ins 48 (List.length_replicate ..) (by decide))
      (agreeB hd h_ex 296 (by rw [length_ws]; decide) (by decide))
      (agreeB hd h_bc 8 (List.length_replicate ..) (by decide))
      (agreeB hd h_bk 24 (by rw [length_ws]; rfl) (by decide))
      (agreeB hd h_lay 208 (by rw [length_ws]; decide) (by decide))
      (agreeB hd h_pl 5040 (by rw [length_ws]; rfl) (by decide)),
    inputsB, ?_, ?_, ?_, ?_, tablesRcB sB rfl 136 _ (fun _ h ↦ h) (Or.inl (by decide)), rcAtB, gpowB,
    by rw [addr_gpow]; decide, vtablesB, tableVtablesAtB, fillVtablesB, gPowInitB, gPowTablesB,
    by rw [addr_gpt]; unfold OffStack NoWrap Apart; decide, ?_, panicB, rodataB, by rw [nColumns_210]; rfl,
    fun c h1 h2 ↦ by
      show pls.getD c none = none
      simp only [pls, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate]
      split <;> rfl,
    fun b hb ↦ absurd (gPowBlocksB ▸ hb) List.not_mem_nil,
    fun p ⟨b, hb, _⟩ ↦ absurd (gPowBlocksB ▸ hb) List.not_mem_nil,
    by rw [addr_gpt]; exact gotApart_at gotAddr_B (by decide) (by decide) (Or.inl (by decide)), shiftsFitB,
    tableVarsB, carveOkB, fun p h ↦ by
      change pls.getD 4 none = some p at h
      exact absurd (h.symm.trans (rfl : pls.getD 4 none = none) : some p = none) (Option.some_ne_none _),
      fun i hi ↦ by
      obtain rfl : i = 0 := by change i < 1 at hi; omega
      decide, fun i hi ↦ by
      obtain rfl : i = 0 := by change i < 1 at hi; omega
      decide +revert, fillRodataPlacedB, rowsFitB, placementsB⟩
  all_goals rw [traceBlocksB]
  all_goals rw [ht]
  all_goals try rw [buildReadsB]
  · exact fun b hb ↦ hb
  · exact regions_rsB
  · exact frameApart_rsB
  · exact scratchPre_rsB
  · rw [addr_gpt]
    exact gptApart_rsB

/-! ## `block_lanes_into` -/

/-- `block_lanes_into`'s entry state: depth `12`, the result at `resBL`, the slot `None` at `slotBL`. -/
def sBL : MachineData :=
  { regs := { rsp := UInt64.ofBitVec rspBL, rdi := UInt64.ofBitVec resBL, rsi := 12,
              rdx := UInt64.ofBitVec slotBL },
    dmem := dmB }

/-- **`block_lanes_into`'s preconditions hold**: depth `12`, the slot `None`, no stack. -/
theorem blockLanesInto_pre : BlockLanesIntoPre rt 0 σB 12 sBL := by
  refine ⟨rtPreB sBL 0 rfl ⟨Nat.zero_le _, by decide, ?_⟩ (gotOffStackB sBL 0 (by decide) (by decide)),
    by decide, rfl, by decide, by decide, by decide, usizeAt_of h_slot (by decide),
    mapped_append (mapped_of h_slot 8 (by decide)) (mapped_of h_slot2 16 (by decide)), mapped_of h_res 24 (by decide),
    regionsB sBL 0 _ (by decide) (by decide) (by decide),
    tablesRcB sBL rfl 0 _ (fun t ht ↦ ?_) (Or.inl (by decide)), rcAtB, fun _ _ _ _ h ↦ h⟩
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
    exact mapped_of h_stBL 8 (by decide)
  · simp only [allTables, List.mem_append] at ht ⊢
    tauto

#guard_axioms poolReadyB

end ProverAsm.Witness.LayoutBuild

end
