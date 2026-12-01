module

public import X86.Pilot.LayoutBuildModel
public import X86.Pilot.GPowersTask
public import X86.Pilot.PushKit

/-!
# `cpu::layout::build`: the contract

Registers: the result (`Witness`, 288 bytes) RDI, `&Program` RSI, `&Execution` RDX, `&Layout` RCX (moved: its 208
bytes become the result's `layout`, its buffers the result's).

The binary's layouts. `Witness`: `q` (0: capacity, pointer, length), `virt` (24), `layout` (48, 208 bytes),
`keccak_reduction` (256: `shape.n_log`, `shape.depth`, `shape.segments`, `steps`). `Program`: `prog`'s length at 16.
`Execution`: `mem.len()` at 24, `trace` from 56 (`rows[t]` at `56 + 24 t`, `bytecode_count` at 200, `counts` at 224),
`mem_used` at 240. `Layout` (`LayoutOf`): `placements` at 72 (pointer 80, length 88; a `Placement` is 16 bytes,
`n_vars` first), `shape.mu` at 96, `shape.n_lanes` at 104, `taus` at 112.

The precondition `Pre D TP`: the stack window (`wN D` bytes below the entry RSP: the frame, `dispatch`'s `D` and
the deepest task's stack, the allocator's), the result, the headers read, apart; every check the binary makes that
would panic, excluded; and `TP`, what the pool tasks' contracts ask of the inputs (the trace's rows, the image's
pages, the program's bytecode), a parameter to be fixed with the tasks' steps.

The postcondition `Post V`: `q`'s length and capacity `committed_len`, its buffer fresh and live; every column's
final window (`win`) holding its values (`colV V`), every other word of `q` zero; `virt`'s length `25 steps`, its
capacity at least that (`from_elem`'s contract bounds it below only), its lanes the KECCAK output columns' values;
the layout's bytes moved; the reduction's shape; every byte outside the result, the window, the registry and the
bytes fresh at the entry as it was; the registry's entries at the entry's data bytes kept; `Saved`. (`from_elem`'s
contract keeps only those, so the registry's other entries are not stated.)
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit

@[expose] public section

/-! ## The entry's values -/

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def progP (m : MachineData) : BitVec 64 := reg m .rsi
def execP (m : MachineData) : BitVec 64 := reg m .rdx
def layP (m : MachineData) : BitVec 64 := reg m .rcx

/-- A word of the program, the execution, the layout, at an offset. -/
def pw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (progP m + BitVec.ofNat 64 o)
def ew (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (execP m + BitVec.ofNat 64 o)
def lw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (layP m + BitVec.ofNat 64 o)

/-- `prog.len()`, `mem.len()` (the image's cells), `trace.counts`, `mem_used`. -/
def progLen (m : MachineData) : Nat := (pw m 16).toNat
def cells (m : MachineData) : Nat := (ew m 24).toNat
def counts (m : MachineData) : Nat := (ew m 224).toNat
def memUsed (m : MachineData) : Nat := (ew m 240).toNat
/-- `trace.rows[t]`'s pointer and length (in `u32`s). -/
def rowsP (m : MachineData) (t : Nat) : BitVec 64 := ew m (56 + 24 * t + 8)
def rowsL (m : MachineData) (t : Nat) : Nat := (ew m (56 + 24 * t + 16)).toNat
/-- `row_counts()[t]`, and the KECCAK rows. -/
def nRows (m : MachineData) (t : Nat) : Nat := rowsL m t / rowLens.getD t 1
def nrows (m : MachineData) : Nat := rowsL m 5 / maxRow
/-- `trace.bytecode_count`'s pointer and length, its entry `i`. -/
def bcP (m : MachineData) : BitVec 64 := ew m 208
def bcL (m : MachineData) : Nat := (ew m 216).toNat
def bc (m : MachineData) (i : Nat) : Nat := (wordN m.dmem (bcP m + BitVec.ofNat 64 (4 * i)) 4).toNat

/-- The layout's placements (pointer, count), column `c`'s `n_vars`; `mu`, `n_lanes`, `taus[t]`. -/
def plP (m : MachineData) : BitVec 64 := lw m 80
def ncol (m : MachineData) : Nat := (lw m 88).toNat
def nv (m : MachineData) (c : Nat) : Nat := (word m.dmem (plP m + BitVec.ofNat 64 (16 * c))).toNat
def mu (m : MachineData) : Nat := (wordN m.dmem (layP m + BitVec.ofNat 64 96) 1).toNat
def nLanes (m : MachineData) : Nat := (lw m 104).toNat
def tau (m : MachineData) (t : Nat) : Nat := (lw m (112 + 8 * t)).toNat

/-- The sizes: `g_powers`' count, `committed_len`, the KECCAK steps, each table's height. -/
def gpn (m : MachineData) : Nat := gpN (memUsed m) (progLen m) (counts m)
def qn (m : MachineData) : Nat := clen (mu m) (nLanes m)
def steps (m : MachineData) : Nat := height (tau m 5)
def ht (m : MachineData) (t : Nat) : Nat := height (tau m t)

/-- Column `c`'s final window. -/
noncomputable def winOf (m : MachineData) (c : Nat) : Win := win (nv m) (ncol m) (steps m) c

/-- Its length. -/
noncomputable def wl (m : MachineData) (c : Nat) : Nat :=
  match winOf m c with
  | .q _ n => n
  | .virt _ => steps m

section
variable [XHostV]

/-- `g_pow(i)`. -/
def gp (m : MachineData) (i : Nat) : BitVec 64 := GPowersTask.gpowE m (i % 2 ^ 32)

/-- Word `i` of column `c`. -/
def cv (V : Vals) (m : MachineData) (c i : Nat) : BitVec 64 := colV V (gp m) (bc m) (steps m) c i

end

/-! ## The contract -/

section
variable [AllocModel]

/-- The stack window below the entry RSP: the frame (744 bytes), `dispatch`'s `D` and its task's stack, the
allocator's. -/
def wN (D : Nat) : Nat := stack + D + 65536
def W (D : Nat) (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (wN D)

/-- The headers read: the result (288), the program's (24), the execution's (248), the layout (208), the
placements (`16 ncol`). -/
def hdrs (m : MachineData) : List (BitVec 64 × Nat) :=
  [(outOf m, 288), (progP m, 24), (execP m, 248), (layP m, 208), (plP m, 16 * ncol m)]

/-- **What the binary's checks need** (each would panic): `g_powers`' count, `q`'s and the windows' allocation
sizes, the carved windows fitting `q`, the column count, `q_keccak`'s window holding the committed states at the
reduction's size, every table's rows fitting its height and every filled column's window its height, the memory
columns' windows the image, the inputs' allocation size, `virt`'s, the spare runs of `q_keccak` within the KECCAK
columns (`spare_local(k) < 92`). -/
structure Checks (m : MachineData) : Prop where
  gp : gpn m ≤ 2 ^ 32
  qSz : 8 * qn m ≤ 2 ^ 63 - 8
  nc : ncol m = nCols
  carve : carved (nv m) (ncol m) ≤ qn m
  st : tau m 5 % 64 = nLog (nrows m)
  k4 : nv m 4 ≤ maxStackedLog ∧ slots * steps m ≤ wlen0 (nv m) 4
  nlog : max (nrows m) 512 - 1 < 2 ^ 57
  rows : ∀ t < 6, nRows m t ≤ ht m t
  cols : ∀ t < 6, ∀ k < widths.getD t 0, (k < skipS t ∨ skipE t ≤ k) →
    wl m (bases.getD t 0 + k) = ht m t
  mem : ∀ c < 3, wl m c = cells m
  inSz : 200 * nrows m ≤ 2 ^ 63 - 8
  virt : 8 * (lanes * steps m) ≤ 2 ^ 63 - 8
  spare : nSpare (nv m) (steps m) ≤ 42

/-- **The precondition.** The window data memory, not wrapping, apart from the registry, RSP `8 mod 16`, DF clear;
the headers data memory, not wrapping, apart from the window, the registry and each other;
the checks; the tasks' facts `TP`. -/
structure Pre (D : Nat) (TP : MachineData → Prop) (m : MachineData) : Prop where
  sp : wN D ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  wMap : Mapped m.dmem (W D m) (wN D + 8)
  wNw : NoWrap (W D m) (wN D + 8)
  wG : Apart (W D m) (wN D + 8) base size
  hMap : ∀ h ∈ hdrs m, Mapped m.dmem h.1 h.2
  hNw : ∀ h ∈ hdrs m, NoWrap h.1 h.2
  hW : ∀ h ∈ hdrs m, Apart h.1 h.2 (W D m) (wN D + 8)
  hG : ∀ h ∈ hdrs m, Apart h.1 h.2 base size
  hAp : (hdrs m).Pairwise fun a b => Apart a.1 a.2 b.1 b.2
  ck : Checks m
  tp : TP m

/-- What the function writes: the result, the window, the registry, bytes fresh at the entry. -/
def Wr (D : Nat) (m : MachineData) (a : BitVec 64) : Prop :=
  InRange (outOf m) 288 a ∨ InRange (W D m) (wN D) a ∨ InRange base size a ∨ m.dmem.get? a = none

/-- A buffer of `n` bytes at `p` the function returns: dangling (8) when empty, else fresh at the entry and live. -/
def Buf (m m' : MachineData) (p : BitVec 64) (n : Nat) : Prop :=
  (n = 0 → p = 8#64) ∧ (n ≠ 0 → p ≠ 0 ∧ Fresh m.dmem m'.dmem p n ∧ live m'.dmem p = some n)

/-- The result's word at `o`. -/
def ow (m m' : MachineData) (o : Nat) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 o)

section
variable [XHostV]

/-- **`q` and `virt` hold the columns**: each window in `q` its column's words, every other word of `q` zero, each
output lane's run of `virt` its column's words. -/
def Cols (V : Vals) (m : MachineData) (d : DataMem) (Q P : BitVec 64) : Prop :=
  (∀ c < ncol m, ∀ pos n, winOf m c = .q pos n → ∀ i < n,
    word d (Q + BitVec.ofNat 64 (8 * (pos + i))) = cv V m c i) ∧
  (∀ j < qn m, (∀ c < ncol m, ∀ pos n, winOf m c = .q pos n → ¬(pos ≤ j ∧ j < pos + n)) →
    word d (Q + BitVec.ofNat 64 (8 * j)) = 0) ∧
  ∀ l < lanes, ∀ x < steps m, word d (P + BitVec.ofNat 64 (8 * (l * steps m + x))) = cv V m (outCol + l) x

/-- **The postcondition**: `q` (`committed_len` words) and `virt` (`25 steps`, its capacity at least that) fresh
buffers holding the columns;
the layout's 208 bytes moved; `Reduction { shape: (n_log, 12, 2), steps: nrows }`; every byte outside `Wr` as it
was; every entry of the registry at a byte of data memory at the entry kept; `Saved`. -/
def Post (D : Nat) (V : Vals) (m m' : MachineData) : Prop :=
  ow m m' 0 = BitVec.ofNat 64 (qn m) ∧ ow m m' 16 = BitVec.ofNat 64 (qn m) ∧
    Buf m m' (ow m m' 8) (8 * qn m) ∧
    lanes * steps m ≤ (ow m m' 24).toNat ∧ ow m m' 40 = BitVec.ofNat 64 (lanes * steps m) ∧
    Buf m m' (ow m m' 32) (8 * (ow m m' 24).toNat) ∧
    Cols V m m'.dmem (ow m m' 8) (ow m m' 32) ∧
    (∀ j < 208, m'.dmem.get? (outOf m + BitVec.ofNat 64 (48 + j)) = m.dmem.get? (layP m + BitVec.ofNat 64 j)) ∧
    ow m m' 256 = BitVec.ofNat 64 (nLog (nrows m)) ∧ ow m m' 264 = BitVec.ofNat 64 depth ∧
    ow m m' 272 = 2#64 ∧ ow m m' 280 = BitVec.ofNat 64 (nrows m) ∧
    SameOutside m.dmem m'.dmem (Wr D m) ∧
    (∀ q, (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q) ∧
    Saved m m'

def Ret (D : Nat) (V : Vals) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post D V m st.data

end

end

end

end X86.Pilot.LayoutBuild
