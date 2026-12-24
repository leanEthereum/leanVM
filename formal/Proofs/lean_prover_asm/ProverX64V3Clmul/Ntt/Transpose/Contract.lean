module

public import NativeRustcX64.KeccakF.Bytes
public import Bridge.Elf.X64.Spec.Got
public import Bridge.ProverAsm.Statement.Runtime
public import Bridge.ProverAsm.Statement.RawVec
public import Bridge.ProverX64V3Clmul.Code.Ntt.TransposeLaneMajorClosure0Closure0
public import ProverX64V3Clmul.Runtime.Register

/-!
# `transpose_lane_major`'s task on x86-64

`stage::transpose_lane_major(out, msg, n_lanes, row_words, log_rows)` (`crates/prover/pcs/src/ntt/
stage.rs`) writes the codeword's padded rows from a lane-major message: `rows = 2^log_rows` rows of
`row_words` words, the first `pad = row_words - n_lanes` words of a row zero and word `lane ≥ pad` of
row `r` the message's word `(row_words - 1 - lane) · rows + r`. It runs by `parallel::chunks_mut`
over tiles of `tile_rows` rows (`chunk = tile_rows · row_words` words), each built in the thread's
scratch (`with_scratch`, the thread-local `SCRATCH`, `ScratchAt`) and copied out whole: by `memcpy`,
or for a large output (`stream`) by non-temporal stores between two `memcpy`s.

The pool runs a range of tiles `[lo, hi)` by calling `for_each`'s closure (ingested as
`ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0.code`) with RDI the address of a word holding
the address of `for_each_chunks_mut`'s closure, RSI `lo` and RDX `hi`. That closure is two words: the
address of a word holding the address of the tile closure's captures, and the address of the
`chunks_mut` view (the output's address, the chunk, the output's length). The captures are seven
words: the addresses of `tile_rows`, `row_words` and `pad`, the message's address and length, the
addresses of `rows` and of `stream` (a byte). Per tile the closure takes `SCRATCH` by
`__tls_get_addr` (on the thread's first use, `register`s its destructor, `register_spec`), borrows it,
grows its lines to the tile (`do_reserve_and_handle`, `ReserveSpecFor`, then `memset` and two zero
stores), fills the tile lane by lane, copies it out, and releases the borrow.

`TlmPre` states what the caller (`transpose_lane_major`, through the pool's dispatch) must show; these
are its obligations, not assumptions of `transform`'s statement:

- the geometry of `transpose_lane_major`'s asserts and of `chunks_mut`: `0 < n_lanes ≤ row_words`
  (`pad < row_words`), `0 < tile_rows`, `rows` a multiple of `tile_rows`, `chunk = tile_rows ·
  row_words`, the output `row_words · rows` words and the message `n_lanes · rows`;
- the tiles `[lo, hi)` among the `rows / tile_rows` the job has;
- the closure's words and the captures in memory (`TCaptureAt`), not wrapping around;
- the output and the message mapped, not wrapping around;
- the runtime's state with the closure's stack (`RtPre`: `tlmStack S` bytes, `S` for the callees, 56
  more for `register`'s frame), the workers' scratches (`TlsScratch`), worker `0`'s (the
  dispatcher's, `tb`) at `SCRATCH`'s `@DTPOFF` `off`, and the `tls_index` of `SCRATCH@TLSLD` (module
  id, then a zero offset: a local-dynamic access) mapped;
- the output, the message, the closure's words and captures, the `tls_index`, the stack and the
  workers' scratches pairwise apart where one is written, none of them the runtime's or a byte of
  its GOT slots (worker `0`'s scratch, which the closure grows by `do_reserve_and_handle`, included),
  and every worker's scratch off the stack;
- `__cxa_thread_atexit_impl`'s address not null, as in the pinned link (`register` tail-calls it then);
- the direction flag clear, as the callees take it.

`TlmPost`: each tile of `[lo, hi)` in the output (`tileBytes`); memory as it was but there, on the
stack below RSP, in worker `0`'s scratch, in the runtime's memory and what was unmapped; the runtime
and the scratches after the call as the pool's `RtStep` has them, worker `0`'s holding some lines,
and no block newly live but the lines (`NewLiveIn` with no `extra`, as the pool's `KeepsLiveJob`);
the callee-saved registers and the direction flag kept. This is a package contract (untrusted).

`TlmCallees` lists the contracts the closure calls: `memcpy`, `memset`, `__tls_get_addr` on the
thread's block `tb` and its procedure linkage table entry, `register` (`Runtime.Register`'s, proved
from `__cxa_thread_atexit_impl`'s), and `pcs`'s `do_reserve_and_handle` on `Vec<Line>` (64-byte
elements aligned to 64, `ReserveSpecFor`), each with `S` bytes of stack.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.RawVec

@[expose] public section

/-- The closure's label in the pinned prover. -/
abbrev tlmLabel : Label := TransposeLaneMajorClosure0Closure0.entryLabel

/-- `with_scratch`'s thread-local `SCRATCH` (the statement's `scratchLabel`). -/
abbrev scratchSym : Label := scratchLabel

/-- `do_reserve_and_handle`'s copy in `pcs`, which takes the element's alignment and size in RCX and R8. -/
def pcsReserveSym : Label :=
  "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handle" ++
    "NtNtBa_5alloc6GlobalECs1Q7I9Pn6ABD_14pcs_x86v3clmul"

/-- The closure's own stack: six pushes, `120` bytes, the return address of a call. -/
abbrev tlmFrame : Nat := 176

/-- The stack the closure uses, with `S` bytes for its callees and `register`'s 56. -/
abbrev tlmStack (S : Nat) : Nat := tlmFrame + 56 + S

/-- What the closure reaches, by address, and the values there. -/
structure TCapture where
  /-- The closure's address (the word at RDI). -/
  cl : BitVec 64
  /-- The address of the word holding the captures' address, and the captures' address. -/
  fp : BitVec 64
  cap : BitVec 64
  /-- `chunks_mut`'s view: the output's address, the chunk, the output's length (words). -/
  view : BitVec 64
  out : BitVec 64
  chunk : Nat
  outLen : Nat
  /-- The addresses of `tile_rows`, `row_words`, `pad`, `rows`, `stream`. -/
  pTileRows : BitVec 64
  pRowWords : BitVec 64
  pPad : BitVec 64
  pRows : BitVec 64
  pStream : BitVec 64
  /-- The message's address and length (words). -/
  msg : BitVec 64
  msgLen : Nat
  tileRows : Nat
  rowWords : Nat
  pad : Nat
  rows : Nat
  stream : Bool

namespace TCapture

variable (c : TCapture)

/-- The tiles: `rows / tile_rows`. -/
def tiles : Nat := c.rows / c.tileRows

/-- Word `i` of tile `t`'s source in the message: none for a padding word (`lane < pad`), else lane
`lane`'s word of row `t · tile_rows + i / row_words`. -/
def srcIdx (t i : Nat) : Option Nat :=
  let lane := i % c.rowWords
  if lane < c.pad then none else some ((c.rowWords - 1 - lane) * c.rows + t * c.tileRows + i / c.rowWords)

/-- Word `i` of tile `t`, as bytes, from the message in `d`. -/
def tileBytes (d : DataMem) (t i : Nat) : List UInt8 :=
  match c.srcIdx t i with
  | none => List.replicate 8 0
  | some j => bytesOf d (c.msg + BitVec.ofNat 64 (8 * j)) 8

/-- The output's word `i` of tile `t`. -/
def outAddr (t i : Nat) : BitVec 64 := c.out + BitVec.ofNat 64 (8 * (t * c.chunk + i))

/-- The words the closure reads besides the message: the word at `a`, the closure, the captures' word,
the view, the captures, and the five values. -/
def reads (a : BitVec 64) : List (BitVec 64 × Nat) :=
  [(a, 8), (c.cl, 16), (c.fp, 8), (c.view, 24), (c.cap, 56), (c.pTileRows, 8), (c.pRowWords, 8),
    (c.pPad, 8), (c.pRows, 8), (c.pStream, 1)]

/-- The geometry of `transpose_lane_major` and `chunks_mut`. -/
def Geometry : Prop :=
  c.pad < c.rowWords ∧ 0 < c.tileRows ∧ c.rows % c.tileRows = 0 ∧ c.chunk = c.tileRows * c.rowWords ∧
    c.outLen = c.rowWords * c.rows ∧ c.msgLen = (c.rowWords - c.pad) * c.rows

end TCapture

/-- **The closure in memory**: its address at `a`, its two words, the captures' word, the view's
three words, the seven captures, the values (`stream` a byte, `0` or `1`), each below `2^64`. -/
def TCaptureAt (d : DataMem) (a : BitVec 64) (c : TCapture) : Prop :=
  KeccakF.WordAt d a c.cl ∧ KeccakF.WordAt d c.cl c.fp ∧ KeccakF.WordAt d (c.cl + 8#64) c.view ∧
    KeccakF.WordAt d c.fp c.cap ∧
    KeccakF.WordAt d c.view c.out ∧ KeccakF.WordAt d (c.view + 8#64) (BitVec.ofNat 64 c.chunk) ∧
    KeccakF.WordAt d (c.view + 16#64) (BitVec.ofNat 64 c.outLen) ∧
    KeccakF.WordAt d c.cap c.pTileRows ∧ KeccakF.WordAt d (c.cap + 8#64) c.pRowWords ∧
    KeccakF.WordAt d (c.cap + 16#64) c.pPad ∧ KeccakF.WordAt d (c.cap + 24#64) c.msg ∧
    KeccakF.WordAt d (c.cap + 32#64) (BitVec.ofNat 64 c.msgLen) ∧ KeccakF.WordAt d (c.cap + 40#64) c.pRows ∧
    KeccakF.WordAt d (c.cap + 48#64) c.pStream ∧
    KeccakF.WordAt d c.pTileRows (BitVec.ofNat 64 c.tileRows) ∧
    KeccakF.WordAt d c.pRowWords (BitVec.ofNat 64 c.rowWords) ∧ KeccakF.WordAt d c.pPad (BitVec.ofNat 64 c.pad) ∧
    KeccakF.WordAt d c.pRows (BitVec.ofNat 64 c.rows) ∧ d.get? c.pStream = some (if c.stream then 1 else 0) ∧
    c.chunk < 2 ^ 64 ∧ c.outLen < 2 ^ 64 ∧ c.msgLen < 2 ^ 64 ∧ c.tileRows < 2 ^ 64 ∧ c.rowWords < 2 ^ 64 ∧
    c.pad < 2 ^ 64 ∧ c.rows < 2 ^ 64 ∧ ∀ r ∈ c.reads a, NoWrap r.1 r.2

/-- The `tls_index` of `SCRATCH@TLSLD`. -/
def tlsIndex [Kraken.Labels] : BitVec 64 := (Kraken.label! (scratchSym ++ "@TLSLD")).toBitVec

/-- **The thread-local access**: the `tls_index` of `SCRATCH@TLSLD` mapped, not wrapping around, its
offset `0` (a local-dynamic access: the block's base, then `SCRATCH@DTPOFF`); `off` is
`SCRATCH@DTPOFF`. -/
def TlsAt [Kraken.Labels] (d : DataMem) (off : Nat) : Prop :=
  Mapped d tlsIndex 16 ∧ NoWrap tlsIndex 16 ∧ WordAt d (tlsIndex + 8#64) 8 0 ∧
    BitVec.ofNat 64 off = (Kraken.label! (scratchSym ++ "@DTPOFF")).toBitVec

/-- The regions the closure reads and writes but the stack and the scratches: the output, the message,
the closure's words and captures, the `tls_index`. -/
def tlmRegions [Kraken.Labels] (c : TCapture) (a : BitVec 64) : List (BitVec 64 × Nat) :=
  (c.out, 8 * c.outLen) :: (c.msg, 8 * c.msgLen) :: (tlsIndex, 16) :: c.reads a

/-- **The closure's entry**, with `S` bytes of stack for its callees, the runtime at `σ`, `T` workers'
scratches at `tbs` holding `lines`, `SCRATCH` at `@DTPOFF` `off`: the direction flag clear; the
runtime's precondition for `tlmStack S` bytes; the scratches (`TlsScratch`), worker `0`'s the
thread's (`tbs 0`); the `tls_index`; the closure at RDI; the geometry; the tiles `[lo, hi)` in RSI and
RDX, the job's; the output and the message mapped; the regions not wrapping, the output apart from
the others, and every region apart from the stack, the scratches, the runtime's memory and its GOT
slots; every worker's scratch apart from the stack (the closure's frame and its callees' stacks
must not write another worker's), worker `0`'s apart from the GOT slots; `__cxa_thread_atexit_impl`
not null; the output word-aligned, as a `&mut [u64]` is. The stream copy out (directives `299`–`341`)
needs the alignment: it copies the tile's bytes to the output's next 64-byte boundary, the 64-byte
blocks, then the rest masked by `56`, so with the output off by `4` modulo `8` the tile's last 4 bytes
would not be written. -/
def TlmPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64)
    (off : Nat) (lines : Nat → BitVec 64 × Nat) (c : TCapture) (m : MachineData) : Prop :=
  let n := tlmStack S; let lo := (reg m .rsi).toNat; let hi := (reg m .rdx).toNat
  let rs := tlmRegions c (reg m .rdi)
  m.df = false ∧ RtPre rt n σ m ∧ 0 < T ∧ TlsScratch σ T tbs off lines m.dmem ∧ TlsAt m.dmem off ∧
    TCaptureAt m.dmem (reg m .rdi) c ∧ c.Geometry ∧ (lo < hi → hi ≤ c.tiles) ∧
    Mapped m.dmem c.out (8 * c.outLen) ∧ Mapped m.dmem c.msg (8 * c.msgLen) ∧
    (∀ r ∈ rs, NoWrap r.1 r.2) ∧ (∀ r ∈ rs.tail, Apart c.out (8 * c.outLen) r.1 r.2) ∧
    (∀ r ∈ rs, ∀ p, InRange r.1 r.2 p →
      ¬ scratchRet m n p ∧ ¬ σ.own p ∧ GotApart p 1 ∧
        ∀ i < T, ¬ InScratch (scratchCell (tbs i) off) (lines i) p) ∧
    (∀ i < T, ∀ p, InScratch (scratchCell (tbs i) off) (lines i) p → ¬ scratchRet m n p) ∧
    (∀ p, InScratch (scratchCell (tbs 0) off) (lines 0) p → GotApart p 1) ∧
    (Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0 ∧ c.out.toNat % 8 = 0

/-- **The closure's return**: each tile of `[lo, hi)` in the output; memory the same but there, on the
stack below RSP, in worker `0`'s scratch, the runtime's memory and what was unmapped; the runtime and
the scratches as the pool's `RtStep` has them, every worker's lines but worker `0`'s kept, and each
block live after the call that was not live before it or was a scratch line before it a scratch line
after it (`NewLiveIn` with no `extra`: the closure keeps no block it allocates but worker `0`'s lines);
the callee-saved registers and the direction flag kept. This is `TlmPost` without the hole: the closure's walk
proves it (`tlm_main`). -/
def TlmPost0 [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64)
    (off : Nat) (lines : Nat → BitVec 64 × Nat) (c : TCapture) (m m' : MachineData) : Prop :=
  let n := tlmStack S; let lo := (reg m .rsi).toNat; let hi := (reg m .rdx).toNat
  (∀ t, lo ≤ t → t < hi → ∀ i < c.chunk, BytesAt m'.dmem (c.outAddr t i) (c.tileBytes m.dmem t i)) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ (∃ t, lo ≤ t ∧ t < hi ∧ InRange (c.outAddr t 0) (8 * c.chunk) p) ∨
      InRange (stackBelow m n) n p ∨ InScratch (scratchCell (tbs 0) off) (lines 0) p ∨ σ.own p ∨
      (m.dmem.get? p).isNone) ∧
    (∃ σ' l0, RtStep rt T tbs off σ lines σ' (Function.update lines 0 l0) m m' ∧
      NewLiveIn σ σ' T lines (Function.update lines 0 l0) []) ∧
    Saved m m' ∧ m'.df = m.df

/-- **The closure's return** (`TlmPost0`), the hole left alone (`HoleKept`). -/
def TlmPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64)
    (off : Nat) (lines : Nat → BitVec 64 × Nat) (c : TCapture) (m m' : MachineData) : Prop :=
  let n := tlmStack S; let lo := (reg m .rsi).toNat; let hi := (reg m .rdx).toNat
  (∀ t, lo ≤ t → t < hi → ∀ i < c.chunk, BytesAt m'.dmem (c.outAddr t i) (c.tileBytes m.dmem t i)) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ (∃ t, lo ≤ t ∧ t < hi ∧ InRange (c.outAddr t 0) (8 * c.chunk) p) ∨
      InRange (stackBelow m n) n p ∨ InScratch (scratchCell (tbs 0) off) (lines 0) p ∨ σ.own p ∨
      (m.dmem.get? p).isNone) ∧
    (∃ σ' l0, RtStep rt T tbs off σ lines σ' (Function.update lines 0 l0) m m' ∧
      NewLiveIn σ σ' T lines (Function.update lines 0 l0) []) ∧
    HoleKept m m' ∧ Saved m m' ∧ m'.df = m.df

/-- The contracts the closure calls, each with `S` bytes of stack: `memcpy`, `memset`,
`__tls_get_addr` on the thread's block `tb` and its PLT entry, `register`, and `pcs`'s
`do_reserve_and_handle` on `Vec<Line>`. -/
def TlmCallees [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  MemcpySpec S ∧ MemsetSpec S ∧ TlsGetAddrSpec rt S tb ∧ PltJmp "__tls_get_addr" ∧
    Runtime.Register.RegisterSpec rt S ∧ ReserveSpecFor pcsReserveSym lineBytes lineBytes true rt S

/-- **The closure's contract**, with `S` bytes of stack for its callees, on the dispatcher's block of
thread-local storage `tb` (worker `0`'s), `SCRATCH` at `@DTPOFF` `off`. -/
def TlmSpec [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  ∀ σ T tbs lines c, tbs 0 = tb → SpecOrStop (Kraken.label! tlmLabel) (TlmPre rt S σ T tbs off lines c)
    (TlmPost rt S σ T tbs off lines c)

end

end ProverX64V3Clmul.Ntt.Transpose
