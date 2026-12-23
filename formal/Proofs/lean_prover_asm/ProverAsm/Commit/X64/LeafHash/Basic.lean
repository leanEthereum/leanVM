module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Got
public import Bridge.ProverAsm.Statement.Keccak.Contracts
public import ProverAsm.Commit.X64.Mem
public import ProverAsm.Keccak.X64.HashManyIn

/-!
# `LeafHasher::hash` of the x86v3clmul tier: the frame, the entry and the facts

`<pcs::merkle::LeafHasher>::hash(self, rows, out)` (`leafHashSym`, RDI the hasher, RSI and RDX the
rows, RCX and R8 the digests): six pushes, a 16584-byte frame (probed page by page), the tag of the
hasher read, then for `Direct` one call of `hash_many_from_state_uninit` on the rows in place, for
`Staged` the staging tile zeroed (`memset`) and per tile the rows' tails copied into it (`memcpy`)
and hashed (`hash_many_from_state_uninit`).

The cuts (`Elf.X64.Sym.Cfg`, `At2`): the frame is region 0, `fsz` (16640) bytes below the entry's
RSP and the return address (RSP is 8 into it after the prologue, the callees' return slot below
it); the hasher's 224 bytes at RDI are region 1 (read-only), the GOT slots of `memset` and `memcpy`
regions 2 and 3 (read-only label regions, `Cut2.entry` with `gotLabs`).

The outer memory (`Out`) is the stack below the frame, where the callees' stacks are, and the
digests' bytes, which only `hash_many_from_state_uninit` writes. `Fr` is what the run has done to
memory so far: changed nothing but the stack and the digests.

What the run accesses (`LeafHashSpecIn`): it writes its stack and return address and the digests
(`leafHashWr`); it reads them, the hasher, the rows, the tables and the GOT slots of `memset` and
`memcpy` (`leafHashRd`). `Run c tr` is a step relation `tr` the proof runs under: each instruction
within them, and the callees' contracts as `SpecR tr`, each called within them. `step1` with the
callees' `Spec`s is one (`LeafHashSpec`), `step0In` with `HashManySpecIn` another.
-/

namespace ProverAsm.Commit.X64.LeafHash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Keccak

@[expose] public section

/-! ## The cuts -/

/-- The frame: the six pushes, the 16584-byte frame and the callees' return slot below it. -/
abbrev fsz : Nat := 16640

/-- The GOT slots the function calls through. -/
abbrev syms : List Label := ["memset", "memcpy"]

/-- The entry: the frame, the hasher at RDI (read-only), the GOT slots; the call of
`hash_many_from_state_uninit` in the `Direct` arm returns to directive 44. -/
def entry : Cut2 :=
  Cut2.entry fsz [(Reg64.rdi.idx, 224)] (gotLabs syms) (gotWords 1 syms) 44 (1 :: gotRo 1 2)

/-- The panics' labels: walk cuts, each reached only when the precondition is false. -/
abbrev panics : List Nat := [289, 294, 299, 304, 307]

/-- The words of the frame a cut knows: the return address and the six pushed registers. -/
def frameWords : List Write :=
  [⟨0, 16640, 8, .var 16⟩, ⟨0, 16632, 8, .var 7⟩, ⟨0, 16624, 8, .var 15⟩, ⟨0, 16616, 8, .var 14⟩,
    ⟨0, 16608, 8, .var 13⟩, ⟨0, 16600, 8, .var 12⟩, ⟨0, 16592, 8, .var 1⟩]

/-- After `hash_many_from_state_uninit` in the `Direct` arm: the frame only. -/
def afterDirect : Cut2 where
  i := 44
  rs := [(17, fsz + 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := frameWords
  dirty := [(0, 0, fsz)]

/-! ### The `Staged` arm -/

/-- The `Staged` arm's ghosts: `image` (48) and `row_bytes` (49), the hasher's words. -/
def σImg : List (Nat × Sym) := [(48, .load 1 16 8), (49, .load 1 8 8)]

/-- The words every cut of the `Staged` arm knows: the frame's, `row_bytes` (ghost 49) and `rows`
saved at `8(%rsp)` and `16(%rsp)`, the GOT slots. -/
def stagedWords : List Write :=
  frameWords ++ [⟨0, 16, 8, .var 49⟩, ⟨0, 24, 8, .var 4⟩] ++ gotWords 1 syms

/-- After the `div` of `per_tile`: RAX `per_tile` (ghost 40), RCX `image`; the call of `memset`
returns to directive 57. -/
def afterDiv : Cut2 where
  i := 33
  rs := entry.rs
  regs := [(.rsp, .ptr 0 8), (.rax, .var 40), (.rcx, .var 48), (.rbx, .var 3),
    (.rbp, .ptr 1 0), (.r14, .var 8), (.r15, .var 2)]
  words := stagedWords
  ret := 57
  ro := entry.ro
  labels := entry.labels
  dirty := [(0, 0, fsz)]

/-- The digests per tile, as the code computes it from `per_tile` (ghost 40) and `image`. -/
def ptSym : Sym :=
  .ite (.not (.cmp .ult .W64 (.var 48) (.lit 4097))) (.un .trunc .W32 (.var 40))
    (.bin .and .W32 (.un .trunc .W32 (.var 40)) (.lit 32764))

/-- After `memset` of the tile: R12 `per_tile`, R13 the digests per tile (ghost 50, `ptSym`),
`image` saved at `(%rsp)`. -/
def afterMemset : Cut2 where
  i := 57
  rs := entry.rs
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 3), (.rbp, .ptr 1 0), (.r12, .un .trunc .W32 (.var 40)),
    (.r13, .var 50), (.r14, .var 8), (.r15, .var 2)]
  words := ⟨0, 8, 8, .var 48⟩ :: stagedWords
  ro := entry.ro
  labels := entry.labels
  dirty := [(0, 0, fsz)]

/-- `div`'s results in RAX and RDX: ghosts `i` and `j`, the flags unknown (`step_div`). -/
def dvS (S : SState) (i j : Nat) : SState :=
  ((S.setReg .rax (some (.var i))).setReg .rdx (some (.var j))).setFlags unknownFlags

/-- `kept`, `min image row_bytes`: the bytes of a row a slot holds. -/
def keptSym : Sym := .ite (.cmp .ult .W64 (.var 48) (.var 49)) (.var 48) (.var 49)

/-- The rows' bytes per tile, `pt * row_bytes`. -/
def cbSym : Sym := .bin .mul .W64 (.var 50) (.var 49)

/-- The tiles: the lesser of the tiles of rows (ghosts 44 and 45, rounded up) and the tiles of
digests (ghost 56). -/
def ntSym : Sym :=
  let a : Sym := .bin .sub .W64 (.bin .sub .W64 (.var 44) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.var 45) (.lit 1)) (.lit 1) (.lit 0))
  .ite (.not (.cmp .ult .W64 a (.var 56))) (.var 56) a

/-- The digests of tile `t`: `min (count - t * pt) pt`. -/
def nrSym (t : Sym) : Sym :=
  let d : Sym := .bin .sub .W64 (.var 8) (.bin .mul .W64 t (.var 50))
  .ite (.cmp .ult .W64 (.var 50) d) (.var 50) d

/-- The first row's tail of tile `0`: `rows + row_bytes - kept`. -/
def s0Sym : Sym := .bin .add .W64 (.var 4) (.bin .sub .W64 (.var 49) keptSym)

/-- The second row's tail of tile `0`. -/
def s1Sym : Sym := .bin .sub .W64 (.bin .add .W64 (.var 4) (.bin .mul .W64 (.var 49) (.lit 2))) keptSym

/-- The first digest of tile `t` (ghost 53). -/
def r8Sym : Sym := .bin .mul .W64 (.var 53) (.var 50)

/-- After the rows' `div`: RAX and RDX its results (ghosts 44, 45), RCX the tiles of digests
(ghost 56), RDI the rows' bytes per tile. -/
def cutY : Cut2 where
  i := 106
  rs := entry.rs
  regs := [(.rsp, .ptr 0 8), (.rax, .var 44), (.rcx, .var 56), (.rdx, .var 45), (.rbx, .var 3),
    (.rbp, .ptr 1 0), (.rsi, .var 50), (.rdi, cbSym), (.r12, .un .trunc .W32 (.var 40)),
    (.r13, .var 50), (.r14, .var 8), (.r15, .var 2)]
  words := ⟨0, 8, 8, .var 48⟩ :: ⟨0, 32, 8, cbSym⟩ :: ⟨0, 168, 8, .un .trunc .W32 (.var 40)⟩ ::
    stagedWords
  ro := entry.ro
  labels := entry.labels
  dirty := [(0, 0, fsz)]

/-- The words of the loop: what the code saved below `200(%rsp)` before it, the frame's, the GOT
slots'. -/
def loopWords : List Write :=
  [⟨0, 8, 8, .var 48⟩, ⟨0, 32, 8, cbSym⟩, ⟨0, 56, 8, .bin .sub .W64 (.ptr 0 208) (.var 51)⟩,
    ⟨0, 64, 8, .ptr 1 24⟩, ⟨0, 72, 8, .var 2⟩, ⟨0, 80, 8, .var 8⟩, ⟨0, 88, 8, .var 51⟩,
    ⟨0, 96, 8, .bin .add .W64 (.lit 200)
      (.bin .add .W64 (.ptr 0 8) (.bin .sub .W64 (.var 48) (.var 51)))⟩,
    ⟨0, 104, 8, .bin .add .W64 (.var 4) (.bin .sub .W64 (.var 49) (.var 51))⟩,
    ⟨0, 136, 8, .bin .add .W64 (.var 48) (.var 48)⟩, ⟨0, 144, 8, .var 50⟩, ⟨0, 152, 8, .var 3⟩,
    ⟨0, 160, 8, .var 52⟩, ⟨0, 168, 8, .un .trunc .W32 (.var 40)⟩,
    ⟨0, 192, 8, .bin .add .W64 (.var 49) (.var 49)⟩, ⟨0, 16, 8, .var 49⟩] ++
    frameWords ++ gotWords 1 syms

/-- **The outer loop's head**: tile `t` (ghost 53), its rows' first tails (ghosts 54, 55). -/
def cutL : Cut2 where
  i := 152
  rs := entry.rs
  regs := [(.rsp, .ptr 0 8), (.rcx, cbSym), (.rdx, .var 53), (.rbx, .var 3), (.rbp, .ptr 1 24),
    (.rsi, .var 50), (.rdi, .label "memcpy"), (.r10, .bin .add .W64 (.var 48) (.var 48)),
    (.r11, .var 54), (.r12, .var 55), (.r13, .var 51), (.r14, .var 8), (.r15, .var 2)]
  words := loopWords
  ro := entry.ro
  labels := entry.labels
  dirty := [(0, 0, fsz)]

/-- The words of tile `t`: `t * pt * row_bytes` and `t`. -/
def xWords : List Write :=
  loopWords ++ [⟨0, 176, 8, .bin .mul .W64 (.var 53) cbSym⟩, ⟨0, 184, 8, .var 53⟩]

/-- After the `div` of the tile's rows: RSI their count (ghost 58), R9 the tile's digests
(ghost 62). -/
def cutX : Cut2 where
  i := 180
  rs := entry.rs
  regs := [(.rsp, .ptr 0 8), (.rsi, .var 58), (.rbp, .ptr 1 24), (.rdi, .label "memcpy"),
    (.r8, r8Sym), (.r9, .var 62), (.r10, .bin .add .W64 (.var 48) (.var 48)),
    (.r11, .var 54), (.r12, .var 55), (.r13, .var 51), (.r14, .var 8), (.r15, .var 2)]
  words := xWords
  ret := 249
  ro := entry.ro
  labels := entry.labels
  dirty := [(0, 0, fsz)]

/-- The tile's words once its copies start: the first row's tail, the rows' count. -/
def rWords : List Write := ⟨0, 24, 8, .var 54⟩ :: ⟨0, 40, 8, .var 58⟩ :: xWords

/-- The inner loop's words: the second row's tail, the slots in pairs (ghost 64), the slots
(ghost 63), R8 and R9. -/
def iWords : List Write := ⟨0, 48, 8, .var 55⟩ :: ⟨0, 200, 8, .var 64⟩ :: ⟨0, 112, 8, .var 63⟩ ::
  ⟨0, 128, 8, r8Sym⟩ :: ⟨0, 120, 8, .var 62⟩ :: rWords

/-- **The inner loop's head**: slot `2j` (RBX, ghost 61), its destination less `image` (RBP,
ghost 59), its row's offset (R15, ghost 60). -/
def cutI : Cut2 where
  i := 207
  rs := entry.rs
  regs := [(.rsp, .ptr 0 8), (.rdx, .var 48), (.rbx, .var 61), (.rbp, .var 59), (.r11, .var 54),
    (.r12, .bin .add .W64 (.var 48) (.var 48)), (.r13, .var 51), (.r14, .label "memcpy"),
    (.r15, .var 60)]
  words := iWords
  ret := 212
  ro := entry.ro
  labels := entry.labels
  dirty := [(0, 0, fsz)]

/-- After the copy of slot `2j`. -/
def cutM1 : Cut2 where
  i := 212
  rs := entry.rs
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 61), (.rbp, .var 59),
    (.r12, .bin .add .W64 (.var 48) (.var 48)), (.r13, .var 51), (.r14, .label "memcpy"),
    (.r15, .var 60)]
  words := iWords
  ret := 219
  ro := entry.ro
  labels := entry.labels
  dirty := [(0, 0, fsz)]

/-- After the copy of slot `2j + 1`. -/
def cutM2 : Cut2 where
  i := 219
  rs := entry.rs
  regs := [(.rsp, .ptr 0 8), (.rbx, .bin .add .W64 (.lit 2) (.var 61)),
    (.rbp, .bin .add .W64 (.bin .add .W64 (.var 48) (.var 48)) (.var 59)),
    (.r12, .bin .add .W64 (.var 48) (.var 48)), (.r13, .var 51), (.r14, .label "memcpy"),
    (.r15, .var 60)]
  words := iWords
  ret := 249
  ro := entry.ro
  labels := entry.labels
  dirty := [(0, 0, fsz)]

/-- After the copy of the last slot, of an odd count. -/
def cutR : Cut2 where
  i := 249
  rs := entry.rs
  regs := [(.rsp, .ptr 0 8), (.rbx, r8Sym), (.rbp, .var 8), (.r12, .var 55), (.r13, .ptr 1 24),
    (.r14, .var 2), (.r15, .var 62)]
  words := rWords
  ro := entry.ro
  labels := entry.labels
  dirty := [(0, 0, fsz)]

/-- **The tile's slots filled**: the call of `hash_many_from_state_uninit` returns to 269. -/
def cutC : Cut2 where
  i := 257
  rs := entry.rs
  regs := [(.rsp, .ptr 0 8), (.rsi, .var 58), (.rdx, .var 48), (.r8, r8Sym), (.r9, .var 62),
    (.rbp, .ptr 1 24), (.r12, .var 55), (.r13, .var 51), (.r14, .var 8), (.r15, .var 2)]
  words := rWords
  ret := 269
  ro := entry.ro
  labels := entry.labels
  dirty := [(0, 0, fsz)]

/-- After the tile's digests. -/
def cutH : Cut2 where
  i := 269
  rs := entry.rs
  regs := [(.rsp, .ptr 0 8), (.rbx, .bin .add .W64 (.var 53) (.lit 1)), (.rbp, .ptr 1 24),
    (.r12, .var 55), (.r13, .var 51), (.r14, .var 8), (.r15, .var 2)]
  words := rWords
  ro := entry.ro
  labels := entry.labels
  dirty := [(0, 0, fsz)]

/-- What `memcpy` may write: the tile. -/
abbrev tileLim : List (Nat × Nat × Nat) := [(0, 208, 208 + 16384)]

/-- What a walk of the loop writes: the words below the tile. -/
abbrev wLim : List (Nat × Nat × Nat) := [(0, 0, 208)]

/-! ## The call -/

/-- A call of `LeafHasher::hash`: the scratch stack of `memset` and `memcpy`, the entry state. -/
structure Call where
  S : Nat
  m0 : MachineData

namespace Call

variable (c : Call)

/-- The stack. -/
abbrev n : Nat := leafHashStack c.S
/-- The hasher. -/
abbrev h : BitVec 64 := reg c.m0 .rdi
/-- The rows. -/
abbrev rows : BitVec 64 := reg c.m0 .rsi
/-- The rows' byte count. -/
abbrev rowsLen : Nat := (reg c.m0 .rdx).toNat
/-- The digests. -/
abbrev out : BitVec 64 := reg c.m0 .rcx
/-- The digests' count. -/
abbrev count : Nat := (reg c.m0 .r8).toNat
/-- The hasher's tag, the word of its first 4 bytes. -/
abbrev tag : Nat := ProverAsm.Runtime.wordOf c.m0.dmem c.h 4
/-- The hasher's `row_bytes`, the word at 8. -/
abbrev rb : Nat := ProverAsm.Runtime.wordOf c.m0.dmem (c.h + 8#64) 8
/-- The hasher's `image` (`Staged`), the word at 16. -/
abbrev img : Nat := ProverAsm.Runtime.wordOf c.m0.dmem (c.h + 16#64) 8
/-- `per_tile`: the slots of `image` bytes in the tile. -/
abbrev perTile : Nat := stageTileBytes / c.img
/-- The digests per tile: `per_tile`, in whole batches of 4 when there are 4. -/
abbrev pt : Nat := if c.img < 4097 then c.perTile / 4 * 4 else c.perTile
/-- The rows' bytes per tile. -/
abbrev cb : Nat := c.pt * c.rb

/-- The quotients and remainders of the `div`s before the loop, ghosts 40 on: `per_tile`, the
tiles of digests, the tiles of rows; ghost 46 is zero. -/
def quots : List (BitVec 64) :=
  [stageTileBytes / c.img, stageTileBytes % c.img, c.count / c.pt, c.count % c.pt,
    c.rowsLen / c.cb, c.rowsLen % c.cb, 0].map (BitVec.ofNat 64)

/-- The outer memory: the stack below the frame, and the digests' bytes. -/
def Out (a : BitVec 64) : Prop :=
  InRange (stackOf c.m0 c.n) (c.n - fsz) a ∨ InRange c.out (32 * c.count) a

/-- What the run may have changed: the stack below the entry's RSP and the digests' bytes. -/
def Fr (d : MachineData) : Prop :=
  SameOutside c.m0.dmem d.dmem fun a => InRange c.out (32 * c.count) a ∨ InRange (stackOf c.m0 c.n) c.n a

end Call

/-- **What `LeafHasher::hash` writes**, entered at `m`: its `leafHashStack S` bytes of stack and the
return address, and the digests (RCX, `32 * R8` bytes). -/
def leafHashWr (S : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  scratchRet m (leafHashStack S) q ∨ InRange (reg m .rcx) (32 * (reg m .r8).toNat) q

/-- **What `LeafHasher::hash` reads**: what it writes, the hasher (RDI, 224 bytes), the rows (RSI,
RDX bytes), `hash_many_from_state_uninit`'s tables and the GOT slots of `memset` and `memcpy`. -/
def leafHashRd [Kraken.Labels] (S : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  leafHashWr S m q ∨ InRange (reg m .rdi) 224 q ∨ InRange (reg m .rsi) (reg m .rdx).toNat q ∨
    (∃ t ∈ tableRegions hashManyTables, InRange t.1 t.2 q) ∨ InRange (gotAddr "memset") 8 q ∨
    InRange (gotAddr "memcpy") 8 q

/-- What the call reads. -/
abbrev Call.Rd [Kraken.Labels] (c : Call) : BitVec 64 → Prop := leafHashRd c.S c.m0

/-- What the call writes. -/
abbrev Call.Wr (c : Call) : BitVec 64 → Prop := leafHashWr c.S c.m0

/-- **A step relation the run goes under**: each instruction within `c.Rd` and `c.Wr` is a step of
`tr` (`lift`), and the callees, called within them, meet their contracts under `tr`. -/
structure Run [Host] (c : Call) (tr : MachineState → (MachineState → Prop) → Prop) : Prop where
  lift : ∀ s P, step1Acc c.Rd c.Wr Host.exe s P → tr s P
  hm : SpecR tr (Kraken.label! hashManySym)
    (fun m ↦ HashManyPre c.S m ∧ (∀ q, ProverAsm.Keccak.X64.hashManyRd c.S m q → c.Rd q) ∧
      ∀ q, ProverAsm.Keccak.X64.hashManyWr c.S m q → c.Wr q) (HashManyPost c.S)
  mc : SpecR tr (Kraken.label! "memcpy")
    (fun m ↦ MemcpyPre m ∧ StackOk m c.S ∧ m.df = false ∧
      (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q ∨ scratchRet m c.S q → c.Rd q) ∧
      ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m c.S q → c.Wr q)
    (fun m m' ↦ UpToScratch c.S MemcpyPost m m' ∧ m'.df = false)
  ms : SpecR tr (Kraken.label! "memset")
    (fun m ↦ MemsetPre m ∧ StackOk m c.S ∧ m.df = false ∧ (∀ q, scratchRet m c.S q → c.Rd q) ∧
      ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m c.S q → c.Wr q)
    (fun m m' ↦ UpToScratch c.S MemsetPost m m' ∧ m'.df = false)

/-- No heap part of the frame: the digests are outer memory. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- **The precondition's facts**, by name. -/
structure Pre [Kraken.Labels] (c : Call) : Prop where
  df : c.m0.df = false
  stack : StackOk c.m0 c.n
  tables : TablesAt c.m0 c.n hashManyTables
  hasher : ∃ staged rowBytes image, LeafHasherAt c.m0.dmem c.h staged rowBytes image ∧
    (staged → 0 < image ∧ image ≤ stageTileBytes ∧ 0 < rowBytes ∧ stageTileBytes * rowBytes < 2 ^ 64) ∧
    c.rowsLen = c.count * rowBytes
  rowsLt : c.rowsLen < 2 ^ 63
  outLt : 32 * c.count < 2 ^ 63
  bufH : BufAt c.m0 c.n c.h 224
  bufRows : BufAt c.m0 c.n c.rows c.rowsLen
  bufOut : BufAt c.m0 c.n c.out (32 * c.count)
  apOH : Apart c.out (32 * c.count) c.h 224
  apOR : Apart c.out (32 * c.count) c.rows c.rowsLen
  apOT : ApartTables c.out (32 * c.count) hashManyTables
  got : GotAt c.m0 c.n [(c.out, 32 * c.count)] syms

end

public section

theorem Pre.of [Kraken.Labels] {S : Nat} {m0 : MachineData} (h : LeafHashPre S m0) :
    Pre ⟨S, m0⟩ :=
  let ⟨df, stack, tables, hasher, rowsLt, outLt, bufH, bufRows, bufOut, apOH, apOR, apOT, got⟩ := h
  ⟨df, stack, tables, hasher, rowsLt, outLt, bufH, bufRows, bufOut, apOH, apOR, apOT, got⟩

/-! ## Words -/

/-- A sum times a constant. -/
theorem sum_map_mul {α : Type} (h : α → Nat) (c : Nat) :
    ∀ l : List α, (l.map h).sum * c = (l.map fun x => h x * c).sum
  | [] => by simp
  | x :: l => by
    simp only [List.map_cons, List.sum_cons, Nat.add_mul, sum_map_mul h c l]

/-- `Nat.ofBytes` of `n` bytes is their little-endian sum. -/
theorem ofBytes_range (f : Nat → UInt8) : ∀ n,
    Nat.ofBytes ((List.range n).map f) = ((List.range n).map fun i => (f i).toNat * 256 ^ i).sum
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, List.map_map,
      List.sum_cons]
    show Nat.ofBytes ((List.range n).map (f ∘ Nat.succ)) * 256 + (f 0).toNat = _
    rw [ofBytes_range (f ∘ Nat.succ) n, Nat.pow_zero, Nat.mul_one, Nat.add_comm,
      Nat.add_left_cancel_iff, sum_map_mul]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, Nat.pow_succ, Nat.mul_assoc]

/-- The little-endian sum of `n` bytes is below `256 ^ n`. -/
theorem sum_bytes_lt (f : Nat → UInt8) : ∀ n,
    ((List.range n).map fun i => (f i).toNat * 256 ^ i).sum < 256 ^ n
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append]
    have ih := sum_bytes_lt f n
    have hf := (f n).toNat_lt
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.pow_succ]
    have : (f n).toNat * 256 ^ n ≤ 255 * 256 ^ n := Nat.mul_le_mul_right _ (by omega)
    omega

/-- **A word the environment loads** of `n ≤ 8` bytes: its value is their word (`wordOf`). -/
theorem load_toNat_wordOf [Kraken.Labels] (env : Env) (r off : Nat) {n : Nat} (hn : n ≤ 8) :
    (env.load r off n).toNat = ProverAsm.Runtime.wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) n := by
  unfold Env.load ProverAsm.Runtime.wordOf
  rw [ofBytes_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat, ofBytes_range]
  have hlt := sum_bytes_lt (fun i => (env.mem0.get? (env.base r + BitVec.ofNat 64 (off + i))).getD 0) n
  have h256 : 256 ^ n ≤ 2 ^ 64 := by
    calc 256 ^ n ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) hn
      _ = 2 ^ 64 := rfl
  rw [Nat.mod_eq_of_lt (by omega)]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [← addr_add]

/-- A word of `n ≤ 8` bytes in memory, as the environment loads it. -/
theorem load_of_wordAt [Kraken.Labels] {env : Env} {r off v n : Nat} (hn : n ≤ 8)
    (h : ProverAsm.Runtime.WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) n v) :
    env.load r off n = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  rw [load_toNat_wordOf _ _ _ hn, h.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  rw [← h.2, ← load_toNat_wordOf _ _ _ hn]
  exact BitVec.isLt _

/-- The word of `n ≤ 8` bytes is below `2 ^ 64`. -/
theorem wordOf_lt (d : DataMem) (a : BitVec 64) {n : Nat} (hn : n ≤ 8) :
    ProverAsm.Runtime.wordOf d a n < 2 ^ 64 := by
  unfold ProverAsm.Runtime.wordOf
  have h1 := sum_bytes_lt (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) n
  have h256 : 256 ^ n ≤ 2 ^ 64 := by
    calc 256 ^ n ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) hn
      _ = 2 ^ 64 := rfl
  omega

end

end ProverAsm.Commit.X64.LeafHash
