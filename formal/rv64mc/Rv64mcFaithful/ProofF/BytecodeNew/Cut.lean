/-
  Rv64mcFaithful.ProofF.BytecodeNew.Cut

  The interface of `<verifier::bytecode::Bytecode>::new`'s machine proof on the faithful image
  (`Rv64mc.GenF.Verifier.Bytecode.Bytecode.New`, 951 instructions at `0x8000ca30`): the cut points every package
  proves between, the representations of the result, the callees' contracts the pilot lacked, and the whole
  function's contract. `scratchpad/runP1/C-map.md` sections 2, 4 and 7 are the source; label `N` is the instruction
  at `0x8000ca30 + 4N`, the executor's pc `2N`. Throughout, `sp` is the function's own stack pointer (entry `sp`
  minus `0x130`), `res`, `base` the entry's `a0`, `a1`, `ws` the words, `bs = chunksW 16384 ws` the blocks.

  **Write sets.** `WrN env sp E`: the stack below the callee-saved area (`sp + 0xc8`), the allocator's static, the
  heap outside the blocks `E`. The callee-saved area is written by the prologue only (`Saved`). Every cut from the
  prologue on carries `FrameW (WrN env sp E) M0 M` from the memory `M0` at its region's entry; the frame slots it
  needs are stated (`Fr`, the loop's slots), since `WrN` contains them.

  **The heap.** Each cut names the allocator's state exactly, as a trace of the model (`Heap.BlockMembers.NewT`) from
  the region's entry list: `newHeadT`, `blocksTE` over the blocks done, and within a block `run` over a prefix of its
  trace by region (`membersOps_split`). The blocks in use are named explicitly (`AllocAt` over a list). A run stops
  only where the model's next allocation is `none`, so the whole function stops exactly where `newFullT` is `none`
  (`NewContractT`); under `Room`, `newFullT` succeeds (`NewFullTSpecStmt`), which gives `NewContract`.

  **The cuts** (map section 4): `VInv` (the validation loop, label 87), `VErr` (236), `VOk` (255), `OutHd` (the
  outer loop's head, 317), `BlkIn` (a block's entry, 327), `HdZ` (the idle sort passes, 398, no nonzero word), `ExZ`
  (498, idem), `GInv` (the grouping loop, 518), `GrpOut` (577), `ZeroOut` (594), `BlkOut` (759), `OutEnd` (804).
  `VInv`, `HdZ`, `ExZ` and `GInv` are internal to one package each and that package may refine them; `BlkIn`,
  `GrpOut`, `ZeroOut`, `BlkOut`, `OutHd`, `OutEnd`, `VErr`, `VOk` are between packages.

  **The callees** this function needs besides the pilot's (map section 7): `MemcpyGH`, `memcpy` from any readable
  source to the heap or the caller's stack (the pilot's `MemcpyH` asks both in the heap, 8-aligned, which the calls
  at labels 267, 273 and 810 are not), and `KeccakH`, `keccak_hash(out, data, n)`. Both were fuzzed against the image
  (`campaign/faithful/contract-fuzz/bytecode_new.py`, modes `memcpy_gen`, `keccak`).

  **The model side is proved** (`Rv64mc.Heap.BlockMembers.NewTSpec`): `groupOpsP_eq` (`GroupOpsPEqStmt`),
  `newFullT_spec` (`NewFullTSpecStmt`); no package needs them as hypotheses. `newContract_of_exact` derives the
  contract from its exact-stop form.

  **The contract** (`NewContract`): `ContractH` owning nothing, with the exact result two-sided (`NewPost`: the
  Model's `newRust`, `Err(BytecodeShape)` where it is `none`), the exact heap (`newFullT`), room `newP` and drift
  `newD`. The room is `outerBound k + newBound k + 16 blockLen k + 2144`, not the brief's `outerBound k + newBound k`:
  the sort loop's progress (`sortLoop_some`, through `newT_spec` and `blocksT_spec`) asks `16 blockLen k + 2144`
  more than the bound (`Budget.roomBound`'s surplus). The surplus is what the proof route's `sortLoop_some` needs;
  the fuzzer did not separate the two rooms (its Room bucket includes the surplus), so it does not show whether the
  code needs it. The contract carries it; `Budget.room_le_heap` budgets it at every `k ≤ 19`. The room is also
  at least the IV preimage's (`preimage k`), which `newBound` covers only for `k < 20` (`Budget.preimage_le`).

  ## Main definitions

  * `blk`, `baseAt`, `logLen`, `WrN`, `Saved`, `Fr`, `InputAt`, `LoopSlots`, `LoopSlots2`
  * `MemberAtH`, `ResultAt`, `ResAt`, `BlockAtH`, `BlocksAt`, `BytecodeAtH`
  * `VInv`, `VErr`, `VOk`, `OutHd`, `BlkIn`, `HdZ`, `ExZ`, `GInv`, `GrpOut`, `ZeroOut`, `BlkOut`, `OutEnd`
  * `ReadOk`, `DstOk`, `MemcpyGH`, `KeccakH`
  * `NewOut`, `NewPre`, `NewPost`, `newP`, `newD`, `NewContract`, `NewContractT`

  ## Main results

  * `AllocAt.perm`, `WrN.mono`, `InputAt.keep`, `Saved.keep`, `Fr.keep`, `MemberAtH.keep`, `ResultAt.keep`
  * `HoldsTH.mono_pre'`, `newFullT_some`: the model's trace succeeds under `Room` for `newP`
  * `newContract_of_exact`: `NewContractT` gives `NewContract`
  * `newContractTH_of_exact`: `NewContractT` gives the total form `ContractTH`, stopping with `HeapStop` at `newP`
-/

import Rv64mc.CoreH.Contract
import Rv64mc.Heap.BlockMembers.NewTSpec
import Rv64mc.Spec.Walk.Repr
import Rv64mc.Proof.Bytecode.CountingSortPairsW

namespace Rv64mc.ProofF.BytecodeNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.Budget Rv64mc.Heap.BlockMembers
open Rv64mc.Model
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Spec.Walk (HalvesAt)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (PairAt)

/-! ## Notation -/

/-- Block `i` of the words: `chunks(16384)`'s `i`-th. -/
def blk (ws : List Word) (i : Nat) : List Word := (chunksW 16384 ws).getD i []

/-- Block `i`'s first word's address. -/
def baseAt (base : Word) (i : Nat) : Word := base + BitVec.ofNat 64 (8 * 16384 * i)

/-- `k` for a bytecode of `16 * 2^k` words. -/
def logLen (ws : List Word) : Nat := Nat.log2 (ws.length / 16)

/-! ## Write sets and the fixed slots -/

/-- **The function body's write set**: the stack below the callee-saved area, the allocator's static, the heap
outside `E`. It contains the pilot's `Wr env sp E`. -/
def WrN (env : EnvH) (sp : Word) (E : List Hole) (a : Word) : Prop :=
  (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat + 0xc8) ∨
    (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∨
    (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top ∧ ∀ b ∈ E, ¬ b.Mem a.toNat)

/-- **The callee-saved registers** as the prologue (labels 1 to 13) left them, from the entry's registers `R0`. -/
def Saved (sp : Word) (R0 : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (sp + 0x128#64) = R0 .x1 ∧ M.getMem (sp + 0x120#64) = R0 .x8 ∧ M.getMem (sp + 0x118#64) = R0 .x9 ∧
    M.getMem (sp + 0x110#64) = R0 .x18 ∧ M.getMem (sp + 0x108#64) = R0 .x19 ∧
    M.getMem (sp + 0x100#64) = R0 .x20 ∧ M.getMem (sp + 0xf8#64) = R0 .x21 ∧ M.getMem (sp + 0xf0#64) = R0 .x22 ∧
    M.getMem (sp + 0xe8#64) = R0 .x23 ∧ M.getMem (sp + 0xe0#64) = R0 .x24 ∧ M.getMem (sp + 0xd8#64) = R0 .x25 ∧
    M.getMem (sp + 0xd0#64) = R0 .x26 ∧ M.getMem (sp + 0xc8#64) = R0 .x27

/-- **The fixed slots from label 317 on**: `nb`, `res`, the outer vector's pointer `bp`, `len`, the `32 d` overflow
bound, the IV. -/
structure Fr (sp res : Word) (ws : List Word) (bp : Word) (M : MachineState) : Prop where
  nb : M.getMem (sp + 0x08#64) = BitVec.ofNat 64 (chunksW 16384 ws).length
  res : M.getMem (sp + 0x10#64) = res
  bp : M.getMem (sp + 0x18#64) = bp
  len : M.getMem (sp + 0x28#64) = BitVec.ofNat 64 ws.length
  cmax : M.getMem (sp + 0x48#64) = 0x7ffffffffffffff8#64
  iv : DigestAt M (sp + 0x60#64) (fiatShamirIvRust ws)

/-- **The words** `ws` at `base`, 8-aligned, in a window, outside the write set `WrN env sp E` (a word in the heap
lies in a block of `E`). -/
structure InputAt (env : EnvH) (sp : Word) (E : List Hole) (M : MachineState) (base : Word) (ws : List Word) :
    Prop where
  al : base.toNat % 8 = 0
  fit : base.toNat + 8 * ws.length + 8 < 2 ^ 64
  win : ∀ k < ws.length, inWindow (base + BitVec.ofNat 64 (8 * k)) 8 = true
  val : ∀ k (hk : k < ws.length), M.getMem (base + BitVec.ofNat 64 (8 * k)) = ws[k]
  prot : ∀ a : Word, base.toNat ≤ a.toNat → a.toNat < base.toNat + 8 * ws.length → ¬ WrN env sp E a

/-- The outer loop's slots for block `i` from label 326 on: its index, the next chunk's start, `8 L`. -/
def LoopSlots (sp base : Word) (ws : List Word) (i : Nat) (M : MachineState) : Prop :=
  M.getMem (sp + 0x40#64) = BitVec.ofNat 64 i ∧
    M.getMem (sp + 0x30#64) = baseAt base i + BitVec.ofNat 64 (8 * (blk ws i).length) ∧
    M.getMem (sp + 0x50#64) = BitVec.ofNat 64 (8 * (blk ws i).length)

/-- From label 391 on: also the words left after block `i` (`0x38`) and `L` (`0x58`). -/
def LoopSlots2 (sp base : Word) (ws : List Word) (i : Nat) (M : MachineState) : Prop :=
  LoopSlots sp base ws i M ∧
    M.getMem (sp + 0x38#64) = BitVec.ofNat 64 (ws.length - 16384 * i - (blk ws i).length) ∧
    M.getMem (sp + 0x58#64) = BitVec.ofNat 64 (blk ws i).length

/-! ## The result's representation -/

/-- **A member `(word, positions)`** (32 bytes at `a`: the word, then the `Vec<u16>` `(cap, ptr, len)`), its
positions in the block `b` (capacity `c`, `b.size = alignSize (2c)`), as halfwords. -/
def MemberAtH (M : MachineState) (a : Word) (x : Word × List (BitVec 16)) (b : Hole) : Prop :=
  M.getMem a = x.1 ∧ ∃ c, M.getMem (a + 8#64) = BitVec.ofNat 64 c ∧
    M.getMem (a + 16#64) = BitVec.ofNat 64 b.addr ∧
    M.getMem (a + 24#64) = BitVec.ofNat 64 x.2.length ∧ x.2.length ≤ c ∧ b.size = alignSize (2 * c) ∧
    HalvesAt M (BitVec.ofNat 64 b.addr) x.2

/-- **The members `ms` from `q`**, member `r` at `q + 32 r` with its positions in `pbs[r]`. -/
def ResultAt (M : MachineState) (q : Word) (ms : List (Word × List (BitVec 16))) (pbs : List Hole) : Prop :=
  pbs.length = ms.length ∧ q.toNat + 32 * ms.length < 2 ^ 64 ∧
    ∀ r (h : r < ms.length) (h' : r < pbs.length), MemberAtH M (q + BitVec.ofNat 64 (32 * r)) ms[r] pbs[r]

/-- **A block's result buffer** at `q`, owning the blocks `bs`: empty (`q = 8`, `Vec`'s dangling pointer, nothing
owned), or its buffer `r` of `alignSize (32 d)` bytes, then the members' position vectors. -/
def ResAt (M : MachineState) (q : Word) (ms : List (Word × List (BitVec 16))) (bs : List Hole) : Prop :=
  (ms = [] ∧ q = 8#64 ∧ bs = []) ∨
    ∃ r pbs, bs = r :: pbs ∧ q.toNat = r.addr ∧ r.size = alignSize (32 * ms.length) ∧ ResultAt M q ms pbs

/-- **A block's `Vec<(K, Vec<u16>)>` header at `a`**: `(d, q, d)` (capacity equals length) and the buffer at `q`. -/
def BlockAtH (M : MachineState) (a : Word) (ms : List (Word × List (BitVec 16))) (bs : List Hole) : Prop :=
  M.getMem a = BitVec.ofNat 64 ms.length ∧ M.getMem (a + 16#64) = BitVec.ofNat 64 ms.length ∧
    ResAt M (M.getMem (a + 8#64)) ms bs

/-- **The outer vector's first headers** from `bp`: block `i`'s header at `bp + 24 i`, owning `bbs[i]`. -/
def BlocksAt (M : MachineState) (bp : Word) (blocks : List (List (Word × List (BitVec 16))))
    (bbs : List (List Hole)) : Prop :=
  bbs.length = blocks.length ∧
    ∀ i (h : i < blocks.length) (h' : i < bbs.length), BlockAtH M (bp + BitVec.ofNat 64 (24 * i)) blocks[i] bbs[i]

/-- **The `Bytecode` at `res` is `bc`, owning exactly the blocks `bufs`**: `len` at 24, the IV at 32, the outer
vector (capacity and length `nb`) whose buffer `o` comes first in `bufs`, then each block's buffers; distinct. -/
structure BytecodeAtH (M : MachineState) (res : Word) (bc : BytecodeRust) (bufs : List Hole) : Prop where
  len : M.getMem (res + 24#64) = BitVec.ofNat 64 bc.len
  iv : DigestAt M (res + 32#64) bc.fiatShamirIv
  cap : M.getMem res = BitVec.ofNat 64 bc.blocks.length
  nlen : M.getMem (res + 16#64) = BitVec.ofNat 64 bc.blocks.length
  blocks : ∃ o bbs, (M.getMem (res + 8#64)).toNat = o.addr ∧ o.size = alignSize (24 * bc.blocks.length) ∧
    BlocksAt M (M.getMem (res + 8#64)) bc.blocks bbs ∧ bufs = o :: bbs.flatten
  nodup : bufs.Nodup

/-! ## The cut points -/

/-- **The validation loop's head** (label 87) after `j` instructions checked and passed (`n = len / 16`; map C1;
package P-A may refine it). -/
def VInv (sp res base : Word) (ws : List Word) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  let n := ws.length / 16
  let o := fun k => BitVec.ofNat 64 k
  ws.length = 16 * n ∧ j ≤ n ∧ R .x2 = sp ∧ R .x10 = res ∧ R .x11 = base ∧
    R .x30 = o (8 * j) ∧ R .x14 = o (7 * n + j) ∧ R .x28 = o (8 * n + j) ∧ R .x15 = o (9 * n + j) ∧
    R .x31 = o (10 * n + j) ∧ R .x8 = o (11 * n + j) ∧ R .x17 = o (12 * n + j) ∧ R .x5 = o (13 * n + j) ∧
    R .x6 = o (14 * n + j) ∧ R .x7 = o (15 * n + j) ∧ R .x18 = o (ws.length - n - j) ∧
    R .x19 = o (max ws.length (2 * n) - 2 * n - j) ∧ R .x20 = o (max ws.length (3 * n) - 3 * n - j) ∧
    R .x21 = base + o (8 * n) ∧ R .x22 = base + o (16 * n) ∧ R .x23 = base + o (24 * n) ∧
    M.getMem (sp + 0x58#64) = base + o (56 * n) ∧ M.getMem (sp + 0x50#64) = base + o (64 * n) ∧
    M.getMem (sp + 0x40#64) = base + o (72 * n) ∧ M.getMem (sp + 0x38#64) = base + o (80 * n) ∧
    M.getMem (sp + 0x30#64) = base + o (88 * n) ∧ R .x13 = base + o (96 * n) ∧ R .x16 = base + o (104 * n) ∧
    R .x1 = base + o (112 * n) ∧ M.getMem (sp + 0x48#64) = base + o (120 * n) ∧
    M.getMem (sp + 0x28#64) = o ws.length ∧ M.getMem (sp + 0x20#64) = o (max ws.length (2 * n)) ∧
    M.getMem (sp + 0x18#64) = o (max ws.length (3 * n)) ∧
    R .x9 = o (8 * ws.length) ∧ R .x29 = o (8 * n) ∧ R .x26 = 0x10016#64 ∧ R .x12 = o ws.length ∧
    ∀ pc < j, instructionOkRust ws n pc = true

/-- The validation's frame: only the frame below the callee-saved area written since `M0` (after the prologue). -/
def VFrame (env : EnvH) (sp : Word) (M0 M : MachineState) : Prop :=
  FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat + 0xc8) M0 M ∧ env.Static M ∧
    M.code = M0.code

/-- **The invalid verdict** (label 236): the words fail `is_valid_encoding`; nothing allocated. -/
def VErr (env : EnvH) (sp res : Word) (ws : List Word) (M0 : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  validEncodingRust ws = false ∧ R .x2 = sp ∧ R .x10 = res ∧ VFrame env sp M0 M

/-- **The valid verdict** (label 255): the words pass, `16 * 2^k` of them with `k ≤ 30`; nothing allocated. -/
def VOk (env : EnvH) (sp res base : Word) (ws : List Word) (M0 : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  validEncodingRust ws = true ∧ R .x2 = sp ∧ R .x10 = res ∧ R .x9 = BitVec.ofNat 64 (8 * ws.length) ∧
    R .x11 = base ∧ R .x12 = BitVec.ofNat 64 ws.length ∧ M.getMem (sp + 0x28#64) = BitVec.ofNat 64 ws.length ∧
    VFrame env sp M0 M

/-- **The outer loop's head** (label 317) before block `i`: the IV computed (`Fr`), the preimage freed and the outer
vector `o` at `bp` allocated (`newHeadT` from the function's entry list `h₀.list`), blocks `0 .. i - 1` done
(`blocksTE`, their headers and contents `BlocksAt`, their buffers `kb` in use besides `o` and `E`). `M0` is the
memory after the prologue. -/
def OutHd (env : EnvH) (sp res base bp : Word) (ws : List Word) (E : List Hole) (h₀ : LHeap) (M0 : MachineState)
    (i : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  let bs := chunksW 16384 ws
  validEncodingRust ws = true ∧ i < bs.length ∧ R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧
    R .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧ R .x19 = 2056#64 ∧ R .x23 = BitVec.ofNat 64 i ∧
    R .x21 = baseAt base i ∧ R .x24 = BitVec.ofNat 64 (ws.length - 16384 * i) ∧ Fr sp res ws bp M ∧
    InputAt env sp E M base ws ∧
    ∃ l₁ o pk₀ l kb pk bbs u, newHeadT ws h₀.list = some (l₁, o, pk₀) ∧ o.addr = bp.toNat ∧
      blocksTE (bs.take i) l₁ = some (l, kb, pk) ∧ AllocAt env.alloc M ⟨l, u⟩ (o :: kb ++ E) ∧
      BlocksAt M bp ((bs.take i).map blockMembersRust) bbs ∧ bbs.flatten.Perm kb ∧
      FrameW (WrN env sp E) M0 M ∧ env.Static M ∧ M.code = M0.code

/-- **A block's entry** (label 327): block `i` (`L` words at `baseAt base i`), the allocator in memory at `h₀` with
the blocks `E` in use (the function's, the outer vector and the blocks done). The pilot's `CEntry` and more. -/
def BlkIn (env : EnvH) (sp res base bp : Word) (ws : List Word) (i : Nat) (E : List Hole) (h₀ : LHeap)
    (R : Reg → Word) (M : MachineState) : Prop :=
  let L := (blk ws i).length
  i < (chunksW 16384 ws).length ∧ R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧
    R .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧ R .x19 = 2056#64 ∧ R .x21 = baseAt base i ∧
    R .x22 = 8#64 ∧ R .x23 = BitVec.ofNat 64 i ∧ R .x24 = BitVec.ofNat 64 (ws.length - 16384 * i) ∧
    R .x11 = BitVec.ofNat 64 L ∧ R .x27 = BitVec.ofNat 64 (8 * L) ∧
    (R .x25).toNat = (baseAt base i).toNat + 8 * L ∧ LoopSlots sp base ws i M ∧ Fr sp res ws bp M ∧
    InputAt env sp E M base ws ∧ AllocAt env.alloc M h₀ E ∧ env.Static M

/-- **The idle sort passes' head** (label 398, block `i` with no nonzero word): pass `j`, the passes before it the
model's `idleLoop` (each allocates and frees `starts`) from the block's entry list. Package P-B may refine it. -/
def HdZ (env : EnvH) (sp res base bp : Word) (ws : List Word) (i : Nat) (E : List Hole) (h₀ : LHeap)
    (M0 : MachineState) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  (blk ws i).countP (· != 0) = 0 ∧ j < 8 ∧ R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧
    R .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧ R .x18 = 0#64 ∧ R .x19 = 2056#64 ∧ R .x21 = 0#64 ∧
    R .x22 = 8#64 ∧ R .x26 = BitVec.ofNat 64 j ∧ R .x27 = 0#64 ∧ LoopSlots2 sp base ws i M ∧
    Fr sp res ws bp M ∧
    InputAt env sp E M base ws ∧
    ∃ l pk u, idleLoop 2056 8 j h₀.list = some (l, pk) ∧ AllocAt env.alloc M ⟨l, u⟩ E ∧
      FrameW (WrN env sp E) M0 M ∧ env.Static M ∧ M.code = M0.code

/-- **After the idle sort passes** (label 498, no nonzero word): the eight passes done. Package P-B may refine it. -/
def ExZ (env : EnvH) (sp res base bp : Word) (ws : List Word) (i : Nat) (E : List Hole) (h₀ : LHeap)
    (M0 : MachineState) (R : Reg → Word) (M : MachineState) : Prop :=
  (blk ws i).countP (· != 0) = 0 ∧ R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧
    R .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧ R .x19 = 2056#64 ∧ R .x21 = 0#64 ∧ R .x23 = 8#64 ∧
    R .x27 = 0#64 ∧ LoopSlots2 sp base ws i M ∧ Fr sp res ws bp M ∧ InputAt env sp E M base ws ∧
    ∃ l pk u, idleLoop 2056 8 8 h₀.list = some (l, pk) ∧ AllocAt env.alloc M ⟨l, u⟩ E ∧
      FrameW (WrN env sp E) M0 M ∧ env.Static M ∧ M.code = M0.code

/-- `members`' buffer while it holds `ms` at capacity `cm`: none while empty. -/
def membersBuf (ms : List (Word × List (BitVec 16))) (q : Word) (cm : Nat) : List Hole :=
  if ms = [] then [] else [⟨q.toNat, alignSize (32 * cm)⟩]

/-- **The grouping loop's head** (label 518) after `t` of the `m` sorted pairs (at `N`): the groups so far
`ms = (ps.take t).foldl groupStep []` in `members` (at `q`, capacity `memCap |ms|`), each group's positions in
`pbs[g]`; the trace the collect, the passes and the per-pair grouping of `t` pairs. Package P-B may refine it. -/
def GInv (env : EnvH) (sp res base bp : Word) (ws : List Word) (i : Nat) (E : List Hole) (h₀ : LHeap)
    (M0 : MachineState) (N : Word) (t : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  let b := blk ws i
  let ps := sortedPairs b
  let m := ps.length
  let ms := (ps.take t).foldl groupStep []
  t < m ∧ R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x19 = 2056#64 ∧ R .x23 = N ∧
    R .x18 = BitVec.ofNat 64 (16 * m) ∧ R .x22 = N + BitVec.ofNat 64 (16 * m) ∧
    R .x24 = N + BitVec.ofNat 64 (16 * t) ∧ R .x21 = BitVec.ofNat 64 ms.length ∧
    LoopSlots2 sp base ws i M ∧ Fr sp res ws bp M ∧ InputAt env sp E M base ws ∧
    ∃ q pbs l env' pk u, R .x25 = q ∧ M.getMem (sp + 0x80#64) = BitVec.ofNat 64 (memCap ms.length) ∧
      M.getMem (sp + 0x88#64) = q ∧ M.getMem (sp + 0x90#64) = BitVec.ofNat 64 ms.length ∧
      (ms = [] → q = 8#64) ∧ ArrayAt 16 PairAt M N ps ∧ ResultAt M q ms pbs ∧
      run (opsC m ++ opsS m ++ groupOpsP (ps.take t)) h₀.list (fun _ => none) = some (l, env', pk) ∧
      env' kPairs = some ⟨N.toNat, 16 * m⟩ ∧
      env' kMembers = (membersBuf ms q (memCap ms.length)).head? ∧
      (∀ g (h : g < pbs.length), env' (kPos g) = some pbs[g]) ∧
      AllocAt env.alloc M ⟨l, u⟩ (⟨N.toNat, 16 * m⟩ :: membersBuf ms q (memCap ms.length) ++ pbs ++ E) ∧
      FrameW (WrN env sp E) M0 M ∧ env.Static M ∧ M.code = M0.code

/-- **After the grouping** (label 577, a block with a nonzero word): the pairs freed, the groups
`groupByWordRust b` in `members` (at `q`, capacity `memCap d` in slot `0x20`), each group's positions in `pbs[g]`;
the trace the block's up to the drop of the pairs. -/
def GrpOut (env : EnvH) (sp res base bp : Word) (ws : List Word) (i : Nat) (E : List Hole) (h₀ : LHeap)
    (M0 : MachineState) (R : Reg → Word) (M : MachineState) : Prop :=
  let b := blk ws i
  let ms := groupByWordRust b
  let d := ms.length
  let cs := counts b
  0 < d ∧ R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧
    R .x19 = 2056#64 ∧ R .x21 = BitVec.ofNat 64 d ∧ M.getMem (sp + 0x20#64) = BitVec.ofNat 64 (memCap d) ∧
    LoopSlots2 sp base ws i M ∧ Fr sp res ws bp M ∧ InputAt env sp E M base ws ∧
    ∃ q pbs l env' pk u, R .x20 = q ∧ ResultAt M q ms pbs ∧
      run (opsC cs.sum ++ opsS cs.sum ++ groupOps 0 0 cs ++ opsF) h₀.list (fun _ => none) = some (l, env', pk) ∧
      env' kMembers = some ⟨q.toNat, alignSize (32 * memCap d)⟩ ∧
      (∀ g (h : g < pbs.length), env' (kPos g) = some pbs[g]) ∧
      AllocAt env.alloc M ⟨l, u⟩ (⟨q.toNat, alignSize (32 * memCap d)⟩ :: pbs ++ E) ∧
      FrameW (WrN env sp E) M0 M ∧ env.Static M ∧ M.code = M0.code

/-- **After the grouping, no nonzero word** (label 594): nothing in use but `E`, `members` empty; the trace the
block's up to the drop of the (empty) pairs. -/
def ZeroOut (env : EnvH) (sp res base bp : Word) (ws : List Word) (i : Nat) (E : List Hole) (h₀ : LHeap)
    (M0 : MachineState) (R : Reg → Word) (M : MachineState) : Prop :=
  (blk ws i).countP (· != 0) = 0 ∧ R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧
    R .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧ R .x19 = 2056#64 ∧ R .x21 = 0#64 ∧ R .x23 = 8#64 ∧
    M.getMem (sp + 0x80#64) = 0#64 ∧ M.getMem (sp + 0x88#64) = 8#64 ∧ M.getMem (sp + 0x90#64) = 0#64 ∧
    LoopSlots2 sp base ws i M ∧ Fr sp res ws bp M ∧ InputAt env sp E M base ws ∧
    ∃ l env' pk u, run (opsC 0 ++ opsS 0 ++ opsF) h₀.list (fun _ => none) = some (l, env', pk) ∧
      AllocAt env.alloc M ⟨l, u⟩ E ∧ FrameW (WrN env sp E) M0 M ∧ env.Static M ∧ M.code = M0.code

/-- **A block's exit** (label 759): `block_members(b)`'s trace (`blockMembersT`) done from the block's entry list,
its result `blockMembersRust b` at `x27` owning `rb` (the trace's `keptOf`, up to order), `(d, x27, d)` about to be
stored as block `i`'s header. -/
def BlkOut (env : EnvH) (sp res base bp : Word) (ws : List Word) (i : Nat) (E : List Hole) (h₀ : LHeap)
    (M0 : MachineState) (R : Reg → Word) (M : MachineState) : Prop :=
  let b := blk ws i
  let d := (groupByWordRust b).length
  R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧
    R .x19 = 2056#64 ∧ R .x12 = BitVec.ofNat 64 ws.length ∧ R .x24 = BitVec.ofNat 64 d ∧
    R .x25 = BitVec.ofNat 64 d ∧ R .x26 = baseAt base i + BitVec.ofNat 64 (8 * b.length) ∧
    M.getMem (sp + 0x40#64) = BitVec.ofNat 64 i ∧
    M.getMem (sp + 0x30#64) = baseAt base i + BitVec.ofNat 64 (8 * b.length) ∧
    M.getMem (sp + 0x38#64) = BitVec.ofNat 64 (ws.length - 16384 * i - b.length) ∧ Fr sp res ws bp M ∧
    InputAt env sp E M base ws ∧
    ∃ l env' pk rb u, blockMembersT b h₀.list = some (l, env', pk) ∧ ResAt M (R .x27) (blockMembersRust b) rb ∧
      rb.Perm (keptOf env' d) ∧ AllocAt env.alloc M ⟨l, u⟩ (rb ++ E) ∧ FrameW (WrN env sp E) M0 M ∧
      env.Static M ∧ M.code = M0.code

/-- **The end of the blocks** (label 804): `newFullT` done from the function's entry list, every block's header
and contents in the outer vector at `bp`, the result's buffers `o :: kb` in use besides `E`. `M0` is the memory
after the prologue. -/
def OutEnd (env : EnvH) (sp res bp : Word) (ws : List Word) (E : List Hole) (h₀ : LHeap) (M0 : MachineState)
    (R : Reg → Word) (M : MachineState) : Prop :=
  let bs := chunksW 16384 ws
  validEncodingRust ws = true ∧ R .x2 = sp ∧ R .x23 = BitVec.ofNat 64 bs.length ∧
    R .x12 = BitVec.ofNat 64 ws.length ∧ Fr sp res ws bp M ∧
    ∃ l o kb pk bbs u, newFullT ws h₀.list = some (l, o :: kb, pk) ∧ o.addr = bp.toNat ∧
      o.size = alignSize (24 * bs.length) ∧ AllocAt env.alloc M ⟨l, u⟩ (o :: kb ++ E) ∧
      BlocksAt M bp (bs.map blockMembersRust) bbs ∧ bbs.flatten.Perm kb ∧ FrameW (WrN env sp E) M0 M ∧
      env.Static M ∧ M.code = M0.code

/-! ## The callees -/

/-- **`n` bytes from `a` are readable** by a callee whose stack pointer is `sp`: their doublewords lie in a window
and outside the callee's own stack. -/
def ReadOk (env : EnvH) (sp a : Word) (n : Nat) : Prop :=
  n = 0 ∨ (inWindow (BitVec.ofNat 64 (a.toNat / 8 * 8)) ((a.toNat + n + 7) / 8 * 8 - a.toNat / 8 * 8) = true ∧
    ((a.toNat + n + 7) / 8 * 8 ≤ env.stackLimit.toNat ∨ sp.toNat ≤ a.toNat / 8 * 8))

/-- **`n` bytes from `a` are writable** by a callee whose stack pointer is `sp`: their doublewords lie in the heap,
or in the caller's stack (at or above `sp`). -/
def DstOk (env : EnvH) (sp a : Word) (n : Nat) : Prop :=
  n = 0 ∨ (sp.toNat ≤ a.toNat / 8 * 8 ∧ (a.toNat + n + 7) / 8 * 8 ≤ 0xc0000000) ∨
    (env.alloc.bottom ≤ a.toNat / 8 * 8 ∧ (a.toNat + n + 7) / 8 * 8 ≤ env.alloc.top)

/-- **`memcpy(dst, src, n)`, general**: the `n` bytes from `src` copied to `dst`, every other byte outside its stack
kept; it writes its stack and the doublewords from `dst` rounded down to `dst + n`, and never stops. Its arguments:
`src` readable, `dst` in the heap or the caller's stack, the two byte ranges apart. -/
def MemcpyGH (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need
    (fun regs _ => ReadOk env (regs .x2) (regs .x11) (regs .x12).toNat ∧
      DstOk env (regs .x2) (regs .x10) (regs .x12).toNat ∧
      ((regs .x10).toNat + (regs .x12).toNat ≤ (regs .x11).toNat ∨
        (regs .x11).toNat + (regs .x12).toNat ≤ (regs .x10).toNat))
    (fun regs m _ m' => (∀ k, k < (regs .x12).toNat →
        m'.getByte (regs .x10 + BitVec.ofNat 64 k) = m.getByte (regs .x11 + BitVec.ofNat 64 k)) ∧
      ∀ a : Word, ¬ ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + (regs .x12).toNat) →
        ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat) → m'.getByte a = m.getByte a)
    (fun regs _ a => StackW env (regs .x2)
      (fun a => (regs .x10).toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + (regs .x12).toNat) a)

/-- **`keccak_hash(out, data, n)`**: `keccak_hash` of the `n` bytes from `data` at `[out, out + 32)`; it writes its
stack and those 32 bytes (not the allocator), and never stops. Its arguments: `data` readable, `out` 8-aligned on
the caller's stack, apart from the data. -/
def KeccakH (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need
    (fun regs _ => (regs .x10).toNat % 8 = 0 ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧
      (regs .x10).toNat + 32 ≤ 0xc0000000 ∧ ReadOk env (regs .x2) (regs .x11) (regs .x12).toNat ∧
      ((regs .x10).toNat + 32 ≤ (regs .x11).toNat ∨ (regs .x11).toNat + (regs .x12).toNat ≤ (regs .x10).toNat))
    (fun regs m _ m' => DigestAt m' (regs .x10)
      (keccakHashRust ((List.range (regs .x12).toNat).map fun k => m.getByte (regs .x11 + BitVec.ofNat 64 k))))
    (fun regs _ a => StackW env (regs .x2)
      (fun a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 32) a)

/-! ## The contract -/

/-- What the function writes besides its stack and the heap: the result's 64 bytes at `res = a0`. -/
def NewOut (regs : Reg → Word) (a : Word) : Prop := (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 64

/-- **`Bytecode::new(res, words)`'s precondition**: it owns nothing; `a2` the words' count, the result's slot
(8-aligned, at or above `sp`, in the stack window), the words at `a1` (8-aligned, in a window) outside its stack,
the slot and the allocator's static, and each word in the heap inside a block in use (so kept). -/
def NewPre (env : EnvH) (ws : List Word) (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  own = [] ∧ regs .x12 = BitVec.ofNat 64 ws.length ∧ (regs .x10).toNat % 8 = 0 ∧
    (regs .x2).toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 64 ≤ 0xc0000000 ∧ (regs .x11).toNat % 8 = 0 ∧
    (regs .x11).toNat + 8 * ws.length + 8 < 2 ^ 64 ∧
    (∀ k (h : k < ws.length), m.getMem (regs .x11 + BitVec.ofNat 64 (8 * k)) = ws[k] ∧
      inWindow (regs .x11 + BitVec.ofNat 64 (8 * k)) 8 = true) ∧
    ∀ a : Word, (regs .x11).toNat ≤ a.toNat → a.toNat < (regs .x11).toNat + 8 * ws.length →
      ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat) ∧ ¬ NewOut regs a ∧
      ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
      (env.alloc.bottom ≤ a.toNat → a.toNat < env.alloc.top → ∃ b ∈ live, b.Mem a.toNat)

/-- **`Bytecode::new`'s result, exact and two-sided**: where the Model's `newRust` is `none`, `Err(BytecodeShape)`
(word 0 `2^64 - 1`, word 1 `30`) and the heap as it was; else the `Bytecode` `newRust ws` at `res`, owning exactly
the blocks it adds to the live set, which the model's trace `newFullT` allocates from any entry heap. -/
def NewPost (env : EnvH) (ws : List Word) (live _own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  match newRust ws with
  | none => m'.getMem (regs .x10) = 0xffffffffffffffff#64 ∧ m'.getMem (regs .x10 + 8#64) = 30#64 ∧ live' = live ∧
      ∀ h, AllocAt env.alloc m h live → AllocAt env.alloc m' h live
  | some bc => ∃ bufs, BytecodeAtH m' (regs .x10) bc bufs ∧ live'.Perm (bufs ++ live) ∧
      ∀ h, AllocAt env.alloc m h live → ∃ l' bufs' pk u, newFullT ws h.list = some (l', bufs', pk) ∧
        bufs'.Perm bufs ∧ AllocAt env.alloc m' ⟨l', u⟩ live'

/-- **The room**: on a valid bytecode of `16 * 2^k` words, `outerBound k + newBound k` and the sort loop's surplus
`16 blockLen k + 2144` (`roomBound`'s), or the IV preimage if larger (never for `k < 20`: `Budget.preimage_le`);
nothing on an invalid one. -/
def newP (ws : List Word) : Nat :=
  if validEncodingRust ws then
    max (outerBound (logLen ws) + newBound (logLen ws) + 16 * blockLen (logLen ws) + 2144) (preimage (logLen ws))
  else 0

/-- **The drift**: `outerBound k + newBound k` on a valid bytecode, nothing on an invalid one. -/
def newD (ws : List Word) : Nat :=
  if validEncodingRust ws then outerBound (logLen ws) + newBound (logLen ws) else 0

/-- **`Bytecode::new`'s contract** (function `i` of `p`): no abort under `Room` for `newP`, the exact result
(`NewPost`), new blocks ending at most `τ + newD`, writes only its stack, the result's slot, the allocator's static
and the heap outside the blocks in use. -/
def NewContract (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws, ContractH env p i need (NewPre env ws) (NewPost env ws) (fun regs _ a => NewOut regs a)
    (fun _ _ => newP ws) (fun _ _ => newD ws)

/-- **The exact-stop form**: the same without `Room`, stopping (`a0 = 2`) only where the model's trace `newFullT`
fails from the entry heap; new blocks bounded only by the heap's end. `NewContract` follows by `NewFullTSpecStmt`. -/
def NewContractT (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws live own τ, HoldsTH env p i need
    (fun regs m => NewPre env ws live own τ regs m ∧ HeapPre env.alloc live own τ m)
    (fun regs m r' m' => HeapPost env.alloc live own τ env.alloc.top (NewPost env ws live own τ regs m r' m') m')
    (HeapW env live own fun regs _ a => NewOut regs a)
    (Stop := fun _ m r' _ => r' .x10 = 2 ∧ ∀ h, AllocAt env.alloc m h live → newFullT ws h.list = none)

/-! ## Keep lemmas -/

/-- **The ghost allocator does not depend on the order of the blocks in use.** -/
theorem AllocAt.perm {ae : AllocEnv} {m : MachineState} {h : LHeap} {live live' : List Hole}
    (hA : AllocAt ae m h live) (hp : live.Perm live') : AllocAt ae m h live' := by
  obtain ⟨⟨hb, ht, hc, hu⟩, rest⟩ := hA
  exact ⟨⟨hb, ht, hc.perm hp, by rw [hu]; exact (hp.map Hole.size).sum_eq⟩, rest⟩

/-- More blocks kept, a smaller write set. -/
theorem WrN.mono {env : EnvH} {sp : Word} {E E' : List Hole} (hE : ∀ b ∈ E, b ∈ E') {a : Word}
    (h : WrN env sp E' a) : WrN env sp E a := by
  rcases h with h | h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h1, h2, fun b hb => h3 b (hE b hb)⟩)

/-- **The words are kept** by a frame over `WrN env sp E'` for any `E'` containing `E`. -/
theorem InputAt.keep {env : EnvH} {sp : Word} {E E' : List Hole} {M M' : MachineState} {base : Word}
    {ws : List Word} (h : InputAt env sp E M base ws) (hE : ∀ b ∈ E, b ∈ E') (hf : FrameW (WrN env sp E') M M') :
    InputAt env sp E' M' base ws := by
  have hfit := h.fit
  refine ⟨h.al, h.fit, h.win, fun k hk => ?_, fun a h1 h2 hw => h.prot a h1 h2 (WrN.mono hE hw)⟩
  rw [hf _ fun hw => h.prot _ (by rw [toNat_add_ofNat (by omega)]; omega)
    (by rw [toNat_add_ofNat (by omega)]; omega) (WrN.mono hE hw)]
  exact h.val k hk

/-- **The callee-saved slots are kept** by a frame over `WrN`. -/
theorem Saved.keep {env : EnvH} {sp : Word} {E : List Hole} {R0 : Reg → Word} {M M' : MachineState}
    (h : Saved sp R0 M) (hf : FrameW (WrN env sp E) M M') (hsp : sp.toNat + 0x130 < 2 ^ 64)
    (hst : env.alloc.heap + env.alloc.statSize ≤ sp.toNat)
    (htop : env.alloc.top ≤ sp.toNat) : Saved sp R0 M' := by
  have hk : ∀ o : Nat, 0xc8 ≤ o → o < 0x130 →
      M'.getMem (sp + BitVec.ofNat 64 o) = M.getMem (sp + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hf _ fun hw => by
      have e : (sp + BitVec.ofNat 64 o).toNat = sp.toNat + o := toNat_add_ofNat (by omega)
      rcases hw with hw | hw | hw <;> rw [e] at hw <;> omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨(hk 0x128 (by norm_num) (by norm_num)).trans h1, (hk 0x120 (by norm_num) (by norm_num)).trans h2,
    (hk 0x118 (by norm_num) (by norm_num)).trans h3, (hk 0x110 (by norm_num) (by norm_num)).trans h4,
    (hk 0x108 (by norm_num) (by norm_num)).trans h5, (hk 0x100 (by norm_num) (by norm_num)).trans h6,
    (hk 0xf8 (by norm_num) (by norm_num)).trans h7, (hk 0xf0 (by norm_num) (by norm_num)).trans h8,
    (hk 0xe8 (by norm_num) (by norm_num)).trans h9, (hk 0xe0 (by norm_num) (by norm_num)).trans h10,
    (hk 0xd8 (by norm_num) (by norm_num)).trans h11, (hk 0xd0 (by norm_num) (by norm_num)).trans h12,
    (hk 0xc8 (by norm_num) (by norm_num)).trans h13⟩

/-- **The fixed slots are kept** where the slots' doublewords are (`sp` 8-aligned). -/
theorem Fr.keep {sp res bp : Word} {ws : List Word} {M M' : MachineState} (h : Fr sp res ws bp M)
    (hal : sp.toNat % 8 = 0) (hsp : sp.toNat + 0x80 < 2 ^ 64)
    (hk : ∀ o ∈ [0x08, 0x10, 0x18, 0x28, 0x48, 0x60, 0x68, 0x70, 0x78],
      M'.getMem (sp + BitVec.ofNat 64 o) = M.getMem (sp + BitVec.ofNat 64 o)) : Fr sp res ws bp M' := by
  refine ⟨(hk 0x08 (by simp)).trans h.nb, (hk 0x10 (by simp)).trans h.res, (hk 0x18 (by simp)).trans h.bp,
    (hk 0x28 (by simp)).trans h.len, (hk 0x48 (by simp)).trans h.cmax, h.iv.1, ?_⟩
  obtain ⟨hl, hb, hv⟩ := h.iv
  refine ⟨hb, fun k hk' => ?_⟩
  rw [← hv k hk']
  have hl32 : (fiatShamirIvRust ws).length = 32 := hl
  have hk32 : k < 32 := hl32 ▸ hk'
  have e : (sp + 0x60#64 + BitVec.ofNat 64 k).toNat = sp.toNat + 0x60 + k := by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have ha : alignToDword (sp + 0x60#64 + BitVec.ofNat 64 k) = sp + BitVec.ofNat 64 (0x60 + 8 * (k / 8)) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_alignToDword, e, toNat_add_ofNat (by omega)]
    omega
  simp only [MachineState.getByte, ha]
  congr 1
  have hmem : 0x60 + 8 * (k / 8) ∈ [0x08, 0x10, 0x18, 0x28, 0x48, 0x60, 0x68, 0x70, 0x78] := by
    have : k / 8 < 4 := by omega
    interval_cases (k / 8) <;> simp
  exact hk _ hmem

/-- **A member is kept** where its 32 bytes and its positions' buffer (8-aligned, below `2^64`) are. -/
theorem MemberAtH.keep {M M' : MachineState} {a : Word} {x : Word × List (BitVec 16)} {b : Hole}
    (h : MemberAtH M a x b) (hfit : a.toNat + 32 < 2 ^ 64) (hb8 : b.addr % 8 = 0) (hb64 : b.addr < 2 ^ 64)
    (hk : ∀ y : Word, (a.toNat ≤ y.toNat ∧ y.toNat < a.toNat + 32) ∨ b.Mem y.toNat →
      M'.getMem y = M.getMem y) :
    MemberAtH M' a x b := by
  obtain ⟨h0, c, h8, h16, h24, hlc, hsz, hh⟩ := h
  have hw : ∀ o : Nat, o < 32 → M'.getMem (a + BitVec.ofNat 64 o) = M.getMem (a + BitVec.ofNat 64 o) :=
    fun o ho => hk _ (.inl (by rw [toNat_add_ofNat (by omega)]; omega))
  have hsz2 : 2 * x.2.length ≤ b.size := by
    rw [hsz]; unfold alignSize alignUp minSize; omega
  refine ⟨?_, c, ?_, ?_, ?_, hlc, hsz, ?_⟩
  · rw [← h0]; simpa using hw 0 (by norm_num)
  · rw [← h8]; exact hw 8 (by norm_num)
  · rw [← h16]; exact hw 16 (by norm_num)
  · rw [← h24]; exact hw 24 (by norm_num)
  · obtain ⟨hhf, hhv⟩ := hh
    refine ⟨hhf, fun k hk' => ?_⟩
    rw [← hhv k hk']
    have hbt : (BitVec.ofNat 64 b.addr).toNat = b.addr := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hbyte : ∀ j, j < 2 * x.2.length →
        M'.getByte (BitVec.ofNat 64 b.addr + BitVec.ofNat 64 j) =
          M.getByte (BitVec.ofNat 64 b.addr + BitVec.ofNat 64 j) :=
      fun j hj => by
        simp only [MachineState.getByte]
        congr 1
        apply hk
        right
        rw [toNat_alignToDword, toNat_add_ofNat (by omega), hbt]
        simp only [Hole.Mem, Hole.stop]
        omega
    rw [hbyte (2 * k + 1) (by omega), hbyte (2 * k) (by omega)]

/-- **The members are kept** where their buffer's `32 |ms|` bytes and their positions' buffers are. -/
theorem ResultAt.keep {M M' : MachineState} {q : Word} {ms : List (Word × List (BitVec 16))} {pbs : List Hole}
    (h : ResultAt M q ms pbs) (hb8 : ∀ b ∈ pbs, b.addr % 8 = 0 ∧ b.addr < 2 ^ 64)
    (hk : ∀ y : Word, (q.toNat ≤ y.toNat ∧ y.toNat < q.toNat + 32 * ms.length) ∨
      (∃ b ∈ pbs, b.Mem y.toNat) →
      M'.getMem y = M.getMem y) : ResultAt M' q ms pbs := by
  obtain ⟨hl, hfit, hm⟩ := h
  refine ⟨hl, hfit, fun r hr hr' => (hm r hr hr').keep ?_ (hb8 _ (List.getElem_mem hr')).1
    (hb8 _ (List.getElem_mem hr')).2 fun y hy => hk y ?_⟩
  · rw [toNat_add_ofNat (by omega)]; omega
  · rcases hy with hy | hy
    · left; rw [toNat_add_ofNat (by omega)] at hy; omega
    · exact .inr ⟨_, List.getElem_mem hr', hy⟩


/-! ## The contract from its exact-stop form -/

/-- A stronger precondition. -/
theorem HoldsTH.mono_pre' {env : EnvH} {p : Lprog (Op Reg) Reg} {f need : Nat}
    {Pre Pre' : (Reg → Word) → MachineState → Prop}
    {Post : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {W : (Reg → Word) → MachineState → Word → Prop}
    {Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    (h : HoldsTH env p f need Pre Post W Stop) (hp : ∀ regs m, Pre' regs m → Pre regs m) :
    HoldsTH env p f need Pre' Post W Stop :=
  Isa.TContract.mono h
    (fun _ _ _ _ ⟨⟨he, hs, hst, hpr, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hp _ _ hpr, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ hq => hq) fun _ _ _ _ _ _ _ hs => hs

/-- **`Bytecode::new`'s trace succeeds under the contract's room**, from any ghost allocator in memory. -/
theorem newFullT_some {env : EnvH} {ws : List Word} {m : MachineState} {g : LHeap} {live : List Hole} {τ : Nat}
    (hA : AllocAt env.alloc m g live) (hτ : g.list.hi ≤ τ) (hroom : Room env.alloc τ (newP ws)) :
    ∃ l' bufs pk, newFullT ws g.list = some (l', bufs, pk) ∧
      ∀ b ∈ bufs, b.stop ≤ τ + newD ws := by
  by_cases hv : validEncodingRust ws = true
  · obtain ⟨hlen, -⟩ := valid_length hv
    obtain ⟨hb, ht, hc, -⟩ := hA.1
    have hbt : g.list.bottom ≤ g.list.top := by rw [hb, ht]; exact env.alloc_ok.2.1
    unfold Room newP at hroom
    simp only [hv, ↓reduceIte] at hroom
    have h1 := le_max_left (outerBound (logLen ws) + newBound (logLen ws) + 16 * blockLen (logLen ws) + 2144)
      (preimage (logLen ws))
    have h2 := le_max_right (outerBound (logLen ws) + newBound (logLen ws) + 16 * blockLen (logLen ws) + 2144)
      (preimage (logLen ws))
    obtain ⟨l', bufs, pk, hr, -, -, -, hst, -, -⟩ := newFullT_spec ws (logLen ws) hv hlen g.list live τ hc hbt hτ
      (by rw [ht]; omega) (by rw [ht]; omega)
    refine ⟨l', bufs, pk, hr, fun b hb => ?_⟩
    unfold newD; simp only [hv, ↓reduceIte]
    have := hst b hb; omega
  · rw [Bool.not_eq_true] at hv
    exact ⟨g.list, [], g.list.hi, newFullT_invalid hv _, by simp⟩

/-- **The no-abort contract follows from the exact-stop form** (by `newFullT_spec`): under `Room` for `newP`, the
model's trace succeeds, so the run never stops, and the result's buffers end at most `τ + newD`. -/
theorem newContract_of_exact {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : NewContractT env p i need) :
    NewContract env p i need := by
  intro ws live own τ
  have h1 := HoldsTH.mono_pre' (h ws live own τ) (Pre' := fun regs m => NewPre env ws live own τ regs m ∧
    HeapPre env.alloc live own τ m ∧ Room env.alloc τ (newP ws)) fun _ _ hp => ⟨hp.1, hp.2.1⟩
  refine (h1.mono_stop (Stop' := fun _ _ _ _ => False) ?_).mono_post ?_ fun _ _ _ _ hw => hw
  · rintro regs m r' m' ⟨-, ⟨g, hA, -, hτ⟩, hroom⟩ ⟨-, hnone⟩
    obtain ⟨l', bufs, pk, hr, -⟩ := newFullT_some hA hτ hroom
    rw [hnone g hA] at hr; cases hr
  · rintro regs m r' m' ⟨-, ⟨g, hA, -, hτ⟩, hroom⟩ ⟨h', live', hA', ⟨hkeep, -⟩, hpost⟩
    refine ⟨h', live', hA', ⟨hkeep, fun b hb hbl => ?_⟩, hpost⟩
    obtain ⟨l₀, B, pk₀, hr₀, hst₀⟩ := newFullT_some (ws := ws) hA hτ hroom
    unfold NewPost at hpost
    cases hn : newRust ws with
    | none =>
      rw [hn] at hpost
      obtain ⟨-, -, rfl, -⟩ := hpost
      exact absurd hb hbl
    | some bc =>
      rw [hn] at hpost
      obtain ⟨bufs, -, hperm, hex⟩ := hpost
      obtain ⟨l', bufs', pk, u, hr, hp', -⟩ := hex g hA
      rw [hr₀] at hr
      cases hr
      have hbb : b ∈ bufs := by
        rcases List.mem_append.1 (hperm.mem_iff.1 hb) with h | h
        · exact h
        · exact absurd h hbl
      exact hst₀ b (hp'.mem_iff.2 hbb)

/-- **The total contract follows from the exact-stop form** (by `newFullT_spec`): `ContractTH` with peak `newP`, so
the run stops (`a0 = 2`) only without `Room` for `newP`, since under it the model's trace succeeds. Its drift is the
heap's end, as `NewContractT`'s: the bound `τ + newD` on the new blocks is proved under `Room` only
(`newContract_of_exact`). -/
theorem newContractTH_of_exact {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : NewContractT env p i need) :
    ∀ ws, ContractTH env p i need (NewPre env ws) (NewPost env ws) (fun regs _ a => NewOut regs a)
      (fun _ _ => newP ws) (fun _ _ => env.alloc.top) := by
  intro ws live own τ
  refine (h ws live own τ).mono_stop ?_
  rintro regs m r' m' ⟨-, ⟨g, hA, -, hτ⟩⟩ ⟨h2, hnone⟩
  refine ⟨h2, fun hroom => ?_⟩
  obtain ⟨l', bufs, pk, hr, -⟩ := newFullT_some hA hτ hroom
  rw [hnone g hA] at hr; cases hr

end Rv64mc.ProofF.BytecodeNew

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.BytecodeNew.AllocAt.perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.AllocAt.perm

/-- info: 'Rv64mc.ProofF.BytecodeNew.InputAt.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.InputAt.keep

/-- info: 'Rv64mc.ProofF.BytecodeNew.Saved.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Saved.keep

/-- info: 'Rv64mc.ProofF.BytecodeNew.Fr.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Fr.keep

/-- info: 'Rv64mc.ProofF.BytecodeNew.MemberAtH.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.MemberAtH.keep

/-- info: 'Rv64mc.ProofF.BytecodeNew.ResultAt.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.ResultAt.keep

/--
info: 'Rv64mc.ProofF.BytecodeNew.newContract_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.newContract_of_exact

/--
info: 'Rv64mc.ProofF.BytecodeNew.newContractTH_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.newContractTH_of_exact
